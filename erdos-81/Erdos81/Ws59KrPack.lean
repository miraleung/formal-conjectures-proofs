/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Erdos81.Defs
public import Erdos81.Ws59Dual
public import Erdos81.Ws59Nibble
public import Erdos81.Ws59Regularity
public import Erdos81.Ws59Subsample

/-!
# Single-Size `K_r` Packing via Regularity Counting and Weighted Rödl Nibble

This module proves `pack_single_Kr_from_regular`: given a cluster partition `U : Fin K → Finset (Fin n)`
of exact part size `m` and a cluster-tuple weighting `w` on `r`-subsets (`r ≥ 3`) whose active pairs
are all `ε_cnt`-uniform with density `pairLoad r w i j / m² ± ε_d` and load `≥ d₀ m²`, there exists
a collection `M` of pairwise edge-disjoint `r`-cliques in `G` with
`M.card ≥ (1 - ζ) * ∑ S, w S`.
-/

@[expose] public section

namespace Ws59KrPack

open SimpleGraph Finset

/- ### Elementary hypergraph and counting helpers -/

private lemma abs_sub_one_le_of_le {x δ₁ : ℝ} (hδ₁ : 0 ≤ δ₁) (hx : x ≤ 1 + δ₁) :
    |x - 1| ≤ 1 + 2 * δ₁ - x := by
  rw [abs_le]
  constructor <;> linarith only [hδ₁, hx]

private lemma sum_wdeg_eq {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {q : ℕ} (H : Ws59Nibble.WHypergraph V E q) :
    ∑ v : V, H.wdeg v = (q : ℝ) * ∑ e : E, H.weight e := by
  unfold Ws59Nibble.WHypergraph.wdeg
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h1 : ∑ v : V, (if v ∈ H.verts e then H.weight e else 0) =
      ∑ _v ∈ H.verts e, H.weight e := by
    rw [← Finset.sum_filter]
    congr 1
    ext v; simp
  rw [h1, Finset.sum_const, H.uniform e, nsmul_eq_mul]

/-- `Sym2.toFinset` is injective on `Sym2 α`. -/
private lemma sym2_toFinset_injective {α : Type*} [DecidableEq α] :
    Function.Injective (Sym2.toFinset : Sym2 α → Finset α) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with
  | h a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | h a₂ b₂ =>
      simp only [Sym2.toFinset_mk_eq] at h
      have ha₁ : a₁ ∈ ({a₂, b₂} : Finset α) := h ▸ by simp
      have hb₁ : b₁ ∈ ({a₂, b₂} : Finset α) := h ▸ by simp
      have ha₂ : a₂ ∈ ({a₁, b₁} : Finset α) := h.symm ▸ by simp
      have hb₂ : b₂ ∈ ({a₁, b₁} : Finset α) := h.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁ ha₂ hb₂
      rcases ha₁ with h1 | h1 <;> rcases hb₁ with h2 | h2
      · rcases hb₂ with h4 | h4 <;> simp [h1, h2, h4]
      · simp [h1, h2]
      · simp [h1, h2, Sym2.eq_swap]
      · rcases ha₂ with h3 | h3 <;> simp [h1, h2, h3]

/-- Number of edges in `(⊤ : SimpleGraph (Fin r))` equals `r.choose 2`. -/
private lemma card_top_edgeFinset (r : ℕ) :
    (⊤ : SimpleGraph (Fin r)).edgeFinset.card = r.choose 2 := by
  classical
  have hbij : (⊤ : SimpleGraph (Fin r)).edgeFinset.card =
      ((Finset.univ : Finset (Fin r)).powersetCard 2).card := by
    refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Sym2.toFinset_mk_eq, Finset.card_pair he]
    · intro e₁ _ e₂ _ h
      exact sym2_toFinset_injective h
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      refine ⟨s(a, b), by simpa [SimpleGraph.mem_edgeFinset] using hab, ?_⟩
      simp [Sym2.toFinset_mk_eq]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Bounding bad-edge extensions via total homomorphism count minus good-edge lower bound. -/
private lemma card_homs_using_bad_edge_le {n r m : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin r → Finset (Fin n)) (hU : ∀ a, (U a).card = m)
    {d₀ δ : ℝ} (hd₀ : 0 < d₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (a₀ b₀ : Fin r) (_hab : a₀ ≠ b₀)
    (hd_ab : d₀ ≤ (G.edgeDensity (U a₀) (U b₀) : ℝ))
    (D D_rem : ℝ) (_hD_pos : 0 ≤ D) (hD_rem_pos : 0 ≤ D_rem)
    (hD_eq : D = (G.edgeDensity (U a₀) (U b₀) : ℝ) * D_rem)
    (homs : Finset (Fin r → Fin n))
    (hhoms_mem : ∀ f ∈ homs, f a₀ ∈ U a₀ ∧ f b₀ ∈ U b₀ ∧ G.Adj (f a₀) (f b₀))
    (hhoms_ub : (homs.card : ℝ) ≤ (1 + δ) * D * (m : ℝ) ^ r)
    (hbad_card :
      let extCount : Fin n → Fin n → ℕ :=
        fun u v ↦ (homs.filter (fun f ↦ f a₀ = u ∧ f b₀ = v)).card
      let badEdges : Finset (Fin n × Fin n) :=
        (G.interedges (U a₀) (U b₀)).filter (fun e ↦
          ¬ ((1 - δ) * D_rem * (m : ℝ) ^ (r - 2) ≤ (extCount e.1 e.2 : ℝ) ∧
             (extCount e.1 e.2 : ℝ) ≤ (1 + δ) * D_rem * (m : ℝ) ^ (r - 2)))
      (badEdges.card : ℝ) ≤ δ * (m : ℝ) ^ 2)
    (hr : 2 ≤ r) :
    let extCount : Fin n → Fin n → ℕ :=
      fun u v ↦ (homs.filter (fun f ↦ f a₀ = u ∧ f b₀ = v)).card
    let badEdges : Finset (Fin n × Fin n) :=
      (G.interedges (U a₀) (U b₀)).filter (fun e ↦
        ¬ ((1 - δ) * D_rem * (m : ℝ) ^ (r - 2) ≤ (extCount e.1 e.2 : ℝ) ∧
           (extCount e.1 e.2 : ℝ) ≤ (1 + δ) * D_rem * (m : ℝ) ^ (r - 2)))
    ((homs.filter (fun f ↦ (f a₀, f b₀) ∈ badEdges)).card : ℝ) ≤
      (3 * δ / d₀) * D * (m : ℝ) ^ r := by
  classical
  intro extCount badEdges
  let IE := G.interedges (U a₀) (U b₀)
  let goodEdges := IE \ badEdges
  have hdisj : Disjoint (homs.filter (fun f ↦ (f a₀, f b₀) ∈ badEdges))
      (homs.filter (fun f ↦ (f a₀, f b₀) ∈ goodEdges)) := by
    refine Finset.disjoint_filter.mpr fun f _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1
  have hunion : homs.filter (fun f ↦ (f a₀, f b₀) ∈ badEdges) ∪
      homs.filter (fun f ↦ (f a₀, f b₀) ∈ goodEdges) = homs := by
    ext f
    simp only [Finset.mem_union, Finset.mem_filter, goodEdges, Finset.mem_sdiff]
    constructor
    · rintro (⟨hf, _⟩ | ⟨hf, _⟩); exact hf; exact hf
    · intro hf
      have hie : (f a₀, f b₀) ∈ IE := by
        rw [SimpleGraph.mk_mem_interedges_iff]
        exact hhoms_mem f hf
      by_cases hb : (f a₀, f b₀) ∈ badEdges
      · exact Or.inl ⟨hf, hb⟩
      · exact Or.inr ⟨hf, hie, hb⟩
  have hsplit : (homs.filter (fun f ↦ (f a₀, f b₀) ∈ badEdges)).card +
      (homs.filter (fun f ↦ (f a₀, f b₀) ∈ goodEdges)).card = homs.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hgood_sum : (homs.filter (fun f ↦ (f a₀, f b₀) ∈ goodEdges)).card =
      ∑ e ∈ goodEdges, extCount e.1 e.2 := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun f : Fin r → Fin n ↦ (f a₀, f b₀))
      (s := homs.filter (fun f ↦ (f a₀, f b₀) ∈ goodEdges)) (t := goodEdges)
      (fun f hf ↦ (Finset.mem_filter.mp hf).2)
    rw [h1]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rcases e with ⟨u, v⟩
    dsimp only [extCount]
    congr 1
    ext f
    simp only [Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hf, _⟩, hfa, hfb⟩; exact ⟨hf, hfa, hfb⟩
    · rintro ⟨hf, hfa, hfb⟩; exact ⟨⟨hf, by rwa [hfa, hfb]⟩, hfa, hfb⟩
  have hgood_lb : (goodEdges.card : ℝ) * ((1 - δ) * D_rem * (m : ℝ) ^ (r - 2)) ≤
      ((homs.filter (fun f ↦ (f a₀, f b₀) ∈ goodEdges)).card : ℝ) := by
    rw [hgood_sum, Nat.cast_sum]
    calc (goodEdges.card : ℝ) * ((1 - δ) * D_rem * (m : ℝ) ^ (r - 2))
        = ∑ _e ∈ goodEdges, ((1 - δ) * D_rem * (m : ℝ) ^ (r - 2)) := by simp
      _ ≤ ∑ e ∈ goodEdges, (extCount e.1 e.2 : ℝ) := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          rw [Finset.mem_sdiff] at he
          have hnot : ¬ ¬ ((1 - δ) * D_rem * (m : ℝ) ^ (r - 2) ≤ (extCount e.1 e.2 : ℝ) ∧
              (extCount e.1 e.2 : ℝ) ≤ (1 + δ) * D_rem * (m : ℝ) ^ (r - 2)) :=
            fun h ↦ he.2 (Finset.mem_filter.mpr ⟨he.1, h⟩)
          push Not at hnot
          exact hnot.1
  have hIE_card : (IE.card : ℝ) = (G.edgeDensity (U a₀) (U b₀) : ℝ) * (m : ℝ) ^ 2 := by
    simp only [IE, SimpleGraph.edgeDensity, Rel.edgeDensity, Rat.cast_div, Rat.cast_mul,
      Rat.cast_natCast, hU a₀, hU b₀]
    by_cases hm0 : (m : ℝ) = 0
    · have hm0' : m = 0 := by exact_mod_cast hm0
      have hU0 : U a₀ = ∅ := Finset.card_eq_zero.mp (by rw [hU a₀, hm0'])
      simp [hU0, hm0]
    · have hm2 : (m : ℝ) * (m : ℝ) ≠ 0 := mul_ne_zero hm0 hm0
      rw [sq, div_mul_cancel₀ _ hm2]
      rfl
  have hgood_card : (G.edgeDensity (U a₀) (U b₀) : ℝ) * (m : ℝ) ^ 2 - δ * (m : ℝ) ^ 2 ≤
      (goodEdges.card : ℝ) := by
    have hsub : badEdges ⊆ IE := Finset.filter_subset _ _
    have hc : goodEdges.card + badEdges.card = IE.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hcR : (goodEdges.card : ℝ) + (badEdges.card : ℝ) = (IE.card : ℝ) := by exact_mod_cast hc
    linarith only [hcR, hIE_card, hbad_card]
  have hpow_split : (m : ℝ) ^ 2 * (m : ℝ) ^ (r - 2) = (m : ℝ) ^ r := by
    rw [← pow_add, Nat.add_sub_cancel' hr]
  have hfac_nonneg : 0 ≤ (1 - δ) * D_rem * (m : ℝ) ^ (r - 2) := by
    have : 0 ≤ 1 - δ := by linarith only [hδ1]
    positivity
  have hgood_lb2 : ((G.edgeDensity (U a₀) (U b₀) : ℝ) - δ) * (1 - δ) * D_rem * (m : ℝ) ^ r ≤
      ((homs.filter (fun f ↦ (f a₀, f b₀) ∈ goodEdges)).card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hgood_card hfac_nonneg
    have heq : ((G.edgeDensity (U a₀) (U b₀) : ℝ) * (m : ℝ) ^ 2 - δ * (m : ℝ) ^ 2) *
        ((1 - δ) * D_rem * (m : ℝ) ^ (r - 2)) =
        ((G.edgeDensity (U a₀) (U b₀) : ℝ) - δ) * (1 - δ) * D_rem *
          ((m : ℝ) ^ 2 * (m : ℝ) ^ (r - 2)) := by ring
    rw [heq, hpow_split] at h1
    exact h1.trans hgood_lb
  have hsplitR : ((homs.filter (fun f ↦ (f a₀, f b₀) ∈ badEdges)).card : ℝ) +
      ((homs.filter (fun f ↦ (f a₀, f b₀) ∈ goodEdges)).card : ℝ) = (homs.card : ℝ) := by
    exact_mod_cast hsplit
  have hdiff : ((homs.filter (fun f ↦ (f a₀, f b₀) ∈ badEdges)).card : ℝ) ≤
      ((1 + δ) * (G.edgeDensity (U a₀) (U b₀) : ℝ) -
        ((G.edgeDensity (U a₀) (U b₀) : ℝ) - δ) * (1 - δ)) * D_rem * (m : ℝ) ^ r := by
    rw [hD_eq] at hhoms_ub
    have : ((1 + δ) * (G.edgeDensity (U a₀) (U b₀) : ℝ) -
        ((G.edgeDensity (U a₀) (U b₀) : ℝ) - δ) * (1 - δ)) * D_rem * (m : ℝ) ^ r =
        (1 + δ) * ((G.edgeDensity (U a₀) (U b₀) : ℝ) * D_rem) * (m : ℝ) ^ r -
        ((G.edgeDensity (U a₀) (U b₀) : ℝ) - δ) * (1 - δ) * D_rem * (m : ℝ) ^ r := by ring
    linarith only [hsplitR, hhoms_ub, hgood_lb2, this]
  have hd_pos : 0 < (G.edgeDensity (U a₀) (U b₀) : ℝ) := lt_of_lt_of_le hd₀ hd_ab
  have hcoef : (1 + δ) * (G.edgeDensity (U a₀) (U b₀) : ℝ) -
      ((G.edgeDensity (U a₀) (U b₀) : ℝ) - δ) * (1 - δ) ≤
      (3 * δ / d₀) * (G.edgeDensity (U a₀) (U b₀) : ℝ) := by
    have hd_le1 : (G.edgeDensity (U a₀) (U b₀) : ℝ) ≤ 1 := by
      exact_mod_cast SimpleGraph.edgeDensity_le_one G (U a₀) (U b₀)
    have h1 : (1 + δ) * (G.edgeDensity (U a₀) (U b₀) : ℝ) -
        ((G.edgeDensity (U a₀) (U b₀) : ℝ) - δ) * (1 - δ) =
        2 * δ * (G.edgeDensity (U a₀) (U b₀) : ℝ) + δ * (1 - δ) := by ring
    have h2 : δ * (1 - δ) ≤ δ := by
      have : 0 ≤ δ ^ 2 := sq_nonneg δ
      linarith only [this]
    have h3 : 2 * δ * (G.edgeDensity (U a₀) (U b₀) : ℝ) + δ ≤
        3 * δ * ((G.edgeDensity (U a₀) (U b₀) : ℝ) / d₀) := by
      have hratio : 1 ≤ (G.edgeDensity (U a₀) (U b₀) : ℝ) / d₀ := (one_le_div hd₀).mpr hd_ab
      have hrat2 : (G.edgeDensity (U a₀) (U b₀) : ℝ) ≤ (G.edgeDensity (U a₀) (U b₀) : ℝ) / d₀ := by
        have hd₀_le1 : d₀ ≤ 1 := hd_ab.trans hd_le1
        exact (le_div_iff₀ hd₀).mpr (by simpa using mul_le_mul_of_nonneg_left hd₀_le1 hd_pos.le)
      nlinarith only [hδ, hratio, hrat2]
    have h4 : 3 * δ * ((G.edgeDensity (U a₀) (U b₀) : ℝ) / d₀) =
        (3 * δ / d₀) * (G.edgeDensity (U a₀) (U b₀) : ℝ) := by ring
    linarith only [h1, h2, h3, h4]
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hD_rem_pos)
    (pow_nonneg (Nat.cast_nonneg m) r)
  have hfinal : (3 * δ / d₀) * (G.edgeDensity (U a₀) (U b₀) : ℝ) * D_rem * (m : ℝ) ^ r =
      (3 * δ / d₀) * D * (m : ℝ) ^ r := by
    rw [hD_eq]; ring
  linarith only [hdiff, hmul, hfinal]

/-- Counting functions in `Fintype.piFinset U` that take prescribed values on at least 3
distinct indices `a₁, a₂, a₃ : Fin r` gives at most `m ^ (r - 3)`. -/
private lemma card_piFinset_fix_three_le {n r m : ℕ} (U : Fin r → Finset (Fin n))
    (hU : ∀ a, (U a).card = m) (a₁ a₂ a₃ : Fin r) (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (v₁ v₂ v₃ : Fin n) :
    ((Fintype.piFinset U).filter (fun f ↦ f a₁ = v₁ ∧ f a₂ = v₂ ∧ f a₃ = v₃)).card ≤
      m ^ (r - 3) := by
  classical
  let S : Finset (Fin r) := {a₁, a₂, a₃}
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  let rem : Finset (Fin r) := Finset.univ \ S
  have hrem_card : rem.card = r - 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS_card]
  let T : Finset (∀ i : rem, Fin n) := Fintype.piFinset (fun i : rem ↦ U i.1)
  have hT_card : T.card = m ^ (r - 3) := by
    rw [Fintype.card_piFinset]
    simp only [hU, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hrem_card]
  rw [← hT_card]
  refine Finset.card_le_card_of_injOn (fun f (i : rem) ↦ f i.1) ?_ ?_
  · intro f hf
    rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hf
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    exact hf.1 i.1
  · intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hf₁ hf₂
    funext a
    by_cases ha : a ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · rw [hf₁.2.1, hf₂.2.1]
      · rw [hf₁.2.2.1, hf₂.2.2.1]
      · rw [hf₁.2.2.2, hf₂.2.2.2]
    · exact congrFun heq ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩

/-- Helper: summing `w S` over active `r`-subsets containing `{i, j}` equals `pairLoad`. -/
private lemma sum_activeSets_pairLoad {K : ℕ} (r : ℕ) (w : Finset (Fin K) → ℝ)
    (hw0 : ∀ S, 0 ≤ w S) (i j : Fin K) :
    ∑ S ∈ ((Finset.univ : Finset (Fin K)).powersetCard r).filter (fun S ↦ 0 < w S) with
      i ∈ S ∧ j ∈ S, w S = Ws59Subsample.pairLoad r w i j := by
  unfold Ws59Subsample.pairLoad
  refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) ?_
  intro S hS hnot
  rw [Finset.mem_filter] at hS
  have hle : ¬ 0 < w S := fun hpos ↦
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS.1, hpos⟩, hS.2⟩)
  have hge : 0 ≤ w S := hw0 S
  linarith only [hle, hge]

/-- Helper: cardinality bounds for the active cross-cluster edge set `V_set`. -/
private lemma card_activeEdges_bounds {n K r m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmR_pos : (0 : ℝ) < (m : ℝ)) (U : Fin K → Finset (Fin n))
    (hU_card : ∀ i, (U i).card = m) (hU_disj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (w : Finset (Fin K) → ℝ) (hw0 : ∀ S, 0 ≤ w S) {d₀ ε_d : ℝ} (hd₀ : 0 < d₀) (hε_d : 0 < ε_d)
    (hw_dich : ∀ i j, i ≠ j →
      Ws59Subsample.pairLoad r w i j = 0 ∨ d₀ * (m : ℝ) ^ 2 ≤ Ws59Subsample.pairLoad r w i j)
    (hw_reg : ∀ i j, i ≠ j → 0 < Ws59Subsample.pairLoad r w i j →
      |(G.edgeDensity (U i) (U j) : ℝ) - Ws59Subsample.pairLoad r w i j / (m : ℝ) ^ 2| ≤ ε_d) :
    let V_set : Finset (Sym2 (Fin n)) :=
      G.edgeFinset.filter (fun e ↦
        ∃ i j : Fin K, i ≠ j ∧ 0 < Ws59Subsample.pairLoad r w i j ∧
          ∃ u ∈ U i, ∃ v ∈ U j, e = s(u, v))
    (1 - ε_d / d₀) * (r.choose 2 : ℝ) * (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S) ≤
      (V_set.card : ℝ) ∧
    (V_set.card : ℝ) ≤
      (1 + ε_d / d₀) * (r.choose 2 : ℝ) *
        (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S) := by
  classical
  intro V_set
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hmR_pos
  have hpart_unique : ∀ {i₁ i₂ : Fin K} {v : Fin n}, v ∈ U i₁ → v ∈ U i₂ → i₁ = i₂ := by
    intro i₁ i₂ v h1 h2
    by_contra hne
    exact Finset.disjoint_left.mp (hU_disj i₁ i₂ hne) h1 h2
  have hV_card_eq : 2 * (V_set.card : ℝ) =
      ∑ p ∈ (Finset.univ : Finset (Fin K)).offDiag with 0 < Ws59Subsample.pairLoad r w p.1 p.2,
        (G.edgeDensity (U p.1) (U p.2) : ℝ) * (m : ℝ) ^ 2 := by
    let P_ord : Finset (Fin n × Fin n) :=
      ((Finset.univ : Finset (Fin K)).offDiag.filter
        (fun p ↦ 0 < Ws59Subsample.pairLoad r w p.1 p.2)).biUnion
          (fun p ↦ G.interedges (U p.1) (U p.2))
    have hP_card : P_ord.card =
        ∑ p ∈ (Finset.univ : Finset (Fin K)).offDiag with 0 < Ws59Subsample.pairLoad r w p.1 p.2,
          (G.interedges (U p.1) (U p.2)).card := by
      refine Finset.card_biUnion fun p₁ _ p₂ _ hne ↦ Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 ↦ ?_
      rw [SimpleGraph.mk_mem_interedges_iff] at h1 h2
      exact hne (Prod.ext (hpart_unique h1.1 h2.1) (hpart_unique h1.2.1 h2.2.1))
    have hP_two : P_ord.card = 2 * V_set.card := by
      have himg : P_ord.image (fun x : Fin n × Fin n ↦ s(x.1, x.2)) = V_set := by
        ext e
        simp only [Finset.mem_image, P_ord, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_offDiag, Finset.mem_univ, true_and, SimpleGraph.interedges,
          Rel.mem_interedges_iff, V_set, SimpleGraph.mem_edgeFinset]
        constructor
        · rintro ⟨⟨u, v⟩, ⟨⟨i, j⟩, ⟨hij, hpos⟩, hu, hv, hadj⟩, rfl⟩
          exact ⟨hadj, i, j, hij, hpos, u, hu, v, hv, rfl⟩
        · rintro ⟨hadj, i, j, hij, hpos, u, hu, v, hv, rfl⟩
          exact ⟨(u, v), ⟨⟨i, j⟩, ⟨hij, hpos⟩, hu, hv, hadj⟩, rfl⟩
      rw [Finset.card_eq_sum_card_image (fun x : Fin n × Fin n ↦ s(x.1, x.2)) P_ord, himg]
      have hfib : ∀ e ∈ V_set, (P_ord.filter (fun x : Fin n × Fin n ↦ s(x.1, x.2) = e)).card = 2 := by
        intro e he
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        rcases he.2 with ⟨i, j, hij, hpos, u, hu, v, hv, rfl⟩
        have huv : u ≠ v := he.1.ne
        have hset : P_ord.filter (fun x : Fin n × Fin n ↦ s(x.1, x.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · intro h
            rcases Sym2.eq_iff.mp h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · refine ⟨?_, rfl⟩
              refine Finset.mem_biUnion.mpr ⟨(i, j), ?_, ?_⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩, hpos⟩
              · exact Rel.mk_mem_interedges_iff.mpr ⟨hu, hv, he.1⟩
            · refine ⟨?_, Sym2.eq_swap⟩
              refine Finset.mem_biUnion.mpr ⟨(j, i), ?_, ?_⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij.symm⟩,
                  by rwa [Ws59Subsample.pairLoad_comm]⟩
              · exact Rel.mk_mem_interedges_iff.mpr ⟨hv, hu, he.1.symm⟩
        rw [hset, Finset.card_pair (fun h ↦ huv (congrArg Prod.fst h))]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    have hP_cast : (2 : ℝ) * (V_set.card : ℝ) =
        ∑ p ∈ (Finset.univ : Finset (Fin K)).offDiag with 0 < Ws59Subsample.pairLoad r w p.1 p.2,
          ((G.interedges (U p.1) (U p.2)).card : ℝ) := by
      have : (2 * V_set.card : ℕ) =
          ∑ p ∈ (Finset.univ : Finset (Fin K)).offDiag with 0 < Ws59Subsample.pairLoad r w p.1 p.2,
            (G.interedges (U p.1) (U p.2)).card := hP_two.symm.trans hP_card
      exact_mod_cast this
    rw [hP_cast]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [SimpleGraph.edgeDensity, Rel.edgeDensity, Rat.cast_div, Rat.cast_mul,
      Rat.cast_natCast, hU_card p.1, hU_card p.2, sq]
    rw [div_mul_cancel₀ _ (mul_ne_zero hmR_pos.ne' hmR_pos.ne')]
    rfl
  have hload_sum : ∑ p ∈ (Finset.univ : Finset (Fin K)).offDiag with
      0 < Ws59Subsample.pairLoad r w p.1 p.2, Ws59Subsample.pairLoad r w p.1 p.2 =
      2 * (r.choose 2 : ℝ) * (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S) := by
    rw [← Ws59Subsample.sum_offDiag_pairLoad_eq r w]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    have hge : 0 ≤ Ws59Subsample.pairLoad r w p.1 p.2 := Ws59Subsample.pairLoad_nonneg r hw0 _ _
    have hle : ¬ 0 < Ws59Subsample.pairLoad r w p.1 p.2 := fun h ↦
      hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
    linarith only [hge, hle]
  have hterm_bounds : ∀ p ∈ (Finset.univ : Finset (Fin K)).offDiag.filter
      (fun p ↦ 0 < Ws59Subsample.pairLoad r w p.1 p.2),
      (1 - ε_d / d₀) * Ws59Subsample.pairLoad r w p.1 p.2 ≤
        (G.edgeDensity (U p.1) (U p.2) : ℝ) * (m : ℝ) ^ 2 ∧
      (G.edgeDensity (U p.1) (U p.2) : ℝ) * (m : ℝ) ^ 2 ≤
        (1 + ε_d / d₀) * Ws59Subsample.pairLoad r w p.1 p.2 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_offDiag] at hp
    have hd0 := (hw_dich p.1 p.2 hp.1.2.2).resolve_left hp.2.ne'
    have hreg := hw_reg p.1 p.2 hp.1.2.2 hp.2
    rw [abs_le] at hreg
    have hεm : ε_d * (m : ℝ) ^ 2 ≤ (ε_d / d₀) * Ws59Subsample.pairLoad r w p.1 p.2 := by
      have h1 : ε_d * (m : ℝ) ^ 2 = (ε_d / d₀) * (d₀ * (m : ℝ) ^ 2) := by field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left hd0 (by positivity)
    have hmul_lo := mul_le_mul_of_nonneg_right hreg.1 hm2_pos.le
    have hmul_hi := mul_le_mul_of_nonneg_right hreg.2 hm2_pos.le
    have hdiv_cancel : (Ws59Subsample.pairLoad r w p.1 p.2 / (m : ℝ) ^ 2) * (m : ℝ) ^ 2 =
        Ws59Subsample.pairLoad r w p.1 p.2 := div_mul_cancel₀ _ hm2_pos.ne'
    constructor <;> linarith only [hmul_lo, hmul_hi, hdiv_cancel, hεm]
  have hsum_lo : (1 - ε_d / d₀) * (2 * (r.choose 2 : ℝ) *
      (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S)) ≤ 2 * (V_set.card : ℝ) := by
    rw [hV_card_eq, ← hload_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp ↦ (hterm_bounds p hp).1
  have hsum_hi : 2 * (V_set.card : ℝ) ≤ (1 + ε_d / d₀) * (2 * (r.choose 2 : ℝ) *
      (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S)) := by
    rw [hV_card_eq, ← hload_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp ↦ (hterm_bounds p hp).2
  constructor <;> linarith only [hsum_lo, hsum_hi]

/-- Helper: removing homomorphisms that use any bad edge loses at most `q * (3 δ / d_lb)` fraction
of `D * m^r` homomorphisms. -/
private lemma card_goodHoms_ge {n r m : ℕ} (hr : 2 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin r → Finset (Fin n)) (hU : ∀ a, (U a).card = m)
    {d_lb δ_cnt : ℝ} (hd_lb : 0 < d_lb) (hδ_cnt : 0 < δ_cnt) (hδ_cnt1 : δ_cnt ≤ 1 / 2)
    (hd_ge : ∀ a b : Fin r, a ≠ b → d_lb ≤ (G.edgeDensity (U a) (U b) : ℝ))
    (hD_pos : 0 ≤ ∏ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, Ws59Regularity.pairDensity G U e)
    (hhom_lo : (1 - δ_cnt) * (∏ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset,
        Ws59Regularity.pairDensity G U e) * (m : ℝ) ^ r ≤
      (((Fintype.piFinset U).filter
        (fun f ↦ ∀ a b : Fin r, (⊤ : SimpleGraph (Fin r)).Adj a b → G.Adj (f a) (f b))).card : ℝ))
    (hhom_hi : (((Fintype.piFinset U).filter
        (fun f ↦ ∀ a b : Fin r, (⊤ : SimpleGraph (Fin r)).Adj a b → G.Adj (f a) (f b))).card : ℝ) ≤
      (1 + δ_cnt) * (∏ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset,
        Ws59Regularity.pairDensity G U e) * (m : ℝ) ^ r)
    (hbad_all : ∀ a₀ b₀ : Fin r, a₀ ≠ b₀ →
      let homs := (Fintype.piFinset U).filter
        (fun f ↦ ∀ a b : Fin r, (⊤ : SimpleGraph (Fin r)).Adj a b → G.Adj (f a) (f b))
      let D_rem := ∏ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset.erase s(a₀, b₀),
        Ws59Regularity.pairDensity G U e
      let extCount : Fin n → Fin n → ℕ :=
        fun u v ↦ (homs.filter (fun f ↦ f a₀ = u ∧ f b₀ = v)).card
      (((G.interedges (U a₀) (U b₀)).filter (fun e ↦
        ¬ ((1 - δ_cnt) * D_rem * (m : ℝ) ^ (r - 2) ≤ (extCount e.1 e.2 : ℝ) ∧
           (extCount e.1 e.2 : ℝ) ≤ (1 + δ_cnt) * D_rem * (m : ℝ) ^ (r - 2)))).card : ℝ) ≤
        δ_cnt * (m : ℝ) ^ 2) :
    let homs := (Fintype.piFinset U).filter
      (fun f ↦ ∀ a b : Fin r, (⊤ : SimpleGraph (Fin r)).Adj a b → G.Adj (f a) (f b))
    let badEdges : Fin r → Fin r → Finset (Fin n × Fin n) := fun a₀ b₀ ↦
      let D_rem := ∏ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset.erase s(a₀, b₀),
        Ws59Regularity.pairDensity G U e
      let extCount : Fin n → Fin n → ℕ :=
        fun u v ↦ (homs.filter (fun f ↦ f a₀ = u ∧ f b₀ = v)).card
      (G.interedges (U a₀) (U b₀)).filter (fun e ↦
        ¬ ((1 - δ_cnt) * D_rem * (m : ℝ) ^ (r - 2) ≤ (extCount e.1 e.2 : ℝ) ∧
           (extCount e.1 e.2 : ℝ) ≤ (1 + δ_cnt) * D_rem * (m : ℝ) ^ (r - 2)))
    let goodHoms := homs.filter (fun f ↦ ∀ a b : Fin r, a ≠ b → (f a, f b) ∉ badEdges a b)
    (1 - δ_cnt - (r.choose 2 : ℝ) * (3 * δ_cnt / d_lb)) *
      (∏ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, Ws59Regularity.pairDensity G U e) * (m : ℝ) ^ r ≤
      (goodHoms.card : ℝ) := by
  classical
  intro homs badEdges goodHoms
  let D : ℝ := ∏ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, Ws59Regularity.pairDensity G U e
  have hbad_symm : ∀ (a b : Fin r) (u v : Fin n),
      (u, v) ∈ badEdges a b ↔ (v, u) ∈ badEdges b a := by
    intro a b u v
    simp only [badEdges, Finset.mem_filter, SimpleGraph.interedges, Rel.mk_mem_interedges_iff]
    have hcomm_adj : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    have hsym2 : s(a, b) = s(b, a) := Sym2.eq_swap
    have hext_eq : (homs.filter (fun f ↦ f a = u ∧ f b = v)).card =
        (homs.filter (fun f ↦ f b = v ∧ f a = u)).card := by
      congr 1; ext f; simp [and_comm]
    rw [hsym2, hext_eq, hcomm_adj]
    tauto
  let pairs_lt : Finset (Fin r × Fin r) :=
    (Finset.univ : Finset (Fin r × Fin r)).filter (fun p ↦ p.1 < p.2)
  have hpairs_card : pairs_lt.card = r.choose 2 := by
    have hbij : pairs_lt.card = (⊤ : SimpleGraph (Fin r)).edgeFinset.card := by
      refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        rw [Finset.mem_filter] at hp
        simpa [SimpleGraph.mem_edgeFinset] using ne_of_lt hp.2
      · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
        rw [Finset.mem_filter] at h1 h2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (not_lt_of_gt h1.2 h2.2).elim
      · intro e he
        induction e using Sym2.ind with
        | h a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
          rcases lt_or_gt_of_ne he with hlt | hgt
          · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Sym2.eq_swap⟩
    rw [hbij, card_top_edgeFinset]
  have hdiff_sub : homs \ goodHoms ⊆
      pairs_lt.biUnion (fun p ↦ homs.filter (fun f ↦ (f p.1, f p.2) ∈ badEdges p.1 p.2)) := by
    intro f hf
    rw [Finset.mem_sdiff] at hf
    have hnot : ¬ ∀ a b : Fin r, a ≠ b → (f a, f b) ∉ badEdges a b :=
      fun h ↦ hf.2 (Finset.mem_filter.mpr ⟨hf.1, h⟩)
    push Not at hnot
    rcases hnot with ⟨a, b, hab, hbad⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨hf.1, hbad⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨hf.1, (hbad_symm a b _ _).mp hbad⟩⟩
  have hdiff_card : ((homs \ goodHoms).card : ℝ) ≤
      (r.choose 2 : ℝ) * (3 * δ_cnt / d_lb) * D * (m : ℝ) ^ r := by
    have h1 : (homs \ goodHoms).card ≤
        ∑ p ∈ pairs_lt, (homs.filter (fun f ↦ (f p.1, f p.2) ∈ badEdges p.1 p.2)).card :=
      (Finset.card_le_card hdiff_sub).trans Finset.card_biUnion_le
    have h1R : ((homs \ goodHoms).card : ℝ) ≤
        ∑ p ∈ pairs_lt, ((homs.filter (fun f ↦ (f p.1, f p.2) ∈ badEdges p.1 p.2)).card : ℝ) := by
      exact_mod_cast h1
    calc ((homs \ goodHoms).card : ℝ)
        ≤ ∑ p ∈ pairs_lt, ((homs.filter (fun f ↦ (f p.1, f p.2) ∈ badEdges p.1 p.2)).card : ℝ) := h1R
      _ ≤ ∑ _p ∈ pairs_lt, (3 * δ_cnt / d_lb) * D * (m : ℝ) ^ r := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hab : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
          let D_rem := ∏ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset.erase s(p.1, p.2),
            Ws59Regularity.pairDensity G U e
          have hD_rem_pos : 0 ≤ D_rem := Finset.prod_nonneg fun e _ ↦ by
            induction e using Sym2.ind with
            | h x y => exact Rat.cast_nonneg.mpr (SimpleGraph.edgeDensity_nonneg _ _ _)
          have hD_eq : D = (G.edgeDensity (U p.1) (U p.2) : ℝ) * D_rem := by
            have hmem : s(p.1, p.2) ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset := by
              simpa [SimpleGraph.mem_edgeFinset] using hab
            exact (Finset.mul_prod_erase _ _ hmem).symm
          exact card_homs_using_bad_edge_le G U hU hd_lb hδ_cnt hδ_cnt1 p.1 p.2 hab
            (hd_ge p.1 p.2 hab) D D_rem hD_pos hD_rem_pos hD_eq homs
            (fun f hf ↦ by
              rw [Finset.mem_filter, Fintype.mem_piFinset] at hf
              exact ⟨hf.1 p.1, hf.1 p.2, hf.2 p.1 p.2 (by simpa using hab)⟩)
            hhom_hi (hbad_all p.1 p.2 hab) hr
      _ = (r.choose 2 : ℝ) * (3 * δ_cnt / d_lb) * D * (m : ℝ) ^ r := by
          rw [Finset.sum_const, hpairs_card, nsmul_eq_mul]; ring
  have hsplit_good : goodHoms.card + (homs \ goodHoms).card = homs.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hsplitR : (goodHoms.card : ℝ) + ((homs \ goodHoms).card : ℝ) = (homs.card : ℝ) := by
    exact_mod_cast hsplit_good
  have hmul_eq : (1 - δ_cnt - (r.choose 2 : ℝ) * (3 * δ_cnt / d_lb)) * D * (m : ℝ) ^ r =
      (1 - δ_cnt) * D * (m : ℝ) ^ r -
      (r.choose 2 : ℝ) * (3 * δ_cnt / d_lb) * D * (m : ℝ) ^ r := by ring
  linarith only [hsplitR, hhom_lo, hdiff_card, hmul_eq]

/- ### Main `K_r` packing theorem -/

/-- **Single-size `K_r` packing from regular pairs**: given a cluster partition
`U : Fin K → Finset (Fin n)` of exact part size `m ≥ m_min(K)` and a cluster-tuple weight
function `w` on `r`-subsets (`r ≥ 3`) whose active pairs have load `≥ d₀ m²`, are `ε_cnt`-uniform,
and have density within `ε_d` of `pairLoad / m²`, there exists a family `M` of pairwise
edge-disjoint `r`-cliques in `G` with `M.card ≥ (1 - ζ) * ∑ S, w S`. -/
theorem pack_single_Kr_from_regular (r : ℕ) (hr : 3 ≤ r) {ζ d₀ : ℝ}
    (hζ : 0 < ζ) (hd₀ : 0 < d₀) (_hd₀_le : d₀ ≤ 1) :
    ∃ ε_cnt : ℝ, 0 < ε_cnt ∧ ∃ ε_d : ℝ, 0 < ε_d ∧
      ∀ (K : ℕ), ∃ m_min : ℕ, 1 ≤ m_min ∧
        ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
          (m : ℕ), m_min ≤ m →
          ∀ (U : Fin K → Finset (Fin n)),
            (∀ i, (U i).card = m) →
            (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
            ∀ (w : Finset (Fin K) → ℝ),
              (∀ S, 0 ≤ w S) →
              (∀ i j, i ≠ j → Ws59Subsample.pairLoad r w i j ≤ (m : ℝ) ^ 2) →
              (∀ i j, i ≠ j →
                Ws59Subsample.pairLoad r w i j = 0 ∨
                  d₀ * (m : ℝ) ^ 2 ≤ Ws59Subsample.pairLoad r w i j) →
              (∀ i j, i ≠ j → 0 < Ws59Subsample.pairLoad r w i j →
                G.IsUniform ε_cnt (U i) (U j) ∧
                |(G.edgeDensity (U i) (U j) : ℝ) -
                  Ws59Subsample.pairLoad r w i j / (m : ℝ) ^ 2| ≤ ε_d) →
              ∃ M : Finset (Finset (Fin n)),
                (∀ C ∈ M, C.card = r ∧ G.IsClique (C : Set (Fin n))) ∧
                (∀ C₁ ∈ M, ∀ C₂ ∈ M, C₁ ≠ C₂ →
                  Disjoint (Ws59Dual.edgesIn G C₁) (Ws59Dual.edgesIn G C₂)) ∧
                (1 - ζ) * (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S) ≤
                  (M.card : ℝ) := by
  classical
  let q : ℕ := r.choose 2
  have hq_pos : 1 ≤ q := by
    have : 3 ≤ r.choose 2 := by
      rw [Nat.choose_two_right]
      have : 6 ≤ r * (r - 1) := by
        have h1 : 3 ≤ r := hr
        have h2 : 2 ≤ r - 1 := by omega
        exact Nat.mul_le_mul h1 h2
      omega
    omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  -- Step 1: Fix nibble tolerances `δ₀, σ₀` for `q`-uniform hypergraph with waste `ζ / 4`.
  obtain ⟨δ₀, hδ₀, σ₀, hσ₀, hnibble⟩ :=
    Ws59Nibble.weighted_rodl_nibble q hq_pos (ζ / 4) (by positivity)
  -- Step 2: Fix counting tolerance `δ_cnt` and density error `ε_d` independent of `K` and `m`.
  let δ₁ : ℝ := min (δ₀ / 4) (1 / 4)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by norm_num)
  have hδ₁_le : δ₁ ≤ δ₀ / 4 := min_le_left _ _
  let δ_cnt : ℝ := min (1 / 4) (min (δ₁ / 4) (d₀ * δ₁ / (32 * (q : ℝ))))
  have hδ_cnt_pos : 0 < δ_cnt := by positivity
  have hδ_cnt_le1 : δ_cnt ≤ 1 / 4 := min_le_left _ _
  have hδ_cnt_leδ₁ : δ_cnt ≤ δ₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_cnt_bad : (q : ℝ) * (3 * δ_cnt / (d₀ / 2)) ≤ δ₁ / 2 := by
    have h1 : δ_cnt ≤ d₀ * δ₁ / (32 * (q : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul : (q : ℝ) * (3 * δ_cnt / (d₀ / 2)) ≤
        (q : ℝ) * (3 * (d₀ * δ₁ / (32 * (q : ℝ))) / (d₀ / 2)) := by
      gcongr
    have hsimp : (q : ℝ) * (3 * (d₀ * δ₁ / (32 * (q : ℝ))) / (d₀ / 2)) = (3 / 16) * δ₁ := by
      field_simp
      ring
    linarith only [hmul, hsimp, hδ₁_pos]
  let ε_d : ℝ := min (d₀ / 4) (min (d₀ * δ₁ / 8) (d₀ * ζ / 8))
  have hε_d_pos : 0 < ε_d := by positivity
  have hε_d_d0 : ε_d ≤ d₀ / 4 := min_le_left _ _
  have hε_d_δ₁ : ε_d ≤ d₀ * δ₁ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_d_ζ : ε_d ≤ d₀ * ζ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  -- Step 3: Get regularity threshold `ε_cnt` from `counting_lemma_edge_extensions` for `K_r`.
  obtain ⟨ε_cnt, hε_cnt_pos, hcount⟩ :=
    Ws59Regularity.counting_lemma_edge_extensions (⊤ : SimpleGraph (Fin r))
      (d₀ := d₀ / 2) (δ := δ_cnt) (by positivity) hδ_cnt_pos
  refine ⟨ε_cnt, hε_cnt_pos, ε_d, hε_d_pos, fun K ↦ ?_⟩
  -- Step 4: Choose `m_min` depending on `K` so codegrees and max weights are `≤ σ₀`.
  let m_min : ℕ := max 1 (Nat.ceil (((K : ℝ) ^ r + 1) / (σ₀ * (d₀ / 2) ^ q)))
  refine ⟨m_min, le_max_left _ _, fun {n} G _ m hm U hU_card hU_disj w hw0 hw_le_m2 hw_dich hw_reg ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hmR_pos
  -- Handle trivial case `∑ w S = 0`.
  by_cases hW0 : ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S = 0
  · exact ⟨∅, by simp, by simp, by simp [hW0]⟩
  have hW_pos : 0 < ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S :=
    lt_of_le_of_ne (Finset.sum_nonneg fun S _ ↦ hw0 S) (Ne.symm hW0)
  -- Active cluster pairs and active `r`-subsets.
  let activePairs : Finset (Finset (Fin K)) :=
    ((Finset.univ : Finset (Fin K)).powersetCard 2).filter
      (fun p ↦ ∃ i ∈ p, ∃ j ∈ p, i ≠ j ∧ 0 < Ws59Subsample.pairLoad r w i j)
  let activeSets : Finset (Finset (Fin K)) :=
    ((Finset.univ : Finset (Fin K)).powersetCard r).filter (fun S ↦ 0 < w S)
  -- Helper: any two distinct indices in an active `S` form an active pair with load `≥ d₀ m²`
  -- and density `≥ d₀ / 2`.
  have hpair_of_active : ∀ S ∈ activeSets, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      0 < Ws59Subsample.pairLoad r w i j ∧
      d₀ * (m : ℝ) ^ 2 ≤ Ws59Subsample.pairLoad r w i j ∧
      G.IsUniform ε_cnt (U i) (U j) ∧
      d₀ / 2 ≤ (G.edgeDensity (U i) (U j) : ℝ) ∧
      |(G.edgeDensity (U i) (U j) : ℝ) - Ws59Subsample.pairLoad r w i j / (m : ℝ) ^ 2| ≤ ε_d := by
    intro S hS i hi j hj hij
    rw [Finset.mem_filter] at hS
    have hload_ge_w : w S ≤ Ws59Subsample.pairLoad r w i j := by
      unfold Ws59Subsample.pairLoad
      exact Finset.single_le_sum (f := w) (fun T _ ↦ hw0 T)
        (Finset.mem_filter.mpr ⟨hS.1, hi, hj⟩)
    have hload_pos : 0 < Ws59Subsample.pairLoad r w i j := lt_of_lt_of_le hS.2 hload_ge_w
    have hload_d0 : d₀ * (m : ℝ) ^ 2 ≤ Ws59Subsample.pairLoad r w i j :=
      (hw_dich i j hij).resolve_left hload_pos.ne'
    have hreg := hw_reg i j hij hload_pos
    have hdens_lb : d₀ / 2 ≤ (G.edgeDensity (U i) (U j) : ℝ) := by
      have h1 : d₀ ≤ Ws59Subsample.pairLoad r w i j / (m : ℝ) ^ 2 :=
        (le_div_iff₀ hm2_pos).mpr hload_d0
      have h2 := (abs_le.mp hreg.2).1
      linarith only [h1, h2, hε_d_d0, hd₀]
    exact ⟨hload_pos, hload_d0, hreg.1, hdens_lb, hreg.2⟩
  -- For any `i ≠ j` with positive load, density is `≥ d₀ / 2`.
  have hdens_ge_half : ∀ i j : Fin K, i ≠ j → 0 < Ws59Subsample.pairLoad r w i j →
      d₀ / 2 ≤ (G.edgeDensity (U i) (U j) : ℝ) := by
    intro i j hij hpos
    have hd0 : d₀ * (m : ℝ) ^ 2 ≤ Ws59Subsample.pairLoad r w i j :=
      (hw_dich i j hij).resolve_left hpos.ne'
    have h1 : d₀ ≤ Ws59Subsample.pairLoad r w i j / (m : ℝ) ^ 2 := (le_div_iff₀ hm2_pos).mpr hd0
    have h2 := (abs_le.mp (hw_reg i j hij hpos).2).1
    linarith only [h1, h2, hε_d_d0, hd₀]
  -- Vertex set `V_set` of hypergraph: all edges of `G` crossing an active pair `{i, j}`.
  let V_set : Finset (Sym2 (Fin n)) :=
    G.edgeFinset.filter (fun e ↦
      ∃ i j : Fin K, i ≠ j ∧ 0 < Ws59Subsample.pairLoad r w i j ∧
        ∃ u ∈ U i, ∃ v ∈ U j, e = s(u, v))
  -- Helper: unique part index of a vertex in `⋃ i, U i`.
  have hpart_unique : ∀ {i₁ i₂ : Fin K} {v : Fin n}, v ∈ U i₁ → v ∈ U i₂ → i₁ = i₂ := by
    intro i₁ i₂ v h1 h2
    by_contra hne
    exact Finset.disjoint_left.mp (hU_disj i₁ i₂ hne) h1 h2
  -- Compare `|V_set|` with `q * ∑ S, w S`.
  have hV_bounds :
      (1 - ε_d / d₀) * (q : ℝ) * (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S) ≤
        (V_set.card : ℝ) ∧
      (V_set.card : ℝ) ≤
        (1 + ε_d / d₀) * (q : ℝ) * (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S) :=
    card_activeEdges_bounds G hmR_pos U hU_card hU_disj w hw0 hd₀ hε_d_pos hw_dich
      (fun i j hij hpos ↦ (hw_reg i j hij hpos).2)
  -- For each `S ∈ activeSets`, set up its canonical ordering, density product `D_S`, and `goodHoms S`.
  let ordS : ∀ S : Finset (Fin K), S.card = r → Fin r ≃o S :=
    fun S hS ↦ S.orderIsoOfFin hS
  let U_S : ∀ S : Finset (Fin K), S.card = r → Fin r → Finset (Fin n) :=
    fun S hS a ↦ U (ordS S hS a).1
  let D_S : ∀ S : Finset (Fin K), S.card = r → ℝ :=
    fun S hS ↦ ∏ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset,
      Ws59Regularity.pairDensity G (U_S S hS) e
  let homs_S : ∀ S : Finset (Fin K), S.card = r → Finset (Fin r → Fin n) :=
    fun S hS ↦ (Fintype.piFinset (U_S S hS)).filter
      (fun f ↦ ∀ a b : Fin r, (⊤ : SimpleGraph (Fin r)).Adj a b → G.Adj (f a) (f b))
  let badEdges_S : ∀ S : Finset (Fin K), S.card = r → Fin r → Fin r → Finset (Fin n × Fin n) :=
    fun S hS a₀ b₀ ↦
      let D_rem := ∏ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset.erase s(a₀, b₀),
        Ws59Regularity.pairDensity G (U_S S hS) e
      let extCount : Fin n → Fin n → ℕ :=
        fun u v ↦ ((homs_S S hS).filter (fun f ↦ f a₀ = u ∧ f b₀ = v)).card
      (G.interedges (U_S S hS a₀) (U_S S hS b₀)).filter (fun e ↦
        ¬ ((1 - δ_cnt) * D_rem * (m : ℝ) ^ (r - 2) ≤ (extCount e.1 e.2 : ℝ) ∧
           (extCount e.1 e.2 : ℝ) ≤ (1 + δ_cnt) * D_rem * (m : ℝ) ^ (r - 2)))
  let goodHoms_S : ∀ S : Finset (Fin K), S.card = r → Finset (Fin r → Fin n) :=
    fun S hS ↦ (homs_S S hS).filter
      (fun f ↦ ∀ a b : Fin r, a ≠ b → (f a, f b) ∉ badEdges_S S hS a b)
  -- Counting lemma facts for every `S ∈ activeSets`.
  have hS_count : ∀ (S : Finset (Fin K)) (hS : S ∈ activeSets),
      let hcard : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      (d₀ / 2) ^ q ≤ D_S S hcard ∧
      ((1 - δ_cnt) * D_S S hcard * (m : ℝ) ^ r ≤ ((homs_S S hcard).card : ℝ) ∧
        ((homs_S S hcard).card : ℝ) ≤ (1 + δ_cnt) * D_S S hcard * (m : ℝ) ^ r) ∧
      (∀ a₀ b₀ : Fin r, a₀ ≠ b₀ → ((badEdges_S S hcard a₀ b₀).card : ℝ) ≤ δ_cnt * (m : ℝ) ^ 2) := by
    intro S hS
    let hcard : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hreg_S : ∀ a b : Fin r, (⊤ : SimpleGraph (Fin r)).Adj a b →
        G.IsUniform ε_cnt (U_S S hcard a) (U_S S hcard b) ∧
        d₀ / 2 ≤ (G.edgeDensity (U_S S hcard a) (U_S S hcard b) : ℝ) := by
      intro a b hab
      rw [SimpleGraph.top_adj] at hab
      have hne : (ordS S hcard a).1 ≠ (ordS S hcard b).1 :=
        fun h ↦ hab ((ordS S hcard).injective (Subtype.ext h))
      have hpa := hpair_of_active S hS (ordS S hcard a).1 (ordS S hcard a).2
        (ordS S hcard b).1 (ordS S hcard b).2 hne
      exact ⟨hpa.2.2.1, hpa.2.2.2.1⟩
    have hD_lb : (d₀ / 2) ^ q ≤ D_S S hcard := by
      calc (d₀ / 2) ^ q
          = ∏ _e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset, (d₀ / 2) := by
            rw [Finset.prod_const, card_top_edgeFinset]
        _ ≤ ∏ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset,
              Ws59Regularity.pairDensity G (U_S S hcard) e := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun e he ↦ ?_
            induction e using Sym2.ind with
            | h a b =>
              rw [SimpleGraph.mem_edgeFinset] at he
              exact (hreg_S a b he).2
    have hcnt := hcount G m hm1 (U_S S hcard) (fun a ↦ hU_card _) hreg_S
    exact ⟨hD_lb, hcnt.1, fun a₀ b₀ hab ↦ hcnt.2 a₀ b₀ (by simpa using hab)⟩
  -- Lower bound on `|goodHoms_S|` for every `S ∈ activeSets`.
  have hgood_lb : ∀ (S : Finset (Fin K)) (hS : S ∈ activeSets),
      let hcard : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      (1 - δ_cnt - (q : ℝ) * (3 * δ_cnt / (d₀ / 2))) * D_S S hcard * (m : ℝ) ^ r ≤
        ((goodHoms_S S hcard).card : ℝ) := by
    intro S hS
    let hcard : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    obtain ⟨hD_lb, ⟨hhom_lo, hhom_hi⟩, hbad_all⟩ := hS_count S hS
    exact card_goodHoms_ge (by omega : 2 ≤ r) G (U_S S hcard) (fun a ↦ hU_card _)
      (by positivity) hδ_cnt_pos (by linarith only [hδ_cnt_le1])
      (fun a b hab ↦ by
        have hne_ord : (ordS S hcard a).1 ≠ (ordS S hcard b).1 :=
          fun h ↦ hab ((ordS S hcard).injective (Subtype.ext h))
        exact (hpair_of_active S hS (ordS S hcard a).1 (ordS S hcard a).2
          (ordS S hcard b).1 (ordS S hcard b).2 hne_ord).2.2.2.1)
      (le_trans (by positivity) hD_lb) hhom_lo hhom_hi hbad_all
  -- Construct the `q`-uniform weighted hypergraph `H` on `V = V_set` and
  -- `E = Σ (S : activeSets), goodHoms_S S`.
  let V := { e : Sym2 (Fin n) // e ∈ V_set }
  let E := Σ (S : { S : Finset (Fin K) // S ∈ activeSets }),
    { f : Fin r → Fin n //
      f ∈ goodHoms_S S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 }
  -- Map each `x : E` to its `q` edges in `V`.
  have hedge_in_V : ∀ (x : E) (a b : Fin r), a ≠ b → s(x.2.1 a, x.2.1 b) ∈ V_set := by
    intro ⟨⟨S, hS⟩, ⟨f, hf⟩⟩ a b hab
    let hcard : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hf_hom : f ∈ homs_S S hcard := (Finset.mem_filter.mp hf).1
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hf_hom
    have hadj : G.Adj (f a) (f b) := hf_hom.2 a b (by simpa using hab)
    have hne : (ordS S hcard a).1 ≠ (ordS S hcard b).1 :=
      fun h ↦ hab ((ordS S hcard).injective (Subtype.ext h))
    have hpa := hpair_of_active S hS (ordS S hcard a).1 (ordS S hcard a).2
      (ordS S hcard b).1 (ordS S hcard b).2 hne
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj,
      (ordS S hcard a).1, (ordS S hcard b).1, hne, hpa.1,
      f a, hf_hom.1 a, f b, hf_hom.1 b, rfl⟩
  let verts_fn : E → Finset V := fun x ↦
    (Finset.univ : Finset V).filter (fun v ↦ ∃ a b : Fin r, a ≠ b ∧ v.1 = s(x.2.1 a, x.2.1 b))
  have hverts_card : ∀ x : E, (verts_fn x).card = q := by
    intro ⟨⟨S, hS⟩, ⟨f, hf⟩⟩
    let hcard : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hf_hom : f ∈ homs_S S hcard := (Finset.mem_filter.mp hf).1
    have hf_pi : ∀ a, f a ∈ U (ordS S hcard a).1 := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf_hom).1)
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hpart := hpart_unique (hf_pi a) (hab ▸ hf_pi b)
      exact (ordS S hcard).injective (Subtype.ext hpart)
    change (verts_fn _).card = r.choose 2
    rw [← card_top_edgeFinset r]
    symm
    refine Finset.card_bij (fun e he ↦ ⟨Sym2.map f e, ?_⟩) ?_ ?_ ?_
    · induction e using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
        simpa [Sym2.map_mk] using hedge_in_V ⟨⟨S, hS⟩, ⟨f, hf⟩⟩ a b he
    · intro e he
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      induction e using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
        exact ⟨a, b, he, by simp [Sym2.map_mk]⟩
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective hf_inj (congrArg Subtype.val heq)
    · intro v hv
      rw [Finset.mem_filter] at hv
      rcases hv.2 with ⟨a, b, hab, hveq⟩
      refine ⟨s(a, b), by simpa [SimpleGraph.mem_edgeFinset] using hab, ?_⟩
      exact Subtype.ext (by simp [Sym2.map_mk, hveq])
  let weight_fn : E → ℝ := fun x ↦
    let hcard : x.1.1.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp x.1.2).1).2
    w x.1.1 / (D_S x.1.1 hcard * (m : ℝ) ^ r)
  have hweight_nonneg : ∀ x : E, 0 ≤ weight_fn x := by
    intro ⟨⟨S, hS⟩, ⟨f, hf⟩⟩
    let hcard : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hD_pos : 0 < D_S S hcard := lt_of_lt_of_le (by positivity) (hS_count S hS).1
    exact div_nonneg (hw0 S) (by positivity)
  let H : Ws59Nibble.WHypergraph V E q :=
    { verts := verts_fn
      uniform := hverts_card
      weight := weight_fn
      weight_nonneg := hweight_nonneg }
  -- Check nibble Hypothesis 1: pointwise upper bound `H.wdeg v ≤ 1 + δ₁ ≤ 1 + δ₀`.
  have hwdeg_ub : ∀ v : V, H.wdeg v ≤ 1 + δ₁ := by
    intro v
    have hv := Finset.mem_filter.mp v.2
    rcases hv.2 with ⟨i, j, hij, hload_pos, u₁, hu₁, u₂, hu₂, hveq⟩
    have hd_ij : d₀ / 2 ≤ (G.edgeDensity (U i) (U j) : ℝ) := hdens_ge_half i j hij hload_pos
    have hd_pos : 0 < (G.edgeDensity (U i) (U j) : ℝ) := lt_of_lt_of_le (by positivity) hd_ij
    -- Group `e ∈ E` containing `v` by their cluster set `S ∈ activeSets` with `i ∈ S ∧ j ∈ S`.
    have hsum_sigma : H.wdeg v =
        ∑ S ∈ activeSets.attach,
          ∑ f ∈ (goodHoms_S S.1
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2).attach,
            if v ∈ H.verts ⟨S, f⟩ then H.weight ⟨S, f⟩ else 0 := by
      unfold Ws59Nibble.WHypergraph.wdeg
      rw [Finset.sum_filter]
      change ∑ x : E, (if v ∈ H.verts x then H.weight x else 0) = _
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rfl
    rw [hsum_sigma]
    have hterm_S : ∀ S ∈ activeSets.attach,
        (∑ f ∈ (goodHoms_S S.1
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2).attach,
            if v ∈ H.verts ⟨S, f⟩ then H.weight ⟨S, f⟩ else 0) ≤
          if i ∈ S.1 ∧ j ∈ S.1 then
            (1 + δ_cnt) * w S.1 / ((G.edgeDensity (U i) (U j) : ℝ) * (m : ℝ) ^ 2)
          else 0 := by
      intro ⟨S, hS⟩ _
      let hcard : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      by_cases hijS : i ∈ S ∧ j ∈ S
      · rw [ite_eq_left hijS]
        let a₀ : Fin r := (ordS S hcard).symm ⟨i, hijS.1⟩
        let b₀ : Fin r := (ordS S hcard).symm ⟨j, hijS.2⟩
        have hab₀ : a₀ ≠ b₀ := fun h ↦ hij (by
          have := congrArg (fun x ↦ ((ordS S hcard) x).1) h
          simpa [a₀, b₀] using this)
        have hUa₀ : U_S S hcard a₀ = U i := by simp [U_S, a₀]
        have hUb₀ : U_S S hcard b₀ = U j := by simp [U_S, b₀]
        -- Any `f ∈ goodHoms_S` with `v ∈ H.verts ⟨⟨S, hS⟩, f⟩` must satisfy `f a₀ = u₁ ∧ f b₀ = u₂`,
        -- AND `(u₁, u₂) ∉ badEdges_S S hcard a₀ b₀`!
        let hits : Finset { f : Fin r → Fin n // f ∈ goodHoms_S S hcard } :=
          (goodHoms_S S hcard).attach.filter (fun f ↦ v ∈ H.verts ⟨⟨S, hS⟩, f⟩)
        rw [← Finset.sum_filter]
        have hconst : ∑ f ∈ hits, H.weight ⟨⟨S, hS⟩, f⟩ =
            (hits.card : ℝ) * (w S / (D_S S hcard * (m : ℝ) ^ r)) := by
          trans (∑ _f ∈ hits, (w S / (D_S S hcard * (m : ℝ) ^ r)))
          · exact Finset.sum_congr rfl fun _ _ ↦ rfl
          · rw [Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        by_cases hhits0 : hits.card = 0
        · rw [hhits0, Nat.cast_zero, zero_mul]
          have hwS0 : 0 ≤ w S := hw0 S
          positivity
        · -- Pick one witness `f₀ ∈ hits` to deduce `(u₁, u₂) ∉ badEdges_S S hcard a₀ b₀`.
          have hhits_ne : hits.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hhits0)
          have hmem_fix : ∀ f ∈ hits, f.1 a₀ = u₁ ∧ f.1 b₀ = u₂ := by
            intro f hf
            have hvf := (Finset.mem_filter.mp hf).2
            rcases (Finset.mem_filter.mp hvf).2 with ⟨a, b, hab, hfeq⟩
            rw [hveq] at hfeq
            have hf_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp f.2).1).1
            rcases Sym2.eq_iff.mp hfeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have ha : a = a₀ := (ordS S hcard).injective (Subtype.ext (by
                simpa [a₀] using hpart_unique (hf_pi a) (h1 ▸ hu₁)))
              have hb : b = b₀ := (ordS S hcard).injective (Subtype.ext (by
                simpa [b₀] using hpart_unique (hf_pi b) (h2 ▸ hu₂)))
              exact ⟨ha ▸ h1.symm, hb ▸ h2.symm⟩
            · have ha : a = b₀ := (ordS S hcard).injective (Subtype.ext (by
                simpa [b₀] using hpart_unique (hf_pi a) (h2 ▸ hu₂)))
              have hb : b = a₀ := (ordS S hcard).injective (Subtype.ext (by
                simpa [a₀] using hpart_unique (hf_pi b) (h1 ▸ hu₁)))
              exact ⟨hb ▸ h1.symm, ha ▸ h2.symm⟩
          rcases hhits_ne with ⟨f₀, hf₀⟩
          have hf₀_fix := hmem_fix f₀ hf₀
          have hf₀_good := (Finset.mem_filter.mp f₀.2).2 a₀ b₀ hab₀
          rw [hf₀_fix.1, hf₀_fix.2] at hf₀_good
          have hu12_ie : (u₁, u₂) ∈ G.interedges (U_S S hcard a₀) (U_S S hcard b₀) := by
            rw [hUa₀, hUb₀, SimpleGraph.mk_mem_interedges_iff]
            have hadj : G.Adj u₁ u₂ := by
              have := hv.1
              rw [hveq, SimpleGraph.mem_edgeFinset] at this
              exact this
            exact ⟨hu₁, hu₂, hadj⟩
          let D_rem := ∏ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset.erase s(a₀, b₀),
            Ws59Regularity.pairDensity G (U_S S hcard) e
          have hext_ub : (((homs_S S hcard).filter (fun f ↦ f a₀ = u₁ ∧ f b₀ = u₂)).card : ℝ) ≤
              (1 + δ_cnt) * D_rem * (m : ℝ) ^ (r - 2) := by
            have hnot : ¬ ¬ ((1 - δ_cnt) * D_rem * (m : ℝ) ^ (r - 2) ≤
                (((homs_S S hcard).filter (fun f ↦ f a₀ = u₁ ∧ f b₀ = u₂)).card : ℝ) ∧
                (((homs_S S hcard).filter (fun f ↦ f a₀ = u₁ ∧ f b₀ = u₂)).card : ℝ) ≤
                (1 + δ_cnt) * D_rem * (m : ℝ) ^ (r - 2)) :=
              fun h ↦ hf₀_good (Finset.mem_filter.mpr ⟨hu12_ie, h⟩)
            push Not at hnot
            exact hnot.2
          have hhits_le_ext : hits.card ≤
              ((homs_S S hcard).filter (fun f ↦ f a₀ = u₁ ∧ f b₀ = u₂)).card := by
            refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
            intro f hf
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp f.2).1, hmem_fix f hf⟩
          have hhitsR : (hits.card : ℝ) ≤ (1 + δ_cnt) * D_rem * (m : ℝ) ^ (r - 2) :=
            le_trans (by exact_mod_cast hhits_le_ext) hext_ub
          have hD_eq : D_S S hcard = (G.edgeDensity (U i) (U j) : ℝ) * D_rem := by
            have hmem : s(a₀, b₀) ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset := by
              simpa [SimpleGraph.mem_edgeFinset] using hab₀
            have h := (Finset.mul_prod_erase (⊤ : SimpleGraph (Fin r)).edgeFinset
              (Ws59Regularity.pairDensity G (U_S S hcard)) hmem).symm
            change D_S S hcard = (G.edgeDensity (U_S S hcard a₀) (U_S S hcard b₀) : ℝ) * D_rem at h
            rwa [hUa₀, hUb₀] at h
          have hD_pos : 0 < D_S S hcard := lt_of_lt_of_le (by positivity) (hS_count S hS).1
          have hwS0 : 0 ≤ w S := hw0 S
          have hmul := mul_le_mul_of_nonneg_right hhitsR (div_nonneg hwS0 (by positivity) :
            0 ≤ w S / (D_S S hcard * (m : ℝ) ^ r))
          have hpow : (m : ℝ) ^ r = (m : ℝ) ^ 2 * (m : ℝ) ^ (r - 2) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega : 2 ≤ r)]
          have hD_rem_ne : D_rem ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hD_eq; linarith only [hD_pos, hD_eq]
          have hsimp : (1 + δ_cnt) * D_rem * (m : ℝ) ^ (r - 2) *
              (w S / (D_S S hcard * (m : ℝ) ^ r)) =
              (1 + δ_cnt) * w S / ((G.edgeDensity (U i) (U j) : ℝ) * (m : ℝ) ^ 2) := by
            rw [hD_eq, hpow]
            have hm_rem_ne : (m : ℝ) ^ (r - 2) ≠ 0 := pow_ne_zero _ hmR_pos.ne'
            field_simp [hd_pos.ne', hD_rem_ne, hm_rem_ne, hm2_pos.ne']
          linarith only [hmul, hsimp]
      · rw [ite_eq_right hijS]
        refine Finset.sum_nonpos fun f _ ↦ ?_
        split_ifs with hvf
        · exfalso
          rcases (Finset.mem_filter.mp hvf).2 with ⟨a, b, _, hfeq⟩
          rw [hveq] at hfeq
          have hf_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp f.2).1).1
          rcases Sym2.eq_iff.mp hfeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hiS : i ∈ S := (hpart_unique (hf_pi a) (h1 ▸ hu₁)) ▸ (ordS S hcard a).2
            have hjS : j ∈ S := (hpart_unique (hf_pi b) (h2 ▸ hu₂)) ▸ (ordS S hcard b).2
            exact hijS ⟨hiS, hjS⟩
          · have hjS : j ∈ S := (hpart_unique (hf_pi a) (h2 ▸ hu₂)) ▸ (ordS S hcard a).2
            have hiS : i ∈ S := (hpart_unique (hf_pi b) (h1 ▸ hu₁)) ▸ (ordS S hcard b).2
            exact hijS ⟨hiS, hjS⟩
        · exact le_rfl
    have hsum_le : (∑ S ∈ activeSets.attach,
        ∑ f ∈ (goodHoms_S S.1
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2).attach,
          if v ∈ H.verts ⟨S, f⟩ then H.weight ⟨S, f⟩ else 0) ≤
        (1 + δ_cnt) * Ws59Subsample.pairLoad r w i j /
          ((G.edgeDensity (U i) (U j) : ℝ) * (m : ℝ) ^ 2) := by
      have h1 : (∑ S ∈ activeSets.attach,
          ∑ f ∈ (goodHoms_S S.1
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2).attach,
            if v ∈ H.verts ⟨S, f⟩ then H.weight ⟨S, f⟩ else 0) ≤
          ∑ S ∈ activeSets.attach,
            if i ∈ S.1 ∧ j ∈ S.1 then
              (1 + δ_cnt) * w S.1 / ((G.edgeDensity (U i) (U j) : ℝ) * (m : ℝ) ^ 2)
            else 0 := Finset.sum_le_sum hterm_S
      have h2 : (∑ S ∈ activeSets.attach,
            if i ∈ S.1 ∧ j ∈ S.1 then
              (1 + δ_cnt) * w S.1 / ((G.edgeDensity (U i) (U j) : ℝ) * (m : ℝ) ^ 2)
            else 0) =
          ∑ S ∈ activeSets,
            if i ∈ S ∧ j ∈ S then
              (1 + δ_cnt) * w S / ((G.edgeDensity (U i) (U j) : ℝ) * (m : ℝ) ^ 2)
            else 0 :=
        Finset.sum_attach activeSets (fun S ↦ if i ∈ S ∧ j ∈ S then
          (1 + δ_cnt) * w S / ((G.edgeDensity (U i) (U j) : ℝ) * (m : ℝ) ^ 2) else 0)
      have h3 : (∑ S ∈ activeSets,
            if i ∈ S ∧ j ∈ S then
              (1 + δ_cnt) * w S / ((G.edgeDensity (U i) (U j) : ℝ) * (m : ℝ) ^ 2)
            else 0) =
          (1 + δ_cnt) * (∑ S ∈ activeSets with i ∈ S ∧ j ∈ S, w S) /
            ((G.edgeDensity (U i) (U j) : ℝ) * (m : ℝ) ^ 2) := by
        rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_div]
      rw [h2, h3, sum_activeSets_pairLoad r w hw0 i j] at h1
      exact h1
    -- Finally, `(1 + δ_cnt) * (pairLoad / m²) / d_{ij} ≤ 1 + δ₁`.
    have hreg := (abs_le.mp (hw_reg i j hij hload_pos).2).1
    have hload_ub : Ws59Subsample.pairLoad r w i j / (m : ℝ) ^ 2 ≤
        (G.edgeDensity (U i) (U j) : ℝ) + ε_d := by linarith only [hreg]
    have hratio_le : (Ws59Subsample.pairLoad r w i j / (m : ℝ) ^ 2) /
        (G.edgeDensity (U i) (U j) : ℝ) ≤ 1 + δ₁ / 4 := by
      rw [div_le_iff₀ hd_pos]
      have hε_le : ε_d ≤ (δ₁ / 4) * (G.edgeDensity (U i) (U j) : ℝ) := by
        have h1 : (δ₁ / 4) * (d₀ / 2) = d₀ * δ₁ / 8 := by ring
        have h2 := mul_le_mul_of_nonneg_left hd_ij (by positivity : 0 ≤ δ₁ / 4)
        linarith only [hε_d_δ₁, h1, h2]
      linarith only [hload_ub, hε_le]
    have hrew : (1 + δ_cnt) * Ws59Subsample.pairLoad r w i j /
        ((G.edgeDensity (U i) (U j) : ℝ) * (m : ℝ) ^ 2) =
        (1 + δ_cnt) * ((Ws59Subsample.pairLoad r w i j / (m : ℝ) ^ 2) /
          (G.edgeDensity (U i) (U j) : ℝ)) := by
      field_simp [hd_pos.ne', hm2_pos.ne']
    have hprod_le : (1 + δ_cnt) * ((Ws59Subsample.pairLoad r w i j / (m : ℝ) ^ 2) /
        (G.edgeDensity (U i) (U j) : ℝ)) ≤ (1 + δ_cnt) * (1 + δ₁ / 4) :=
      mul_le_mul_of_nonneg_left hratio_le (by positivity)
    have hδ₁_le1 : δ₁ ≤ 1 / 4 := min_le_right _ _
    have hfin : (1 + δ_cnt) * (1 + δ₁ / 4) ≤ 1 + δ₁ := by
      have : δ_cnt * (δ₁ / 4) ≤ δ₁ / 4 := by
        have := mul_le_mul_of_nonneg_right hδ_cnt_le1 (by positivity : 0 ≤ δ₁ / 4)
        linarith only [this, hδ₁_pos]
      nlinarith only [hδ_cnt_leδ₁, hδ₁_pos, hδ₁_le1, this]
    linarith only [hsum_le, hrew, hprod_le, hfin]
  -- Check nibble Hypothesis 2: L1 average `∑ v : V, |H.wdeg v - 1| ≤ δ₀ * |V|`.
  have hwdeg_l1 : ∑ v : V, |H.wdeg v - 1| ≤ δ₀ * (Fintype.card V : ℝ) * 1 := by
    rw [mul_one]
    have hV_card_coe : (Fintype.card V : ℝ) = (V_set.card : ℝ) := by
      simp [V]
    have hsum_w : (1 - δ_cnt - (q : ℝ) * (3 * δ_cnt / (d₀ / 2))) *
        (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S) ≤ ∑ x : E, H.weight x := by
      have hsig : ∑ x : E, H.weight x =
          ∑ S ∈ activeSets.attach,
            ((goodHoms_S S.1
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2).card : ℝ) *
              (w S.1 / (D_S S.1
                (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 * (m : ℝ) ^ r)) := by
        change ∑ x : E, weight_fn x = _
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        trans (∑ _f : { f : Fin r → Fin n //
            f ∈ goodHoms_S S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 },
          (w S.1 / (D_S S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 *
            (m : ℝ) ^ r)))
        · exact Finset.sum_congr rfl fun _ _ ↦ rfl
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      rw [hsig]
      have hact_sum : ∑ S ∈ activeSets, w S =
          ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun S hS hnot ↦ ?_
        have hle : ¬ 0 < w S := fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hS, hp⟩)
        have hge : 0 ≤ w S := hw0 S
        linarith only [hle, hge]
      rw [← hact_sum, Finset.mul_sum, ← Finset.sum_attach activeSets]
      refine Finset.sum_le_sum fun ⟨S, hS⟩ _ ↦ ?_
      let hcard : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      have hD_pos : 0 < D_S S hcard := lt_of_lt_of_le (by positivity) (hS_count S hS).1
      have hglb := hgood_lb S hS
      have hwS0 : 0 ≤ w S := hw0 S
      have hmul := mul_le_mul_of_nonneg_right hglb (div_nonneg hwS0 (by positivity) :
        0 ≤ w S / (D_S S hcard * (m : ℝ) ^ r))
      have hsimp : (1 - δ_cnt - (q : ℝ) * (3 * δ_cnt / (d₀ / 2))) * D_S S hcard * (m : ℝ) ^ r *
          (w S / (D_S S hcard * (m : ℝ) ^ r)) =
          (1 - δ_cnt - (q : ℝ) * (3 * δ_cnt / (d₀ / 2))) * w S := by
        have hne : D_S S hcard * (m : ℝ) ^ r ≠ 0 := mul_ne_zero hD_pos.ne' (pow_ne_zero _ hmR_pos.ne')
        field_simp [hne]
      linarith only [hmul, hsimp]
    have hq_sum_w : (1 - 2 * δ₁) * (V_set.card : ℝ) ≤ (q : ℝ) * ∑ x : E, H.weight x := by
      have h1 : 1 - δ₁ ≤ 1 - δ_cnt - (q : ℝ) * (3 * δ_cnt / (d₀ / 2)) := by
        linarith only [hδ_cnt_leδ₁, hδ_cnt_bad, hδ₁_pos]
      have h2 : (1 - δ₁) * ((q : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S) ≤
          (q : ℝ) * ∑ x : E, H.weight x := by
        have hmul := mul_le_mul_of_nonneg_left hsum_w hqR_pos.le
        have hmul2 := mul_le_mul_of_nonneg_right h1 hW_pos.le
        have hmul3 := mul_le_mul_of_nonneg_left hmul2 hqR_pos.le
        linarith only [hmul, hmul3]
      have h3 : (1 - 2 * δ₁) * (1 + ε_d / d₀) ≤ 1 - δ₁ := by
        have hε_ratio : ε_d / d₀ ≤ δ₁ / 8 := (div_le_iff₀ hd₀).mpr (by linarith only [hε_d_δ₁])
        have hδ₁_le1 : δ₁ ≤ 1 / 4 := min_le_right _ _
        have hprod : (1 - 2 * δ₁) * (1 + ε_d / d₀) ≤ (1 - 2 * δ₁) * (1 + δ₁ / 8) :=
          mul_le_mul_of_nonneg_left (by linarith only [hε_ratio]) (by linarith only [hδ₁_le1])
        have hsq : 0 ≤ δ₁ ^ 2 := sq_nonneg δ₁
        nlinarith only [hprod, hsq, hδ₁_pos]
      have h4 : (1 - 2 * δ₁) * (V_set.card : ℝ) ≤
          (1 - 2 * δ₁) * ((1 + ε_d / d₀) * (q : ℝ) *
            (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S)) := by
        have hδ₁_le1 : δ₁ ≤ 1 / 4 := min_le_right _ _
        exact mul_le_mul_of_nonneg_left hV_bounds.2 (by linarith only [hδ₁_le1])
      have h5 : (1 - 2 * δ₁) * ((1 + ε_d / d₀) * (q : ℝ) *
            (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S)) ≤
          (1 - δ₁) * ((q : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S) := by
        have hpos : 0 ≤ (q : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S :=
          mul_nonneg hqR_pos.le hW_pos.le
        have := mul_le_mul_of_nonneg_right h3 hpos
        linarith only [this]
      linarith only [h2, h4, h5]
    calc ∑ v : V, |H.wdeg v - 1|
        ≤ ∑ v : V, (1 + 2 * δ₁ - H.wdeg v) :=
          Finset.sum_le_sum fun v _ ↦ abs_sub_one_le_of_le hδ₁_pos.le (hwdeg_ub v)
      _ = (1 + 2 * δ₁) * (V_set.card : ℝ) - (q : ℝ) * ∑ x : E, H.weight x := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            hV_card_coe, sum_wdeg_eq H, mul_comm (V_set.card : ℝ)]
      _ ≤ (1 + 2 * δ₁) * (V_set.card : ℝ) - (1 - 2 * δ₁) * (V_set.card : ℝ) := by
          linarith only [hq_sum_w]
      _ = 4 * δ₁ * (V_set.card : ℝ) := by ring
      _ ≤ δ₀ * (Fintype.card V : ℝ) := by
          rw [hV_card_coe]
          have hV0 : (0 : ℝ) ≤ (V_set.card : ℝ) := Nat.cast_nonneg _
          have := mul_le_mul_of_nonneg_right (by linarith only [hδ₁_le] : 4 * δ₁ ≤ δ₀) hV0
          exact this
  -- Helper: `(K : ℝ) ^ r / ((d₀ / 2) ^ q * (m : ℝ)) ≤ σ₀`.
  have hKm_σ₀ : ((K : ℝ) ^ r + 1) / ((d₀ / 2) ^ q * (m : ℝ)) ≤ σ₀ := by
    have hm_ceil : ((K : ℝ) ^ r + 1) / (σ₀ * (d₀ / 2) ^ q) ≤ (m : ℝ) := by
      have h1 : Nat.ceil (((K : ℝ) ^ r + 1) / (σ₀ * (d₀ / 2) ^ q)) ≤ m :=
        le_trans (le_max_right _ _) hm
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hden1 : 0 < σ₀ * (d₀ / 2) ^ q := by positivity
    have hden2 : 0 < (d₀ / 2) ^ q * (m : ℝ) := by positivity
    rw [div_le_iff₀ hden2]
    have hmul := (div_le_iff₀ hden1).mp hm_ceil
    linarith only [hmul]
  -- Helper: `w S ≤ m²` for every `S ∈ activeSets`.
  have hwS_le_m2 : ∀ S ∈ activeSets, w S ≤ (m : ℝ) ^ 2 := by
    intro S hS
    have hcard : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have h2le : 1 < S.card := by omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h2le
    have hle_load : w S ≤ Ws59Subsample.pairLoad r w i j := by
      unfold Ws59Subsample.pairLoad
      exact Finset.single_le_sum (f := w) (fun T _ ↦ hw0 T)
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, hi, hj⟩)
    exact hle_load.trans (hw_le_m2 i j hij)
  -- Check nibble Hypothesis 3: max codegree `H.wcodeg u v ≤ σ₀` for `u ≠ v`.
  have hwcodeg_ub : ∀ u v : V, u ≠ v → H.wcodeg u v ≤ σ₀ * 1 := by
    intro u v huv
    rw [mul_one]
    have hu_mem := Finset.mem_filter.mp u.2
    have hv_mem := Finset.mem_filter.mp v.2
    rcases hu_mem.2 with ⟨iu, ju, hiu_ju, _, u₁, hu₁, u₂, hu₂, hueq⟩
    rcases hv_mem.2 with ⟨iv, jv, hiv_jv, _, v₁, hv₁, v₂, hv₂, hveq⟩
    have huv_ne_sym : s(u₁, u₂) ≠ s(v₁, v₂) := fun h ↦ huv (Subtype.ext (by rw [hueq, hveq, h]))
    -- Group `x : E` containing both `u` and `v` by `S ∈ activeSets`.
    have hsum_sig : H.wcodeg u v =
        ∑ S ∈ activeSets.attach,
          ∑ f ∈ (goodHoms_S S.1
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2).attach,
            if u ∈ H.verts ⟨S, f⟩ ∧ v ∈ H.verts ⟨S, f⟩ then H.weight ⟨S, f⟩ else 0 := by
      unfold Ws59Nibble.WHypergraph.wcodeg
      rw [Finset.sum_filter]
      change ∑ x : E, (if u ∈ H.verts x ∧ v ∈ H.verts x then H.weight x else 0) = _
      rw [Fintype.sum_sigma]
      rfl
    rw [hsum_sig]
    have hterm_S : ∀ S ∈ activeSets.attach,
        (∑ f ∈ (goodHoms_S S.1
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2).attach,
            if u ∈ H.verts ⟨S, f⟩ ∧ v ∈ H.verts ⟨S, f⟩ then H.weight ⟨S, f⟩ else 0) ≤
          1 / ((d₀ / 2) ^ q * (m : ℝ)) := by
      intro ⟨S, hS⟩ _
      let hcard : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      let hits := (goodHoms_S S hcard).attach.filter
        (fun f ↦ u ∈ H.verts ⟨⟨S, hS⟩, f⟩ ∧ v ∈ H.verts ⟨⟨S, hS⟩, f⟩)
      rw [← Finset.sum_filter]
      have hconst : ∑ f ∈ hits, H.weight ⟨⟨S, hS⟩, f⟩ =
          (hits.card : ℝ) * (w S / (D_S S hcard * (m : ℝ) ^ r)) := by
        trans (∑ _f ∈ hits, (w S / (D_S S hcard * (m : ℝ) ^ r)))
        · exact Finset.sum_congr rfl fun _ _ ↦ rfl
        · rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      by_cases hhits0 : hits.card = 0
      · rw [hhits0, Nat.cast_zero, zero_mul]; positivity
      · -- At least 3 distinct vertices among `{u₁, u₂, v₁, v₂}` are fixed by every `f ∈ hits`!
        have hhits_ne : hits.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hhits0)
        have hu12_ne : u₁ ≠ u₂ := by
          have := hu_mem.1; rw [hueq, SimpleGraph.mem_edgeFinset] at this; exact this.ne
        have hv12_ne : v₁ ≠ v₂ := by
          have := hv_mem.1; rw [hveq, SimpleGraph.mem_edgeFinset] at this; exact this.ne
        -- Pick a third vertex `w₃ ∈ {v₁, v₂}` distinct from both `u₁` and `u₂`.
        have hex3 : ∃ w₃ : Fin n, ∃ iw₃ : Fin K, w₃ ∈ U iw₃ ∧ w₃ ≠ u₁ ∧ w₃ ≠ u₂ ∧
            (w₃ = v₁ ∨ w₃ = v₂) := by
          by_cases h1 : v₁ ≠ u₁ ∧ v₁ ≠ u₂
          · exact ⟨v₁, iv, hv₁, h1.1, h1.2, Or.inl rfl⟩
          · by_cases h2 : v₂ ≠ u₁ ∧ v₂ ≠ u₂
            · exact ⟨v₂, jv, hv₂, h2.1, h2.2, Or.inr rfl⟩
            · exfalso
              push Not at h1 h2
              by_cases hv1u1 : v₁ = u₁
              · have hv2u2 : v₂ = u₂ := by
                  by_cases hv2u1 : v₂ = u₁
                  · exact (hv12_ne (hv1u1.trans hv2u1.symm)).elim
                  · exact h2 hv2u1
                exact huv_ne_sym (by rw [hv1u1, hv2u2])
              · have hv1u2 : v₁ = u₂ := h1 hv1u1
                have hv2u1 : v₂ = u₁ := by
                  by_contra hne
                  exact hv12_ne (hv1u2.trans (h2 hne).symm)
                exact huv_ne_sym (by rw [hv1u2, hv2u1, Sym2.eq_swap])
        rcases hex3 with ⟨w₃, iw₃, hw₃, hw₃u1, hw₃u2, hw₃v⟩
        rcases hhits_ne with ⟨f₀, hf₀⟩
        have hmem_im : ∀ f ∈ hits, ∀ x ∈ ({u₁, u₂, w₃} : Finset (Fin n)),
            ∃ a : Fin r, f.1 a = x := by
          intro f hf x hx
          have hfv := (Finset.mem_filter.mp hf).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · rcases (Finset.mem_filter.mp hfv.1).2 with ⟨a, b, _, heq⟩
            rw [hueq] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact ⟨a, h1.symm⟩
            · exact ⟨b, h1.symm⟩
          · rcases (Finset.mem_filter.mp hfv.1).2 with ⟨a, b, _, heq⟩
            rw [hueq] at heq
            rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact ⟨b, h2.symm⟩
            · exact ⟨a, h2.symm⟩
          · rcases (Finset.mem_filter.mp hfv.2).2 with ⟨a, b, _, heq⟩
            rw [hveq] at heq
            rcases hw₃v with rfl | rfl
            · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact ⟨a, h1.symm⟩
              · exact ⟨b, h1.symm⟩
            · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact ⟨b, h2.symm⟩
              · exact ⟨a, h2.symm⟩
        -- Extract the 3 indices `a₁, a₂, a₃ : Fin r` from `f₀`; every `f ∈ hits` MUST use the
        -- SAME 3 indices (by disjointness of parts `U i`)!
        obtain ⟨a₁, ha₁⟩ := hmem_im f₀ hf₀ u₁ (by simp)
        obtain ⟨a₂, ha₂⟩ := hmem_im f₀ hf₀ u₂ (by simp)
        obtain ⟨a₃, ha₃⟩ := hmem_im f₀ hf₀ w₃ (by simp)
        have h12 : a₁ ≠ a₂ := fun h ↦ hu12_ne (ha₁.symm.trans (h ▸ ha₂))
        have h13 : a₁ ≠ a₃ := fun h ↦ hw₃u1.symm (ha₁.symm.trans (h ▸ ha₃))
        have h23 : a₂ ≠ a₃ := fun h ↦ hw₃u2.symm (ha₂.symm.trans (h ▸ ha₃))
        have hf₀_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp f₀.2).1).1
        have hall_fix : ∀ f ∈ hits, f.1 a₁ = u₁ ∧ f.1 a₂ = u₂ ∧ f.1 a₃ = w₃ := by
          intro f hf
          have hf_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp f.2).1).1
          obtain ⟨b₁, hb₁⟩ := hmem_im f hf u₁ (by simp)
          obtain ⟨b₂, hb₂⟩ := hmem_im f hf u₂ (by simp)
          obtain ⟨b₃, hb₃⟩ := hmem_im f hf w₃ (by simp)
          have eq1 : b₁ = a₁ := (ordS S hcard).injective (Subtype.ext
            (hpart_unique (hf_pi b₁) (hb₁.symm ▸ ha₁ ▸ hf₀_pi a₁)))
          have eq2 : b₂ = a₂ := (ordS S hcard).injective (Subtype.ext
            (hpart_unique (hf_pi b₂) (hb₂.symm ▸ ha₂ ▸ hf₀_pi a₂)))
          have eq3 : b₃ = a₃ := (ordS S hcard).injective (Subtype.ext
            (hpart_unique (hf_pi b₃) (hb₃.symm ▸ ha₃ ▸ hf₀_pi a₃)))
          exact ⟨eq1 ▸ hb₁, eq2 ▸ hb₂, eq3 ▸ hb₃⟩
        have hhits_le : hits.card ≤ m ^ (r - 3) := by
          have hinj : hits.card ≤ ((Fintype.piFinset (U_S S hcard)).filter
              (fun f ↦ f a₁ = u₁ ∧ f a₂ = u₂ ∧ f a₃ = w₃)).card := by
            refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
            intro f hf
            exact Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp f.2).1).1, hall_fix f hf⟩
          exact hinj.trans (card_piFinset_fix_three_le (U_S S hcard) (fun a ↦ hU_card _)
            a₁ a₂ a₃ h12 h13 h23 u₁ u₂ w₃)
        have hhitsR : (hits.card : ℝ) ≤ (m : ℝ) ^ (r - 3) := by exact_mod_cast hhits_le
        have hD_lb : (d₀ / 2) ^ q ≤ D_S S hcard := (hS_count S hS).1
        have hD_pos : 0 < D_S S hcard := lt_of_lt_of_le (by positivity) hD_lb
        have hw_le : w S / (D_S S hcard * (m : ℝ) ^ r) ≤
            (m : ℝ) ^ 2 / ((d₀ / 2) ^ q * (m : ℝ) ^ r) := by
          exact div_le_div₀ (by positivity) (hwS_le_m2 S hS) (by positivity)
            (mul_le_mul_of_nonneg_right hD_lb (by positivity))
        have hmul := mul_le_mul hhitsR hw_le (div_nonneg (hw0 S) (by positivity)) (by positivity)
        have hpow : (m : ℝ) ^ r = (m : ℝ) ^ (r - 3) * (m : ℝ) ^ 2 * (m : ℝ) := by
          have : (r - 3) + 2 + 1 = r := by omega
          calc (m : ℝ) ^ r = (m : ℝ) ^ ((r - 3) + 2 + 1) := by rw [this]
            _ = (m : ℝ) ^ (r - 3) * (m : ℝ) ^ 2 * (m : ℝ) := by rw [pow_add, pow_add, pow_one]
        have hsimp : (m : ℝ) ^ (r - 3) * ((m : ℝ) ^ 2 / ((d₀ / 2) ^ q * (m : ℝ) ^ r)) =
            1 / ((d₀ / 2) ^ q * (m : ℝ)) := by
          rw [hpow]
          have h1 : (m : ℝ) ^ (r - 3) ≠ 0 := pow_ne_zero _ hmR_pos.ne'
          have h2 : (d₀ / 2) ^ q ≠ 0 := by positivity
          field_simp [h1, hmR_pos.ne', h2]
        linarith only [hmul, hsimp]
    have hact_card : (activeSets.card : ℝ) ≤ (K : ℝ) ^ r := by
      have h1 : activeSets.card ≤ ((Finset.univ : Finset (Fin K)).powersetCard r).card :=
        Finset.card_filter_le _ _
      have h2 : ((Finset.univ : Finset (Fin K)).powersetCard r).card = K.choose r := by simp
      have h3 : K.choose r ≤ K ^ r := Nat.choose_le_pow K r
      exact_mod_cast h1.trans (h2 ▸ h3)
    calc _ ≤ ∑ _S ∈ activeSets.attach, (1 / ((d₀ / 2) ^ q * (m : ℝ))) :=
          Finset.sum_le_sum hterm_S
      _ = (activeSets.card : ℝ) / ((d₀ / 2) ^ q * (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one_div]
      _ ≤ ((K : ℝ) ^ r + 1) / ((d₀ / 2) ^ q * (m : ℝ)) := by
          exact div_le_div_of_nonneg_right (by linarith only [hact_card]) (by positivity)
      _ ≤ σ₀ := hKm_σ₀
  -- Check nibble Hypothesis 4: max edge weight `H.weight x ≤ σ₀`.
  have hweight_ub : ∀ x : E, H.weight x ≤ σ₀ * 1 := by
    intro ⟨⟨S, hS⟩, ⟨f, hf⟩⟩
    rw [mul_one]
    let hcard : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hD_lb : (d₀ / 2) ^ q ≤ D_S S hcard := (hS_count S hS).1
    have h1 : H.weight ⟨⟨S, hS⟩, ⟨f, hf⟩⟩ ≤ (m : ℝ) ^ 2 / ((d₀ / 2) ^ q * (m : ℝ) ^ r) :=
      div_le_div₀ (by positivity) (hwS_le_m2 S hS) (by positivity)
        (mul_le_mul_of_nonneg_right hD_lb (by positivity))
    have hpow : (m : ℝ) ^ 2 * (m : ℝ) ≤ (m : ℝ) ^ r := by
      have h3 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ r := pow_le_pow_right₀ (by exact_mod_cast hm1) hr
      linarith only [h3, (by ring : (m : ℝ) ^ 2 * (m : ℝ) = (m : ℝ) ^ 3)]
    have h2 : (m : ℝ) ^ 2 / ((d₀ / 2) ^ q * (m : ℝ) ^ r) ≤ 1 / ((d₀ / 2) ^ q * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (d₀ / 2) ^ q)
      linarith only [hmul]
    have h3 : 1 / ((d₀ / 2) ^ q * (m : ℝ)) ≤ ((K : ℝ) ^ r + 1) / ((d₀ / 2) ^ q * (m : ℝ)) :=
      div_le_div_of_nonneg_right
        (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) K) r] : (1 : ℝ) ≤ (K : ℝ) ^ r + 1)
        (by positivity)
    exact h1.trans (h2.trans (h3.trans hKm_σ₀))
  -- Apply `Ws59Nibble.weighted_rodl_nibble` with `D = 1`!
  obtain ⟨M_E, hM_disj, hM_card⟩ :=
    hnibble V E H (1 : ℝ) zero_lt_one
      (fun v ↦ by rw [mul_one]; linarith only [hwdeg_ub v, hδ₁_le, hδ₀])
      hwdeg_l1 hwcodeg_ub hweight_ub
  -- Map each `x = ⟨⟨S, hS⟩, ⟨f, hf⟩⟩ ∈ M_E` to the `r`-clique `Finset.univ.image f`.
  let cliqueOf : E → Finset (Fin n) := fun x ↦ Finset.univ.image x.2.1
  have hclique_inj : Function.Injective cliqueOf := by
    intro ⟨⟨S₁, hS₁⟩, ⟨f₁, hf₁⟩⟩ ⟨⟨S₂, hS₂⟩, ⟨f₂, hf₂⟩⟩ heq
    let hc₁ : S₁.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).2
    let hc₂ : S₂.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).2
    have hpi₁ := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).1
    have hpi₂ := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).1
    dsimp only [cliqueOf] at heq
    have hS_eq : S₁ = S₂ := by
      ext i
      constructor
      · intro hi
        let a := (ordS S₁ hc₁).symm ⟨i, hi⟩
        have hmem : f₁ a ∈ Finset.univ.image f₂ := heq ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ a)
        rcases Finset.mem_image.mp hmem with ⟨b, _, hfb⟩
        have hi_eq : i = (ordS S₂ hc₂ b).1 := by
          have ha_mem : f₁ a ∈ U i := by simpa [U_S, a] using hpi₁ a
          exact hpart_unique ha_mem (hfb ▸ hpi₂ b)
        exact hi_eq ▸ (ordS S₂ hc₂ b).2
      · intro hi
        let b := (ordS S₂ hc₂).symm ⟨i, hi⟩
        have hmem : f₂ b ∈ Finset.univ.image f₁ := heq.symm ▸ Finset.mem_image_of_mem f₂ (Finset.mem_univ b)
        rcases Finset.mem_image.mp hmem with ⟨a, _, hfa⟩
        have hi_eq : i = (ordS S₁ hc₁ a).1 := by
          have hb_mem : f₂ b ∈ U i := by simpa [U_S, b] using hpi₂ b
          exact hpart_unique hb_mem (hfa ▸ hpi₁ a)
        exact hi_eq ▸ (ordS S₁ hc₁ a).2
    subst hS_eq
    have hf_eq : f₁ = f₂ := by
      funext a
      have hmem : f₁ a ∈ Finset.univ.image f₂ := heq ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ a)
      rcases Finset.mem_image.mp hmem with ⟨b, _, hfb⟩
      have hab : b = a := (ordS S₁ hc₁).injective (Subtype.ext (hpart_unique (hpi₂ b) (hfb ▸ hpi₁ a)))
      exact (hab ▸ hfb).symm
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hf_eq))
  let M : Finset (Finset (Fin n)) := M_E.image cliqueOf
  refine ⟨M, ?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨⟨⟨S, hS⟩, ⟨f, hf⟩⟩, _, rfl⟩
    let hcard : S.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hf_hom := Finset.mem_filter.mp (Finset.mem_filter.mp hf).1
    have hf_pi := Fintype.mem_piFinset.mp hf_hom.1
    have hf_inj : Function.Injective f := fun a b hab ↦
      (ordS S hcard).injective (Subtype.ext (hpart_unique (hf_pi a) (hab ▸ hf_pi b)))
    refine ⟨by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin], ?_⟩
    intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_image] at hu hv
    rcases hu with ⟨a, _, rfl⟩
    rcases hv with ⟨b, _, rfl⟩
    exact hf_hom.2 a b (by simpa using fun h ↦ huv (congrArg f h))
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨x₂, hx₂, rfl⟩
    have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg cliqueOf h)
    have hdisj_v := hM_disj x₁ hx₁ x₂ hx₂ hxne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he₁ he₂
    induction e using Sym2.ind with
    | h u v =>
      rcases Finset.mem_image.mp (he₁.2 u (by simp)) with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp (he₁.2 v (by simp)) with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp (he₂.2 (x₁.2.1 a₁) (by simp)) with ⟨a₂, _, ha₂⟩
      rcases Finset.mem_image.mp (he₂.2 (x₁.2.1 b₁) (by simp)) with ⟨b₂, _, hb₂⟩
      have hab₁ : a₁ ≠ b₁ := fun h ↦ he₁.1.ne (congrArg x₁.2.1 h)
      have hab₂ : a₂ ≠ b₂ := fun h ↦ he₁.1.ne (ha₂.symm.trans (by rw [h, hb₂]))
      let ev : V := ⟨s(x₁.2.1 a₁, x₁.2.1 b₁), hedge_in_V x₁ a₁ b₁ hab₁⟩
      have hev₁ : ev ∈ H.verts x₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₁, b₁, hab₁, rfl⟩
      have hev₂ : ev ∈ H.verts x₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₂, b₂, hab₂, by rw [ha₂, hb₂]⟩
      exact Finset.disjoint_left.mp hdisj_v hev₁ hev₂
  · -- Cardinality bound: `M.card = M_E.card ≥ (1 - ζ/4) * |V| / q ≥ (1 - ζ) * ∑ w S`.
    have hM_eq : (M.card : ℝ) = (M_E.card : ℝ) := by
      exact_mod_cast Finset.card_image_of_injective M_E hclique_inj
    rw [hM_eq]
    have hV_coe : (Fintype.card V : ℝ) = (V_set.card : ℝ) := by simp [V]
    rw [hV_coe] at hM_card
    have hε_ζ : ε_d / d₀ ≤ ζ / 8 := (div_le_iff₀ hd₀).mpr (by linarith only [hε_d_ζ])
    by_cases hζ1 : 1 ≤ ζ
    · have h0 : (0 : ℝ) ≤ (M_E.card : ℝ) := Nat.cast_nonneg _
      have hneg : (1 - ζ) * (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hζ1]) hW_pos.le
      linarith only [h0, hneg]
    · push Not at hζ1
      have hprod : (1 - ζ) ≤ (1 - ζ / 4) * (1 - ε_d / d₀) := by
        have h1 : (1 - ζ / 4) * (1 - ζ / 8) ≤ (1 - ζ / 4) * (1 - ε_d / d₀) :=
          mul_le_mul_of_nonneg_left (by linarith only [hε_ζ]) (by linarith only [hζ1])
        have hsq : 0 ≤ ζ ^ 2 := sq_nonneg ζ
        nlinarith only [h1, hsq, hζ]
      have hdiv_V : (1 - ε_d / d₀) * (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S) ≤
          (V_set.card : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hqR_pos]
        linarith only [hV_bounds.1]
      have hstep : (1 - ζ / 4) * ((1 - ε_d / d₀) *
          (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S)) ≤
          (1 - ζ / 4) * (V_set.card : ℝ) / (q : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hdiv_V (by linarith only [hζ1] : 0 ≤ 1 - ζ / 4)
        linarith only [h1, (by ring : (1 - ζ / 4) * ((V_set.card : ℝ) / (q : ℝ)) =
          (1 - ζ / 4) * (V_set.card : ℝ) / (q : ℝ))]
      have hstep2 : (1 - ζ) * (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S) ≤
          (1 - ζ / 4) * ((1 - ε_d / d₀) *
            (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S)) := by
        have := mul_le_mul_of_nonneg_right hprod hW_pos.le
        linarith only [this]
      linarith only [hstep2, hstep, hM_card]

end Ws59KrPack
