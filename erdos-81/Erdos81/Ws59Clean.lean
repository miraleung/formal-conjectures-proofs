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
public import Erdos81.Ws59Dirac
public import Erdos81.Ws59Dual
public import Erdos81.Ws59Partition

/-!
# Chordal Stability Cleaning (`s = 0` Lemma 5.1)

This module bridges chordal graphs (`Ws59Dirac`) with the hereditary PEO interface of `Ws59Dual`,
and implements the `s = 0` (exact chordal) cleaning step of Lemma 5.1 from Okechukwu (2026):
given a large chordal graph with minimum degree at least `n / 3` and a near-extremal clique
`A` of size `≈ n / 3` having at most `ε n²` missing cross-edges and exterior edges, we refine
`A` into a clique `C = A₀ ∪ U` and complement `R = V \ C` satisfying all hypotheses of
`Ws59Partition.lemma_4_2`, yielding a clique edge partition of size at most
`n² / 6 + n / 6 + 1 / 24`.
-/

@[expose] public section

namespace Ws59Clean

open SimpleGraph Finset

/- ### Bridge: Chordal graphs have hereditary PEOs -/

/-- Every chordal graph on `Fin n` satisfies `Ws59Dual.HasHereditaryPEO`. -/
theorem hasHereditaryPEO_of_isChordal {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.IsChordal) :
    Ws59Dual.HasHereditaryPEO G := by
  classical
  intro S C hCS hC
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let emb : Fin S.card ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  let G' : SimpleGraph (Fin S.card) := G.comap emb
  have hG' : G'.IsChordal := Ws59Dirac.isChordal_comap hG emb
  let C' : Finset (Fin S.card) := Finset.univ.filter (fun x ↦ (e x : Fin n) ∈ C)
  have hC'_img : C'.image emb = C := by
    ext y
    simp only [Finset.mem_image, C', Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hyC
      refine ⟨e.symm ⟨y, hCS hyC⟩, ?_, ?_⟩
      · simpa using hyC
      · simp
  have hC'_card : C'.card = C.card := by
    rw [← hC'_img, Finset.card_image_of_injective _ emb.injective]
  have hC'_clq : G'.IsClique (C' : Set (Fin S.card)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, C', Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hC hx hy (emb.injective.ne hxy)
  obtain ⟨π', hπ'C, hπ'clq⟩ := Ws59Dirac.exists_peo_ending_in_clique hG' C' hC'_clq
  refine ⟨π'.trans e, ?_, ?_⟩
  · intro i
    have hmem : (e (π' i) : Fin n) ∈ C ↔ π' i ∈ C' := by simp [C']
    simpa [Equiv.trans_apply, hC'_card, hmem] using hπ'C i
  · intro i u hu v hv huv
    rcases hu with ⟨j₁, hj₁, rfl, hadj₁⟩
    rcases hv with ⟨j₂, hj₂, rfl, hadj₂⟩
    have hne' : π' j₁ ≠ π' j₂ := fun h ↦ huv (congrArg (fun x ↦ (e x : Fin n)) h)
    exact hπ'clq i ⟨j₁, hj₁, rfl, hadj₁⟩ ⟨j₂, hj₂, rfl, hadj₂⟩ hne'

/- ### Graph counting helpers -/

/-- Swapping the double sum for `missingCross G A`. -/
private lemma missingCross_eq_sum_left {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) :
    Ws59Dual.missingCross G A =
      ∑ a ∈ A, ((Finset.univ \ A).filter (fun x ↦ ¬ G.Adj a x)).card := by
  unfold Ws59Dual.missingCross
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hiff : ¬ G.Adj x a ↔ ¬ G.Adj a x := not_congr (G.adj_comm x a)
  simp [hiff]

/-- Every clique `K ⊆ S` contributes `K.card * (K.card - 1) / 2` edges to `edgesIn G S`. -/
private lemma clique_choose_two_le_edgesIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S K : Finset (Fin n)) (hKS : K ⊆ S) (hK : G.IsClique (K : Set (Fin n))) :
    K.card * (K.card - 1) ≤ 2 * (Ws59Dual.edgesIn G S).card := by
  have hsub : K.offDiag.image (fun p : Fin n × Fin n ↦ s(p.1, p.2)) ⊆ Ws59Dual.edgesIn G S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_offDiag] at hab
    simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨hK hab.1 hab.2.1 hab.2.2, fun v hv ↦ ?_⟩
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact hKS hab.1
    · exact hKS hab.2.1
  have hfiber : K.offDiag.card ≤ 2 * (K.offDiag.image (fun p : Fin n × Fin n ↦ s(p.1, p.2))).card := by
    rw [Finset.card_eq_sum_card_image (fun p : Fin n × Fin n ↦ s(p.1, p.2)) K.offDiag]
    calc ∑ e ∈ K.offDiag.image (fun p : Fin n × Fin n ↦ s(p.1, p.2)),
            (K.offDiag.filter (fun p ↦ s(p.1, p.2) = e)).card
        ≤ ∑ _e ∈ K.offDiag.image (fun p : Fin n × Fin n ↦ s(p.1, p.2)), 2 := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, _, rfl⟩
          have hsub2 : K.offDiag.filter (fun p : Fin n × Fin n ↦ s(p.1, p.2) = s(a, b)) ⊆
              {(a, b), (b, a)} := by
            intro ⟨x, y⟩ hxy
            rw [Finset.mem_filter] at hxy
            rcases Sym2.eq_iff.mp hxy.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          exact (Finset.card_le_card hsub2).trans (Finset.card_le_two)
      _ = 2 * (K.offDiag.image (fun p : Fin n × Fin n ↦ s(p.1, p.2))).card := by
          simp [mul_comm]
  have hoff : K.offDiag.card = K.card * (K.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hle := Finset.card_le_card hsub
  omega

/-- Handshaking bound: `∑ x ∈ S, (S.filter (G.Adj x)).card ≤ 2 * (edgesIn G S).card`. -/
private lemma sum_deg_in_le_two_edgesIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    ∑ x ∈ S, (S.filter (G.Adj x)).card ≤ 2 * (Ws59Dual.edgesIn G S).card := by
  let P : Finset (Fin n × Fin n) := (S ×ˢ S).filter (fun p ↦ G.Adj p.1 p.2)
  have hP_card : P.card = ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    have hbij : P.card = (S.sigma (fun x ↦ S.filter (G.Adj x))).card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp
        simp [Finset.mem_sigma, hp.1.1, hp.1.2, hp.2]
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        cases h; rfl
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp
        exact ⟨(a, b), by simp [P, hp.1, hp.2.1, hp.2.2], rfl⟩
    rw [hbij, Finset.card_sigma]
  have hsub : P.image (fun p : Fin n × Fin n ↦ s(p.1, p.2)) ⊆ Ws59Dual.edgesIn G S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_product] at hab
    simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨hab.2, fun v hv ↦ ?_⟩
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact hab.1.1
    · exact hab.1.2
  have hfiber : P.card ≤ 2 * (P.image (fun p : Fin n × Fin n ↦ s(p.1, p.2))).card := by
    rw [Finset.card_eq_sum_card_image (fun p : Fin n × Fin n ↦ s(p.1, p.2)) P]
    calc ∑ e ∈ P.image (fun p : Fin n × Fin n ↦ s(p.1, p.2)),
            (P.filter (fun p ↦ s(p.1, p.2) = e)).card
        ≤ ∑ _e ∈ P.image (fun p : Fin n × Fin n ↦ s(p.1, p.2)), 2 := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, _, rfl⟩
          have hsub2 : P.filter (fun p : Fin n × Fin n ↦ s(p.1, p.2) = s(a, b)) ⊆
              {(a, b), (b, a)} := by
            intro ⟨x, y⟩ hxy
            rw [Finset.mem_filter] at hxy
            rcases Sym2.eq_iff.mp hxy.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          exact (Finset.card_le_card hsub2).trans Finset.card_le_two
      _ = 2 * (P.image (fun p : Fin n × Fin n ↦ s(p.1, p.2))).card := by
          simp [mul_comm]
  have hle := Finset.card_le_card hsub
  omega

/-- Edges in `S ∪ B` exceed edges in `S` by at most `B.card * n`. -/
private lemma edgesIn_union_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S B : Finset (Fin n)) :
    (Ws59Dual.edgesIn G (S ∪ B)).card ≤ (Ws59Dual.edgesIn G S).card + B.card * n := by
  have hsub : Ws59Dual.edgesIn G (S ∪ B) ⊆
      Ws59Dual.edgesIn G S ∪ (B ×ˢ (Finset.univ : Finset (Fin n))).image
        (fun p : Fin n × Fin n ↦ s(p.1, p.2)) := by
    intro e he
    simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | h a b =>
      have ha := Finset.mem_union.mp (he.2 a (by simp))
      have hb := Finset.mem_union.mp (he.2 b (by simp))
      by_cases haS : a ∈ S
      · by_cases hbS : b ∈ S
        · apply Finset.mem_union_left
          simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          refine ⟨he.1, fun v hv ↦ ?_⟩
          simp only [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> assumption
        · have hbB : b ∈ B := hb.resolve_left hbS
          apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨(b, a), Finset.mem_product.mpr ⟨hbB, Finset.mem_univ a⟩, ?_⟩
          exact Sym2.eq_swap
      · have haB : a ∈ B := ha.resolve_left haS
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨haB, Finset.mem_univ b⟩, rfl⟩
  calc (Ws59Dual.edgesIn G (S ∪ B)).card
      ≤ (Ws59Dual.edgesIn G S ∪ (B ×ˢ (Finset.univ : Finset (Fin n))).image
          (fun p : Fin n × Fin n ↦ s(p.1, p.2))).card := Finset.card_le_card hsub
    _ ≤ (Ws59Dual.edgesIn G S).card +
          ((B ×ˢ (Finset.univ : Finset (Fin n))).image
            (fun p : Fin n × Fin n ↦ s(p.1, p.2))).card := Finset.card_union_le _ _
    _ ≤ (Ws59Dual.edgesIn G S).card + (B ×ˢ (Finset.univ : Finset (Fin n))).card :=
          Nat.add_le_add_left Finset.card_image_le _
    _ = (Ws59Dual.edgesIn G S).card + B.card * n := by simp

/-- The induced subgraph `G.induce R` has the same number of edges as `edgesIn G R`. -/
private lemma card_edgeFinset_induce_le_edgesIn {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (R : Finset (Fin n)) :
    (G.induce (R : Set (Fin n))).edgeFinset.card ≤ (Ws59Dual.edgesIn G R).card := by
  let f : Sym2 R → Sym2 (Fin n) := Sym2.map Subtype.val
  have hfinj : Function.Injective f := Sym2.map.injective Subtype.val_injective
  rw [← Finset.card_image_of_injective _ hfinj]
  refine Finset.card_le_card fun e he ↦ ?_
  rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
  induction e' using Sym2.ind with
  | h a b =>
    rw [SimpleGraph.mem_edgeFinset] at he'
    simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset, f, Sym2.map_mk]
    refine ⟨he', fun v hv ↦ ?_⟩
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact a.2
    · exact b.2

/-- If `x, y` are distinct non-adjacent vertices in a chordal graph and their common neighborhood
inside `R₀` has size exceeding the clique number bound `ω` of `G[R₀]`, we reach a contradiction. -/
private lemma adj_of_large_common_nhd {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.IsChordal) (R₀ : Finset (Fin n)) (ω : ℕ)
    (hω : ∀ K ⊆ R₀, G.IsClique (K : Set (Fin n)) → K.card ≤ ω)
    {x y : Fin n} (hxy : x ≠ y)
    (hbig : ω < (R₀.filter (fun z ↦ G.Adj x z ∧ G.Adj y z)).card) :
    G.Adj x y := by
  by_contra hnxy
  let S := R₀.filter (fun z ↦ G.Adj x z ∧ G.Adj y z)
  have hnotclq : ¬ G.IsClique (S : Set (Fin n)) := fun hclq ↦
    not_lt_of_ge (hω S (Finset.filter_subset _ _) hclq) hbig
  simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, not_forall, exists_prop] at hnotclq
  rcases hnotclq with ⟨z₁, hz₁, z₂, hz₂, hzne, hnz⟩
  have hz₁' := (Finset.mem_filter.mp hz₁).2
  have hz₂' := (Finset.mem_filter.mp hz₂).2
  exact Ws59Dirac.isChordal_no_C4 hG hxy hzne hnxy hnz hz₁'.1 hz₂'.1 hz₁'.2 hz₂'.2

/-- Degeneracy of `G.induce R` bounded by any upper bound `ω` on cliques in `R₀ ⊇ R`. -/
private lemma induce_degenerate_of_clique_bound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.IsChordal) (R R₀ : Finset (Fin n)) (hRR₀ : R ⊆ R₀) (ω : ℕ)
    (hω : ∀ K ⊆ R₀, G.IsClique (K : Set (Fin n)) → K.card ≤ ω) :
    ∀ S : Finset R, S.Nonempty →
      ∃ v ∈ S, (S.filter ((G.induce (R : Set (Fin n))).Adj v)).card ≤ ω := by
  intro S hSne
  let H := G.induce (R : Set (Fin n))
  have hH_ch : H.IsChordal := Ws59Dirac.isChordal_induce hG (R : Set (Fin n))
  let HS := H.induce (S : Set R)
  have hHS_ch : HS.IsChordal := Ws59Dirac.isChordal_induce hH_ch (S : Set R)
  have : Nonempty S := hSne.coe_sort
  have hclq_HS : ∀ K : Finset S, HS.IsClique (K : Set S) → K.card ≤ ω := by
    intro K hK
    let f : S ↪ Fin n :=
      (Function.Embedding.subtype (· ∈ S)).trans (Function.Embedding.subtype (· ∈ R))
    have hsub : K.image f ⊆ R₀ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      exact hRR₀ y.1.2
    have hK' : G.IsClique ((K.image f : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_image] at ha hb
      rcases ha with ⟨a', ha', rfl⟩
      rcases hb with ⟨b', hb', rfl⟩
      have hne' : a' ≠ b' := fun h ↦ hab (congrArg f h)
      exact hK ha' hb' hne'
    have hcard : (K.image f).card = K.card := Finset.card_image_of_injective _ f.injective
    rw [← hcard]
    exact hω (K.image f) hsub hK'
  obtain ⟨v, hv⟩ := Ws59Dirac.exists_vertex_deg_lt_cliqueNum HS hHS_ch ω hclq_HS
  refine ⟨v.1, v.2, ?_⟩
  have hdeg_eq : (S.filter ((G.induce (R : Set (Fin n))).Adj v.1)).card = HS.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h
      exact congrArg Subtype.val h
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hy⟩, rfl⟩
  omega

/- ### Main `s = 0` Lemma 5.1 theorem -/

/-- **Lemma 5.1 (`s = 0` chordal case)**: a large chordal graph with minimum degree `≥ n / 3`
and a near-extremal clique `A` (`|A| ≈ n / 3`, `missingCross G A + e(V \ A) ≤ 10⁻¹² n²`)
admits a clique edge partition of size at most `n² / 6 + n / 6 + 1 / 24`. -/
theorem lemma_5_1_s0 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.IsChordal) (hn : 1000000 ≤ n)
    (hδ : ∀ v : Fin n, (n : ℝ) / 3 ≤ (G.degree v : ℝ))
    (A : Finset (Fin n)) (hA_clique : G.IsClique (A : Set (Fin n)))
    (hA_size : |(A.card : ℝ) - (n : ℝ) / 3| ≤ (1 / 1000000000000 : ℝ) * (n : ℝ))
    (hA_def : (Ws59Dual.missingCross G A : ℝ) +
      ((Ws59Dual.edgesIn G (Finset.univ \ A)).card : ℝ) ≤
      (1 / 1000000000000 : ℝ) * (n : ℝ) ^ 2) :
    ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧
      (P.card : ℝ) ≤ (n : ℝ) ^ 2 / 6 + (n : ℝ) / 6 + 1 / 24 := by
  classical
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
  -- Step 1: Trim `A` to `A₀` by removing vertices missing > n / 4000 vertices of `univ \ A`.
  let A₀ : Finset (Fin n) :=
    A.filter (fun a ↦ (((Finset.univ \ A).filter (fun x ↦ ¬ G.Adj a x)).card : ℝ) ≤
      (n : ℝ) / 4000)
  let R₀ : Finset (Fin n) := Finset.univ \ A₀
  have hA₀_sub : A₀ ⊆ A := Finset.filter_subset _ _
  have hA₀_clique : G.IsClique (A₀ : Set (Fin n)) := hA_clique.subset (Finset.coe_subset.mpr hA₀_sub)
  have hA_diff_card : ((A \ A₀).card : ℝ) ≤ (4 / 1000000000 : ℝ) * (n : ℝ) := by
    have hsum : ((A \ A₀).card : ℝ) * ((n : ℝ) / 4000) ≤ (Ws59Dual.missingCross G A : ℝ) := by
      rw [missingCross_eq_sum_left G A, Nat.cast_sum]
      calc ((A \ A₀).card : ℝ) * ((n : ℝ) / 4000)
          = ∑ _a ∈ A \ A₀, ((n : ℝ) / 4000) := by simp
        _ ≤ ∑ a ∈ A \ A₀, (((Finset.univ \ A).filter (fun x ↦ ¬ G.Adj a x)).card : ℝ) := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            rw [Finset.mem_sdiff] at ha
            have hnot : ¬ (((Finset.univ \ A).filter (fun x ↦ ¬ G.Adj a x)).card : ℝ) ≤
                (n : ℝ) / 4000 := fun h ↦ ha.2 (Finset.mem_filter.mpr ⟨ha.1, h⟩)
            linarith
        _ ≤ ∑ a ∈ A, (((Finset.univ \ A).filter (fun x ↦ ¬ G.Adj a x)).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ ↦ Nat.cast_nonneg _)
    have hmc : (Ws59Dual.missingCross G A : ℝ) ≤ (1 / 1000000000000 : ℝ) * (n : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) ≤ ((Ws59Dual.edgesIn G (Finset.univ \ A)).card : ℝ) := Nat.cast_nonneg _
      linarith only [hA_def, h0]
    have hmul : ((A \ A₀).card : ℝ) * (n : ℝ) ≤ ((4 / 1000000000 : ℝ) * (n : ℝ)) * (n : ℝ) := by
      have : ((A \ A₀).card : ℝ) * ((n : ℝ) / 4000) ≤ (1 / 1000000000000 : ℝ) * (n : ℝ) ^ 2 :=
        hsum.trans hmc
      linarith only [this]
    exact le_of_mul_le_mul_right hmul hn_pos
  have hA₀_card_eq : (A₀.card : ℝ) + ((A \ A₀).card : ℝ) = (A.card : ℝ) := by
    have := Finset.card_sdiff_add_card_eq_card hA₀_sub
    have h1 : A₀.card + (A \ A₀).card = A.card := by omega
    exact_mod_cast h1
  have hA₀_size : |(A₀.card : ℝ) - (n : ℝ) / 3| ≤ (5 / 1000000000 : ℝ) * (n : ℝ) := by
    rw [abs_le] at hA_size ⊢
    have h0 : (0 : ℝ) ≤ ((A \ A₀).card : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith only [hA_size.1, hA_size.2, hA₀_card_eq, hA_diff_card, h0, hn_pos]
  have hR₀_card_eq : (A₀.card : ℝ) + (R₀.card : ℝ) = (n : ℝ) := by
    have h : A₀.card + R₀.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A₀)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      change R₀.card + A₀.card = n at this
      omega
    exact_mod_cast h
  have hA₀_miss : ∀ a ∈ A₀, ((R₀.filter (fun x ↦ ¬ G.Adj a x)).card : ℝ) ≤ (n : ℝ) / 4000 := by
    intro a ha
    have heq : R₀.filter (fun x ↦ ¬ G.Adj a x) = (Finset.univ \ A).filter (fun x ↦ ¬ G.Adj a x) := by
      ext x
      simp only [R₀, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxA₀, hna⟩
        refine ⟨fun hxA ↦ ?_, hna⟩
        have hne : a ≠ x := fun h ↦ hxA₀ (h ▸ ha)
        exact hna (hA_clique (hA₀_sub ha) hxA hne)
      · rintro ⟨hxA, hna⟩
        exact ⟨fun hxA₀ ↦ hxA (hA₀_sub hxA₀), hna⟩
    rw [heq]
    exact (Finset.mem_filter.mp ha).2
  -- Edge count and clique number bound inside `R₀`.
  have hR₀_eq_union : R₀ = (Finset.univ \ A) ∪ (A \ A₀) := by
    ext x
    simp only [R₀, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  have heR₀ : ((Ws59Dual.edgesIn G R₀).card : ℝ) ≤ (5 / 1000000000 : ℝ) * (n : ℝ) ^ 2 := by
    have h1 : (Ws59Dual.edgesIn G R₀).card ≤
        (Ws59Dual.edgesIn G (Finset.univ \ A)).card + (A \ A₀).card * n := by
      rw [hR₀_eq_union]
      exact edgesIn_union_le G (Finset.univ \ A) (A \ A₀)
    have h1R : ((Ws59Dual.edgesIn G R₀).card : ℝ) ≤
        ((Ws59Dual.edgesIn G (Finset.univ \ A)).card : ℝ) + ((A \ A₀).card : ℝ) * (n : ℝ) := by
      exact_mod_cast h1
    have h2 : ((Ws59Dual.edgesIn G (Finset.univ \ A)).card : ℝ) ≤
        (1 / 1000000000000 : ℝ) * (n : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (Ws59Dual.missingCross G A : ℝ) := Nat.cast_nonneg _
      linarith only [hA_def, h0]
    have h3 : ((A \ A₀).card : ℝ) * (n : ℝ) ≤ (4 / 1000000000 : ℝ) * (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hA_diff_card hn_pos.le
      linarith only [this]
    linarith only [h1R, h2, h3]
  have hωR₀ : ∀ K ⊆ R₀, G.IsClique (K : Set (Fin n)) → K.card ≤ n / 5000 := by
    intro K hKR₀ hK
    by_contra hgt
    push Not at hgt
    have hK_ge : n / 5000 + 1 ≤ K.card := hgt
    have hK_geR : (n : ℝ) / 5000 ≤ (K.card : ℝ) := by
      have : n ≤ 5000 * K.card := by omega
      have : (n : ℝ) ≤ 5000 * (K.card : ℝ) := by exact_mod_cast this
      linarith only [this]
    have hK_ge200 : 200 ≤ K.card := by omega
    have hchoose : K.card * (K.card - 1) ≤ 2 * (Ws59Dual.edgesIn G R₀).card :=
      clique_choose_two_le_edgesIn G R₀ K hKR₀ hK
    have hchooseR : (K.card : ℝ) * ((K.card : ℝ) - 1) ≤ 2 * ((Ws59Dual.edgesIn G R₀).card : ℝ) := by
      have h1 : ((K.card * (K.card - 1) : ℕ) : ℝ) ≤ ((2 * (Ws59Dual.edgesIn G R₀).card : ℕ) : ℝ) := by
        exact_mod_cast hchoose
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ K.card), Nat.cast_one, Nat.cast_mul,
        Nat.cast_ofNat] at h1
      exact h1
    have hK1 : (n : ℝ) / 10000 ≤ (K.card : ℝ) - 1 := by linarith only [hK_geR, hnR]
    have hprod : ((n : ℝ) / 5000) * ((n : ℝ) / 10000) ≤ (K.card : ℝ) * ((K.card : ℝ) - 1) :=
      mul_le_mul hK_geR hK1 (by linarith only [hn_pos]) (by linarith only [hK_geR, hn_pos])
    have hcontra : (2 / 100000000 : ℝ) * (n : ℝ) ^ 2 ≤ (1 / 100000000 : ℝ) * (n : ℝ) ^ 2 := by
      have hsq : ((n : ℝ) / 5000) * ((n : ℝ) / 10000) = (2 / 100000000 : ℝ) * (n : ℝ) ^ 2 := by ring
      linarith only [hprod, hchooseR, heR₀, hsq]
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    linarith only [hcontra, hn2_pos]
  -- Step 2: `Y₀` = high-`R₀`-degree vertices; every `y ∈ Y₀` is complete to `A₀`.
  let Y₀ : Finset (Fin n) :=
    R₀.filter (fun y ↦ (n : ℝ) / 1000 ≤ ((R₀.filter (fun z ↦ G.Adj y z)).card : ℝ))
  have hY₀_adj : ∀ a ∈ A₀, ∀ y ∈ Y₀, G.Adj a y := by
    intro a ha y hy
    have hyR₀ : y ∈ R₀ := (Finset.mem_filter.mp hy).1
    have hy_deg : (n : ℝ) / 1000 ≤ ((R₀.filter (fun z ↦ G.Adj y z)).card : ℝ) :=
      (Finset.mem_filter.mp hy).2
    have hne : a ≠ y := fun h ↦ (Finset.mem_sdiff.mp hyR₀).2 (h ▸ ha)
    have hsub : R₀.filter (fun z ↦ G.Adj y z) ⊆
        R₀.filter (fun z ↦ G.Adj a z ∧ G.Adj y z) ∪ R₀.filter (fun z ↦ ¬ G.Adj a z) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      by_cases haz : G.Adj a z
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz.1, haz, hz.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz.1, haz⟩)
    have hcard_le : (R₀.filter (fun z ↦ G.Adj y z)).card ≤
        (R₀.filter (fun z ↦ G.Adj a z ∧ G.Adj y z)).card +
          (R₀.filter (fun z ↦ ¬ G.Adj a z)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcard_leR : ((R₀.filter (fun z ↦ G.Adj y z)).card : ℝ) ≤
        ((R₀.filter (fun z ↦ G.Adj a z ∧ G.Adj y z)).card : ℝ) +
          ((R₀.filter (fun z ↦ ¬ G.Adj a z)).card : ℝ) := by exact_mod_cast hcard_le
    have hmiss := hA₀_miss a ha
    have hωR : ((n / 5000 : ℕ) : ℝ) ≤ (n : ℝ) / 5000 := by
      have : 5000 * (n / 5000) ≤ n := Nat.mul_div_le n 5000
      have : (5000 : ℝ) * ((n / 5000 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith only [this]
    have hbigR : ((n / 5000 : ℕ) : ℝ) <
        ((R₀.filter (fun z ↦ G.Adj a z ∧ G.Adj y z)).card : ℝ) := by
      linarith only [hy_deg, hcard_leR, hmiss, hωR, hn_pos]
    have hbig : n / 5000 < (R₀.filter (fun z ↦ G.Adj a z ∧ G.Adj y z)).card := by
      exact_mod_cast hbigR
    exact adj_of_large_common_nhd hG R₀ (n / 5000) hωR₀ hne hbig
  -- Step 3: `U` = near-universal vertices in `R₀`; `U ⊆ Y₀`, `|U| ≤ 2e-8 n`, `C = A₀ ∪ U` clique.
  let U : Finset (Fin n) :=
    R₀.filter (fun x ↦ (R₀.card : ℝ) - (n : ℝ) / 50 < ((R₀.filter (fun z ↦ G.Adj x z)).card : ℝ))
  have hR₀_lb : (3 / 5 : ℝ) * (n : ℝ) ≤ (R₀.card : ℝ) := by
    rw [abs_le] at hA₀_size
    linarith only [hA₀_size.2, hR₀_card_eq, hn_pos]
  have hU_sub_Y₀ : U ⊆ Y₀ := by
    intro x hx
    rw [Finset.mem_filter] at hx
    refine Finset.mem_filter.mpr ⟨hx.1, ?_⟩
    linarith only [hx.2, hR₀_lb, hn_pos]
  have hU_card : (U.card : ℝ) ≤ (2 / 100000000 : ℝ) * (n : ℝ) := by
    have hsum : (U.card : ℝ) * ((n : ℝ) / 2) ≤ 2 * ((Ws59Dual.edgesIn G R₀).card : ℝ) := by
      have hhs : (∑ x ∈ R₀, ((R₀.filter (G.Adj x)).card : ℝ)) ≤
          2 * ((Ws59Dual.edgesIn G R₀).card : ℝ) := by
        exact_mod_cast sum_deg_in_le_two_edgesIn G R₀
      have hU_le_sum : (U.card : ℝ) * ((n : ℝ) / 2) ≤
          ∑ x ∈ U, ((R₀.filter (G.Adj x)).card : ℝ) := by
        calc (U.card : ℝ) * ((n : ℝ) / 2)
            = ∑ _x ∈ U, ((n : ℝ) / 2) := by simp
          _ ≤ ∑ x ∈ U, ((R₀.filter (G.Adj x)).card : ℝ) := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              have hlt := (Finset.mem_filter.mp hx).2
              linarith only [hlt, hR₀_lb, hn_pos]
      have hsub_sum : ∑ x ∈ U, ((R₀.filter (G.Adj x)).card : ℝ) ≤
          ∑ x ∈ R₀, ((R₀.filter (G.Adj x)).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ Nat.cast_nonneg _)
      linarith only [hU_le_sum, hsub_sum, hhs]
    have hmul : (U.card : ℝ) * (n : ℝ) ≤ ((2 / 100000000 : ℝ) * (n : ℝ)) * (n : ℝ) := by
      linarith only [hsum, heR₀]
    exact le_of_mul_le_mul_right hmul hn_pos
  -- Define `C = A₀ ∪ U` and `R = R₀ \ U`.
  let C : Finset (Fin n) := A₀ ∪ U
  let R : Finset (Fin n) := R₀ \ U
  have hdisj_A₀U : Disjoint A₀ U :=
    Finset.disjoint_left.mpr fun x hxA₀ hxU ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxU).1).2 hxA₀
  have hdisj : Disjoint C R := by
    refine Finset.disjoint_left.mpr fun x hxC hxR ↦ ?_
    rw [Finset.mem_sdiff] at hxR
    rcases Finset.mem_union.mp hxC with hxA₀ | hxU
    · exact (Finset.mem_sdiff.mp hxR.1).2 hxA₀
    · exact hxR.2 hxU
  have hcov : C ∪ R = Finset.univ := by
    ext x
    simp only [C, R, R₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    by_cases hxA₀ : x ∈ A₀
    · exact Or.inl (Or.inl hxA₀)
    · by_cases hxU : x ∈ U
      · exact Or.inl (Or.inr hxU)
      · exact Or.inr ⟨hxA₀, hxU⟩
  have hC_clique : G.IsClique (C : Set (Fin n)) := by
    intro u hu v hv huv
    rw [Finset.mem_coe] at hu hv
    rcases Finset.mem_union.mp hu with huA₀ | huU
    · rcases Finset.mem_union.mp hv with hvA₀ | hvU
      · exact hA₀_clique huA₀ hvA₀ huv
      · exact hY₀_adj u huA₀ v (hU_sub_Y₀ hvU)
    · rcases Finset.mem_union.mp hv with hvA₀ | hvU
      · exact (hY₀_adj v hvA₀ u (hU_sub_Y₀ huU)).symm
      · -- Both `u, v ∈ U`: common neighborhood in `R₀` has size `> |R₀| - n/25 > n/5000`.
        have hu_deg := (Finset.mem_filter.mp huU).2
        have hv_deg := (Finset.mem_filter.mp hvU).2
        have hinc : (R₀.filter (G.Adj u)).card + (R₀.filter (G.Adj v)).card ≤
            R₀.card + (R₀.filter (fun z ↦ G.Adj u z ∧ G.Adj v z)).card := by
          have hu_eq : (R₀.filter (G.Adj u)) ∩ (R₀.filter (G.Adj v)) =
              R₀.filter (fun z ↦ G.Adj u z ∧ G.Adj v z) := by
            ext z; simp [and_left_comm, and_assoc]
          have hle := Finset.card_union_add_card_inter (R₀.filter (G.Adj u)) (R₀.filter (G.Adj v))
          have hunion : (R₀.filter (G.Adj u)) ∪ (R₀.filter (G.Adj v)) ⊆ R₀ :=
            Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hucard := Finset.card_le_card hunion
          rw [hu_eq] at hle
          omega
        have hincR : ((R₀.filter (G.Adj u)).card : ℝ) + ((R₀.filter (G.Adj v)).card : ℝ) ≤
            (R₀.card : ℝ) + ((R₀.filter (fun z ↦ G.Adj u z ∧ G.Adj v z)).card : ℝ) := by
          exact_mod_cast hinc
        have hωR : ((n / 5000 : ℕ) : ℝ) ≤ (n : ℝ) / 5000 := by
          have : 5000 * (n / 5000) ≤ n := Nat.mul_div_le n 5000
          have : (5000 : ℝ) * ((n / 5000 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith only [this]
        have hbigR : ((n / 5000 : ℕ) : ℝ) <
            ((R₀.filter (fun z ↦ G.Adj u z ∧ G.Adj v z)).card : ℝ) := by
          linarith only [hu_deg, hv_deg, hincR, hR₀_lb, hωR, hn_pos]
        have hbig : n / 5000 < (R₀.filter (fun z ↦ G.Adj u z ∧ G.Adj v z)).card := by
          exact_mod_cast hbigR
        exact adj_of_large_common_nhd hG R₀ (n / 5000) hωR₀ huv hbig
  -- Step 4: Check all parameters of `Ws59Partition.lemma_4_2`.
  have hC_card_eq : (C.card : ℝ) = (A₀.card : ℝ) + (U.card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hdisj_A₀U
  have hCR_sum : C.card + R.card = n := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hcov, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hCR_sumR : (C.card : ℝ) + (R.card : ℝ) = (n : ℝ) := by exact_mod_cast hCR_sum
  have hC_bounds : (n : ℝ) / 3 - (1 / 1000000 : ℝ) * (n : ℝ) ≤ (C.card : ℝ) ∧
      (C.card : ℝ) ≤ (n : ℝ) / 3 + (1 / 1000000 : ℝ) * (n : ℝ) := by
    rw [abs_le] at hA₀_size
    have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith only [hA₀_size.1, hA₀_size.2, hC_card_eq, hU_card, hU0, hn_pos]
  let σ : ℕ := n / 500
  let τ : ℕ := n / 50
  let Δ : ℕ := R₀.card - n / 50
  let d : ℕ := n / 5000
  let k : ℕ := Δ + d
  have hσR_lb : (n : ℝ) / 500 - 1 ≤ (σ : ℝ) := by
    have : n < 500 * (n / 500 + 1) := by omega
    have : (n : ℝ) < 500 * ((σ : ℝ) + 1) := by exact_mod_cast this
    linarith only [this]
  have hσR_ub : (σ : ℝ) ≤ (n : ℝ) / 500 := by
    have : 500 * (n / 500) ≤ n := Nat.mul_div_le n 500
    have : 500 * (σ : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith only [this]
  have hτR_lb : (n : ℝ) / 50 - 1 ≤ (τ : ℝ) := by
    have : n < 50 * (n / 50 + 1) := by omega
    have : (n : ℝ) < 50 * ((τ : ℝ) + 1) := by exact_mod_cast this
    linarith only [this]
  have hτR_ub : (τ : ℝ) ≤ (n : ℝ) / 50 := by
    have : 50 * (n / 50) ≤ n := Nat.mul_div_le n 50
    have : 50 * (τ : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith only [this]
  have hdR_ub : (d : ℝ) ≤ (n : ℝ) / 5000 := by
    have : 5000 * (n / 5000) ≤ n := Nat.mul_div_le n 5000
    have : 5000 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith only [this]
  have hR₀_ge_τ : τ ≤ R₀.card := by
    have : (τ : ℝ) ≤ (R₀.card : ℝ) := by linarith only [hτR_ub, hR₀_lb, hn_pos]
    exact_mod_cast this
  have hΔR : (Δ : ℝ) = (R₀.card : ℝ) - (τ : ℝ) :=
    Nat.cast_sub hR₀_ge_τ
  have hσ : ∀ r ∈ R, (C.filter (fun u ↦ ¬ G.Adj u r)).card ≤ σ := by
    intro r hr
    have hrR₀ : r ∈ R₀ := (Finset.mem_sdiff.mp hr).1
    by_cases hrY₀ : r ∈ Y₀
    · have hsub : C.filter (fun u ↦ ¬ G.Adj u r) ⊆ U := by
        intro u hu
        rw [Finset.mem_filter] at hu
        rcases Finset.mem_union.mp hu.1 with huA₀ | huU
        · exact (hu.2 (hY₀_adj u huA₀ r hrY₀)).elim
        · exact huU
      have hle : ((C.filter (fun u ↦ ¬ G.Adj u r)).card : ℝ) ≤ (U.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have : ((C.filter (fun u ↦ ¬ G.Adj u r)).card : ℝ) ≤ (σ : ℝ) := by
        linarith only [hle, hU_card, hσR_lb, hnR]
      exact_mod_cast this
    · have hr_deg : ((R₀.filter (fun z ↦ G.Adj r z)).card : ℝ) < (n : ℝ) / 1000 := by
        by_contra hge
        push Not at hge
        exact hrY₀ (Finset.mem_filter.mpr ⟨hrR₀, hge⟩)
      have hdeg_split : G.degree r ≤ (C.filter (fun u ↦ G.Adj u r)).card +
          (R.filter (fun z ↦ G.Adj r z)).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : G.neighborFinset r ⊆ C.filter (fun u ↦ G.Adj u r) ∪
            R.filter (fun z ↦ G.Adj r z) := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset] at hx
          have hmem : x ∈ C ∪ R := by rw [hcov]; exact Finset.mem_univ x
          rcases Finset.mem_union.mp hmem with hxC | hxR
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxC, hx.symm⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxR, hx⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hR_le_R₀ : (R.filter (fun z ↦ G.Adj r z)).card ≤
          (R₀.filter (fun z ↦ G.Adj r z)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
      have hC_split : (C.filter (fun u ↦ G.Adj u r)).card +
          (C.filter (fun u ↦ ¬ G.Adj u r)).card = C.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h),
          Finset.filter_union_filter_not_eq]
      have h1 : (G.degree r : ℝ) ≤ ((C.filter (fun u ↦ G.Adj u r)).card : ℝ) +
          ((R₀.filter (fun z ↦ G.Adj r z)).card : ℝ) := by
        exact_mod_cast hdeg_split.trans (Nat.add_le_add_left hR_le_R₀ _)
      have h2 : ((C.filter (fun u ↦ G.Adj u r)).card : ℝ) +
          ((C.filter (fun u ↦ ¬ G.Adj u r)).card : ℝ) = (C.card : ℝ) := by
        exact_mod_cast hC_split
      have hδr := hδ r
      have : ((C.filter (fun u ↦ ¬ G.Adj u r)).card : ℝ) ≤ (σ : ℝ) := by
        linarith only [h1, h2, hδr, hr_deg, hC_bounds.2, hσR_lb, hnR]
      exact_mod_cast this
  have hτ : ∀ u ∈ C, (R.filter (fun r ↦ ¬ G.Adj u r)).card ≤ τ := by
    intro u hu
    have hR_sub : R.filter (fun r ↦ ¬ G.Adj u r) ⊆ R₀.filter (fun r ↦ ¬ G.Adj u r) :=
      Finset.filter_subset_filter _ Finset.sdiff_subset
    have hle : ((R.filter (fun r ↦ ¬ G.Adj u r)).card : ℝ) ≤
        ((R₀.filter (fun r ↦ ¬ G.Adj u r)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hR_sub
    rcases Finset.mem_union.mp hu with huA₀ | huU
    · have hmiss := hA₀_miss u huA₀
      have : ((R.filter (fun r ↦ ¬ G.Adj u r)).card : ℝ) ≤ (τ : ℝ) := by
        linarith only [hle, hmiss, hτR_lb, hnR]
      exact_mod_cast this
    · have hu_deg := (Finset.mem_filter.mp huU).2
      have hsplit : (R₀.filter (fun r ↦ G.Adj u r)).card +
          (R₀.filter (fun r ↦ ¬ G.Adj u r)).card = R₀.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h),
          Finset.filter_union_filter_not_eq]
      have hsplitR : ((R₀.filter (fun r ↦ G.Adj u r)).card : ℝ) +
          ((R₀.filter (fun r ↦ ¬ G.Adj u r)).card : ℝ) = (R₀.card : ℝ) := by
        exact_mod_cast hsplit
      have hmiss_lt : ((R₀.filter (fun r ↦ ¬ G.Adj u r)).card : ℝ) < (n : ℝ) / 50 := by
        linarith only [hu_deg, hsplitR]
      have hnat_lt : (R₀.filter (fun r ↦ ¬ G.Adj u r)).card * 50 < n := by
        have : (((R₀.filter (fun r ↦ ¬ G.Adj u r)).card * 50 : ℕ) : ℝ) < (n : ℝ) := by
          push_cast; linarith only [hmiss_lt]
        exact_mod_cast this
      have hnat_le : (R₀.filter (fun r ↦ ¬ G.Adj u r)).card ≤ τ := by omega
      exact (Finset.card_le_card hR_sub).trans hnat_le
  -- Edge coloring of `G.induce R` with `k = Δ + d` colors.
  have hcol : ∃ col : Sym2 R → Fin k,
      Ws59Partition.IsProperEdgeColoring (G.induce (R : Set (Fin n))) k col := by
    have hΔ : ∀ v : R, (G.induce (R : Set (Fin n))).degree v ≤ Δ := by
      intro v
      have hvR₀ : v.1 ∈ R₀ := (Finset.mem_sdiff.mp v.2).1
      have hvU : v.1 ∉ U := (Finset.mem_sdiff.mp v.2).2
      have hnot : ((R₀.filter (fun z ↦ G.Adj v.1 z)).card : ℝ) ≤ (R₀.card : ℝ) - (n : ℝ) / 50 := by
        by_contra hgt
        push Not at hgt
        exact hvU (Finset.mem_filter.mpr ⟨hvR₀, hgt⟩)
      have hdeg_le : (G.induce (R : Set (Fin n))).degree v ≤
          (R₀.filter (fun z ↦ G.Adj v.1 z)).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        refine Finset.card_le_card fun z hz ↦ ?_
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp w.2).1, hw⟩
      have hleR : ((G.induce (R : Set (Fin n))).degree v : ℝ) ≤ (Δ : ℝ) := by
        have h1 : ((G.induce (R : Set (Fin n))).degree v : ℝ) ≤
            ((R₀.filter (fun z ↦ G.Adj v.1 z)).card : ℝ) := by exact_mod_cast hdeg_le
        linarith only [h1, hnot, hΔR, hτR_ub]
      exact_mod_cast hleR
    have hdeg : ∀ S : Finset R, S.Nonempty →
        ∃ v ∈ S, (S.filter ((G.induce (R : Set (Fin n))).Adj v)).card ≤ d :=
      induce_degenerate_of_clique_bound G hG R R₀ Finset.sdiff_subset d hωR₀
    have hk_pos : 0 < Δ + d := by
      have : (0 : ℝ) < (Δ : ℝ) := by linarith only [hΔR, hR₀_lb, hτR_ub, hn_pos]
      have : 0 < Δ := by exact_mod_cast this
      omega
    exact Ws59Partition.exists_proper_edgeColoring_of_degenerate
      (G.induce (R : Set (Fin n))) d Δ hΔ hdeg hk_pos
  have hc3 : 3 ≤ C.card := by
    have : (3 : ℝ) ≤ (C.card : ℝ) := by linarith only [hC_bounds.1, hnR]
    exact_mod_cast this
  have hk_lb : (1 / 2 : ℝ) * (n : ℝ) ≤ (k : ℝ) := by
    have h0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
    have hk_eq : (k : ℝ) = (Δ : ℝ) + (d : ℝ) := by exact_mod_cast rfl
    linarith only [hk_eq, hΔR, hR₀_lb, hτR_ub, h0, hn_pos]
  have hk_ub : (k : ℝ) ≤ (R₀.card : ℝ) - (n : ℝ) / 50 + 1 + (n : ℝ) / 5000 := by
    have hk_eq : (k : ℝ) = (Δ : ℝ) + (d : ℝ) := by exact_mod_cast rfl
    linarith only [hk_eq, hΔR, hτR_lb, hdR_ub]
  have hk1 : C.card ≤ k := by
    have : (C.card : ℝ) ≤ (k : ℝ) := by linarith only [hC_bounds.2, hk_lb, hn_pos]
    exact_mod_cast this
  have hk2 : k + 4 * σ ≤ 2 * C.card := by
    rw [abs_le] at hA₀_size
    have : (k : ℝ) + 4 * (σ : ℝ) ≤ 2 * (C.card : ℝ) := by
      linarith only [hk_ub, hσR_ub, hC_bounds.1, hA₀_size.1, hR₀_card_eq, hnR]
    exact_mod_cast this
  have hb : 3 * ((C.card + 1) / 2) - 3 + 4 * τ +
      8 * (((G.induce (R : Set (Fin n))).edgeFinset.card + k - 1) / k) ≤ R.card := by
    have he_ind : (((G.induce (R : Set (Fin n))).edgeFinset.card : ℝ)) ≤
        (5 / 1000000000 : ℝ) * (n : ℝ) ^ 2 := by
      have h1 : (G.induce (R : Set (Fin n))).edgeFinset.card ≤ (Ws59Dual.edgesIn G R₀).card :=
        (card_edgeFinset_induce_le_edgesIn G R).trans
          (Finset.card_le_card fun e he ↦ by
            simp only [Ws59Dual.edgesIn, Finset.mem_filter] at he ⊢
            exact ⟨he.1, fun v hv ↦ Finset.sdiff_subset (he.2 v hv)⟩)
      have h1R : ((G.induce (R : Set (Fin n))).edgeFinset.card : ℝ) ≤
          ((Ws59Dual.edgesIn G R₀).card : ℝ) := by exact_mod_cast h1
      exact h1R.trans heR₀
    have hk_pos : 0 < k := by
      have : (0 : ℝ) < (k : ℝ) := by linarith only [hk_lb, hn_pos]
      exact_mod_cast this
    have hdiv_le : ((((G.induce (R : Set (Fin n))).edgeFinset.card + k - 1) / k : ℕ) : ℝ) ≤
        (1 / 100000000 : ℝ) * (n : ℝ) + 1 := by
      have hq := Nat.mul_div_le ((G.induce (R : Set (Fin n))).edgeFinset.card + k - 1) k
      have hqR : (k : ℝ) *
          ((((G.induce (R : Set (Fin n))).edgeFinset.card + k - 1) / k : ℕ) : ℝ) ≤
          ((G.induce (R : Set (Fin n))).edgeFinset.card : ℝ) + (k : ℝ) := by
        have h1 : k * (((G.induce (R : Set (Fin n))).edgeFinset.card + k - 1) / k) ≤
            (G.induce (R : Set (Fin n))).edgeFinset.card + k := by omega
        exact_mod_cast h1
      have hmul : (k : ℝ) *
          ((((G.induce (R : Set (Fin n))).edgeFinset.card + k - 1) / k : ℕ) : ℝ) ≤
          (k : ℝ) * ((1 / 100000000 : ℝ) * (n : ℝ) + 1) := by
        have hkn : (1 / 2 : ℝ) * (n : ℝ) * ((1 / 100000000 : ℝ) * (n : ℝ)) ≤
            (k : ℝ) * ((1 / 100000000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_lb (by linarith only [hn_pos])
        have heq : (1 / 2 : ℝ) * (n : ℝ) * ((1 / 100000000 : ℝ) * (n : ℝ)) =
            (5 / 1000000000 : ℝ) * (n : ℝ) ^ 2 := by ring
        linarith only [hqR, he_ind, hkn, heq]
      have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      exact le_of_mul_le_mul_left hmul hk_posR
    have hhalf_le : (((C.card + 1) / 2 : ℕ) : ℝ) ≤ ((C.card : ℝ) + 1) / 2 := by
      have : 2 * ((C.card + 1) / 2) ≤ C.card + 1 := Nat.mul_div_le (C.card + 1) 2
      have : 2 * (((C.card + 1) / 2 : ℕ) : ℝ) ≤ (C.card : ℝ) + 1 := by exact_mod_cast this
      linarith only [this]
    have hR_lb : (2 / 3 : ℝ) * (n : ℝ) - (1 / 1000000 : ℝ) * (n : ℝ) ≤ (R.card : ℝ) := by
      linarith only [hC_bounds.2, hCR_sumR]
    have hnat_R : ((3 * ((C.card + 1) / 2) + 4 * τ +
        8 * (((G.induce (R : Set (Fin n))).edgeFinset.card + k - 1) / k) : ℕ) : ℝ) ≤
        (R.card : ℝ) := by
      push_cast
      linarith only [hhalf_le, hC_bounds.2, hτR_ub, hdiv_le, hR_lb, hnR]
    have hnat : 3 * ((C.card + 1) / 2) + 4 * τ +
        8 * (((G.induce (R : Set (Fin n))).edgeFinset.card + k - 1) / k) ≤ R.card := by
      exact_mod_cast hnat_R
    omega
  -- Apply `Ws59Partition.lemma_4_2`!
  obtain ⟨P, hP_part, hP_card⟩ :=
    Ws59Partition.lemma_4_2 G C R hdisj hcov hC_clique hc3 σ τ k hσ hτ hcol hk1 hk2 hb
  refine ⟨P, hP_part, ?_⟩
  have hquad : (C.card : ℝ) * (R.card : ℝ) - (C.card : ℝ) * ((C.card : ℝ) - 1) / 2 ≤
      (n : ℝ) ^ 2 / 6 + (n : ℝ) / 6 + 1 / 24 := by
    have hsq : 0 ≤ (3 / 2 : ℝ) * ((C.card : ℝ) - (2 * (n : ℝ) + 1) / 6) ^ 2 := by positivity
    have hR_eq : (R.card : ℝ) = (n : ℝ) - (C.card : ℝ) := by linarith only [hCR_sumR]
    rw [hR_eq]
    nlinarith only [hsq]
  linarith only [hP_card, hquad]

end Ws59Clean
