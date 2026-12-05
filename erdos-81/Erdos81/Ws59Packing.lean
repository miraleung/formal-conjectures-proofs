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
public import Erdos81.Ws59Regularity
public import Erdos81.Ws59Subsample
public import Erdos81.Ws59KrPack

/-!
# Bounded-Clique Rounding via Regularity and Multi-Color `K_r` Packing (Lemma 3.4)

This module proves Okechukwu's Lemma 3.4 (`qL_le_qLStar_add`): for any fixed `L ≥ 2` and `η > 0`,
every sufficiently large graph `G` on `n` vertices admits a clique edge partition `P` of size
at most `qLStar G L + η * n²`.

The proof applies Szemerédi's regularity lemma once to `G`, trims the equipartition to equal-sized
parts `U : Fin K → Finset (Fin n)` of size `m`, aggregates the fractional `L`-clique partition `x`
into cluster-tuple weights `w_r` for each clique size `r ∈ {3, ..., L}`, prunes low-load pairs,
peels pairwise edge-disjoint regular subgraphs `G_3, ..., G_L` via `Ws59Subsample.multipeel_bipartite`,
packs each `G_r` with edge-disjoint `r`-cliques via `Ws59KrPack.pack_single_Kr_from_regular`, and
completes all remaining edges with 2-cliques.
-/

@[expose] public section

namespace Ws59Packing

open SimpleGraph Finset

/- ### 1. Fractional partition and clique-packing completion helpers -/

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

/-- Every clique `K` of `G` has exactly `K.card.choose 2` edges in `edgesIn G K`. -/
private lemma card_edgesIn_of_isClique {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (K : Finset (Fin n)) (hK : G.IsClique (K : Set (Fin n))) :
    (Ws59Dual.edgesIn G K).card = K.card.choose 2 := by
  classical
  have hbij : (Ws59Dual.edgesIn G K).card = (K.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
    · intro e he
      simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | h a b =>
        rw [Finset.mem_powersetCard, Sym2.toFinset_mk_eq]
        refine ⟨?_, Finset.card_pair he.1.ne⟩
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> exact he.2 _ (by simp)
    · intro e₁ _ e₂ _ h
      exact sym2_toFinset_injective h
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      have ha : a ∈ K := hs.1 (by simp)
      have hb : b ∈ K := hs.1 (by simp)
      refine ⟨s(a, b), ?_, by simp [Sym2.toFinset_mk_eq]⟩
      simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨hK ha hb hab, fun v hv ↦ ?_⟩
      simp only [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> assumption
  rw [hbij, Finset.card_powersetCard]

/-- Helper equating `edgesIn G K` membership with vertex inclusion for edges of `G`. -/
private lemma filter_mem_edgesIn_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : ℕ) {e : Sym2 (Fin n)} (he : e ∈ G.edgeFinset) :
    (Ws59Dual.cliqueFam G L).filter (fun K ↦ e ∈ Ws59Dual.edgesIn G K) =
      (Ws59Dual.cliqueFam G L).filter (fun Q ↦ ∀ v ∈ e, v ∈ Q) := by
  ext K
  simp [Ws59Dual.edgesIn, he]

/-- Existence of a fractional `L`-clique partition within `δ > 0` of `qLStar G L`. -/
private lemma exists_fracPartition_near_qLStar {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {L : ℕ} (hL : 2 ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : Finset (Fin n) → ℝ, Ws59Dual.IsFracPartition G L x ∧
      ∑ K ∈ Ws59Dual.cliqueFam G L, x K ≤ Ws59Dual.qLStar G L + δ := by
  let S : Set ℝ :=
    { t : ℝ | ∃ x, Ws59Dual.IsFracPartition G L x ∧ ∑ Q ∈ Ws59Dual.cliqueFam G L, x Q = t }
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx, hsum⟩ := Ws59Dual.isFracPartition_edges G hL
    exact ⟨(G.edgeFinset.card : ℝ), x, hx, hsum⟩
  have hlt : sInf S < Ws59Dual.qLStar G L + δ := by
    change Ws59Dual.qLStar G L < Ws59Dual.qLStar G L + δ
    linarith only [hδ]
  obtain ⟨val, ⟨x, hx, hval⟩, hval_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
  exact ⟨x, hx, hval.le.trans hval_lt.le⟩

/-- Edge-savings identity for a fractional `L`-clique edge partition `x`:
`∑ K ∈ cliqueFam G L, x K = e(G) - ∑_{r=3}^{L} (r.choose 2 - 1) * ∑_{|K| = r} x K`. -/
private lemma sum_fracPartition_eq_edges_sub_savings {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {L : ℕ} (hL : 2 ≤ L) {x : Finset (Fin n) → ℝ}
    (hx : Ws59Dual.IsFracPartition G L x) :
    ∑ K ∈ Ws59Dual.cliqueFam G L, x K =
      (G.edgeFinset.card : ℝ) -
        ∑ j : Fin (L - 2), (((j.1 + 3).choose 2 : ℝ) - 1) *
          ∑ K ∈ Ws59Dual.cliqueFam G L with K.card = j.1 + 3, x K := by
  classical
  have hedge_sum : (G.edgeFinset.card : ℝ) =
      ∑ K ∈ Ws59Dual.cliqueFam G L, (K.card.choose 2 : ℝ) * x K := by
    calc (G.edgeFinset.card : ℝ)
        = ∑ _e ∈ G.edgeFinset, (1 : ℝ) := by simp
      _ = ∑ e ∈ G.edgeFinset,
            ∑ K ∈ Ws59Dual.cliqueFam G L with e ∈ Ws59Dual.edgesIn G K, x K :=
          Finset.sum_congr rfl fun e he ↦ by
            rw [filter_mem_edgesIn_eq G L he]
            exact (hx.2.2 e he).symm
      _ = ∑ K ∈ Ws59Dual.cliqueFam G L,
            ∑ e ∈ G.edgeFinset with e ∈ Ws59Dual.edgesIn G K, x K := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
      _ = ∑ K ∈ Ws59Dual.cliqueFam G L, (K.card.choose 2 : ℝ) * x K := by
          refine Finset.sum_congr rfl fun K hK ↦ ?_
          have hfilt : G.edgeFinset.filter (fun e ↦ e ∈ Ws59Dual.edgesIn G K) =
              Ws59Dual.edgesIn G K := by
            ext e
            simp only [Finset.mem_filter, Ws59Dual.edgesIn, and_iff_right_iff_imp]
            exact fun h ↦ h.1
          have hKclq : G.IsClique (K : Set (Fin n)) := (Finset.mem_filter.mp hK).2.2.2
          rw [hfilt, Finset.sum_const, card_edgesIn_of_isClique G K hKclq, nsmul_eq_mul]
  have hdiff : (G.edgeFinset.card : ℝ) - ∑ K ∈ Ws59Dual.cliqueFam G L, x K =
      ∑ K ∈ Ws59Dual.cliqueFam G L, ((K.card.choose 2 : ℝ) - 1) * x K := by
    rw [hedge_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ by ring
  -- Split the RHS by `K.card ∈ {2, ..., L}`; the `K.card = 2` term vanishes since `2.choose 2 - 1 = 0`.
  have hsplit : ∑ K ∈ Ws59Dual.cliqueFam G L, ((K.card.choose 2 : ℝ) - 1) * x K =
      ∑ j : Fin (L - 2), (((j.1 + 3).choose 2 : ℝ) - 1) *
        ∑ K ∈ Ws59Dual.cliqueFam G L with K.card = j.1 + 3, x K := by
    by_cases hL2 : L = 2
    · subst hL2
      have hlhs : ∑ K ∈ Ws59Dual.cliqueFam G 2, ((K.card.choose 2 : ℝ) - 1) * x K = 0 := by
        refine Finset.sum_eq_zero fun K hK ↦ ?_
        have hK2 : 2 ≤ K.card := (Finset.mem_filter.mp hK).2.1
        have hKL : K.card ≤ 2 := (Finset.mem_filter.mp hK).2.2.1
        have hcard2 : K.card = 2 := by omega
        rw [hcard2]; norm_num
      have hrhs : ∑ j : Fin (2 - 2), (((j.1 + 3).choose 2 : ℝ) - 1) *
          ∑ K ∈ Ws59Dual.cliqueFam G 2 with K.card = j.1 + 3, x K = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j
      rw [hlhs, hrhs]
    have hL3 : 3 ≤ L := by omega
    have hge3 : ∑ K ∈ Ws59Dual.cliqueFam G L, ((K.card.choose 2 : ℝ) - 1) * x K =
        ∑ K ∈ (Ws59Dual.cliqueFam G L).filter (fun K ↦ 3 ≤ K.card),
          ((K.card.choose 2 : ℝ) - 1) * x K := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun K hK hnot ↦ ?_
      have hK2 : 2 ≤ K.card := (Finset.mem_filter.mp hK).2.1
      have hlt3 : ¬ 3 ≤ K.card := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hK, h⟩)
      have hcard2 : K.card = 2 := by omega
      rw [hcard2]; norm_num
    rw [hge3]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Ws59Dual.cliqueFam G L).filter (fun K ↦ 3 ≤ K.card))
      (t := (Finset.univ : Finset (Fin (L - 2))))
      (g := fun K : Finset (Fin n) ↦
        if h : 3 ≤ K.card ∧ K.card ≤ L then (⟨K.card - 3, by omega⟩ : Fin (L - 2))
        else ⟨0, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (f := fun K ↦ ((K.card.choose 2 : ℝ) - 1) * x K)
    rw [← hfib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfilt_eq : ((Ws59Dual.cliqueFam G L).filter (fun K ↦ 3 ≤ K.card)).filter
        (fun K ↦ (if h : 3 ≤ K.card ∧ K.card ≤ L then (⟨K.card - 3, by omega⟩ : Fin (L - 2))
          else ⟨0, by omega⟩) = j) =
        (Ws59Dual.cliqueFam G L).filter (fun K ↦ K.card = j.1 + 3) := by
      ext K
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hK, h3⟩, heq⟩
        have hKL : K.card ≤ L := (Finset.mem_filter.mp hK).2.2.1
        rw [dite_eq_left ⟨h3, hKL⟩] at heq
        have hj : K.card - 3 = j.1 := congrArg Fin.val heq
        exact ⟨hK, by omega⟩
      · rintro ⟨hK, hcard⟩
        have hKL : K.card ≤ L := (Finset.mem_filter.mp hK).2.2.1
        have h3 : 3 ≤ K.card := by omega
        refine ⟨⟨hK, h3⟩, ?_⟩
        rw [dite_eq_left ⟨h3, hKL⟩]
        exact Fin.ext (by dsimp; omega)
    rw [hfilt_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rw [(Finset.mem_filter.mp hK).2]
  linarith only [hdiff, hsplit]

/-- Completing a pairwise edge-disjoint family `M` of cliques of size `≥ 3` with 2-cliques
for all uncovered edges yields a `G.IsCliqueEdgePartition` of exact size
`G.edgeFinset.card - ∑ C ∈ M, (C.card.choose 2 - 1)`. -/
private lemma complete_clique_packing_to_partition {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (M : Finset (Finset (Fin n)))
    (hM_clq : ∀ C ∈ M, 3 ≤ C.card ∧ G.IsClique (C : Set (Fin n)))
    (hM_disj : ∀ C₁ ∈ M, ∀ C₂ ∈ M, C₁ ≠ C₂ →
      Disjoint (Ws59Dual.edgesIn G C₁) (Ws59Dual.edgesIn G C₂)) :
    ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧
      (P.card : ℝ) = (G.edgeFinset.card : ℝ) - ∑ C ∈ M, ((C.card.choose 2 : ℝ) - 1) := by
  classical
  let E_cov : Finset (Sym2 (Fin n)) := M.biUnion (fun C ↦ Ws59Dual.edgesIn G C)
  let M_rem : Finset (Finset (Fin n)) := (G.edgeFinset \ E_cov).image Sym2.toFinset
  let P : Finset (Finset (Fin n)) := M ∪ M_rem
  have hE_cov_sub : E_cov ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨C, _, heC⟩
    exact (Finset.mem_filter.mp heC).1
  have hE_cov_card : E_cov.card = ∑ C ∈ M, C.card.choose 2 := by
    rw [Finset.card_biUnion hM_disj]
    exact Finset.sum_congr rfl fun C hC ↦ card_edgesIn_of_isClique G C (hM_clq C hC).2
  have hM_rem_inj : Set.InjOn Sym2.toFinset ((G.edgeFinset \ E_cov : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) :=
    fun _ _ _ _ h ↦ sym2_toFinset_injective h
  have hM_rem_card : M_rem.card = (G.edgeFinset \ E_cov).card :=
    Finset.card_image_of_injOn hM_rem_inj
  have hM_rem_clq : ∀ C ∈ M_rem, C.card = 2 ∧ G.IsClique (C : Set (Fin n)) := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨e, he, rfl⟩
    have heG : e ∈ G.edgeFinset := (Finset.mem_sdiff.mp he).1
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset] at heG
      rw [Sym2.toFinset_mk_eq]
      refine ⟨Finset.card_pair heG.ne, fun u hu v hv huv ↦ ?_⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact heG
      · exact heG.symm
      · exact (huv rfl).elim
  have hdisj_PM : Disjoint M M_rem := by
    refine Finset.disjoint_left.mpr fun C hCM hCrem ↦ ?_
    have h1 := (hM_clq C hCM).1
    have h2 := (hM_rem_clq C hCrem).1
    omega
  refine ⟨P, ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with hsM | hsR
    · exact ⟨by have := (hM_clq s hsM).1; omega, (hM_clq s hsM).2⟩
    · exact ⟨by have := (hM_rem_clq s hsR).1; omega, (hM_rem_clq s hsR).2⟩
  · intro u v huv
    have heG : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
    by_cases hcov : s(u, v) ∈ E_cov
    · rcases Finset.mem_biUnion.mp hcov with ⟨C, hCM, heC⟩
      have huC : u ∈ C := (Finset.mem_filter.mp heC).2 u (by simp)
      have hvC : v ∈ C := (Finset.mem_filter.mp heC).2 v (by simp)
      refine ⟨C, ⟨Finset.mem_union_left _ hCM, huC, hvC⟩, ?_⟩
      rintro C' ⟨hC'P, huC', hvC'⟩
      rcases Finset.mem_union.mp hC'P with hC'M | hC'R
      · by_contra hne
        have heC' : s(u, v) ∈ Ws59Dual.edgesIn G C' := by
          simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          refine ⟨huv, fun w hw ↦ ?_⟩
          simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl <;> assumption
        exact Finset.disjoint_left.mp (hM_disj C' hC'M C hCM hne) heC' heC
      · exfalso
        rcases Finset.mem_image.mp hC'R with ⟨e', he', rfl⟩
        have he'G := (Finset.mem_sdiff.mp he').1
        have he'not := (Finset.mem_sdiff.mp he').2
        induction e' using Sym2.ind with
        | h a b =>
          simp only [Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton] at huC' hvC'
          have heq : s(u, v) = s(a, b) := by
            rcases huC' with rfl | rfl <;> rcases hvC' with rfl | rfl
            · exact (huv.ne rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (huv.ne rfl).elim
          exact he'not (heq ▸ hcov)
    · have hmem : s(u, v) ∈ G.edgeFinset \ E_cov := Finset.mem_sdiff.mpr ⟨heG, hcov⟩
      refine ⟨s(u, v).toFinset, ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem),
        by simp [Sym2.toFinset_mk_eq], by simp [Sym2.toFinset_mk_eq]⟩, ?_⟩
      rintro C' ⟨hC'P, huC', hvC'⟩
      rcases Finset.mem_union.mp hC'P with hC'M | hC'R
      · exfalso
        have heC' : s(u, v) ∈ Ws59Dual.edgesIn G C' := by
          simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          refine ⟨huv, fun w hw ↦ ?_⟩
          simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl <;> assumption
        exact hcov (Finset.mem_biUnion.mpr ⟨C', hC'M, heC'⟩)
      · rcases Finset.mem_image.mp hC'R with ⟨e', _, rfl⟩
        induction e' using Sym2.ind with
        | h a b =>
          simp only [Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton] at huC' hvC' ⊢
          rcases huC' with rfl | rfl <;> rcases hvC' with rfl | rfl
          · exact (huv.ne rfl).elim
          · rfl
          · exact Finset.pair_comm v u
          · exact (huv.ne rfl).elim
  · -- Cardinality calculation.
    have hP_card : P.card = M.card + (G.edgeFinset \ E_cov).card := by
      rw [Finset.card_union_of_disjoint hdisj_PM, hM_rem_card]
    have hdiff_card : (G.edgeFinset \ E_cov).card + E_cov.card = G.edgeFinset.card :=
      Finset.card_sdiff_add_card_eq_card hE_cov_sub
    have h1 : (P.card : ℝ) + (E_cov.card : ℝ) = (M.card : ℝ) + (G.edgeFinset.card : ℝ) := by
      have : P.card + E_cov.card = M.card + G.edgeFinset.card := by omega
      exact_mod_cast this
    have hE_cov_R : (E_cov.card : ℝ) = ∑ C ∈ M, (C.card.choose 2 : ℝ) := by
      rw [hE_cov_card, Nat.cast_sum]
    have hM_sum : ∑ C ∈ M, ((C.card.choose 2 : ℝ) - 1) =
        (∑ C ∈ M, (C.card.choose 2 : ℝ)) - (M.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith only [h1, hE_cov_R, hM_sum]

/- ### 2. Union of disjoint bipartite subgraphs across cluster pairs -/

/-- Simple graph formed by taking the disjoint union of bipartite edge sets
`Epair i j ⊆ G.interedges (U i) (U j)` over all ordered cluster pairs `i < j`. -/
private def unionBipartiteGraph {n K : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin K → Finset (Fin n)) (_hU_disj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (Epair : ∀ i j : Fin K, i < j → Finset (Fin n × Fin n))
    (hEpair : ∀ i j (h : i < j), Epair i j h ⊆ G.interedges (U i) (U j)) :
    SimpleGraph (Fin n) where
  Adj u v := ∃ (i j : Fin K) (h : i < j), (u, v) ∈ Epair i j h ∨ (v, u) ∈ Epair i j h
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨i, j, h, h1 | h2⟩
    · exact ⟨i, j, h, Or.inr h1⟩
    · exact ⟨i, j, h, Or.inl h2⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨i, j, h, h1 | h2⟩ <;>
    exact G.loopless.irrefl u (Rel.mk_mem_interedges_iff.mp (hEpair i j h (by assumption))).2.2⟩

private lemma unionBipartiteGraph_le {n K : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Fin K → Finset (Fin n)) (hU_disj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (Epair : ∀ i j : Fin K, i < j → Finset (Fin n × Fin n))
    (hEpair : ∀ i j (h : i < j), Epair i j h ⊆ G.interedges (U i) (U j)) :
    unionBipartiteGraph G U hU_disj Epair hEpair ≤ G := by
  rintro u v ⟨i, j, h, h1 | h2⟩
  · exact (Rel.mk_mem_interedges_iff.mp (hEpair i j h h1)).2.2
  · exact (Rel.mk_mem_interedges_iff.mp (hEpair i j h h2)).2.2.symm

/-- On any pair `(U i, U j)` with `i < j`, `unionBipartiteGraph` agrees identically with
`Ws59Regularity.bipartiteGraph (U i) (U j) (Epair i j h)`. -/
private lemma unionBipartiteGraph_interedges_subset {n K : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (U : Fin K → Finset (Fin n)) (hU_disj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (Epair : ∀ i j : Fin K, i < j → Finset (Fin n × Fin n))
    (hEpair : ∀ i j (h : i < j), Epair i j h ⊆ G.interedges (U i) (U j))
    [DecidableRel (unionBipartiteGraph G U hU_disj Epair hEpair).Adj]
    {i j : Fin K} (hij : i < j) {S T : Finset (Fin n)} (hS : S ⊆ U i) (hT : T ⊆ U j) :
    (unionBipartiteGraph G U hU_disj Epair hEpair).interedges S T =
      (Ws59Regularity.bipartiteGraph (U i) (U j) (Epair i j hij)
        (hU_disj i j (ne_of_lt hij))
        ((hEpair i j hij).trans (Finset.filter_subset _ _))).interedges S T := by
  have hpart_uniq : ∀ {a b : Fin K} {v : Fin n}, v ∈ U a → v ∈ U b → a = b := by
    intro a b v ha hb
    by_contra hne
    exact Finset.disjoint_left.mp (hU_disj a b hne) ha hb
  rw [Ws59Regularity.bipartiteGraph_interedges_subset (U i) (U j) (Epair i j hij) _ _ hS hT]
  ext ⟨u, v⟩
  simp only [SimpleGraph.interedges, Rel.mk_mem_interedges_iff, Finset.mem_inter, Finset.mem_product]
  constructor
  · rintro ⟨huS, hvT, i', j', hij', h1 | h2⟩
    · have hmem := Rel.mk_mem_interedges_iff.mp (hEpair i' j' hij' h1)
      have hi : i' = i := hpart_uniq hmem.1 (hS huS)
      have hj : j' = j := hpart_uniq hmem.2.1 (hT hvT)
      subst hi; subst hj
      exact ⟨h1, huS, hvT⟩
    · have hmem := Rel.mk_mem_interedges_iff.mp (hEpair i' j' hij' h2)
      have hi : i' = j := hpart_uniq hmem.1 (hT hvT)
      have hj : j' = i := hpart_uniq hmem.2.1 (hS huS)
      subst hi; subst hj
      exact (not_lt_of_gt hij hij').elim
  · rintro ⟨hmem, huS, hvT⟩
    exact ⟨huS, hvT, i, j, hij, Or.inl hmem⟩

private lemma unionBipartiteGraph_isUniform_and_density {n K : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (U : Fin K → Finset (Fin n)) (hU_disj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (Epair : ∀ i j : Fin K, i < j → Finset (Fin n × Fin n))
    (hEpair : ∀ i j (h : i < j), Epair i j h ⊆ G.interedges (U i) (U j))
    [DecidableRel (unionBipartiteGraph G U hU_disj Epair hEpair).Adj]
    {i j : Fin K} (hij : i < j) {ε : ℝ} :
    let H := unionBipartiteGraph G U hU_disj Epair hEpair
    let B := Ws59Regularity.bipartiteGraph (U i) (U j) (Epair i j hij)
      (hU_disj i j (ne_of_lt hij)) ((hEpair i j hij).trans (Finset.filter_subset _ _))
    (H.edgeDensity (U i) (U j) = B.edgeDensity (U i) (U j)) ∧
    (B.IsUniform ε (U i) (U j) → H.IsUniform ε (U i) (U j)) := by
  intro H B
  have hdens : ∀ {S T : Finset (Fin n)}, S ⊆ U i → T ⊆ U j →
      H.edgeDensity S T = B.edgeDensity S T := fun {S T} hS hT ↦ by
    simp only [SimpleGraph.edgeDensity, Rel.edgeDensity]
    have hie := unionBipartiteGraph_interedges_subset G U hU_disj Epair hEpair hij hS hT
    change Rel.interedges H.Adj S T = Rel.interedges B.Adj S T at hie
    rw [hie]
  refine ⟨hdens Finset.Subset.rfl Finset.Subset.rfl, fun hunif S hS T hT hSbig hTbig ↦ ?_⟩
  rw [hdens hS hT, hdens Finset.Subset.rfl Finset.Subset.rfl]
  exact hunif hS hT hSbig hTbig

/- ### 3. Weight loss bound when restricting a fractional partition to uniform cross-part cliques -/

/-- Upper bound on the sum of `x K` over all `K ∈ cliqueFam G L` containing at least one edge
from a bad edge set `E_bad ⊆ G.edgeFinset`: at most `E_bad.card`. -/
private lemma sum_x_hitting_edges_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {L : ℕ} {x : Finset (Fin n) → ℝ} (hx : Ws59Dual.IsFracPartition G L x)
    (E_bad : Finset (Sym2 (Fin n))) (hE_sub : E_bad ⊆ G.edgeFinset)
    (F : Finset (Finset (Fin n))) (hF_sub : F ⊆ Ws59Dual.cliqueFam G L)
    (hF_hit : ∀ K ∈ F, ∃ e ∈ E_bad, e ∈ Ws59Dual.edgesIn G K) :
    ∑ K ∈ F, x K ≤ (E_bad.card : ℝ) := by
  classical
  calc ∑ K ∈ F, x K
      ≤ ∑ K ∈ F, ∑ e ∈ E_bad with e ∈ Ws59Dual.edgesIn G K, x K := by
        refine Finset.sum_le_sum fun K hK ↦ ?_
        obtain ⟨e₀, he₀_bad, he₀_K⟩ := hF_hit K hK
        exact Finset.single_le_sum (f := fun _ ↦ x K) (fun _ _ ↦ hx.1 K)
          (Finset.mem_filter.mpr ⟨he₀_bad, he₀_K⟩)
    _ ≤ ∑ K ∈ Ws59Dual.cliqueFam G L, ∑ e ∈ E_bad with e ∈ Ws59Dual.edgesIn G K, x K :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub
          (fun K _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hx.1 K)
    _ = ∑ e ∈ E_bad, ∑ K ∈ Ws59Dual.cliqueFam G L with e ∈ Ws59Dual.edgesIn G K, x K := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
    _ = ∑ _e ∈ E_bad, (1 : ℝ) :=
        Finset.sum_congr rfl fun e he ↦ by
          rw [filter_mem_edgesIn_eq G L (hE_sub he)]
          exact hx.2.2 e (hE_sub he)
    _ = (E_bad.card : ℝ) := by simp

/-- A clique `C` is clean with respect to cluster subset `S` if it hits each `U i` (`i ∈ S`)
in exactly one vertex, lies inside `⋃ i ∈ S, U i`, and every distinct pair in `S` is
`ε_reg`-uniform in the raw partition `V_raw`. -/
private def isCleanClique {n K : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε_reg : ℝ)
    (V_raw U : Fin K → Finset (Fin n)) (C : Finset (Fin n)) (S : Finset (Fin K)) : Prop :=
  (∀ i ∈ S, (C ∩ U i).card = 1) ∧
  (∀ v ∈ C, ∃ i ∈ S, v ∈ U i) ∧
  (∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → G.IsUniform ε_reg (V_raw i) (V_raw i'))

/-- Total fractional weight of clean `r`-cliques crossing cluster `r`-tuple `S`. -/
private noncomputable def cleanWeight {n K : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : ℕ) (x : Finset (Fin n) → ℝ) (ε_reg : ℝ)
    (V_raw U : Fin K → Finset (Fin n)) (r : ℕ) (S : Finset (Fin K)) : ℝ :=
  if S.card = r then
    ∑ C ∈ Ws59Dual.cliqueFam G L,
      @ite ℝ (C.card = r ∧ isCleanClique G ε_reg V_raw U C S) (Classical.propDecidable _) (x C) 0
  else 0

private lemma isCleanClique_unique {n K : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ε_reg : ℝ) (V_raw U : Fin K → Finset (Fin n))
    (hU_disj : ∀ i₁ i₂ : Fin K, i₁ ≠ i₂ → Disjoint (U i₁) (U i₂))
    {C : Finset (Fin n)} {S₁ S₂ : Finset (Fin K)}
    (h1 : isCleanClique G ε_reg V_raw U C S₁) (h2 : isCleanClique G ε_reg V_raw U C S₂) :
    S₁ = S₂ := by
  have hpart_u : ∀ {i₁ i₂ : Fin K} {v : Fin n}, v ∈ U i₁ → v ∈ U i₂ → i₁ = i₂ := by
    intro i₁ i₂ v ha hb; by_contra hne
    exact Finset.disjoint_left.mp (hU_disj i₁ i₂ hne) ha hb
  ext i
  constructor
  · intro hi
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (C ∩ U i).card by rw [h1.1 i hi]; norm_num)
    rw [Finset.mem_inter] at hv
    obtain ⟨i', hi', hvi'⟩ := h2.2.1 v hv.1
    rwa [hpart_u hv.2 hvi']
  · intro hi
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (C ∩ U i).card by rw [h2.1 i hi]; norm_num)
    rw [Finset.mem_inter] at hv
    obtain ⟨i', hi', hvi'⟩ := h1.2.1 v hv.1
    rwa [hpart_u hv.2 hvi']

/-- Total weight lost when restricting fractional `r`-cliques (`r ≥ 3`) to clean cross-part cliques
is at most `(η₁ / 2) * n²`. -/
private lemma clean_cliques_weight_loss {n L K m r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x : Finset (Fin n) → ℝ} (hx : Ws59Dual.IsFracPartition G L x)
    {P_reg : Finpartition (Finset.univ : Finset (Fin n))} {ε_reg η₁ : ℝ}
    (hε_reg_pos : 0 < ε_reg) (hη₁_pos : 0 < η₁) (hε_reg_η₁ : ε_reg ≤ η₁ / 8)
    (hP_unif : P_reg.IsUniform G ε_reg) (hK_eq : P_reg.parts.card = K) (hK_pos : 0 < K)
    (hm_eq : m = n / K) (hKm_le_nR : (K : ℝ) * (m : ℝ) ≤ (n : ℝ))
    (hK_ceil : 8 / η₁ ≤ (K : ℝ)) (hm_ceil : 8 / η₁ ≤ (m : ℝ)) (hn_pos : (0 : ℝ) < (n : ℝ))
    (V_raw U : Fin K → Finset (Fin n))
    (hV_raw_mem : ∀ i, V_raw i ∈ P_reg.parts) (hV_raw_inj : Function.Injective V_raw)
    (hU_card : ∀ i, (U i).card = m) (hU_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (U i₁) (U i₂))
    (hr3 : 3 ≤ r) :
    ∑ C ∈ Ws59Dual.cliqueFam G L with C.card = r, x C -
      ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, cleanWeight G L x ε_reg V_raw U r S ≤
      (η₁ / 2) * (n : ℝ) ^ 2 := by
  classical
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hclean_unique : ∀ {C S₁ S₂}, isCleanClique G ε_reg V_raw U C S₁ →
      isCleanClique G ε_reg V_raw U C S₂ → S₁ = S₂ := isCleanClique_unique G ε_reg V_raw U hU_disj
  let cleanSet : Finset (Finset (Fin n)) :=
    (Ws59Dual.cliqueFam G L).filter (fun C ↦
      C.card = r ∧ ∃ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r,
        isCleanClique G ε_reg V_raw U C S)
  have hsum_w0_eq :
      ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, cleanWeight G L x ε_reg V_raw U r S =
      ∑ C ∈ cleanSet, x C := by
    have hstep1 :
        ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, cleanWeight G L x ε_reg V_raw U r S =
        ∑ C ∈ Ws59Dual.cliqueFam G L,
          ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r,
            if C.card = r ∧ isCleanClique G ε_reg V_raw U C S then x C else 0 := by
      trans ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r,
          ∑ C ∈ Ws59Dual.cliqueFam G L,
            if C.card = r ∧ isCleanClique G ε_reg V_raw U C S then x C else 0
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        simp only [cleanWeight, ite_eq_left (Finset.mem_powersetCard.mp hS).2]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        by_cases hC : C.card = r ∧ isCleanClique G ε_reg V_raw U C S <;> simp [hC]
      · rw [Finset.sum_comm]
    rw [hstep1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    by_cases hC : C.card = r ∧
        ∃ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, isCleanClique G ε_reg V_raw U C S
    · rw [ite_eq_left hC]
      rcases hC with ⟨hcard, S₀, hS₀_mem, hS₀_cl⟩
      rw [Finset.sum_eq_single S₀]
      · rw [ite_eq_left ⟨hcard, hS₀_cl⟩]
      · intro S _ hne
        rw [ite_eq_right (fun h ↦ hne (hclean_unique h.2 hS₀_cl))]
      · intro hnot; exact (hnot hS₀_mem).elim
    · rw [ite_eq_right hC]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [ite_eq_right (fun h ↦ hC ⟨h.1, S, hS, h.2⟩)]
  rw [hsum_w0_eq]
  have hclean_sub : cleanSet ⊆ (Ws59Dual.cliqueFam G L).filter (fun C ↦ C.card = r) := by
    intro C hC
    simp only [cleanSet, Finset.mem_filter] at hC ⊢
    exact ⟨hC.1, hC.2.1⟩
  let dirtySet := (Ws59Dual.cliqueFam G L).filter (fun C ↦ C.card = r) \ cleanSet
  have hdiff_eq : ∑ C ∈ Ws59Dual.cliqueFam G L with C.card = r, x C -
      ∑ C ∈ cleanSet, x C = ∑ C ∈ dirtySet, x C := by
    have := Finset.sum_sdiff hclean_sub (f := x)
    linarith only [this]
  rw [hdiff_eq]
  let U_all : Finset (Fin n) := Finset.univ.biUnion U
  let E_bad : Finset (Sym2 (Fin n)) :=
    G.edgeFinset.filter (fun e ↦
      (∃ v ∈ e, v ∉ U_all) ∨
      (∃ i : Fin K, ∀ v ∈ e, v ∈ U i) ∨
      (∃ i i' : Fin K, i ≠ i' ∧ ¬ G.IsUniform ε_reg (V_raw i) (V_raw i') ∧
        ∃ u ∈ U i, ∃ v ∈ U i', e = s(u, v)))
  have hdirty_hit : ∀ C ∈ dirtySet, ∃ e ∈ E_bad, e ∈ Ws59Dual.edgesIn G C := by
    intro C hC
    rw [Finset.mem_sdiff, Finset.mem_filter] at hC
    rcases hC with ⟨⟨hC_fam, hC_card⟩, hnot_clean⟩
    have hC_clq : G.IsClique (C : Set (Fin n)) := (Finset.mem_filter.mp hC_fam).2.2.2
    by_cases hout : ∃ v ∈ C, v ∉ U_all
    · rcases hout with ⟨v, hvC, hv_out⟩
      obtain ⟨u, huC, huv⟩ : ∃ u ∈ C, u ≠ v := by
        have hgt1 : 1 < C.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
        by_cases hav : a = v
        · exact ⟨b, hb, by subst hav; exact hab.symm⟩
        · exact ⟨a, ha, hav⟩
      refine ⟨s(v, u), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (hC_clq hvC huC huv.symm),
        Or.inl ⟨v, by simp, hv_out⟩⟩, ?_⟩
      simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨hC_clq hvC huC huv.symm, fun w hw ↦ ?_⟩
      simp only [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    · push Not at hout
      have hpart_u : ∀ {i₁ i₂ : Fin K} {v : Fin n}, v ∈ U i₁ → v ∈ U i₂ → i₁ = i₂ := by
        intro i₁ i₂ v ha hb; by_contra hne
        exact Finset.disjoint_left.mp (hU_disj i₁ i₂ hne) ha hb
      by_cases hsame : ∃ i : Fin K, ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ u ∈ U i ∧ v ∈ U i
      · rcases hsame with ⟨i, u, huC, v, hvC, huv, huU, hvU⟩
        refine ⟨s(u, v), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (hC_clq huC hvC huv),
          Or.inr (Or.inl ⟨i, fun w hw ↦ by
            simp only [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption⟩)⟩, ?_⟩
        simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨hC_clq huC hvC huv, fun w hw ↦ ?_⟩
        simp only [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
      · push Not at hsame
        let S : Finset (Fin K) := Finset.univ.filter (fun i ↦ (C ∩ U i).Nonempty)
        have hS_each1 : ∀ i ∈ S, (C ∩ U i).card = 1 := by
          intro i hi
          have hne := (Finset.mem_filter.mp hi).2
          have hle1 : (C ∩ U i).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro u hu v hv
            rw [Finset.mem_inter] at hu hv
            by_contra huv
            exact hsame i u hu.1 v hv.1 huv hu.2 hv.2
          have hge1 : 1 ≤ (C ∩ U i).card := Finset.card_pos.mpr hne
          omega
        have hS_cov : ∀ v ∈ C, ∃ i ∈ S, v ∈ U i := by
          intro v hvC
          rcases Finset.mem_biUnion.mp (hout v hvC) with ⟨i, _, hvi⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨v, Finset.mem_inter.mpr ⟨hvC, hvi⟩⟩⟩, hvi⟩
        have hS_card : S.card = r := by
          have hbij : C.card = ∑ i ∈ S, (C ∩ U i).card := by
            rw [← Finset.card_biUnion]
            · congr 1
              ext v
              simp only [Finset.mem_biUnion, Finset.mem_inter]
              constructor
              · intro hvC; obtain ⟨i, hiS, hvi⟩ := hS_cov v hvC; exact ⟨i, hiS, hvC, hvi⟩
              · rintro ⟨_, _, hvC, _⟩; exact hvC
            · intro i₁ _ i₂ _ hne
              exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
                (hU_disj i₁ i₂ hne)
          rw [Finset.sum_congr rfl hS_each1, Finset.sum_const, smul_eq_mul, mul_one] at hbij
          omega
        have hnot_good : ¬ ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → G.IsUniform ε_reg (V_raw i) (V_raw i') := by
          intro hgood
          apply hnot_clean
          simp only [cleanSet, Finset.mem_filter]
          exact ⟨hC_fam, hC_card, S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩,
            hS_each1, hS_cov, hgood⟩
        push Not at hnot_good
        rcases hnot_good with ⟨i, hiS, i', hi'S, hii', hnot_unif⟩
        obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hiS).2
        obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi'S).2
        rw [Finset.mem_inter] at hu hv
        have huv : u ≠ v := fun h ↦ hii' (hpart_u hu.2 (h ▸ hv.2))
        refine ⟨s(u, v), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (hC_clq hu.1 hv.1 huv),
          Or.inr (Or.inr ⟨i, i', hii', hnot_unif, u, hu.2, v, hv.2, rfl⟩)⟩, ?_⟩
        simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨hC_clq hu.1 hv.1 huv, fun w hw ↦ ?_⟩
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact hu.1
        · exact hv.1
  have hsum_le_bad := sum_x_hitting_edges_le G hx E_bad (Finset.filter_subset _ _) dirtySet
    (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) hdirty_hit
  let E1 := G.edgeFinset.filter (fun e ↦ ∃ v ∈ e, v ∉ U_all)
  let E2 := G.edgeFinset.filter (fun e ↦ ∃ i : Fin K, ∀ v ∈ e, v ∈ U i)
  let E3 := G.edgeFinset.filter (fun e ↦ ∃ i i' : Fin K, i ≠ i' ∧
    ¬ G.IsUniform ε_reg (V_raw i) (V_raw i') ∧ ∃ u ∈ U i, ∃ v ∈ U i', e = s(u, v))
  have hE_bad_sub : E_bad ⊆ E1 ∪ E2 ∪ E3 := by
    intro e he
    rw [Finset.mem_filter] at he
    rcases he.2 with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he.1, h1⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he.1, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he.1, h3⟩)
  have hE1_card : E1.card ≤ K * n := by
    have hU_all_card : U_all.card = K * m := by
      rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ hU_disj i₁ i₂ hne)]
      simp [hU_card]
    have hout_card : (Finset.univ \ U_all).card ≤ K := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U_all)
      rw [hU_all_card, Finset.card_univ, Fintype.card_fin] at h1
      have h2 : n < K * m + K := by
        have := Nat.lt_div_mul_add hK_pos (a := n)
        have h3 : n / K * K + K = K * m + K := by rw [hm_eq]; ring
        omega
      omega
    have hE1_sub : E1 ⊆ ((Finset.univ \ U_all) ×ˢ (Finset.univ : Finset (Fin n))).image
        (fun p : Fin n × Fin n ↦ s(p.1, p.2)) := by
      intro e he
      rw [Finset.mem_filter] at he
      induction e using Sym2.ind with
      | h a b =>
        rcases he.2 with ⟨v, hv, hvout⟩
        simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_image.mpr ⟨(v, b),
            Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvout⟩, Finset.mem_univ _⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨(v, a),
            Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvout⟩, Finset.mem_univ _⟩, Sym2.eq_swap⟩
    calc E1.card ≤ (((Finset.univ \ U_all) ×ˢ (Finset.univ : Finset (Fin n))).image
            (fun p : Fin n × Fin n ↦ s(p.1, p.2))).card := Finset.card_le_card hE1_sub
      _ ≤ ((Finset.univ \ U_all) ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_image_le
      _ = (Finset.univ \ U_all).card * n := by simp
      _ ≤ K * n := Nat.mul_le_mul_right n hout_card
  have hE2_card : E2.card ≤ K * m ^ 2 := by
    have hE2_sub : E2 ⊆ Finset.univ.biUnion (fun i : Fin K ↦
        (U i ×ˢ U i).image (fun p : Fin n × Fin n ↦ s(p.1, p.2))) := by
      intro e he
      rw [Finset.mem_filter] at he
      induction e using Sym2.ind with
      | h a b =>
        rcases he.2 with ⟨i, hi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr
          ⟨(a, b), Finset.mem_product.mpr ⟨hi a (by simp), hi b (by simp)⟩, rfl⟩⟩
    calc E2.card ≤ ∑ i : Fin K, ((U i ×ˢ U i).image (fun p : Fin n × Fin n ↦ s(p.1, p.2))).card :=
          (Finset.card_le_card hE2_sub).trans Finset.card_biUnion_le
      _ ≤ ∑ i : Fin K, (U i ×ˢ U i).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = K * m ^ 2 := by simp [hU_card, sq]
  have hE3_card : (E3.card : ℝ) ≤ ε_reg * ((K : ℝ) * (m : ℝ)) ^ 2 := by
    let badPairs : Finset (Fin K × Fin K) :=
      (Finset.univ : Finset (Fin K)).offDiag.filter
        (fun p ↦ ¬ G.IsUniform ε_reg (V_raw p.1) (V_raw p.2))
    have hE3_sub : E3 ⊆ badPairs.biUnion (fun p ↦
        (U p.1 ×ˢ U p.2).image (fun x : Fin n × Fin n ↦ s(x.1, x.2))) := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases he.2 with ⟨i, i', hii', hnu, u, hu, v, hv, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨(i, i'),
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hii'⟩, hnu⟩,
        Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩⟩
    have hbad_le_nonu : badPairs.card ≤ (P_reg.nonUniforms G ε_reg).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (V_raw p.1, V_raw p.2)) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hp
        rw [Finset.mem_coe, Finpartition.mk_mem_nonUniforms]
        exact ⟨hV_raw_mem p.1, hV_raw_mem p.2, fun h ↦ hp.1.2.2 (hV_raw_inj h), hp.2⟩
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (hV_raw_inj (congrArg Prod.fst heq)) (hV_raw_inj (congrArg Prod.snd heq))
    have hE3_le : E3.card ≤ badPairs.card * m ^ 2 := by
      calc E3.card ≤ ∑ p ∈ badPairs, ((U p.1 ×ˢ U p.2).image
              (fun x : Fin n × Fin n ↦ s(x.1, x.2))).card :=
            (Finset.card_le_card hE3_sub).trans Finset.card_biUnion_le
        _ ≤ ∑ p ∈ badPairs, (U p.1 ×ˢ U p.2).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = badPairs.card * m ^ 2 := by simp [hU_card, sq]
    have hE3R : (E3.card : ℝ) ≤ ((P_reg.nonUniforms G ε_reg).card : ℝ) * (m : ℝ) ^ 2 := by
      exact_mod_cast hE3_le.trans (Nat.mul_le_mul_right (m ^ 2) hbad_le_nonu)
    have hnonu_ub : ((P_reg.nonUniforms G ε_reg).card : ℝ) ≤ (K : ℝ) ^ 2 * ε_reg := by
      have h1 := hP_unif
      rw [Finpartition.IsUniform, hK_eq] at h1
      have hKK : ((K * (K - 1) : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
        have hnat : K * (K - 1) ≤ K ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_left K (Nat.sub_le K 1)
        exact_mod_cast hnat
      exact h1.trans (mul_le_mul_of_nonneg_right hKK hε_reg_pos.le)
    have hmul := mul_le_mul_of_nonneg_right hnonu_ub (sq_nonneg (m : ℝ))
    linarith only [hE3R, hmul, (by ring : (K : ℝ) ^ 2 * ε_reg * (m : ℝ) ^ 2 = ε_reg * ((K : ℝ) * (m : ℝ)) ^ 2)]
  have hE_bad_R : (E_bad.card : ℝ) ≤ (K : ℝ) * (n : ℝ) + (K : ℝ) * (m : ℝ) ^ 2 +
      ε_reg * ((K : ℝ) * (m : ℝ)) ^ 2 := by
    have h1 : E_bad.card ≤ E1.card + E2.card + E3.card :=
      (Finset.card_le_card hE_bad_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h1R : (E_bad.card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) := by exact_mod_cast h1
    have hE1R : (E1.card : ℝ) ≤ (K : ℝ) * (n : ℝ) := by exact_mod_cast hE1_card
    have hE2R : (E2.card : ℝ) ≤ (K : ℝ) * (m : ℝ) ^ 2 := by exact_mod_cast hE2_card
    linarith only [h1R, hE1R, hE2R, hE3_card]
  have hKn_bound : (K : ℝ) * (n : ℝ) ≤ (η₁ / 8) * (n : ℝ) ^ 2 := by
    have hmul1 : (K : ℝ) * (8 / η₁) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hm_ceil (Nat.cast_nonneg K)).trans hKm_le_nR
    have hK_le : (K : ℝ) ≤ (η₁ / 8) * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hmul1 (by positivity : 0 ≤ η₁ / 8)
      have h2 : (K : ℝ) * (8 / η₁) * (η₁ / 8) = (K : ℝ) := by field_simp
      linarith only [h1, h2]
    have := mul_le_mul_of_nonneg_right hK_le hn_pos.le
    linarith only [this, (by ring : (η₁ / 8) * (n : ℝ) * (n : ℝ) = (η₁ / 8) * (n : ℝ) ^ 2)]
  have hsq : ((K : ℝ) * (m : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hKm_le_nR 2
  have hKm2_bound : (K : ℝ) * (m : ℝ) ^ 2 ≤ (η₁ / 8) * (n : ℝ) ^ 2 := by
    have h1 : (K : ℝ) * (m : ℝ) ^ 2 * (8 / η₁) ≤ (n : ℝ) ^ 2 := by
      have hle := mul_le_mul_of_nonneg_left hK_ceil (by positivity : 0 ≤ (K : ℝ) * (m : ℝ) ^ 2)
      have heq : (K : ℝ) * (m : ℝ) ^ 2 * (K : ℝ) = ((K : ℝ) * (m : ℝ)) ^ 2 := by ring
      linarith only [hle, hsq, heq]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ η₁ / 8)
    have h3 : (K : ℝ) * (m : ℝ) ^ 2 * (8 / η₁) * (η₁ / 8) = (K : ℝ) * (m : ℝ) ^ 2 := by field_simp
    linarith only [h2, h3]
  have hE3_bound : ε_reg * ((K : ℝ) * (m : ℝ)) ^ 2 ≤ (η₁ / 8) * (n : ℝ) ^ 2 :=
    mul_le_mul hε_reg_η₁ hsq (by positivity) (by positivity)
  linarith only [hsum_le_bad, hE_bad_R, hKn_bound, hKm2_bound, hE3_bound, hn2_pos, hη₁_pos]

/-- Pair load conservation across all clique sizes `3 .. L`:
`∑ j : Fin (L - 2), pairLoad (j + 3) (cleanWeight ... (j + 3)) i i' ≤ e(G[U i, U i'])`. -/
private lemma clean_cliques_pairLoad_le {n L K : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x : Finset (Fin n) → ℝ} (hx : Ws59Dual.IsFracPartition G L x) (ε_reg : ℝ)
    (V_raw U : Fin K → Finset (Fin n)) (hU_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (U i₁) (U i₂))
    {i i' : Fin K} (hii' : i ≠ i') :
    ∑ j : Fin (L - 2),
        Ws59Subsample.pairLoad (j.1 + 3) (cleanWeight G L x ε_reg V_raw U (j.1 + 3)) i i' ≤
      ((G.interedges (U i) (U i')).card : ℝ) := by
  classical
  have hclean_unique : ∀ {C S₁ S₂}, isCleanClique G ε_reg V_raw U C S₁ →
      isCleanClique G ε_reg V_raw U C S₂ → S₁ = S₂ := isCleanClique_unique G ε_reg V_raw U hU_disj
  let E_ii' : Finset (Sym2 (Fin n)) :=
    (G.interedges (U i) (U i')).image (fun p : Fin n × Fin n ↦ s(p.1, p.2))
  have hE_ii'_sub : E_ii' ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    rw [SimpleGraph.interedges, Rel.mk_mem_interedges_iff] at huv
    exact SimpleGraph.mem_edgeFinset.mpr huv.2.2
  have hE_ii'_card : (E_ii'.card : ℝ) ≤ ((G.interedges (U i) (U i')).card : ℝ) := by
    exact_mod_cast Finset.card_image_le
  let F : Finset (Finset (Fin n)) :=
    (Ws59Dual.cliqueFam G L).filter (fun C ↦
      ∃ j : Fin (L - 2), C.card = j.1 + 3 ∧
        ∃ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3),
          i ∈ S ∧ i' ∈ S ∧ isCleanClique G ε_reg V_raw U C S)
  have hsum_eq :
      ∑ j : Fin (L - 2),
        Ws59Subsample.pairLoad (j.1 + 3) (cleanWeight G L x ε_reg V_raw U (j.1 + 3)) i i' =
      ∑ C ∈ F, x C := by
    have hlhs :
        ∑ j : Fin (L - 2),
          Ws59Subsample.pairLoad (j.1 + 3) (cleanWeight G L x ε_reg V_raw U (j.1 + 3)) i i' =
        ∑ C ∈ Ws59Dual.cliqueFam G L,
          ∑ j : Fin (L - 2),
            ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3) with i ∈ S ∧ i' ∈ S,
              if C.card = j.1 + 3 ∧ isCleanClique G ε_reg V_raw U C S then x C else 0 := by
      have hstep1 : ∀ j : Fin (L - 2),
          Ws59Subsample.pairLoad (j.1 + 3) (cleanWeight G L x ε_reg V_raw U (j.1 + 3)) i i' =
          ∑ C ∈ Ws59Dual.cliqueFam G L,
            ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3) with i ∈ S ∧ i' ∈ S,
              if C.card = j.1 + 3 ∧ isCleanClique G ε_reg V_raw U C S then x C else 0 := by
        intro j
        unfold Ws59Subsample.pairLoad
        trans ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3) with i ∈ S ∧ i' ∈ S,
            ∑ C ∈ Ws59Dual.cliqueFam G L,
              if C.card = j.1 + 3 ∧ isCleanClique G ε_reg V_raw U C S then x C else 0
        · refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
          simp only [cleanWeight, ite_eq_left hScard]
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          by_cases hC : C.card = j.1 + 3 ∧ isCleanClique G ε_reg V_raw U C S <;> simp [hC]
        · rw [Finset.sum_comm]
      simp_rw [hstep1]
      rw [Finset.sum_comm]
    rw [hlhs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    by_cases hC : ∃ j : Fin (L - 2), C.card = j.1 + 3 ∧
        ∃ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3),
          i ∈ S ∧ i' ∈ S ∧ isCleanClique G ε_reg V_raw U C S
    · rw [ite_eq_left hC]
      rcases hC with ⟨j₀, hj₀, S₀, hS₀_mem, hiS₀, hi'S₀, hcl₀⟩
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single S₀]
        · rw [ite_eq_left ⟨hj₀, hcl₀⟩]
        · intro S _ hSne
          rw [ite_eq_right (fun h ↦ hSne (hclean_unique h.2 hcl₀))]
        · intro hnot
          exact (hnot (Finset.mem_filter.mpr ⟨hS₀_mem, hiS₀, hi'S₀⟩)).elim
      · intro j _ hjne
        refine Finset.sum_eq_zero fun S _ ↦ ?_
        rw [ite_eq_right (fun h ↦ hjne (Fin.ext (by omega)))]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [ite_eq_right hC]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun S hS ↦ ?_
      rw [ite_eq_right (fun h ↦ hC ⟨j, h.1, S, (Finset.mem_filter.mp hS).1,
        (Finset.mem_filter.mp hS).2.1, (Finset.mem_filter.mp hS).2.2, h.2⟩)]
  have hF_hit : ∀ C ∈ F, ∃ e ∈ E_ii', e ∈ Ws59Dual.edgesIn G C := by
    intro C hC
    simp only [F, Finset.mem_filter] at hC
    rcases hC with ⟨hC_fam, j, _, S, _, hiS, hi'S, hcl⟩
    have hC_clq : G.IsClique (C : Set (Fin n)) := (Finset.mem_filter.mp hC_fam).2.2.2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (C ∩ U i).card by rw [hcl.1 i hiS]; norm_num)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (C ∩ U i').card by rw [hcl.1 i' hi'S]; norm_num)
    rw [Finset.mem_inter] at hu hv
    have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp (hU_disj i i' hii') hu.2 (h ▸ hv.2)
    have hadj : G.Adj u v := hC_clq hu.1 hv.1 huv
    refine ⟨s(u, v), Finset.mem_image.mpr ⟨(u, v),
      Rel.mk_mem_interedges_iff.mpr ⟨hu.2, hv.2, hadj⟩, rfl⟩, ?_⟩
    simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨hadj, fun w hw ↦ ?_⟩
    simp only [Sym2.mem_iff] at hw
    rcases hw with rfl | rfl
    · exact hu.1
    · exact hv.1
  have hF_sub : F ⊆ Ws59Dual.cliqueFam G L := fun C hC ↦ by
    simp only [F, Finset.mem_filter] at hC
    exact hC.1
  rw [hsum_eq]
  exact (sum_x_hitting_edges_le G hx E_ii' hE_ii'_sub F hF_sub hF_hit).trans hE_ii'_card

/-- Total clean weight for size `r` (`r ≥ 3`) is bounded by `n²`. -/
private lemma cleanWeight_sum_le_n2 {n L K r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {x : Finset (Fin n) → ℝ} (hx : Ws59Dual.IsFracPartition G L x) (ε_reg : ℝ)
    (V_raw U : Fin K → Finset (Fin n)) (hU_disj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (U i₁) (U i₂))
    (hr3 : 3 ≤ r) :
    ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, cleanWeight G L x ε_reg V_raw U r S ≤
      (n : ℝ) ^ 2 := by
  classical
  have hclean_unique : ∀ {C S₁ S₂}, isCleanClique G ε_reg V_raw U C S₁ →
      isCleanClique G ε_reg V_raw U C S₂ → S₁ = S₂ := isCleanClique_unique G ε_reg V_raw U hU_disj
  have hdisj_w0 :
      ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, cleanWeight G L x ε_reg V_raw U r S ≤
      ∑ C ∈ Ws59Dual.cliqueFam G L with C.card = r, x C := by
    have hlhs :
        ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, cleanWeight G L x ε_reg V_raw U r S =
        ∑ C ∈ Ws59Dual.cliqueFam G L,
          ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r,
            if C.card = r ∧ isCleanClique G ε_reg V_raw U C S then x C else 0 := by
      trans ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r,
          ∑ C ∈ Ws59Dual.cliqueFam G L,
            if C.card = r ∧ isCleanClique G ε_reg V_raw U C S then x C else 0
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        simp only [cleanWeight, ite_eq_left (Finset.mem_powersetCard.mp hS).2]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        by_cases hC : C.card = r ∧ isCleanClique G ε_reg V_raw U C S <;> simp [hC]
      · rw [Finset.sum_comm]
    rw [hlhs, Finset.sum_filter]
    refine Finset.sum_le_sum fun C _ ↦ ?_
    by_cases hcard : C.card = r
    · rw [ite_eq_left hcard]
      by_cases hex : ∃ S₀ ∈ (Finset.univ : Finset (Fin K)).powersetCard r,
          isCleanClique G ε_reg V_raw U C S₀
      · rcases hex with ⟨S₀, hS₀, hcl₀⟩
        rw [Finset.sum_eq_single S₀]
        · rw [ite_eq_left ⟨hcard, hcl₀⟩]
        · intro S _ hne
          rw [ite_eq_right (fun h ↦ hne (hclean_unique h.2 hcl₀))]
        · intro hnot; exact (hnot hS₀).elim
      · push Not at hex
        have hz : ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r,
            (if C.card = r ∧ isCleanClique G ε_reg V_raw U C S then x C else 0) = 0 := by
          refine Finset.sum_eq_zero fun S hS ↦ ?_
          rw [ite_eq_right (fun h ↦ hex S hS h.2)]
        rw [hz]; exact hx.1 C
    · rw [ite_eq_right hcard]
      have hz : ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r,
          (if C.card = r ∧ isCleanClique G ε_reg V_raw U C S then x C else 0) = 0 := by
        refine Finset.sum_eq_zero fun S _ ↦ ?_
        rw [ite_eq_right (fun h ↦ hcard h.1)]
      rw [hz]
  have hsub_e : ∑ C ∈ Ws59Dual.cliqueFam G L with C.card = r, x C ≤ (G.edgeFinset.card : ℝ) := by
    refine sum_x_hitting_edges_le G hx G.edgeFinset Finset.Subset.rfl _ (Finset.filter_subset _ _) ?_
    intro C hC
    rw [Finset.mem_filter] at hC
    have hC_clq : G.IsClique (C : Set (Fin n)) := (Finset.mem_filter.mp hC.1).2.2.2
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (hC_clq hu hv huv), ?_⟩
    simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨hC_clq hu hv huv, fun w hw ↦ ?_⟩
    simp only [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
  have hge_card : (G.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : G.edgeFinset.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := by
      have hsub : G.edgeFinset ⊆ (Finset.univ : Finset (Fin n × Fin n)).image
          (fun p : Fin n × Fin n ↦ s(p.1, p.2)) := by
        intro e _
        induction e using Sym2.ind with
        | h a b => exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have h1R : (G.edgeFinset.card : ℝ) ≤ ((Finset.univ : Finset (Fin n × Fin n)).card : ℝ) := by
      exact_mod_cast h1
    simpa [sq] using h1R
  exact hdisj_w0.trans (hsub_e.trans hge_card)

/- ### 4. Main Lemma 3.4 theorem -/

/-- **Okechukwu Lemma 3.4**: for every fixed `L ≥ 2` and `η > 0`, every sufficiently large graph
`G` on `n` vertices has a clique edge partition `P` of size at most `qLStar G L + η * n²`. -/
theorem qL_le_qLStar_add (L : ℕ) (hL : 2 ≤ L) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ∃ P : Finset (Finset (Fin n)), G.IsCliqueEdgePartition P ∧
        (P.card : ℝ) ≤ Ws59Dual.qLStar G L + η * (n : ℝ) ^ 2 := by
  classical
  let t : ℕ := L - 2
  -- Handle `L = 2` directly (`qLStar G 2 = e(G)`).
  by_cases hL2 : L = 2
  · subst hL2
    refine ⟨1, fun n hn G _ ↦ ?_⟩
    obtain ⟨P, hP_part, hP_card⟩ := SimpleGraph.exists_isCliqueEdgePartition_card_eq G
    have hq_eq : (G.edgeFinset.card : ℝ) ≤ Ws59Dual.qLStar G 2 + η * (n : ℝ) ^ 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      obtain ⟨x, hx, hx_le⟩ := exists_fracPartition_near_qLStar G le_rfl (by positivity : 0 < η * (n : ℝ) ^ 2)
      have hsav := sum_fracPartition_eq_edges_sub_savings G le_rfl hx
      have hzero : (∑ j : Fin (2 - 2), (((j.1 + 3).choose 2 : ℝ) - 1) *
          ∑ K ∈ Ws59Dual.cliqueFam G 2 with K.card = j.1 + 3, x K) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j
      rw [hzero, sub_zero] at hsav
      linarith only [hsav, hx_le]
    exact ⟨P, hP_part, by rw [hP_card]; exact hq_eq⟩
  -- Now `L ≥ 3`, so `t = L - 2 ≥ 1`.
  have hL3 : 3 ≤ L := by omega
  have ht_pos : 0 < t := by omega
  have hLR_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  -- Step 1: Choose per-size waste `η₁` and pair-load threshold `d₀`.
  let η₁ : ℝ := min (1 / 4) (η / (32 * (L : ℝ) ^ 3))
  have hη₁_pos : 0 < η₁ := by positivity
  have hη₁_le1 : η₁ ≤ 1 / 4 := min_le_left _ _
  have hη₁_leη : η₁ ≤ η / (32 * (L : ℝ) ^ 3) := min_le_right _ _
  let d₀ : ℝ := min (η₁ / 4) (1 / 4)
  have hd₀_pos : 0 < d₀ := by positivity
  have hd₀_le1 : d₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hd₀_leη₁ : d₀ ≤ η₁ / 4 := min_le_left _ _
  let α : ℝ := min (η₁ / 4) (1 / 4)
  have hα_pos : 0 < α := by positivity
  have hα_le1 : α ≤ 1 / 4 := min_le_right _ _
  have hα_leη₁ : α ≤ η₁ / 4 := min_le_left _ _
  -- Step 2: Obtain `ε_cnt(j), ε_d(j), m_pack(j, K)` from `Ws59KrPack.pack_single_Kr_from_regular`
  -- for each `j : Fin t` (corresponding to clique size `r = j.1 + 3`).
  have hpack_all : ∀ j : Fin t,
      ∃ ε_cnt : ℝ, 0 < ε_cnt ∧ ∃ ε_d : ℝ, 0 < ε_d ∧
        ∀ K : ℕ, ∃ m_min : ℕ, 1 ≤ m_min ∧
          ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
            (m : ℕ), m_min ≤ m →
            ∀ (U : Fin K → Finset (Fin n)),
              (∀ i, (U i).card = m) →
              (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (U i₁) (U i₂)) →
              ∀ (w : Finset (Fin K) → ℝ),
                (∀ S, 0 ≤ w S) →
                (∀ i₁ i₂, i₁ ≠ i₂ → Ws59Subsample.pairLoad (j.1 + 3) w i₁ i₂ ≤ (m : ℝ) ^ 2) →
                (∀ i₁ i₂, i₁ ≠ i₂ →
                  Ws59Subsample.pairLoad (j.1 + 3) w i₁ i₂ = 0 ∨
                    (d₀ / 2) * (m : ℝ) ^ 2 ≤ Ws59Subsample.pairLoad (j.1 + 3) w i₁ i₂) →
                (∀ i₁ i₂, i₁ ≠ i₂ → 0 < Ws59Subsample.pairLoad (j.1 + 3) w i₁ i₂ →
                  G.IsUniform ε_cnt (U i₁) (U i₂) ∧
                  |(G.edgeDensity (U i₁) (U i₂) : ℝ) -
                    Ws59Subsample.pairLoad (j.1 + 3) w i₁ i₂ / (m : ℝ) ^ 2| ≤ ε_d) →
                ∃ M : Finset (Finset (Fin n)),
                  (∀ C ∈ M, C.card = j.1 + 3 ∧ G.IsClique (C : Set (Fin n))) ∧
                  (∀ C₁ ∈ M, ∀ C₂ ∈ M, C₁ ≠ C₂ →
                    Disjoint (Ws59Dual.edgesIn G C₁) (Ws59Dual.edgesIn G C₂)) ∧
                  (1 - η₁) * (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w S) ≤
                    (M.card : ℝ) := fun j ↦
    Ws59KrPack.pack_single_Kr_from_regular (j.1 + 3) (by omega) hη₁_pos (by positivity)
      (by linarith only [hd₀_le1])
  choose ε_cnt hε_cnt_pos ε_d hε_d_pos m_pack hm_pack_pos hm_pack using hpack_all
  have : Nonempty (Fin t) := ⟨⟨0, ht_pos⟩⟩
  let ε_cnt_min : ℝ := (Finset.univ.image ε_cnt).min' (Finset.univ_nonempty.image _)
  have hε_cnt_min_pos : 0 < ε_cnt_min := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
      (Finset.min'_mem (Finset.univ.image ε_cnt) (Finset.univ_nonempty.image _))
    dsimp only [ε_cnt_min]
    rw [← hj]
    exact hε_cnt_pos j
  have hε_cnt_min_le : ∀ j : Fin t, ε_cnt_min ≤ ε_cnt j := fun j ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let ε_d_min : ℝ := (Finset.univ.image ε_d).min' (Finset.univ_nonempty.image _)
  have hε_d_min_pos : 0 < ε_d_min := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
      (Finset.min'_mem (Finset.univ.image ε_d) (Finset.univ_nonempty.image _))
    dsimp only [ε_d_min]
    rw [← hj]
    exact hε_d_pos j
  have hε_d_min_le : ∀ j : Fin t, ε_d_min ≤ ε_d j := fun j ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  -- Step 3: Choose `ε_peel` and `m_peel` for `Ws59Subsample.multipeel_bipartite t`.
  let ε_peel : ℝ := min (1 / (4 * (3 : ℝ) ^ t))
    (min (ε_cnt_min / (2 * (3 : ℝ) ^ t))
      (min (ε_d_min / ((3 : ℝ) ^ t))
        (α * d₀ / ((t : ℝ) * (3 : ℝ) ^ t))))
  have hε_peel_pos : 0 < ε_peel := by
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    positivity
  have h3t_pos : (0 : ℝ) < (3 : ℝ) ^ t := by positivity
  have hε_peel_ub1 : (3 : ℝ) ^ t * ε_peel ≤ 1 := by
    have h1 : ε_peel ≤ 1 / (4 * (3 : ℝ) ^ t) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_left h1 h3t_pos.le
    have h3 : (3 : ℝ) ^ t * (1 / (4 * (3 : ℝ) ^ t)) = 1 / 4 := by field_simp
    linarith only [h2, h3]
  have hε_peel_cnt : 2 * (3 : ℝ) ^ t * ε_peel ≤ ε_cnt_min := by
    have h1 : ε_peel ≤ ε_cnt_min / (2 * (3 : ℝ) ^ t) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (3 : ℝ) ^ t)
    have h3 : 2 * (3 : ℝ) ^ t * (ε_cnt_min / (2 * (3 : ℝ) ^ t)) = ε_cnt_min := by field_simp
    linarith only [h2, h3]
  have hε_peel_d : (3 : ℝ) ^ t * ε_peel ≤ ε_d_min := by
    have h1 : ε_peel ≤ ε_d_min / (3 : ℝ) ^ t :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 h3t_pos.le
    have h3 : (3 : ℝ) ^ t * (ε_d_min / (3 : ℝ) ^ t) = ε_d_min := by field_simp
    linarith only [h2, h3]
  have hε_peel_slack : (t : ℝ) * ((3 : ℝ) ^ t * ε_peel) ≤ α * d₀ := by
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    have h1 : ε_peel ≤ α * d₀ / ((t : ℝ) * (3 : ℝ) ^ t) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (t : ℝ) * (3 : ℝ) ^ t)
    have h3 : (t : ℝ) * (3 : ℝ) ^ t * (α * d₀ / ((t : ℝ) * (3 : ℝ) ^ t)) = α * d₀ := by field_simp
    linarith only [h2, h3]
  obtain ⟨m_peel, hm_peel⟩ := Ws59Subsample.multipeel_bipartite t hε_peel_pos hε_peel_ub1
  -- Step 4: Choose regularity parameters `ε_reg`, `l_reg`, and bound `K_max`.
  let ε_reg : ℝ := min (ε_peel / 2) (min (η₁ / 8) (1 / 4))
  have hε_reg_pos : 0 < ε_reg := by positivity
  have hε_reg_peel : 2 * ε_reg ≤ ε_peel := by linarith only [min_le_left (ε_peel / 2) (min (η₁ / 8) (1 / 4))]
  have hε_reg_η₁ : ε_reg ≤ η₁ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_reg_half : ε_reg ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  let l_reg : ℕ := max 2 (Nat.ceil (8 / η₁))
  let K_max : ℕ := SzemerediRegularity.bound ε_reg l_reg
  -- Choose `m_req` dominating `m_peel`, `Nat.ceil (8 / η₁)`, and all `m_pack j K` for `K ≤ K_max`.
  let m_pack_max : ℕ :=
    ((Finset.range (K_max + 1)) ×ˢ (Finset.univ : Finset (Fin t))).sup (fun p ↦ m_pack p.2 p.1)
  let m_req : ℕ := max 2 (max m_peel (max m_pack_max (Nat.ceil (8 / η₁))))
  let N : ℕ := max l_reg (K_max * m_req)
  refine ⟨N, fun n hn G _ ↦ ?_⟩
  have hK_max_pos : 1 ≤ K_max := SzemerediRegularity.bound_pos ε_reg l_reg
  have hm_req_ge2 : 2 ≤ m_req := le_max_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := le_trans (le_max_left 2 _) (le_trans (le_max_left _ _) hn)
    exact_mod_cast (by omega : 0 < n)
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  -- Step 5: Pick a near-optimal fractional `L`-clique partition `x`.
  obtain ⟨x, hx, hx_near⟩ :=
    exists_fracPartition_near_qLStar G hL (by positivity : 0 < (η / 4) * (n : ℝ) ^ 2)
  -- Step 6: Apply Szemerédi Regularity Lemma to `G`.
  have hl_le_n : l_reg ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact le_trans (le_max_left _ _) hn
  obtain ⟨P_reg, hP_eq, hP_lb, hP_ub, hP_unif⟩ := szemeredi_regularity G hε_reg_pos hl_le_n
  let K : ℕ := P_reg.parts.card
  have hK_lb : l_reg ≤ K := hP_lb
  have hK_ub : K ≤ K_max := hP_ub
  have hK_pos : 0 < K := by have : 2 ≤ l_reg := le_max_left _ _; omega
  let m : ℕ := n / K
  have hm_ge_req : m_req ≤ m := by
    have hmul : K * m_req ≤ n :=
      (Nat.mul_le_mul_right m_req hK_ub).trans (le_trans (le_max_right _ _) hn)
    exact (Nat.le_div_iff_mul_le hK_pos).mpr (by rw [mul_comm]; exact hmul)
  have hm_ge1 : 1 ≤ m := by omega
  have hm_ge_peel : m_peel ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge_req
  have hm_ge_pack : ∀ j : Fin t, m_pack j K ≤ m := fun j ↦ by
    have h1 : m_pack j K ≤ m_pack_max :=
      Finset.le_sup (f := fun p : ℕ × Fin t ↦ m_pack p.2 p.1) (b := (K, j))
        (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hK_ub), Finset.mem_univ j⟩)
    exact le_trans h1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hm_ge_req)))
  -- Enumerate `P_reg.parts` by `Fin K` and shrink each part to exact size `m`.
  let partEquiv : Fin K ≃ P_reg.parts := (Fintype.equivFinOfCardEq (Fintype.card_coe P_reg.parts)).symm
  let V_raw : Fin K → Finset (Fin n) := fun i ↦ (partEquiv i).1
  have hV_raw_mem : ∀ i, V_raw i ∈ P_reg.parts := fun i ↦ (partEquiv i).2
  have hV_raw_inj : Function.Injective V_raw := fun i₁ i₂ h ↦ partEquiv.injective (Subtype.ext h)
  have hV_raw_card : ∀ i, m ≤ (V_raw i).card ∧ (V_raw i).card ≤ m + 1 := fun i ↦ by
    have h1 := hP_eq.average_le_card_part (hV_raw_mem i)
    have h2 := hP_eq.card_part_le_average_add_one (hV_raw_mem i)
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    exact ⟨h1, h2⟩
  have hU_exists : ∀ i : Fin K, ∃ U' ⊆ V_raw i, U'.card = m :=
    fun i ↦ Finset.exists_subset_card_eq (hV_raw_card i).1
  choose U hU_sub hU_card using hU_exists
  have hU_disj : ∀ i₁ i₂ : Fin K, i₁ ≠ i₂ → Disjoint (U i₁) (U i₂) := fun i₁ i₂ hne ↦
    Disjoint.mono (hU_sub i₁) (hU_sub i₂)
      (P_reg.disjoint (hV_raw_mem i₁) (hV_raw_mem i₂) (fun h ↦ hne (hV_raw_inj h)))
  have hKm_le_n : K * m ≤ n := Nat.mul_div_le n K
  have hKm_le_nR : (K : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hKm_le_n
  -- Uniform pairs `(i, j)` in `V_raw` yield `ε_peel`-uniform pairs in `U`.
  have hgoodPair_unif : ∀ i j : Fin K, G.IsUniform ε_reg (V_raw i) (V_raw j) →
      G.IsUniform ε_peel (U i) (U j) := by
    intro i j hunif
    exact (Ws59Subsample.isUniform_shrink G hε_reg_half hm_ge1 (hU_sub i) (hU_sub j)
      (hU_card i) (hU_card j) (hV_raw_card i).2 (hV_raw_card j).2 hunif).mono hε_reg_peel
  -- Step 7: Define cluster-tuple weights `w0 j S` for each `j : Fin t` (`r = j.1 + 3`).
  let w0 : Fin t → Finset (Fin K) → ℝ := fun j ↦
    cleanWeight G L x ε_reg V_raw U (j.1 + 3)
  have hw0_nonneg : ∀ j S, 0 ≤ w0 j S := fun j S ↦ by
    dsimp only [w0, cleanWeight]; split_ifs
    · refine Finset.sum_nonneg fun C _ ↦ ?_
      split_ifs
      · exact hx.1 C
      · exact le_rfl
    · exact le_rfl
  have hK_ceil : 8 / η₁ ≤ (K : ℝ) := by
    have h1 : Nat.ceil (8 / η₁) ≤ K := le_trans (le_max_right _ _) hK_lb
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hm_ceil : 8 / η₁ ≤ (m : ℝ) := by
    have h1 : Nat.ceil (8 / η₁) ≤ m :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hm_ge_req))
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  -- Total weight lost from `∑_{|C|=j+3} x C` to `∑_S w0 j S` is at most `(η₁ / 2) * n²`.
  have hw0_loss : ∀ j : Fin t,
      ∑ C ∈ Ws59Dual.cliqueFam G L with C.card = j.1 + 3, x C -
        ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w0 j S ≤
        (η₁ / 2) * (n : ℝ) ^ 2 := fun j ↦
    clean_cliques_weight_loss G hx hε_reg_pos hη₁_pos hε_reg_η₁ hP_unif rfl hK_pos rfl
      hKm_le_nR hK_ceil hm_ceil hn_pos V_raw U hV_raw_mem hV_raw_inj hU_card hU_disj (by omega)
  -- Pair load conservation: `∑ j, pairLoad (j + 3) (w0 j) i i' ≤ e(G[U i, U i'])`.
  have hw0_load_le : ∀ i i' : Fin K, i ≠ i' →
      ∑ j : Fin t, Ws59Subsample.pairLoad (j.1 + 3) (w0 j) i i' ≤
        ((G.interedges (U i) (U i')).card : ℝ) := fun i i' hii' ↦
    clean_cliques_pairLoad_le G hx ε_reg V_raw U hU_disj hii'
  -- Step 8: Prune low-load pairs (`< d₀ * m²`) for each `j : Fin t`, then scale by `(1 - α)`.
  have hprune_all : ∀ j : Fin t,
      ∃ w1 : Finset (Fin K) → ℝ,
        (∀ S, 0 ≤ w1 S ∧ w1 S ≤ w0 j S) ∧
        (∀ i₁ i₂ : Fin K, i₁ ≠ i₂ →
          Ws59Subsample.pairLoad (j.1 + 3) w1 i₁ i₂ = 0 ∨
          d₀ * (m : ℝ) ^ 2 ≤ Ws59Subsample.pairLoad (j.1 + 3) w1 i₁ i₂) ∧
        ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w0 j S -
          ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w1 S ≤
          ((K : ℝ) ^ 2 / 2) * (d₀ * (m : ℝ) ^ 2) := fun j ↦
    Ws59Subsample.iterative_prune_weights (j.1 + 3) (d₀ * (m : ℝ) ^ 2) (by positivity)
      (w0 j) (hw0_nonneg j)
  choose w1 hw1_le hw1_dich hw1_loss using hprune_all
  let w2 : Fin t → Finset (Fin K) → ℝ := fun j S ↦ (1 - α) * w1 j S
  have hw2_nonneg : ∀ j S, 0 ≤ w2 j S := fun j S ↦
    mul_nonneg (by linarith only [hα_le1]) (hw1_le j S).1
  have hpairLoad_w2 : ∀ j i₁ i₂,
      Ws59Subsample.pairLoad (j.1 + 3) (w2 j) i₁ i₂ =
        (1 - α) * Ws59Subsample.pairLoad (j.1 + 3) (w1 j) i₁ i₂ := by
    intro j i₁ i₂
    unfold Ws59Subsample.pairLoad
    rw [← Finset.mul_sum]
  -- Any pair `(i, i')` with `0 < pairLoad (w2 j) i i'` is a good (uniform) pair!
  have hactive_good : ∀ (j : Fin t) (i i' : Fin K), i ≠ i' →
      0 < Ws59Subsample.pairLoad (j.1 + 3) (w2 j) i i' →
      G.IsUniform ε_reg (V_raw i) (V_raw i') := by
    intro j i i' hii' hpos
    rw [hpairLoad_w2] at hpos
    have hpos1 : 0 < Ws59Subsample.pairLoad (j.1 + 3) (w1 j) i i' :=
      pos_of_mul_pos_right hpos (by linarith only [hα_le1])
    have hle0 : Ws59Subsample.pairLoad (j.1 + 3) (w1 j) i i' ≤
        Ws59Subsample.pairLoad (j.1 + 3) (w0 j) i i' :=
      Finset.sum_le_sum fun S _ ↦ (hw1_le j S).2
    have hpos0 : 0 < Ws59Subsample.pairLoad (j.1 + 3) (w0 j) i i' := lt_of_lt_of_le hpos1 hle0
    have hsum0 :
        (∑ _S ∈ ((Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3)).filter
          (fun S ↦ i ∈ S ∧ i' ∈ S), (0 : ℝ)) <
        Ws59Subsample.pairLoad (j.1 + 3) (w0 j) i i' := by simpa using hpos0
    obtain ⟨S, hS_mem, hS_pos⟩ := Finset.exists_lt_of_sum_lt hsum0
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS_mem
    dsimp only [w0, cleanWeight] at hS_pos
    rw [ite_eq_left hS_mem.1.2] at hS_pos
    have hsumC : (∑ _C ∈ Ws59Dual.cliqueFam G L, (0 : ℝ)) <
        ∑ C ∈ Ws59Dual.cliqueFam G L,
          @ite ℝ (C.card = j.1 + 3 ∧ isCleanClique G ε_reg V_raw U C S)
            (Classical.propDecidable _) (x C) 0 := by simpa using hS_pos
    obtain ⟨C, _, hC_pos⟩ := Finset.exists_lt_of_sum_lt hsumC
    by_cases hcl : C.card = j.1 + 3 ∧ isCleanClique G ε_reg V_raw U C S
    · exact hcl.2.2.2 i hS_mem.2.1 i' hS_mem.2.2 hii'
    · rw [ite_eq_right hcl] at hC_pos
      exact (lt_irrefl (0 : ℝ) hC_pos).elim
  -- Step 9: Peel `t` pairwise-disjoint edge subsets `Epair j i i' h` on each ordered pair `i < i'`.
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hmR_pos
  have hpeel_pair : ∀ (i i' : Fin K) (h : i < i'),
      ∃ (E' : Fin t → Finset (Fin n × Fin n))
        (hE' : ∀ j, E' j ⊆ G.interedges (U i) (U i')),
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (E' j₁) (E' j₂)) ∧
        (∀ j, 0 < Ws59Subsample.pairLoad (j.1 + 3) (w2 j) i i' →
          let B := Ws59Regularity.bipartiteGraph (U i) (U i') (E' j)
            (hU_disj i i' (ne_of_lt h)) ((hE' j).trans (Finset.filter_subset _ _))
          B.IsUniform ε_cnt_min (U i) (U i') ∧
          |(B.edgeDensity (U i) (U i') : ℝ) -
            Ws59Subsample.pairLoad (j.1 + 3) (w2 j) i i' / (m : ℝ) ^ 2| ≤ ε_d_min) := by
    intro i i' hlt
    have hii' : i ≠ i' := ne_of_lt hlt
    by_cases hany : ∃ j : Fin t, 0 < Ws59Subsample.pairLoad (j.1 + 3) (w2 j) i i'
    · rcases hany with ⟨j₀, hj₀_pos⟩
      have hgood := hactive_good j₀ i i' hii' hj₀_pos
      have hunif_peel : G.IsUniform ε_peel (U i) (U i') := hgoodPair_unif i i' hgood
      let c : Fin t → ℝ := fun j ↦ Ws59Subsample.pairLoad (j.1 + 3) (w2 j) i i' / (m : ℝ) ^ 2
      have hc0 : ∀ j, 0 ≤ c j := fun j ↦
        div_nonneg (Ws59Subsample.pairLoad_nonneg _ (hw2_nonneg j) _ _) hm2_pos.le
      -- Check `∑ c j + t * 3^t * ε_peel ≤ d_G(U i, U i')`.
      have hdens_eq : (G.edgeDensity (U i) (U i') : ℝ) =
          ((G.interedges (U i) (U i')).card : ℝ) / (m : ℝ) ^ 2 := by
        simp only [SimpleGraph.edgeDensity, SimpleGraph.interedges, Rel.edgeDensity, Rat.cast_div,
          Rat.cast_mul, Rat.cast_natCast, hU_card i, hU_card i', sq]
      have hsum_w1_le : ∑ j : Fin t, Ws59Subsample.pairLoad (j.1 + 3) (w1 j) i i' ≤
          ((G.interedges (U i) (U i')).card : ℝ) := by
        calc ∑ j : Fin t, Ws59Subsample.pairLoad (j.1 + 3) (w1 j) i i'
            ≤ ∑ j : Fin t, Ws59Subsample.pairLoad (j.1 + 3) (w0 j) i i' :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun S _ ↦ (hw1_le j S).2
          _ ≤ ((G.interedges (U i) (U i')).card : ℝ) := hw0_load_le i i' hii'
      have hd_ge_d0 : d₀ ≤ (G.edgeDensity (U i) (U i') : ℝ) := by
        rw [hpairLoad_w2] at hj₀_pos
        have hj₀_1 : 0 < Ws59Subsample.pairLoad (j₀.1 + 3) (w1 j₀) i i' :=
          pos_of_mul_pos_right hj₀_pos (by linarith only [hα_le1])
        have hd0_m2 : d₀ * (m : ℝ) ^ 2 ≤ Ws59Subsample.pairLoad (j₀.1 + 3) (w1 j₀) i i' :=
          (hw1_dich j₀ i i' hii').resolve_left hj₀_1.ne'
        have hle_sum : Ws59Subsample.pairLoad (j₀.1 + 3) (w1 j₀) i i' ≤
            ∑ j : Fin t, Ws59Subsample.pairLoad (j.1 + 3) (w1 j) i i' :=
          Finset.single_le_sum (f := fun j : Fin t ↦ Ws59Subsample.pairLoad (j.1 + 3) (w1 j) i i')
            (fun j _ ↦ Ws59Subsample.pairLoad_nonneg _ (fun S ↦ (hw1_le j S).1) _ _)
            (Finset.mem_univ j₀)
        rw [hdens_eq, le_div_iff₀ hm2_pos]
        exact hd0_m2.trans (hle_sum.trans hsum_w1_le)
      have hsum_c : (∑ j : Fin t, c j) + (t : ℝ) * ((3 : ℝ) ^ t * ε_peel) ≤
          (G.edgeDensity (U i) (U i') : ℝ) := by
        have h1 : ∑ j : Fin t, c j ≤ (1 - α) * (G.edgeDensity (U i) (U i') : ℝ) := by
          simp only [c, hpairLoad_w2, ← Finset.sum_div, ← Finset.mul_sum, hdens_eq]
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hsum_w1_le hm2_pos.le)
            (by linarith only [hα_le1] : 0 ≤ 1 - α)
        have h2 : α * d₀ ≤ α * (G.edgeDensity (U i) (U i') : ℝ) :=
          mul_le_mul_of_nonneg_left hd_ge_d0 hα_pos.le
        linarith only [h1, h2, hε_peel_slack]
      obtain ⟨E', hE', hE'_disj, _, hE'_act⟩ :=
        hm_peel G (hU_card i) (hU_card i') (hU_disj i i' hii') hm_ge_peel hunif_peel c hc0 hsum_c
      refine ⟨E', hE', hE'_disj, fun j hj_pos ↦ ?_⟩
      have hc_pos : 0 < c j := div_pos hj_pos hm2_pos
      obtain ⟨hB_unif, hB_dens⟩ := hE'_act j hc_pos
      exact ⟨hB_unif.mono hε_peel_cnt, le_trans hB_dens.le hε_peel_d⟩
    · -- No `j` is active on `(i, i')`: use empty edge sets!
      push Not at hany
      refine ⟨fun _ ↦ ∅, fun _ ↦ Finset.empty_subset _, fun _ _ _ ↦ Finset.disjoint_empty_left _,
        fun j hj ↦ (not_lt_of_ge (hany j) hj).elim⟩
  choose Epair hEpair hEpair_disj hEpair_reg using hpeel_pair
  -- Step 10: Assemble pairwise edge-disjoint subgraphs `G_j ≤ G` and pack each with `Ws59KrPack`!
  let G_sub : Fin t → SimpleGraph (Fin n) := fun j ↦
    unionBipartiteGraph G U hU_disj (fun i i' h ↦ Epair i i' h j) (fun i i' h ↦ hEpair i i' h j)
  have hG_sub_le : ∀ j : Fin t, G_sub j ≤ G := fun j ↦
    unionBipartiteGraph_le G U hU_disj _ _
  have hG_sub_disj : ∀ j₁ j₂ : Fin t, j₁ ≠ j₂ → ∀ u v : Fin n,
      ¬ ((G_sub j₁).Adj u v ∧ (G_sub j₂).Adj u v) := by
    rintro j₁ j₂ hjne u v ⟨⟨i₁, i₁', h1, ha1 | hb1⟩, ⟨i₂, i₂', h2, ha2 | hb2⟩⟩
    all_goals
      have hpart_u : ∀ {a b : Fin K} {w : Fin n}, w ∈ U a → w ∈ U b → a = b := by
        intro a b w ha hb; by_contra hne
        exact Finset.disjoint_left.mp (hU_disj a b hne) ha hb
    · have hm1 := Rel.mk_mem_interedges_iff.mp (hEpair i₁ i₁' h1 j₁ ha1)
      have hm2 := Rel.mk_mem_interedges_iff.mp (hEpair i₂ i₂' h2 j₂ ha2)
      have hi : i₁ = i₂ := hpart_u hm1.1 hm2.1
      have hi' : i₁' = i₂' := hpart_u hm1.2.1 hm2.2.1
      subst hi; subst hi'
      exact Finset.disjoint_left.mp (hEpair_disj i₁ i₁' h1 j₁ j₂ hjne) ha1 ha2
    · have hm1 := Rel.mk_mem_interedges_iff.mp (hEpair i₁ i₁' h1 j₁ ha1)
      have hm2 := Rel.mk_mem_interedges_iff.mp (hEpair i₂ i₂' h2 j₂ hb2)
      have hi : i₁ = i₂' := hpart_u hm1.1 hm2.2.1
      have hi' : i₁' = i₂ := hpart_u hm1.2.1 hm2.1
      subst hi; subst hi'
      exact not_lt_of_gt h1 h2
    · have hm1 := Rel.mk_mem_interedges_iff.mp (hEpair i₁ i₁' h1 j₁ hb1)
      have hm2 := Rel.mk_mem_interedges_iff.mp (hEpair i₂ i₂' h2 j₂ ha2)
      have hi : i₁ = i₂' := hpart_u hm1.1 hm2.2.1
      have hi' : i₁' = i₂ := hpart_u hm1.2.1 hm2.1
      subst hi; subst hi'
      exact not_lt_of_gt h1 h2
    · have hm1 := Rel.mk_mem_interedges_iff.mp (hEpair i₁ i₁' h1 j₁ hb1)
      have hm2 := Rel.mk_mem_interedges_iff.mp (hEpair i₂ i₂' h2 j₂ hb2)
      have hi : i₁ = i₂ := hpart_u hm1.1 hm2.1
      have hi' : i₁' = i₂' := hpart_u hm1.2.1 hm2.2.1
      subst hi; subst hi'
      exact Finset.disjoint_left.mp (hEpair_disj i₁ i₁' h1 j₁ j₂ hjne) hb1 hb2
  -- Pack each `G_sub j` with edge-disjoint `(j.1 + 3)`-cliques `M_j`.
  have hM_each : ∀ j : Fin t,
      ∃ Mj : Finset (Finset (Fin n)),
        (∀ C ∈ Mj, C.card = j.1 + 3 ∧ (G_sub j).IsClique (C : Set (Fin n))) ∧
        (∀ C₁ ∈ Mj, ∀ C₂ ∈ Mj, C₁ ≠ C₂ →
          Disjoint (Ws59Dual.edgesIn (G_sub j) C₁) (Ws59Dual.edgesIn (G_sub j) C₂)) ∧
        (1 - η₁) * (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w2 j S) ≤
          (Mj.card : ℝ) := by
    intro j
    refine hm_pack j K (G_sub j) m (hm_ge_pack j) U hU_card hU_disj (w2 j) (hw2_nonneg j)
      ?_ ?_ ?_
    · -- `pairLoad (w2 j) i₁ i₂ ≤ m²`
      intro i₁ i₂ hne
      rw [hpairLoad_w2]
      have h1 : Ws59Subsample.pairLoad (j.1 + 3) (w1 j) i₁ i₂ ≤
          ((G.interedges (U i₁) (U i₂)).card : ℝ) := by
        have hle0 : Ws59Subsample.pairLoad (j.1 + 3) (w1 j) i₁ i₂ ≤
            Ws59Subsample.pairLoad (j.1 + 3) (w0 j) i₁ i₂ :=
          Finset.sum_le_sum fun S _ ↦ (hw1_le j S).2
        have hle_sum : Ws59Subsample.pairLoad (j.1 + 3) (w0 j) i₁ i₂ ≤
            ∑ j' : Fin t, Ws59Subsample.pairLoad (j'.1 + 3) (w0 j') i₁ i₂ :=
          Finset.single_le_sum (f := fun j' : Fin t ↦ Ws59Subsample.pairLoad (j'.1 + 3) (w0 j') i₁ i₂)
            (fun j' _ ↦ Ws59Subsample.pairLoad_nonneg _ (hw0_nonneg j') _ _)
            (Finset.mem_univ j)
        exact hle0.trans (hle_sum.trans (hw0_load_le i₁ i₂ hne))
      have h2 : ((G.interedges (U i₁) (U i₂)).card : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hle : (G.interedges (U i₁) (U i₂)).card ≤ (U i₁ ×ˢ U i₂).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have hleR : ((G.interedges (U i₁) (U i₂)).card : ℝ) ≤ ((U i₁ ×ˢ U i₂).card : ℝ) := by
          exact_mod_cast hle
        rw [Finset.card_product, hU_card i₁, hU_card i₂, Nat.cast_mul, ← sq] at hleR
        exact hleR
      have h0 : 0 ≤ Ws59Subsample.pairLoad (j.1 + 3) (w1 j) i₁ i₂ :=
        Ws59Subsample.pairLoad_nonneg _ (fun S ↦ (hw1_le j S).1) _ _
      nlinarith only [h1, h2, h0, hα_pos, hα_le1]
    · -- Dichotomy: `= 0` or `≥ (d₀ / 2) * m²`
      intro i₁ i₂ hne
      rw [hpairLoad_w2]
      rcases hw1_dich j i₁ i₂ hne with h0 | hbig
      · left; rw [h0, mul_zero]
      · right
        have h1 : (1 - α) * (d₀ * (m : ℝ) ^ 2) ≤
            (1 - α) * Ws59Subsample.pairLoad (j.1 + 3) (w1 j) i₁ i₂ :=
          mul_le_mul_of_nonneg_left hbig (by linarith only [hα_le1])
        have h2 : (d₀ / 2) * (m : ℝ) ^ 2 ≤ (1 - α) * (d₀ * (m : ℝ) ^ 2) := by
          have : 1 / 2 ≤ 1 - α := by linarith only [hα_le1]
          have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ d₀ * (m : ℝ) ^ 2)
          linarith only [this]
        linarith only [h1, h2]
    · -- Uniformity & density match for every active `i₁ ≠ i₂`
      intro i₁ i₂ hne hpos
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨hB_unif, hB_dens⟩ := hEpair_reg i₁ i₂ hlt j hpos
        obtain ⟨hG_dens, hG_unif⟩ := unionBipartiteGraph_isUniform_and_density G U hU_disj
          (fun a b h ↦ Epair a b h j) (fun a b h ↦ hEpair a b h j) hlt (ε := ε_cnt_min)
        refine ⟨(hG_unif hB_unif).mono (hε_cnt_min_le j), ?_⟩
        rw [hG_dens]
        exact hB_dens.trans (hε_d_min_le j)
      · have hpos' : 0 < Ws59Subsample.pairLoad (j.1 + 3) (w2 j) i₂ i₁ := by
          rwa [Ws59Subsample.pairLoad_comm]
        obtain ⟨hB_unif, hB_dens⟩ := hEpair_reg i₂ i₁ hgt j hpos'
        obtain ⟨hG_dens, hG_unif⟩ := unionBipartiteGraph_isUniform_and_density G U hU_disj
          (fun a b h ↦ Epair a b h j) (fun a b h ↦ hEpair a b h j) hgt (ε := ε_cnt_min)
        refine ⟨((hG_unif hB_unif).symm).mono (hε_cnt_min_le j), ?_⟩
        rw [SimpleGraph.edgeDensity_comm, Ws59Subsample.pairLoad_comm]
        rw [hG_dens]
        exact hB_dens.trans (hε_d_min_le j)
  choose M_j hMj_clq hMj_disj hMj_card using hM_each
  -- Step 11: Combine `M = ⋃ j, M_j` (disjoint across `j` because clique sizes `j + 3` are distinct!)
  -- and complete to a `G.IsCliqueEdgePartition`.
  let M : Finset (Finset (Fin n)) := Finset.univ.biUnion M_j
  have hM_clq : ∀ C ∈ M, 3 ≤ C.card ∧ G.IsClique (C : Set (Fin n)) := by
    intro C hC
    rcases Finset.mem_biUnion.mp hC with ⟨j, _, hCj⟩
    have hc := hMj_clq j C hCj
    exact ⟨by omega, hc.2.mono (hG_sub_le j)⟩
  have hM_disj : ∀ C₁ ∈ M, ∀ C₂ ∈ M, C₁ ≠ C₂ →
      Disjoint (Ws59Dual.edgesIn G C₁) (Ws59Dual.edgesIn G C₂) := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_biUnion.mp hC₁ with ⟨j₁, _, hC₁j⟩
    rcases Finset.mem_biUnion.mp hC₂ with ⟨j₂, _, hC₂j⟩
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he₁ he₂
    induction e using Sym2.ind with
    | h u v =>
      have hu₁ := he₁.2 u (by simp); have hv₁ := he₁.2 v (by simp)
      have hu₂ := he₂.2 u (by simp); have hv₂ := he₂.2 v (by simp)
      have hadj₁ : (G_sub j₁).Adj u v := (hMj_clq j₁ C₁ hC₁j).2 hu₁ hv₁ he₁.1.ne
      have hadj₂ : (G_sub j₂).Adj u v := (hMj_clq j₂ C₂ hC₂j).2 hu₂ hv₂ he₁.1.ne
      by_cases hj : j₁ = j₂
      · subst hj
        have h1 : s(u, v) ∈ Ws59Dual.edgesIn (G_sub j₁) C₁ := by
          simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
            SimpleGraph.mem_edgeSet]
          exact ⟨hadj₁, he₁.2⟩
        have h2 : s(u, v) ∈ Ws59Dual.edgesIn (G_sub j₁) C₂ := by
          simp only [Ws59Dual.edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
            SimpleGraph.mem_edgeSet]
          exact ⟨hadj₂, he₂.2⟩
        exact Finset.disjoint_left.mp (hMj_disj j₁ C₁ hC₁j C₂ hC₂j hne) h1 h2
      · exact hG_sub_disj j₁ j₂ hj u v ⟨hadj₁, hadj₂⟩
  obtain ⟨P, hP_part, hP_card⟩ := complete_clique_packing_to_partition G M hM_clq hM_disj
  -- Final accounting: `P.card ≤ qLStar G L + η * n²`!
  have hM_biUnion_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin t)) M_j := by
    intro j₁ _ j₂ _ hjne
    refine Finset.disjoint_left.mpr fun C h1 h2 ↦ ?_
    have hc1 := (hMj_clq j₁ C h1).1
    have hc2 := (hMj_clq j₂ C h2).1
    exact hjne (Fin.ext (by omega))
  have hM_savings : ∑ C ∈ M, ((C.card.choose 2 : ℝ) - 1) =
      ∑ j : Fin t, (((j.1 + 3).choose 2 : ℝ) - 1) * (M_j j).card := by
    rw [Finset.sum_biUnion hM_biUnion_disj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst : ∑ C ∈ M_j j, ((C.card.choose 2 : ℝ) - 1) =
        ∑ _C ∈ M_j j, (((j.1 + 3).choose 2 : ℝ) - 1) :=
      Finset.sum_congr rfl fun C hC ↦ by rw [(hMj_clq j C hC).1]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- For each `j : Fin t`, bound `(∑_{|C|=j+3} x C) - (M_j j).card ≤ 2 * η₁ * n²`.
  have hgap_j : ∀ j : Fin t,
      (∑ C ∈ Ws59Dual.cliqueFam G L with C.card = j.1 + 3, x C) - ((M_j j).card : ℝ) ≤
        2 * η₁ * (n : ℝ) ^ 2 := by
    intro j
    have hsum_w0_le_n2 : ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w0 j S ≤
        (n : ℝ) ^ 2 :=
      cleanWeight_sum_le_n2 G hx ε_reg V_raw U hU_disj (by omega)
    have hsum_w1_le_w0 : ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w1 j S ≤
        ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w0 j S :=
      Finset.sum_le_sum fun S _ ↦ (hw1_le j S).2
    have hsum_w1_0 : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w1 j S :=
      Finset.sum_nonneg fun S _ ↦ (hw1_le j S).1
    have hsum_w2_eq : ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w2 j S =
        (1 - α) * ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w1 j S := by
      simp only [w2, ← Finset.mul_sum]
    have hloss1 : ((K : ℝ) ^ 2 / 2) * (d₀ * (m : ℝ) ^ 2) ≤ (η₁ / 8) * (n : ℝ) ^ 2 := by
      have hsq : ((K : ℝ) * (m : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hKm_le_nR 2
      have h1 : ((K : ℝ) ^ 2 / 2) * (d₀ * (m : ℝ) ^ 2) = (d₀ / 2) * ((K : ℝ) * (m : ℝ)) ^ 2 := by ring
      have h2 := mul_le_mul (by linarith only [hd₀_leη₁] : d₀ / 2 ≤ η₁ / 8) hsq
        (by positivity) (by positivity)
      linarith only [h1, h2]
    have hloss2 : (α + η₁) * ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w1 j S ≤
        (5 / 4) * η₁ * (n : ℝ) ^ 2 := by
      have h1 : α + η₁ ≤ (5 / 4) * η₁ := by linarith only [hα_leη₁]
      have h2 := mul_le_mul h1 (hsum_w1_le_w0.trans hsum_w0_le_n2) hsum_w1_0 (by positivity)
      linarith only [h2]
    have hM_lb := hMj_card j
    rw [hsum_w2_eq] at hM_lb
    have hprod_lb : (1 - α - η₁) *
        ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w1 j S ≤
        (1 - η₁) * ((1 - α) *
          ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w1 j S) := by
      have : 0 ≤ α * η₁ * ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w1 j S := by
        positivity
      nlinarith only [this]
    have hloss0 := hw0_loss j
    have hloss_p := hw1_loss j
    have hS_split : ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w1 j S -
        (1 - α - η₁) * ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w1 j S =
        (α + η₁) * ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard (j.1 + 3), w1 j S := by ring
    have hη₁n2 : 0 ≤ η₁ * (n : ℝ) ^ 2 := mul_nonneg hη₁_pos.le hn2_pos.le
    linarith only [hloss0, hloss_p, hloss1, hloss2, hM_lb, hprod_lb, hS_split, hη₁n2]
  -- Sum the gaps weighted by `(j.1 + 3).choose 2 - 1 ≤ L^2` across `t ≤ L` terms!
  have htotal_gap : ∑ j : Fin t, (((j.1 + 3).choose 2 : ℝ) - 1) *
      ((∑ C ∈ Ws59Dual.cliqueFam G L with C.card = j.1 + 3, x C) - ((M_j j).card : ℝ)) ≤
      (η / 2) * (n : ℝ) ^ 2 := by
    calc ∑ j : Fin t, (((j.1 + 3).choose 2 : ℝ) - 1) *
            ((∑ C ∈ Ws59Dual.cliqueFam G L with C.card = j.1 + 3, x C) - ((M_j j).card : ℝ))
        ≤ ∑ j : Fin t, (((j.1 + 3).choose 2 : ℝ) - 1) * (2 * η₁ * (n : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hch_ge : (1 : ℝ) ≤ ((j.1 + 3).choose 2 : ℝ) := by
            have : 3 ≤ (j.1 + 3).choose 2 := by
              rw [Nat.choose_two_right]
              have : 6 ≤ (j.1 + 3) * (j.1 + 3 - 1) :=
                Nat.mul_le_mul (by omega : 3 ≤ j.1 + 3) (by omega : 2 ≤ j.1 + 3 - 1)
              omega
            exact_mod_cast (by omega : 1 ≤ (j.1 + 3).choose 2)
          exact mul_le_mul_of_nonneg_left (hgap_j j) (by linarith only [hch_ge])
      _ ≤ ∑ _j : Fin t, ((L : ℝ) ^ 2) * (2 * η₁ * (n : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hch_le : ((j.1 + 3).choose 2 : ℝ) - 1 ≤ (L : ℝ) ^ 2 := by
            have h1 : (j.1 + 3).choose 2 ≤ L * L := by
              rw [Nat.choose_two_right]
              have : (j.1 + 3) * (j.1 + 3 - 1) ≤ L * L := Nat.mul_le_mul (by omega) (by omega)
              exact (Nat.div_le_self _ 2).trans this
            have h1R : ((j.1 + 3).choose 2 : ℝ) ≤ (L : ℝ) ^ 2 := by
              have hsq_nat : (j.1 + 3).choose 2 ≤ L ^ 2 := by rw [sq]; exact h1
              exact_mod_cast hsq_nat
            linarith only [h1R]
          exact mul_le_mul_of_nonneg_right hch_le (by positivity)
      _ = (t : ℝ) * (L : ℝ) ^ 2 * (2 * η₁ * (n : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (L : ℝ) * (L : ℝ) ^ 2 * (2 * (η / (32 * (L : ℝ) ^ 3)) * (n : ℝ) ^ 2) := by
          have htL : (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : t ≤ L)
          have h1 : (t : ℝ) * (L : ℝ) ^ 2 ≤ (L : ℝ) * (L : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right htL (by positivity)
          have h2 : 2 * η₁ * (n : ℝ) ^ 2 ≤ 2 * (η / (32 * (L : ℝ) ^ 3)) * (n : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_right hη₁_leη hn2_pos.le
            linarith only [this]
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ (η / 2) * (n : ℝ) ^ 2 := by
          have hsimp : (L : ℝ) * (L : ℝ) ^ 2 * (2 * (η / (32 * (L : ℝ) ^ 3)) * (n : ℝ) ^ 2) =
              (η / 16) * (n : ℝ) ^ 2 := by
            field_simp [hLR_pos.ne']
            ring
          have hηn2 : 0 ≤ η * (n : ℝ) ^ 2 := mul_nonneg hη.le hn2_pos.le
          linarith only [hsimp, hηn2]
  have hsav := sum_fracPartition_eq_edges_sub_savings G hL hx
  have hsub_sum : ∑ j : Fin t, (((j.1 + 3).choose 2 : ℝ) - 1) *
      ((∑ C ∈ Ws59Dual.cliqueFam G L with C.card = j.1 + 3, x C) - ((M_j j).card : ℝ)) =
      (∑ j : Fin t, (((j.1 + 3).choose 2 : ℝ) - 1) *
        ∑ C ∈ Ws59Dual.cliqueFam G L with C.card = j.1 + 3, x C) -
      (∑ j : Fin t, (((j.1 + 3).choose 2 : ℝ) - 1) * ((M_j j).card : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨P, hP_part, ?_⟩
  rw [hP_card, hM_savings]
  have hηn2 : 0 ≤ η * (n : ℝ) ^ 2 := mul_nonneg hη.le hn2_pos.le
  linarith only [hsav, hx_near, htotal_gap, hsub_sum, hηn2]

end Ws59Packing
