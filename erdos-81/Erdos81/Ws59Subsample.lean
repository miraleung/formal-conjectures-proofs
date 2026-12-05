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
public import Erdos81.Ws59Regularity

/-!
# Equipartition Shrinking, Multi-Color Regular Peeling, and Pair-Load Pruning

Helper lemmas for the Haxell–Rödl / Lemma 3.4 clique-packing step:
1. `isUniform_shrink`: trimming at most one vertex from each side of an `ε`-uniform pair
   preserves `(2 * ε)`-uniformity.
2. `multipeel_bipartite`: peeling `t` pairwise-disjoint regular subgraphs with prescribed
   densities out of a single regular bipartite pair using `Ws59Regularity.binomial_hoeffding_subsample`.
3. `iterative_prune_weights`: iteratively zeroing cluster-tuple weights on pairs with load
   below `d₀ * m²`, losing at most `(K² / 2) * d₀ * m²` total weight.
-/

@[expose] public section

namespace Ws59Subsample

open SimpleGraph Finset

/- ### 1. Shrinking equipartition parts by at most 1 vertex -/

/-- Shrinking each side of an `ε`-uniform pair of sizes `≤ m + 1` to exact size `m ≥ 1`
preserves `(2 * ε)`-uniformity (for `ε ≤ 1 / 2`). -/
theorem isUniform_shrink {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} (hε_le : ε ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m)
    {U W U' W' : Finset (Fin n)} (hU' : U' ⊆ U) (hW' : W' ⊆ W)
    (hU'_card : U'.card = m) (hW'_card : W'.card = m)
    (hU_le : U.card ≤ m + 1) (hW_le : W.card ≤ m + 1)
    (hunif : G.IsUniform ε U W) :
    G.IsUniform (2 * ε) U' W' := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hε_pos : 0 < ε := hunif.pos
  have hU_leR : (U.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hU_le
  have hW_leR : (W.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hW_le
  have hU'_big : (U.card : ℝ) * ε ≤ (U'.card : ℝ) := by
    rw [hU'_card]
    have h1 : (U.card : ℝ) * ε ≤ ((m : ℝ) + 1) * (1 / 2) :=
      mul_le_mul hU_leR hε_le hε_pos.le (by linarith only [hmR])
    linarith only [h1, hmR]
  have hW'_big : (W.card : ℝ) * ε ≤ (W'.card : ℝ) := by
    rw [hW'_card]
    have h1 : (W.card : ℝ) * ε ≤ ((m : ℝ) + 1) * (1 / 2) :=
      mul_le_mul hW_leR hε_le hε_pos.le (by linarith only [hmR])
    linarith only [h1, hmR]
  have hbase : |(G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)| < ε :=
    hunif hU' hW' hU'_big hW'_big
  intro S hS T hT hS_big hT_big
  rw [hU'_card] at hS_big
  rw [hW'_card] at hT_big
  have hS_big' : (U.card : ℝ) * ε ≤ (S.card : ℝ) := by
    have h1 : (U.card : ℝ) * ε ≤ ((m : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right hU_leR hε_pos.le
    have h2 : ((m : ℝ) + 1) * ε ≤ (m : ℝ) * (2 * ε) := by
      have : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith only [hmR]
      have := mul_le_mul_of_nonneg_right this hε_pos.le
      linarith only [this]
    linarith only [h1, h2, hS_big]
  have hT_big' : (W.card : ℝ) * ε ≤ (T.card : ℝ) := by
    have h1 : (W.card : ℝ) * ε ≤ ((W.card : ℝ)) * ε := le_rfl
    have h1' : (W.card : ℝ) * ε ≤ ((m : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right hW_leR hε_pos.le
    have h2 : ((m : ℝ) + 1) * ε ≤ (m : ℝ) * (2 * ε) := by
      have : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith only [hmR]
      have := mul_le_mul_of_nonneg_right this hε_pos.le
      linarith only [this]
    linarith only [h1', h2, hT_big]
  have hST : |(G.edgeDensity S T : ℝ) - (G.edgeDensity U W : ℝ)| < ε :=
    hunif (hS.trans hU') (hT.trans hW') hS_big' hT_big'
  have htri : |(G.edgeDensity S T : ℝ) - (G.edgeDensity U' W' : ℝ)| ≤
      |(G.edgeDensity S T : ℝ) - (G.edgeDensity U W : ℝ)| +
      |(G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)| := by
    have heq : (G.edgeDensity S T : ℝ) - (G.edgeDensity U' W' : ℝ) =
        ((G.edgeDensity S T : ℝ) - (G.edgeDensity U W : ℝ)) -
        ((G.edgeDensity U' W' : ℝ) - (G.edgeDensity U W : ℝ)) := by ring
    rw [heq]
    exact abs_sub _ _
  linarith only [htri, hST, hbase]

/- ### 2. Complement uniformity and iterated multi-color peeling -/

/-- Edge density of a bipartite complement equals the difference of edge densities. -/
private lemma edgeDensity_compl_bipartite {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {U W : Finset (Fin n)} (hdisj : Disjoint U W)
    {E' : Finset (Fin n × Fin n)} (hE' : E' ⊆ G.interedges U W)
    {S T : Finset (Fin n)} (hS : S ⊆ U) (hT : T ⊆ W) :
    let H := Ws59Regularity.bipartiteGraph U W E' hdisj (hE'.trans (Finset.filter_subset _ _))
    let Grem := Ws59Regularity.bipartiteGraph U W (G.interedges U W \ E') hdisj
      (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
    (Grem.edgeDensity S T : ℝ) = (G.edgeDensity S T : ℝ) - (H.edgeDensity S T : ℝ) := by
  intro H Grem
  have hH_ie : H.interedges S T = E' ∩ (S ×ˢ T) :=
    Ws59Regularity.bipartiteGraph_interedges_subset U W E' hdisj _ hS hT
  have hGrem_ie : Grem.interedges S T = (G.interedges U W \ E') ∩ (S ×ˢ T) :=
    Ws59Regularity.bipartiteGraph_interedges_subset U W (G.interedges U W \ E') hdisj _ hS hT
  have hG_ie : G.interedges S T = G.interedges U W ∩ (S ×ˢ T) := by
    ext ⟨a, b⟩
    simp only [SimpleGraph.interedges, Rel.mem_interedges_iff, Finset.mem_inter, Finset.mem_product]
    constructor
    · rintro ⟨haS, hbT, hadj⟩
      exact ⟨⟨hS haS, hT hbT, hadj⟩, haS, hbT⟩
    · rintro ⟨⟨_, _, hadj⟩, haS, hbT⟩
      exact ⟨haS, hbT, hadj⟩
  have hcard : (Grem.interedges S T).card + (H.interedges S T).card = (G.interedges S T).card := by
    rw [hGrem_ie, hH_ie, hG_ie]
    have hdisj_ie : Disjoint ((G.interedges U W \ E') ∩ (S ×ˢ T)) (E' ∩ (S ×ˢ T)) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).1).2 (Finset.mem_inter.mp hx2).1
    rw [← Finset.card_union_of_disjoint hdisj_ie]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨hxG, _⟩, hxST⟩ | ⟨hxE, hxST⟩)
      · exact ⟨hxG, hxST⟩
      · exact ⟨hE' hxE, hxST⟩
    · rintro ⟨hxG, hxST⟩
      by_cases hxE : x ∈ E'
      · exact Or.inr ⟨hxE, hxST⟩
      · exact Or.inl ⟨⟨hxG, hxE⟩, hxST⟩
  have hcardR : ((Grem.interedges S T).card : ℝ) =
      ((G.interedges S T).card : ℝ) - ((H.interedges S T).card : ℝ) := by
    have : ((Grem.interedges S T).card : ℝ) + ((H.interedges S T).card : ℝ) =
        ((G.interedges S T).card : ℝ) := by exact_mod_cast hcard
    linarith only [this]
  simp only [SimpleGraph.edgeDensity, Rel.edgeDensity, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
  change ((Rel.interedges Grem.Adj S T).card : ℝ) =
    ((Rel.interedges G.Adj S T).card : ℝ) - ((Rel.interedges H.Adj S T).card : ℝ) at hcardR
  rw [hcardR, sub_div]

/-- If `G` is `ε`-uniform on `(U, W)` and `H` is a `(2 * ε)`-uniform bipartite subgraph of `G`,
then the complement `G \ H` on `(U, W)` is `(3 * ε)`-uniform. -/
private lemma isUniform_compl_bipartite {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 < ε) {U W : Finset (Fin n)} (hdisj : Disjoint U W)
    {E' : Finset (Fin n × Fin n)} (hE' : E' ⊆ G.interedges U W)
    (hG_unif : G.IsUniform ε U W)
    (hH_unif : (Ws59Regularity.bipartiteGraph U W E' hdisj
      (hE'.trans (Finset.filter_subset _ _))).IsUniform (2 * ε) U W) :
    (Ws59Regularity.bipartiteGraph U W (G.interedges U W \ E') hdisj
      (Finset.sdiff_subset.trans (Finset.filter_subset _ _))).IsUniform (3 * ε) U W := by
  intro S hS T hT hS_big hT_big
  have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
  have hW0 : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
  have hS1 : (U.card : ℝ) * ε ≤ (S.card : ℝ) := by
    have : (U.card : ℝ) * ε ≤ (U.card : ℝ) * (3 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith only [hε]) hU0
    linarith only [this, hS_big]
  have hT1 : (W.card : ℝ) * ε ≤ (T.card : ℝ) := by
    have : (W.card : ℝ) * ε ≤ (W.card : ℝ) * (3 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith only [hε]) hW0
    linarith only [this, hT_big]
  have hS2 : (U.card : ℝ) * (2 * ε) ≤ (S.card : ℝ) := by
    have : (U.card : ℝ) * (2 * ε) ≤ (U.card : ℝ) * (3 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith only [hε]) hU0
    linarith only [this, hS_big]
  have hT2 : (W.card : ℝ) * (2 * ε) ≤ (T.card : ℝ) := by
    have : (W.card : ℝ) * (2 * ε) ≤ (W.card : ℝ) * (3 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith only [hε]) hW0
    linarith only [this, hT_big]
  have h1 := hG_unif hS hT hS1 hT1
  have h2 := hH_unif hS hT hS2 hT2
  rw [edgeDensity_compl_bipartite G hdisj hE' hS hT,
    edgeDensity_compl_bipartite G hdisj hE' Finset.Subset.rfl Finset.Subset.rfl]
  have htri : |((G.edgeDensity S T : ℝ) - ((Ws59Regularity.bipartiteGraph U W E' hdisj
      (hE'.trans (Finset.filter_subset _ _))).edgeDensity S T : ℝ)) -
      ((G.edgeDensity U W : ℝ) - ((Ws59Regularity.bipartiteGraph U W E' hdisj
      (hE'.trans (Finset.filter_subset _ _))).edgeDensity U W : ℝ))| ≤
      |(G.edgeDensity S T : ℝ) - (G.edgeDensity U W : ℝ)| +
      |((Ws59Regularity.bipartiteGraph U W E' hdisj
        (hE'.trans (Finset.filter_subset _ _))).edgeDensity S T : ℝ) -
        ((Ws59Regularity.bipartiteGraph U W E' hdisj
        (hE'.trans (Finset.filter_subset _ _))).edgeDensity U W : ℝ)| := by
    have heq : ((G.edgeDensity S T : ℝ) - ((Ws59Regularity.bipartiteGraph U W E' hdisj
        (hE'.trans (Finset.filter_subset _ _))).edgeDensity S T : ℝ)) -
        ((G.edgeDensity U W : ℝ) - ((Ws59Regularity.bipartiteGraph U W E' hdisj
        (hE'.trans (Finset.filter_subset _ _))).edgeDensity U W : ℝ)) =
        ((G.edgeDensity S T : ℝ) - (G.edgeDensity U W : ℝ)) -
        (((Ws59Regularity.bipartiteGraph U W E' hdisj
          (hE'.trans (Finset.filter_subset _ _))).edgeDensity S T : ℝ) -
         ((Ws59Regularity.bipartiteGraph U W E' hdisj
          (hE'.trans (Finset.filter_subset _ _))).edgeDensity U W : ℝ)) := by ring
    rw [heq]
    exact abs_sub _ _
  linarith only [htri, h1, h2]

/-- Multi-color regular peeling: given an `ε₀`-uniform bipartite pair `(U, W)` of sizes `m`
(sufficiently large in terms of `t` and `ε₀`) and `t` target densities `c : Fin t → ℝ` with
`∑ j, c j + t * 3^t * ε₀ ≤ d_G(U, W)`, there exist `t` pairwise-disjoint edge subsets
`E' j ⊆ G.interedges U W` such that each active `j` (`c j > 0`) is `(2 * 3^t * ε₀)`-uniform
with density within `3^t * ε₀` of `c j`, and each inactive `j` (`c j = 0`) has `E' j = ∅`. -/
theorem multipeel_bipartite (t : ℕ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε_ub : (3 : ℝ) ^ t * ε₀ ≤ 1) :
    ∃ m₀ : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      {U W : Finset (Fin n)} {m : ℕ}, U.card = m → W.card = m →
      ∀ (hdisj : Disjoint U W), m₀ ≤ m →
      G.IsUniform ε₀ U W →
      ∀ (c : Fin t → ℝ), (∀ j, 0 ≤ c j) →
      (∑ j : Fin t, c j) + (t : ℝ) * ((3 : ℝ) ^ t * ε₀) ≤ (G.edgeDensity U W : ℝ) →
      ∃ (E' : Fin t → Finset (Fin n × Fin n)) (hE' : ∀ j, E' j ⊆ G.interedges U W),
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (E' j₁) (E' j₂)) ∧
        (∀ j, c j = 0 → E' j = ∅) ∧
        (∀ j, 0 < c j →
          let H := Ws59Regularity.bipartiteGraph U W (E' j) hdisj
            ((hE' j).trans (Finset.filter_subset _ _))
          H.IsUniform (2 * (3 : ℝ) ^ t * ε₀) U W ∧
          |(H.edgeDensity U W : ℝ) - c j| < (3 : ℝ) ^ t * ε₀) := by
  induction t generalizing ε₀ with
  | zero =>
    refine ⟨0, fun G _ U W m _ _ hdisj _ _ c _ _ ↦ ?_⟩
    exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j⟩
  | succ t ih =>
    have hε₀_le1 : ε₀ ≤ 1 := by
      have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ (t + 1) := one_le_pow₀ (by norm_num)
      nlinarith only [hε₀, hε_ub, hpow]
    obtain ⟨m_step, hm_step⟩ := Ws59Regularity.binomial_hoeffding_subsample hε₀ hε₀_le1
    have h3ε_pos : 0 < 3 * ε₀ := by positivity
    have h3ε_ub : (3 : ℝ) ^ t * (3 * ε₀) ≤ 1 := by
      have heq : (3 : ℝ) ^ t * (3 * ε₀) = (3 : ℝ) ^ (t + 1) * ε₀ := by ring
      linarith only [hε_ub, heq]
    obtain ⟨m_tail, hm_tail⟩ := ih h3ε_pos h3ε_ub
    refine ⟨max m_step m_tail, fun {n} G _ U W m hU hW hdisj hm hG_unif c hc0 hsum ↦ ?_⟩
    have hm1 : m_step ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : m_tail ≤ m := le_trans (le_max_right _ _) hm
    have hpow_eq : (3 : ℝ) ^ t * (3 * ε₀) = (3 : ℝ) ^ (t + 1) * ε₀ := by ring
    have hε₀_le_pow : ε₀ ≤ (3 : ℝ) ^ (t + 1) * ε₀ := by
      have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ (t + 1) := one_le_pow₀ (by norm_num)
      nlinarith only [hε₀, hpow]
    -- Split `c` into head `c 0` and tail `c' j = c j.succ`.
    let c' : Fin t → ℝ := fun j ↦ c j.succ
    have hsum_split : ∑ j : Fin (t + 1), c j = c 0 + ∑ j : Fin t, c' j := Fin.sum_univ_succ c
    by_cases hc_zero : c 0 = 0
    · -- Head is inactive: set `E' 0 = ∅` and pass `G` directly (monotone to `3 * ε₀`-uniform).
      have hG_unif3 : G.IsUniform (3 * ε₀) U W := hG_unif.mono (by linarith only [hε₀])
      have hsum_tail : (∑ j : Fin t, c' j) + (t : ℝ) * ((3 : ℝ) ^ t * (3 * ε₀)) ≤
          (G.edgeDensity U W : ℝ) := by
        rw [hpow_eq]
        have hpos : 0 ≤ (3 : ℝ) ^ (t + 1) * ε₀ := by positivity
        have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
        rw [hsum_split, hc_zero, zero_add, hcast] at hsum
        linarith only [hsum, hpos]
      obtain ⟨E_tail, hE_tail, hdisj_tail, hzero_tail, hact_tail⟩ :=
        hm_tail G hU hW hdisj hm2 hG_unif3 c' (fun j ↦ hc0 j.succ) hsum_tail
      let E' : Fin (t + 1) → Finset (Fin n × Fin n) := Fin.cases ∅ E_tail
      have hE' : ∀ j, E' j ⊆ G.interedges U W :=
        Fin.cases (Finset.empty_subset _) hE_tail
      refine ⟨E', hE', ?_, ?_, ?_⟩
      · intro j₁ j₂ hne
        induction j₁ using Fin.cases with
        | zero =>
          induction j₂ using Fin.cases with
          | zero => exact (hne rfl).elim
          | succ j₂' => simp [E']
        | succ j₁' =>
          induction j₂ using Fin.cases with
          | zero => simp [E']
          | succ j₂' =>
            exact hdisj_tail j₁' j₂' (fun heq ↦ hne (congrArg Fin.succ heq))
      · refine Fin.cases (fun _ ↦ rfl) (fun j' h ↦ hzero_tail j' h)
      · refine Fin.cases (fun h ↦ (h.ne' hc_zero).elim) (fun j' h ↦ ?_)
        have hact := hact_tail j' h
        dsimp only [E', Fin.cases_succ]
        have h1 : 2 * (3 : ℝ) ^ t * (3 * ε₀) = 2 * (3 : ℝ) ^ (t + 1) * ε₀ := by ring
        rw [h1, hpow_eq] at hact
        exact hact
    · -- Head is active (`c 0 > 0`): subsample with `p = c 0 / d_G(U, W)` and peel!
      have hc0_pos : 0 < c 0 := lt_of_le_of_ne (hc0 0) (Ne.symm hc_zero)
      have htail_nonneg : 0 ≤ ∑ j : Fin t, c' j := Finset.sum_nonneg fun j _ ↦ hc0 j.succ
      have hdG_ge : c 0 + (3 : ℝ) ^ (t + 1) * ε₀ ≤ (G.edgeDensity U W : ℝ) := by
        have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
        have hpos : 0 ≤ (t : ℝ) * ((3 : ℝ) ^ (t + 1) * ε₀) := by positivity
        rw [hsum_split, hcast] at hsum
        linarith only [hsum, htail_nonneg, hpos]
      have hdG_pos : 0 < (G.edgeDensity U W : ℝ) := by
        have : 0 < (3 : ℝ) ^ (t + 1) * ε₀ := by positivity
        linarith only [hdG_ge, hc0_pos, this]
      let p : ℝ := c 0 / (G.edgeDensity U W : ℝ)
      have hp0 : 0 ≤ p := div_nonneg hc0_pos.le hdG_pos.le
      have hp1 : p ≤ 1 := (div_le_one hdG_pos).mpr (by
        have : 0 ≤ (3 : ℝ) ^ (t + 1) * ε₀ := by positivity
        linarith only [hdG_ge, this])
      obtain ⟨E0, hE0, _, hH0_unif, hH0_dens⟩ := hm_step G hU hW hdisj hm1 hG_unif hp0 hp1
      have hpc : p * (G.edgeDensity U W : ℝ) = c 0 := div_mul_cancel₀ _ hdG_pos.ne'
      rw [hpc] at hH0_dens
      -- Build complement graph `Grem` on `G.interedges U W \ E0`.
      let Erem : Finset (Fin n × Fin n) := G.interedges U W \ E0
      have hErem_sub : Erem ⊆ U ×ˢ W :=
        Finset.Subset.trans (s₂ := G.interedges U W) Finset.sdiff_subset (Finset.filter_subset _ _)
      let Grem : SimpleGraph (Fin n) :=
        Ws59Regularity.bipartiteGraph U W Erem hdisj hErem_sub
      have hGrem_unif : Grem.IsUniform (3 * ε₀) U W :=
        isUniform_compl_bipartite G hε₀ hdisj hE0 hG_unif hH0_unif
      have hGrem_dens : (Grem.edgeDensity U W : ℝ) =
          (G.edgeDensity U W : ℝ) -
          ((Ws59Regularity.bipartiteGraph U W E0 hdisj
            (hE0.trans (Finset.filter_subset _ _))).edgeDensity U W : ℝ) :=
        edgeDensity_compl_bipartite G hdisj hE0 Finset.Subset.rfl Finset.Subset.rfl
      have hsum_tail : (∑ j : Fin t, c' j) + (t : ℝ) * ((3 : ℝ) ^ t * (3 * ε₀)) ≤
          (Grem.edgeDensity U W : ℝ) := by
        rw [hGrem_dens, hpow_eq]
        have hH0_ub : ((Ws59Regularity.bipartiteGraph U W E0 hdisj
            (hE0.trans (Finset.filter_subset _ _))).edgeDensity U W : ℝ) < c 0 + ε₀ :=
          (abs_lt.mp hH0_dens).2 |> fun h ↦ by linarith only [h]
        have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
        rw [hsum_split, hcast] at hsum
        linarith only [hsum, hH0_ub, hε₀_le_pow]
      obtain ⟨E_tail, hE_tail, hdisj_tail, hzero_tail, hact_tail⟩ :=
        hm_tail Grem hU hW hdisj hm2 hGrem_unif c' (fun j ↦ hc0 j.succ) hsum_tail
      have hGrem_ie : Grem.interedges U W = Erem :=
        Ws59Regularity.bipartiteGraph_interedges U W Erem hdisj _
      have hE_tail_sub : ∀ j, E_tail j ⊆ Erem := fun j ↦ by
        simpa only [hGrem_ie] using hE_tail j
      let E' : Fin (t + 1) → Finset (Fin n × Fin n) := Fin.cases E0 E_tail
      have hE' : ∀ j, E' j ⊆ G.interedges U W :=
        Fin.cases hE0 (fun j ↦ (hE_tail_sub j).trans Finset.sdiff_subset)
      refine ⟨E', hE', ?_, ?_, ?_⟩
      · intro j₁ j₂ hne
        induction j₁ using Fin.cases with
        | zero =>
          induction j₂ using Fin.cases with
          | zero => exact (hne rfl).elim
          | succ j₂' =>
            dsimp only [E', Fin.cases_zero, Fin.cases_succ]
            exact Finset.disjoint_left.mpr fun x hx0 hx2 ↦
              (Finset.mem_sdiff.mp (hE_tail_sub j₂' hx2)).2 hx0
        | succ j₁' =>
          induction j₂ using Fin.cases with
          | zero =>
            dsimp only [E', Fin.cases_zero, Fin.cases_succ]
            exact Finset.disjoint_left.mpr fun x hx1 hx0 ↦
              (Finset.mem_sdiff.mp (hE_tail_sub j₁' hx1)).2 hx0
          | succ j₂' =>
            dsimp only [E', Fin.cases_succ]
            exact hdisj_tail j₁' j₂' (fun heq ↦ hne (congrArg Fin.succ heq))
      · refine Fin.cases (fun h ↦ (hc_zero h).elim) (fun j' h ↦ hzero_tail j' h)
      · refine Fin.cases (fun _ ↦ ?_) (fun j' h ↦ ?_)
        · dsimp only [E', Fin.cases_zero]
          refine ⟨fun S hS T hT hS' hT' ↦ ?_, lt_of_lt_of_le hH0_dens hε₀_le_pow⟩
          have hS2 : (U.card : ℝ) * (2 * ε₀) ≤ (S.card : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_left (by linarith only [hε₀_le_pow]) (Nat.cast_nonneg _)) hS'
          have hT2 : (W.card : ℝ) * (2 * ε₀) ≤ (T.card : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_left (by linarith only [hε₀_le_pow]) (Nat.cast_nonneg _)) hT'
          exact (hH0_unif hS hT hS2 hT2).trans_le (by linarith only [hε₀_le_pow])
        · have hact := hact_tail j' h
          dsimp only [E', Fin.cases_succ]
          have h1 : 2 * (3 : ℝ) ^ t * (3 * ε₀) = 2 * (3 : ℝ) ^ (t + 1) * ε₀ := by ring
          rw [h1, hpow_eq] at hact
          exact hact

/- ### 3. Iterative pruning of low-load cluster pairs -/

/-- Total weight of `r`-subsets of `Fin K` containing both `i` and `j`. -/
def pairLoad {K : ℕ} (r : ℕ) (w : Finset (Fin K) → ℝ) (i j : Fin K) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r with i ∈ S ∧ j ∈ S, w S

lemma pairLoad_comm {K : ℕ} (r : ℕ) (w : Finset (Fin K) → ℝ) (i j : Fin K) :
    pairLoad r w i j = pairLoad r w j i := by
  unfold pairLoad
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext S; simp [and_comm]

lemma pairLoad_nonneg {K : ℕ} (r : ℕ) {w : Finset (Fin K) → ℝ}
    (hw : ∀ S, 0 ≤ w S) (i j : Fin K) : 0 ≤ pairLoad r w i j :=
  Finset.sum_nonneg fun S _ ↦ hw S

/-- Double-counting identity: summing `pairLoad` over all unordered pairs `{i, j}` (`i ≠ j`)
equals `r.choose 2` times the total weight `∑ S, w S`. -/
lemma sum_pairLoad_eq {K : ℕ} (r : ℕ) (w : Finset (Fin K) → ℝ) :
    ∑ e ∈ (Finset.univ : Finset (Fin K)).powersetCard 2,
        (∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r with e ⊆ S, w S) =
      (r.choose 2 : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S := by
  trans ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r,
      ∑ e ∈ (Finset.univ : Finset (Fin K)).powersetCard 2 with e ⊆ S, w S
  · simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hsub : ((Finset.univ : Finset (Fin K)).powersetCard 2).filter (fun e ↦ e ⊆ S) =
        S.powersetCard 2 := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact and_comm
    rw [hsub, Finset.sum_const, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hS).2,
      nsmul_eq_mul]

/-- The ordered sum of `pairLoad` over `offDiag` equals `2 * r.choose 2 * ∑ w S`. -/
lemma sum_offDiag_pairLoad_eq {K : ℕ} (r : ℕ) (w : Finset (Fin K) → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (Fin K)).offDiag, pairLoad r w p.1 p.2 =
      2 * (r.choose 2 : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S := by
  have hcomm : ∑ p ∈ (Finset.univ : Finset (Fin K)).offDiag, pairLoad r w p.1 p.2 =
      ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r,
        ∑ p ∈ (Finset.univ : Finset (Fin K)).offDiag with p.1 ∈ S ∧ p.2 ∈ S, w S := by
    unfold pairLoad
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hcomm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hfilt : (Finset.univ : Finset (Fin K)).offDiag.filter (fun p ↦ p.1 ∈ S ∧ p.2 ∈ S) =
      S.offDiag := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
    tauto
  rw [hfilt, Finset.sum_const, Finset.offDiag_card, (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]
  have hch : r * r - r = 2 * r.choose 2 := by
    rw [Nat.choose_two_right]
    have heven : Even (r * (r - 1)) := Nat.even_mul_pred_self r
    rcases heven with ⟨k, hk⟩
    have hmul : r * r - r = r * (r - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hmul, hk]
    omega
  have hchR : ((r * r - r : ℕ) : ℝ) = 2 * (r.choose 2 : ℝ) := by exact_mod_cast hch
  rw [hchR]

open Classical in
/-- Number of unordered pairs with positive load. -/
private noncomputable def activePairCount {K : ℕ} (r : ℕ) (w : Finset (Fin K) → ℝ) : ℕ :=
  (((Finset.univ : Finset (Fin K)).powersetCard 2).filter
    (fun e ↦ 0 < ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r with e ⊆ S, w S)).card

/-- Helper: iterative pruning by strong induction on `activePairCount`. -/
private lemma iterative_prune_aux {K : ℕ} (r : ℕ) (thresh : ℝ) (hthresh : 0 ≤ thresh) :
    ∀ (k : ℕ) (w : Finset (Fin K) → ℝ),
      activePairCount r w ≤ k →
      (∀ S, 0 ≤ w S) →
      ∃ w' : Finset (Fin K) → ℝ,
        (∀ S, 0 ≤ w' S ∧ w' S ≤ w S) ∧
        (∀ i j : Fin K, i ≠ j → pairLoad r w' i j = 0 ∨ thresh ≤ pairLoad r w' i j) ∧
        ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S -
          ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w' S ≤ (k : ℝ) * thresh := by
  classical
  intro k
  induction k with
  | zero =>
    intro w hk hw0
    refine ⟨w, fun S ↦ ⟨hw0 S, le_rfl⟩, ?_, by simp⟩
    intro i j hij
    left
    have h0 : activePairCount r w = 0 := Nat.eq_zero_of_le_zero hk
    unfold activePairCount at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    have hmem : ({i, j} : Finset (Fin K)) ∈ (Finset.univ : Finset (Fin K)).powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hij⟩
    have hnot : ¬ 0 < ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r with {i, j} ⊆ S, w S :=
      h0 hmem
    have heq : pairLoad r w i j =
        ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r with {i, j} ⊆ S, w S := by
      unfold pairLoad
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext S; simp [Finset.insert_subset_iff]
    rw [heq]
    have hge : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r with {i, j} ⊆ S, w S :=
      Finset.sum_nonneg fun S _ ↦ hw0 S
    linarith only [hnot, hge]
  | succ k ih =>
    intro w hk hw0
    by_cases hdone : ∀ i j : Fin K, i ≠ j → pairLoad r w i j = 0 ∨ thresh ≤ pairLoad r w i j
    · refine ⟨w, fun S ↦ ⟨hw0 S, le_rfl⟩, hdone, ?_⟩
      rw [sub_self]
      positivity
    · push Not at hdone
      rcases hdone with ⟨i₀, j₀, hij₀, hne0, hlt⟩
      have hpos₀ : 0 < pairLoad r w i₀ j₀ := lt_of_le_of_ne (pairLoad_nonneg r hw0 i₀ j₀) (Ne.symm hne0)
      let e₀ : Finset (Fin K) := {i₀, j₀}
      let w₁ : Finset (Fin K) → ℝ := fun S ↦ if e₀ ⊆ S then 0 else w S
      have hw₁0 : ∀ S, 0 ≤ w₁ S := fun S ↦ by
        dsimp only [w₁]; split_ifs
        · exact le_rfl
        · exact hw0 S
      have hw₁_le : ∀ S, w₁ S ≤ w S := fun S ↦ by
        dsimp only [w₁]; split_ifs
        · exact hw0 S
        · exact le_rfl
      have hdrop : ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S -
          ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w₁ S = pairLoad r w i₀ j₀ := by
        rw [← Finset.sum_sub_distrib]
        unfold pairLoad
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        have hiff : e₀ ⊆ S ↔ i₀ ∈ S ∧ j₀ ∈ S := by simp [e₀, Finset.insert_subset_iff]
        dsimp only [w₁]
        by_cases h1 : e₀ ⊆ S
        · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]; ring
        · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hiff.mpr h))]; ring
      have hact_lt : activePairCount r w₁ < activePairCount r w := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro e he
          rw [Finset.mem_filter] at he ⊢
          refine ⟨he.1, lt_of_lt_of_le he.2 ?_⟩
          exact Finset.sum_le_sum fun S _ ↦ hw₁_le S
        · intro heq
          have he₀_in : e₀ ∈ ((Finset.univ : Finset (Fin K)).powersetCard 2).filter
              (fun e ↦ 0 < ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r with e ⊆ S, w S) := by
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.subset_univ _, Finset.card_pair hij₀⟩, ?_⟩
            have hsum_eq : ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r with e₀ ⊆ S, w S =
                pairLoad r w i₀ j₀ := by
              unfold pairLoad
              refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
              ext S; simp [e₀, Finset.insert_subset_iff]
            rw [hsum_eq]
            exact hpos₀
          rw [← heq, Finset.mem_filter] at he₀_in
          have hsum0 : ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r with e₀ ⊆ S, w₁ S = 0 := by
            refine Finset.sum_eq_zero fun S hS ↦ ?_
            have hsub := (Finset.mem_filter.mp hS).2
            simp [w₁, hsub]
          linarith only [he₀_in.2, hsum0]
      obtain ⟨w', hw'bounds, hw'done, hw'loss⟩ := ih w₁ (by omega) hw₁0
      refine ⟨w', fun S ↦ ⟨(hw'bounds S).1, (hw'bounds S).2.trans (hw₁_le S)⟩, hw'done, ?_⟩
      have hcast : ((k + 1 : ℕ) : ℝ) * thresh = (k : ℝ) * thresh + thresh := by push_cast; ring
      linarith only [hdrop, hlt, hw'loss, hcast]

/-- Iterative pruning of cluster-tuple weights: zeros out weights on pairs with load `< thresh`,
losing at most `(K.choose 2) * thresh ≤ (K² / 2) * thresh` total weight. -/
theorem iterative_prune_weights {K : ℕ} (r : ℕ) (thresh : ℝ) (hthresh : 0 ≤ thresh)
    (w : Finset (Fin K) → ℝ) (hw0 : ∀ S, 0 ≤ w S) :
    ∃ w' : Finset (Fin K) → ℝ,
      (∀ S, 0 ≤ w' S ∧ w' S ≤ w S) ∧
      (∀ i j : Fin K, i ≠ j → pairLoad r w' i j = 0 ∨ thresh ≤ pairLoad r w' i j) ∧
      ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w S -
        ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard r, w' S ≤
        ((K : ℝ) ^ 2 / 2) * thresh := by
  have hact_le : activePairCount r w ≤ K.choose 2 := by
    calc activePairCount r w
        ≤ ((Finset.univ : Finset (Fin K)).powersetCard 2).card := Finset.card_filter_le _ _
      _ = K.choose 2 := by simp
  obtain ⟨w', h1, h2, h3⟩ := iterative_prune_aux r thresh hthresh (K.choose 2) w hact_le hw0
  refine ⟨w', h1, h2, h3.trans ?_⟩
  have hch_le : (K.choose 2 : ℝ) ≤ (K : ℝ) ^ 2 / 2 := by
    have hnat : 2 * K.choose 2 ≤ K * K := by
      rw [Nat.choose_two_right]
      have : K * (K - 1) ≤ K * K := Nat.mul_le_mul_left K (Nat.sub_le K 1)
      have heven : Even (K * (K - 1)) := Nat.even_mul_pred_self K
      rcases heven with ⟨t, ht⟩
      omega
    have hR : 2 * (K.choose 2 : ℝ) ≤ (K : ℝ) ^ 2 := by
      have : ((2 * K.choose 2 : ℕ) : ℝ) ≤ ((K * K : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at this
      linarith only [this, sq (K : ℝ)]
    linarith only [hR]
  exact mul_le_mul_of_nonneg_right hch_le hthresh

end Ws59Subsample
