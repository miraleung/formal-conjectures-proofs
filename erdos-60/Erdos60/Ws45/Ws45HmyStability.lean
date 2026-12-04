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

public import Mathlib
public import Erdos60.Ws45.Ws45Base
public import Erdos60.Ws45.Ws45HmyPart1
public import Erdos60.Ws45.Ws45HmyPart2
public import Erdos60.Ws45.Ws45HmyPart3
public import Erdos60.Ws45.Ws45HmyPart4

/-!
# HMY Stability Theorem (Part 5): Lemma 5.1, Section 6, and `hmy_stability`

Formalizes HMY Lemma 5.1, the polarity graph embedding (HMY Section 6, Claims 6.1–6.4,
Theorem 3.2), and the main theorem `hmy_stability : Erdos60Ws45.HmyStabilityStmt`
from He–Ma–Yang (arXiv:1912.00986v4).
-/


@[expose] public section

namespace Erdos60Ws45

open SimpleGraph Finset

/-- HMY Lemma 5.1: `R` can be extended to a 1-intersecting `(q+1)`-uniform hypergraph `R*`
with `|R*| ≥ q²`. -/
lemma hmy_lemma_5_1 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ_pos : 0 < δ)
    (hδq : 200 ≤ δ * (q : ℚ))
    (hq_big : 2 + (2 / δ + 1) ^ 2 ≤ (1 - ε) * (q : ℚ))
    (hδ_small : (4 * δ * (q : ℚ) / ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ)) +
      80 / ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ))) * ((q : ℚ) + ε * (q : ℚ) + 1) + 2 / δ ≤
      (1 - ε) * (q : ℚ) / 2 + 1)
    (hq_gap : (80 : ℚ) ≤ (1 - ε - 7 * δ) * (q : ℚ) - (2 + 6 / δ))
    (h2d : 2 / δ ≤ (1 - ε) * (q : ℚ) / 4)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (he : (EqNum q : ℚ) - ε * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ))
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    (hR : OneIntersecting q (hmyR G q δ)) :
    ∃ Rstar : Finset (Finset V), hmyR G q δ ⊆ Rstar ∧ OneIntersecting q Rstar ∧
      q ^ 2 ≤ Rstar.card := by
  classical
  have mem_FI : ∀ {F : Finset V}, F ∈ hmyFI G q δ →
      ∃ v ∈ hmyV2 G q δ, ∃ d : HmyV2Data G q δ v, d.Extendable ∧ F = d.LvI := by
    intro F hF; unfold hmyFI at hF; exact (mem_filter.mp hF).2
  have mem_FII : ∀ {F : Finset V}, F ∈ hmyFII G q δ →
      ∃ v ∈ hmyV2 G q δ, ∃ d : HmyV2Data G q δ v, d.Extendable ∧ F = d.LvII := by
    intro F hF; unfold hmyFII at hF; exact (mem_filter.mp hF).2
  have oi_mono : ∀ {H1 H2 : Finset (Finset V)}, OneIntersecting q H2 → H1 ⊆ H2 →
      OneIntersecting q H1 := fun h hsub =>
    ⟨fun f hf => h.1 f (hsub hf), fun f1 hf1 f2 hf2 => h.2 f1 (hsub hf1) f2 (hsub hf2)⟩
  have hq1 : 1 ≤ q := by omega
  have h51 := hmy_claim_5_1 hq_even hq1 hV hε0 hε1 hδ_pos hq_big G hfree hmax he
  have hB_le : ((hmyB G q δ).card : ℚ) ≤ 2 / δ := h51.1
  have h520 := hmy_claim_5_20 hq_even hq4 hV hδ_pos hδq G hfree hR
  obtain ⟨Fh', hFh'_sub, hFh'_ge, hFh'_int⟩ := h520
  have h518_int : OneIntersecting q (hmyR G q δ ∪ hmyFr G q δ ∪ Fh') := by
    have hF_card : ∀ f ∈ hmyF G q δ, f.card = q + 1 := fun f hf => by
      rcases mem_union.mp hf with h | h
      · obtain ⟨v, hv, d, _, rfl⟩ := mem_FI h
        exact (hmy_claim_5_11 hq_even (by omega) hV (by linarith : 2 < δ * (q : ℚ))
          G hfree hR hv d).1
      · obtain ⟨v, hv, d, _, rfl⟩ := mem_FII h
        exact (hmy_claim_5_11 hq_even (by omega) hV (by linarith : 2 < δ * (q : ℚ))
          G hfree hR hv d).2.1
    have hFr_sub : hmyFr G q δ ⊆ hmyF G q δ := fun f hf =>
      (mem_filter.mp hf).1
    have hFh'_subF : Fh' ⊆ hmyF G q δ := fun f hf =>
      (mem_sdiff.mp (mem_filter.mp (hFh'_sub hf)).1).1
    refine ⟨fun f hf => ?_, fun f1 hf1 f2 hf2 hne => ?_⟩
    · rcases mem_union.mp hf with h1 | hf'
      · rcases mem_union.mp h1 with hR1 | hFr
        · exact hR.1 f hR1
        · exact hF_card f (hFr_sub hFr)
      · exact hF_card f (hFh'_subF hf')
    · have hRF : ∀ r ∈ hmyR G q δ, ∀ f ∈ hmyF G q δ, r ≠ f → (r ∩ f).card = 1 := by
        intro r hr f hf hrne
        have h1 : OneIntersecting q (hmyR G q δ ∪ {f}) := by
          rcases mem_union.mp hf with h | h
          · obtain ⟨v, _, d, hd, rfl⟩ := mem_FI h
            exact oi_mono hd (Finset.union_subset_union_right
              (Finset.singleton_subset_iff.mpr (mem_insert_self _ _)))
          · obtain ⟨v, _, d, hd, rfl⟩ := mem_FII h
            exact oi_mono hd (Finset.union_subset_union_right
              (Finset.singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _))))
        exact h1.2 r (mem_union_left _ hr) f (mem_union_right _ (mem_singleton_self _)) hrne
      rcases mem_union.mp hf1 with h1 | hf1' <;> rcases mem_union.mp hf2 with h2 | hf2'
      · rcases mem_union.mp h1 with hr1 | hfr1 <;> rcases mem_union.mp h2 with hr2 | hfr2
        · exact hR.2 f1 hr1 f2 hr2 hne
        · exact hRF f1 hr1 f2 (hFr_sub hfr2) hne
        · rw [Finset.inter_comm]; exact hRF f2 hr2 f1 (hFr_sub hfr1) hne.symm
        · obtain ⟨_, F0, hF0, hreach⟩ := mem_filter.mp hfr1
          exact hmy_claim_5_18 hq_even hq4 hV (by linarith : 2 < δ * (q : ℚ)) G hfree hR
            (mem_inter.mp hF0).1 (mem_inter.mp hF0).2 (hFr_sub hfr2) hreach
            (SimpleGraph.Reachable.refl f2) hne
      · rcases mem_union.mp h1 with hr1 | hfr1
        · exact hRF f1 hr1 f2 (hFh'_subF hf2') hne
        · obtain ⟨_, F0, hF0, hreach⟩ := mem_filter.mp hfr1
          exact hmy_claim_5_18 hq_even hq4 hV (by linarith : 2 < δ * (q : ℚ)) G hfree hR
            (mem_inter.mp hF0).1 (mem_inter.mp hF0).2 (hFh'_subF hf2') hreach
            (SimpleGraph.Reachable.refl f2) hne
      · rcases mem_union.mp h2 with hr2 | hfr2
        · rw [Finset.inter_comm]; exact hRF f2 hr2 f1 (hFh'_subF hf1') hne.symm
        · obtain ⟨_, F0, hF0, hreach⟩ := mem_filter.mp hfr2
          rw [Finset.inter_comm]
          exact hmy_claim_5_18 hq_even hq4 hV (by linarith : 2 < δ * (q : ℚ)) G hfree hR
            (mem_inter.mp hF0).1 (mem_inter.mp hF0).2 (hFh'_subF hf1') hreach
            (SimpleGraph.Reachable.refl f1) hne.symm
      · exact hFh'_int f1 hf1' f2 hf2' hne
  have hdisj_RF : Disjoint (hmyR G q δ) (hmyF G q δ) := by
    rw [Finset.disjoint_left]; intro f hfR hfF
    obtain ⟨a, haA, rfl⟩ := mem_image.mp hfR
    have ha_deg : G.degree a = q + 1 := (mem_filter.mp (mem_sdiff.mp haA).1).2
    rcases mem_union.mp hfF with h | h
    · obtain ⟨v, _, d, _, heq⟩ := mem_FI h
      have hv_deg : G.degree d.v1 = q :=
        (mem_filter.mp (mem_inter.mp d.hv1_mem).2).2
      have hne : a ≠ d.v1 := fun he => by rw [he, hv_deg] at ha_deg; omega
      have hsub : G.neighborFinset d.v1 ⊆ G.neighborFinset a ∩ G.neighborFinset d.v1 := by
        intro z hz; refine mem_inter.mpr ⟨?_, hz⟩
        rw [heq, HmyV2Data.LvI]; exact mem_insert_of_mem hz
      have hc := (Finset.card_le_card hsub).trans (hfree a d.v1 hne)
      rw [card_neighborFinset_eq_degree, hv_deg] at hc; omega
    · obtain ⟨v, _, d, _, heq⟩ := mem_FII h
      have hv_deg : G.degree d.v2 = q :=
        (mem_filter.mp (mem_inter.mp d.hv2_mem).2).2
      have hne : a ≠ d.v2 := fun he => by rw [he, hv_deg] at ha_deg; omega
      have hsub : G.neighborFinset d.v2 ⊆ G.neighborFinset a ∩ G.neighborFinset d.v2 := by
        intro z hz; refine mem_inter.mpr ⟨?_, hz⟩
        rw [heq, HmyV2Data.LvII]; exact mem_insert_of_mem hz
      have hc := (Finset.card_le_card hsub).trans (hfree a d.v2 hne)
      rw [card_neighborFinset_eq_degree, hv_deg] at hc; omega
  have h57 := hmy_claim_5_7 hq_even hq4 hV (by linarith : 1 < δ * (q : ℚ)) G hfree hR
  have h519 := hmy_claim_5_19 hq_even hq4 hV hε0 hε1 hδ_pos (by linarith : 2 < δ * (q : ℚ))
    hq_gap hδ_small G hfree hmax he hfV hB_le hR
  let R1 := hmyR G q δ ∪ hmyFr G q δ ∪ Fh'
  let Rstar := R1 ∪ hmyL G q δ
  have hR1_sub : hmyR G q δ ⊆ R1 := Finset.subset_union_left.trans Finset.subset_union_left
  have hRstar_int : OneIntersecting q Rstar := by
    refine hmy_lemma_2_5 hq1 hV h518_int (fun f hf => (h57.2.1 f hf).1) ?_
    intro f hf
    obtain ⟨hs, u, hhs, hcov, huf, huhs, hint⟩ := (h57.2.1 f hf).2
    exact ⟨hs, u, fun i => hR1_sub (hhs i), hcov, huf, huhs, hint⟩
  refine ⟨Rstar, hR1_sub.trans Finset.subset_union_left, hRstar_int, ?_⟩
  have hdisj_R_rest : Disjoint (hmyR G q δ) (hmyFr G q δ ∪ Fh' ∪ hmyL G q δ) := by
    rw [Finset.disjoint_left]; intro f hfR hfRest
    rcases mem_union.mp hfRest with hf1 | hfL
    · rcases mem_union.mp hf1 with hfr | hfh
      · exact Finset.disjoint_left.mp hdisj_RF hfR (mem_filter.mp hfr).1
      · exact Finset.disjoint_left.mp hdisj_RF hfR (mem_sdiff.mp (mem_filter.mp (hFh'_sub hfh)).1).1
    · exact Finset.disjoint_left.mp h57.1 hfR hfL
  have hRstar_eq : Rstar = hmyR G q δ ∪ (hmyFr G q δ ∪ Fh' ∪ hmyL G q δ) := by
    ext f; simp only [Rstar, R1, mem_union]; tauto
  have hcard_eq : Rstar.card = (hmyR G q δ).card + (hmyFr G q δ ∪ Fh' ∪ hmyL G q δ).card := by
    rw [hRstar_eq, Finset.card_union_of_disjoint hdisj_R_rest]
  have hrest_ge : (hmyFr G q δ ∪ hmyFh G q δ ∪ hmyL G q δ).card ≤
      2 * (hmyFr G q δ ∪ Fh' ∪ hmyL G q δ).card := by
    have hsub : hmyFr G q δ ∪ hmyFh G q δ ∪ hmyL G q δ ⊆
        (hmyFr G q δ ∪ Fh' ∪ hmyL G q δ) ∪ (hmyFh G q δ \ Fh') := by
      intro f hf; rcases mem_union.mp hf with h1 | hL
      · rcases mem_union.mp h1 with hFr | hFh
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hFr))
        · by_cases hFh' : f ∈ Fh'
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hFh'))
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hFh, hFh'⟩)
      · exact mem_union_left _ (mem_union_right _ hL)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (hmyFh G q δ \ Fh').card ≤ Fh'.card := by
      rw [Finset.card_sdiff_of_subset hFh'_sub]; omega
    have h3 : Fh'.card ≤ (hmyFr G q δ ∪ Fh' ∪ hmyL G q δ).card :=
      Finset.card_le_card (Finset.subset_union_right.trans Finset.subset_union_left)
    omega
  have hR_card : ((hmySq1 G q).card : ℚ) - 2 / δ ≤ ((hmyR G q δ).card : ℚ) := by
    have hR_eq : (hmyR G q δ).card = (hmyA G q δ).card := by
      refine Finset.card_image_of_injOn fun a1 ha1 a2 ha2 heq => ?_
      by_contra hne
      have ha1_deg : G.degree a1 = q + 1 := (mem_filter.mp (mem_sdiff.mp ha1).1).2
      have hsub : G.neighborFinset a1 ⊆ G.neighborFinset a1 ∩ G.neighborFinset a2 := fun z hz =>
        mem_inter.mpr ⟨hz, heq ▸ hz⟩
      have hc := (Finset.card_le_card hsub).trans (hfree a1 a2 hne)
      rw [card_neighborFinset_eq_degree, ha1_deg] at hc; omega
    have hA_eq : hmyA G q δ = hmySq1 G q \ hmyB G q δ := rfl
    have hsd : (hmySq1 G q).card ≤ (hmySq1 G q \ hmyB G q δ).card + (hmyB G q δ).card :=
      Finset.card_le_card_sdiff_add_card
    rw [← hA_eq] at hsd
    have hq_sd : ((hmySq1 G q).card : ℚ) - ((hmyB G q δ).card : ℚ) ≤
        ((hmyA G q δ).card : ℚ) := by
      by_cases hle : (hmyB G q δ).card ≤ (hmySq1 G q).card
      · exact_mod_cast (by omega : (hmySq1 G q).card - (hmyB G q δ).card ≤ (hmyA G q δ).card)
      · push Not at hle
        have hq_lt : ((hmySq1 G q).card : ℚ) < ((hmyB G q δ).card : ℚ) := by exact_mod_cast hle
        linarith [show (0 : ℚ) ≤ (hmyA G q δ).card by positivity]
    rw [hR_eq]; linarith
  have hrest_q : ((hmyFr G q δ ∪ hmyFh G q δ ∪ hmyL G q δ).card : ℚ) ≤
      2 * ((hmyFr G q δ ∪ Fh' ∪ hmyL G q δ).card : ℚ) := by exact_mod_cast hrest_ge
  have hcard_q : (Rstar.card : ℚ) =
      ((hmyR G q δ).card : ℚ) + ((hmyFr G q δ ∪ Fh' ∪ hmyL G q δ).card : ℚ) := by
    exact_mod_cast hcard_eq
  have hq2_q : (q : ℚ) ^ 2 ≤ (Rstar.card : ℚ) := by linarith
  exact_mod_cast hq2_q


section HmySection6

open Finset SimpleGraph

/-- A vertex `v` is `P`-feasible if there exists a line `L ∈ P` containing `N(v)`. -/
def IsFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Finset V)) (v : V) : Prop :=
  ∃ L ∈ P, G.neighborFinset v ⊆ L

/-- A vertex `v` is `(P, δ)`-near-feasible with line `L` and exception set `Kv` if
`L ∈ P`, `Kv ⊆ N(v)`, `N(v) \ Kv ⊆ L`, and `|Kv|² ≤ 25 q / δ²` (avoiding `Real.sqrt`). -/
def IsNearFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) (P : Finset (Finset V))
    (v : V) (L : Finset V) (Kv : Finset V) : Prop :=
  L ∈ P ∧ Kv ⊆ G.neighborFinset v ∧ G.neighborFinset v \ Kv ⊆ L ∧
    (Kv.card : ℚ) ^ 2 ≤ 25 * (q : ℚ) / δ ^ 2

set_option maxHeartbeats 800000 in
/-- HMY Claim 6.1: every vertex `v` has a neighbor `u` with `|N(u) ∩ A| ≥ q - ε/(1-ε) - 2/δ - 2`,
and if `v ∉ B` and `d(v) ≥ (1 + ε + 4δ)q/2 + 6/δ + 1`, then `v` has a neighbor `u` with
`|N(u) ∩ A| ≥ q - 1`. -/
lemma hmy_claim_6_1 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq1 : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) (_hδ0 : 0 < δ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (he : (EqNum q : ℚ) - ε * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ))
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    (hB_le : ((hmyB G q δ).card : ℚ) ≤ 2 / δ) :
    (∀ v : V, ∃ u ∈ G.neighborFinset v,
      (q : ℚ) - ε / (1 - ε) - 2 / δ - 2 ≤ ((G.neighborFinset u ∩ hmyA G q δ).card : ℚ)) ∧
    (∀ v : V, v ∉ hmyB G q δ →
      (1 + ε + 4 * δ) * (q : ℚ) / 2 + 6 / δ + 1 ≤ (G.degree v : ℚ) →
      ∃ u ∈ G.neighborFinset v, q - 1 ≤ (G.neighborFinset u ∩ hmyA G q δ).card) := by
  have hbas := hmy_5_1_basic hq_even hq1 hV hε0 hε1 G hfree hmax he
  have hmin_deg := hbas.1
  have hNi_disj : ∀ v : V, (G.neighborFinset v : Set V).PairwiseDisjoint
      (fun u => insert u (G.neighborFinset u \ insert v (G.neighborFinset v))) := by
    intro v u1 hu1 u2 hu2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases mem_insert.mp hx1 with rfl | hx1'
    · rcases mem_insert.mp hx2 with h | hx2'
      · exact hne h
      · exact (mem_sdiff.mp hx2').2 (mem_insert_of_mem hu1)
    · rcases mem_insert.mp hx2 with rfl | hx2'
      · exact (mem_sdiff.mp hx1').2 (mem_insert_of_mem hu2)
      · have hxv : x ≠ v := fun h => (mem_sdiff.mp hx1').2 (h ▸ mem_insert_self _ _)
        have hsub : {v, x} ⊆ G.neighborFinset u1 ∩ G.neighborFinset u2 := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp
            hu1).symm,
              (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu2).symm⟩
          · rw [mem_singleton.mp hz']
            exact mem_inter.mpr ⟨(mem_sdiff.mp hx1').1, (mem_sdiff.mp hx2').1⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hxv.symm] at hc
        have := hfree u1 u2 hne; omega
  have hv_nmem : ∀ v u : V, u ∈ G.neighborFinset v →
      v ∉ insert u (G.neighborFinset u \ insert v (G.neighborFinset v)) := by
    intro v u huv hv_m
    rcases mem_insert.mp hv_m with rfl | hv_m'
    · exact G.loopless.irrefl v ((mem_neighborFinset _ _ _).mp huv)
    · exact (mem_sdiff.mp hv_m').2 (mem_insert_self _ _)
  have hS_def : ∀ x : V, x ∉ hmySq1 G q → 1 ≤ hmyDef G q x := by
    intro x hx; simp only [hmySq1, mem_filter, mem_univ, true_and] at hx
    have := hmax x; unfold hmyDef; omega
  constructor
  · intro v
    let Ni : V → Finset V := fun u => G.neighborFinset u \ insert v (G.neighborFinset v)
    let Ti : V → Finset V := fun u => insert u (Ni u)
    have hsum_le : ∑ u ∈ G.neighborFinset v, ∑ x ∈ Ti u, hmyDef G q x + hmyDef G q v ≤
        ∑ x : V, hmyDef G q x := by
      have hdisj_v : Disjoint
          ((G.neighborFinset v).biUnion Ti) {v} := by
        rw [Finset.disjoint_singleton_right, mem_biUnion]
        rintro ⟨u, hu, hvu⟩; exact hv_nmem v u hu hvu
      calc ∑ u ∈ G.neighborFinset v, ∑ x ∈ Ti u, hmyDef G q x + hmyDef G q v
          = ∑ x ∈ (G.neighborFinset v).biUnion Ti, hmyDef G q x + ∑ x ∈ ({v} : Finset V),
            hmyDef G q x := by
            rw [Finset.sum_biUnion (hNi_disj v), Finset.sum_singleton]
        _ = ∑ x ∈ (G.neighborFinset v).biUnion Ti ∪ {v}, hmyDef G q x := by
            rw [Finset.sum_union hdisj_v]
        _ ≤ ∑ x : V, hmyDef G q x :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hdv_pos : (0 : ℚ) < (G.degree v : ℚ) := by
      have := hbas.2.2.2.2.2.2.1 v
      have : (0 : ℚ) < (1 - ε) * (q : ℚ) := by
        have : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
        nlinarith
      linarith
    have havg : ∃ u ∈ G.neighborFinset v,
        ((∑ x ∈ Ti u, hmyDef G q x : ℕ) : ℚ) ≤ ε * (q : ℚ) / (G.degree v : ℚ) + 1 := by
      by_contra hno; push Not at hno
      have hlt : (G.degree v : ℚ) * (ε * (q : ℚ) / (G.degree v : ℚ) + 1) <
          ∑ u ∈ G.neighborFinset v, ((∑ x ∈ Ti u, hmyDef G q x : ℕ) : ℚ) := by
        have hlt' : ∑ _u ∈ G.neighborFinset v, (ε * (q : ℚ) / (G.degree v : ℚ) + 1) <
            ∑ u ∈ G.neighborFinset v, ((∑ x ∈ Ti u, hmyDef G q x : ℕ) : ℚ) := by
          have hne_nv : (G.neighborFinset v).Nonempty := Finset.card_pos.mp (by
            rw [card_neighborFinset_eq_degree]; exact_mod_cast hdv_pos)
          obtain ⟨u0, hu0⟩ := hne_nv
          exact Finset.sum_lt_sum (fun u hu => le_of_lt (hno u hu)) ⟨u0, hu0, hno u0 hu0⟩
        rwa [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul] at hlt'
      have hmul : (G.degree v : ℚ) * (ε * (q : ℚ) / (G.degree v : ℚ) + 1) =
          ε * (q : ℚ) + (G.degree v : ℚ) := by
        field_simp [ne_of_gt hdv_pos]
      have hsum_q : (∑ u ∈ G.neighborFinset v, ((∑ x ∈ Ti u, hmyDef G q x : ℕ) : ℚ)) +
          (hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1 := by
        have h1 : (∑ u ∈ G.neighborFinset v, ((∑ x ∈ Ti u, hmyDef G q x : ℕ) : ℚ)) +
            (hmyDef G q v : ℚ) ≤ (∑ x : V, hmyDef G q x : ℚ) := by exact_mod_cast hsum_le
        linarith [hfV]
      have hdef_v : (hmyDef G q v : ℚ) = (q : ℚ) + 1 - (G.degree v : ℚ) := by
        have := hmyDef_add_deg G q v (hmax v)
        have h1 : (hmyDef G q v : ℚ) + (G.degree v : ℚ) = (q : ℚ) + 1 := by
          exact_mod_cast this
        linarith
      linarith
    obtain ⟨u, hu, hu_avg⟩ := havg
    refine ⟨u, hu, ?_⟩
    have huv_ne : u ≠ v := fun h => G.loopless.irrefl v (h ▸ (mem_neighborFinset G v u).mp hu)
    have hNu_card : G.degree u ≤ (Ni u).card + 2 := by
      have hsub : G.neighborFinset u \ Ni u ⊆ {v} ∪ (G.neighborFinset u ∩ G.neighborFinset v) := by
        intro x hx
        have hxu := (mem_sdiff.mp hx).1
        have hxm : x ∈ insert v (G.neighborFinset v) := by
          by_contra hn; exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨hxu, hn⟩)
        rcases mem_insert.mp hxm with rfl | hxv
        · exact mem_union_left _ (mem_singleton_self _)
        · exact mem_union_right _ (mem_inter.mpr ⟨hxu, hxv⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_singleton] at hc
      have hcf := hfree u v huv_ne
      have hsd : (G.neighborFinset u).card ≤ (G.neighborFinset u \ Ni u).card + (Ni u).card :=
        Finset.card_le_card_sdiff_add_card
      rw [card_neighborFinset_eq_degree] at hsd
      omega
    have hNu_A : (Ni u).card ≤ (Ni u ∩ hmyA G q δ).card +
        (∑ x ∈ Ni u, hmyDef G q x) + (hmyB G q δ).card := by
      have hsub : Ni u \ (Ni u ∩ hmyA G q δ) ⊆
          ((Ni u).filter fun x => x ∉ hmySq1 G q) ∪ hmyB G q δ := by
        intro x hx
        have hxNi := (mem_sdiff.mp hx).1
        have hxnA : x ∉ hmyA G q δ := fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hxNi, h⟩)
        by_cases hxS : x ∈ hmySq1 G q
        · exact mem_union_right _ (by
            by_contra hnB; exact hxnA (mem_sdiff.mpr ⟨hxS, hnB⟩))
        · exact mem_union_left _ (mem_filter.mpr ⟨hxNi, hxS⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hfilt : ((Ni u).filter fun x => x ∉ hmySq1 G q).card ≤ ∑ x ∈ Ni u, hmyDef G q x := by
        calc ((Ni u).filter fun x => x ∉ hmySq1 G q).card
            = ∑ _x ∈ (Ni u).filter fun x => x ∉ hmySq1 G q, 1 := by simp
          _ ≤ ∑ x ∈ (Ni u).filter fun x => x ∉ hmySq1 G q, hmyDef G q x :=
              Finset.sum_le_sum fun x hx => hS_def x (mem_filter.mp hx).2
          _ ≤ ∑ x ∈ Ni u, hmyDef G q x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hsd : (Ni u).card ≤ (Ni u \ (Ni u ∩ hmyA G q δ)).card + (Ni u ∩ hmyA G q δ).card :=
        Finset.card_le_card_sdiff_add_card
      omega
    have hu_nmem : u ∉ Ni u := fun h =>
      G.loopless.irrefl u ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp h).1)
    have hTi_sum : ∑ x ∈ Ti u, hmyDef G q x = hmyDef G q u + ∑ x ∈ Ni u, hmyDef G q x :=
      Finset.sum_insert hu_nmem
    have hA_ge : (Ni u ∩ hmyA G q δ).card ≤ (G.neighborFinset u ∩ hmyA G q δ).card :=
      Finset.card_le_card fun _ hx => mem_inter.mpr
        ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
    have havg2 : ε * (q : ℚ) / (G.degree v : ℚ) ≤ ε / (1 - ε) := by
      have h1 : (1 - ε) * (q : ℚ) ≤ (G.degree v : ℚ) := hbas.2.2.2.2.2.2.1 v
      have hq_pos : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
      have h1e_pos : (0 : ℚ) < 1 - ε := by linarith
      rw [div_le_div_iff₀ hdv_pos h1e_pos]
      nlinarith
    have hdef_u : (hmyDef G q u : ℚ) + (G.degree u : ℚ) = (q : ℚ) + 1 := by
      have := hmyDef_add_deg G q u (hmax u)
      exact_mod_cast this
    have h1 : ((q : ℚ) + 1) - (hmyDef G q u : ℚ) - 2 ≤ ((Ni u).card : ℚ) := by
      have : (G.degree u : ℚ) ≤ ((Ni u).card : ℚ) + 2 := by exact_mod_cast hNu_card
      linarith
    have h2 : ((Ni u).card : ℚ) ≤ ((G.neighborFinset u ∩ hmyA G q δ).card : ℚ) +
        ((∑ x ∈ Ni u, hmyDef G q x : ℕ) : ℚ) + ((hmyB G q δ).card : ℚ) := by
      have : (Ni u).card ≤ (G.neighborFinset u ∩ hmyA G q δ).card +
          ∑ x ∈ Ni u, hmyDef G q x + (hmyB G q δ).card := by omega
      exact_mod_cast this
    have h3 : ((∑ x ∈ Ti u, hmyDef G q x : ℕ) : ℚ) =
        (hmyDef G q u : ℚ) + ((∑ x ∈ Ni u, hmyDef G q x : ℕ) : ℚ) := by
      exact_mod_cast hTi_sum
    linarith
  · intro v hvB hdv_big
    let Bv := G.neighborFinset v ∩ (hmyS G q ∪ hmyB G q δ)
    have hv_nB : (G.neighborFinset v ∩ hmyS G q).card ≤ δ * (q : ℚ) := by
      by_contra hgt; push Not at hgt
      exact hvB (mem_filter.mpr ⟨mem_univ _, le_of_lt hgt⟩)
    have hBv_le : (Bv.card : ℚ) ≤ δ * (q : ℚ) + 2 / δ := by
      have hsub : Bv ⊆ (G.neighborFinset v ∩ hmyS G q) ∪ hmyB G q δ := by
        intro x hx; rcases mem_union.mp (mem_inter.mp hx).2 with hS | hB
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1, hS⟩)
        · exact mem_union_right _ hB
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hq : (Bv.card : ℚ) ≤ ((G.neighborFinset v ∩ hmyS G q).card : ℚ) +
          ((hmyB G q δ).card : ℚ) := by exact_mod_cast hc
      linarith
    let Bv_star := Bv ∪ (G.neighborFinset v).filter fun x => ∃ y ∈ Bv, G.Adj x y
    have hBv_star_le : Bv_star.card ≤ 2 * Bv.card := by
      have h2 : ((G.neighborFinset v).filter fun x => ∃ y ∈ Bv, G.Adj x y).card ≤ Bv.card := by
        let Edges := (Bv ×ˢ G.neighborFinset v).filter fun p => G.Adj p.2 p.1
        have h1 : ((G.neighborFinset v).filter fun x => ∃ y ∈ Bv, G.Adj x y).card ≤ Edges.card := by
          have hex : ∀ x ∈ (G.neighborFinset v).filter fun x => ∃ y ∈ Bv, G.Adj x y,
              ∃ y ∈ Bv, G.Adj x y := fun x hx => (mem_filter.mp hx).2
          choose y_fn hy_Bv hy_adj using hex
          refine Finset.card_le_card_of_injOn
            (fun x => if hx : x ∈ (G.neighborFinset v).filter fun x => ∃ y ∈ Bv, G.Adj x y
              then (y_fn x hx, x) else (x, x))
            (fun x hx => by
              dsimp only
              split_ifs with h
              · exact mem_filter.mpr ⟨mem_product.mpr ⟨hy_Bv x hx, (mem_filter.mp hx).1⟩,
                  hy_adj x hx⟩
              · exact absurd hx h)
            (fun x1 hx1 x2 hx2 heq => by
              dsimp only at heq
              rw [dite_eq_left (Finset.mem_coe.mp hx1), dite_eq_left (Finset.mem_coe.mp hx2)] at heq
              exact congrArg Prod.snd heq)
        have h3 : Edges.card ≤ Bv.card := by
          have hcard_eq : Edges.card = ∑ y ∈ Bv, (Edges.filter fun p => p.1 = y).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext ⟨y, x⟩; simp only [Edges, mem_biUnion, mem_filter]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨y, (mem_product.mp h1).1, ⟨h1, h2⟩, rfl⟩
              · rintro ⟨y', _, ⟨h1, rfl⟩⟩; exact h1
            · intro y1 _ y2 _ hne; simp only [Function.onFun, Finset.disjoint_left]
              intro ⟨a, b⟩ h1 h2
              exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
          have hle1 : ∀ y ∈ Bv, (Edges.filter fun p => p.1 = y).card ≤ 1 := by
            intro y hy
            have hy_nv : y ∈ G.neighborFinset v := (mem_inter.mp hy).1
            have hyv_ne : y ≠ v := fun h =>
              G.loopless.irrefl v (h ▸ (mem_neighborFinset G v y).mp hy_nv)
            have hsub : (Edges.filter fun p => p.1 = y).image Prod.snd ⊆
                G.neighborFinset v ∩ G.neighborFinset y := by
              intro x hx
              obtain ⟨⟨y', x'⟩, hp, rfl⟩ := mem_image.mp hx
              obtain ⟨hp2, rfl⟩ := mem_filter.mp hp
              obtain ⟨hp_m, hadj⟩ := mem_filter.mp hp2
              exact mem_inter.mpr ⟨(mem_product.mp hp_m).2, (mem_neighborFinset _ _ _).mpr
                hadj.symm⟩
            have hinj : (Edges.filter fun p => p.1 = y).card ≤
                ((Edges.filter fun p => p.1 = y).image Prod.snd).card := by
              refine Finset.card_le_card_of_injOn Prod.snd
                (fun p hp => mem_image.mpr ⟨p, hp, rfl⟩) ?_
              intro p1 hp1 p2 hp2 heq
              exact Prod.ext ((mem_filter.mp hp1).2.trans (mem_filter.mp hp2).2.symm) heq
            exact hinj.trans ((Finset.card_le_card hsub).trans (hfree v y hyv_ne.symm))
          calc Edges.card = ∑ y ∈ Bv, (Edges.filter fun p => p.1 = y).card := hcard_eq
            _ ≤ ∑ _y ∈ Bv, 1 := Finset.sum_le_sum hle1
            _ = Bv.card := by simp
        exact h1.trans h3
      exact (Finset.card_union_le _ _).trans (by omega)
    let Ni : V → Finset V := fun u => G.neighborFinset u \ insert v (G.neighborFinset v)
    let T := (G.neighborFinset v \ Bv_star).filter fun u => Disjoint (Ni u) (hmyB G q δ)
    have hbad_B : ((G.neighborFinset v \ Bv_star).filter fun u =>
        ¬ Disjoint (Ni u) (hmyB G q δ)).card ≤ (hmyB G q δ).card := by
      let S_bad := (G.neighborFinset v \ Bv_star).filter fun u => ¬ Disjoint (Ni u) (hmyB G q δ)
      have hex : ∀ u ∈ S_bad, ∃ b ∈ hmyB G q δ, b ∈ Ni u := by
        intro u hu
        have hnd := (mem_filter.mp hu).2
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨b, hb1, hb2⟩ := hnd
        exact ⟨b, hb2, hb1⟩
      choose b_fn hb_mem hb_Ni using hex
      refine Finset.card_le_card_of_injOn
        (fun u => if hu : u ∈ S_bad then b_fn u hu else u)
        (fun u hu => by dsimp only; rw [dite_eq_left (Finset.mem_coe.mp hu)]; exact hb_mem u hu)
        (fun u1 hu1 u2 hu2 heq => by
          dsimp only at heq
          rw [dite_eq_left (Finset.mem_coe.mp hu1), dite_eq_left (Finset.mem_coe.mp hu2)] at heq
          by_contra hne
          have hdisj := hNi_disj v (mem_sdiff.mp (mem_filter.mp hu1).1).1
            (mem_sdiff.mp (mem_filter.mp hu2).1).1 hne
          exact Finset.disjoint_left.mp hdisj
            (mem_insert_of_mem (hb_Ni u1 hu1))
            (heq ▸ mem_insert_of_mem (hb_Ni u2 hu2)))
    have hT_ge : (G.degree v : ℚ) - 2 * δ * (q : ℚ) - 6 / δ ≤ (T.card : ℚ) := by
      have hpart : (G.neighborFinset v \ Bv_star).card ≤ T.card + (hmyB G q δ).card := by
        have h1 : (G.neighborFinset v \ Bv_star).card = T.card +
            ((G.neighborFinset v \ Bv_star).filter fun u =>
              ¬ Disjoint (Ni u) (hmyB G q δ)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext u; simp only [T, mem_union, mem_filter]
            tauto
          · rw [Finset.disjoint_left]; intro u h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp
            h1).2
        omega
      have hsd : (G.neighborFinset v).card ≤
          (G.neighborFinset v \ Bv_star).card + Bv_star.card :=
        Finset.card_le_card_sdiff_add_card
      rw [card_neighborFinset_eq_degree] at hsd
      have hnat : G.degree v ≤ T.card + (hmyB G q δ).card + Bv_star.card := by omega
      have hq1 : (G.degree v : ℚ) ≤
          (T.card : ℚ) + ((hmyB G q δ).card : ℚ) + (Bv_star.card : ℚ) := by
        exact_mod_cast hnat
      have hq2 : (Bv_star.card : ℚ) ≤ 2 * (Bv.card : ℚ) := by exact_mod_cast hBv_star_le
      have hring : 2 / δ + 2 * (δ * (q : ℚ) + 2 / δ) = 2 * δ * (q : ℚ) + 6 / δ := by ring
      linarith only [hq1, hq2, hBv_le, hB_le, hring]
    have hT_big : (1 + ε) * (q : ℚ) / 2 + 1 ≤ (T.card : ℚ) := by linarith
    have hex_u : ∃ u ∈ T, ∑ x ∈ Ni u, hmyDef G q x ≤ 1 := by
      by_contra hno; push Not at hno
      have hsum_ge : 2 * T.card ≤ ∑ u ∈ T, ∑ x ∈ Ni u, hmyDef G q x := by
        calc 2 * T.card = ∑ _u ∈ T, 2 := by simp [mul_comm]
          _ ≤ ∑ u ∈ T, ∑ x ∈ Ni u, hmyDef G q x := Finset.sum_le_sum fun u hu => hno u hu
      have hsum_le : ∑ u ∈ T, ∑ x ∈ Ni u, hmyDef G q x ≤ ∑ x : V, hmyDef G q x := by
        have hT_sub : T ⊆ G.neighborFinset v := fun u hu =>
          (mem_sdiff.mp (mem_filter.mp hu).1).1
        calc ∑ u ∈ T, ∑ x ∈ Ni u, hmyDef G q x
            ≤ ∑ u ∈ T, ∑ x ∈ insert u (Ni u), hmyDef G q x :=
              Finset.sum_le_sum fun u _ =>
                Finset.sum_le_sum_of_subset (Finset.subset_insert _ _)
          _ = ∑ x ∈ T.biUnion (fun u => insert u (Ni u)), hmyDef G q x := by
              rw [Finset.sum_biUnion]
              intro u1 hu1 u2 hu2 hne
              exact hNi_disj v (hT_sub hu1) (hT_sub hu2) hne
          _ ≤ ∑ x : V, hmyDef G q x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hq_ge : 2 * (T.card : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1 := by
        have : (2 * T.card : ℚ) ≤ (∑ x : V, hmyDef G q x : ℚ) := by
          exact_mod_cast hsum_ge.trans hsum_le
        linarith
      linarith
    obtain ⟨u, huT, hu_f1⟩ := hex_u
    have hu_nv : u ∈ G.neighborFinset v := (mem_sdiff.mp (mem_filter.mp huT).1).1
    have hu_nBv_star : u ∉ Bv_star := (mem_sdiff.mp (mem_filter.mp huT).1).2
    have hu_disjB : Disjoint (Ni u) (hmyB G q δ) := (mem_filter.mp huT).2
    have hu_nBv : u ∉ Bv := fun h => hu_nBv_star (mem_union_left _ h)
    have hu_deg : G.degree u = q + 1 := by
      by_contra hne
      have hlt : G.degree u ≤ q := by have := hmax u; omega
      exact hu_nBv (mem_inter.mpr ⟨hu_nv, mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hlt⟩)⟩)
    have huv_ne : u ≠ v := fun h =>
      G.loopless.irrefl v (h ▸ (mem_neighborFinset G v u).mp hu_nv)
    have hNu_A : (Ni u).card - 1 ≤ (Ni u ∩ hmyA G q δ).card := by
      have hsub : Ni u \ (Ni u ∩ hmyA G q δ) ⊆ (Ni u).filter fun x => x ∉ hmySq1 G q := by
        intro x hx
        have hxNi := (mem_sdiff.mp hx).1
        have hxnA : x ∉ hmyA G q δ := fun h => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hxNi, h⟩)
        refine mem_filter.mpr ⟨hxNi, fun hxS => hxnA (mem_sdiff.mpr ⟨hxS, ?_⟩)⟩
        exact Finset.disjoint_left.mp hu_disjB hxNi
      have hfilt : ((Ni u).filter fun x => x ∉ hmySq1 G q).card ≤ ∑ x ∈ Ni u, hmyDef G q x := by
        calc ((Ni u).filter fun x => x ∉ hmySq1 G q).card
            = ∑ _x ∈ (Ni u).filter fun x => x ∉ hmySq1 G q, 1 := by simp
          _ ≤ ∑ x ∈ (Ni u).filter fun x => x ∉ hmySq1 G q, hmyDef G q x :=
              Finset.sum_le_sum fun x hx => hS_def x (mem_filter.mp hx).2
          _ ≤ ∑ x ∈ Ni u, hmyDef G q x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hc := (Finset.card_le_card hsub).trans (hfilt.trans hu_f1)
      have hsd : (Ni u).card ≤ (Ni u \ (Ni u ∩ hmyA G q δ)).card + (Ni u ∩ hmyA G q δ).card :=
        Finset.card_le_card_sdiff_add_card
      omega
    refine ⟨u, hu_nv, ?_⟩
    by_cases hne_int : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty
    · obtain ⟨y, hy⟩ := hne_int
      have hy_u := (mem_inter.mp hy).1
      have hy_v := (mem_inter.mp hy).2
      have hy_A : y ∈ hmyA G q δ := by
        have hy_nBv : y ∉ Bv := fun hyB => hu_nBv_star (mem_union_right _
          (mem_filter.mpr ⟨hu_nv, y, hyB, (mem_neighborFinset G u y).mp hy_u⟩))
        have hy_nSB : y ∉ hmyS G q ∪ hmyB G q δ := fun h => hy_nBv (mem_inter.mpr ⟨hy_v, h⟩)
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
          fun h => hy_nSB (mem_union_right _ h)⟩
        have := hmax y
        by_contra hne
        exact hy_nSB (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by omega⟩))
      have hNu_card : q - 1 ≤ (Ni u).card := by
        have hsub : G.neighborFinset u \ Ni u ⊆ {v} ∪ (G.neighborFinset u ∩ G.neighborFinset v) :=
          by
          intro x hx
          have hxu := (mem_sdiff.mp hx).1
          have hxm : x ∈ insert v (G.neighborFinset v) := by
            by_contra hn; exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨hxu, hn⟩)
          rcases mem_insert.mp hxm with rfl | hxv
          · exact mem_union_left _ (mem_singleton_self _)
          · exact mem_union_right _ (mem_inter.mpr ⟨hxu, hxv⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [Finset.card_singleton] at hc
        have hcf := hfree u v huv_ne
        have hsd : (G.neighborFinset u).card ≤ (G.neighborFinset u \ Ni u).card + (Ni u).card :=
          Finset.card_le_card_sdiff_add_card
        rw [card_neighborFinset_eq_degree, hu_deg] at hsd
        omega
      have hy_nNi : y ∉ Ni u := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem hy_v)
      have hsub_A : insert y (Ni u ∩ hmyA G q δ) ⊆ G.neighborFinset u ∩ hmyA G q δ := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨hy_u, hy_A⟩
        · exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hz').1).1, (mem_inter.mp hz').2⟩
      have hc := Finset.card_le_card hsub_A
      rw [Finset.card_insert_of_notMem (fun h => hy_nNi (mem_inter.mp h).1)] at hc
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne_int
      have hNu_card : q ≤ (Ni u).card := by
        have hsub : G.neighborFinset u \ Ni u ⊆ {v} := by
          intro x hx
          have hxu := (mem_sdiff.mp hx).1
          have hxm : x ∈ insert v (G.neighborFinset v) := by
            by_contra hn; exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨hxu, hn⟩)
          rcases mem_insert.mp hxm with rfl | hxv
          · exact mem_singleton_self _
          · exfalso
            have : x ∈ G.neighborFinset u ∩ G.neighborFinset v := mem_inter.mpr ⟨hxu, hxv⟩
            rw [hne_int] at this; simp at this
        have hc := (Finset.card_le_card hsub).trans (Finset.card_singleton v).le
        have hsd : (G.neighborFinset u).card ≤ (G.neighborFinset u \ Ni u).card + (Ni u).card :=
          Finset.card_le_card_sdiff_add_card
        rw [card_neighborFinset_eq_degree, hu_deg] at hsd
        omega
      have hsub_A : Ni u ∩ hmyA G q δ ⊆ G.neighborFinset u ∩ hmyA G q δ := fun _ hx =>
        mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
      have hc := Finset.card_le_card hsub_A
      omega

/-- Pairwise degree sum lower bound (HMY (10)): `d(x) + d(y) ≥ (2 - ε)q` for `x ≠ y`. -/
lemma hmy_deg_pair_ge {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq1 : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε : ℚ} (_hε0 : 0 < ε) (_hε1 : ε < 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    {x y : V} (hxy : x ≠ y) :
    (2 - ε) * (q : ℚ) ≤ (G.degree x : ℚ) + (G.degree y : ℚ) := by
  have hS_ge := (hmy_lemma_2_12 hq_even hq1 hV G hfree hmax).2
  have hS_def : ∀ z ∈ hmyS G q, 1 ≤ hmyDef G q z := fun z hz => by
    have := (mem_filter.mp hz).2; unfold hmyDef; omega
  let S_rest := (hmyS G q \ {x, y})
  have hS_rest_card : (hmyS G q).card ≤ S_rest.card + 2 := by
    have h1 : hmyS G q ⊆ S_rest ∪ {x, y} := by
      intro z hz; by_cases hzx : z = x
      · exact mem_union_right _ (hzx ▸ mem_insert_self _ _)
      · by_cases hzy : z = y
        · exact mem_union_right _ (hzy ▸ mem_insert_of_mem (mem_singleton_self _))
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hz, fun h => by
            rcases mem_insert.mp h with rfl | h'; exact hzx rfl
            exact hzy (mem_singleton.mp h')⟩)
    exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_pair hxy).le _))
  have hdisj : Disjoint {x, y} S_rest := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact (mem_sdiff.mp hz2).2 hz1
  have hsum_le : hmyDef G q x + hmyDef G q y + S_rest.card ≤ ∑ v : V, hmyDef G q v := by
    calc hmyDef G q x + hmyDef G q y + S_rest.card
        = ∑ z ∈ ({x, y} : Finset V), hmyDef G q z + ∑ _z ∈ S_rest, 1 := by
          rw [Finset.sum_pair hxy, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ z ∈ ({x, y} : Finset V), hmyDef G q z + ∑ z ∈ S_rest, hmyDef G q z := by
          refine Nat.add_le_add_left (Finset.sum_le_sum fun z hz => ?_) _
          exact hS_def z (mem_sdiff.mp hz).1
      _ = ∑ z ∈ ({x, y} ∪ S_rest), hmyDef G q z := by rw [Finset.sum_union hdisj]
      _ ≤ ∑ v : V, hmyDef G q v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsum_q : (hmyDef G q x : ℚ) + (hmyDef G q y : ℚ) + (S_rest.card : ℚ) ≤
      (q : ℚ) + ε * (q : ℚ) + 1 := by
    have : ((hmyDef G q x + hmyDef G q y + S_rest.card : ℕ) : ℚ) ≤
        (∑ v : V, hmyDef G q v : ℚ) := by exact_mod_cast hsum_le
    push_cast at this; linarith
  have hS_q : (q : ℚ) + 1 ≤ (S_rest.card : ℚ) + 2 := by
    have : q + 1 ≤ S_rest.card + 2 := hS_ge.trans hS_rest_card
    exact_mod_cast this
  have hdx := hmyDef_add_deg G q x (hmax x)
  have hdy := hmyDef_add_deg G q y (hmax y)
  have hdx_q : (hmyDef G q x : ℚ) + (G.degree x : ℚ) = (q : ℚ) + 1 := by exact_mod_cast hdx
  have hdy_q : (hmyDef G q y : ℚ) + (G.degree y : ℚ) = (q : ℚ) + 1 := by exact_mod_cast hdy
  linarith

/-- Helper for Section 6: for any non-feasible vertex `v`, every pair `{x, y} ⊆ N(v)` lies in a
unique line `L ∈ P \ R`, and every `x ∈ N(v)` lies in at least 2 lines of `Lv`. -/
lemma hmy_nonfeasible_lines {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq1 : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (he : (EqNum q : ℚ) - ε * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ))
    {P : Finset (Finset V)} (hP : IsProjPlane q P) (hRP : hmyR G q δ ⊆ P)
    (h1e : (2 : ℚ) ≤ (1 - ε) * (q : ℚ))
    {v : V} (hv_nf : ¬ IsFeasible G P v) :
    let Rc := P \ hmyR G q δ
    let Lv := Rc.filter fun L => 2 ≤ (L ∩ G.neighborFinset v).card
    (∀ x ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, x ≠ y →
      ∃! L : Finset V, L ∈ Lv ∧ x ∈ L ∧ y ∈ L) ∧
    (∀ x ∈ G.neighborFinset v, 2 ≤ (Lv.filter fun L => x ∈ L).card) := by
  intro Rc Lv
  have hbas := hmy_5_1_basic hq_even hq1 hV hε0 hε1 G hfree hmax he
  have hdv_ge2 : 2 ≤ G.degree v := by
    have h1 := hbas.2.2.2.2.2.2.1 v
    have h2 : (2 : ℚ) ≤ (G.degree v : ℚ) := by linarith
    exact_mod_cast h2
  have hv_nA : v ∉ hmyA G q δ := fun hvA => hv_nf
    ⟨G.neighborFinset v, hRP (mem_image.mpr ⟨v, hvA, rfl⟩), Subset.rfl⟩
  have hpair : ∀ x ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, x ≠ y →
      ∃! L : Finset V, L ∈ Lv ∧ x ∈ L ∧ y ∈ L := by
    intro x hx y hy hxy
    obtain ⟨L, ⟨hLP, hxL, hyL⟩, huniq⟩ := hP.2.2.2 x y hxy
    have hLnR : L ∉ hmyR G q δ := by
      intro hLR
      obtain ⟨u, huA, rfl⟩ := mem_image.mp hLR
      have huv : u ≠ v := fun h => hv_nA (h ▸ huA)
      have hsub : {x, y} ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨hxL, hx⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hyL, hy⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_pair hxy] at hc
      have := hfree u v huv; omega
    have hL_Lv : L ∈ Lv := by
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hLP, hLnR⟩, ?_⟩
      have hsub : {x, y} ⊆ L ∩ G.neighborFinset v := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨hxL, hx⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hyL, hy⟩
      exact (Finset.card_pair hxy).symm.le.trans (Finset.card_le_card hsub)
    refine ⟨L, ⟨hL_Lv, hxL, hyL⟩, fun L' ⟨hL'Lv, hxL', hyL'⟩ =>
      huniq L' ⟨(mem_sdiff.mp (mem_filter.mp hL'Lv).1).1, hxL', hyL'⟩⟩
  refine ⟨hpair, fun x hx => ?_⟩
  have hex_y1 : ∃ y1 ∈ G.neighborFinset v, y1 ≠ x := by
    by_contra hno; push Not at hno
    have hsub : G.neighborFinset v ⊆ {x} := fun y hy => mem_singleton.mpr (hno y hy)
    have hc := Finset.card_le_card hsub; rw [card_neighborFinset_eq_degree,
      Finset.card_singleton] at hc
    omega
  obtain ⟨y1, hy1, hy1x⟩ := hex_y1
  obtain ⟨L1, ⟨hL1_Lv, hxL1, _⟩, _⟩ := hpair x hx y1 hy1 hy1x.symm
  have hL1_P : L1 ∈ P := (mem_sdiff.mp (mem_filter.mp hL1_Lv).1).1
  have hex_y2 : ∃ y2 ∈ G.neighborFinset v, y2 ∉ L1 := by
    by_contra hno; push Not at hno
    exact hv_nf ⟨L1, hL1_P, fun y hy => hno y hy⟩
  obtain ⟨y2, hy2, hy2_nL1⟩ := hex_y2
  have hy2x : y2 ≠ x := fun h => hy2_nL1 (h ▸ hxL1)
  obtain ⟨L2, ⟨hL2_Lv, hxL2, hy2L2⟩, _⟩ := hpair x hx y2 hy2 hy2x.symm
  have hL12 : L1 ≠ L2 := fun h => hy2_nL1 (h ▸ hy2L2)
  have hsub : {L1, L2} ⊆ Lv.filter fun L => x ∈ L := by
    intro L hL; rcases mem_insert.mp hL with rfl | hL'
    · exact mem_filter.mpr ⟨hL1_Lv, hxL1⟩
    · rw [mem_singleton.mp hL']; exact mem_filter.mpr ⟨hL2_Lv, hxL2⟩
  exact (Finset.card_pair hL12).symm.le.trans (Finset.card_le_card hsub)

/-- HMY Claim 6.2: there exists a single vertex `w` such that every non-feasible vertex
`v ∉ B` of degree `≥ (1 + ε + 4δ)q/2 + 6/δ + 1` is near-feasible with `Kv = {w}`. -/
lemma hmy_claim_6_2 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hq_big : 2 + (2 / δ + 1) ^ 2 ≤ (1 - ε) * (q : ℚ))
    (h1e : (2 : ℚ) ≤ (1 - ε) * (q : ℚ))
    (hq_62 : (1 + ε) * (q : ℚ) + 2 / δ + 3 < (1 + ε + 4 * δ) * (q : ℚ) + 12 / δ - 2)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (he : (EqNum q : ℚ) - ε * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ))
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    {P : Finset (Finset V)} (hP : IsProjPlane q P) (hRP : hmyR G q δ ⊆ P) :
    ∃ w : V, ∀ v : V, ¬ IsFeasible G P v → v ∉ hmyB G q δ →
      (1 + ε + 4 * δ) * (q : ℚ) / 2 + 6 / δ + 1 ≤ (G.degree v : ℚ) →
      ∃ L ∈ P, G.neighborFinset v \ {w} ⊆ L := by
  let P_U2 : V → Prop := fun v => ¬ IsFeasible G P v ∧ v ∉ hmyB G q δ ∧
    (1 + ε + 4 * δ) * (q : ℚ) / 2 + 6 / δ + 1 ≤ (G.degree v : ℚ)
  let _ : DecidablePred P_U2 := Classical.decPred P_U2
  let U2 := Finset.univ.filter P_U2
  suffices h : ∃ w : V, ∀ v ∈ U2, ∃ L ∈ P, G.neighborFinset v \ {w} ⊆ L by
    obtain ⟨w, hw⟩ := h
    exact ⟨w, fun v hv_nf hv_nB hv_deg =>
      hw v (mem_filter.mpr ⟨mem_univ _, hv_nf, hv_nB, hv_deg⟩)⟩
  have hq1 : 1 ≤ q := by omega
  have h51 := hmy_claim_5_1 hq_even hq1 hV hε0 hε1 hδ0 hq_big G hfree hmax he
  have h61 := hmy_claim_6_1 hq_even hq1 hV hε0 hε1 hδ0 G hfree hmax he hfV h51.1
  let Rc := P \ hmyR G q δ
  have hRc_le : (Rc.card : ℚ) ≤ (1 + ε) * (q : ℚ) + 2 / δ + 1 := by
    have hR_card : (hmyR G q δ).card = (hmyA G q δ).card := by
      refine Finset.card_image_of_injOn fun a1 ha1 a2 ha2 heq => ?_
      by_contra hne
      have ha1_deg : G.degree a1 = q + 1 :=
        (mem_filter.mp (mem_sdiff.mp ha1).1).2
      have hsub : G.neighborFinset a1 ⊆ G.neighborFinset a1 ∩ G.neighborFinset a2 := fun z hz =>
        mem_inter.mpr ⟨hz, heq ▸ hz⟩
      have hc := (Finset.card_le_card hsub).trans (hfree a1 a2 hne)
      rw [card_neighborFinset_eq_degree, ha1_deg] at hc; omega
    have hRc_eq : Rc.card = P.card - (hmyR G q δ).card := Finset.card_sdiff_of_subset hRP
    have hP_card : P.card = q ^ 2 + q + 1 := hP.2.1
    have hq_P : (P.card : ℚ) = (q : ℚ) ^ 2 + (q : ℚ) + 1 := by exact_mod_cast hP_card
    have hq_R : (q : ℚ) ^ 2 - ε * (q : ℚ) - 2 / δ ≤ ((hmyR G q δ).card : ℚ) := by
      rw [hR_card]; exact h51.2
    have hq_Rc : (Rc.card : ℚ) = (P.card : ℚ) - ((hmyR G q δ).card : ℚ) := by
      have hle : (hmyR G q δ).card ≤ P.card := Finset.card_le_card hRP
      exact_mod_cast hRc_eq
    linarith
  have hv_props : ∀ v ∈ U2, ∃ w : V, (∃ L ∈ P, G.neighborFinset v \ {w} ⊆ L) ∧
      G.degree v - 1 ≤ (Rc.filter fun L => w ∈ L).card := by
    intro v hv
    have hv_nf : ¬ IsFeasible G P v := (mem_filter.mp hv).2.1
    have hv_nB : v ∉ hmyB G q δ := (mem_filter.mp hv).2.2.1
    have hv_deg : (1 + ε + 4 * δ) * (q : ℚ) / 2 + 6 / δ + 1 ≤ (G.degree v : ℚ) :=
      (mem_filter.mp hv).2.2.2
    obtain ⟨u, hu_nv, hu_A⟩ := h61.2 v hv_nB hv_deg
    let Lv := Rc.filter fun L => 2 ≤ (L ∩ G.neighborFinset v).card
    have hnf := hmy_nonfeasible_lines hq_even hq1 hV hε0 hε1 G hfree hmax he hP hRP h1e hv_nf
    -- Count lines in P containing u: R-lines from N(u) ∩ A, plus Lv-lines
    let Ru := (G.neighborFinset u ∩ hmyA G q δ).image (fun a => G.neighborFinset a)
    let Lu := Lv.filter fun L => u ∈ L
    have hRu_sub : Ru ⊆ P.filter fun L => u ∈ L := by
      intro L hL; obtain ⟨a, ha, rfl⟩ := mem_image.mp hL
      exact mem_filter.mpr ⟨hRP (mem_image.mpr ⟨a, (mem_inter.mp ha).2, rfl⟩),
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp ha).1).symm⟩
    have hRu_card : Ru.card = (G.neighborFinset u ∩ hmyA G q δ).card := by
      refine Finset.card_image_of_injOn fun a1 ha1 a2 ha2 heq => ?_
      by_contra hne
      have ha1_deg : G.degree a1 = q + 1 :=
        (mem_filter.mp (mem_sdiff.mp (mem_inter.mp ha1).2).1).2
      have hsub : G.neighborFinset a1 ⊆ G.neighborFinset a1 ∩ G.neighborFinset a2 := fun z hz =>
        mem_inter.mpr ⟨hz, heq ▸ hz⟩
      have hc := (Finset.card_le_card hsub).trans (hfree a1 a2 hne)
      rw [card_neighborFinset_eq_degree, ha1_deg] at hc; omega
    have hLu_sub : Lu ⊆ P.filter fun L => u ∈ L := fun L hL =>
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp hL).1).1).1,
        (mem_filter.mp hL).2⟩
    have hdisj_RL : Disjoint Ru Lu := by
      rw [Finset.disjoint_left]; intro L h1 h2
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
      exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h2).1).1).2
        (mem_image.mpr ⟨a, (mem_inter.mp ha).2, rfl⟩)
    have hsum_u : Ru.card + Lu.card ≤ q + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj_RL]
      exact (Finset.card_le_card (Finset.union_subset hRu_sub hLu_sub)).trans_eq (hP.2.2.1 u)
    have hLu_ge2 : 2 ≤ Lu.card := hnf.2 u hu_nv
    have hLu_eq2 : Lu.card = 2 := by omega
    obtain ⟨L1, L2, hL12_ne, hLu_eq⟩ := Finset.card_eq_two.mp hLu_eq2
    have hL1_Lu : L1 ∈ Lu := by rw [hLu_eq]; simp
    have hL2_Lu : L2 ∈ Lu := by rw [hLu_eq]; simp
    have hL1_Lv : L1 ∈ Lv := (mem_filter.mp hL1_Lu).1
    have hL2_Lv : L2 ∈ Lv := (mem_filter.mp hL2_Lu).1
    have huL1 : u ∈ L1 := (mem_filter.mp hL1_Lu).2
    have huL2 : u ∈ L2 := (mem_filter.mp hL2_Lu).2
    let N1 := L1 ∩ G.neighborFinset v
    let N2 := L2 ∩ G.neighborFinset v
    have hN12_inter : N1 ∩ N2 = {u} := by
      ext z; simp only [N1, N2, mem_inter, mem_singleton]
      constructor
      · rintro ⟨⟨hzL1, _⟩, ⟨hzL2, _⟩⟩
        have h1 := hP.1.2 L1 (mem_sdiff.mp (mem_filter.mp hL1_Lv).1).1
          L2 (mem_sdiff.mp (mem_filter.mp hL2_Lv).1).1 hL12_ne
        obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp h1
        have hz_w0 : z = w0 := mem_singleton.mp (hw0 ▸ mem_inter.mpr ⟨hzL1, hzL2⟩)
        have hu_w0 : u = w0 := mem_singleton.mp (hw0 ▸ mem_inter.mpr ⟨huL1, huL2⟩)
        exact hz_w0.trans hu_w0.symm
      · rintro rfl; exact ⟨⟨huL1, hu_nv⟩, ⟨huL2, hu_nv⟩⟩
    have hN12_union : N1 ∪ N2 = G.neighborFinset v := by
      ext y; simp only [N1, N2, mem_union, mem_inter]
      constructor
      · rintro (⟨_, hy⟩ | ⟨_, hy⟩) <;> exact hy
      · intro hy
        by_cases hyu : y = u
        · exact Or.inl ⟨hyu ▸ huL1, hy⟩
        · obtain ⟨L, ⟨hL_Lv, huL, hyL⟩, _⟩ := hnf.1 u hu_nv y hy (Ne.symm hyu)
          have hL_Lu : L ∈ Lu := mem_filter.mpr ⟨hL_Lv, huL⟩
          rw [hLu_eq] at hL_Lu
          rcases mem_insert.mp hL_Lu with rfl | hL'
          · exact Or.inl ⟨hyL, hy⟩
          · rw [mem_singleton.mp hL'] at hyL; exact Or.inr ⟨hyL, hy⟩
    have hN1_ge2 : 2 ≤ N1.card := (mem_filter.mp hL1_Lv).2
    have hN2_ge2 : 2 ≤ N2.card := (mem_filter.mp hL2_Lv).2
    -- Every pair (x1, x2) ∈ (N1 \ {u}) × (N2 \ {u}) maps injectively into Lv \ {L1, L2}
    let f_pair : V × V → Finset V := fun p =>
      if hp : p.1 ∈ G.neighborFinset v ∧ p.2 ∈ G.neighborFinset v ∧ p.1 ≠ p.2 then
        Classical.choose (hnf.1 p.1 hp.1 p.2 hp.2.1 hp.2.2).exists
      else ∅
    have hf_spec : ∀ x1 ∈ N1.erase u, ∀ x2 ∈ N2.erase u,
        f_pair (x1, x2) ∈ Lv \ {L1, L2} ∧ x1 ∈ f_pair (x1, x2) ∧ x2 ∈ f_pair (x1, x2) := by
      intro x1 hx1 x2 hx2
      have hx1_ne : x1 ≠ u := (Finset.mem_erase.mp hx1).1
      have hx2_ne : x2 ≠ u := (Finset.mem_erase.mp hx2).1
      have hx1_N1 : x1 ∈ N1 := (Finset.mem_erase.mp hx1).2
      have hx2_N2 : x2 ∈ N2 := (Finset.mem_erase.mp hx2).2
      have hx1_nv : x1 ∈ G.neighborFinset v := (mem_inter.mp hx1_N1).2
      have hx2_nv : x2 ∈ G.neighborFinset v := (mem_inter.mp hx2_N2).2
      have hx12 : x1 ≠ x2 := fun h => by
        have hmem : x1 ∈ N1 ∩ N2 := mem_inter.mpr ⟨hx1_N1, h ▸ hx2_N2⟩
        rw [hN12_inter, mem_singleton] at hmem; exact hx1_ne hmem
      have hprop : x1 ∈ G.neighborFinset v ∧ x2 ∈ G.neighborFinset v ∧ x1 ≠ x2 :=
        ⟨hx1_nv, hx2_nv, hx12⟩
      have hch := Classical.choose_spec (hnf.1 x1 hx1_nv x2 hx2_nv hx12).exists
      have hf_eq : f_pair (x1, x2) =
          Classical.choose (hnf.1 x1 hx1_nv x2 hx2_nv hx12).exists := by
        simp only [f_pair, dite_eq_left hprop]
      rw [hf_eq]
      refine ⟨mem_sdiff.mpr ⟨hch.1, fun h => ?_⟩, hch.2.1, hch.2.2⟩
      rcases mem_insert.mp h with rfl | h'
      · have hmem : x2 ∈ N1 ∩ N2 := mem_inter.mpr ⟨mem_inter.mpr ⟨hch.2.2, hx2_nv⟩, hx2_N2⟩
        rw [hN12_inter, mem_singleton] at hmem; exact hx2_ne hmem
      · rw [mem_singleton.mp h'] at hch
        have hmem : x1 ∈ N1 ∩ N2 := mem_inter.mpr ⟨hx1_N1, mem_inter.mpr ⟨hch.2.1, hx1_nv⟩⟩
        rw [hN12_inter, mem_singleton] at hmem; exact hx1_ne hmem
    have hf_inj : ∀ p1 ∈ (N1.erase u) ×ˢ (N2.erase u),
        ∀ p2 ∈ (N1.erase u) ×ˢ (N2.erase u), f_pair p1 = f_pair p2 → p1 = p2 := by
      rintro ⟨x1, x2⟩ hp1 ⟨y1, y2⟩ hp2 heq
      have hx1 := (hf_spec x1 (mem_product.mp hp1).1 x2 (mem_product.mp hp1).2)
      have hy1 := (hf_spec y1 (mem_product.mp hp2).1 y2 (mem_product.mp hp2).2)
      have hx1_N1 := (mem_inter.mp (Finset.mem_erase.mp (mem_product.mp hp1).1).2).1
      have hy1_N1 := (mem_inter.mp (Finset.mem_erase.mp (mem_product.mp hp2).1).2).1
      have hx2_N2 := (mem_inter.mp (Finset.mem_erase.mp (mem_product.mp hp1).2).2).1
      have hy2_N2 := (mem_inter.mp (Finset.mem_erase.mp (mem_product.mp hp2).2).2).1
      have hL_ne1 : f_pair (x1, x2) ≠ L1 := fun h =>
        (mem_sdiff.mp hx1.1).2 (h ▸ mem_insert_self _ _)
      have hL_ne2 : f_pair (x1, x2) ≠ L2 := fun h =>
        (mem_sdiff.mp hx1.1).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hL_P : f_pair (x1, x2) ∈ P :=
        (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hx1.1).1).1).1
      have hL1_P : L1 ∈ P := (mem_sdiff.mp (mem_filter.mp hL1_Lv).1).1
      have hL2_P : L2 ∈ P := (mem_sdiff.mp (mem_filter.mp hL2_Lv).1).1
      have h1 : x1 = y1 := by
        have hi := hP.1.2 (f_pair (x1, x2)) hL_P L1 hL1_P hL_ne1
        obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hi
        have hx := mem_singleton.mp (hw0 ▸ mem_inter.mpr ⟨hx1.2.1, hx1_N1⟩)
        have hy := mem_singleton.mp (hw0 ▸ mem_inter.mpr ⟨heq ▸ hy1.2.1, hy1_N1⟩)
        exact hx.trans hy.symm
      have h2 : x2 = y2 := by
        have hi := hP.1.2 (f_pair (x1, x2)) hL_P L2 hL2_P hL_ne2
        obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hi
        have hx := mem_singleton.mp (hw0 ▸ mem_inter.mpr ⟨hx1.2.2, hx2_N2⟩)
        have hy := mem_singleton.mp (hw0 ▸ mem_inter.mpr ⟨heq ▸ hy1.2.2, hy2_N2⟩)
        exact hx.trans hy.symm
      exact Prod.ext h1 h2
    have hLv_ge : (N1.card - 1) * (N2.card - 1) + 2 ≤ Lv.card := by
      have h1 : ((N1.erase u) ×ˢ (N2.erase u)).card ≤ (Lv \ {L1, L2}).card :=
        Finset.card_le_card_of_injOn f_pair
          (fun p hp => (hf_spec p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2).1)
          hf_inj
      rw [Finset.card_product, Finset.card_erase_of_mem (mem_inter.mpr ⟨huL1, hu_nv⟩),
        Finset.card_erase_of_mem (mem_inter.mpr ⟨huL2, hu_nv⟩)] at h1
      have hsub12 : {L1, L2} ⊆ Lv := fun L hL => by
        rcases mem_insert.mp hL with rfl | hL'
        · exact hL1_Lv
        · rw [mem_singleton.mp hL']; exact hL2_Lv
      rw [Finset.card_sdiff_of_subset hsub12, Finset.card_pair hL12_ne] at h1
      change (N1.card - 1) * (N2.card - 1) ≤ Lv.card - 2 at h1
      have : 2 ≤ Lv.card := (Finset.card_pair hL12_ne).symm.le.trans (Finset.card_le_card hsub12)
      omega
    have hN_sum : N1.card + N2.card = G.degree v + 1 := by
      have h := Finset.card_union_add_card_inter N1 N2
      rw [hN12_union, hN12_inter, card_neighborFinset_eq_degree, Finset.card_singleton] at h
      exact h.symm
    have hnot_both3 : ¬ (3 ≤ N1.card ∧ 3 ≤ N2.card) := by
      rintro ⟨h31, h32⟩
      let a := N1.card - 1
      let b := N2.card - 1
      have ha : 2 ≤ a := by omega
      have hb : 2 ≤ b := by omega
      have hmul' : 2 * (a + b) ≤ a * b + 4 := by
        zify at ha hb ⊢
        have h0 : 0 ≤ ((a : ℤ) - 2) * ((b : ℤ) - 2) := mul_nonneg (by omega) (by omega)
        have hring : ((a : ℤ) - 2) * ((b : ℤ) - 2) =
            (a : ℤ) * (b : ℤ) - 2 * ((a : ℤ) + (b : ℤ)) + 4 := by ring
        linarith only [h0, hring]
      have hmul : 2 * (G.degree v - 3) ≤ (N1.card - 1) * (N2.card - 1) := by
        change 2 * (G.degree v - 3) ≤ a * b; omega
      have hLv_big : 2 * G.degree v - 4 ≤ Lv.card := by omega
      have hLv_Rc : Lv.card ≤ Rc.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hq_Lv : 2 * (G.degree v : ℚ) - 4 ≤ (Rc.card : ℚ) := by
        have : 2 * G.degree v - 4 ≤ Rc.card := hLv_big.trans hLv_Rc
        have h1 : ((2 * G.degree v - 4 : ℕ) : ℚ) ≤ (Rc.card : ℚ) := by exact_mod_cast this
        have h2 : 4 ≤ 2 * G.degree v := by omega
        rw [Nat.cast_sub h2] at h1; push_cast at h1; exact h1
      have hring : ((1 + ε + 4 * δ) * (q : ℚ) / 2 + 6 / δ + 1) * 2 =
          (1 + ε + 4 * δ) * (q : ℚ) + 12 / δ + 2 := by ring
      linarith only [hv_deg, hq_Lv, hRc_le, hq_62, hring]
    have hcase : (N2.card = 2 ∧ N1.card = G.degree v - 1) ∨
        (N1.card = 2 ∧ N2.card = G.degree v - 1) := by omega
    have hfrom : ∀ (La Lb Na Nb : Finset V),
        La ∈ Lv → Lb ∈ Lv → La ≠ Lb →
        Na = La ∩ G.neighborFinset v → Nb = Lb ∩ G.neighborFinset v →
        Na ∩ Nb = {u} → Na ∪ Nb = G.neighborFinset v →
        Nb.card = 2 → Na.card = G.degree v - 1 →
        (∀ x1 ∈ Na.erase u, ∀ x2 ∈ Nb.erase u,
          ∃ L ∈ Lv, L ≠ La ∧ L ≠ Lb ∧ x1 ∈ L ∧ x2 ∈ L) →
        ∃ w : V, (∃ L ∈ P, G.neighborFinset v \ {w} ⊆ L) ∧
          G.degree v - 1 ≤ (Rc.filter fun L => w ∈ L).card := by
      intro La Lb Na Nb hLa_Lv hLb_Lv hLab hNa hNb hNab_i hNab_u hNb2 hNa_d hpair_ex
      have hNb_e : (Nb.erase u).card = 1 := by
        have hu_Nb : u ∈ Nb := by
          have : u ∈ Na ∩ Nb := by rw [hNab_i]; simp
          exact (mem_inter.mp this).2
        rw [Finset.card_erase_of_mem hu_Nb, hNb2]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hNb_e
      have hw_Nb : w ∈ Nb := Finset.mem_of_mem_erase (hw ▸ mem_singleton_self _)
      have hwu : w ≠ u := (Finset.mem_erase.mp (hw ▸ mem_singleton_self _)).1
      have hw_Lb : w ∈ Lb := by rw [hNb] at hw_Nb; exact (mem_inter.mp hw_Nb).1
      refine ⟨w, ⟨La, (mem_sdiff.mp (mem_filter.mp hLa_Lv).1).1, fun z hz => ?_⟩, ?_⟩
      · have hz_nv := (mem_sdiff.mp hz).1
        have hzw : z ≠ w := fun h => (mem_sdiff.mp hz).2 (h ▸ mem_singleton_self _)
        rw [← hNab_u] at hz_nv
        rcases mem_union.mp hz_nv with hz1 | hz2
        · rw [hNa] at hz1; exact (mem_inter.mp hz1).1
        · by_cases hzu : z = u
          · have hu_Na : u ∈ Na := by
              have : u ∈ Na ∩ Nb := by rw [hNab_i]; simp
              exact (mem_inter.mp this).1
            rw [hNa] at hu_Na; exact hzu ▸ (mem_inter.mp hu_Na).1
          · exfalso
            have hz_er : z ∈ Nb.erase u := Finset.mem_erase.mpr ⟨hzu, hz2⟩
            rw [hw, mem_singleton] at hz_er; exact hzw hz_er
      · let g : V → Finset V := fun x1 =>
          if hx1 : x1 ∈ Na.erase u then
            Classical.choose (hpair_ex x1 hx1 w (hw ▸ mem_singleton_self _))
          else ∅
        have hg_spec : ∀ x1 ∈ Na.erase u,
            g x1 ∈ (Rc.filter fun L => w ∈ L).erase Lb ∧ x1 ∈ g x1 := by
          intro x1 hx1
          have hch := Classical.choose_spec (hpair_ex x1 hx1 w (hw ▸ mem_singleton_self _))
          have hg_eq : g x1 = Classical.choose (hpair_ex x1 hx1 w (hw ▸ mem_singleton_self _)) := by
            simp only [g, dite_eq_left hx1]
          rw [hg_eq]
          exact ⟨Finset.mem_erase.mpr ⟨hch.2.2.1, mem_filter.mpr
            ⟨(mem_filter.mp hch.1).1, hch.2.2.2.2⟩⟩, hch.2.2.2.1⟩
        have hg_inj : ∀ x1 ∈ Na.erase u, ∀ x2 ∈ Na.erase u, g x1 = g x2 → x1 = x2 := by
          intro x1 hx1 x2 hx2 heq
          have h1 := hg_spec x1 hx1; have h2 := hg_spec x2 hx2
          have hg_Lv : g x1 ∈ Lv := by
            have hch := Classical.choose_spec (hpair_ex x1 hx1 w (hw ▸ mem_singleton_self _))
            have hg_eq : g x1
              = Classical.choose (hpair_ex x1 hx1 w (hw ▸ mem_singleton_self _)) := by
              simp only [g, dite_eq_left hx1]
            rw [hg_eq]; exact hch.1
          have hg_neLa : g x1 ≠ La := by
            have hch := Classical.choose_spec (hpair_ex x1 hx1 w (hw ▸ mem_singleton_self _))
            have hg_eq : g x1
              = Classical.choose (hpair_ex x1 hx1 w (hw ▸ mem_singleton_self _)) := by
              simp only [g, dite_eq_left hx1]
            rw [hg_eq]; exact hch.2.1
          have hi := hP.1.2 (g x1) (mem_sdiff.mp (mem_filter.mp hg_Lv).1).1
            La (mem_sdiff.mp (mem_filter.mp hLa_Lv).1).1 hg_neLa
          obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hi
          have hx1_Na : x1 ∈ La := by
            have := (Finset.mem_erase.mp hx1).2; rw [hNa] at this; exact (mem_inter.mp this).1
          have hx2_Na : x2 ∈ La := by
            have := (Finset.mem_erase.mp hx2).2; rw [hNa] at this; exact (mem_inter.mp this).1
          have hwx1 := mem_singleton.mp (hw0 ▸ mem_inter.mpr ⟨h1.2, hx1_Na⟩)
          have hwx2 := mem_singleton.mp (hw0 ▸ mem_inter.mpr ⟨heq ▸ h2.2, hx2_Na⟩)
          exact hwx1.trans hwx2.symm
        have hc1 : (Na.erase u).card ≤ ((Rc.filter fun L => w ∈ L).erase Lb).card :=
          Finset.card_le_card_of_injOn g (fun x1 hx1 => (hg_spec x1 hx1).1) hg_inj
        have hu_Na : u ∈ Na := by
          have : u ∈ Na ∩ Nb := by rw [hNab_i]; simp
          exact (mem_inter.mp this).1
        rw [Finset.card_erase_of_mem hu_Na, hNa_d,
          Finset.card_erase_of_mem (mem_filter.mpr ⟨(mem_filter.mp hLb_Lv).1, hw_Lb⟩)] at hc1
        omega
    rcases hcase with ⟨h2, h1⟩ | ⟨h1, h2⟩
    · refine hfrom L1 L2 N1 N2 hL1_Lv hL2_Lv hL12_ne rfl rfl hN12_inter hN12_union h2 h1
        fun x1 hx1 x2 hx2 => ?_
      have hsp := hf_spec x1 hx1 x2 hx2
      exact ⟨f_pair (x1, x2), (mem_sdiff.mp hsp.1).1,
        fun h => (mem_sdiff.mp hsp.1).2 (h ▸ mem_insert_self _ _),
        fun h => (mem_sdiff.mp hsp.1).2 (h ▸ mem_insert_of_mem (mem_singleton_self _)),
        hsp.2.1, hsp.2.2⟩
    · refine hfrom L2 L1 N2 N1 hL2_Lv hL1_Lv hL12_ne.symm rfl rfl
        (by rw [Finset.inter_comm]; exact hN12_inter)
        (by rw [Finset.union_comm]; exact hN12_union) h1 h2
        fun x1 hx1 x2 hx2 => ?_
      have hsp := hf_spec x2 hx2 x1 hx1
      exact ⟨f_pair (x2, x1), (mem_sdiff.mp hsp.1).1,
        fun h => (mem_sdiff.mp hsp.1).2 (h ▸ mem_insert_of_mem (mem_singleton_self _)),
        fun h => (mem_sdiff.mp hsp.1).2 (h ▸ mem_insert_self _ _),
        hsp.2.2, hsp.2.1⟩
  by_cases hU2 : U2.Nonempty
  · obtain ⟨v0, hv0⟩ := hU2
    obtain ⟨w, _, hw_deg⟩ := hv_props v0 hv0
    refine ⟨w, fun v hv => ?_⟩
    obtain ⟨w', hw'_L, hw'_deg⟩ := hv_props v hv
    by_cases hww' : w = w'
    · subst hww'; exact hw'_L
    · exfalso
      have hv0_deg := (mem_filter.mp hv0).2.2.2
      have hv_deg := (mem_filter.mp hv).2.2.2
      have hinter_le1 : (Rc.filter (fun L => w ∈ L) ∩ Rc.filter (fun L => w' ∈ L)).card ≤ 1 := by
        rw [Finset.card_le_one]; intro La hLa Lb hLb
        by_contra hne
        have hLa_P := (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hLa).1).1).1
        have hLb_P := (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hLb).1).1).1
        have hsub : {w, w'} ⊆ La ∩ Lb := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hLa).1).2,
              (mem_filter.mp (mem_inter.mp hLb).1).2⟩
          · rw [mem_singleton.mp hz']
            exact mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hLa).2).2,
              (mem_filter.mp (mem_inter.mp hLb).2).2⟩
        have hc := (Finset.card_pair hww').symm.le.trans (Finset.card_le_card hsub)
        have := hP.1.2 La hLa_P Lb hLb_P hne; omega
      have hcard_u := Finset.card_union_add_card_inter
        (Rc.filter fun L => w ∈ L) (Rc.filter fun L => w' ∈ L)
      have hu_Rc : (Rc.filter (fun L => w ∈ L) ∪ Rc.filter (fun L => w' ∈ L)).card ≤ Rc.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      have hsum_le : G.degree v0 - 1 + (G.degree v - 1) ≤ Rc.card + 1 := by omega
      have hq_sum : (G.degree v0 : ℚ) - 1 + ((G.degree v : ℚ) - 1) ≤ (Rc.card : ℚ) + 1 := by
        have h1 : ((G.degree v0 - 1 + (G.degree v - 1) : ℕ) : ℚ) ≤ (Rc.card + 1 : ℚ) := by
          exact_mod_cast hsum_le
        have hd0 : 1 ≤ G.degree v0 := by
          have : (1 : ℚ) ≤ (G.degree v0 : ℚ) := by linarith [show (0 : ℚ) < 6 / δ by positivity,
            show (0 : ℚ) < (1 + ε + 4 * δ) * (q : ℚ) / 2 by positivity]
          exact_mod_cast this
        have hd1 : 1 ≤ G.degree v := by
          have : (1 : ℚ) ≤ (G.degree v : ℚ) := by linarith [show (0 : ℚ) < 6 / δ by positivity,
            show (0 : ℚ) < (1 + ε + 4 * δ) * (q : ℚ) / 2 by positivity]
          exact_mod_cast this
        rw [Nat.cast_add, Nat.cast_sub hd0, Nat.cast_sub hd1] at h1
        push_cast at h1; exact h1
      have hadd : (1 + ε + 4 * δ) * (q : ℚ) + 12 / δ ≤
          (G.degree v0 : ℚ) - 1 + ((G.degree v : ℚ) - 1) := by
        have hsum := add_le_add hv0_deg hv_deg
        have hring : (1 + ε + 4 * δ) * (q : ℚ) / 2 + 6 / δ + 1 +
            ((1 + ε + 4 * δ) * (q : ℚ) / 2 + 6 / δ + 1) =
            (1 + ε + 4 * δ) * (q : ℚ) + 12 / δ + 2 := by ring
        linarith only [hsum, hring]
      linarith only [hadd, hq_sum, hRc_le, hq_62]
  · rw [Finset.not_nonempty_iff_eq_empty] at hU2
    have hV_nonempty : Nonempty V := Fintype.card_pos_iff.mp (by rw [hV]; positivity)
    exact ⟨Classical.choice hV_nonempty, fun v hv => by rw [hU2] at hv; simp at hv⟩

/-- HMY Claim 6.3: every non-feasible vertex is `(P, δ)`-near-feasible. -/
lemma hmy_claim_6_3 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hq_big : 2 + (2 / δ + 1) ^ 2 ≤ (1 - ε) * (q : ℚ))
    (h1e : (2 : ℚ) ≤ (1 - ε) * (q : ℚ))
    (hq_63_a : (1 + ε) * (q : ℚ) + 2 / δ + 1 < 4 * (q : ℚ))
    (hq_63_b : 2 * (ε / (1 - ε) + 2 / δ + 2) ≤ 5 / δ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (he : (EqNum q : ℚ) - ε * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ))
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    {P : Finset (Finset V)} (hP : IsProjPlane q P) (hRP : hmyR G q δ ⊆ P)
    {v : V} (hv_nf : ¬ IsFeasible G P v) :
    ∃ L Kv : Finset V, IsNearFeasible G q δ P v L Kv := by
  have hq1 : 1 ≤ q := by omega
  have h51 := hmy_claim_5_1 hq_even hq1 hV hε0 hε1 hδ0 hq_big G hfree hmax he
  have h61 := hmy_claim_6_1 hq_even hq1 hV hε0 hε1 hδ0 G hfree hmax he hfV h51.1
  let Rc := P \ hmyR G q δ
  have hRc_le : (Rc.card : ℚ) ≤ (1 + ε) * (q : ℚ) + 2 / δ + 1 := by
    have hR_card : (hmyR G q δ).card = (hmyA G q δ).card := by
      refine Finset.card_image_of_injOn fun a1 ha1 a2 ha2 heq => ?_
      by_contra hne
      have ha1_deg : G.degree a1 = q + 1 :=
        (mem_filter.mp (mem_sdiff.mp ha1).1).2
      have hsub : G.neighborFinset a1 ⊆ G.neighborFinset a1 ∩ G.neighborFinset a2 := fun z hz =>
        mem_inter.mpr ⟨hz, heq ▸ hz⟩
      have hc := (Finset.card_le_card hsub).trans (hfree a1 a2 hne)
      rw [card_neighborFinset_eq_degree, ha1_deg] at hc; omega
    have hRc_eq : Rc.card = P.card - (hmyR G q δ).card := Finset.card_sdiff_of_subset hRP
    have hP_card : P.card = q ^ 2 + q + 1 := hP.2.1
    have hq_P : (P.card : ℚ) = (q : ℚ) ^ 2 + (q : ℚ) + 1 := by exact_mod_cast hP_card
    have hq_R : (q : ℚ) ^ 2 - ε * (q : ℚ) - 2 / δ ≤ ((hmyR G q δ).card : ℚ) := by
      rw [hR_card]; exact h51.2
    have hq_Rc : (Rc.card : ℚ) = (P.card : ℚ) - ((hmyR G q δ).card : ℚ) := by
      have hle : (hmyR G q δ).card ≤ P.card := Finset.card_le_card hRP
      exact_mod_cast hRc_eq
    linarith
  obtain ⟨u, hu_nv, hu_A⟩ := h61.1 v
  let Lv := Rc.filter fun L => 2 ≤ (L ∩ G.neighborFinset v).card
  have hnf := hmy_nonfeasible_lines hq_even hq1 hV hε0 hε1 G hfree hmax he hP hRP h1e hv_nf
  let U := Lv.filter fun L => u ∈ L
  let Ru := (G.neighborFinset u ∩ hmyA G q δ).image (fun a => G.neighborFinset a)
  have hRu_sub : Ru ⊆ P.filter fun L => u ∈ L := by
    intro L hL; obtain ⟨a, ha, rfl⟩ := mem_image.mp hL
    exact mem_filter.mpr ⟨hRP (mem_image.mpr ⟨a, (mem_inter.mp ha).2, rfl⟩),
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp ha).1).symm⟩
  have hRu_card : Ru.card = (G.neighborFinset u ∩ hmyA G q δ).card := by
    refine Finset.card_image_of_injOn fun a1 ha1 a2 ha2 heq => ?_
    by_contra hne
    have ha1_deg : G.degree a1 = q + 1 :=
      (mem_filter.mp (mem_sdiff.mp (mem_inter.mp ha1).2).1).2
    have hsub : G.neighborFinset a1 ⊆ G.neighborFinset a1 ∩ G.neighborFinset a2 := fun z hz =>
      mem_inter.mpr ⟨hz, heq ▸ hz⟩
    have hc := (Finset.card_le_card hsub).trans (hfree a1 a2 hne)
    rw [card_neighborFinset_eq_degree, ha1_deg] at hc; omega
  have hU_sub : U ⊆ P.filter fun L => u ∈ L := fun L hL =>
    mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp hL).1).1).1,
      (mem_filter.mp hL).2⟩
  have hdisj_RU : Disjoint Ru U := by
    rw [Finset.disjoint_left]; intro L h1 h2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
    exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h2).1).1).2
      (mem_image.mpr ⟨a, (mem_inter.mp ha).2, rfl⟩)
  have hsum_u : Ru.card + U.card ≤ q + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_RU]
    exact (Finset.card_le_card (Finset.union_subset hRu_sub hU_sub)).trans_eq (hP.2.2.1 u)
  have hU_le : (U.card : ℚ) ≤ ε / (1 - ε) + 2 / δ + 3 := by
    have h1 : (Ru.card : ℚ) + (U.card : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast hsum_u
    rw [hRu_card] at h1; linarith
  have hU_ge2 : 2 ≤ U.card := hnf.2 u hu_nv
  -- Product bound for any two distinct L1, L2 ∈ U
  have hprod_le : ∀ L1 ∈ U, ∀ L2 ∈ U, L1 ≠ L2 →
      ((L1 ∩ G.neighborFinset v).card - 1) * ((L2 ∩ G.neighborFinset v).card - 1) ≤ Lv.card := by
    intro L1 hL1 L2 hL2 hL12
    have hL1_Lv : L1 ∈ Lv := (mem_filter.mp hL1).1
    have hL2_Lv : L2 ∈ Lv := (mem_filter.mp hL2).1
    have huL1 : u ∈ L1 := (mem_filter.mp hL1).2
    have huL2 : u ∈ L2 := (mem_filter.mp hL2).2
    let N1 := L1 ∩ G.neighborFinset v
    let N2 := L2 ∩ G.neighborFinset v
    have hN12_i : N1 ∩ N2 = {u} := by
      ext z; simp only [N1, N2, mem_inter, mem_singleton]
      constructor
      · rintro ⟨⟨hz1, _⟩, ⟨hz2, _⟩⟩
        have hi := hP.1.2 L1 (mem_sdiff.mp (mem_filter.mp hL1_Lv).1).1
          L2 (mem_sdiff.mp (mem_filter.mp hL2_Lv).1).1 hL12
        obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hi
        exact (mem_singleton.mp (hw0 ▸ mem_inter.mpr ⟨hz1, hz2⟩)).trans
          (mem_singleton.mp (hw0 ▸ mem_inter.mpr ⟨huL1, huL2⟩)).symm
      · rintro rfl; exact ⟨⟨huL1, hu_nv⟩, ⟨huL2, hu_nv⟩⟩
    let f_p : V × V → Finset V := fun p =>
      if hp : p.1 ∈ G.neighborFinset v ∧ p.2 ∈ G.neighborFinset v ∧ p.1 ≠ p.2 then
        Classical.choose (hnf.1 p.1 hp.1 p.2 hp.2.1 hp.2.2).exists
      else ∅
    have hf_spec : ∀ x1 ∈ N1.erase u, ∀ x2 ∈ N2.erase u,
        f_p (x1, x2) ∈ Lv ∧ x1 ∈ f_p (x1, x2) ∧ x2 ∈ f_p (x1, x2) ∧
        f_p (x1, x2) ≠ L1 ∧ f_p (x1, x2) ≠ L2 := by
      intro x1 hx1 x2 hx2
      have hx1_ne := (Finset.mem_erase.mp hx1).1
      have hx2_ne := (Finset.mem_erase.mp hx2).1
      have hx1_N1 := (Finset.mem_erase.mp hx1).2
      have hx2_N2 := (Finset.mem_erase.mp hx2).2
      have hx1_nv := (mem_inter.mp hx1_N1).2
      have hx2_nv := (mem_inter.mp hx2_N2).2
      have hx12 : x1 ≠ x2 := fun h => by
        have hmem : x1 ∈ N1 ∩ N2 := mem_inter.mpr ⟨hx1_N1, h ▸ hx2_N2⟩
        rw [hN12_i, mem_singleton] at hmem; exact hx1_ne hmem
      have hprop : x1 ∈ G.neighborFinset v ∧ x2 ∈ G.neighborFinset v ∧ x1 ≠ x2 :=
        ⟨hx1_nv, hx2_nv, hx12⟩
      have hch := Classical.choose_spec (hnf.1 x1 hx1_nv x2 hx2_nv hx12).exists
      have hf_eq : f_p (x1, x2) =
          Classical.choose (hnf.1 x1 hx1_nv x2 hx2_nv hx12).exists := by
        simp only [f_p, dite_eq_left hprop]
      rw [hf_eq]
      refine ⟨hch.1, hch.2.1, hch.2.2, fun h => ?_, fun h => ?_⟩
      · have hmem : x2 ∈ N1 ∩ N2 := mem_inter.mpr ⟨mem_inter.mpr ⟨h ▸ hch.2.2, hx2_nv⟩, hx2_N2⟩
        rw [hN12_i, mem_singleton] at hmem; exact hx2_ne hmem
      · have hmem : x1 ∈ N1 ∩ N2 := mem_inter.mpr ⟨hx1_N1, mem_inter.mpr ⟨h ▸ hch.2.1, hx1_nv⟩⟩
        rw [hN12_i, mem_singleton] at hmem; exact hx1_ne hmem
    have hc := Finset.card_le_card_of_injOn f_p
      (fun p hp => (hf_spec p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2).1)
      (fun p1 hp1 p2 hp2 heq => by
        obtain ⟨x1, x2⟩ := p1; obtain ⟨y1, y2⟩ := p2
        have h1 := hf_spec x1 (mem_product.mp hp1).1 x2 (mem_product.mp hp1).2
        have h2 := hf_spec y1 (mem_product.mp hp2).1 y2 (mem_product.mp hp2).2
        have hx1_N1 := (mem_inter.mp (Finset.mem_erase.mp (mem_product.mp hp1).1).2).1
        have hy1_N1 := (mem_inter.mp (Finset.mem_erase.mp (mem_product.mp hp2).1).2).1
        have hx2_N2 := (mem_inter.mp (Finset.mem_erase.mp (mem_product.mp hp1).2).2).1
        have hy2_N2 := (mem_inter.mp (Finset.mem_erase.mp (mem_product.mp hp2).2).2).1
        have hL_P : f_p (x1, x2) ∈ P := (mem_sdiff.mp (mem_filter.mp h1.1).1).1
        have hL1_P : L1 ∈ P := (mem_sdiff.mp (mem_filter.mp hL1_Lv).1).1
        have hL2_P : L2 ∈ P := (mem_sdiff.mp (mem_filter.mp hL2_Lv).1).1
        have ex1 : x1 = y1 := by
          obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp (hP.1.2 _ hL_P _ hL1_P h1.2.2.2.1)
          exact (mem_singleton.mp (hw0 ▸ mem_inter.mpr ⟨h1.2.1, hx1_N1⟩)).trans
            (mem_singleton.mp (hw0 ▸ mem_inter.mpr ⟨heq ▸ h2.2.1, hy1_N1⟩)).symm
        have ex2 : x2 = y2 := by
          obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp (hP.1.2 _ hL_P _ hL2_P h1.2.2.2.2)
          exact (mem_singleton.mp (hw0 ▸ mem_inter.mpr ⟨h1.2.2.1, hx2_N2⟩)).trans
            (mem_singleton.mp (hw0 ▸ mem_inter.mpr ⟨heq ▸ h2.2.2.1, hy2_N2⟩)).symm
        exact Prod.ext ex1 ex2)
    rw [Finset.card_product, Finset.card_erase_of_mem (mem_inter.mpr ⟨huL1, hu_nv⟩),
      Finset.card_erase_of_mem (mem_inter.mpr ⟨huL2, hu_nv⟩)] at hc
    exact hc
  -- Pick L1 ∈ U maximizing (L ∩ N(v)).card
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨L1, hL1_U, hL1_max⟩ := Finset.exists_max_image U (fun L =>
    (L ∩ G.neighborFinset v).card) hU_ne
  -- Every L ∈ U.erase L1 has ((L ∩ N(v)).card - 1)^2 ≤ 4 * q
  have hsmall : ∀ L ∈ U.erase L1,
      (((L ∩ G.neighborFinset v).card - 1 : ℕ) : ℚ) ^ 2 ≤ 4 * (q : ℚ) := by
    intro L hL
    have hL_U := Finset.mem_of_mem_erase hL
    have hne : L1 ≠ L := (Finset.ne_of_mem_erase hL).symm
    have hL_ge1 : 1 ≤ (L ∩ G.neighborFinset v).card := by
      have := (mem_filter.mp (mem_filter.mp hL_U).1).2; omega
    have hL1_ge : (L ∩ G.neighborFinset v).card ≤ (L1 ∩ G.neighborFinset v).card := hL1_max L hL_U
    have hprod := hprod_le L1 hL1_U L hL_U hne
    have hLv_Rc : Lv.card ≤ Rc.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hsq : ((L ∩ G.neighborFinset v).card - 1) ^ 2 ≤ Lv.card := by
      calc ((L ∩ G.neighborFinset v).card - 1) ^ 2
          = ((L ∩ G.neighborFinset v).card - 1) * ((L ∩ G.neighborFinset v).card - 1) := by ring
        _ ≤ ((L1 ∩ G.neighborFinset v).card - 1) * ((L ∩ G.neighborFinset v).card - 1) :=
            Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hL1_ge 1)
        _ ≤ Lv.card := hprod
    have hq_sq : (((L ∩ G.neighborFinset v).card - 1 : ℕ) : ℚ) ^ 2 ≤ (Rc.card : ℚ) := by
      exact_mod_cast (hsq.trans hLv_Rc)
    linarith
  let Kv := (U.erase L1).biUnion fun L => (L ∩ G.neighborFinset v).erase u
  refine ⟨L1, Kv, (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hL1_U).1).1).1,
    Finset.biUnion_subset.mpr fun L _ =>
      (Finset.erase_subset _ _).trans Finset.inter_subset_right,
    fun z hz => ?_, ?_⟩
  · have hz_nv := (mem_sdiff.mp hz).1
    have hznKv := (mem_sdiff.mp hz).2
    by_cases hzu : z = u
    · exact hzu ▸ (mem_filter.mp hL1_U).2
    · obtain ⟨L, ⟨hL_Lv, huL, hzL⟩, _⟩ := hnf.1 u hu_nv z hz_nv (Ne.symm hzu)
      have hL_U : L ∈ U := mem_filter.mpr ⟨hL_Lv, huL⟩
      by_cases hLL1 : L = L1
      · exact hLL1 ▸ hzL
      · exfalso; exact hznKv (mem_biUnion.mpr ⟨L, Finset.mem_erase.mpr ⟨hLL1, hL_U⟩,
          Finset.mem_erase.mpr ⟨hzu, mem_inter.mpr ⟨hzL, hz_nv⟩⟩⟩)
  · have hKv_sum : (Kv.card : ℚ) ≤
        ∑ L ∈ U.erase L1, (((L ∩ G.neighborFinset v).card - 1 : ℕ) : ℚ) := by
      have h1 : Kv.card ≤ ∑ L ∈ U.erase L1, ((L ∩ G.neighborFinset v).erase u).card :=
        Finset.card_biUnion_le
      have h2 : ∀ L ∈ U.erase L1,
          ((L ∩ G.neighborFinset v).erase u).card = (L ∩ G.neighborFinset v).card - 1 := by
        intro L hL
        have huL : u ∈ L := (mem_filter.mp (Finset.mem_of_mem_erase hL)).2
        exact Finset.card_erase_of_mem (mem_inter.mpr ⟨huL, hu_nv⟩)
      rw [Finset.sum_congr rfl h2] at h1
      exact_mod_cast h1
    have hcs := sq_sum_le_card_mul_sum_sq (s := U.erase L1)
      (f := fun L => (((L ∩ G.neighborFinset v).card - 1 : ℕ) : ℚ))
    have hsum_sq : ∑ L ∈ U.erase L1, (((L ∩ G.neighborFinset v).card - 1 : ℕ) : ℚ) ^ 2 ≤
        ((U.erase L1).card : ℚ) * (4 * (q : ℚ)) := by
      calc ∑ L ∈ U.erase L1, (((L ∩ G.neighborFinset v).card - 1 : ℕ) : ℚ) ^ 2
          ≤ ∑ _L ∈ U.erase L1, (4 * (q : ℚ)) := Finset.sum_le_sum hsmall
        _ = ((U.erase L1).card : ℚ) * (4 * (q : ℚ)) := by simp [mul_comm]
    have hUer_le : ((U.erase L1).card : ℚ) ≤ ε / (1 - ε) + 2 / δ + 2 := by
      have : (U.erase L1).card = U.card - 1 := Finset.card_erase_of_mem hL1_U
      have h1 : ((U.erase L1).card : ℚ) = (U.card : ℚ) - 1 := by
        rw [this, Nat.cast_sub (by omega : 1 ≤ U.card)]; simp
      linarith
    have hKv_sq : (Kv.card : ℚ) ^ 2 ≤
        (∑ L ∈ U.erase L1, (((L ∩ G.neighborFinset v).card - 1 : ℕ) : ℚ)) ^ 2 := by
      have : (0 : ℚ) ≤ (Kv.card : ℚ) := by positivity
      nlinarith
    have hq_nonneg : (0 : ℚ) ≤ (q : ℚ) := by positivity
    have hUer_nonneg : (0 : ℚ) ≤ ((U.erase L1).card : ℚ) := by positivity
    have h1 : (Kv.card : ℚ) ^ 2 ≤ ((U.erase L1).card : ℚ) ^ 2 * (4 * (q : ℚ)) := by
      nlinarith
    have h2 : ((U.erase L1).card : ℚ) ^ 2 ≤ (ε / (1 - ε) + 2 / δ + 2) ^ 2 := by
      nlinarith
    have h3 : 4 * (ε / (1 - ε) + 2 / δ + 2) ^ 2 ≤ 25 / δ ^ 2 := by
      have h0 : 0 ≤ 2 * (ε / (1 - ε) + 2 / δ + 2) := by positivity
      calc 4 * (ε / (1 - ε) + 2 / δ + 2) ^ 2
          = (2 * (ε / (1 - ε) + 2 / δ + 2)) ^ 2 := by ring
        _ ≤ (5 / δ) ^ 2 := by gcongr
        _ = 25 / δ ^ 2 := by ring
    calc (Kv.card : ℚ) ^ 2 ≤ ((U.erase L1).card : ℚ) ^ 2 * (4 * (q : ℚ)) := h1
      _ ≤ (ε / (1 - ε) + 2 / δ + 2) ^ 2 * (4 * (q : ℚ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (4 * (ε / (1 - ε) + 2 / δ + 2) ^ 2) * (q : ℚ) := by ring
      _ ≤ (25 / δ ^ 2) * (q : ℚ) := mul_le_mul_of_nonneg_right h3 hq_nonneg
      _ = 25 * (q : ℚ) / δ ^ 2 := by ring

private lemma hmy_claim_6_4_assoc {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq7 : 7 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hq_big : 2 + (2 / δ + 1) ^ 2 ≤ (1 - ε) * (q : ℚ))
    (h1e : (2 : ℚ) ≤ (1 - ε) * (q : ℚ))
    (hq_63_a : (1 + ε) * (q : ℚ) + 2 / δ + 1 < 4 * (q : ℚ))
    (hq_63_b : 2 * (ε / (1 - ε) + 2 / δ + 2) ≤ 5 / δ)
    (hq_assoc : 100 * (q : ℚ) / δ ^ 2 < ((1 - ε) * (q : ℚ) - 2) ^ 2 ∧
      2 < (1 - ε) * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (he : (EqNum q : ℚ) - ε * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ))
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    {P : Finset (Finset V)} (hP : IsProjPlane q P) (hRP : hmyR G q δ ⊆ P) :
    ∃ (L_fn K_fn : V → Finset V),
      (∀ v : V, IsNearFeasible G q δ P v (L_fn v) (K_fn v)) ∧
      (∀ v : V, IsFeasible G P v → K_fn v = ∅) ∧
      (∀ u v : V, ((K_fn u).card : ℚ) + ((K_fn v).card : ℚ) < (1 - ε) * (q : ℚ) - 2) ∧
      Function.Injective L_fn ∧
      (∀ v L Kv', IsNearFeasible G q δ P v L Kv' → L = L_fn v) := by
  have hq1 : 1 ≤ q := by omega
  have hq4 : 4 ≤ q := by omega
  have hbas := hmy_5_1_basic hq_even hq1 hV hε0 hε1 G hfree hmax he
  have hex_assoc : ∀ v : V, ∃ L Kv : Finset V, IsNearFeasible G q δ P v L Kv ∧
      (IsFeasible G P v → Kv = ∅) := by
    intro v
    by_cases hf : IsFeasible G P v
    · obtain ⟨L, hLP, hsub⟩ := hf
      exact ⟨L, ∅, ⟨hLP, Finset.empty_subset _, by simpa using hsub,
        by simp; positivity⟩, fun _ => rfl⟩
    · obtain ⟨L, Kv, hnf⟩ := hmy_claim_6_3 hq_even hq4 hV hε0 hε1 hδ0 hq_big h1e hq_63_a
        hq_63_b G hfree hmax he hfV hP hRP hf
      exact ⟨L, Kv, hnf, fun h => absurd h hf⟩
  choose L_fn K_fn h_nf h_feas_empty using hex_assoc
  have hK_sum_lt : ∀ u v : V,
    ((K_fn u).card : ℚ) + ((K_fn v).card : ℚ) < (1 - ε) * (q : ℚ) - 2 := by
    intro u v
    have hu := (h_nf u).2.2.2
    have hv := (h_nf v).2.2.2
    have hsum_sq : (((K_fn u).card : ℚ) + ((K_fn v).card : ℚ)) ^ 2 ≤
        2 * (((K_fn u).card : ℚ) ^ 2 + ((K_fn v).card : ℚ) ^ 2) := by
      nlinarith [sq_nonneg (((K_fn u).card : ℚ) - ((K_fn v).card : ℚ))]
    have h25 : 2 * (((K_fn u).card : ℚ) ^ 2 + ((K_fn v).card : ℚ) ^ 2) ≤
        100 * (q : ℚ) / δ ^ 2 := by
      have hring : 2 * (25 * (q : ℚ) / δ ^ 2 + 25 * (q : ℚ) / δ ^ 2) =
          100 * (q : ℚ) / δ ^ 2 := by ring
      linarith
    have hlt : (((K_fn u).card : ℚ) + ((K_fn v).card : ℚ)) ^ 2 < ((1 - ε) * (q : ℚ) - 2) ^ 2 := by
      linarith only [hsum_sq, h25, hq_assoc.1]
    have hpos : 0 < (1 - ε) * (q : ℚ) - 2 := by linarith [hq_assoc.2]
    by_contra hge; push Not at hge
    have hsq_ge : ((1 - ε) * (q : ℚ) - 2) ^ 2 ≤
        (((K_fn u).card : ℚ) + ((K_fn v).card : ℚ)) ^ 2 := by gcongr
    linarith only [hsq_ge, hlt]
  have hL_inj : Function.Injective L_fn := by
    intro u v heq
    by_contra huv
    have hNu : G.neighborFinset u \ K_fn u ⊆ L_fn u := (h_nf u).2.2.1
    have hNv : G.neighborFinset v \ K_fn v ⊆ L_fn u := heq ▸ (h_nf v).2.2.1
    have hinter_le1 : ((G.neighborFinset u \ K_fn u) ∩ (G.neighborFinset v \ K_fn v)).card ≤ 1 := by
      have hsub : (G.neighborFinset u \ K_fn u) ∩ (G.neighborFinset v \ K_fn v) ⊆
          G.neighborFinset u ∩ G.neighborFinset v := fun z hz =>
        mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hz).1).1,
          (mem_sdiff.mp (mem_inter.mp hz).2).1⟩
      exact (Finset.card_le_card hsub).trans (hfree u v huv)
    have hu_card := Finset.card_union_add_card_inter
      (G.neighborFinset u \ K_fn u) (G.neighborFinset v \ K_fn v)
    have hLu_card : ((G.neighborFinset u \ K_fn u) ∪ (G.neighborFinset v \ K_fn v)).card ≤
        (L_fn u).card := Finset.card_le_card (Finset.union_subset hNu hNv)
    rw [hP.1.1 (L_fn u) (h_nf u).1] at hLu_card
    have hsd_u : (G.neighborFinset u).card ≤ (G.neighborFinset u \ K_fn u).card + (K_fn u).card :=
      Finset.card_le_card_sdiff_add_card
    have hsd_v : (G.neighborFinset v).card ≤ (G.neighborFinset v \ K_fn v).card + (K_fn v).card :=
      Finset.card_le_card_sdiff_add_card
    rw [card_neighborFinset_eq_degree] at hsd_u hsd_v
    have hsum_q : (G.degree u : ℚ) + (G.degree v : ℚ) -
        ((K_fn u).card : ℚ) - ((K_fn v).card : ℚ) ≤ (q : ℚ) + 2 := by
      have : G.degree u + G.degree v ≤ q + 2 + (K_fn u).card + (K_fn v).card := by omega
      have h1 : ((G.degree u + G.degree v : ℕ) : ℚ) ≤
          ((q + 2 + (K_fn u).card + (K_fn v).card : ℕ) : ℚ) := by exact_mod_cast this
      push_cast at h1; linarith
    have hpair := hmy_deg_pair_ge hq_even hq1 hV hε0 hε1 G hfree hmax hfV huv
    linarith [hK_sum_lt u v]
  have hL_uniq : ∀ v L Kv', IsNearFeasible G q δ P v L Kv' → L = L_fn v := by
    intro v L Kv' hnf'
    by_contra hne
    have hinter_le1 : ((G.neighborFinset v \ Kv') ∩ (G.neighborFinset v \ K_fn v)).card ≤ 1 := by
      have hsub : (G.neighborFinset v \ Kv') ∩ (G.neighborFinset v \ K_fn v) ⊆ L ∩ L_fn v :=
        fun z hz => mem_inter.mpr ⟨hnf'.2.2.1 (mem_inter.mp hz).1,
          (h_nf v).2.2.1 (mem_inter.mp hz).2⟩
      exact (Finset.card_le_card hsub).trans ((hP.1.2 L hnf'.1 (L_fn v) (h_nf v).1 hne).le)
    have hsub_u : G.neighborFinset v \ (Kv' ∪ K_fn v) ⊆
        (G.neighborFinset v \ Kv') ∩ (G.neighborFinset v \ K_fn v) := by
      intro z hz; exact mem_inter.mpr
        ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1, fun h => (mem_sdiff.mp hz).2 (mem_union_left _ h)⟩,
         mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1, fun h => (mem_sdiff.mp hz).2 (mem_union_right _ h)⟩⟩
    have hsd : (G.neighborFinset v).card ≤
        (G.neighborFinset v \ (Kv' ∪ K_fn v)).card + (Kv' ∪ K_fn v).card :=
      Finset.card_le_card_sdiff_add_card
    have hc_u := Finset.card_union_le Kv' (K_fn v)
    rw [card_neighborFinset_eq_degree] at hsd
    have hle1 : G.degree v ≤ 1 + Kv'.card + (K_fn v).card := by
      have := (Finset.card_le_card hsub_u).trans hinter_le1; omega
    have hsum_sq : ((Kv'.card : ℚ) + ((K_fn v).card : ℚ)) ^ 2 ≤
        2 * ((Kv'.card : ℚ) ^ 2 + ((K_fn v).card : ℚ) ^ 2) := by
      have h0 : 0 ≤ ((Kv'.card : ℚ) - ((K_fn v).card : ℚ)) ^ 2 := sq_nonneg _
      have hring : 2 * ((Kv'.card : ℚ) ^ 2 + ((K_fn v).card : ℚ) ^ 2) -
          ((Kv'.card : ℚ) + ((K_fn v).card : ℚ)) ^ 2 =
          ((Kv'.card : ℚ) - ((K_fn v).card : ℚ)) ^ 2 := by ring
      linarith only [h0, hring]
    have hlt : ((Kv'.card : ℚ) + ((K_fn v).card : ℚ)) ^ 2 < ((1 - ε) * (q : ℚ) - 2) ^ 2 := by
      have h1 := hnf'.2.2.2
      have h2 := (h_nf v).2.2.2
      have hring : 2 * (25 * (q : ℚ) / δ ^ 2 + 25 * (q : ℚ) / δ ^ 2) =
          100 * (q : ℚ) / δ ^ 2 := by ring
      linarith only [h1, h2, hsum_sq, hq_assoc.1, hring]
    have hpos : 0 < (1 - ε) * (q : ℚ) - 2 := by linarith only [hq_assoc.2]
    have hsum_lt : (Kv'.card : ℚ) + ((K_fn v).card : ℚ) < (1 - ε) * (q : ℚ) - 2 := by
      by_contra hge; push Not at hge
      have hsq_ge : ((1 - ε) * (q : ℚ) - 2) ^ 2 ≤
          ((Kv'.card : ℚ) + ((K_fn v).card : ℚ)) ^ 2 := by
        have hle : (1 - ε) * (q : ℚ) - 2 ≤ (Kv'.card : ℚ) + ((K_fn v).card : ℚ) := by
          linarith only [hge]
        gcongr
      linarith only [hsq_ge, hlt]
    have hdeg_v := hbas.2.2.2.2.2.2.1 v
    have hq_le : (G.degree v : ℚ) ≤ 1 + (Kv'.card : ℚ) + ((K_fn v).card : ℚ) := by
      exact_mod_cast hle1
    linarith only [hq_le, hsum_lt, hdeg_v]
  exact ⟨L_fn, K_fn, h_nf, h_feas_empty, hK_sum_lt, hL_inj, hL_uniq⟩

/-- HMY Claim 6.4 & Theorem 3.2 conclusion: given `ε, δ, q` satisfying the large-`q`
hypotheses and a `P`-embedding of `hmyR G q δ`, there exists a polarity graph `Pol` on `V`
with `G ≤ Pol.graph`. -/
lemma hmy_claim_6_4 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq7 : 7 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (h1e4d : 0 < 1 - ε - 4 * δ)
    (hq_big : 2 + (2 / δ + 1) ^ 2 ≤ (1 - ε) * (q : ℚ))
    (h1e : (2 : ℚ) ≤ (1 - ε) * (q : ℚ))
    (hq_62 : (1 + ε) * (q : ℚ) + 2 / δ + 3 < (1 + ε + 4 * δ) * (q : ℚ) + 12 / δ - 2)
    (hq_63_a : (1 + ε) * (q : ℚ) + 2 / δ + 1 < 4 * (q : ℚ))
    (hq_63_b : 2 * (ε / (1 - ε) + 2 / δ + 2) ≤ 5 / δ)
    (hq_assoc : 100 * (q : ℚ) / δ ^ 2 < ((1 - ε) * (q : ℚ) - 2) ^ 2 ∧
      2 < (1 - ε) * (q : ℚ))
    (hq_U3_den : (1 - ε - 4 * δ) * (q : ℚ) / 4 ≤ (1 - ε - 4 * δ) * (q : ℚ) / 2 - 6 / δ)
    (C_star : ℕ) (hC_star : 2 / δ + ((q : ℚ) + ε * (q : ℚ) + 1) /
      ((1 - ε - 4 * δ) * (q : ℚ) / 4) ≤ (C_star : ℚ))
    (hq_K : (C_star : ℚ) ^ 2 * (25 * (q : ℚ) / δ ^ 2) <
      ((1 - ε) * (q : ℚ) - 2 / δ - 4) ^ 2 ∧
      4 ≤ (1 - ε) * (q : ℚ) - 2 / δ)
    (hq_E0 : 25 * (q : ℚ) / δ ^ 2 < ((1 - ε / 2) * (q : ℚ) - 1 - (C_star : ℚ) ^ 2) ^ 2 ∧
      1 + (C_star : ℚ) ^ 2 ≤ (1 - ε / 2) * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (he : (EqNum q : ℚ) - ε * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ))
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    {P : Finset (Finset V)} (hP : IsProjPlane q P) (hRP : hmyR G q δ ⊆ P) :
    ∃ (Pol : PolarityGraph q V), G ≤ Pol.graph := by
  have hq1 : 1 ≤ q := by omega
  have hq4 : 4 ≤ q := by omega
  have hbas := hmy_5_1_basic hq_even hq1 hV hε0 hε1 G hfree hmax he
  have h51 := hmy_claim_5_1 hq_even hq1 hV hε0 hε1 hδ0 hq_big G hfree hmax he
  have h62 := hmy_claim_6_2 hq_even hq4 hV hε0 hε1 hδ0 hq_big h1e hq_62 G hfree hmax he hfV hP hRP
  obtain ⟨L_fn, K_fn, h_nf, h_feas_empty, hK_sum_lt, hL_inj, hL_uniq⟩ :=
    hmy_claim_6_4_assoc hq_even hq7 hV hε0 hε1 hδ0 hq_big h1e hq_63_a hq_63_b hq_assoc
      G hfree hmax he hfV hP hRP
  -- Partition V into U1, U2, U3
  let P_U1 : V → Prop := fun v => IsFeasible G P v
  let _ : DecidablePred P_U1 := Classical.decPred P_U1
  let U1 := Finset.univ.filter P_U1
  let P_U2 : V → Prop := fun v => ¬ IsFeasible G P v ∧ v ∉ hmyB G q δ ∧
    (1 + ε + 4 * δ) * (q : ℚ) / 2 + 6 / δ + 1 ≤ (G.degree v : ℚ)
  let _ : DecidablePred P_U2 := Classical.decPred P_U2
  let U2 := Finset.univ.filter P_U2
  let U3 := Finset.univ \ (U1 ∪ U2)
  obtain ⟨w, hw_U2⟩ := h62
  have hU2_L : ∀ v ∈ U2, G.neighborFinset v \ {w} ⊆ L_fn v := by
    intro v hv
    have hv_props := (mem_filter.mp hv).2
    obtain ⟨L, hLP, hsub⟩ := hw_U2 v hv_props.1 hv_props.2.1 hv_props.2.2
    have hnf' : IsNearFeasible G q δ P v L (if w ∈ G.neighborFinset v then {w} else ∅) := by
      split_ifs with hw_nv
      · refine ⟨hLP, Finset.singleton_subset_iff.mpr hw_nv, hsub, ?_⟩
        rw [Finset.card_singleton]; norm_num
        have hq1_q : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq1
        have hδ_lt1 : δ < 1 := by linarith only [hε0, h1e4d]
        have hδ2_le : δ ^ 2 ≤ 1 := by
          have h1 : δ * δ ≤ 1 * 1 := mul_le_mul hδ_lt1.le hδ_lt1.le hδ0.le zero_le_one
          linarith only [h1, show δ ^ 2 = δ * δ by ring]
        have h1d : (1 : ℚ) ≤ 1 / δ ^ 2 :=
            (le_div_iff₀ (by positivity)).mpr (by linarith only [hδ2_le])
        have h25q : (1 : ℚ) ≤ 25 * (q : ℚ) := by linarith only [hq1_q]
        have hmul := mul_le_mul h25q h1d zero_le_one (by positivity)
        linarith only [hmul, show 25 * (q : ℚ) * (1 / δ ^ 2) = 25 * (q : ℚ) / δ ^ 2 by ring]
      · refine ⟨hLP, Finset.empty_subset _, fun z hz => hsub (mem_sdiff.mpr
          ⟨(mem_sdiff.mp hz).1, fun h => hw_nv (mem_singleton.mp h ▸ (mem_sdiff.mp hz).1)⟩),
          by simp; positivity⟩
    have hL_eq : L = L_fn v := hL_uniq v L _ hnf'
    rw [← hL_eq]; exact hsub
  -- Bound |U3| ≤ C_star
  have hU3_le : U3.card ≤ C_star := by
    let U3B := U3 ∩ hmyB G q δ
    let U3_rest := U3 \ hmyB G q δ
    have hU3_rest_def : ∀ v ∈ U3_rest,
        (1 - ε - 4 * δ) * (q : ℚ) / 4 ≤ (hmyDef G q v : ℚ) := by
      intro v hv
      have hv_U3 := (mem_sdiff.mp hv).1
      have hv_nB := (mem_sdiff.mp hv).2
      have hv_nU1 : ¬ IsFeasible G P v := fun h =>
        (mem_sdiff.mp hv_U3).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
      have hv_nU2 : v ∉ U2 := fun h => (mem_sdiff.mp hv_U3).2 (mem_union_right _ h)
      have hv_deg_lt : (G.degree v : ℚ) < (1 + ε + 4 * δ) * (q : ℚ) / 2 + 6 / δ + 1 := by
        by_contra hge; push Not at hge
        exact hv_nU2 (mem_filter.mpr ⟨mem_univ _, hv_nU1, hv_nB, hge⟩)
      have hdv := hmyDef_add_deg G q v (hmax v)
      have hdv_q : (hmyDef G q v : ℚ) + (G.degree v : ℚ) = (q : ℚ) + 1 := by exact_mod_cast hdv
      linarith
    have hU3_rest_le : (U3_rest.card : ℚ) * ((1 - ε - 4 * δ) * (q : ℚ) / 4) ≤
        (q : ℚ) + ε * (q : ℚ) + 1 := by
      have h1 : (U3_rest.card : ℚ) * ((1 - ε - 4 * δ) * (q : ℚ) / 4) =
          ∑ _v ∈ U3_rest, ((1 - ε - 4 * δ) * (q : ℚ) / 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ _v ∈ U3_rest, ((1 - ε - 4 * δ) * (q : ℚ) / 4) ≤
          ∑ v ∈ U3_rest, (hmyDef G q v : ℚ) := Finset.sum_le_sum hU3_rest_def
      have h3 : (∑ v ∈ U3_rest, (hmyDef G q v : ℚ)) ≤ (∑ v : V, (hmyDef G q v : ℚ)) := by
        exact_mod_cast Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      linarith only [h1, h2, h3, hfV]
    have hden_pos : 0 < (1 - ε - 4 * δ) * (q : ℚ) / 4 := by
      have : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
      positivity
    have hU3_rest_q : (U3_rest.card : ℚ) ≤
        ((q : ℚ) + ε * (q : ℚ) + 1) / ((1 - ε - 4 * δ) * (q : ℚ) / 4) :=
      (le_div_iff₀ hden_pos).mpr hU3_rest_le
    have hU3B_le : (U3B.card : ℚ) ≤ 2 / δ := by
      have h1 : (U3B.card : ℚ) ≤ ((hmyB G q δ).card : ℚ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      linarith [h51.1]
    have hpart : U3.card ≤ U3B.card + U3_rest.card := by
      have hsub : U3 ⊆ U3B ∪ U3_rest := fun v hv => by
        by_cases hb : v ∈ hmyB G q δ
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, hb⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hv, hb⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hq_U3 : (U3.card : ℚ) ≤ (C_star : ℚ) := by
      have : (U3.card : ℚ) ≤ (U3B.card : ℚ) + (U3_rest.card : ℚ) := by exact_mod_cast hpart
      linarith
    exact_mod_cast hq_U3
  -- Prove L_fn is symmetric on hmyA G q δ \ K, where K = U3.biUnion K_fn
  let K := U3.biUnion K_fn
  have hK_lt4 : (K.card : ℚ) < (1 - ε) * (q : ℚ) - 2 / δ - 4 := by
    have hK_sum : (K.card : ℚ) ≤ ∑ v ∈ U3, ((K_fn v).card : ℚ) := by
      exact_mod_cast (Finset.card_biUnion_le : K.card ≤ ∑ v ∈ U3, (K_fn v).card)
    have hcs := sq_sum_le_card_mul_sum_sq (s := U3) (f := fun v => ((K_fn v).card : ℚ))
    have hsum_sq : ∑ v ∈ U3, ((K_fn v).card : ℚ) ^ 2 ≤
        (U3.card : ℚ) * (25 * (q : ℚ) / δ ^ 2) := by
      calc ∑ v ∈ U3, ((K_fn v).card : ℚ) ^ 2
          ≤ ∑ _v ∈ U3, (25 * (q : ℚ) / δ ^ 2) := Finset.sum_le_sum fun v _ => (h_nf v).2.2.2
        _ = (U3.card : ℚ) * (25 * (q : ℚ) / δ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hU3_q : (U3.card : ℚ) ≤ (C_star : ℚ) := by exact_mod_cast hU3_le
    have hK_sq : (K.card : ℚ) ^ 2 < ((1 - ε) * (q : ℚ) - 2 / δ - 4) ^ 2 := by
      have h1 : (K.card : ℚ) ^ 2 ≤ (∑ v ∈ U3, ((K_fn v).card : ℚ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hK_sum 2
      have h2 : (∑ v ∈ U3, ((K_fn v).card : ℚ)) ^ 2 ≤
          (U3.card : ℚ) ^ 2 * (25 * (q : ℚ) / δ ^ 2) := by
        have hmul1 : (U3.card : ℚ) * ∑ v ∈ U3, ((K_fn v).card : ℚ) ^ 2 ≤
            (U3.card : ℚ) * ((U3.card : ℚ) * (25 * (q : ℚ) / δ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_sq (by positivity)
        linarith only [hcs, hmul1,
          show (U3.card : ℚ) * ((U3.card : ℚ) * (25 * (q : ℚ) / δ ^ 2)) =
            (U3.card : ℚ) ^ 2 * (25 * (q : ℚ) / δ ^ 2) by ring]
      have h3 : (U3.card : ℚ) ^ 2 ≤ (C_star : ℚ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hU3_q 2
      have h4 : (U3.card : ℚ) ^ 2 * (25 * (q : ℚ) / δ ^ 2) ≤
          (C_star : ℚ) ^ 2 * (25 * (q : ℚ) / δ ^ 2) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      linarith only [h1, h2, h4, hq_K.1]
    have hpos : 0 ≤ (1 - ε) * (q : ℚ) - 2 / δ - 4 := by linarith only [hq_K.2]
    by_contra hge; push Not at hge
    have hsq_ge : ((1 - ε) * (q : ℚ) - 2 / δ - 4) ^ 2 ≤ (K.card : ℚ) ^ 2 :=
      pow_le_pow_left₀ hpos (by linarith only [hge]) 2
    linarith only [hsq_ge, hK_sq]
  let K_all := insert w K
  have hK_all_lt : (K_all.card : ℚ) < (1 - ε) * (q : ℚ) - 2 / δ - 3 := by
    have hc : K_all.card ≤ K.card + 1 := Finset.card_insert_le w K
    have hq_c : (K_all.card : ℚ) ≤ (K.card : ℚ) + 1 := by exact_mod_cast hc
    linarith only [hq_c, hK_lt4]
  have hAK_all_card : q ^ 2 - q + 3 ≤ (hmyA G q δ \ K_all).card := by
    have hsd : (hmyA G q δ).card ≤ (hmyA G q δ \ K_all).card + K_all.card :=
      Finset.card_le_card_sdiff_add_card
    have hq_AK : ((hmyA G q δ).card : ℚ) - (K_all.card : ℚ) ≤
        ((hmyA G q δ \ K_all).card : ℚ) := by
      by_cases hle : K_all.card ≤ (hmyA G q δ).card
      · exact_mod_cast (by omega : (hmyA G q δ).card - K_all.card ≤ (hmyA G q δ \ K_all).card)
      · push Not at hle
        have hle_q : ((hmyA G q δ).card : ℚ) < (K_all.card : ℚ) := by exact_mod_cast hle
        linarith only [hle_q, show (0 : ℚ) ≤ ((hmyA G q δ \ K_all).card : ℚ) by positivity]
    have hlt : (q : ℚ) ^ 2 - (q : ℚ) + 3 ≤ ((hmyA G q δ \ K_all).card : ℚ) := by
      linarith only [hq_AK, hK_all_lt, h51.2]
    have hq2_ge : q ≤ q ^ 2 := by nlinarith only [show 1 ≤ q by omega]
    have h1 : ((q ^ 2 - q + 3 : ℕ) : ℚ) ≤ ((hmyA G q δ \ K_all).card : ℚ) := by
      rw [Nat.cast_add, Nat.cast_sub hq2_ge]; push_cast; linarith only [hlt]
    exact_mod_cast h1
  have hP_img : Finset.univ.image L_fn = P := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro L hL; obtain ⟨v, _, rfl⟩ := mem_image.mp hL; exact (h_nf v).1
    · rw [Finset.card_image_of_injective _ hL_inj, Finset.card_univ, hV, hP.2.1]
  have hsym_AK : ∀ u ∈ hmyA G q δ \ K_all, ∀ v : V, u ∈ L_fn v ↔ v ∈ L_fn u := by
    intro u hu
    have hu_A := (mem_sdiff.mp hu).1
    have hu_nK := (mem_sdiff.mp hu).2
    have hLu_eq : L_fn u = G.neighborFinset u := by
      have hfe : IsFeasible G P u :=
        ⟨G.neighborFinset u, hRP (mem_image.mpr ⟨u, hu_A, rfl⟩), Subset.rfl⟩
      exact (hL_uniq u (G.neighborFinset u) ∅ ⟨hRP (mem_image.mpr ⟨u, hu_A, rfl⟩),
        Finset.empty_subset _, by simp, by simp; positivity⟩).symm
    have hrev_sub : L_fn u ⊆ Finset.univ.filter fun v : V => u ∈ L_fn v := by
      intro v hv
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hLu_eq] at hv
      have hu_nv : u ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _
        _ _).mp hv).symm
      by_cases hv1 : v ∈ U1
      · obtain ⟨L, hLP, hsub⟩ := (mem_filter.mp hv1).2
        have hLeq := hL_uniq v L ∅ ⟨hLP, Finset.empty_subset _, by simpa using hsub,
          by simp; positivity⟩
        exact hLeq ▸ hsub hu_nv
      · by_cases hv2 : v ∈ U2
        · have hu_nw : u ≠ w := fun h => hu_nK (h ▸ mem_insert_self _ _)
          exact hU2_L v hv2 (mem_sdiff.mpr ⟨hu_nv, fun h => hu_nw (mem_singleton.mp h)⟩)
        · have hv3 : v ∈ U3 := mem_sdiff.mpr ⟨mem_univ _, fun h => by
            rcases mem_union.mp h with h1 | h2; exact hv1 h1; exact hv2 h2⟩
          have hu_nKv : u ∉ K_fn v := fun h =>
            hu_nK (mem_insert_of_mem (mem_biUnion.mpr ⟨v, hv3, h⟩))
          exact (h_nf v).2.2.1 (mem_sdiff.mpr ⟨hu_nv, hu_nKv⟩)
    have hfilt_card : (Finset.univ.filter fun v : V => u ∈ L_fn v).card = q + 1 := by
      have himg : (Finset.univ.filter fun v : V => u ∈ L_fn v).image L_fn =
          P.filter fun L => u ∈ L := by
        ext L; simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨v, huv, rfl⟩; exact ⟨(h_nf v).1, huv⟩
        · rintro ⟨hLP, huL⟩
          have : L ∈ Finset.univ.image L_fn := hP_img ▸ hLP
          obtain ⟨v, _, rfl⟩ := mem_image.mp this
          exact ⟨v, huL, rfl⟩
      rw [← Finset.card_image_of_injective _ hL_inj, himg]
      exact hP.2.2.1 u
    have heq_set : L_fn u = Finset.univ.filter fun v : V => u ∈ L_fn v :=
      Finset.eq_of_subset_of_card_le hrev_sub (by rw [hfilt_card, hP.1.1 (L_fn u) (h_nf u).1])
    intro v; constructor
    · intro huv; rw [heq_set]; exact mem_filter.mpr ⟨mem_univ _, huv⟩
    · intro hvu; rw [heq_set] at hvu; exact (mem_filter.mp hvu).2
  have hsym_all : ∀ x y : V, x ∈ L_fn y ↔ y ∈ L_fn x :=
    hmy_lemma_2_4 hq7 hV hP L_fn (fun v => (h_nf v).1) hL_inj (hmyA G q δ \ K_all)
      hAK_all_card hsym_AK
  let Pol : PolarityGraph q V :=
    { card_V := hV
      line := L_fn
      line_card := fun v => hP.1.1 (L_fn v) (h_nf v).1
      symm := fun u v => hsym_all v u
      inter_card := fun u v huv =>
        hP.1.2 (L_fn u) (h_nf u).1 (L_fn v) (h_nf v).1 (fun h => huv (hL_inj h)) }
  refine ⟨Pol, ?_⟩
  -- Show G ≤ Pol.graph by bounding |E0| = |G.edgeFinset \ Pol.graph.edgeFinset|
  by_contra hnot
  have hex_e : ∃ u v : V, G.Adj u v ∧ ¬ Pol.graph.Adj u v := by
    by_contra hno; push Not at hno
    exact hnot (fun u v huv => hno u v huv)
  obtain ⟨u0, v0, hu0v0_G, hu0v0_nP⟩ := hex_e
  have hu0v0_ne : u0 ≠ v0 := G.ne_of_adj hu0v0_G
  let E0 := G.edgeFinset \ Pol.graph.edgeFinset
  have hE0_bound : (E0.card : ℚ) ≤ ((K_fn w).card : ℚ) + (U3.card : ℚ) ^ 2 := by
    let Ew := (K_fn w).image (fun x => s(w, x))
    let E3 := (U3 ×ˢ U3).image (fun p => s(p.1, p.2))
    have hsub : E0 ⊆ Ew ∪ E3 := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy_G : G.Adj x y := G.mem_edgeFinset.mp (mem_sdiff.mp he).1
        have hxy_nP : ¬ Pol.graph.Adj x y := fun h =>
          (mem_sdiff.mp he).2 (Pol.graph.mem_edgeFinset.mpr h)
        have hxy_ne : x ≠ y := G.ne_of_adj hxy_G
        have hx_nL : y ∉ L_fn x := fun h => hxy_nP ⟨hxy_ne, h⟩
        have hy_nL : x ∉ L_fn y := fun h => hxy_nP ⟨hxy_ne, (Pol.symm x y).mpr h⟩
        have hx_nU1 : x ∉ U1 := fun h => by
          obtain ⟨L, hLP, hsub⟩ := (mem_filter.mp h).2
          have hLeq := hL_uniq x L ∅ ⟨hLP, Finset.empty_subset _, by simpa using hsub,
            by simp; positivity⟩
          exact hx_nL (hLeq ▸ hsub ((mem_neighborFinset _ _ _).mpr hxy_G))
        have hy_nU1 : y ∉ U1 := fun h => by
          obtain ⟨L, hLP, hsub⟩ := (mem_filter.mp h).2
          have hLeq := hL_uniq y L ∅ ⟨hLP, Finset.empty_subset _, by simpa using hsub,
            by simp; positivity⟩
          exact hy_nL (hLeq ▸ hsub ((mem_neighborFinset _ _ _).mpr hxy_G.symm))
        by_cases hxw : x = w
        · refine mem_union_left _ (mem_image.mpr ⟨y, ?_, by rw [hxw]⟩)
          by_contra hynK
          exact hx_nL (hxw ▸ (h_nf w).2.2.1 (mem_sdiff.mpr
            ⟨(mem_neighborFinset _ _ _).mpr (hxw ▸ hxy_G), hynK⟩))
        · by_cases hyw : y = w
          · refine mem_union_left _ (mem_image.mpr ⟨x, ?_, by rw [hyw, Sym2.eq_swap]⟩)
            by_contra hxnK
            exact hy_nL (hyw ▸ (h_nf w).2.2.1 (mem_sdiff.mpr
              ⟨(mem_neighborFinset _ _ _).mpr (hyw ▸ hxy_G.symm), hxnK⟩))
          · have hx_nU2 : x ∉ U2 := fun h =>
              hx_nL (hU2_L x h (mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr hxy_G,
                fun hm => hyw (mem_singleton.mp hm)⟩))
            have hy_nU2 : y ∉ U2 := fun h =>
              hy_nL (hU2_L y h (mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr hxy_G.symm,
                fun hm => hxw (mem_singleton.mp hm)⟩))
            have hx3 : x ∈ U3 := mem_sdiff.mpr ⟨mem_univ _, fun h => by
              rcases mem_union.mp h with h1 | h2; exact hx_nU1 h1; exact hx_nU2 h2⟩
            have hy3 : y ∈ U3 := mem_sdiff.mpr ⟨mem_univ _, fun h => by
              rcases mem_union.mp h with h1 | h2; exact hy_nU1 h1; exact hy_nU2 h2⟩
            exact mem_union_right _ (mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx3, hy3⟩, rfl⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc1 : Ew.card ≤ (K_fn w).card := Finset.card_image_le
    have hc2 : E3.card ≤ U3.card ^ 2 := by
      calc E3.card ≤ (U3 ×ˢ U3).card := Finset.card_image_le
        _ = U3.card ^ 2 := by rw [Finset.card_product]; ring
    have hnat : E0.card ≤ (K_fn w).card + U3.card ^ 2 := by omega
    exact_mod_cast hnat
  let H := G ⊓ addEdge Pol.graph u0 v0
  have hH_free : C4Free H := fun x y hxy => by
    have hsub : H.neighborFinset x ∩ H.neighborFinset y ⊆
        G.neighborFinset x ∩ G.neighborFinset y := by
      intro z hz; simp only [mem_inter, mem_neighborFinset] at hz ⊢
      exact ⟨hz.1.1, hz.2.1⟩
    exact (Finset.card_le_card hsub).trans (hfree x y hxy)
  have hH_sub : H ≤ addEdge Pol.graph u0 v0 := inf_le_right
  have hH_adj : H.Adj u0 v0 := ⟨hu0v0_G, Or.inr ⟨by simp, hu0v0_ne⟩⟩
  have hmiss := Pol.lemma_2_8_missing_edges hu0v0_ne hu0v0_nP H hH_free hH_sub hH_adj
  have hmiss' : q - 1 ≤ (Pol.graph.edgeFinset \ G.edgeFinset).card := by
    refine hmiss.trans (Finset.card_le_card fun e he => ?_)
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_sdiff, mem_edgeFinset] at he ⊢
      exact ⟨he.1, fun hG => he.2 ⟨hG, Or.inl he.1⟩⟩
  have hPol_le : Pol.graph.edgeFinset.card ≤ EqNum q := Pol.card_edges_le hq_even
  have hsd1 := Finset.card_sdiff_add_card_inter Pol.graph.edgeFinset G.edgeFinset
  have hsd2 := Finset.card_sdiff_add_card_inter G.edgeFinset Pol.graph.edgeFinset
  have hE0_def : E0 = G.edgeFinset \ Pol.graph.edgeFinset := rfl
  rw [Finset.inter_comm] at hsd2
  rw [← hE0_def] at hsd2
  have hPG_le : (Pol.graph.edgeFinset \ G.edgeFinset).card + G.edgeFinset.card ≤
      EqNum q + E0.card := by omega
  have hq_miss : (q : ℚ) - 1 ≤ (EqNum q : ℚ) - (G.edgeFinset.card : ℚ) + (E0.card : ℚ) := by
    have h1 : q - 1 ≤ (Pol.graph.edgeFinset \ G.edgeFinset).card := hmiss'
    have h2 : ((q - 1 : ℕ) : ℚ) + (G.edgeFinset.card : ℚ) ≤
        (EqNum q : ℚ) + (E0.card : ℚ) := by
      exact_mod_cast (by omega : (q - 1) + G.edgeFinset.card ≤ EqNum q + E0.card)
    rw [Nat.cast_sub (by omega : 1 ≤ q)] at h2; push_cast at h2; linarith only [h2]
  have hKw_lt : ((K_fn w).card : ℚ) < (1 - ε / 2) * (q : ℚ) - 1 - (C_star : ℚ) ^ 2 := by
    have h1 := (h_nf w).2.2.2
    have hlt : ((K_fn w).card : ℚ) ^ 2 < ((1 - ε / 2) * (q : ℚ) - 1 - (C_star : ℚ) ^ 2) ^ 2 := by
      linarith only [h1, hq_E0.1]
    have hpos : 0 ≤ (1 - ε / 2) * (q : ℚ) - 1 - (C_star : ℚ) ^ 2 := by linarith only [hq_E0.2]
    by_contra hge; push Not at hge
    have hsq_ge : ((1 - ε / 2) * (q : ℚ) - 1 - (C_star : ℚ) ^ 2) ^ 2 ≤
        ((K_fn w).card : ℚ) ^ 2 :=
      pow_le_pow_left₀ hpos (by linarith only [hge]) 2
    linarith only [hsq_ge, hlt]
  have hU3_q : (U3.card : ℚ) ≤ (C_star : ℚ) := by exact_mod_cast hU3_le
  have hU3_sq : (U3.card : ℚ) ^ 2 ≤ (C_star : ℚ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hU3_q 2
  linarith only [hq_miss, he, hE0_bound, hKw_lt, hU3_sq]

private lemma hmy_thm_3_2_b2 {ε δ B2 : ℚ} {q : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hq1 : 1 ≤ q)
    (hδ_def : δ = (1 - ε) ^ 2 / 64) (hδ0 : 0 < δ) (hδ_lt : δ < (1 - ε) / 64)
    (hq_82 : 82 + 6 / δ < (1 - ε) * (q : ℚ) / 4)
    (hB2_def : B2 = (320 * (1 + ε) / (1 - ε) + 2 / δ) / ((1 - ε) / 4) +
      (5 + 1 / δ) / (4 * δ) + (2 / δ + 1) / (3 - ε))
    (hq_B2 : B2 < (q : ℚ)) :
    (4 * δ * (q : ℚ) / ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ)) +
      80 / ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ))) * ((q : ℚ) + ε * (q : ℚ) + 1) + 2 / δ ≤
      (1 - ε) * (q : ℚ) / 2 + 1 ∧
    ((1 + ε) * (q : ℚ) + 2 / δ + 3 < (1 + ε + 4 * δ) * (q : ℚ) + 12 / δ - 2) ∧
    ((1 + ε) * (q : ℚ) + 2 / δ + 1 < 4 * (q : ℚ)) ∧
    (2 * (ε / (1 - ε) + 2 / δ + 2) ≤ 5 / δ) := by
  have h1e_pos : 0 < 1 - ε := by linarith only [hε1]
  have hq_2d : 2 / δ ≤ (1 - ε) * (q : ℚ) / 4 := by
    have hpos : 0 < 82 + 4 / δ := by positivity
    linarith only [hq_82, hpos, show 82 + 6 / δ = 2 / δ + (82 + 4 / δ) by ring]
  have hδ_small : (4 * δ * (q : ℚ) / ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ)) +
      80 / ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ))) * ((q : ℚ) + ε * (q : ℚ) + 1) + 2 / δ ≤
      (1 - ε) * (q : ℚ) / 2 + 1 := by
    have hden_ge : (1 - ε) * (q : ℚ) / 2 ≤ (1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ) := by
      have h57 : (1 - ε - 7 * δ) * (q : ℚ) ≥ 57 / 64 * ((1 - ε) * (q : ℚ)) := by
        have : 57 / 64 * (1 - ε) ≤ 1 - ε - 7 * δ := by linarith only [hδ_lt]
        nlinarith only [this, show (0 : ℚ) ≤ q by positivity]
      have hrem : 1 + 6 / δ < 25 / 64 * (4 * (82 + 6 / δ)) := by
        have hp : 0 < 2034 / 16 + 54 / 16 / δ := by positivity
        linarith only [hp, show (25 : ℚ) / 64 * (4 * (82 + 6 / δ)) - (1 + 6 / δ) =
          2034 / 16 + 54 / 16 / δ by ring]
      linarith only [h57, hq_82, hrem,
        show 57 / 64 * ((1 - ε) * (q : ℚ)) = (1 - ε) * (q : ℚ) / 2 +
          25 / 64 * ((1 - ε) * (q : ℚ)) by ring,
        show 25 / 64 * ((1 - ε) * (q : ℚ)) = 25 / 64 * (4 * ((1 - ε) * (q : ℚ) / 4)) by ring]
    have hden_ge2 : (1 - ε) * (q : ℚ) / 2 ≤ (1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ) := by
      have : 0 ≤ 4 * δ * (q : ℚ) := by positivity
      linarith only [hden_ge, this]
    have hden_pos : 0 < (1 - ε) * (q : ℚ) / 2 := by
      have : (0 : ℚ) < q := by positivity
      positivity
    have hterm1 : 4 * δ * (q : ℚ) / ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ)) ≤
        4 * δ * (q : ℚ) / ((1 - ε) * (q : ℚ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    have hterm1_eq : 4 * δ * (q : ℚ) / ((1 - ε) * (q : ℚ) / 2) = (1 - ε) / 8 := by
      have hq_ne : (q : ℚ) ≠ 0 := by positivity
      have h1e_ne : 1 - ε ≠ 0 := ne_of_gt h1e_pos
      rw [hδ_def]; field_simp; ring
    have hterm2 : 80 / ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ)) ≤
        80 / ((1 - ε) * (q : ℚ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge2
    have hq_1 : (q : ℚ) + ε * (q : ℚ) + 1 ≤ 2 * (1 + ε) * (q : ℚ) := by
      have hq_ge1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq1
      have hεq_nn : 0 ≤ ε * (q : ℚ) := by positivity
      linarith only [hq_ge1, hεq_nn]
    have hmul1 : (1 - ε) / 8 * ((q : ℚ) + ε * (q : ℚ) + 1) ≤
        (1 - ε) / 4 * (q : ℚ) + (1 - ε) / 8 := by
      have h1 : (1 - ε) / 8 * ((q : ℚ) + ε * (q : ℚ) + 1) =
          (1 - ε) * (q : ℚ) * (1 + ε) / 8 + (1 - ε) / 8 := by ring
      have h2 : (1 - ε) * (q : ℚ) * (1 + ε) ≤ (1 - ε) * (q : ℚ) * 2 := by
        have : 0 ≤ (1 - ε) * (q : ℚ) := by positivity
        nlinarith only [this, hε1]
      linarith only [h1, h2]
    have hmul2 : 80 / ((1 - ε) * (q : ℚ) / 2) * ((q : ℚ) + ε * (q : ℚ) + 1) ≤
        320 * (1 + ε) / (1 - ε) := by
      have h1 : 80 / ((1 - ε) * (q : ℚ) / 2) * (2 * (1 + ε) * (q : ℚ)) =
          320 * (1 + ε) / (1 - ε) := by
        have hq_ne : (q : ℚ) ≠ 0 := by positivity
        have h1e_ne : 1 - ε ≠ 0 := ne_of_gt h1e_pos
        field_simp; norm_num
      have h2 : 80 / ((1 - ε) * (q : ℚ) / 2) * ((q : ℚ) + ε * (q : ℚ) + 1) ≤
          80 / ((1 - ε) * (q : ℚ) / 2) * (2 * (1 + ε) * (q : ℚ)) :=
        mul_le_mul_of_nonneg_left hq_1 (by positivity)
      linarith only [h1, h2]
    have hB2_t1 : (320 * (1 + ε) / (1 - ε) + 2 / δ) / ((1 - ε) / 4) ≤ B2 := by
      rw [hB2_def]
      have h3e : 0 < 3 - ε := by linarith only [hε1]
      have hpa : 0 ≤ (5 + 1 / δ) / (4 * δ) := by positivity
      have hpb : 0 ≤ (2 / δ + 1) / (3 - ε) := by positivity
      linarith only [hpa, hpb]
    have h3' : (320 * (1 + ε) / (1 - ε) + 2 / δ) / ((1 - ε) / 4) < (q : ℚ) :=
      lt_of_le_of_lt hB2_t1 hq_B2
    have h3 : 320 * (1 + ε) / (1 - ε) + 2 / δ < (q : ℚ) * ((1 - ε) / 4) :=
      (div_lt_iff₀ (by positivity)).mp h3'
    have hsum_le : 4 * δ * (q : ℚ) / ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ)) +
        80 / ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ)) ≤
        (1 - ε) / 8 + 80 / ((1 - ε) * (q : ℚ) / 2) := by
      linarith only [hterm1, hterm1_eq, hterm2]
    have hprod_le : (4 * δ * (q : ℚ) / ((1 - ε - 7 * δ) * (q : ℚ) - (1 + 6 / δ)) +
        80 / ((1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ))) * ((q : ℚ) + ε * (q : ℚ) + 1) ≤
        ((1 - ε) / 8 + 80 / ((1 - ε) * (q : ℚ) / 2)) * ((q : ℚ) + ε * (q : ℚ) + 1) :=
      mul_le_mul_of_nonneg_right hsum_le (by positivity)
    have hadd : ((1 - ε) / 8 + 80 / ((1 - ε) * (q : ℚ) / 2)) * ((q : ℚ) + ε * (q : ℚ) + 1) =
        (1 - ε) / 8 * ((q : ℚ) + ε * (q : ℚ) + 1) +
        80 / ((1 - ε) * (q : ℚ) / 2) * ((q : ℚ) + ε * (q : ℚ) + 1) := by ring
    have hring : (1 - ε) / 4 * (q : ℚ) + (q : ℚ) * ((1 - ε) / 4) =
        (1 - ε) * (q : ℚ) / 2 := by ring
    linarith only [hprod_le, hadd, hmul1, hmul2, h3, hring, hε0, hε1]
  have hq_62 : (1 + ε) * (q : ℚ) + 2 / δ + 3 < (1 + ε + 4 * δ) * (q : ℚ) + 12 / δ - 2 := by
    have h1 : (5 + 1 / δ) / (4 * δ) ≤ B2 := by
      rw [hB2_def]
      have h3e : 0 < 3 - ε := by linarith only [hε1]
      have hpa : 0 ≤ (320 * (1 + ε) / (1 - ε) + 2 / δ) / ((1 - ε) / 4) := by positivity
      have hpb : 0 ≤ (2 / δ + 1) / (3 - ε) := by positivity
      linarith only [hpa, hpb]
    have h2' : (5 + 1 / δ) / (4 * δ) < (q : ℚ) := lt_of_le_of_lt h1 hq_B2
    have h2 : 5 + 1 / δ < (q : ℚ) * (4 * δ) :=
      (div_lt_iff₀ (by positivity)).mp h2'
    have h11 : 0 < 11 / δ := by positivity
    have hring : (1 + ε + 4 * δ) * (q : ℚ) = (1 + ε) * (q : ℚ) + (q : ℚ) * (4 * δ) := by ring
    have hring2 : 2 / δ + 11 / δ - 1 / δ = 12 / δ := by ring
    linarith only [h2, h11, hring, hring2]
  have hq_63_a : (1 + ε) * (q : ℚ) + 2 / δ + 1 < 4 * (q : ℚ) := by
    have h1 : (2 / δ + 1) / (3 - ε) ≤ B2 := by
      rw [hB2_def]
      have hpa : 0 ≤ (320 * (1 + ε) / (1 - ε) + 2 / δ) / ((1 - ε) / 4) := by positivity
      have hpb : 0 ≤ (5 + 1 / δ) / (4 * δ) := by positivity
      exact le_add_of_nonneg_left (add_nonneg hpa hpb)
    have h2' : (2 / δ + 1) / (3 - ε) < (q : ℚ) := lt_of_le_of_lt h1 hq_B2
    have h3e : 0 < 3 - ε := by linarith only [hε1]
    have h2 : 2 / δ + 1 < (q : ℚ) * (3 - ε) := (div_lt_iff₀ h3e).mp h2'
    have hring : (1 + ε) * (q : ℚ) + (q : ℚ) * (3 - ε) = 4 * (q : ℚ) := by ring
    linarith only [h2, hring]
  have hq_63_b : 2 * (ε / (1 - ε) + 2 / δ + 2) ≤ 5 / δ := by
    have h1 : 2 * ε / (1 - ε) + 4 ≤ 1 / δ := by
      have h1d : 1 / δ = 64 / (1 - ε) ^ 2 := by rw [hδ_def]; field_simp
      rw [h1d, le_div_iff₀ (by positivity)]
      have hring : (2 * ε / (1 - ε) + 4) * (1 - ε) ^ 2 =
          2 * ε * (1 - ε) + 4 * (1 - ε) ^ 2 := by
        have h1e_ne : 1 - ε ≠ 0 := ne_of_gt h1e_pos
        field_simp
      rw [hring]
      nlinarith only [hε0, hε1, h1e_pos]
    linarith only [h1,
      show 2 * (ε / (1 - ε) + 2 / δ + 2) = 2 * ε / (1 - ε) + 4 / δ + 4 by ring,
      show 5 / δ = 4 / δ + 1 / δ by ring]
  exact ⟨hδ_small, hq_62, hq_63_a, hq_63_b⟩

private lemma hmy_thm_3_2_b345 {ε δ B3 B4 B5 : ℚ} {q C_star : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hq1 : 1 ≤ q) (hq4 : 4 ≤ q)
    (hδ0 : 0 < δ) (h1e4d : 0 < 1 - ε - 4 * δ)
    (hC_def : C_star = Nat.ceil (2 / δ + (2 + 2) / ((1 - ε - 4 * δ) / 4)) + 1)
    (hB3_def : B3 = (100 / δ ^ 2 + 4 * (1 - ε) + 4) / (1 - ε) ^ 2 +
      (6 / δ) / ((1 - ε - 4 * δ) / 4))
    (hB4_def : B4 = ((C_star : ℚ) ^ 2 * 25 / δ ^ 2 + 2 * (1 - ε) * (2 / δ + 4) +
      (2 / δ + 4) ^ 2 + 4) / (1 - ε) ^ 2 + (2 / δ + 4) / (1 - ε))
    (hB5_def : B5 = (25 / δ ^ 2 + 2 * (1 - ε / 2) * (1 + (C_star : ℚ) ^ 2) +
      (1 + (C_star : ℚ) ^ 2) ^ 2 + 4) / (1 - ε / 2) ^ 2 + (1 + (C_star : ℚ) ^ 2) / (1 - ε / 2))
    (hq_B3 : B3 < (q : ℚ)) (hq_B4 : B4 < (q : ℚ)) (hq_B5 : B5 < (q : ℚ)) :
    (100 * (q : ℚ) / δ ^ 2 < ((1 - ε) * (q : ℚ) - 2) ^ 2 ∧ 2 < (1 - ε) * (q : ℚ)) ∧
    ((1 - ε - 4 * δ) * (q : ℚ) / 4 ≤ (1 - ε - 4 * δ) * (q : ℚ) / 2 - 6 / δ) ∧
    (2 / δ + ((q : ℚ) + ε * (q : ℚ) + 1) / ((1 - ε - 4 * δ) * (q : ℚ) / 4) ≤ (C_star : ℚ)) ∧
    ((C_star : ℚ) ^ 2 * (25 * (q : ℚ) / δ ^ 2) < ((1 - ε) * (q : ℚ) - 2 / δ - 4) ^ 2 ∧
      4 ≤ (1 - ε) * (q : ℚ) - 2 / δ) ∧
    (25 * (q : ℚ) / δ ^ 2 < ((1 - ε / 2) * (q : ℚ) - 1 - (C_star : ℚ) ^ 2) ^ 2 ∧
      1 + (C_star : ℚ) ^ 2 ≤ (1 - ε / 2) * (q : ℚ)) := by
  have h1e_pos : 0 < 1 - ε := by linarith only [hε1]
  have hq_assoc : 100 * (q : ℚ) / δ ^ 2 < ((1 - ε) * (q : ℚ) - 2) ^ 2 ∧
      2 < (1 - ε) * (q : ℚ) := by
    have h1 : (100 / δ ^ 2 + 4 * (1 - ε) + 4) / (1 - ε) ^ 2 ≤ B3 := by
      rw [hB3_def]
      have hp : 0 ≤ (6 / δ) / ((1 - ε - 4 * δ) / 4) := by positivity
      linarith only [hp]
    have h2' : (100 / δ ^ 2 + 4 * (1 - ε) + 4) / (1 - ε) ^ 2 < (q : ℚ) :=
      lt_of_le_of_lt h1 hq_B3
    have h2 : 100 / δ ^ 2 + 4 * (1 - ε) + 4 < (q : ℚ) * (1 - ε) ^ 2 :=
      (div_lt_iff₀ (by positivity)).mp h2'
    have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
    have h3 : 100 * (q : ℚ) / δ ^ 2 + 4 * (1 - ε) * (q : ℚ) < (1 - ε) ^ 2 * (q : ℚ) ^ 2 := by
      have hmul : (100 / δ ^ 2 + 4 * (1 - ε)) * (q : ℚ) < (1 - ε) ^ 2 * (q : ℚ) * (q : ℚ) :=
        mul_lt_mul_of_pos_right (by linarith only [h2]) hq_pos
      linarith only [hmul, show 100 * (q : ℚ) / δ ^ 2 = (100 / δ ^ 2) * (q : ℚ) by ring,
        show (1 - ε) ^ 2 * (q : ℚ) * (q : ℚ) = (1 - ε) ^ 2 * (q : ℚ) ^ 2 by ring]
    have hsq : ((1 - ε) * (q : ℚ) - 2) ^ 2 =
        (1 - ε) ^ 2 * (q : ℚ) ^ 2 - 4 * (1 - ε) * (q : ℚ) + 4 := by ring
    refine ⟨by linarith only [h3, hsq], ?_⟩
    have h4_q : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq4
    have h1e_sq : 4 * (1 - ε) < (q : ℚ) * (1 - ε) ^ 2 := by
      have : 0 ≤ 100 / δ ^ 2 := by positivity
      linarith only [h2, this]
    nlinarith only [h4_q, h1e_pos, h1e_sq]
  have hq_U3_den : (1 - ε - 4 * δ) * (q : ℚ) / 4 ≤ (1 - ε - 4 * δ) * (q : ℚ) / 2 - 6 / δ := by
    have h1 : (6 / δ) / ((1 - ε - 4 * δ) / 4) ≤ B3 := by
      rw [hB3_def]
      have hp : 0 ≤ (100 / δ ^ 2 + 4 * (1 - ε) + 4) / (1 - ε) ^ 2 := by positivity
      linarith only [hp]
    have h2' : (6 / δ) / ((1 - ε - 4 * δ) / 4) < (q : ℚ) := lt_of_le_of_lt h1 hq_B3
    have h2 : 6 / δ < (q : ℚ) * ((1 - ε - 4 * δ) / 4) :=
      (div_lt_iff₀ (by positivity)).mp h2'
    linarith only [h2, show (q : ℚ) * ((1 - ε - 4 * δ) / 4) =
      (1 - ε - 4 * δ) * (q : ℚ) / 4 by ring]
  have hC_star : 2 / δ + ((q : ℚ) + ε * (q : ℚ) + 1) /
      ((1 - ε - 4 * δ) * (q : ℚ) / 4) ≤ (C_star : ℚ) := by
    have hq1_q : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq1
    have hnum : (q : ℚ) + ε * (q : ℚ) + 1 ≤ (2 + 2) * (q : ℚ) := by
      nlinarith only [hq1_q, hε0, hε1]
    have hden_pos : 0 < (1 - ε - 4 * δ) * (q : ℚ) / 4 := by positivity
    have hdiv : ((q : ℚ) + ε * (q : ℚ) + 1) / ((1 - ε - 4 * δ) * (q : ℚ) / 4) ≤
        (2 + 2) / ((1 - ε - 4 * δ) / 4) := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have hmul : ((q : ℚ) + ε * (q : ℚ) + 1) * ((1 - ε - 4 * δ) / 4) ≤
          ((2 + 2) * (q : ℚ)) * ((1 - ε - 4 * δ) / 4) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      linarith only [hmul, show ((2 + 2) * (q : ℚ)) * ((1 - ε - 4 * δ) / 4) =
        (2 + 2) * ((1 - ε - 4 * δ) * (q : ℚ) / 4) by ring]
    have hceil : 2 / δ + (2 + 2) / ((1 - ε - 4 * δ) / 4) ≤ (C_star : ℚ) := by
      have h1 : 2 / δ + (2 + 2) / ((1 - ε - 4 * δ) / 4) ≤
          (Nat.ceil (2 / δ + (2 + 2) / ((1 - ε - 4 * δ) / 4)) : ℚ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 / δ + (2 + 2) / ((1 - ε - 4 * δ) / 4)) : ℚ) ≤ (C_star : ℚ) := by
        rw [hC_def]; exact_mod_cast Nat.le_succ _
      linarith only [h1, h2]
    linarith only [hdiv, hceil]
  have hq_K : (C_star : ℚ) ^ 2 * (25 * (q : ℚ) / δ ^ 2) <
      ((1 - ε) * (q : ℚ) - 2 / δ - 4) ^ 2 ∧
      4 ≤ (1 - ε) * (q : ℚ) - 2 / δ := by
    have h1 : (2 / δ + 4) / (1 - ε) ≤ B4 := by
      rw [hB4_def]
      have hp : 0 ≤ ((C_star : ℚ) ^ 2 * 25 / δ ^ 2 + 2 * (1 - ε) * (2 / δ + 4) +
        (2 / δ + 4) ^ 2 + 4) / (1 - ε) ^ 2 := by positivity
      linarith only [hp]
    have h2' : (2 / δ + 4) / (1 - ε) < (q : ℚ) := lt_of_le_of_lt h1 hq_B4
    have h2 : 2 / δ + 4 < (q : ℚ) * (1 - ε) :=
      (div_lt_iff₀ h1e_pos).mp h2'
    have h3 : ((C_star : ℚ) ^ 2 * 25 / δ ^ 2 + 2 * (1 - ε) * (2 / δ + 4) +
        (2 / δ + 4) ^ 2 + 4) / (1 - ε) ^ 2 ≤ B4 := by
      rw [hB4_def]
      have hp : 0 ≤ (2 / δ + 4) / (1 - ε) := by positivity
      linarith only [hp]
    have h4' : ((C_star : ℚ) ^ 2 * 25 / δ ^ 2 + 2 * (1 - ε) * (2 / δ + 4) +
        (2 / δ + 4) ^ 2 + 4) / (1 - ε) ^ 2 < (q : ℚ) := lt_of_le_of_lt h3 hq_B4
    have h4'' : (C_star : ℚ) ^ 2 * 25 / δ ^ 2 + 2 * (1 - ε) * (2 / δ + 4) +
        (2 / δ + 4) ^ 2 + 4 < (q : ℚ) * (1 - ε) ^ 2 :=
      (div_lt_iff₀ (by positivity)).mp h4'
    have h4 : (C_star : ℚ) ^ 2 * 25 / δ ^ 2 + 2 * (1 - ε) * (2 / δ + 4) <
        (1 - ε) ^ 2 * (q : ℚ) := by
      have hp : 0 ≤ (2 / δ + 4) ^ 2 + 4 := by positivity
      linarith only [h4'', hp, show (q : ℚ) * (1 - ε) ^ 2 = (1 - ε) ^ 2 * (q : ℚ) by ring]
    have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
    have h5 : ((C_star : ℚ) ^ 2 * 25 / δ ^ 2 + 2 * (1 - ε) * (2 / δ + 4)) * (q : ℚ) <
        ((1 - ε) ^ 2 * (q : ℚ)) * (q : ℚ) := mul_lt_mul_of_pos_right h4 hq_pos
    refine ⟨?_, by linarith only [h2, show (q : ℚ) * (1 - ε) = (1 - ε) * (q : ℚ) by ring]⟩
    have hsq_ge : (0 : ℚ) ≤ (2 / δ + 4) ^ 2 := by positivity
    linarith only [h5, hsq_ge,
      show (C_star : ℚ) ^ 2 * (25 * (q : ℚ) / δ ^ 2) =
        ((C_star : ℚ) ^ 2 * 25 / δ ^ 2) * (q : ℚ) by ring,
      show ((1 - ε) * (q : ℚ) - 2 / δ - 4) ^ 2 =
        ((1 - ε) ^ 2 * (q : ℚ)) * (q : ℚ) - 2 * (1 - ε) * (2 / δ + 4) * (q : ℚ) +
          (2 / δ + 4) ^ 2 by ring,
      show ((C_star : ℚ) ^ 2 * 25 / δ ^ 2 + 2 * (1 - ε) * (2 / δ + 4)) * (q : ℚ) =
        ((C_star : ℚ) ^ 2 * 25 / δ ^ 2) * (q : ℚ) + 2 * (1 - ε) * (2 / δ + 4) * (q : ℚ) by ring]
  have hq_E0 : 25 * (q : ℚ) / δ ^ 2 < ((1 - ε / 2) * (q : ℚ) - 1 - (C_star : ℚ) ^ 2) ^ 2 ∧
      1 + (C_star : ℚ) ^ 2 ≤ (1 - ε / 2) * (q : ℚ) := by
    have h1e2_pos : 0 < 1 - ε / 2 := by linarith only [hε1]
    have h1 : (1 + (C_star : ℚ) ^ 2) / (1 - ε / 2) ≤ B5 := by
      rw [hB5_def]
      have hp : 0 ≤ (25 / δ ^ 2 + 2 * (1 - ε / 2) * (1 + (C_star : ℚ) ^ 2) +
        (1 + (C_star : ℚ) ^ 2) ^ 2 + 4) / (1 - ε / 2) ^ 2 := by positivity
      linarith only [hp]
    have h2' : (1 + (C_star : ℚ) ^ 2) / (1 - ε / 2) < (q : ℚ) := lt_of_le_of_lt h1 hq_B5
    have h2 : 1 + (C_star : ℚ) ^ 2 < (q : ℚ) * (1 - ε / 2) :=
      (div_lt_iff₀ h1e2_pos).mp h2'
    have h3 : (25 / δ ^ 2 + 2 * (1 - ε / 2) * (1 + (C_star : ℚ) ^ 2) +
        (1 + (C_star : ℚ) ^ 2) ^ 2 + 4) / (1 - ε / 2) ^ 2 ≤ B5 := by
      rw [hB5_def]
      have hp : 0 ≤ (1 + (C_star : ℚ) ^ 2) / (1 - ε / 2) := by positivity
      linarith only [hp]
    have h4' : (25 / δ ^ 2 + 2 * (1 - ε / 2) * (1 + (C_star : ℚ) ^ 2) +
        (1 + (C_star : ℚ) ^ 2) ^ 2 + 4) / (1 - ε / 2) ^ 2 < (q : ℚ) := lt_of_le_of_lt h3 hq_B5
    have h4'' : 25 / δ ^ 2 + 2 * (1 - ε / 2) * (1 + (C_star : ℚ) ^ 2) +
        (1 + (C_star : ℚ) ^ 2) ^ 2 + 4 < (q : ℚ) * (1 - ε / 2) ^ 2 :=
      (div_lt_iff₀ (by positivity)).mp h4'
    have h4 : 25 / δ ^ 2 + 2 * (1 - ε / 2) * (1 + (C_star : ℚ) ^ 2) <
        (1 - ε / 2) ^ 2 * (q : ℚ) := by
      have hp : 0 ≤ (1 + (C_star : ℚ) ^ 2) ^ 2 + 4 := by positivity
      linarith only [h4'', hp, show (q : ℚ) * (1 - ε / 2) ^ 2 = (1 - ε / 2) ^ 2 * (q : ℚ) by ring]
    have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
    have h5 : (25 / δ ^ 2 + 2 * (1 - ε / 2) * (1 + (C_star : ℚ) ^ 2)) * (q : ℚ) <
        ((1 - ε / 2) ^ 2 * (q : ℚ)) * (q : ℚ) := mul_lt_mul_of_pos_right h4 hq_pos
    refine ⟨?_, by linarith only [h2, show (q : ℚ) * (1 - ε / 2) = (1 - ε / 2) * (q : ℚ) by ring]⟩
    have hsq_ge : (0 : ℚ) ≤ (1 + (C_star : ℚ) ^ 2) ^ 2 := by positivity
    linarith only [h5, hsq_ge,
      show 25 * (q : ℚ) / δ ^ 2 = (25 / δ ^ 2) * (q : ℚ) by ring,
      show ((1 - ε / 2) * (q : ℚ) - 1 - (C_star : ℚ) ^ 2) ^ 2 =
        ((1 - ε / 2) ^ 2 * (q : ℚ)) * (q : ℚ) -
          2 * (1 - ε / 2) * (1 + (C_star : ℚ) ^ 2) * (q : ℚ) +
          (1 + (C_star : ℚ) ^ 2) ^ 2 by ring,
      show (25 / δ ^ 2 + 2 * (1 - ε / 2) * (1 + (C_star : ℚ) ^ 2)) * (q : ℚ) =
        (25 / δ ^ 2) * (q : ℚ) + 2 * (1 - ε / 2) * (1 + (C_star : ℚ) ^ 2) * (q : ℚ) by ring]
  exact ⟨hq_assoc, hq_U3_den, hC_star, hq_K, hq_E0⟩

/-- HMY Theorem 3.2: for every `0 < ε < 1`, there exists `Q0` such that for all even `q ≥ Q0`,
every `C₄`-free graph on `q² + q + 1` vertices with `Δ(G) ≤ q + 1` and at least `EqNum q - εq/2`
edges is a subgraph of a polarity graph of order `q`. -/
theorem hmy_thm_3_2 : HmyThm32Stmt := by
  intro ε hε0 hε1
  let δ : ℚ := (1 - ε) ^ 2 / 64
  have h1e_pos : 0 < 1 - ε := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδ_lt : δ < (1 - ε) / 64 := by
    have : (1 - ε) ^ 2 < 1 - ε := by nlinarith
    dsimp only [δ]; linarith
  have h1e4d : 0 < 1 - ε - 4 * δ := by linarith
  have h1e7d : (1 - ε) / 2 ≤ 1 - ε - 7 * δ := by linarith
  let C_star : ℕ := Nat.ceil (2 / δ + (2 + 2) / ((1 - ε - 4 * δ) / 4)) + 1
  -- Choose Q0 large enough for all linear and quadratic bounds in q
  let B1 : ℚ := 200 / δ + (2 + (2 / δ + 1) ^ 2) / (1 - ε) + (82 + 6 / δ) / ((1 - ε) / 4) +
    (2 / δ) / ((1 - ε) / 4)
  let B2 : ℚ := (320 * (1 + ε) / (1 - ε) + 2 / δ) / ((1 - ε) / 4) +
    (5 + 1 / δ) / (4 * δ) + (2 / δ + 1) / (3 - ε)
  let B3 : ℚ := (100 / δ ^ 2 + 4 * (1 - ε) + 4) / (1 - ε) ^ 2 +
    (6 / δ) / ((1 - ε - 4 * δ) / 4)
  let B4 : ℚ := ((C_star : ℚ) ^ 2 * 25 / δ ^ 2 + 2 * (1 - ε) * (2 / δ + 4) +
    (2 / δ + 4) ^ 2 + 4) / (1 - ε) ^ 2 + (2 / δ + 4) / (1 - ε)
  let B5 : ℚ := (25 / δ ^ 2 + 2 * (1 - ε / 2) * (1 + (C_star : ℚ) ^ 2) +
    (1 + (C_star : ℚ) ^ 2) ^ 2 + 4) / (1 - ε / 2) ^ 2 + (1 + (C_star : ℚ) ^ 2) / (1 - ε / 2)
  refine ⟨max 10 (Nat.ceil (B1 + B2 + B3 + B4 + B5) + 1), ?_⟩
  intro q hq_ge hq_even G _ hfree hmax he
  have hV : Fintype.card (Fin (q ^ 2 + q + 1)) = q ^ 2 + q + 1 := Fintype.card_fin _
  have hq7 : 7 ≤ q := le_trans (by omega) (le_trans (le_max_left _ _) hq_ge)
  have hq4 : 4 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hq_B : B1 + B2 + B3 + B4 + B5 < (q : ℚ) := by
    have h1 : Nat.ceil (B1 + B2 + B3 + B4 + B5) + 1 ≤ q :=
      le_trans (le_max_right _ _) hq_ge
    have h2 : B1 + B2 + B3 + B4 + B5 ≤ (Nat.ceil (B1 + B2 + B3 + B4 + B5) : ℚ) := Nat.le_ceil _
    have h3 : (Nat.ceil (B1 + B2 + B3 + B4 + B5) : ℚ) + 1 ≤ (q : ℚ) := by exact_mod_cast h1
    linarith
  have hB1_nn : 0 ≤ B1 := by positivity
  have hB2_nn : 0 ≤ B2 := by
    have : 0 < 3 - ε := by linarith
    positivity
  have hB3_nn : 0 ≤ B3 := by positivity
  have hB4_nn : 0 ≤ B4 := by
    have : 0 < 1 - ε := by linarith
    positivity
  have hB5_nn : 0 ≤ B5 := by
    have : 0 < 1 - ε / 2 := by linarith
    positivity
  have hq_B1 : B1 < (q : ℚ) := by linarith
  have hq_B2 : B2 < (q : ℚ) := by linarith
  have hq_B3 : B3 < (q : ℚ) := by linarith
  have hq_B4 : B4 < (q : ℚ) := by linarith
  have hq_B5 : B5 < (q : ℚ) := by linarith
  have hδq : 200 ≤ δ * (q : ℚ) := by
    have h1 : 200 / δ ≤ B1 := by
      dsimp only [B1]; linarith [
        show 0 ≤ (2 + (2 / δ + 1) ^ 2) / (1 - ε) by positivity,
        show 0 ≤ (82 + 6 / δ) / ((1 - ε) / 4) by positivity,
        show 0 ≤ (2 / δ) / ((1 - ε) / 4) by positivity]
    have h2 : 200 / δ < (q : ℚ) := lt_of_le_of_lt h1 hq_B1
    have h3 : 200 < (q : ℚ) * δ := (div_lt_iff₀ hδ0).mp h2
    linarith
  have hq_big : 2 + (2 / δ + 1) ^ 2 ≤ (1 - ε) * (q : ℚ) := by
    have h1 : (2 + (2 / δ + 1) ^ 2) / (1 - ε) ≤ B1 := by
      dsimp only [B1]; linarith [show 0 ≤ 200 / δ by positivity,
        show 0 ≤ (82 + 6 / δ) / ((1 - ε) / 4) by positivity,
        show 0 ≤ (2 / δ) / ((1 - ε) / 4) by positivity]
    have h2 : (2 + (2 / δ + 1) ^ 2) / (1 - ε) < (q : ℚ) := lt_of_le_of_lt h1 hq_B1
    have h3 : 2 + (2 / δ + 1) ^ 2 < (q : ℚ) * (1 - ε) := (div_lt_iff₀ h1e_pos).mp h2
    linarith
  have h1e : (2 : ℚ) ≤ (1 - ε) * (q : ℚ) := by
    have : 0 ≤ (2 / δ + 1) ^ 2 := by positivity
    linarith
  have hq_82 : 82 + 6 / δ < (1 - ε) * (q : ℚ) / 4 := by
    have h1 : (82 + 6 / δ) / ((1 - ε) / 4) ≤ B1 := by
      dsimp only [B1]; linarith [show 0 ≤ 200 / δ by positivity,
        show 0 ≤ (2 + (2 / δ + 1) ^ 2) / (1 - ε) by positivity,
        show 0 ≤ (2 / δ) / ((1 - ε) / 4) by positivity]
    have h1' : (82 + 6 / δ) / ((1 - ε) / 4) < (q : ℚ) := lt_of_le_of_lt h1 hq_B1
    have h2 : 82 + 6 / δ < (q : ℚ) * ((1 - ε) / 4) := (div_lt_iff₀ (by positivity)).mp h1'
    linarith
  have hq_gap : (80 : ℚ) ≤ (1 - ε - 7 * δ) * (q : ℚ) - (2 + 6 / δ) := by
    have h3 : ((1 - ε) / 2) * (q : ℚ) ≤ (1 - ε - 7 * δ) * (q : ℚ) :=
      mul_le_mul_of_nonneg_right h1e7d (by positivity)
    linarith
  have h2d : 2 / δ ≤ (1 - ε) * (q : ℚ) / 4 := by
    have h1 : (2 / δ) / ((1 - ε) / 4) ≤ B1 := by
      dsimp only [B1]; linarith [show 0 ≤ 200 / δ by positivity,
        show 0 ≤ (2 + (2 / δ + 1) ^ 2) / (1 - ε) by positivity,
        show 0 ≤ (82 + 6 / δ) / ((1 - ε) / 4) by positivity]
    have h1' : (2 / δ) / ((1 - ε) / 4) < (q : ℚ) := lt_of_le_of_lt h1 hq_B1
    have h2 : 2 / δ < (q : ℚ) * ((1 - ε) / 4) := (div_lt_iff₀ (by positivity)).mp h1'
    linarith
  obtain ⟨hδ_small, hq_62, hq_63_a,
      hq_63_b⟩ := hmy_thm_3_2_b2 hε0 hε1 hq1 rfl hδ0 hδ_lt hq_82 rfl hq_B2
  obtain ⟨hq_assoc, hq_U3_den, hC_star, hq_K, hq_E0⟩ :=
    hmy_thm_3_2_b345 hε0 hε1 hq1 hq4 hδ0 h1e4d rfl rfl rfl rfl hq_B3 hq_B4 hq_B5
  have hbas := hmy_5_1_basic hq_even hq1 hV hε0 hε1 G hfree hmax he
  have hq_big_56 : 2 / δ < (1 - ε - 4 * δ) * (q : ℚ) := by
    have h1 : (1 - ε) / 4 < 1 - ε - 4 * δ := by linarith only [hδ_lt, h1e_pos]
    have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
    have h2 : (1 - ε) * (q : ℚ) / 4 < (1 - ε - 4 * δ) * (q : ℚ) := by
      have hm := mul_lt_mul_of_pos_right h1 hq_pos
      linarith only [hm, show (1 - ε) / 4 * (q : ℚ) = (1 - ε) * (q : ℚ) / 4 by ring]
    linarith only [h2d, h2]
  have hR : OneIntersecting q (hmyR G q δ) :=
    hmy_claim_5_6 hq_even hq1 hV hε0 hε1 hδ0 (by linarith only [hδq]) hq_big hq_big_56
      G hfree hmax he
  obtain ⟨Rstar, hR_sub, hRstar_int, hRstar_card⟩ :=
    hmy_lemma_5_1 hq_even hq4 hV hε0 hε1 hδ0 hδq hq_big hδ_small hq_gap h2d G hfree hmax he
      hbas.1 hR
  obtain ⟨P, hRP_star, hP⟩ := hmy_thm_2_1 hq1 hV hRstar_int hRstar_card
  exact hmy_claim_6_4 hq_even hq7 hV hε0 hε1 hδ0 h1e4d hq_big h1e hq_62 hq_63_a hq_63_b
    hq_assoc hq_U3_den C_star hC_star hq_K hq_E0 G hfree hmax he hbas.1 hP
    (hR_sub.trans hRP_star)

end HmySection6

/-- Main HMY stability theorem (`Ws45Base.HmyStabilityStmt`). -/
theorem hmy_stability : Erdos60Ws45.HmyStabilityStmt :=
  hmy_reduce_to_thm32 hmy_thm_3_2

end Erdos60Ws45
