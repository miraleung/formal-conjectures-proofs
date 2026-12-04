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

/-!
# HMY Stability Theorem (Part 2): Sections 5.2 and 6

Formalizes the completion of Lemma 5.1 (HMY Section 5.2, Claims 5.9–5.20),
the polarity graph embedding (HMY Section 6, Claims 6.1–6.4, Theorem 3.2),
and the main theorem `hmy_stability : Erdos60Ws45.HmyStabilityStmt`
from He–Ma–Yang (arXiv:1912.00986v4).
-/


@[expose] public section

namespace Erdos60Ws45

open SimpleGraph Finset

private lemma card_sdiff_ge_sub {α : Type*} [DecidableEq α] (s t : Finset α) :
    s.card - t.card ≤ (s \ t).card := by
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 : (s ∩ t).card ≤ t.card := Finset.card_le_card Finset.inter_subset_right
  omega

section HmySection5_2

/-- Property-2 vertices `V₂`: `v ∈ S_{q+1} \ N(B)` with `|N(v) ∩ S_{q+1}| = q - 1`
and `|N(v) ∩ S_q| = 2`. -/
def hmyV2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) : Finset V :=
  (hmySq1 G q).filter fun v =>
    Disjoint (G.neighborFinset v) (hmyB G q δ) ∧
    (G.neighborFinset v ∩ hmySq1 G q).card = q - 1 ∧
    (G.neighborFinset v ∩ hmySq G q).card = 2

/-- HMY (12): lower bound on `|S_q|` in terms of `α q = q² - |S_{q+1}|`. -/
lemma hmy_sq_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq1 : 1 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (he : (EqNum q : ℚ) - ε * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ)) :
    2 * ((q : ℚ) ^ 2 - ((hmySq1 G q).card : ℚ)) + (1 - ε) * (q : ℚ) + 1 ≤
      ((hmySq G q).card : ℚ) := by
  have hbasic := hmy_5_1_basic hq_even hq1 hV hε0 hε1 G hfree hmax he
  have h2e : (q : ℚ) * ((q : ℚ) + 1) ^ 2 - ε * (q : ℚ) ≤ 2 * (G.edgeFinset.card : ℚ) := by
    have h2Eq : (2 * EqNum q : ℚ) = (q : ℚ) * ((q : ℚ) + 1) ^ 2 := by
      exact_mod_cast two_mul_EqNum hq_even
    linarith
  -- Partition univ into Sq1, Sq, and S_{≤ q-1}
  let Slow := Finset.univ.filter fun v : V => G.degree v ≤ q - 1
  have hdisj12 : Disjoint (hmySq1 G q) (hmySq G q) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hdisj13 : Disjoint (hmySq1 G q ∪ hmySq G q) Slow := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have h3 := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h
    · have := (mem_filter.mp h).2; omega
    · have := (mem_filter.mp h).2; omega
  have hunion : (hmySq1 G q ∪ hmySq G q) ∪ Slow = Finset.univ := by
    ext v; dsimp only [hmySq1, hmySq, Slow]; simp only [mem_union, mem_filter, mem_univ, true_and,
        iff_true]
    have := hmax v; omega
  have hcard_sum : (hmySq1 G q).card + (hmySq G q).card + Slow.card = q ^ 2 + q + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj13,
      hunion, Finset.card_univ, hV]
  have hdeg_sum : ∑ v : V, G.degree v ≤
      (q + 1) * (hmySq1 G q).card + q * (hmySq G q).card + (q - 1) * Slow.card := by
    rw [← hunion, Finset.sum_union hdisj13, Finset.sum_union hdisj12]
    have s1 : ∑ v ∈ hmySq1 G q, G.degree v = (q + 1) * (hmySq1 G q).card := by
      calc ∑ v ∈ hmySq1 G q, G.degree v
          = ∑ _v ∈ hmySq1 G q, (q + 1) := Finset.sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = (q + 1) * (hmySq1 G q).card := by simp [mul_comm]
    have s2 : ∑ v ∈ hmySq G q, G.degree v = q * (hmySq G q).card := by
      calc ∑ v ∈ hmySq G q, G.degree v
          = ∑ _v ∈ hmySq G q, q := Finset.sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = q * (hmySq G q).card := by simp [mul_comm]
    have s3 : ∑ v ∈ Slow, G.degree v ≤ (q - 1) * Slow.card := by
      calc ∑ v ∈ Slow, G.degree v
          ≤ ∑ _v ∈ Slow, (q - 1) := Finset.sum_le_sum fun v hv => (mem_filter.mp hv).2
        _ = (q - 1) * Slow.card := by simp [mul_comm]
    omega
  have h2e_nat : 2 * G.edgeFinset.card = ∑ v : V,
    G.degree v := G.sum_degrees_eq_twice_card_edges.symm
  have h2e_le : (2 * G.edgeFinset.card : ℚ) ≤
      ((q : ℚ) + 1) * ((hmySq1 G q).card : ℚ) + (q : ℚ) * ((hmySq G q).card : ℚ) +
        ((q : ℚ) - 1) * (Slow.card : ℚ) := by
    have h1 : (2 * G.edgeFinset.card : ℚ) ≤
        ((q + 1 : ℕ) : ℚ) * ((hmySq1 G q).card : ℚ) + (q : ℚ) * ((hmySq G q).card : ℚ) +
          ((q - 1 : ℕ) : ℚ) * (Slow.card : ℚ) := by
      exact_mod_cast (by omega : 2 * G.edgeFinset.card ≤
        (q + 1) * (hmySq1 G q).card + q * (hmySq G q).card + (q - 1) * Slow.card)
    rw [Nat.cast_sub hq1] at h1
    push_cast at h1
    exact h1
  have hcard_q : ((hmySq1 G q).card : ℚ) + ((hmySq G q).card : ℚ) + (Slow.card : ℚ) =
      (q : ℚ) ^ 2 + (q : ℚ) + 1 := by
    exact_mod_cast hcard_sum
  have hlin_id : ((q : ℚ) + 1) * ((hmySq1 G q).card : ℚ) + (q : ℚ) * ((hmySq G q).card : ℚ) +
      ((q : ℚ) - 1) * (Slow.card : ℚ) =
      2 * ((hmySq1 G q).card : ℚ) + ((hmySq G q).card : ℚ) +
      ((q : ℚ) - 1) * (((hmySq1 G q).card : ℚ) + ((hmySq G q).card : ℚ) + (Slow.card : ℚ)) := by
    ring
  rw [hcard_q] at hlin_id
  linarith [h2e, h2e_le, hlin_id, hbasic.2.2.2.2.1]

lemma hmy_sum_def_eq_one_mem_V1 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (hmax : ∀ v, G.degree v ≤ q + 1)
    {w : V} (hdw : G.degree w = q + 1)
    (hsum1 : ∑ z ∈ G.neighborFinset w, hmyDef G q z = 1) :
    w ∈ hmyV1 G q := by
  have hne0 : ∃ z0 ∈ G.neighborFinset w, 0 < hmyDef G q z0 := by
    by_contra h0; push Not at h0
    have : ∑ z ∈ G.neighborFinset w, hmyDef G q z = 0 :=
      Finset.sum_eq_zero fun z hz => Nat.eq_zero_of_le_zero (h0 z hz)
    omega
  rcases hne0 with ⟨z0, hz0, hz0_pos⟩
  have hz0_le1 : hmyDef G q z0 ≤ 1 := by
    have := Finset.single_le_sum (fun z _ => Nat.zero_le (hmyDef G q z)) hz0
    omega
  have hz0_eq1 : hmyDef G q z0 = 1 := by omega
  have hrest0 : ∀ z ∈ G.neighborFinset w, z ≠ z0 → hmyDef G q z = 0 := by
    intro z hz hne
    have hsum_er : ∑ y ∈ (G.neighborFinset w).erase z0, hmyDef G q y = 0 := by
      have := Finset.add_sum_erase (G.neighborFinset w) (hmyDef G q) hz0
      omega
    exact Finset.sum_eq_zero_iff.mp hsum_er z (mem_erase.mpr ⟨hne, hz⟩)
  have hdz0 : G.degree z0 = q := by
    have := hmax z0; unfold hmyDef at hz0_eq1; omega
  have hSq1_eq : G.neighborFinset w ∩ hmySq1 G q = (G.neighborFinset w).erase z0 := by
    ext z; simp only [mem_inter, mem_erase]
    constructor
    · rintro ⟨hz, hdz⟩
      have hdz' := (mem_filter.mp hdz).2
      refine ⟨?_, hz⟩; rintro rfl; omega
    · rintro ⟨hne, hz⟩; refine ⟨hz, mem_filter.mpr ⟨mem_univ z, ?_⟩⟩
      have hz00 := hrest0 z hz hne; have := hmax z; unfold hmyDef at hz00; omega
  have hSq_eq : G.neighborFinset w ∩ hmySq G q = {z0} := by
    ext z; simp only [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hz, hdz⟩
      have hdz' := (mem_filter.mp hdz).2
      by_contra hne; have := hrest0 z hz hne; unfold hmyDef at this; omega
    · rintro rfl; exact ⟨hz0, mem_filter.mpr ⟨mem_univ _, hdz0⟩⟩
  have hc1 : (G.neighborFinset w ∩ hmySq1 G q).card = q := by
    rw [hSq1_eq, card_erase_of_mem hz0, card_neighborFinset_eq_degree, hdw]; omega
  have hc2 : (G.neighborFinset w ∩ hmySq G q).card = 1 := by rw [hSq_eq, card_singleton]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ w, hdw⟩, hc1, hc2⟩

/-- HMY Claim 5.9: any `u ∈ S_q \ (B ∪ N(V₁^*))` has at least `(1 - ε - 3δ)q - (1 + 6/δ)`
neighbors in `V₂`. -/
private lemma hmy_claim_5_9_gen {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq1 : 1 ≤ q) {ε δ : ℚ} (_hδ_pos : 0 < δ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    (hB_le : ((hmyB G q δ).card : ℚ) ≤ 2 / δ)
    {u : V} (hu_Sq : u ∈ hmySq G q) (hu_nB : u ∉ hmyB G q δ)
    {k : ℕ} (hu_nNV1 : (G.neighborFinset u ∩ hmyV1star G q δ).card ≤ k) :
    (1 - ε - 3 * δ) * (q : ℚ) - (1 + 2 * (k : ℚ) + 6 / δ) ≤
      ((G.neighborFinset u ∩ hmyV2 G q δ).card : ℚ) := by
  have hu_deg : G.degree u = q := (mem_filter.mp hu_Sq).2
  let Su := G.neighborFinset u ∩ hmyS G q
  let SuStar := Su ∪ (G.neighborFinset u).filter (fun w => ∃ s ∈ Su, G.Adj w s)
  have hSu_lt : (Su.card : ℚ) < δ * (q : ℚ) := by
    by_contra hge; push Not at hge; exact hu_nB (mem_filter.mpr ⟨mem_univ u, hge⟩)
  have hSuStar_card : SuStar.card ≤ 2 * Su.card := by
    have hfilt_sub : (G.neighborFinset u).filter (fun w => ∃ s ∈ Su, G.Adj w s) ⊆
        Su.biUnion (fun s => G.neighborFinset u ∩ G.neighborFinset s) := by
      intro w hw
      rcases (mem_filter.mp hw).2 with ⟨s, hs, hws⟩
      exact mem_biUnion.mpr ⟨s, hs, mem_inter.mpr ⟨(mem_filter.mp hw).1,
        (mem_neighborFinset _ _ _).mpr hws.symm⟩⟩
    have hbi_le : (Su.biUnion (fun s =>
      G.neighborFinset u ∩ G.neighborFinset s)).card ≤ Su.card := by
      calc (Su.biUnion (fun s => G.neighborFinset u ∩ G.neighborFinset s)).card
          ≤ ∑ s ∈ Su, (G.neighborFinset u ∩ G.neighborFinset s).card := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ Su, 1 := Finset.sum_le_sum fun s hs => by
            have hus : u ≠ s := by
              intro h; rw [← h] at hs
              exact G.notMem_neighborFinset_self u (mem_inter.mp hs).1
            exact hfree u s hus
        _ = Su.card := by simp
    calc SuStar.card
        ≤ Su.card + ((G.neighborFinset u).filter (fun w => ∃ s ∈ Su, G.Adj w s)).card :=
          Finset.card_union_le _ _
      _ ≤ Su.card + (Su.biUnion (fun s => G.neighborFinset u ∩ G.neighborFinset s)).card :=
          Nat.add_le_add_left (Finset.card_le_card hfilt_sub) _
      _ ≤ Su.card + Su.card := Nat.add_le_add_left hbi_le _
      _ = 2 * Su.card := by omega
  -- Bound |N(u) ∩ V₁| ≤ k + |B|
  have hNV1_le_B : (G.neighborFinset u ∩ hmyV1 G q).card ≤ k + (hmyB G q δ).card := by
    have hsub : G.neighborFinset u ∩ hmyV1 G q ⊆
        (G.neighborFinset u ∩ hmyV1star G q δ) ∪
        (hmyB G q δ).biUnion (fun b => G.neighborFinset u ∩ G.neighborFinset b) := by
      intro w hw
      have hwN : w ∈ G.neighborFinset u := (mem_inter.mp hw).1
      have hwV1 : w ∈ hmyV1 G q := (mem_inter.mp hw).2
      by_cases hw_star : w ∈ hmyV1star G q δ
      · exact mem_union_left _ (mem_inter.mpr ⟨hwN, hw_star⟩)
      · have hndisj : ¬ Disjoint (G.neighborFinset w) (hmyB G q δ) := fun h =>
          hw_star (mem_filter.mpr ⟨hwV1, h⟩)
        rw [Finset.disjoint_left] at hndisj
        push Not at hndisj
        rcases hndisj with ⟨b, hbw, hbB⟩
        exact mem_union_right _ (mem_biUnion.mpr ⟨b, hbB, mem_inter.mpr ⟨hwN,
          (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hbw).symm⟩⟩)
    have hbi_le : ((hmyB G q δ).biUnion (fun b => G.neighborFinset u ∩ G.neighborFinset b)).card ≤
        (hmyB G q δ).card := by
      calc ((hmyB G q δ).biUnion (fun b => G.neighborFinset u ∩ G.neighborFinset b)).card
          ≤ ∑ b ∈ hmyB G q δ,
              (G.neighborFinset u ∩ G.neighborFinset b).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ hmyB G q δ, 1 := Finset.sum_le_sum fun b hb => by
            have hub : u ≠ b := fun h => hu_nB (h ▸ hb)
            exact hfree u b hub
        _ = (hmyB G q δ).card := by simp
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (G.neighborFinset u ∩ hmyV1star G q δ)
      ((hmyB G q δ).biUnion (fun b => G.neighborFinset u ∩ G.neighborFinset b))
    omega
  let U := (G.neighborFinset u \ hmyV1 G q) \ SuStar
  -- For w ∈ U: d(w) = q + 1, w ∉ V₁, and f(N(w) \ N[u]) = f(N(w)) - 1 ≥ 1
  -- with equality iff |N(w) ∩ S_{q+1}| = q - 1 and |N(w) ∩ S_q| = 2.
  let M := U.filter fun w =>
    (G.neighborFinset w ∩ hmySq1 G q).card = q - 1 ∧
    (G.neighborFinset w ∩ hmySq G q).card = 2
  have hdisj_U : (U : Set V).PairwiseDisjoint
      (fun w => G.neighborFinset w \ insert u (G.neighborFinset u)) := by
    intro w1 hw1 w2 hw2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [mem_sdiff, mem_neighborFinset] at hz1 hz2
    have hu12 : u ∈ G.neighborFinset w1 ∩ G.neighborFinset w2 :=
      mem_inter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp (mem_sdiff.mp
          hw1).1).1).symm,
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp (mem_sdiff.mp
          hw2).1).1).symm⟩
    have hz12 : z ∈ G.neighborFinset w1 ∩ G.neighborFinset w2 :=
      mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hz1.1, (mem_neighborFinset _ _ _).mpr hz2.1⟩
    have huz : u ≠ z := fun h => hz1.2 (h ▸ mem_insert_self u _)
    have := Finset.one_lt_card.mpr ⟨u, hu12, z, hz12, huz⟩
    have := hfree w1 w2 hne
    omega
  have hdisj_Su : Disjoint Su
      (U.biUnion (fun w => G.neighborFinset w \ insert u (G.neighborFinset u))) := by
    rw [Finset.disjoint_left]; intro s hs hbi
    rcases mem_biUnion.mp hbi with ⟨w, _, hsw⟩
    exact (mem_sdiff.mp hsw).2 (mem_insert_of_mem (mem_inter.mp hs).1)
  have hfw_eq : ∀ w ∈ U,
      ∑ z ∈ G.neighborFinset w \ insert u (G.neighborFinset u), hmyDef G q z + 1 =
      ∑ z ∈ G.neighborFinset w, hmyDef G q z := fun w hw => by
    have hwN : w ∈ G.neighborFinset u := (mem_sdiff.mp (mem_sdiff.mp hw).1).1
    have hw_nSuStar : w ∉ SuStar := (mem_sdiff.mp hw).2
    have hsub : G.neighborFinset w \ insert u (G.neighborFinset u) ⊆ G.neighborFinset w :=
      Finset.sdiff_subset
    rw [← Finset.sum_sdiff hsub]
    have hinter_eq : G.neighborFinset w \ (G.neighborFinset w \ insert u (G.neighborFinset u)) =
        G.neighborFinset w ∩ insert u (G.neighborFinset u) := by
      ext z; simp only [mem_sdiff, mem_inter]; tauto
    rw [hinter_eq]
    have hu_mem_w : u ∈ G.neighborFinset w ∩ insert u (G.neighborFinset u) :=
      mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hwN).symm,
        mem_insert_self u _⟩
    have heq_u : G.neighborFinset w ∩ insert u (G.neighborFinset u) = {u} ∪
        ((G.neighborFinset w ∩ G.neighborFinset u).erase u) := by
      ext z; simp only [mem_inter, mem_insert, mem_union, mem_singleton, mem_erase]
      constructor
      · rintro ⟨hzw, rfl | hzu⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h => G.notMem_neighborFinset_self u (h ▸ hzu), hzw, hzu⟩
      · rintro (rfl | ⟨_, hzw, hzu⟩)
        · exact ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hwN).symm, Or.inl
          rfl⟩
        · exact ⟨hzw, Or.inr hzu⟩
    have hzero : ∑ z ∈ (G.neighborFinset w ∩ G.neighborFinset u).erase u, hmyDef G q z = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hzw := (mem_inter.mp (mem_of_mem_erase hz)).1
      have hzu := (mem_inter.mp (mem_of_mem_erase hz)).2
      have hz_nS : z ∉ hmyS G q := fun hzS =>
        hw_nSuStar (mem_union_right _ (mem_filter.mpr
          ⟨hwN, z, mem_inter.mpr ⟨hzu, hzS⟩, (mem_neighborFinset _ _ _).mp hzw⟩))
      have hdz : G.degree z = q + 1 := by
        have := hmax z; by_contra hne; exact hz_nS (mem_filter.mpr ⟨mem_univ z, by omega⟩)
      unfold hmyDef; omega
    have hdisj_u : Disjoint ({u} : Finset V) ((G.neighborFinset w
      ∩ G.neighborFinset u).erase u) := by
      simp
    rw [heq_u, Finset.sum_union hdisj_u, hzero, add_zero, Finset.sum_singleton]
    have hfu : hmyDef G q u = 1 := by unfold hmyDef; omega
    rw [hfu, add_comm]
  have hfw_ge1 : ∀ w ∈ U,
      1 ≤ ∑ z ∈ G.neighborFinset w \ insert u (G.neighborFinset u), hmyDef G q z := fun w hw => by
    have hw_nSu : w ∉ Su := fun h => (mem_sdiff.mp hw).2 (mem_union_left _ h)
    have hwN : w ∈ G.neighborFinset u := (mem_sdiff.mp (mem_sdiff.mp hw).1).1
    have hw_nV1 : w ∉ hmyV1 G q := (mem_sdiff.mp (mem_sdiff.mp hw).1).2
    have hdw : G.degree w = q + 1 := by
      have := hmax w; by_contra hne
      exact hw_nSu (mem_inter.mpr ⟨hwN, mem_filter.mpr ⟨mem_univ w, by omega⟩⟩)
    have heq := hfw_eq w hw
    by_contra h0
    have hsum0 : ∑ z ∈ G.neighborFinset w \ insert u (G.neighborFinset u), hmyDef G q z = 0 := by
      omega
    rw [hsum0, zero_add] at heq
    exact hw_nV1 (hmy_sum_def_eq_one_mem_V1 G hmax hdw heq.symm)
  have hfw_ge2 : ∀ w ∈ U \ M,
      2 ≤ ∑ z ∈ G.neighborFinset w \ insert u (G.neighborFinset u), hmyDef G q z := fun w hw => by
    have hwU : w ∈ U := (mem_sdiff.mp hw).1
    have hw_nM : w ∉ M := (mem_sdiff.mp hw).2
    have hge1 := hfw_ge1 w hwU
    by_contra hlt2
    have heq1 : ∑ z ∈ G.neighborFinset w \ insert u (G.neighborFinset u), hmyDef G q z = 1 := by
      omega
    have hw_nSu : w ∉ Su := fun h => (mem_sdiff.mp hwU).2 (mem_union_left _ h)
    have hwN : w ∈ G.neighborFinset u := (mem_sdiff.mp (mem_sdiff.mp hwU).1).1
    have hw_nSuStar : w ∉ SuStar := (mem_sdiff.mp hwU).2
    have hdw : G.degree w = q + 1 := by
      have := hmax w; by_contra hne
      exact hw_nSu (mem_inter.mpr ⟨hwN, mem_filter.mpr ⟨mem_univ w, by omega⟩⟩)
    have hne0 : ∃ z0 ∈ G.neighborFinset w \ insert u (G.neighborFinset u), 0 < hmyDef G q z0 := by
      by_contra h0; push Not at h0
      have : ∑ z ∈ G.neighborFinset w \ insert u (G.neighborFinset u), hmyDef G q z = 0 :=
        Finset.sum_eq_zero fun z hz => Nat.eq_zero_of_le_zero (h0 z hz)
      omega
    rcases hne0 with ⟨z0, hz0_mem, hz0_pos⟩
    have hz0_le1 : hmyDef G q z0 ≤ 1 := by
      have := Finset.single_le_sum (fun z _ => Nat.zero_le (hmyDef G q z)) hz0_mem
      omega
    have hz0_eq1 : hmyDef G q z0 = 1 := by omega
    have hdz0 : G.degree z0 = q := by
      have := hmax z0; unfold hmyDef at hz0_eq1; omega
    have hrest0 : ∀ z ∈ G.neighborFinset w \ insert u (G.neighborFinset u),
        z ≠ z0 → hmyDef G q z = 0 := by
      intro z hz hne
      have hsum_er : ∑ y ∈ (G.neighborFinset w \ insert u (G.neighborFinset u)).erase z0,
          hmyDef G q y = 0 := by
        have := Finset.add_sum_erase (G.neighborFinset w \ insert u (G.neighborFinset u))
          (hmyDef G q) hz0_mem
        omega
      exact Finset.sum_eq_zero_iff.mp hsum_er z (mem_erase.mpr ⟨hne, hz⟩)
    have hall_deg : ∀ z ∈ G.neighborFinset w, z ≠ u → z ≠ z0 → G.degree z = q + 1 := by
      intro z hz hzu hzz0
      by_cases hzNu : z ∈ insert u (G.neighborFinset u)
      · rcases mem_insert.mp hzNu with rfl | hzuN
        · exact absurd rfl hzu
        · have hz_nS : z ∉ hmyS G q := fun hzS =>
            hw_nSuStar (mem_union_right _ (mem_filter.mpr
              ⟨hwN, z, mem_inter.mpr ⟨hzuN, hzS⟩, (mem_neighborFinset _ _ _).mp hz⟩))
          have := hmax z; by_contra hne; exact hz_nS (mem_filter.mpr ⟨mem_univ z, by omega⟩)
      · have hz00 := hrest0 z (mem_sdiff.mpr ⟨hz, hzNu⟩) hzz0
        have := hmax z; unfold hmyDef at hz00; omega
    have hu_in_w : u ∈ G.neighborFinset w := (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _
      _ _).mp hwN).symm
    have hz0_in_w : z0 ∈ G.neighborFinset w := (mem_sdiff.mp hz0_mem).1
    have hzu0 : u ≠ z0 := fun h => (mem_sdiff.mp hz0_mem).2 (h ▸ mem_insert_self u _)
    have hSq1_eq : G.neighborFinset w ∩ hmySq1 G q = ((G.neighborFinset w).erase u).erase z0 := by
      ext z; simp only [mem_inter, mem_erase]
      constructor
      · rintro ⟨hz, hdz⟩
        have hdz' := (mem_filter.mp hdz).2
        refine ⟨?_, ?_, hz⟩ <;> rintro rfl <;> omega
      · rintro ⟨hzz0, hzu, hz⟩; exact ⟨hz, mem_filter.mpr ⟨mem_univ z, hall_deg z hz hzu hzz0⟩⟩
    have hSq_eq : G.neighborFinset w ∩ hmySq G q = {u, z0} := by
      ext z; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hz, hdz⟩
        have hdz' := (mem_filter.mp hdz).2
        by_contra hne
        push Not at hne
        have := hall_deg z hz hne.1 hne.2
        omega
      · rintro (rfl | rfl)
        · exact ⟨hu_in_w, mem_filter.mpr ⟨mem_univ _, hu_deg⟩⟩
        · exact ⟨hz0_in_w, mem_filter.mpr ⟨mem_univ _, hdz0⟩⟩
    have hc1 : (G.neighborFinset w ∩ hmySq1 G q).card = q - 1 := by
      have hz0_er : z0 ∈ (G.neighborFinset w).erase u := mem_erase.mpr ⟨hzu0.symm, hz0_in_w⟩
      rw [hSq1_eq, card_erase_of_mem hz0_er, card_erase_of_mem hu_in_w,
        card_neighborFinset_eq_degree, hdw]
      omega
    have hc2 : (G.neighborFinset w ∩ hmySq G q).card = 2 := by
      rw [hSq_eq, Finset.card_pair hzu0]
    exact hw_nM (mem_filter.mpr ⟨hwU, hc1, hc2⟩)
  have hSu_sum : Su.card ≤ ∑ s ∈ Su, hmyDef G q s := by
    calc Su.card = ∑ _s ∈ Su, 1 := by simp
      _ ≤ ∑ s ∈ Su, hmyDef G q s := Finset.sum_le_sum fun s hs => by
          have := (mem_filter.mp (mem_inter.mp hs).2).2
          unfold hmyDef; omega
  have hU_sum : 2 * U.card - M.card ≤
      ∑ w ∈ U, ∑ z ∈ G.neighborFinset w \ insert u (G.neighborFinset u), hmyDef G q z := by
    have hM_sub : M ⊆ U := Finset.filter_subset _ _
    have hsplit := Finset.sum_sdiff hM_sub (f := fun w =>
      ∑ z ∈ G.neighborFinset w \ insert u (G.neighborFinset u), hmyDef G q z)
    have h1 : M.card ≤ ∑ w ∈ M,
        ∑ z ∈ G.neighborFinset w \ insert u (G.neighborFinset u), hmyDef G q z := by
      calc M.card = ∑ _w ∈ M, 1 := by simp
        _ ≤ ∑ w ∈ M, ∑ z ∈ G.neighborFinset w \ insert u (G.neighborFinset u), hmyDef G q z :=
            Finset.sum_le_sum fun w hw => hfw_ge1 w (hM_sub hw)
    have h2 : 2 * (U \ M).card ≤ ∑ w ∈ U \ M,
        ∑ z ∈ G.neighborFinset w \ insert u (G.neighborFinset u), hmyDef G q z := by
      calc 2 * (U \ M).card = ∑ _w ∈ U \ M, 2 := by simp [mul_comm]
        _ ≤ ∑ w ∈ U \ M, ∑ z ∈ G.neighborFinset w \ insert u (G.neighborFinset u), hmyDef G q z :=
            Finset.sum_le_sum hfw_ge2
    have hM_le : M.card ≤ U.card := Finset.card_le_card hM_sub
    have hdiff_c : (U \ M).card = U.card - M.card := Finset.card_sdiff_of_subset hM_sub
    omega
  have hbi_sum : ∑ w ∈ U, ∑ z ∈ G.neighborFinset w \ insert u (G.neighborFinset u), hmyDef G q z =
      ∑ z ∈ U.biUnion (fun w => G.neighborFinset w \ insert u (G.neighborFinset u)),
        hmyDef G q z := (Finset.sum_biUnion hdisj_U).symm
  have htotal : Su.card + (2 * U.card - M.card) ≤ ∑ v : V, hmyDef G q v := by
    calc Su.card + (2 * U.card - M.card)
        ≤ ∑ s ∈ Su, hmyDef G q s +
          ∑ z ∈ U.biUnion (fun w => G.neighborFinset w \ insert u (G.neighborFinset u)),
            hmyDef G q z := by omega
      _ = ∑ z ∈ Su ∪ U.biUnion (fun w => G.neighborFinset w \ insert u (G.neighborFinset u)),
            hmyDef G q z := (Finset.sum_union hdisj_Su).symm
      _ ≤ ∑ v : V, hmyDef G q v :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  -- Bound |U| ≥ q - |N(u) ∩ V₁| - |SuStar|
  have hU_card : q ≤ U.card + (G.neighborFinset u ∩ hmyV1 G q).card + SuStar.card := by
    have hsub : G.neighborFinset u ⊆ U ∪ (G.neighborFinset u ∩ hmyV1 G q) ∪ SuStar := by
      intro w hw
      by_cases hwS : w ∈ SuStar
      · exact mem_union_right _ hwS
      · by_cases hwV1 : w ∈ hmyV1 G q
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hw, hwV1⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw, hwV1⟩, hwS⟩))
    have hc := Finset.card_le_card hsub
    have h1 := Finset.card_union_le (U ∪ (G.neighborFinset u ∩ hmyV1 G q)) SuStar
    have h2 := Finset.card_union_le U (G.neighborFinset u ∩ hmyV1 G q)
    rw [card_neighborFinset_eq_degree, hu_deg] at hc
    omega
  -- Now bound |M \ N(B)| ≤ |N(u) ∩ V₂| and |M ∩ N(B)| ≤ |B|
  have hM_NB_le : (M.filter fun w => ¬ Disjoint (G.neighborFinset w) (hmyB G q δ)).card ≤
      (hmyB G q δ).card := by
    have hsub : M.filter (fun w => ¬ Disjoint (G.neighborFinset w) (hmyB G q δ)) ⊆
        (hmyB G q δ).biUnion (fun b => G.neighborFinset u ∩ G.neighborFinset b) := by
      intro w hw
      have hwM := (mem_filter.mp hw).1
      have hwN : w ∈ G.neighborFinset u := (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hwM).1).1).1
      have hndisj := (mem_filter.mp hw).2
      rw [Finset.disjoint_left] at hndisj; push Not at hndisj
      rcases hndisj with ⟨b, hbw, hbB⟩
      exact mem_biUnion.mpr ⟨b, hbB, mem_inter.mpr ⟨hwN,
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hbw).symm⟩⟩
    calc (M.filter fun w => ¬ Disjoint (G.neighborFinset w) (hmyB G q δ)).card
        ≤ ((hmyB G q δ).biUnion (fun b => G.neighborFinset u ∩ G.neighborFinset b)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ b ∈ hmyB G q δ, (G.neighborFinset u ∩ G.neighborFinset b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ hmyB G q δ, 1 := Finset.sum_le_sum fun b hb => by
          have hub : u ≠ b := fun h => hu_nB (h ▸ hb)
          exact hfree u b hub
      _ = (hmyB G q δ).card := by simp
  have hM_V2_sub : M.filter (fun w => Disjoint (G.neighborFinset w) (hmyB G q δ)) ⊆
      G.neighborFinset u ∩ hmyV2 G q δ := by
    intro w hw
    have hwM := (mem_filter.mp hw).1
    have hw_disj := (mem_filter.mp hw).2
    have hwU := (mem_filter.mp hwM).1
    have hwN : w ∈ G.neighborFinset u := (mem_sdiff.mp (mem_sdiff.mp hwU).1).1
    have hw_nSu : w ∉ Su := fun h => (mem_sdiff.mp hwU).2 (mem_union_left _ h)
    have hdw : G.degree w = q + 1 := by
      have := hmax w; by_contra hne
      exact hw_nSu (mem_inter.mpr ⟨hwN, mem_filter.mpr ⟨mem_univ w, by omega⟩⟩)
    exact mem_inter.mpr ⟨hwN, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ w, hdw⟩,
      hw_disj, (mem_filter.mp hwM).2⟩⟩
  have hM_le_V2_B : M.card ≤ (G.neighborFinset u ∩ hmyV2 G q δ).card + (hmyB G q δ).card := by
    have hpart : (M.filter fun w => Disjoint (G.neighborFinset w) (hmyB G q δ)).card +
        (M.filter fun w => ¬ Disjoint (G.neighborFinset w) (hmyB G q δ)).card = M.card :=
      Finset.card_filter_add_card_filter_not _
    have hle1 := Finset.card_le_card hM_V2_sub
    omega
  have hM_le_U : M.card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hnat_final : 2 * q ≤
      (G.neighborFinset u ∩ hmyV2 G q δ).card + 3 * (hmyB G q δ).card + 3 * Su.card +
        ∑ v : V, hmyDef G q v + 2 * k := by
    omega
  have hq_final : 2 * (q : ℚ) ≤
      ((G.neighborFinset u ∩ hmyV2 G q δ).card : ℚ) + 3 * ((hmyB G q δ).card : ℚ) +
        3 * (Su.card : ℚ) + (∑ v : V, hmyDef G q v : ℚ) + 2 * (k : ℚ) := by
    exact_mod_cast hnat_final
  have hq_dist : (1 - ε - 3 * δ) * (q : ℚ) - (1 + 2 * (k : ℚ) + 6 / δ) =
      (q : ℚ) - ε * (q : ℚ) - 3 * (δ * (q : ℚ)) - (1 + 2 * (k : ℚ) + 3 * (2 / δ)) := by ring
  linarith only [hq_final, hSu_lt, hB_le, hfV, hq_dist]

/-- HMY Claim 5.9: any `u ∈ S_q \ (B ∪ N(V₁^*))` has at least `(1 - ε - 3δ)q - (1 + 6/δ)`
neighbors in `V₂`. -/
lemma hmy_claim_5_9 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq1 : 1 ≤ q) {ε δ : ℚ} (_hδ_pos : 0 < δ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    (hB_le : ((hmyB G q δ).card : ℚ) ≤ 2 / δ)
    {u : V} (hu_Sq : u ∈ hmySq G q) (hu_nB : u ∉ hmyB G q δ)
    (hu_nNV1 : ∀ v ∈ hmyV1star G q δ, ¬ G.Adj u v) :
    (1 - ε - 3 * δ) * (q : ℚ) - (1 + 6 / δ) ≤
      ((G.neighborFinset u ∩ hmyV2 G q δ).card : ℚ) := by
  have hempty : (G.neighborFinset u ∩ hmyV1star G q δ).card ≤ 0 := by
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    exact hu_nNV1 v (mem_inter.mp hv).2 ((mem_neighborFinset _ _ _).mp (mem_inter.mp hv).1)
  have h := hmy_claim_5_9_gen hq1 _hδ_pos G hfree hmax hfV hB_le hu_Sq hu_nB hempty
  simpa using h

lemma hmy_claim_5_9_le1 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq1 : 1 ≤ q) {ε δ : ℚ} (_hδ_pos : 0 < δ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    (hB_le : ((hmyB G q δ).card : ℚ) ≤ 2 / δ)
    {u : V} (hu_Sq : u ∈ hmySq G q) (hu_nB : u ∉ hmyB G q δ)
    (hNV1 : (G.neighborFinset u ∩ hmyV1star G q δ).card ≤ 1) :
    (1 - ε - 3 * δ) * (q : ℚ) - (3 + 6 / δ) ≤
      ((G.neighborFinset u ∩ hmyV2 G q δ).card : ℚ) := by
  have h := hmy_claim_5_9_gen hq1 _hδ_pos G hfree hmax hfV hB_le hu_Sq hu_nB hNV1
  have h2 : (1 : ℚ) + 2 * ((1 : ℕ) : ℚ) + 6 / δ = 3 + 6 / δ := by norm_num
  rw [h2] at h
  exact h

/-- HMY Claim 5.10 + Definition 5.5: for `v ∈ V₂`, `G[N(v)]` consists of a matching of size `q/2`
and an isolated vertex `v₁ ∈ S_q` (while the other `S_q`-neighbor `v₂` has degree 1 in `G[N(v)]`),
and there is a unique vertex `vstar` outside `N[v] ∪ ⋃_{u ∈ N(v)} N(u)`. -/
lemma hmy_claim_5_10 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq2 : 2 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {δ : ℚ} (hδq : 2 < δ * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hR : OneIntersecting q (hmyR G q δ))
    {v : V} (hv : v ∈ hmyV2 G q δ) :
    v ∈ hmyA G q δ ∧
    ∃ v1 v2 vstar : V,
      v1 ∈ G.neighborFinset v ∩ hmySq G q ∧
      v2 ∈ G.neighborFinset v ∩ hmySq G q ∧
      v1 ≠ v2 ∧
      Disjoint (G.neighborFinset v1) (G.neighborFinset v) ∧
      (∀ u ∈ G.neighborFinset v, u ≠ v1 → (G.neighborFinset u ∩ G.neighborFinset v).card = 1) ∧
      (∀ u ∈ G.neighborFinset v, u ≠ v1 → u ≠ v2 → u ∈ hmyA G q δ) ∧
      vstar ∉ insert v (G.neighborFinset v) ∧
      (∀ u ∈ G.neighborFinset v, vstar ∉ G.neighborFinset u) ∧
      ((G.neighborFinset v).biUnion (fun u => G.neighborFinset u \ insert v (G.neighborFinset v)) =
        (Finset.univ \ insert v (G.neighborFinset v)).erase vstar) := by
  have hv_Sq1 : v ∈ hmySq1 G q := (mem_filter.mp hv).1
  have hv_deg : G.degree v = q + 1 := (mem_filter.mp hv_Sq1).2
  have hv_disj : Disjoint (G.neighborFinset v) (hmyB G q δ) := (mem_filter.mp hv).2.1
  have hv_c1 : (G.neighborFinset v ∩ hmySq1 G q).card = q - 1 := (mem_filter.mp hv).2.2.1
  have hv_c2 : (G.neighborFinset v ∩ hmySq G q).card = 2 := (mem_filter.mp hv).2.2.2
  have hN_nB : ∀ u ∈ G.neighborFinset v, u ∉ hmyB G q δ := fun u hu huB =>
    Finset.disjoint_left.mp hv_disj hu huB
  have hdisj_SS : Disjoint (G.neighborFinset v ∩ hmyS G q) (G.neighborFinset v ∩ hmySq1 G q) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    have := (mem_filter.mp (mem_inter.mp h1).2).2
    have := (mem_filter.mp (mem_inter.mp h2).2).2
    omega
  have hS_le2 : (G.neighborFinset v ∩ hmyS G q).card ≤ 2 := by
    have hc := Finset.card_le_card (Finset.union_subset
      (Finset.inter_subset_left : G.neighborFinset v ∩ hmyS G q ⊆ G.neighborFinset v)
      (Finset.inter_subset_left : G.neighborFinset v ∩ hmySq1 G q ⊆ G.neighborFinset v))
    rw [Finset.card_union_of_disjoint hdisj_SS, hv_c1, card_neighborFinset_eq_degree, hv_deg] at hc
    omega
  have hv_A : v ∈ hmyA G q δ := by
    refine mem_sdiff.mpr ⟨hv_Sq1, fun hvB => ?_⟩
    have hge := (mem_filter.mp hvB).2
    have hle : ((G.neighborFinset v ∩ hmyS G q).card : ℚ) ≤ 2 := by exact_mod_cast hS_le2
    linarith
  have hdisj_12 : Disjoint (G.neighborFinset v ∩ hmySq1 G q) (G.neighborFinset v ∩ hmySq G q) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    have := (mem_filter.mp (mem_inter.mp h1).2).2
    have := (mem_filter.mp (mem_inter.mp h2).2).2
    omega
  have hunion : (G.neighborFinset v ∩ hmySq1 G q) ∪ (G.neighborFinset v ∩ hmySq G q) =
      G.neighborFinset v := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) ?_
    rw [Finset.card_union_of_disjoint hdisj_12, hv_c1, hv_c2,
      card_neighborFinset_eq_degree, hv_deg]
    omega
  have hA_sub : ∀ u ∈ G.neighborFinset v ∩ hmySq1 G q, u ∈ hmyA G q δ := fun u hu =>
    mem_sdiff.mpr ⟨(mem_inter.mp hu).2, hN_nB u (mem_inter.mp hu).1⟩
  have hSq1_one : ∀ u ∈ G.neighborFinset v ∩ hmySq1 G q,
      (G.neighborFinset u ∩ G.neighborFinset v).card = 1 := by
    intro u hu
    have huA := hA_sub u hu
    have hne : G.neighborFinset u ≠ G.neighborFinset v := by
      intro heq
      have : u ∈ G.neighborFinset u := heq ▸ (mem_inter.mp hu).1
      exact G.notMem_neighborFinset_self u this
    exact hR.2 _ (mem_image.mpr ⟨u, huA, rfl⟩) _ (mem_image.mpr ⟨v, hv_A, rfl⟩) hne
  have hdeg_le1 : ∀ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := by
    intro u hu
    exact hfree u v ((mem_neighborFinset _ _ _).mp hu).ne'
  -- Induced subgraph H on N(v) has even degree sum and ≤ 1 per vertex
  let H : SimpleGraph (G.neighborFinset v) := G.induce (G.neighborFinset v : Set V)
  have hH_sum : ∑ u : G.neighborFinset v, H.degree u =
      ∑ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card := by
    have h1 : ∀ u : G.neighborFinset v, H.degree u =
        (G.neighborFinset u.1 ∩ G.neighborFinset v).card := fun ⟨u, hu⟩ => by
      rw [← card_neighborFinset_eq_degree]
      have himg : (H.neighborFinset ⟨u, hu⟩).image Subtype.val =
          G.neighborFinset u ∩ G.neighborFinset v := by
        ext z; simp only [mem_image, mem_neighborFinset, H, SimpleGraph.induce_adj, Subtype.exists,
          mem_inter]
        constructor
        · rintro ⟨w, hw, huw, rfl⟩; exact ⟨huw, hw⟩
        · rintro ⟨huz, hz⟩; exact ⟨z, hz, huz, rfl⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
    simp_rw [h1]
    exact Finset.sum_coe_sort (G.neighborFinset v)
      (fun u => (G.neighborFinset u ∩ G.neighborFinset v).card)
  have hsum_even : Even (∑ u ∈ G.neighborFinset v,
    (G.neighborFinset u ∩ G.neighborFinset v).card) := by
    rw [← hH_sum, H.sum_degrees_eq_twice_card_edges]; exact even_two_mul _
  -- Split sum over N(v) ∩ Sq1 (sum = q - 1, odd) and N(v) ∩ Sq (2 vertices)
  nth_rw 1 [← hunion] at hsum_even
  rw [Finset.sum_union hdisj_12] at hsum_even
  have hs1 : ∑ u ∈ G.neighborFinset v ∩ hmySq1 G q,
      (G.neighborFinset u ∩ G.neighborFinset v).card = q - 1 := by
    calc ∑ u ∈ G.neighborFinset v ∩ hmySq1 G q, (G.neighborFinset u ∩ G.neighborFinset v).card
        = ∑ _u ∈ G.neighborFinset v ∩ hmySq1 G q, 1 := Finset.sum_congr rfl hSq1_one
      _ = q - 1 := by simp [hv_c1]
  rw [hs1] at hsum_even
  obtain ⟨v1, v2, hv12, hpair_eq⟩ := Finset.card_eq_two.mp hv_c2
  have hs2 : ∑ u ∈ G.neighborFinset v ∩ hmySq G q,
      (G.neighborFinset u ∩ G.neighborFinset v).card =
      (G.neighborFinset v1 ∩ G.neighborFinset v).card +
      (G.neighborFinset v2 ∩ G.neighborFinset v).card := by
    rw [hpair_eq, Finset.sum_pair hv12]
  rw [hs2] at hsum_even
  have hv1_le := hdeg_le1 v1 (mem_inter.mp (hpair_eq ▸ mem_insert_self v1 _)).1
  have hv2_le := hdeg_le1 v2 (mem_inter.mp (hpair_eq ▸ mem_insert_of_mem (mem_singleton_self v2))).1
  -- Since q is even and q >= 2, q - 1 is odd, so one of v1, v2 has 0 and the other has 1!
  have h01 : ((G.neighborFinset v1 ∩ G.neighborFinset v).card = 0 ∧
      (G.neighborFinset v2 ∩ G.neighborFinset v).card = 1) ∨
      ((G.neighborFinset v1 ∩ G.neighborFinset v).card = 1 ∧
      (G.neighborFinset v2 ∩ G.neighborFinset v).card = 0) := by
    obtain ⟨m, rfl⟩ := hq_even
    obtain ⟨k, hk⟩ := hsum_even
    omega
  -- WLOG pick (iso, mate) from {v1, v2}
  have hex_iso : ∃ a b : V, a ∈ G.neighborFinset v ∩ hmySq G q ∧
      b ∈ G.neighborFinset v ∩ hmySq G q ∧ a ≠ b ∧
      (G.neighborFinset a ∩ G.neighborFinset v).card = 0 ∧
      (G.neighborFinset b ∩ G.neighborFinset v).card = 1 := by
    rcases h01 with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact ⟨v1, v2, hpair_eq ▸ mem_insert_self v1 _,
        hpair_eq ▸ mem_insert_of_mem (mem_singleton_self v2), hv12, h0, h1⟩
    · exact ⟨v2, v1, hpair_eq ▸ mem_insert_of_mem (mem_singleton_self v2),
        hpair_eq ▸ mem_insert_self v1 _, hv12.symm, h0, h1⟩
  rcases hex_iso with ⟨a, b, ha_mem, hb_mem, hab, ha0, hb1⟩
  have hsum_inter : ∑ u ∈ G.neighborFinset v,
      (G.neighborFinset u ∩ G.neighborFinset v).card = q := by
    nth_rw 1 [← hunion]
    rw [Finset.sum_union hdisj_12, hs1, hs2]; omega
  -- Now count |biUnion (N(u) \ N[v])| = q^2 - 2
  have hdisj_Nu : (G.neighborFinset v : Set V).PairwiseDisjoint
      (fun u => G.neighborFinset u \ insert v (G.neighborFinset v)) := by
    intro u1 hu1 u2 hu2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [mem_sdiff, mem_neighborFinset] at hz1 hz2
    have hv12 : v ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
      mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu1).symm,
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu2).symm⟩
    have hz12 : z ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
      mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hz1.1, (mem_neighborFinset _ _ _).mpr hz2.1⟩
    have hvz : v ≠ z := fun h => hz1.2 (h ▸ mem_insert_self v _)
    have := Finset.one_lt_card.mpr ⟨v, hv12, z, hz12, hvz⟩
    have := hfree u1 u2 hne
    omega
  have hNu_card : ∀ u ∈ G.neighborFinset v,
      (G.neighborFinset u \ insert v (G.neighborFinset v)).card =
        (G.degree u - 1) - (G.neighborFinset u ∩ G.neighborFinset v).card := fun u hu => by
    have hvu : v ∈ G.neighborFinset u :=
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu).symm
    have hsub : G.neighborFinset u ∩ insert v (G.neighborFinset v) =
        insert v (G.neighborFinset u ∩ G.neighborFinset v) := by
      ext z; simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨hz1, rfl | hz2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hz1, hz2⟩
      · rintro (rfl | ⟨hz1, hz2⟩)
        · exact ⟨hvu, Or.inl rfl⟩
        · exact ⟨hz1, Or.inr hz2⟩
    have hv_nmem : v ∉ G.neighborFinset u ∩ G.neighborFinset v := fun h =>
      G.loopless.irrefl v ((mem_neighborFinset _ _ _).mp (mem_inter.mp h).2)
    have hsd :=
        Finset.card_sdiff_add_card_inter (G.neighborFinset u) (insert v (G.neighborFinset v))
    rw [hsub, Finset.card_insert_of_notMem hv_nmem, card_neighborFinset_eq_degree] at hsd
    omega
  have hsum_deg : ∑ u ∈ G.neighborFinset v, (G.degree u - 1) = q ^ 2 + q - 2 := by
    rw [← hunion, Finset.sum_union hdisj_12]
    have d1 : ∑ u ∈ G.neighborFinset v ∩ hmySq1 G q, (G.degree u - 1) = (q - 1) * q := by
      have hc : ∀ u ∈ G.neighborFinset v ∩ hmySq1 G q, G.degree u - 1 = q := fun u hu => by
        have := (mem_filter.mp (mem_inter.mp hu).2).2; omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hv_c1, smul_eq_mul]
    have d2 : ∑ u ∈ G.neighborFinset v ∩ hmySq G q, (G.degree u - 1) = 2 * (q - 1) := by
      have hc : ∀ u ∈ G.neighborFinset v ∩ hmySq G q, G.degree u - 1 = q - 1 := fun u hu => by
        have := (mem_filter.mp (mem_inter.mp hu).2).2; omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hv_c2, smul_eq_mul]
    rw [d1, d2]
    have : (q - 1) * q + 2 * (q - 1) = q ^ 2 + q - 2 := by
      zify [show 1 ≤ q by omega, show 2 ≤ q ^ 2 + q by nlinarith only [hq2]]; ring
    exact this
  have hbi_card : ((G.neighborFinset v).biUnion
      (fun u => G.neighborFinset u \ insert v (G.neighborFinset v))).card = q ^ 2 - 2 := by
    rw [Finset.card_biUnion hdisj_Nu, Finset.sum_congr rfl hNu_card]
    have hsplit : ∑ u ∈ G.neighborFinset v,
        ((G.degree u - 1) - (G.neighborFinset u ∩ G.neighborFinset v).card) +
        ∑ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card =
        ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hle1 := hdeg_le1 u hu
      have hdu : q ≤ G.degree u := by
        have hu_u : u ∈ (G.neighborFinset v ∩ hmySq1 G q) ∪ (G.neighborFinset v ∩ hmySq G q) := by
          rw [hunion]; exact hu
        rcases mem_union.mp hu_u with h1 | h2
        · have := (mem_filter.mp (mem_inter.mp h1).2).2; omega
        · have := (mem_filter.mp (mem_inter.mp h2).2).2; omega
      omega
    omega
  have hsub_rest : (G.neighborFinset v).biUnion
      (fun u => G.neighborFinset u \ insert v (G.neighborFinset v)) ⊆
      Finset.univ \ insert v (G.neighborFinset v) := by
    intro z hz; rcases mem_biUnion.mp hz with ⟨u, _, hzu⟩
    exact mem_sdiff.mpr ⟨mem_univ z, (mem_sdiff.mp hzu).2⟩
  have hrest_card : (Finset.univ \ insert v (G.neighborFinset v)).card = q ^ 2 - 1 := by
    have hvn : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV,
      Finset.card_insert_of_notMem hvn, card_neighborFinset_eq_degree, hv_deg]
    have : 4 ≤ q ^ 2 := by nlinarith only [hq2]
    omega
  have hsdiff_card : ((Finset.univ \ insert v (G.neighborFinset v)) \
      (G.neighborFinset v).biUnion
        (fun u => G.neighborFinset u \ insert v (G.neighborFinset v))).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub_rest, hrest_card, hbi_card]
    have : 4 ≤ q ^ 2 := by nlinarith only [hq2]
    omega
  obtain ⟨vstar, hvstar_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hvstar_mem : vstar ∈ (Finset.univ \ insert v (G.neighborFinset v)) \
      (G.neighborFinset v).biUnion
        (fun u => G.neighborFinset u \ insert v (G.neighborFinset v)) := by
    rw [hvstar_eq]; simp
  have hvstar_nNv : vstar ∉ insert v (G.neighborFinset v) :=
    (mem_sdiff.mp (mem_sdiff.mp hvstar_mem).1).2
  have hvstar_nNu : ∀ u ∈ G.neighborFinset v, vstar ∉ G.neighborFinset u := by
    intro u hu hmem
    exact (mem_sdiff.mp hvstar_mem).2 (mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hmem, hvstar_nNv⟩⟩)
  have hab_eq : G.neighborFinset v ∩ hmySq G q = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact ha_mem
      · rw [mem_singleton.mp hz]; exact hb_mem
    · rw [Finset.card_pair hab, hv_c2]
  refine ⟨hv_A, a, b, vstar, ha_mem, hb_mem, hab,
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp ha0), ?_, ?_,
    hvstar_nNv, hvstar_nNu, ?_⟩
  · intro u hu hne
    by_cases hub : u = b
    · subst hub; exact hb1
    · have hu_u : u ∈ (G.neighborFinset v ∩ hmySq1 G q) ∪ (G.neighborFinset v ∩ hmySq G q) := by
        rw [hunion]; exact hu
      rcases mem_union.mp hu_u with h1 | h2
      · exact hSq1_one u h1
      · exfalso
        rw [hab_eq] at h2
        rcases mem_insert.mp h2 with rfl | h2'
        · exact hne rfl
        · exact hub (mem_singleton.mp h2')
  · intro u hu hua hub
    have hu_u : u ∈ (G.neighborFinset v ∩ hmySq1 G q) ∪ (G.neighborFinset v ∩ hmySq G q) := by
      rw [hunion]; exact hu
    rcases mem_union.mp hu_u with h1 | h2
    · exact hA_sub u h1
    · exfalso
      rw [hab_eq] at h2
      rcases mem_insert.mp h2 with rfl | h2'
      · exact hua rfl
      · exact hub (mem_singleton.mp h2')
  · ext z
    simp only [mem_erase, mem_sdiff, mem_univ, true_and]
    constructor
    · intro hz
      refine ⟨?_, (mem_sdiff.mp (hsub_rest hz)).2⟩
      rintro rfl
      rcases mem_biUnion.mp hz with ⟨u, hu, hzu⟩
      exact hvstar_nNu u hu (mem_sdiff.mp hzu).1
    · rintro ⟨hzne, hzn⟩
      by_contra hz_n
      have hz_in : z ∈ (Finset.univ \ insert v (G.neighborFinset v)) \
          (G.neighborFinset v).biUnion
            (fun u => G.neighborFinset u \ insert v (G.neighborFinset v)) :=
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, hzn⟩, hz_n⟩
      rw [hvstar_eq, mem_singleton] at hz_in
      exact hzne hz_in

/-- Type-I, Type-II, and `v⋆` data for `v ∈ V₂`, bundled for Section 5.2. -/
structure HmyV2Data {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ : ℚ) (v : V) where
  v1 : V
  v2 : V
  vstar : V
  hv1_mem : v1 ∈ G.neighborFinset v ∩ hmySq G q
  hv2_mem : v2 ∈ G.neighborFinset v ∩ hmySq G q
  hv12 : v1 ≠ v2
  hv1_iso : Disjoint (G.neighborFinset v1) (G.neighborFinset v)
  hmatch : ∀ u ∈ G.neighborFinset v, u ≠ v1 → (G.neighborFinset u ∩ G.neighborFinset v).card = 1
  hA_rest : ∀ u ∈ G.neighborFinset v, u ≠ v1 → u ≠ v2 → u ∈ hmyA G q δ
  hvstar_nNv : vstar ∉ insert v (G.neighborFinset v)
  hvstar_nNu : ∀ u ∈ G.neighborFinset v, vstar ∉ G.neighborFinset u
  hpart : (G.neighborFinset v).biUnion (fun u =>
    G.neighborFinset u \ insert v (G.neighborFinset v)) =
    (Finset.univ \ insert v (G.neighborFinset v)).erase vstar

noncomputable def HmyV2Data.get {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq2 : 2 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {δ : ℚ} (hδq : 2 < δ * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hR : OneIntersecting q (hmyR G q δ))
    {v : V} (hv : v ∈ hmyV2 G q δ) : HmyV2Data G q δ v :=
  let h := (hmy_claim_5_10 hq_even hq2 hV hδq G hfree hR hv).2
  { v1 := h.choose
    v2 := h.choose_spec.choose
    vstar := h.choose_spec.choose_spec.choose
    hv1_mem := h.choose_spec.choose_spec.choose_spec.1
    hv2_mem := h.choose_spec.choose_spec.choose_spec.2.1
    hv12 := h.choose_spec.choose_spec.choose_spec.2.2.1
    hv1_iso := h.choose_spec.choose_spec.choose_spec.2.2.2.1
    hmatch := h.choose_spec.choose_spec.choose_spec.2.2.2.2.1
    hA_rest := h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
    hvstar_nNv := h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
    hvstar_nNu := h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1
    hpart := h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2 }

def HmyV2Data.LvI {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {δ : ℚ} {v : V}
    (d : HmyV2Data G q δ v) : Finset V :=
  insert d.v1 (G.neighborFinset d.v1)

def HmyV2Data.LvII {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {δ : ℚ} {v : V}
    (d : HmyV2Data G q δ v) : Finset V :=
  insert d.vstar (G.neighborFinset d.v2)

/-- HMY Claim 5.11: sunflower cover and `|N ∩ LvI| + |N ∩ LvII| = 2` for every `N ∈ R`. -/
lemma hmy_claim_5_11 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (_hq_even : Even q) (hq2 : 2 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {δ : ℚ} (_hδq : 2 < δ * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hR : OneIntersecting q (hmyR G q δ))
    {v : V} (hv : v ∈ hmyV2 G q δ) (d : HmyV2Data G q δ v) :
    d.LvI.card = q + 1 ∧ d.LvII.card = q + 1 ∧
    d.LvI ∩ d.LvII = {v} ∧
    (d.LvI ∪ d.LvII ∪
      (((G.neighborFinset v).erase d.v1).erase d.v2).biUnion (fun u => G.neighborFinset u) =
      Finset.univ) ∧
    (∀ N ∈ hmyR G q δ, (N ∩ d.LvI).card + (N ∩ d.LvII).card = 2) := by
  have hv1_deg : G.degree d.v1 = q := (mem_filter.mp (mem_inter.mp d.hv1_mem).2).2
  have hv2_deg : G.degree d.v2 = q := (mem_filter.mp (mem_inter.mp d.hv2_mem).2).2
  have hLvI_card : d.LvI.card = q + 1 := by
    rw [HmyV2Data.LvI, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self d.v1),
      card_neighborFinset_eq_degree, hv1_deg]
  have hLvII_card : d.LvII.card = q + 1 := by
    have hns : d.vstar ∉ G.neighborFinset d.v2 :=
      d.hvstar_nNu d.v2 (mem_inter.mp d.hv2_mem).1
    rw [HmyV2Data.LvII, Finset.card_insert_of_notMem hns,
      card_neighborFinset_eq_degree, hv2_deg]
  have hv_in_I : v ∈ d.LvI := mem_insert_of_mem
    ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp d.hv1_mem).1).symm)
  have hv_in_II : v ∈ d.LvII := mem_insert_of_mem
    ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp d.hv2_mem).1).symm)
  have hI_inter_II : d.LvI ∩ d.LvII = {v} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hv_in_I, hv_in_II⟩, ?_⟩
    intro z hz
    by_contra hzv
    have hzI := (mem_inter.mp hz).1
    have hzII := (mem_inter.mp hz).2
    have hzv1 : z ≠ d.v1 := by
      rintro rfl
      rcases mem_insert.mp hzII with h | h
      · exact d.hvstar_nNv (h ▸ mem_insert_of_mem (mem_inter.mp d.hv1_mem).1)
      · exact Finset.disjoint_left.mp d.hv1_iso ((mem_neighborFinset _ _ _).mpr
        ((mem_neighborFinset _ _ _).mp
        h).symm)
          (mem_inter.mp d.hv2_mem).1
    have hzN1 : z ∈ G.neighborFinset d.v1 := by
      rcases mem_insert.mp hzI with rfl | h
      · exact absurd rfl hzv1
      · exact h
    have hzvstar : z ≠ d.vstar := by
      rintro rfl; exact d.hvstar_nNu d.v1 (mem_inter.mp d.hv1_mem).1 hzN1
    have hzN2 : z ∈ G.neighborFinset d.v2 := by
      rcases mem_insert.mp hzII with rfl | h
      · exact absurd rfl hzvstar
      · exact h
    have hv12 : v ∈ G.neighborFinset d.v1 ∩ G.neighborFinset d.v2 :=
      mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
        d.hv1_mem).1).symm,
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
          d.hv2_mem).1).symm⟩
    have hz12 : z ∈ G.neighborFinset d.v1 ∩ G.neighborFinset d.v2 :=
      mem_inter.mpr ⟨hzN1, hzN2⟩
    have := Finset.one_lt_card.mpr ⟨v, hv12, z, hz12, Ne.symm hzv⟩
    have := hfree d.v1 d.v2 d.hv12
    omega
  have huniv : d.LvI ∪ d.LvII ∪
      (((G.neighborFinset v).erase d.v1).erase d.v2).biUnion (fun u => G.neighborFinset u) =
      Finset.univ := by
    ext z
    simp only [mem_union, mem_biUnion, mem_erase, mem_univ, iff_true]
    by_cases hz_Nv : z ∈ insert v (G.neighborFinset v)
    · rcases mem_insert.mp hz_Nv with rfl | hzN
      · exact Or.inl (Or.inl hv_in_I)
      · by_cases hz1 : z = d.v1
        · subst hz1; exact Or.inl (Or.inl (mem_insert_self _ _))
        · have hpair := d.hmatch z hzN hz1
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hpair
          have hym : y ∈ G.neighborFinset z ∩ G.neighborFinset v := by rw [hy]; simp
          have hyN : y ∈ G.neighborFinset v := (mem_inter.mp hym).2
          have hy1 : y ≠ d.v1 := by
            rintro rfl
            exact Finset.disjoint_left.mp d.hv1_iso
              ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                hym).1).symm) hzN
          by_cases hy2 : y = d.v2
          · subst hy2
            exact Or.inl (Or.inr (mem_insert_of_mem
              ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                hym).1).symm)))
          · exact Or.inr ⟨y, ⟨hy2, hy1, hyN⟩,
              (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                hym).1).symm⟩
    · by_cases hzs : z = d.vstar
      · subst hzs; exact Or.inl (Or.inr (mem_insert_self _ _))
      · have hz_rest : z ∈ (Finset.univ \ insert v (G.neighborFinset v)).erase d.vstar :=
          mem_erase.mpr ⟨hzs, mem_sdiff.mpr ⟨mem_univ z, hz_Nv⟩⟩
        rw [← d.hpart] at hz_rest
        rcases mem_biUnion.mp hz_rest with ⟨u, huN, hzu⟩
        have hzu' : z ∈ G.neighborFinset u := (mem_sdiff.mp hzu).1
        by_cases hu1 : u = d.v1
        · subst hu1; exact Or.inl (Or.inl (mem_insert_of_mem hzu'))
        · by_cases hu2 : u = d.v2
          · subst hu2; exact Or.inl (Or.inr (mem_insert_of_mem hzu'))
          · exact Or.inr ⟨u, ⟨hu2, hu1, huN⟩, hzu'⟩
  have hsum2 : ∀ N ∈ hmyR G q δ, (N ∩ d.LvI).card + (N ∩ d.LvII).card = 2 := by
    intro N hN
    let Rrest := ((G.neighborFinset v).erase d.v1).erase d.v2
    have hdisj_I_II : Disjoint (d.LvI \ {v}) (d.LvII \ {v}) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      have := hI_inter_II ▸ mem_inter.mpr ⟨(mem_sdiff.mp h1).1, (mem_sdiff.mp h2).1⟩
      exact (mem_sdiff.mp h1).2 this
    -- If v ∈ N, then N = N(u) for some u ∈ Rrest (since N = N(x), x ∈ N(v) ∩ A ⊆ Rrest)
    by_cases hvN : v ∈ N
    · rcases mem_image.mp hN with ⟨x, hxA, rfl⟩
      have hxN : x ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _
        _).mp hvN).symm
      have hx_deg : G.degree x = q + 1 := (mem_filter.mp (mem_sdiff.mp hxA).1).2
      have hx1 : x ≠ d.v1 := fun h => by
        have := (mem_filter.mp (mem_inter.mp d.hv1_mem).2).2; rw [h] at hx_deg; omega
      have hx2 : x ≠ d.v2 := fun h => by
        have := (mem_filter.mp (mem_inter.mp d.hv2_mem).2).2; rw [h] at hx_deg; omega
      have hNI : G.neighborFinset x ∩ d.LvI = {v} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hvN, hv_in_I⟩, fun z hz => ?_⟩
        by_contra hzv
        rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hz1
        · exact Finset.disjoint_left.mp d.hv1_iso
            ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
              hz).1).symm) hxN
        · have hv1x : v ∈ G.neighborFinset d.v1 ∩ G.neighborFinset x :=
            mem_inter.mpr
              ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                d.hv1_mem).1).symm,
              hvN⟩
          have hz1x : z ∈ G.neighborFinset d.v1 ∩ G.neighborFinset x :=
            mem_inter.mpr ⟨hz1, (mem_inter.mp hz).1⟩
          have := Finset.one_lt_card.mpr ⟨v, hv1x, z, hz1x, Ne.symm hzv⟩
          have := hfree d.v1 x (Ne.symm hx1)
          omega
      have hNII : G.neighborFinset x ∩ d.LvII = {v} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hvN, hv_in_II⟩, fun z hz =>
          ?_⟩
        by_contra hzv
        rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hz2
        · exact d.hvstar_nNu x hxN (mem_inter.mp hz).1
        · have hv2x : v ∈ G.neighborFinset d.v2 ∩ G.neighborFinset x :=
            mem_inter.mpr
              ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                d.hv2_mem).1).symm,
              hvN⟩
          have hz2x : z ∈ G.neighborFinset d.v2 ∩ G.neighborFinset x :=
            mem_inter.mpr ⟨hz2, (mem_inter.mp hz).1⟩
          have := Finset.one_lt_card.mpr ⟨v, hv2x, z, hz2x, Ne.symm hzv⟩
          have := hfree d.v2 x (Ne.symm hx2)
          omega
      rw [hNI, hNII, Finset.card_singleton]
    · -- v ∉ N: N is covered by LvI, LvII,
      -- and {N(u) \ {v} : u ∈ Rrest} (all pairwise disjoint outside v!)
      have hRrest_card : Rrest.card = q - 1 := by
        have hv_deg : G.degree v = q + 1 := (mem_filter.mp (mem_filter.mp hv).1).2
        have hv2_er : d.v2 ∈ (G.neighborFinset v).erase d.v1 :=
          mem_erase.mpr ⟨d.hv12.symm, (mem_inter.mp d.hv2_mem).1⟩
        rw [Finset.card_erase_of_mem hv2_er, Finset.card_erase_of_mem (mem_inter.mp d.hv1_mem).1,
          card_neighborFinset_eq_degree, hv_deg]
        omega
      have hN_sub : N ⊆ (d.LvI ∪ d.LvII) ∪ Rrest.biUnion (fun u => G.neighborFinset u \ {v}) := by
        intro z hz
        have hzu : z ∈ Finset.univ := mem_univ z
        rw [← huniv] at hzu
        rcases mem_union.mp hzu with h | h
        · exact mem_union_left _ h
        · rcases mem_biUnion.mp h with ⟨u, hu, hzu'⟩
          exact mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hzu', fun heq =>
            hvN (mem_singleton.mp heq ▸ hz)⟩⟩)
      have hN_Nu : ∀ u ∈ Rrest, (N ∩ (G.neighborFinset u \ {v})).card = 1 := by
        intro u hu
        have hu1 := (mem_erase.mp (mem_of_mem_erase hu)).1
        have hu2 := (mem_erase.mp hu).1
        have huN := mem_of_mem_erase (mem_of_mem_erase hu)
        have huA := d.hA_rest u huN hu1 hu2
        have hNuR : G.neighborFinset u ∈ hmyR G q δ := mem_image.mpr ⟨u, huA, rfl⟩
        have hne : N ≠ G.neighborFinset u := fun heq =>
          hvN (heq ▸ (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp huN).symm)
        have h1 := hR.2 N hN (G.neighborFinset u) hNuR hne
        have heq_inter : N ∩ (G.neighborFinset u \ {v}) = N ∩ G.neighborFinset u := by
          ext z; simp only [mem_inter, mem_sdiff, mem_singleton]
          constructor
          · rintro ⟨hz1, hz2, _⟩; exact ⟨hz1, hz2⟩
          · rintro ⟨hz1, hz2⟩; exact ⟨hz1, hz2, fun heq => hvN (heq ▸ hz1)⟩
        rw [heq_inter, h1]
      -- Wait: can two distinct u1, u2 ∈ Rrest share a vertex in N ∩ (N(u) \ {v})? No, C₄-free!
      have hdisj_rest : (Rrest : Set V).PairwiseDisjoint (fun u => G.neighborFinset u \ {v}) := by
        intro u1 hu1 u2 hu2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have hv12 : v ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
          mem_inter.mpr
            ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase
              (mem_of_mem_erase
            hu1))).symm,
            (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase
              (mem_of_mem_erase
              hu2))).symm⟩
        have hz12 : z ∈ G.neighborFinset u1 ∩ G.neighborFinset u2 :=
          mem_inter.mpr ⟨(mem_sdiff.mp hz1).1, (mem_sdiff.mp hz2).1⟩
        have hvz : v ≠ z := fun h => (mem_sdiff.mp hz1).2 (mem_singleton.mpr h.symm)
        have := Finset.one_lt_card.mpr ⟨v, hv12, z, hz12, hvz⟩
        have := hfree u1 u2 hne
        omega
      -- Also N ∩ (LvI ∪ LvII) is disjoint from N ∩ (Rrest.biUnion (N(u) \ {v}))?
      -- Wait: could z ∈ N ∩ LvI ALSO be in N(u) for some u ∈ Rrest?
      -- NO! Because u ∈ Rrest has a partner u' ∈ N(v) \ {v1}, and if z ∈ N(u) ∩ N(v1), then z ∈
      -- N(v1) ∩ N(u),
      -- but v ∈ N(v1) ∩ N(u), so z = v (impossible since v ∉ N)!
      -- Wait: what if z = v1 ∈ N(u)? No, v1 is isolated in G[N(v)]!
      -- What if z ∈ N(u) ∩ N(v2)? Same, v ∈ N(v2) ∩ N(u), so z = v!
      -- What if z = vstar ∈ N(u)? Impossible by d.hvstar_nNu!
      have hdisj_N : Disjoint (N ∩ (d.LvI ∪ d.LvII))
          (N ∩ Rrest.biUnion (fun u => G.neighborFinset u \ {v})) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have hzN := (mem_inter.mp hz1).1
        have hzv : z ≠ v := fun h => hvN (h ▸ hzN)
        rcases mem_biUnion.mp (mem_inter.mp hz2).2 with ⟨u, hu, hzu⟩
        have hu1 := (mem_erase.mp (mem_of_mem_erase hu)).1
        have hu2 := (mem_erase.mp hu).1
        have huN := mem_of_mem_erase (mem_of_mem_erase hu)
        have hzuN := (mem_sdiff.mp hzu).1
        rcases mem_union.mp (mem_inter.mp hz1).2 with hzI | hzII
        · rcases mem_insert.mp hzI with rfl | hz1'
          · exact Finset.disjoint_left.mp d.hv1_iso
              ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hzuN).symm) huN
          · have hv1u : v ∈ G.neighborFinset d.v1 ∩ G.neighborFinset u :=
              mem_inter.mpr
                ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                  d.hv1_mem).1).symm,
                (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp huN).symm⟩
            have hz1u : z ∈ G.neighborFinset d.v1 ∩ G.neighborFinset u := mem_inter.mpr ⟨hz1', hzuN⟩
            have := Finset.one_lt_card.mpr ⟨v, hv1u, z, hz1u, hzv.symm⟩
            have := hfree d.v1 u (Ne.symm hu1)
            omega
        · rcases mem_insert.mp hzII with rfl | hz2'
          · exact d.hvstar_nNu u huN hzuN
          · have hv2u : v ∈ G.neighborFinset d.v2 ∩ G.neighborFinset u :=
              mem_inter.mpr
                ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                  d.hv2_mem).1).symm,
                (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp huN).symm⟩
            have hz2u : z ∈ G.neighborFinset d.v2 ∩ G.neighborFinset u := mem_inter.mpr ⟨hz2', hzuN⟩
            have := Finset.one_lt_card.mpr ⟨v, hv2u, z, hz2u, hzv.symm⟩
            have := hfree d.v2 u (Ne.symm hu2)
            omega
      have hN_eq : N = (N ∩ (d.LvI ∪ d.LvII)) ∪
          (N ∩ Rrest.biUnion (fun u => G.neighborFinset u \ {v})) := by
        ext z; simp only [mem_union, mem_inter]
        constructor
        · intro hz; rcases mem_union.mp (hN_sub hz) with h | h
          · rcases mem_union.mp h with h1 | h2
            · exact Or.inl ⟨hz, Or.inl h1⟩
            · exact Or.inl ⟨hz, Or.inr h2⟩
          · exact Or.inr ⟨hz, h⟩
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      have hN_card := hR.1 N hN
      have hbi_card : (N ∩ Rrest.biUnion (fun u => G.neighborFinset u \ {v})).card = q - 1 := by
        have heq_bi : N ∩ Rrest.biUnion (fun u => G.neighborFinset u \ {v}) =
            Rrest.biUnion (fun u => N ∩ (G.neighborFinset u \ {v})) := by
          ext z; simp only [mem_inter, mem_biUnion]; tauto
        have hdisj2 : (Rrest : Set V).PairwiseDisjoint (fun u => N ∩ (G.neighborFinset u \ {v})) :=
          fun a ha b hb hab => Finset.disjoint_of_subset_right Finset.inter_subset_right
            (Finset.disjoint_of_subset_left Finset.inter_subset_right (hdisj_rest ha hb hab))
        rw [heq_bi, Finset.card_biUnion hdisj2, Finset.sum_congr rfl hN_Nu,
          Finset.sum_const, hRrest_card, smul_eq_mul, mul_one]
      have hunion_card : (N ∩ (d.LvI ∪ d.LvII)).card = 2 := by
        have hc := congrArg Finset.card hN_eq
        rw [hN_card, Finset.card_union_of_disjoint hdisj_N, hbi_card] at hc
        omega
      have hdisj_N_I_II : Disjoint (N ∩ d.LvI) (N ∩ d.LvII) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have := hI_inter_II ▸ mem_inter.mpr ⟨(mem_inter.mp hz1).2, (mem_inter.mp hz2).2⟩
        exact hvN (mem_singleton.mp this ▸ (mem_inter.mp hz1).1)
      have heq_u : N ∩ (d.LvI ∪ d.LvII) = (N ∩ d.LvI) ∪ (N ∩ d.LvII) := by
        ext z; simp only [mem_inter, mem_union]; tauto
      rw [← Finset.card_union_of_disjoint hdisj_N_I_II, ← heq_u, hunion_card]
  exact ⟨hLvI_card, hLvII_card, hI_inter_II, huniv, hsum2⟩

/-- HMY Claim 5.12: if `u ∈ {d.v1, d.v2}` for `v ∈ V₂` is adjacent to `V₁^*`,
then `u = d.v1`, `d.LvI ∈ L`, and `v` is extendable. -/
lemma hmy_claim_5_12 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {δ : ℚ} (hδq : 2 < δ * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hR : OneIntersecting q (hmyR G q δ))
    {v : V} (hv : v ∈ hmyV2 G q δ) (d : HmyV2Data G q δ v)
    {u : V} (hu : u = d.v1 ∨ u = d.v2)
    (hw : ∃ w ∈ hmyV1star G q δ, G.Adj w u) :
    u = d.v1 ∧ d.LvI ∈ hmyL G q δ ∧
      OneIntersecting q (hmyR G q δ ∪ {d.LvI, d.LvII}) := by
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  have hδq1 : 1 < δ * (q : ℚ) := by linarith
  have h58 := hmy_claim_5_8 hq_even hq4 hV hδq1 G hfree hR
  have h57 := hmy_claim_5_7 hq_even hq4 hV hδq1 G hfree hR
  have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hv d
  have hu_Sq : u ∈ hmySq G q := by
    rcases hu with rfl | rfl
    · exact (mem_inter.mp d.hv1_mem).2
    · exact (mem_inter.mp d.hv2_mem).2
  have hu_L : insert u (G.neighborFinset u) ∈ hmyL G q δ :=
    mem_image.mpr ⟨u, mem_filter.mpr ⟨hu_Sq, hw⟩, rfl⟩
  have hu_eq : u = d.v1 := by
    rcases hu with rfl | rfl
    · rfl
    · exfalso
      have hv2N : d.v2 ∈ G.neighborFinset v := (mem_inter.mp d.hv2_mem).1
      obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp (d.hmatch d.v2 hv2N d.hv12.symm)
      have hu'm : u' ∈ G.neighborFinset d.v2 ∩ G.neighborFinset v := by rw [hu']; simp
      have hu'N : u' ∈ G.neighborFinset v := (mem_inter.mp hu'm).2
      have hu'1 : u' ≠ d.v1 := by
        rintro rfl
        exact Finset.disjoint_left.mp d.hv1_iso
          ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
            hu'm).1).symm) hv2N
      have hu'2 : u' ≠ d.v2 := ((mem_neighborFinset _ _ _).mp (mem_inter.mp hu'm).1).ne'
      have hu'A := d.hA_rest u' hu'N hu'1 hu'2
      have hu'R : G.neighborFinset u' ∈ hmyR G q δ := mem_image.mpr ⟨u', hu'A, rfl⟩
      have hne : G.neighborFinset u' ≠ insert d.v2 (G.neighborFinset d.v2) := fun heq =>
        Finset.disjoint_left.mp h57.1 hu'R (heq ▸ hu_L)
      have h1 := h58.2 _ (mem_union_left _ hu'R) _ (mem_union_right _ hu_L) hne
      have hv2_in : d.v2 ∈ G.neighborFinset u' ∩ insert d.v2 (G.neighborFinset d.v2) :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
          hu'm).1).symm,
          mem_insert_self _ _⟩
      have hv_in : v ∈ G.neighborFinset u' ∩ insert d.v2 (G.neighborFinset d.v2) :=
        mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hu'N).symm,
          mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp
            hv2N).symm)⟩
      have hv2_ne_v : d.v2 ≠ v := ((mem_neighborFinset _ _ _).mp hv2N).ne'
      have := Finset.one_lt_card.mpr ⟨d.v2, hv2_in, v, hv_in, hv2_ne_v⟩
      omega
  subst hu_eq
  have hLvI_L : d.LvI ∈ hmyL G q δ := hu_L
  have hRLvI : OneIntersecting q (hmyR G q δ ∪ {d.LvI}) := by
    refine ⟨fun f hf => ?_, fun f1 hf1 f2 hf2 hne => ?_⟩
    · rcases mem_union.mp hf with h | h
      · exact h58.1 f (mem_union_left _ h)
      · rw [mem_singleton.mp h]; exact h511.1
    · have hf1' : f1 ∈ hmyR G q δ ∪ hmyL G q δ := by
        rcases mem_union.mp hf1 with h | h
        · exact mem_union_left _ h
        · rw [mem_singleton.mp h]; exact mem_union_right _ hLvI_L
      have hf2' : f2 ∈ hmyR G q δ ∪ hmyL G q δ := by
        rcases mem_union.mp hf2 with h | h
        · exact mem_union_left _ h
        · rw [mem_singleton.mp h]; exact mem_union_right _ hLvI_L
      exact h58.2 f1 hf1' f2 hf2' hne
  -- Apply hmy_lemma_2_5 with H = R ∪ {LvI} and F = {LvII}
  have heq_union : hmyR G q δ ∪ {d.LvI, d.LvII} = (hmyR G q δ ∪ {d.LvI}) ∪ {d.LvII} := by
    ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
  refine ⟨rfl, hLvI_L, ?_⟩
  rw [heq_union]
  refine hmy_lemma_2_5 hq1 hV hRLvI (fun f hf => by rw [mem_singleton.mp hf]; exact h511.2.1) ?_
  intro f hf
  rw [mem_singleton.mp hf]
  -- Enumerate {LvI} ∪ {N(z) : z ∈ N(v) \ {v1, v2}} (size 1 + (q - 1) = q)
  let Rrest := ((G.neighborFinset v).erase d.v1).erase d.v2
  have hv_deg : G.degree v = q + 1 := (mem_filter.mp (mem_filter.mp hv).1).2
  have hRrest_card : Rrest.card = q - 1 := by
    have hv2_er : d.v2 ∈ (G.neighborFinset v).erase d.v1 :=
      mem_erase.mpr ⟨d.hv12.symm, (mem_inter.mp d.hv2_mem).1⟩
    rw [Finset.card_erase_of_mem hv2_er, Finset.card_erase_of_mem (mem_inter.mp d.hv1_mem).1,
      card_neighborFinset_eq_degree, hv_deg]
    omega
  let e := Rrest.equivFin
  let hs : Fin q → Finset V := fun i =>
    if hi : i.1 < q - 1 then G.neighborFinset (e.symm ⟨i.1, by rw [hRrest_card]; exact hi⟩).1
    else d.LvI
  refine ⟨hs, v, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.1 < q - 1
    · simp only [hs, dite_eq_left hi]
      have hz := (e.symm ⟨i.1, by rw [hRrest_card]; exact hi⟩).2
      exact mem_union_left _ (mem_image.mpr ⟨_, d.hA_rest _
        (mem_of_mem_erase (mem_of_mem_erase hz))
        (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1, rfl⟩)
    · simp only [hs, dite_eq_right hi]; exact mem_union_right _ (mem_singleton_self _)
  · have huniv := h511.2.2.2.1
    ext x; simp only [mem_union, mem_biUnion, mem_univ, true_and, iff_true]
    have hx := huniv ▸ mem_univ x
    rcases mem_union.mp hx with hI_II | hxR
    · rcases mem_union.mp hI_II with hxI | hxII
      · right; refine ⟨⟨q - 1, by omega⟩, ?_⟩
        simp only [hs, dite_eq_right (lt_irrefl (q - 1))]; exact hxI
      · left; exact hxII
    · rcases mem_biUnion.mp hxR with ⟨z, hz, hxz⟩
      let idx := (e ⟨z, hz⟩).1
      have hidx : idx < q - 1 := by rw [← hRrest_card]; exact (e ⟨z, hz⟩).2
      right; refine ⟨⟨idx, by omega⟩, ?_⟩
      simp only [hs, dite_eq_left hidx]
      have heq_z : (e.symm ⟨idx, by rw [hRrest_card]; exact hidx⟩) = ⟨z, hz⟩ := by
        simp [idx]
      rw [heq_z]; exact hxz
  · exact mem_insert_of_mem
      ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
        d.hv2_mem).1).symm)
  · intro i
    by_cases hi : i.1 < q - 1
    · simp only [hs, dite_eq_left hi]
      have hz := (e.symm ⟨i.1, by rw [hRrest_card]; exact hi⟩).2
      exact (mem_neighborFinset _ _ _).mpr
        ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase (mem_of_mem_erase hz))).symm
    · simp only [hs, dite_eq_right hi]
      exact mem_insert_of_mem
        ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
          d.hv1_mem).1).symm)
  · intro x hxII hx_all
    have hxI := hx_all ⟨q - 1, by omega⟩
    simp only [hs, dite_eq_right (lt_irrefl (q - 1))] at hxI
    have hmem : x ∈ d.LvI ∩ d.LvII := mem_inter.mpr ⟨hxI, hxII⟩
    rw [h511.2.2.1, mem_singleton] at hmem
    exact hmem

private lemma hmy_claim_5_13_hex_a {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {δ : ℚ} (hδq : 2 < δ * (q : ℚ)) (hδq1 : 1 < δ * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hR : OneIntersecting q (hmyR G q δ))
    {v : V} (hv : v ∈ hmyV2 G q δ) (d : HmyV2Data G q δ v)
    (h511 : d.LvI.card = q + 1 ∧ d.LvII.card = q + 1 ∧ d.LvI ∩ d.LvII = {v} ∧
      (d.LvI ∪ d.LvII ∪ (((G.neighborFinset v).erase d.v1).erase d.v2).biUnion
        (fun u => G.neighborFinset u) = Finset.univ) ∧
      ∀ N ∈ hmyR G q δ, (N ∩ d.LvI).card + (N ∩ d.LvII).card = 2)
    (h58 : OneIntersecting q (hmyR G q δ ∪ hmyL G q δ))
    (hno : ∀ N ∈ hmyR G q δ, (N ∩ d.LvI).card ≠ 2)
    {c : V} (hNc0 : (G.neighborFinset c ∩ d.LvI).card = 0)
    (hNc2 : (G.neighborFinset c ∩ d.LvII).card = 2)
    (hvstar_c : d.vstar ∈ G.neighborFinset c)
    {u2 : V} (hu2_eq : G.neighborFinset d.v2 ∩ G.neighborFinset v = {u2})
    (hu2_v2 : u2 ∈ G.neighborFinset d.v2) (hu2_v : u2 ∈ G.neighborFinset v)
    {b : V} (hbN : b ∈ G.neighborFinset c) (hb_star : b ∈ hmyV1star G q δ)
    (hb_n1 : ¬ G.Adj b d.v1) (hb_n2 : ¬ G.Adj b d.v2)
    (hb_nv : ¬ G.Adj b v) (hb_ns : ¬ G.Adj b d.vstar) :
    ∃ a ∈ G.neighborFinset d.v1 ∩ hmySq G q, G.Adj b a := by
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  have hbV1 : b ∈ hmyV1 G q := (mem_filter.mp hb_star).1
  obtain ⟨s_b, hs_b_inter, hs_b_disj, hs_b_rest⟩ :=
    hmy_V1star_isolated hq_even hq1 hV hδq1 G hfree hR hb_star
  have hb_A : b ∈ hmyA G q δ := by
    have hb_Sq1 : b ∈ hmySq1 G q := (mem_filter.mp hbV1).1
    have hb_nB : b ∉ hmyB G q δ := fun hbB => by
      have hb_deg : G.degree b = q + 1 := (mem_filter.mp hb_Sq1).2
      have hSq1 : (G.neighborFinset b ∩ hmySq1 G q).card = q := (mem_filter.mp hbV1).2.1
      have hdisj_SS : Disjoint (G.neighborFinset b ∩ hmyS G q) (G.neighborFinset b
        ∩ hmySq1 G q) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        have := (mem_filter.mp (mem_inter.mp h1).2).2
        have := (mem_filter.mp (mem_inter.mp h2).2).2; omega
      have hS_le1 : (G.neighborFinset b ∩ hmyS G q).card ≤ 1 := by
        have hc := Finset.card_le_card (Finset.union_subset
          (Finset.inter_subset_left : G.neighborFinset b ∩ hmyS G q ⊆ G.neighborFinset b)
          (Finset.inter_subset_left : G.neighborFinset b ∩ hmySq1 G q ⊆ G.neighborFinset b))
        rw [Finset.card_union_of_disjoint hdisj_SS, hSq1, card_neighborFinset_eq_degree,
          hb_deg] at hc
        omega
      have hge := (mem_filter.mp hbB).2
      have hle : ((G.neighborFinset b ∩ hmyS G q).card : ℚ) ≤ 1 := by exact_mod_cast hS_le1
      linarith
    exact mem_sdiff.mpr ⟨hb_Sq1, hb_nB⟩
  have hbv_ne : G.neighborFinset b ≠ G.neighborFinset v := fun heq => by
    have hv_deg : G.degree v = q + 1 := (mem_filter.mp (mem_filter.mp hv).1).2
    have hv_pos : (((G.neighborFinset v).erase d.v1).erase d.v2).Nonempty := by
      rw [← Finset.card_pos]
      have hv2_er : d.v2 ∈ (G.neighborFinset v).erase d.v1 :=
        mem_erase.mpr ⟨d.hv12.symm, (mem_inter.mp d.hv2_mem).1⟩
      rw [Finset.card_erase_of_mem hv2_er, Finset.card_erase_of_mem (mem_inter.mp d.hv1_mem).1,
        card_neighborFinset_eq_degree, hv_deg]
      omega
    obtain ⟨w, hw⟩ := hv_pos
    have hwv : w ∈ G.neighborFinset v := mem_of_mem_erase (mem_of_mem_erase hw)
    have hwb : w ∈ G.neighborFinset b := heq ▸ hwv
    -- wait: w ∈ N(b) ∩ N(v) doesn't contradict anything, wait: v ∈ N(d.v1) ∩ N(v)? No, d.v1 ∈
    -- N(v)!
    have h1b : d.v1 ∈ G.neighborFinset b := heq ▸ (mem_inter.mp d.hv1_mem).1
    exact hb_n1 ((mem_neighborFinset _ _ _).mp h1b)
  have hNbv := hR.2 _ (mem_image.mpr ⟨b, hb_A, rfl⟩) _
    (mem_image.mpr ⟨v, (hmy_claim_5_10 hq_even hq2 hV hδq G hfree hR hv).1, rfl⟩) hbv_ne
  obtain ⟨vi, hvi_eq⟩ := Finset.card_eq_one.mp hNbv
  have hvim : vi ∈ G.neighborFinset b ∩ G.neighborFinset v := by rw [hvi_eq]; simp
  have hvi_b : vi ∈ G.neighborFinset b := (mem_inter.mp hvim).1
  have hvi_v : vi ∈ G.neighborFinset v := (mem_inter.mp hvim).2
  have hvi1 : vi ≠ d.v1 := fun h => hb_n1 ((mem_neighborFinset _ _ _).mp (h ▸ hvi_b))
  have hvi2 : vi ≠ d.v2 := fun h => hb_n2 ((mem_neighborFinset _ _ _).mp (h ▸ hvi_b))
  let N2 := G.neighborFinset d.v2 \ insert v (G.neighborFinset v)
  have hN2_card : N2.card = q - 2 := by
    have hv2_deg : G.degree d.v2 = q := (mem_filter.mp (mem_inter.mp d.hv2_mem).2).2
    have hv2_v : v ∈ G.neighborFinset d.v2 :=
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
        d.hv2_mem).1).symm
    have hv2_pair := d.hmatch d.v2 (mem_inter.mp d.hv2_mem).1 d.hv12.symm
    have hsub : G.neighborFinset d.v2 ∩ insert v (G.neighborFinset v) =
        insert v (G.neighborFinset d.v2 ∩ G.neighborFinset v) := by
      ext z; simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨hz2, rfl | hzv⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hz2, hzv⟩
      · rintro (rfl | ⟨hz2, hzv⟩)
        · exact ⟨hv2_v, Or.inl rfl⟩
        · exact ⟨hz2, Or.inr hzv⟩
    have hv_nmem : v ∉ G.neighborFinset d.v2 ∩ G.neighborFinset v := fun h =>
      G.loopless.irrefl v ((mem_neighborFinset _ _ _).mp (mem_inter.mp h).2)
    have hsd := Finset.card_sdiff_add_card_inter (G.neighborFinset d.v2)
      (insert v (G.neighborFinset v))
    rw [hsub, Finset.card_insert_of_notMem hv_nmem, hv2_pair,
      card_neighborFinset_eq_degree, hv2_deg] at hsd
    have : (G.neighborFinset d.v2 \ insert v (G.neighborFinset v)).card = q - 2 := by omega
    exact this
  let Hit := (insert u2 N2).biUnion (fun z => G.neighborFinset b ∩ G.neighborFinset z)
  have hHit_le : Hit.card ≤ q - 1 := by
    dsimp only [Hit]
    calc ((insert u2 N2).biUnion (fun z => G.neighborFinset b ∩ G.neighborFinset z)).card
        ≤ ∑ z ∈ insert u2 N2, (G.neighborFinset b ∩ G.neighborFinset z).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ insert u2 N2, 1 := Finset.sum_le_sum fun z hz => by
          refine hfree b z ?_
          rintro rfl
          rcases mem_insert.mp hz with h | h
          · exact hb_nv ((mem_neighborFinset _ _ _).mp (h ▸ hu2_v)).symm
          · exact hb_n2 ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp h).1).symm
      _ = (insert u2 N2).card := by simp
      _ ≤ N2.card + 1 := Finset.card_insert_le _ _
      _ = q - 1 := by omega
  have hb_deg : G.degree b = q + 1 := (mem_filter.mp (mem_filter.mp hbV1).1).2
  have hrem_ne : ((G.neighborFinset b).erase vi \ Hit).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := card_sdiff_ge_sub ((G.neighborFinset b).erase vi) Hit
    rw [card_erase_of_mem hvi_b, card_neighborFinset_eq_degree, hb_deg] at h1
    omega
  obtain ⟨a, ha_mem⟩ := hrem_ne
  have ha_b : a ∈ G.neighborFinset b := mem_of_mem_erase (mem_sdiff.mp ha_mem).1
  have ha_ne_vi : a ≠ vi := (mem_erase.mp (mem_sdiff.mp ha_mem).1).1
  have ha_nHit : a ∉ Hit := (mem_sdiff.mp ha_mem).2
  have ha_nN2u2 : ∀ z ∈ insert u2 N2, ¬ G.Adj a z := fun z hz haz =>
    ha_nHit (mem_biUnion.mpr ⟨z, hz, mem_inter.mpr ⟨ha_b, (mem_neighborFinset _ _ _).mpr
      haz.symm⟩⟩)
  have ha_nNv : a ∉ insert v (G.neighborFinset v) := by
    intro hm
    rcases mem_insert.mp hm with rfl | hav
    · exact hb_nv ((mem_neighborFinset _ _ _).mp ha_b)
    · have : a ∈ G.neighborFinset b ∩ G.neighborFinset v := mem_inter.mpr ⟨ha_b, hav⟩
      rw [hvi_eq, mem_singleton] at this
      exact ha_ne_vi this
  have hac_ne : a ≠ c := by
    intro hac
    rw [hac] at ha_nN2u2
    have hsub : G.neighborFinset c ∩ d.LvII ⊆ {d.vstar} := by
      intro z hz
      rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hz2
      · exact mem_singleton_self _
      · exfalso
        have hzc := (mem_inter.mp hz).1
        by_cases hzv : z ∈ insert v (G.neighborFinset v)
        · rcases mem_insert.mp hzv with hzv_eq | hzv'
          · have hv_in : v ∈ G.neighborFinset c ∩ d.LvI :=
              mem_inter.mpr ⟨hzv_eq ▸ hzc, mem_insert_of_mem
                ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp
                  (mem_inter.mp d.hv1_mem).1).symm)⟩
            have := Finset.card_pos.mpr ⟨v, hv_in⟩; omega
          · have hzu2 : z ∈ G.neighborFinset d.v2 ∩ G.neighborFinset v := mem_inter.mpr ⟨hz2,
            hzv'⟩
            rw [hu2_eq, mem_singleton] at hzu2
            exact ha_nN2u2 u2 (mem_insert_self _ _) (hzu2 ▸ (mem_neighborFinset _ _ _).mp hzc)
        · exact ha_nN2u2 z (mem_insert_of_mem (mem_sdiff.mpr ⟨hz2, hzv⟩))
            ((mem_neighborFinset _ _ _).mp hzc)
    have hc2 := Finset.card_le_card hsub
    rw [card_singleton] at hc2
    omega
  have ha_vstar_n : ¬ G.Adj a d.vstar := by
    intro has
    have hbd_ne : b ≠ d.vstar := fun h =>
      d.hvstar_nNu vi hvi_v
        ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (h ▸ hvi_b)).symm)
    have hsub : {b, d.vstar} ⊆ G.neighborFinset a ∩ G.neighborFinset c := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp
        ha_b).symm, hbN⟩
      · rw [mem_singleton.mp hz']
        exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr has, hvstar_c⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hbd_ne] at hc
    have := hfree a c hac_ne
    omega
  have ha_LvII_disj : G.neighborFinset a ∩ d.LvII = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hz2
    · exact ha_vstar_n ((mem_neighborFinset _ _ _).mp (mem_inter.mp hz).1)
    · have hza := (mem_inter.mp hz).1
      by_cases hzv : z ∈ insert v (G.neighborFinset v)
      · rcases mem_insert.mp hzv with rfl | hzv'
        · exact ha_nNv (mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr
            ((mem_neighborFinset _ _ _).mp hza).symm))
        · have hzu2 : z ∈ G.neighborFinset d.v2 ∩ G.neighborFinset v := mem_inter.mpr ⟨hz2, hzv'⟩
          rw [hu2_eq, mem_singleton] at hzu2
          exact ha_nN2u2 u2 (mem_insert_self _ _) (hzu2 ▸ (mem_neighborFinset _ _ _).mp hza)
      · exact ha_nN2u2 z (mem_insert_of_mem (mem_sdiff.mpr ⟨hz2, hzv⟩))
          ((mem_neighborFinset _ _ _).mp hza)
  have ha_eq_sb : a = s_b := by
    by_contra hne
    have ha_Sq1 : a ∈ hmySq1 G q := (mem_sdiff.mp (hs_b_rest a ha_b hne).1).1
    have ha_nB : a ∉ hmyB G q δ := fun haB =>
      Finset.disjoint_left.mp (mem_filter.mp hb_star).2 ha_b haB
    have ha_A : a ∈ hmyA G q δ := mem_sdiff.mpr ⟨ha_Sq1, ha_nB⟩
    have hNaR : G.neighborFinset a ∈ hmyR G q δ := mem_image.mpr ⟨a, ha_A, rfl⟩
    have hsum := h511.2.2.2.2 (G.neighborFinset a) hNaR
    rw [ha_LvII_disj, Finset.card_empty] at hsum
    exact hno (G.neighborFinset a) hNaR (by omega)
  have ha_Sq : a ∈ hmySq G q := ha_eq_sb ▸ (mem_inter.mp hs_b_inter).2
  have ha_deg : G.degree a = q := (mem_filter.mp ha_Sq).2
  have ha_v1 : a ∈ G.neighborFinset d.v1 := by
    by_contra ha_nv1
    have ha_L : insert a (G.neighborFinset a) ∈ hmyL G q δ :=
      mem_image.mpr ⟨a, mem_filter.mpr ⟨ha_Sq, b, hb_star,
        (mem_neighborFinset _ _ _).mp ha_b⟩, rfl⟩
    have hR_a_sub : hmyR G q δ ∪ {insert a (G.neighborFinset a)} ⊆ hmyR G q δ ∪ hmyL G q δ :=
      Finset.union_subset_union_right (Finset.singleton_subset_iff.mpr ha_L)
    have hR_a : OneIntersecting q (hmyR G q δ ∪ {insert a (G.neighborFinset a)}) :=
      ⟨fun f hf => h58.1 f (hR_a_sub hf),
       fun f1 hf1 f2 hf2 hne => h58.2 f1 (hR_a_sub hf1) f2 (hR_a_sub hf2) hne⟩
    let La := insert a (G.neighborFinset a)
    have hLa_card : La.card = q + 1 := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self a),
        card_neighborFinset_eq_degree, ha_deg]
    have ha_nLvI : a ∉ d.LvI := by
      intro hm
      rcases mem_insert.mp hm with rfl | ha1
      · exact hb_n1 ((mem_neighborFinset _ _ _).mp ha_b)
      · exact ha_nv1 ha1
    have ha_nN2 : a ∉ N2 := by
      intro haN2
      let Hit' := ((insert u2 N2).erase a).biUnion (fun z =>
        G.neighborFinset b ∩ G.neighborFinset z)
      have hHit'_le : Hit'.card ≤ q - 2 := by
        calc Hit'.card
            ≤ ∑ z ∈ (insert u2 N2).erase a, (G.neighborFinset b ∩ G.neighborFinset z).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _z ∈ (insert u2 N2).erase a, 1 := Finset.sum_le_sum fun z hz => by
              refine hfree b z ?_
              rintro rfl
              rcases mem_insert.mp (mem_of_mem_erase hz) with h | h
              · exact hb_nv ((mem_neighborFinset _ _ _).mp (h ▸ hu2_v)).symm
              · exact hb_n2 ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp h).1).symm
          _ = ((insert u2 N2).erase a).card := by simp
          _ ≤ (insert u2 N2).card - 1 := by
              rw [Finset.card_erase_of_mem (mem_insert_of_mem haN2)]
          _ ≤ N2.card := by
              have := Finset.card_insert_le u2 N2; omega
          _ = q - 2 := hN2_card
      have ha_er : a ∈ (G.neighborFinset b).erase vi := mem_erase.mpr ⟨ha_ne_vi, ha_b⟩
      have hrem'_ne : (((G.neighborFinset b).erase vi).erase a \ Hit').Nonempty := by
        rw [← Finset.card_pos]
        have h1 := card_sdiff_ge_sub (((G.neighborFinset b).erase vi).erase a) Hit'
        rw [card_erase_of_mem ha_er, card_erase_of_mem hvi_b,
          card_neighborFinset_eq_degree, hb_deg] at h1
        omega
      obtain ⟨a', ha'_mem⟩ := hrem'_ne
      have ha'_b : a' ∈ G.neighborFinset b :=
        mem_of_mem_erase (mem_of_mem_erase (mem_sdiff.mp ha'_mem).1)
      have ha'_nea : a' ≠ a := (mem_erase.mp (mem_sdiff.mp ha'_mem).1).1
      have ha'_nevi : a' ≠ vi := (mem_erase.mp (mem_of_mem_erase (mem_sdiff.mp ha'_mem).1)).1
      have ha'_nHit : a' ∉ Hit' := (mem_sdiff.mp ha'_mem).2
      have ha'_n_a : ¬ G.Adj a' a := fun h =>
        Finset.disjoint_left.mp hs_b_disj
          (by rw [← ha_eq_sb]; exact (mem_neighborFinset _ _ _).mpr h.symm) ha'_b
      have ha'_nN2u2 : ∀ z ∈ insert u2 N2, ¬ G.Adj a' z := by
        intro z hz haz
        by_cases hza : z = a
        · exact ha'_n_a (hza ▸ haz)
        · exact ha'_nHit (mem_biUnion.mpr ⟨z, mem_erase.mpr ⟨hza, hz⟩,
            mem_inter.mpr ⟨ha'_b, (mem_neighborFinset _ _ _).mpr haz.symm⟩⟩)
      have ha'_nNv : a' ∉ insert v (G.neighborFinset v) := by
        intro hm
        rcases mem_insert.mp hm with rfl | hav
        · exact hb_nv ((mem_neighborFinset _ _ _).mp ha'_b)
        · have : a' ∈ G.neighborFinset b ∩ G.neighborFinset v := mem_inter.mpr ⟨ha'_b, hav⟩
          rw [hvi_eq, mem_singleton] at this
          exact ha'_nevi this
      have ha'c_ne : a' ≠ c := by
        intro ha'c
        rw [ha'c] at ha'_nN2u2
        have hsub : G.neighborFinset c ∩ d.LvII ⊆ {d.vstar} := by
          intro z hz
          rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hz2
          · exact mem_singleton_self _
          · exfalso
            have hzc := (mem_inter.mp hz).1
            by_cases hzv : z ∈ insert v (G.neighborFinset v)
            · rcases mem_insert.mp hzv with hzv_eq | hzv'
              · have hv_in : v ∈ G.neighborFinset c ∩ d.LvI :=
                  mem_inter.mpr ⟨hzv_eq ▸ hzc, mem_insert_of_mem
                    ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp
                      (mem_inter.mp d.hv1_mem).1).symm)⟩
                have := Finset.card_pos.mpr ⟨v, hv_in⟩; omega
              · have hzu2 : z ∈ G.neighborFinset d.v2 ∩ G.neighborFinset v :=
                  mem_inter.mpr ⟨hz2, hzv'⟩
                rw [hu2_eq, mem_singleton] at hzu2
                exact ha'_nN2u2 u2 (mem_insert_self _ _) (hzu2 ▸ (mem_neighborFinset _ _ _).mp
                  hzc)
            · exact ha'_nN2u2 z (mem_insert_of_mem (mem_sdiff.mpr ⟨hz2, hzv⟩))
                ((mem_neighborFinset _ _ _).mp hzc)
        have hc2 := Finset.card_le_card hsub
        rw [card_singleton] at hc2
        omega
      have ha'_vstar_n : ¬ G.Adj a' d.vstar := by
        intro has
        have hbd_ne : b ≠ d.vstar := fun h =>
          d.hvstar_nNu vi hvi_v
            ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (h ▸ hvi_b)).symm)
        have hsub : {b, d.vstar} ⊆ G.neighborFinset a' ∩ G.neighborFinset c := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp
            ha'_b).symm, hbN⟩
          · rw [mem_singleton.mp hz']
            exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr has, hvstar_c⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hbd_ne] at hc
        have := hfree a' c ha'c_ne
        omega
      have ha'_LvII_disj : G.neighborFinset a' ∩ d.LvII = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hz2
        · exact ha'_vstar_n ((mem_neighborFinset _ _ _).mp (mem_inter.mp hz).1)
        · have hza := (mem_inter.mp hz).1
          by_cases hzv : z ∈ insert v (G.neighborFinset v)
          · rcases mem_insert.mp hzv with rfl | hzv'
            · exact ha'_nNv (mem_insert_of_mem
                ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hza).symm))
            · have hzu2 : z ∈ G.neighborFinset d.v2 ∩ G.neighborFinset v :=
                mem_inter.mpr ⟨hz2, hzv'⟩
              rw [hu2_eq, mem_singleton] at hzu2
              exact ha'_nN2u2 u2 (mem_insert_self _ _) (hzu2 ▸ (mem_neighborFinset _ _ _).mp hza)
          · exact ha'_nN2u2 z (mem_insert_of_mem (mem_sdiff.mpr ⟨hz2, hzv⟩))
              ((mem_neighborFinset _ _ _).mp hza)
      have ha'_Sq1 : a' ∈ hmySq1 G q :=
        (mem_sdiff.mp (hs_b_rest a' ha'_b (fun h => ha'_nea (h.trans ha_eq_sb.symm))).1).1
      have ha'_nB : a' ∉ hmyB G q δ := fun haB =>
        Finset.disjoint_left.mp (mem_filter.mp hb_star).2 ha'_b haB
      have ha'_A : a' ∈ hmyA G q δ := mem_sdiff.mpr ⟨ha'_Sq1, ha'_nB⟩
      have hNa'R : G.neighborFinset a' ∈ hmyR G q δ := mem_image.mpr ⟨a', ha'_A, rfl⟩
      have hsum := h511.2.2.2.2 (G.neighborFinset a') hNa'R
      rw [ha'_LvII_disj, Finset.card_empty] at hsum
      exact hno (G.neighborFinset a') hNa'R (by omega)
    have ha_nLvII : a ∉ d.LvII := by
      intro hm
      rcases mem_insert.mp hm with rfl | ha2
      · exact hb_ns ((mem_neighborFinset _ _ _).mp ha_b)
      · by_cases hav : a ∈ insert v (G.neighborFinset v)
        · exact ha_nNv hav
        · exact ha_nN2 (mem_sdiff.mpr ⟨ha2, hav⟩)
    have hLa_LvII : La ∩ d.LvII = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rcases mem_insert.mp (mem_inter.mp hz).1 with rfl | hza
      · exact ha_nLvII (mem_inter.mp hz).2
      · exact (Finset.eq_empty_iff_forall_notMem.mp ha_LvII_disj) z
          (mem_inter.mpr ⟨hza, (mem_inter.mp hz).2⟩)
    let Rrest := ((G.neighborFinset v).erase d.v1).erase d.v2
    have hv_deg : G.degree v = q + 1 := (mem_filter.mp (mem_filter.mp hv).1).2
    have hRrest_card : Rrest.card = q - 1 := by
      have hv2_er : d.v2 ∈ (G.neighborFinset v).erase d.v1 :=
        mem_erase.mpr ⟨d.hv12.symm, (mem_inter.mp d.hv2_mem).1⟩
      rw [Finset.card_erase_of_mem hv2_er, Finset.card_erase_of_mem (mem_inter.mp d.hv1_mem).1,
        card_neighborFinset_eq_degree, hv_deg]
      omega
    have hLa_split : La = (La ∩ d.LvI) ∪ Rrest.biUnion (fun z => La ∩ G.neighborFinset z) := by
      ext x
      simp only [mem_union, mem_inter, mem_biUnion]
      constructor
      · intro hx
        have hx_u : x ∈ d.LvI ∪ d.LvII ∪ Rrest.biUnion (fun z => G.neighborFinset z) := by
          rw [h511.2.2.2.1]; exact mem_univ x
        rcases mem_union.mp hx_u with hx12 | hxR
        · rcases mem_union.mp hx12 with hx1 | hx2
          · exact Or.inl ⟨hx, hx1⟩
          · exact absurd (mem_inter.mpr ⟨hx, hx2⟩) (by rw [hLa_LvII]; simp)
        · rcases mem_biUnion.mp hxR with ⟨z, hz, hxz⟩
          exact Or.inr ⟨z, hz, hx, hxz⟩
      · rintro (⟨hx, _⟩ | ⟨z, _, hx, _⟩) <;> exact hx
    have hdisj_I_R : Disjoint (La ∩ d.LvI) (Rrest.biUnion (fun z =>
      La ∩ G.neighborFinset z)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hxR
      rcases mem_biUnion.mp hxR with ⟨z, hz, hxz_m⟩
      have hxz := (mem_inter.mp hxz_m).2
      rcases mem_insert.mp (mem_inter.mp hx1).2 with rfl | hx1'
      · exact Finset.disjoint_left.mp d.hv1_iso
          ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hxz).symm)
          (mem_of_mem_erase (mem_of_mem_erase hz))
      · have hx_ne_v : x ≠ v := by
          rintro rfl
          have := (mem_inter.mp hx1).1
          rcases mem_insert.mp this with rfl | hva
          · exact ha_nNv (mem_insert_self _ _)
          · exact ha_nNv (mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset
            _ _ _).mp
            hva).symm))
        have hzv : z ∈ G.neighborFinset v := mem_of_mem_erase (mem_of_mem_erase hz)
        have hzx : z ≠ d.v1 := (mem_erase.mp (mem_of_mem_erase hz)).1
        have hv_in : v ∈ G.neighborFinset d.v1 ∩ G.neighborFinset z :=
          mem_inter.mpr
            ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
              d.hv1_mem).1).symm,
            (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hzv).symm⟩
        have hx_in : x ∈ G.neighborFinset d.v1 ∩ G.neighborFinset z := mem_inter.mpr ⟨hx1', hxz⟩
        have hsub : {v, x} ⊆ G.neighborFinset d.v1 ∩ G.neighborFinset z := by
          intro w hw; rcases mem_insert.mp hw with rfl | hw'
          · exact hv_in
          · rw [mem_singleton.mp hw']; exact hx_in
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hx_ne_v.symm] at hc
        have := hfree d.v1 z hzx.symm
        omega
    have hdisj_RR : (Rrest : Set V).PairwiseDisjoint (fun z => La ∩ G.neighborFinset z) := by
      intro z1 hz1 z2 hz2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hx_ne_v : x ≠ v := by
        rintro rfl
        rcases mem_insert.mp (mem_inter.mp hx1).1 with rfl | hva
        · exact ha_nNv (mem_insert_self _ _)
        · exact ha_nNv (mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _
          _ _).mp
          hva).symm))
      have hv1 : v ∈ G.neighborFinset z1 :=
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase
          (mem_of_mem_erase
          hz1))).symm
      have hv2 : v ∈ G.neighborFinset z2 :=
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase
          (mem_of_mem_erase
          hz2))).symm
      have hsub : {v, x} ⊆ G.neighborFinset z1 ∩ G.neighborFinset z2 := by
        intro w hw; rcases mem_insert.mp hw with rfl | hw'
        · exact mem_inter.mpr ⟨hv1, hv2⟩
        · rw [mem_singleton.mp hw']
          exact mem_inter.mpr ⟨(mem_inter.mp hx1).2, (mem_inter.mp hx2).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hx_ne_v.symm] at hc
      have := hfree z1 z2 hne
      omega
    have hLa_card_eq : La.card = (La ∩ d.LvI).card + Rrest.card := by
      conv_lhs => rw [hLa_split]
      rw [Finset.card_union_of_disjoint hdisj_I_R, Finset.card_biUnion hdisj_RR]
      congr 1
      calc ∑ z ∈ Rrest, (La ∩ G.neighborFinset z).card
          = ∑ _z ∈ Rrest, 1 := Finset.sum_congr rfl fun z hz => by
            have hzA := d.hA_rest z (mem_of_mem_erase (mem_of_mem_erase hz))
              (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1
            have hne : La ≠ G.neighborFinset z := fun h => by
              have hv_in : v ∈ La := h ▸ (mem_neighborFinset _ _ _).mpr
                ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase (mem_of_mem_erase hz))).symm
              rcases mem_insert.mp hv_in with rfl | hva
              · exact ha_nNv (mem_insert_self _ _)
              · exact ha_nNv (mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr
                ((mem_neighborFinset _ _ _).mp
                hva).symm))
            exact hR_a.2 La (mem_union_right _ (mem_singleton_self _))
              (G.neighborFinset z) (mem_union_left _ (mem_image.mpr ⟨z, hzA, rfl⟩)) hne
        _ = Rrest.card := by simp
    have hLa_LvI_eq2 : (La ∩ d.LvI).card = 2 := by omega
    have hNa_v1_sub : La ∩ d.LvI ⊆ G.neighborFinset a ∩ G.neighborFinset d.v1 := by
      intro z hz
      have hza : z ∈ G.neighborFinset a := by
        rcases mem_insert.mp (mem_inter.mp hz).1 with rfl | hza
        · exact absurd (mem_inter.mp hz).2 ha_nLvI
        · exact hza
      have hz1 : z ∈ G.neighborFinset d.v1 := by
        rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hz1
        · exact absurd ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hza).symm)
            ha_nv1
        · exact hz1
      exact mem_inter.mpr ⟨hza, hz1⟩
    have ha_ne_v1 : a ≠ d.v1 := fun h => hb_n1 (h ▸ (mem_neighborFinset _ _ _).mp ha_b)
    have hc := Finset.card_le_card hNa_v1_sub
    have := hfree a d.v1 ha_ne_v1
    omega
  exact ⟨a, mem_inter.mpr ⟨ha_v1, ha_Sq⟩, (mem_neighborFinset _ _ _).mp ha_b⟩

/-- HMY Claim 5.13: if `v ∈ V₂` is non-extendable, then there exists `N ∈ R` with
`(N ∩ d.LvI).card = 2`. -/
lemma hmy_claim_5_13 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (_hδ_pos : 0 < δ) (hδq : 2 < δ * (q : ℚ))
    (hq_big : δ * (q : ℚ) ≤ (1 - ε - 3 * δ) * (q : ℚ) - 2 / δ - 5)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    (hB_le : ((hmyB G q δ).card : ℚ) ≤ 2 / δ)
    (hR : OneIntersecting q (hmyR G q δ))
    {v : V} (hv : v ∈ hmyV2 G q δ) (d : HmyV2Data G q δ v)
    (hnon : ¬ OneIntersecting q (hmyR G q δ ∪ {d.LvI, d.LvII})) :
    ∃ N ∈ hmyR G q δ, (N ∩ d.LvI).card = 2 := by
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  have hδq1 : 1 < δ * (q : ℚ) := by linarith
  have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hv d
  have h58 := hmy_claim_5_8 hq_even hq4 hV hδq1 G hfree hR
  by_contra hno
  push Not at hno
  -- If ∀ N ∈ R, |N ∩ LvI| = 1, then R ∪ {LvI} is 1-intersecting, hence R ∪ {LvI, LvII} is!
  have hex_0 : ∃ N ∈ hmyR G q δ, (N ∩ d.LvI).card = 0 := by
    by_contra hno0
    push Not at hno0
    have hall1 : ∀ N ∈ hmyR G q δ, (N ∩ d.LvI).card = 1 := by
      intro N hN
      have hsum2 := h511.2.2.2.2 N hN
      have hne2 := hno N hN
      have hne0 := hno0 N hN
      omega
    have hRLvI : OneIntersecting q (hmyR G q δ ∪ {d.LvI}) := by
      refine ⟨fun f hf => ?_, fun f1 hf1 f2 hf2 hne => ?_⟩
      · rcases mem_union.mp hf with h | h
        · exact hR.1 f h
        · rw [mem_singleton.mp h]; exact h511.1
      · rcases mem_union.mp hf1 with h1 | h1 <;> rcases mem_union.mp hf2 with h2 | h2
        · exact hR.2 f1 h1 f2 h2 hne
        · rw [mem_singleton.mp h2]; exact hall1 f1 h1
        · rw [mem_singleton.mp h1, Finset.inter_comm]; exact hall1 f2 h2
        · exfalso; rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact hne rfl
    have heq_union : hmyR G q δ ∪ {d.LvI, d.LvII} = (hmyR G q δ ∪ {d.LvI}) ∪ {d.LvII} := by
      ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
    apply hnon
    rw [heq_union]
    refine hmy_lemma_2_5 hq1 hV hRLvI (fun f hf => by rw [mem_singleton.mp hf]; exact h511.2.1) ?_
    intro f hf; rw [mem_singleton.mp hf]
    let Rrest := ((G.neighborFinset v).erase d.v1).erase d.v2
    have hv_deg : G.degree v = q + 1 := (mem_filter.mp (mem_filter.mp hv).1).2
    have hRrest_card : Rrest.card = q - 1 := by
      have hv2_er : d.v2 ∈ (G.neighborFinset v).erase d.v1 :=
        mem_erase.mpr ⟨d.hv12.symm, (mem_inter.mp d.hv2_mem).1⟩
      rw [Finset.card_erase_of_mem hv2_er, Finset.card_erase_of_mem (mem_inter.mp d.hv1_mem).1,
        card_neighborFinset_eq_degree, hv_deg]
      omega
    let e := Rrest.equivFin
    let hs : Fin q → Finset V := fun i =>
      if hi : i.1 < q - 1 then G.neighborFinset (e.symm ⟨i.1, by rw [hRrest_card]; exact hi⟩).1
      else d.LvI
    refine ⟨hs, v, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; by_cases hi : i.1 < q - 1
      · simp only [hs, dite_eq_left hi]
        have hz := (e.symm ⟨i.1, by rw [hRrest_card]; exact hi⟩).2
        exact mem_union_left _ (mem_image.mpr ⟨_, d.hA_rest _
          (mem_of_mem_erase (mem_of_mem_erase hz))
          (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1, rfl⟩)
      · simp only [hs, dite_eq_right hi]; exact mem_union_right _ (mem_singleton_self _)
    · have huniv := h511.2.2.2.1
      ext x; simp only [mem_union, mem_biUnion, mem_univ, true_and, iff_true]
      have hx := huniv ▸ mem_univ x
      rcases mem_union.mp hx with hI_II | hxR
      · rcases mem_union.mp hI_II with hxI | hxII
        · right; refine ⟨⟨q - 1, by omega⟩, ?_⟩
          simp only [hs, dite_eq_right (lt_irrefl (q - 1))]; exact hxI
        · left; exact hxII
      · rcases mem_biUnion.mp hxR with ⟨z, hz, hxz⟩
        let idx := (e ⟨z, hz⟩).1
        have hidx : idx < q - 1 := by rw [← hRrest_card]; exact (e ⟨z, hz⟩).2
        right; refine ⟨⟨idx, by omega⟩, ?_⟩
        simp only [hs, dite_eq_left hidx]
        have heq_z : (e.symm ⟨idx, by rw [hRrest_card]; exact hidx⟩) = ⟨z, hz⟩ := by simp [idx]
        rw [heq_z]; exact hxz
    · exact mem_insert_of_mem
        ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
          d.hv2_mem).1).symm)
    · intro i; by_cases hi : i.1 < q - 1
      · simp only [hs, dite_eq_left hi]
        have hz := (e.symm ⟨i.1, by rw [hRrest_card]; exact hi⟩).2
        exact (mem_neighborFinset _ _ _).mpr
          ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase (mem_of_mem_erase hz))).symm
      · simp only [hs, dite_eq_right hi]
        exact mem_insert_of_mem
          ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
            d.hv1_mem).1).symm)
    · intro x hxII hx_all
      have hxI := hx_all ⟨q - 1, by omega⟩
      simp only [hs, dite_eq_right (lt_irrefl (q - 1))] at hxI
      have hmem : x ∈ d.LvI ∩ d.LvII := mem_inter.mpr ⟨hxI, hxII⟩
      rw [h511.2.2.1, mem_singleton] at hmem; exact hmem
  rcases hex_0 with ⟨Nc, hNcR, hNc0⟩
  rcases mem_image.mp hNcR with ⟨c, hcA, rfl⟩
  have hNc2 : (G.neighborFinset c ∩ d.LvII).card = 2 := by
    have := h511.2.2.2.2 (G.neighborFinset c) hNcR; omega
  have hvstar_c : d.vstar ∈ G.neighborFinset c := by
    by_contra hns
    have hsub : G.neighborFinset c ∩ d.LvII ⊆ G.neighborFinset c ∩ G.neighborFinset d.v2 := by
      intro z hz; rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hz2
      · exact absurd (mem_inter.mp hz).1 hns
      · exact mem_inter.mpr ⟨(mem_inter.mp hz).1, hz2⟩
    have hc_deg : G.degree c = q + 1 := (mem_filter.mp (mem_sdiff.mp hcA).1).2
    have hv2_deg : G.degree d.v2 = q := (mem_filter.mp (mem_inter.mp d.hv2_mem).2).2
    have hcv2 : c ≠ d.v2 := fun h => by rw [h] at hc_deg; omega
    have := hfree c d.v2 hcv2
    have := Finset.card_le_card hsub
    omega
  -- Pick u2, the unique neighbor of d.v2 in N(v)
  have hu2_card : (G.neighborFinset d.v2 ∩ G.neighborFinset v).card = 1 :=
    d.hmatch d.v2 (mem_inter.mp d.hv2_mem).1 d.hv12.symm
  obtain ⟨u2, hu2_eq⟩ := Finset.card_eq_one.mp hu2_card
  have hu2_mem : u2 ∈ G.neighborFinset d.v2 ∩ G.neighborFinset v := by rw [hu2_eq]; simp
  have hu2_v2 : u2 ∈ G.neighborFinset d.v2 := (mem_inter.mp hu2_mem).1
  have hu2_v : u2 ∈ G.neighborFinset v := (mem_inter.mp hu2_mem).2
  -- By Claim 5.5 on c, |(N(c) \ ScStar) ∩ V₁| > (1 - ε - 3δ)q + 1
  have h55 := hmy_claim_5_5 hq_even hq1 hV G hfree hmax hfV hcA
  let Sc := G.neighborFinset c ∩ hmyS G q
  let ScStar := Sc ∪ (G.neighborFinset c).filter (fun u => ∃ s ∈ Sc, G.Adj u s)
  let Vx := (G.neighborFinset c \ ScStar) ∩ hmyV1 G q
  have hc_ne1 : c ≠ d.v1 := fun h => by
    have := (mem_filter.mp (mem_sdiff.mp hcA).1).2
    have := (mem_filter.mp (mem_inter.mp d.hv1_mem).2).2; rw [h] at *; omega
  have hc_ne2 : c ≠ d.v2 := fun h => by
    have := (mem_filter.mp (mem_sdiff.mp hcA).1).2
    have := (mem_filter.mp (mem_inter.mp d.hv2_mem).2).2; rw [h] at *; omega
  have hc_nev : c ≠ v := fun h => by
    rw [h] at hvstar_c
    exact d.hvstar_nNv (mem_insert_of_mem hvstar_c)
  have hc_nes : c ≠ d.vstar := ((mem_neighborFinset _ _ _).mp hvstar_c).ne
  let Forbid : Finset V :=
    (hmyB G q δ).biUnion (fun b => G.neighborFinset c ∩ G.neighborFinset b) ∪
    (G.neighborFinset c ∩ G.neighborFinset d.v1) ∪
    (G.neighborFinset c ∩ G.neighborFinset d.v2) ∪
    (G.neighborFinset c ∩ G.neighborFinset v) ∪
    (G.neighborFinset c ∩ G.neighborFinset d.vstar)
  have hForbid_le : (Forbid.card : ℚ) ≤ 2 / δ + 4 := by
    have hB_bi : ((hmyB G q δ).biUnion (fun b => G.neighborFinset c ∩ G.neighborFinset b)).card ≤
        (hmyB G q δ).card := by
      calc ((hmyB G q δ).biUnion (fun b => G.neighborFinset c ∩ G.neighborFinset b)).card
          ≤ ∑ b ∈ hmyB G q δ,
            (G.neighborFinset c ∩ G.neighborFinset b).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ hmyB G q δ, 1 := Finset.sum_le_sum fun b hb =>
            hfree c b (fun h => (mem_sdiff.mp hcA).2 (h ▸ hb))
        _ = (hmyB G q δ).card := by simp
    have h1 := hfree c d.v1 hc_ne1
    have h2 := hfree c d.v2 hc_ne2
    have h4 := hfree c v hc_nev
    have h5 := hfree c d.vstar hc_nes
    have hu1 := Finset.card_union_le
      ((hmyB G q δ).biUnion (fun b => G.neighborFinset c ∩ G.neighborFinset b) ∪
        (G.neighborFinset c ∩ G.neighborFinset d.v1) ∪
        (G.neighborFinset c ∩ G.neighborFinset d.v2) ∪
        (G.neighborFinset c ∩ G.neighborFinset v))
      (G.neighborFinset c ∩ G.neighborFinset d.vstar)
    have hu2 := Finset.card_union_le
      ((hmyB G q δ).biUnion (fun b => G.neighborFinset c ∩ G.neighborFinset b) ∪
        (G.neighborFinset c ∩ G.neighborFinset d.v1) ∪
        (G.neighborFinset c ∩ G.neighborFinset d.v2))
      (G.neighborFinset c ∩ G.neighborFinset v)
    have hu3 := Finset.card_union_le
      ((hmyB G q δ).biUnion (fun b => G.neighborFinset c ∩ G.neighborFinset b) ∪
        (G.neighborFinset c ∩ G.neighborFinset d.v1))
      (G.neighborFinset c ∩ G.neighborFinset d.v2)
    have hu4 := Finset.card_union_le
      ((hmyB G q δ).biUnion (fun b => G.neighborFinset c ∩ G.neighborFinset b))
      (G.neighborFinset c ∩ G.neighborFinset d.v1)
    have hnat : Forbid.card ≤ (hmyB G q δ).card + 4 := by
      dsimp only [Forbid]
      omega
    have hq_c : (Forbid.card : ℚ) ≤ ((hmyB G q δ).card : ℚ) + 4 := by exact_mod_cast hnat
    linarith only [hq_c, hB_le]
  let Goods := Vx \ Forbid
  have hGoods_ge : δ * (q : ℚ) < (Goods.card : ℚ) := by
    have hc := card_sdiff_ge_sub Vx Forbid
    have hq_c : (Vx.card : ℚ) - (Forbid.card : ℚ) ≤ (Goods.card : ℚ) := by
      by_cases hle : Forbid.card ≤ Vx.card
      · exact_mod_cast (by omega : Vx.card - Forbid.card ≤ Goods.card)
      · push Not at hle
        have hle_q : (Vx.card : ℚ) < (Forbid.card : ℚ) := by exact_mod_cast hle
        linarith [show (0 : ℚ) ≤ Goods.card by positivity]
    change (1 - ε - 3 * δ) * (q : ℚ) + 1 < (Vx.card : ℚ) at h55
    linarith only [h55, hq_c, hForbid_le, hq_big]
  -- For each b ∈ Goods, we find a unique a(b) ∈ N(d.v1) ∩ hmySq G q
  have hex_a : ∀ b ∈ Goods, ∃ a ∈ G.neighborFinset d.v1 ∩ hmySq G q, G.Adj b a := by
    intro b hb
    have hbVx : b ∈ Vx := (mem_sdiff.mp hb).1
    have hb_nF : b ∉ Forbid := (mem_sdiff.mp hb).2
    have hbN : b ∈ G.neighborFinset c := (mem_sdiff.mp (mem_inter.mp hbVx).1).1
    have hbV1 : b ∈ hmyV1 G q := (mem_inter.mp hbVx).2
    have hb_star : b ∈ hmyV1star G q δ := by
      refine mem_filter.mpr ⟨hbV1, Finset.disjoint_left.mpr fun x hxb hxB => hb_nF ?_⟩
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨x, hxB, mem_inter.mpr ⟨hbN,
          (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hxb).symm⟩⟩))))
    have hb_n1 : ¬ G.Adj b d.v1 := fun h => hb_nF
      (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_inter.mpr ⟨hbN, (mem_neighborFinset _ _ _).mpr h.symm⟩)))))
    have hb_n2 : ¬ G.Adj b d.v2 := fun h => hb_nF
      (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_inter.mpr ⟨hbN, (mem_neighborFinset _ _ _).mpr h.symm⟩))))
    have hb_nv : ¬ G.Adj b v := fun h => hb_nF
      (mem_union_left _ (mem_union_right _
        (mem_inter.mpr ⟨hbN, (mem_neighborFinset _ _ _).mpr h.symm⟩)))
    have hb_ns : ¬ G.Adj b d.vstar := fun h => hb_nF
      (mem_union_right _ (mem_inter.mpr ⟨hbN, (mem_neighborFinset _ _ _).mpr h.symm⟩))
    exact hmy_claim_5_13_hex_a hq_even hq4 hV hδq hδq1 G hfree hR hv d h511 h58 hno hNc0 hNc2
      hvstar_c hu2_eq hu2_v2 hu2_v hbN hb_star hb_n1 hb_n2 hb_nv hb_ns
  -- Map each b ∈ Goods to a(b) ∈ N(d.v1) ∩ hmySq G q; it is injective!
  choose a_fn ha_mem ha_adj using hex_a
  have ha_inj : ∀ b1 (hb1 : b1 ∈ Goods) b2 (hb2 : b2 ∈ Goods),
      a_fn b1 hb1 = a_fn b2 hb2 → b1 = b2 := by
    intro b1 hb1 b2 hb2 heq
    by_contra hne
    have hb1N : b1 ∈ G.neighborFinset c := (mem_sdiff.mp (mem_inter.mp (mem_sdiff.mp hb1).1).1).1
    have hb2N : b2 ∈ G.neighborFinset c := (mem_sdiff.mp (mem_inter.mp (mem_sdiff.mp hb2).1).1).1
    have ha_c : a_fn b1 hb1 ≠ c := by
      intro heqc
      have hcm := (mem_inter.mp (ha_mem b1 hb1)).2
      rw [heqc] at hcm
      have := (mem_filter.mp hcm).2
      have := (mem_filter.mp (mem_sdiff.mp hcA).1).2
      omega
    have hsub : {b1, b2} ⊆ G.neighborFinset (a_fn b1 hb1) ∩ G.neighborFinset c := by
      intro z hz
      rcases mem_insert.mp hz with hzb1 | hz'
      · rw [hzb1]
        exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (ha_adj b1 hb1).symm, hb1N⟩
      · rw [mem_singleton.mp hz']
        exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (heq ▸ (ha_adj b2 hb2).symm), hb2N⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    have := hfree (a_fn b1 hb1) c ha_c
    omega
  have hcard_le : Goods.card ≤ (G.neighborFinset d.v1 ∩ hmySq G q).card := by
    let f : V → V := fun b => if hb : b ∈ Goods then a_fn b hb else d.v1
    refine Finset.card_le_card_of_injOn f (fun b hb => by
      dsimp only [f]; rw [dite_eq_left (Finset.mem_coe.mp hb)]; exact ha_mem b (Finset.mem_coe.mp hb))
      (fun b1 hb1 b2 hb2 h => by
        dsimp only [f] at h
        rw [dite_eq_left (Finset.mem_coe.mp hb1), dite_eq_left (Finset.mem_coe.mp hb2)] at h
        exact ha_inj b1 (Finset.mem_coe.mp hb1) b2 (Finset.mem_coe.mp hb2) h)
  have hcard_lt : δ * (q : ℚ) ≤ ((G.neighborFinset d.v1 ∩ hmyS G q).card : ℚ) := by
    have hsubS : G.neighborFinset d.v1 ∩ hmySq G q ⊆ G.neighborFinset d.v1 ∩ hmyS G q := by
      intro z hz
      refine mem_inter.mpr ⟨(mem_inter.mp hz).1, ?_⟩
      exact mem_filter.mpr ⟨mem_univ z, by rw [(mem_filter.mp (mem_inter.mp hz).2).2]⟩
    have hle1 : (Goods.card : ℚ) ≤ ((G.neighborFinset d.v1 ∩ hmySq G q).card : ℚ) := by
      exact_mod_cast hcard_le
    have hle2 : ((G.neighborFinset d.v1 ∩ hmySq G q).card : ℚ) ≤
        ((G.neighborFinset d.v1 ∩ hmyS G q).card : ℚ) := by
      exact_mod_cast Finset.card_le_card hsubS
    linarith only [hGoods_ge, hle1, hle2]
  have hv1_B : d.v1 ∈ hmyB G q δ := mem_filter.mpr ⟨mem_univ _, hcard_lt⟩
  exact Finset.disjoint_left.mp (mem_filter.mp hv).2.1 (mem_inter.mp d.hv1_mem).1 hv1_B

def HmyV2Data.Extendable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {δ : ℚ} {v : V}
    (d : HmyV2Data G q δ v) : Prop :=
  OneIntersecting q (hmyR G q δ ∪ {d.LvI, d.LvII})


end HmySection5_2

end Erdos60Ws45
