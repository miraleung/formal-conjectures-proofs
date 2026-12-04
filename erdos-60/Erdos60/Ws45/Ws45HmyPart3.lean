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

/-!
# HMY Stability Theorem (Part 3): Section 5.2 (Claims 5.14–5.16)

Continuation of Section 5.2 from `Ws45HmyPart2`.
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

/-- HMY Claim 5.14: for `u ∈ S_q \ B`, at most `4 δ q` non-extendable `v ∈ V₂ ∩ N(u)` have
`u` as their type-II vertex. -/
lemma hmy_claim_5_14 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (hδ_pos : 0 < δ) (hδq : 2 < δ * (q : ℚ))
    (hq_big : δ * (q : ℚ) ≤ (1 - ε - 3 * δ) * (q : ℚ) - 2 / δ - 5)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    (hB_le : ((hmyB G q δ).card : ℚ) ≤ 2 / δ)
    (hR : OneIntersecting q (hmyR G q δ))
    {u : V} (_hu : u ∈ hmySq G q \ hmyB G q δ)
    (T : Finset V)
    (hT_sub : ∀ v ∈ T, ∃ (_ : v ∈ hmyV2 G q δ),
      ∃ d : HmyV2Data G q δ v, d.v2 = u ∧ ¬ d.Extendable) :
    (T.card : ℚ) ≤ 4 * δ * (q : ℚ) := by
  have hq2 : 2 ≤ q := by omega
  by_contra hbig
  push Not at hbig
  have hT_pos : 0 < T.card := by
    have h0 : (0 : ℚ) < (T.card : ℚ) := lt_trans (by positivity) hbig
    exact_mod_cast h0
  choose hv_fn d_fn hd2 hd_non using hT_sub
  have hd1_inj : ∀ v1 (hv1 : v1 ∈ T), ∀ v2 (hv2 : v2 ∈ T),
      (d_fn v1 hv1).v1 = (d_fn v2 hv2).v1 → v1 = v2 := by
    intro v1 hv1 v2 hv2 heq
    by_contra hne
    have h1_v1 : v1 ∈ G.neighborFinset (d_fn v1 hv1).v1 :=
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp (d_fn v1
        hv1).hv1_mem).1).symm
    have h1_v2 : v2 ∈ G.neighborFinset (d_fn v1 hv1).v1 := heq ▸
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp (d_fn v2
        hv2).hv1_mem).1).symm
    have h2_v1 : v1 ∈ G.neighborFinset u := (hd2 v1 hv1) ▸
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp (d_fn v1
        hv1).hv2_mem).1).symm
    have h2_v2 : v2 ∈ G.neighborFinset u := (hd2 v2 hv2) ▸
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp (d_fn v2
        hv2).hv2_mem).1).symm
    have hsub : {v1, v2} ⊆ G.neighborFinset (d_fn v1 hv1).v1 ∩ G.neighborFinset u := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨h1_v1, h2_v1⟩
      · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨h1_v2, h2_v2⟩
    have hne_u : (d_fn v1 hv1).v1 ≠ u := (hd2 v1 hv1) ▸ (d_fn v1 hv1).hv12
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    have := hfree _ _ hne_u
    omega
  -- Helper: if L ∈ R and L ∩ N(u) = ∅, then for any v ∈ T, either |L ∩ LvI| = 2 (and v1 ∈ L)
  -- or |L ∩ LvI| = 1 (and vstar ∈ L). Also |{v ∈ T : |L ∩ LvI| = 2}| < δ q.
  have hL_dich : ∀ L ∈ hmyR G q δ, Disjoint L (G.neighborFinset u) →
      (∀ v (hv : v ∈ T),
        ((L ∩ (d_fn v hv).LvI).card = 2 ∧ (d_fn v hv).v1 ∈ L) ∨
        ((L ∩ (d_fn v hv).LvI).card = 1 ∧ (d_fn v hv).vstar ∈ L)) ∧
      ((T.filter fun v => ∃ hv : v ∈ T, (L ∩ (d_fn v hv).LvI).card = 2).card : ℚ) ≤
        δ * (q : ℚ) := by
    intro L hLR hLu
    rcases mem_image.mp hLR with ⟨a, haA, rfl⟩
    have ha_deg : G.degree a = q + 1 := (mem_filter.mp (mem_sdiff.mp haA).1).2
    have hdic : ∀ v (hv : v ∈ T),
        ((G.neighborFinset a ∩ (d_fn v hv).LvI).card = 2 ∧ (d_fn v hv).v1 ∈ G.neighborFinset a) ∨
        ((G.neighborFinset a ∩ (d_fn v hv).LvI).card = 1 ∧
          (d_fn v hv).vstar ∈ G.neighborFinset a) := by
      intro v hv
      have h511 := (hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR (hv_fn v hv) (d_fn v hv)).2.2.2.2
        (G.neighborFinset a) hLR
      have hv1_deg : G.degree (d_fn v hv).v1 = q :=
        (mem_filter.mp (mem_inter.mp (d_fn v hv).hv1_mem).2).2
      have ha_ne1 : a ≠ (d_fn v hv).v1 := fun h => by rw [h] at ha_deg; omega
      have hle1 : (G.neighborFinset a ∩ G.neighborFinset (d_fn v hv).v1).card ≤ 1 :=
        hfree a _ ha_ne1
      have hLvI_le2 : (G.neighborFinset a ∩ (d_fn v hv).LvI).card ≤ 2 := by
        have hsub : G.neighborFinset a ∩ (d_fn v hv).LvI ⊆
            insert (d_fn v hv).v1 (G.neighborFinset a ∩ G.neighborFinset (d_fn v hv).v1) := by
          intro z hz
          rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hz'
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_inter.mp hz).1, hz'⟩)
        have hc := Finset.card_le_card hsub
        have := Finset.card_insert_le (d_fn v hv).v1
          (G.neighborFinset a ∩ G.neighborFinset (d_fn v hv).v1)
        omega
      have hLvII_le1 : (G.neighborFinset a ∩ (d_fn v hv).LvII).card ≤ 1 := by
        have hsub : G.neighborFinset a ∩ (d_fn v hv).LvII ⊆ {(d_fn v hv).vstar} := by
          intro z hz
          rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hz2
          · exact mem_singleton_self _
          · exfalso
            rw [hd2 v hv] at hz2
            exact Finset.disjoint_left.mp hLu (mem_inter.mp hz).1 hz2
        have hc := Finset.card_le_card hsub
        rw [card_singleton] at hc; exact hc
      have hcases : (G.neighborFinset a ∩ (d_fn v hv).LvI).card = 2 ∨
          (G.neighborFinset a ∩ (d_fn v hv).LvI).card = 1 := by omega
      rcases hcases with h2 | h1
      · left; refine ⟨h2, ?_⟩
        by_contra hv1_na
        have hsub : G.neighborFinset a ∩ (d_fn v hv).LvI ⊆
            G.neighborFinset a ∩ G.neighborFinset (d_fn v hv).v1 := by
          intro z hz
          rcases mem_insert.mp (mem_inter.mp hz).2 with rfl | hz'
          · exact absurd (mem_inter.mp hz).1 hv1_na
          · exact mem_inter.mpr ⟨(mem_inter.mp hz).1, hz'⟩
        have hc := Finset.card_le_card hsub
        omega
      · right; refine ⟨h1, ?_⟩
        have hII1 : (G.neighborFinset a ∩ (d_fn v hv).LvII).card = 1 := by omega
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hII1
        have hzm : z ∈ G.neighborFinset a ∩ (d_fn v hv).LvII := by rw [hz_eq]; simp
        rcases mem_insert.mp (mem_inter.mp hzm).2 with rfl | hz2
        · exact (mem_inter.mp hzm).1
        · exfalso; rw [hd2 v hv] at hz2
          exact Finset.disjoint_left.mp hLu (mem_inter.mp hzm).1 hz2
    refine ⟨hdic, ?_⟩
    let Tsub := T.filter fun v => ∃ hv : v ∈ T, (G.neighborFinset a ∩ (d_fn v hv).LvI).card = 2
    have hcard_S : (Tsub.card : ℚ) ≤ ((G.neighborFinset a ∩ hmyS G q).card : ℚ) := by
      have hinj : ∀ v1 ∈ Tsub, ∀ v2 ∈ Tsub,
          (if hv1 : v1 ∈ T then (d_fn v1 hv1).v1 else u) =
          (if hv2 : v2 ∈ T then (d_fn v2 hv2).v1 else u) → v1 = v2 := by
        intro v1 hv1 v2 hv2 heq
        have hv1T := (mem_filter.mp hv1).1
        have hv2T := (mem_filter.mp hv2).1
        simp only [dite_eq_left hv1T, dite_eq_left hv2T] at heq
        exact hd1_inj v1 hv1T v2 hv2T heq
      have hmap : ∀ v ∈ Tsub,
          (if hv : v ∈ T then (d_fn v hv).v1 else u) ∈ G.neighborFinset a ∩ hmyS G q := by
        intro v hv
        have hvT := (mem_filter.mp hv).1
        obtain ⟨hvT', h2⟩ := (mem_filter.mp hv).2
        simp only [dite_eq_left hvT]
        have hv1_a : (d_fn v hvT).v1 ∈ G.neighborFinset a := by
          rcases hdic v hvT with ⟨_, hm⟩ | ⟨h1, _⟩
          · exact hm
          · omega
        have hv1_S : (d_fn v hvT).v1 ∈ hmyS G q :=
          mem_filter.mpr ⟨mem_univ _, by
            have := (mem_filter.mp (mem_inter.mp (d_fn v hvT).hv1_mem).2).2; omega⟩
        exact mem_inter.mpr ⟨hv1_a, hv1_S⟩
      exact_mod_cast Finset.card_le_card_of_injOn _ hmap hinj
    have ha_nB : (G.neighborFinset a ∩ hmyS G q).card ≤ (δ * (q : ℚ)) ∨
        ((G.neighborFinset a ∩ hmyS G q).card : ℚ) ≤ δ * (q : ℚ) := by
      right
      by_contra hgt
      push Not at hgt
      exact (mem_sdiff.mp haA).2 (mem_filter.mpr ⟨mem_univ _, hgt.le⟩)
    rcases ha_nB with _ | hle
    · linarith
    · linarith
  -- Pick v0 ∈ T and L = N(a) ∈ R with |L ∩ LvI(v0)| = 2
  obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hT_pos
  obtain ⟨L, hLR, hL2⟩ := hmy_claim_5_13 hq_even hq4 hV hδ_pos hδq hq_big G hfree hmax hfV hB_le
    hR (hv_fn v0 hv0) (d_fn v0 hv0) (hd_non v0 hv0)
  have hL_disj : Disjoint L (G.neighborFinset u) := by
    rw [Finset.disjoint_left]
    intro z hzL hzu
    have h511 := (hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR (hv_fn v0 hv0) (d_fn v0 hv0)).2.2.2.2
      L hLR
    have hzII : z ∈ (d_fn v0 hv0).LvII := mem_insert_of_mem ((hd2 v0 hv0).symm ▸ hzu)
    have hpos : 0 < (L ∩ (d_fn v0 hv0).LvII).card :=
      Finset.card_pos.mpr ⟨z, mem_inter.mpr ⟨hzL, hzII⟩⟩
    omega
  obtain ⟨hL_dic, hL_T1⟩ := hL_dich L hLR hL_disj
  let T1 := T.filter fun v => ∃ hv : v ∈ T, (L ∩ (d_fn v hv).LvI).card = 2
  have hT_diff1 : 3 * δ * (q : ℚ) < ((T \ T1).card : ℚ) := by
    have h1 : (T.card : ℚ) - (T1.card : ℚ) ≤ ((T \ T1).card : ℚ) := by
      have := card_sdiff_ge_sub T T1
      by_cases hle : T1.card ≤ T.card
      · exact_mod_cast (by omega : T.card - T1.card ≤ (T \ T1).card)
      · push Not at hle
        have hle_q : (T.card : ℚ) < (T1.card : ℚ) := by exact_mod_cast hle
        linarith [show (0 : ℚ) ≤ (T \ T1).card by positivity]
    have hT1_le : (T1.card : ℚ) ≤ δ * (q : ℚ) := hL_T1
    linarith only [hbig, hT1_le, h1]
  have hT_diff1_pos : 0 < (T \ T1).card := by
    have h0 : (0 : ℚ) < ((T \ T1).card : ℚ) := lt_trans (by positivity) hT_diff1
    exact_mod_cast h0
  obtain ⟨v1, hv1_diff⟩ := Finset.card_pos.mp hT_diff1_pos
  have hv1 : v1 ∈ T := (mem_sdiff.mp hv1_diff).1
  obtain ⟨L', hL'R, hL'2⟩ := hmy_claim_5_13 hq_even hq4 hV hδ_pos hδq hq_big G hfree hmax hfV hB_le
    hR (hv_fn v1 hv1) (d_fn v1 hv1) (hd_non v1 hv1)
  have hL'_ne : L' ≠ L := by
    rintro rfl
    exact (mem_sdiff.mp hv1_diff).2 (mem_filter.mpr ⟨hv1, hv1, hL'2⟩)
  have hL'_disj : Disjoint L' (G.neighborFinset u) := by
    rw [Finset.disjoint_left]
    intro z hzL hzu
    have h511 := (hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR (hv_fn v1 hv1) (d_fn v1 hv1)).2.2.2.2
      L' hL'R
    have hzII : z ∈ (d_fn v1 hv1).LvII := mem_insert_of_mem ((hd2 v1 hv1).symm ▸ hzu)
    have hpos : 0 < (L' ∩ (d_fn v1 hv1).LvII).card :=
      Finset.card_pos.mpr ⟨z, mem_inter.mpr ⟨hzL, hzII⟩⟩
    omega
  obtain ⟨hL'_dic, hL'_T2⟩ := hL_dich L' hL'R hL'_disj
  let T2 := T.filter fun v => ∃ hv : v ∈ T, (L' ∩ (d_fn v hv).LvI).card = 2
  let Trem := (T \ T1) \ T2
  have hTrem_big : 2 * δ * (q : ℚ) < (Trem.card : ℚ) := by
    have h1 : ((T \ T1).card : ℚ) - (T2.card : ℚ) ≤ (Trem.card : ℚ) := by
      have := card_sdiff_ge_sub (T \ T1) T2
      by_cases hle : T2.card ≤ (T \ T1).card
      · exact_mod_cast (by omega : (T \ T1).card - T2.card ≤ Trem.card)
      · push Not at hle
        have hle_q : ((T \ T1).card : ℚ) < (T2.card : ℚ) := by exact_mod_cast hle
        linarith [show (0 : ℚ) ≤ Trem.card by positivity]
    have hT2_le : (T2.card : ℚ) ≤ δ * (q : ℚ) := hL'_T2
    linarith only [hT_diff1, hT2_le, h1]
  -- Each fiber of v ↦ (d_fn v hv).vstar on T has size ≤ δ q
  have hfiber_le : ∀ x : V,
      ((T.filter fun v => ∃ hv : v ∈ T, (d_fn v hv).vstar = x).card : ℚ) ≤ δ * (q : ℚ) := by
    intro x
    let Tx := T.filter fun v => ∃ hv : v ∈ T, (d_fn v hv).vstar = x
    by_cases hne : Tx.Nonempty
    · obtain ⟨vx, hvx_f⟩ := hne
      have hvx : vx ∈ T := (mem_filter.mp hvx_f).1
      obtain ⟨_, hvx_x⟩ := (mem_filter.mp hvx_f).2
      obtain ⟨L0, hL0R, hL02⟩ := hmy_claim_5_13 hq_even hq4 hV hδ_pos hδq hq_big G hfree hmax
        hfV hB_le hR (hv_fn vx hvx) (d_fn vx hvx) (hd_non vx hvx)
      have hL0_disj : Disjoint L0 (G.neighborFinset u) := by
        rw [Finset.disjoint_left]; intro z hzL hzu
        have h511 := (hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR (hv_fn vx hvx)
          (d_fn vx hvx)).2.2.2.2 L0 hL0R
        have hzII : z ∈ (d_fn vx hvx).LvII := mem_insert_of_mem ((hd2 vx hvx).symm ▸ hzu)
        have hpos : 0 < (L0 ∩ (d_fn vx hvx).LvII).card :=
          Finset.card_pos.mpr ⟨z, mem_inter.mpr ⟨hzL, hzII⟩⟩
        omega
      have hx_nL0 : x ∉ L0 := by
        intro hxL0
        have h511 := (hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR (hv_fn vx hvx)
          (d_fn vx hvx)).2.2.2.2 L0 hL0R
        have hxII : x ∈ (d_fn vx hvx).LvII := hvx_x ▸ mem_insert_self _ _
        have hpos : 0 < (L0 ∩ (d_fn vx hvx).LvII).card :=
          Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨hxL0, hxII⟩⟩
        omega
      obtain ⟨hL0_dic, hL0_T0⟩ := hL_dich L0 hL0R hL0_disj
      have hTx_sub : Tx ⊆ T.filter fun v => ∃ hv : v ∈ T, (L0 ∩ (d_fn v hv).LvI).card = 2 := by
        intro v hv_f
        have hvT := (mem_filter.mp hv_f).1
        obtain ⟨_, hv_x⟩ := (mem_filter.mp hv_f).2
        refine mem_filter.mpr ⟨hvT, hvT, ?_⟩
        rcases hL0_dic v hvT with ⟨h2, _⟩ | ⟨_, hvs⟩
        · exact h2
        · exact absurd (hv_x ▸ hvs) hx_nL0
      have hc : (Tx.card : ℚ) ≤
          ((T.filter fun v => ∃ hv : v ∈ T, (L0 ∩ (d_fn v hv).LvI).card = 2).card : ℚ) := by
        exact_mod_cast Finset.card_le_card hTx_sub
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : Tx.card = 0 := by rw [hne]; simp
      rw [this]; positivity
  -- Pick w1, w2 ∈ Trem with distinct vstar
  have hTrem_pos : 0 < Trem.card := by
    have h0 : (0 : ℚ) < (Trem.card : ℚ) := lt_trans (by positivity) hTrem_big
    exact_mod_cast h0
  obtain ⟨w1, hw1_rem⟩ := Finset.card_pos.mp hTrem_pos
  have hw1 : w1 ∈ T := (mem_sdiff.mp (mem_sdiff.mp hw1_rem).1).1
  let Tw1 := T.filter fun v => ∃ hv : v ∈ T, (d_fn v hv).vstar = (d_fn w1 hw1).vstar
  have hTw1_le := hfiber_le (d_fn w1 hw1).vstar
  have hdiff_pos : 0 < (Trem \ Tw1).card := by
    have h1 : (Trem.card : ℚ) - (Tw1.card : ℚ) ≤ ((Trem \ Tw1).card : ℚ) := by
      have := card_sdiff_ge_sub Trem Tw1
      by_cases hle : Tw1.card ≤ Trem.card
      · exact_mod_cast (by omega : Trem.card - Tw1.card ≤ (Trem \ Tw1).card)
      · push Not at hle
        have hle_q : (Trem.card : ℚ) < (Tw1.card : ℚ) := by exact_mod_cast hle
        linarith [show (0 : ℚ) ≤ (Trem \ Tw1).card by positivity]
    have hTw1_le' : (Tw1.card : ℚ) ≤ δ * (q : ℚ) := hTw1_le
    have h0 : (0 : ℚ) < ((Trem \ Tw1).card : ℚ) := by linarith only [hTrem_big, hTw1_le', h1]
    exact_mod_cast h0
  obtain ⟨w2, hw2_diff⟩ := Finset.card_pos.mp hdiff_pos
  have hw2_rem : w2 ∈ Trem := (mem_sdiff.mp hw2_diff).1
  have hw2 : w2 ∈ T := (mem_sdiff.mp (mem_sdiff.mp hw2_rem).1).1
  have hvs_ne : (d_fn w1 hw1).vstar ≠ (d_fn w2 hw2).vstar := fun h =>
    (mem_sdiff.mp hw2_diff).2 (mem_filter.mpr ⟨hw2, hw2, h.symm⟩)
  have hw1_sL : (d_fn w1 hw1).vstar ∈ L := by
    rcases hL_dic w1 hw1 with ⟨h2, _⟩ | ⟨_, hs⟩
    · exact absurd (mem_filter.mpr ⟨hw1, hw1, h2⟩) (mem_sdiff.mp (mem_sdiff.mp hw1_rem).1).2
    · exact hs
  have hw1_sL' : (d_fn w1 hw1).vstar ∈ L' := by
    rcases hL'_dic w1 hw1 with ⟨h2, _⟩ | ⟨_, hs⟩
    · exact absurd (mem_filter.mpr ⟨hw1, hw1, h2⟩) (mem_sdiff.mp hw1_rem).2
    · exact hs
  have hw2_sL : (d_fn w2 hw2).vstar ∈ L := by
    rcases hL_dic w2 hw2 with ⟨h2, _⟩ | ⟨_, hs⟩
    · exact absurd (mem_filter.mpr ⟨hw2, hw2, h2⟩) (mem_sdiff.mp (mem_sdiff.mp hw2_rem).1).2
    · exact hs
  have hw2_sL' : (d_fn w2 hw2).vstar ∈ L' := by
    rcases hL'_dic w2 hw2 with ⟨h2, _⟩ | ⟨_, hs⟩
    · exact absurd (mem_filter.mpr ⟨hw2, hw2, h2⟩) (mem_sdiff.mp hw2_rem).2
    · exact hs
  rcases mem_image.mp hLR with ⟨a, haA, rfl⟩
  rcases mem_image.mp hL'R with ⟨a', ha'A, rfl⟩
  have ha_ne_a' : a' ≠ a := fun h => hL'_ne (h ▸ rfl)
  have hsub : {(d_fn w1 hw1).vstar, (d_fn w2 hw2).vstar} ⊆
      G.neighborFinset a' ∩ G.neighborFinset a := by
    intro z hz; rcases mem_insert.mp hz with rfl | hz'
    · exact mem_inter.mpr ⟨hw1_sL', hw1_sL⟩
    · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hw2_sL', hw2_sL⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hvs_ne] at hc
  have := hfree a' a ha_ne_a'
  omega

/-- HMY Claim 5.15: type invariance of good vertices `u ∈ S_q \ B`. -/
lemma hmy_claim_5_15 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {ε δ : ℚ} (hδ_pos : 0 < δ) (hδq : 2 < δ * (q : ℚ))
    (hq_big : δ * (q : ℚ) ≤ (1 - ε - 3 * δ) * (q : ℚ) - 2 / δ - 5)
    (hq_big2 : (20 : ℚ) ≤ (1 - ε - 7 * δ) * (q : ℚ) - (2 + 6 / δ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hmax : ∀ v : V, G.degree v ≤ q + 1)
    (hfV : (∑ v : V, hmyDef G q v : ℚ) ≤ (q : ℚ) + ε * (q : ℚ) + 1)
    (hB_le : ((hmyB G q δ).card : ℚ) ≤ 2 / δ)
    (hR : OneIntersecting q (hmyR G q δ))
    {u : V} (hu : u ∈ hmySq G q \ hmyB G q δ) :
    ((∃ v ∈ G.neighborFinset u ∩ hmyV2 G q δ,
        ∃ d : HmyV2Data G q δ v, d.v1 = u ∧ d.Extendable) →
      ∀ v' ∈ G.neighborFinset u ∩ hmyV2 G q δ,
        ∀ d' : HmyV2Data G q δ v', d'.v1 = u ∧ d'.Extendable) ∧
    ((∃ v1 ∈ G.neighborFinset u ∩ hmyV2 G q δ,
        ∃ d1 : HmyV2Data G q δ v1, d1.v2 = u ∧ d1.Extendable) →
      (∀ v2 ∈ G.neighborFinset u ∩ hmyV2 G q δ, ∀ d2 : HmyV2Data G q δ v2, d2.v1 = u →
       ∀ v3 ∈ G.neighborFinset u ∩ hmyV2 G q δ, ∀ d3 : HmyV2Data G q δ v3, d3.v1 = u →
       v2 = v3) ∧
      (∀ v1 ∈ G.neighborFinset u ∩ hmyV2 G q δ, ∀ d1 : HmyV2Data G q δ v1,
        d1.v2 = u → d1.Extendable →
       ∀ v2 ∈ G.neighborFinset u ∩ hmyV2 G q δ, ∀ d2 : HmyV2Data G q δ v2,
        d2.v2 = u → d2.Extendable →
       ∀ v3 ∈ G.neighborFinset u ∩ hmyV2 G q δ, ∀ d3 : HmyV2Data G q δ v3,
        d3.v2 = u → d3.Extendable →
       d1.vstar = d2.vstar ∨ d1.vstar = d3.vstar ∨ d2.vstar = d3.vstar)) := by
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  have hu_Sq : u ∈ hmySq G q := (mem_sdiff.mp hu).1
  have hu_deg : G.degree u = q := (mem_filter.mp hu_Sq).2
  have hNu_card : (insert u (G.neighborFinset u)).card = q + 1 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      card_neighborFinset_eq_degree, hu_deg]
  -- Part 1
  have hpart1 : (∃ v ∈ G.neighborFinset u ∩ hmyV2 G q δ,
      ∃ d : HmyV2Data G q δ v, d.v1 = u ∧ d.Extendable) →
      ∀ v' ∈ G.neighborFinset u ∩ hmyV2 G q δ,
        ∀ d' : HmyV2Data G q δ v', d'.v1 = u ∧ d'.Extendable := by
    rintro ⟨v, _, d, hd1, hd_ext⟩ v' hv' d'
    have hRu : OneIntersecting q (hmyR G q δ ∪ {insert u (G.neighborFinset u)}) := by
      refine ⟨fun f hf => ?_, fun f1 hf1 f2 hf2 hne => ?_⟩
      · rcases mem_union.mp hf with h | h
        · exact hR.1 f h
        · rw [mem_singleton.mp h]; exact hNu_card
      · have hsub : hmyR G q δ ∪ {insert u (G.neighborFinset u)} ⊆
            hmyR G q δ ∪ {d.LvI, d.LvII} := by
          intro x hx; rcases mem_union.mp hx with h | h
          · exact mem_union_left _ h
          · rw [mem_singleton.mp h, ← hd1]; exact mem_union_right _ (mem_insert_self _ _)
        exact hd_ext.2 f1 (hsub hf1) f2 (hsub hf2) hne
    have hv'V2 : v' ∈ hmyV2 G q δ := (mem_inter.mp hv').2
    have hu_v' : u ∈ G.neighborFinset v' :=
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp hv').1).symm
    have hd'1 : d'.v1 = u := by
      by_contra hne1
      have hd'2 : d'.v2 = u := by
        by_contra hne2
        have huA := d'.hA_rest u hu_v' (Ne.symm hne1) (Ne.symm hne2)
        have := (mem_filter.mp (mem_sdiff.mp huA).1).2
        omega
      have hx_card : (G.neighborFinset d'.v2 ∩ G.neighborFinset v').card = 1 :=
        d'.hmatch d'.v2 (mem_inter.mp d'.hv2_mem).1 d'.hv12.symm
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hx_card
      have hxm : x ∈ G.neighborFinset d'.v2 ∩ G.neighborFinset v' := by rw [hx_eq]; simp
      have hx_u : x ∈ G.neighborFinset u := hd'2 ▸ (mem_inter.mp hxm).1
      have hx_v' : x ∈ G.neighborFinset v' := (mem_inter.mp hxm).2
      have hx_ne1 : x ≠ d'.v1 := fun h =>
        Finset.disjoint_left.mp d'.hv1_iso (h ▸ (mem_neighborFinset _ _ _).mpr
          ((mem_neighborFinset _ _ _).mp (hd'2 ▸ (mem_inter.mp hxm).1)).symm)
          (mem_inter.mp d'.hv2_mem).1
      have hx_ne2 : x ≠ d'.v2 := ((mem_neighborFinset _ _ _).mp (mem_inter.mp hxm).1).ne'
      have hxA := d'.hA_rest x hx_v' hx_ne1 hx_ne2
      have hxR : G.neighborFinset x ∈ hmyR G q δ := mem_image.mpr ⟨x, hxA, rfl⟩
      have hx_deg : G.degree x = q + 1 := (mem_filter.mp (mem_sdiff.mp hxA).1).2
      have hne_sets : G.neighborFinset x ≠ insert u (G.neighborFinset u) := fun heq => by
        have hsub : G.neighborFinset u ⊆ G.neighborFinset x := by
          intro z hz; rw [heq]; exact mem_insert_of_mem hz
        have hc := Finset.card_le_card (Finset.subset_inter hsub (Subset.rfl))
        rw [card_neighborFinset_eq_degree, hu_deg] at hc
        have hx_neu : x ≠ u := fun h => by rw [h] at hx_deg; omega
        have := hfree x u hx_neu
        omega
      have hinter1 :=
        hRu.2 _ (mem_union_left _ hxR) _ (mem_union_right _ (mem_singleton_self _))
        hne_sets
      have huv'_ne : u ≠ v' := ((mem_neighborFinset _ _ _).mp hu_v').ne'
      have hsub : {u, v'} ⊆ G.neighborFinset x ∩ insert u (G.neighborFinset u) := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp
          hx_u).symm,
            mem_insert_self _ _⟩
        · rw [mem_singleton.mp hz']
          exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp
            hx_v').symm,
            mem_insert_of_mem (mem_inter.mp hv').1⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair huv'_ne] at hc
      omega
    refine ⟨hd'1, ?_⟩
    have hRu' : OneIntersecting q (hmyR G q δ ∪ {d'.LvI}) := by
      rw [HmyV2Data.LvI, hd'1]; exact hRu
    have heq_union : hmyR G q δ ∪ {d'.LvI, d'.LvII} = (hmyR G q δ ∪ {d'.LvI}) ∪ {d'.LvII} := by
      ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
    unfold HmyV2Data.Extendable
    rw [heq_union]
    have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hv'V2 d'
    refine hmy_lemma_2_5 hq1 hV hRu' (fun f hf => by rw [mem_singleton.mp hf]; exact h511.2.1) ?_
    intro f hf; rw [mem_singleton.mp hf]
    let Rrest := ((G.neighborFinset v').erase d'.v1).erase d'.v2
    have hv'_deg : G.degree v' = q + 1 := (mem_filter.mp (mem_filter.mp hv'V2).1).2
    have hRrest_card : Rrest.card = q - 1 := by
      have hv2_er : d'.v2 ∈ (G.neighborFinset v').erase d'.v1 :=
        mem_erase.mpr ⟨d'.hv12.symm, (mem_inter.mp d'.hv2_mem).1⟩
      rw [Finset.card_erase_of_mem hv2_er, Finset.card_erase_of_mem (mem_inter.mp d'.hv1_mem).1,
        card_neighborFinset_eq_degree, hv'_deg]
      omega
    let e := Rrest.equivFin
    let hs : Fin q → Finset V := fun i =>
      if hi : i.1 < q - 1 then G.neighborFinset (e.symm ⟨i.1, by rw [hRrest_card]; exact hi⟩).1
      else d'.LvI
    refine ⟨hs, v', ?_, ?_, ?_, ?_, ?_⟩
    · intro i; by_cases hi : i.1 < q - 1
      · simp only [hs, dite_eq_left hi]
        have hz := (e.symm ⟨i.1, by rw [hRrest_card]; exact hi⟩).2
        exact mem_union_left _ (mem_image.mpr ⟨_, d'.hA_rest _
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
          d'.hv2_mem).1).symm)
    · intro i; by_cases hi : i.1 < q - 1
      · simp only [hs, dite_eq_left hi]
        have hz := (e.symm ⟨i.1, by rw [hRrest_card]; exact hi⟩).2
        exact (mem_neighborFinset _ _ _).mpr
          ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase (mem_of_mem_erase hz))).symm
      · simp only [hs, dite_eq_right hi]
        exact mem_insert_of_mem
          ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
            d'.hv1_mem).1).symm)
    · intro x hxII hx_all
      have hxI := hx_all ⟨q - 1, by omega⟩
      simp only [hs, dite_eq_right (lt_irrefl (q - 1))] at hxI
      have hmem : x ∈ d'.LvI ∩ d'.LvII := mem_inter.mpr ⟨hxI, hxII⟩
      rw [h511.2.2.1, mem_singleton] at hmem; exact hmem
  refine ⟨hpart1, ?_⟩
  -- Part 2
  rintro ⟨v1, hv1_m, d1, hd1_v2, hd1_ext⟩
  have h2a : ∀ v2 ∈ G.neighborFinset u ∩ hmyV2 G q δ, ∀ d2 : HmyV2Data G q δ v2, d2.v1 = u →
      ∀ v3 ∈ G.neighborFinset u ∩ hmyV2 G q δ, ∀ d3 : HmyV2Data G q δ v3, d3.v1 = u →
      v2 = v3 := by
    intro v2 hv2 d2 hd2 v3 hv3 d3 hd3
    by_contra hne23
    have hmem_star : ∀ w ∈ G.neighborFinset u ∩ hmyV2 G q δ,
        ∀ dw : HmyV2Data G q δ w, dw.v1 = u → d1.vstar ∈ G.neighborFinset w := by
      intro w hw dw hdw1
      have hwA : w ∈ hmyA G q δ :=
        (hmy_claim_5_10 hq_even hq2 hV hδq G hfree hR (mem_inter.mp hw).2).1
      have hwR : G.neighborFinset w ∈ hmyR G q δ := mem_image.mpr ⟨w, hwA, rfl⟩
      have hw_deg : G.degree w = q + 1 := (mem_filter.mp (mem_sdiff.mp hwA).1).2
      have hne_F : G.neighborFinset w ≠ d1.LvII := fun heq => by
        have hsub : G.neighborFinset u ⊆ G.neighborFinset w := by
          intro z hz; rw [heq, HmyV2Data.LvII, hd1_v2]; exact mem_insert_of_mem hz
        have hc := Finset.card_le_card (Finset.subset_inter hsub (Subset.rfl))
        rw [card_neighborFinset_eq_degree, hu_deg] at hc
        have hwu : w ≠ u := fun h => by rw [h] at hw_deg; omega
        have := hfree w u hwu; omega
      have h1 := hd1_ext.2 _ (mem_union_left _ hwR) _
        (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) hne_F
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp h1
      have hzm : z ∈ G.neighborFinset w ∩ d1.LvII := by rw [hz_eq]; simp
      rcases mem_insert.mp (mem_inter.mp hzm).2 with rfl | hzu
      · exact (mem_inter.mp hzm).1
      · exfalso; rw [hd1_v2] at hzu
        exact Finset.disjoint_left.mp (hdw1 ▸ dw.hv1_iso) hzu (mem_inter.mp hzm).1
    have hs2 := hmem_star v2 hv2 d2 hd2
    have hs3 := hmem_star v3 hv3 d3 hd3
    have hsu : u ≠ d1.vstar := fun h => d1.hvstar_nNv (h ▸ mem_insert_of_mem
      ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp hv1_m).1).symm))
    have hsub : {u, d1.vstar} ⊆ G.neighborFinset v2 ∩ G.neighborFinset v3 := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp
            (mem_inter.mp hv2).1).symm,
          (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp
            (mem_inter.mp hv3).1).symm⟩
      · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hs2, hs3⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hsu] at hc
    have := hfree v2 v3 hne23
    omega
  refine ⟨h2a, ?_⟩
  -- Part 2b: at most 2 distinct vstars among extendable v in N(u) ∩ V2 with d.v2 = u
  intro w1 hw1 dw1 hw1_2 hw1_e w2 hw2 dw2 hw2_2 hw2_e w3 hw3 dw3 hw3_2 hw3_e
  by_contra hdisj3
  push Not at hdisj3
  rcases hdisj3 with ⟨h12, h13, h23⟩
  let NuV2 := G.neighborFinset u ∩ hmyV2 G q δ
  have hNV1_le1 : (G.neighborFinset u ∩ hmyV1star G q δ).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    have hmem_s : ∀ z ∈ G.neighborFinset u ∩ hmyV1star G q δ, d1.vstar ∈ G.neighborFinset z := by
      intro z hz
      have hz_u : z ∈ G.neighborFinset u := (mem_inter.mp hz).1
      have hz_star : z ∈ hmyV1star G q δ := (mem_inter.mp hz).2
      have hδq1 : 1 < δ * (q : ℚ) := by linarith only [hδq]
      obtain ⟨sz, _, hsz_disj, hsz_rest⟩ :=
        hmy_V1star_isolated hq_even hq1 hV hδq1 G hfree hR hz_star
      have hu_z : u ∈ G.neighborFinset z :=
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hz_u).symm
      have husz : u = sz := by
        by_contra hne
        have huA := hsz_rest u hu_z hne
        have := (mem_filter.mp (mem_sdiff.mp huA.1).1).2
        omega
      have hzV1 : z ∈ hmyV1 G q := (mem_filter.mp hz_star).1
      have hz_Sq1 : z ∈ hmySq1 G q := (mem_filter.mp hzV1).1
      have hz_deg : G.degree z = q + 1 := (mem_filter.mp hz_Sq1).2
      have hz_nB : z ∉ hmyB G q δ := fun hzB => by
        have hSq1 : (G.neighborFinset z ∩ hmySq1 G q).card = q := (mem_filter.mp hzV1).2.1
        have hdisj_SS : Disjoint (G.neighborFinset z ∩ hmyS G q) (G.neighborFinset z
          ∩ hmySq1 G q) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          have := (mem_filter.mp (mem_inter.mp h1).2).2
          have := (mem_filter.mp (mem_inter.mp h2).2).2; omega
        have hS_le1 : (G.neighborFinset z ∩ hmyS G q).card ≤ 1 := by
          have hc := Finset.card_le_card (Finset.union_subset
            (Finset.inter_subset_left : G.neighborFinset z ∩ hmyS G q ⊆ G.neighborFinset z)
            (Finset.inter_subset_left : G.neighborFinset z ∩ hmySq1 G q ⊆ G.neighborFinset z))
          rw [Finset.card_union_of_disjoint hdisj_SS, hSq1, card_neighborFinset_eq_degree,
            hz_deg] at hc
          omega
        have hge := (mem_filter.mp hzB).2
        have hle : ((G.neighborFinset z ∩ hmyS G q).card : ℚ) ≤ 1 := by exact_mod_cast hS_le1
        linarith only [hge, hle, hδq]
      have hzR : G.neighborFinset z ∈ hmyR G q δ :=
        mem_image.mpr ⟨z, mem_sdiff.mpr ⟨hz_Sq1, hz_nB⟩, rfl⟩
      have hzne : G.neighborFinset z ≠ d1.LvII := fun h =>
        G.notMem_neighborFinset_self z (h ▸ mem_insert_of_mem (hd1_v2.symm ▸ hz_u))
      have h1 := hd1_ext.2 _ (mem_union_left _ hzR) _
        (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) hzne
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
      have hwm : w ∈ G.neighborFinset z ∩ d1.LvII := by rw [hw_eq]; simp
      rcases mem_insert.mp (mem_inter.mp hwm).2 with rfl | hwu
      · exact (mem_inter.mp hwm).1
      · exfalso; rw [hd1_v2] at hwu
        exact Finset.disjoint_left.mp (husz ▸ hsz_disj) hwu (mem_inter.mp hwm).1
    have hsu : u ≠ d1.vstar := fun h => d1.hvstar_nNv (h ▸ mem_insert_of_mem
      ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp hv1_m).1).symm))
    have hsub : {u, d1.vstar} ⊆ G.neighborFinset x ∩ G.neighborFinset y := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr
          ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp hx).1).symm,
           (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp hy).1).symm⟩
      · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hmem_s x hx, hmem_s y hy⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hsu] at hc
    have := hfree x y hxy
    omega
  have h59 := hmy_claim_5_9_le1 hq1 hδ_pos G hfree hmax hfV hB_le hu_Sq (mem_sdiff.mp hu).2 hNV1_le1
  classical
  -- Define W = extendable w ∈ NuV2 with d.v2 = u
  let W := NuV2.filter fun w => ∃ hw : w ∈ hmyV2 G q δ,
    ∃ dw : HmyV2Data G q δ w, dw.v2 = u ∧ dw.Extendable
  have hNuV2_sub : NuV2 \ W ⊆
      (NuV2.filter fun w => ∃ dw : HmyV2Data G q δ w, dw.v1 = u) ∪
      (NuV2.filter fun w => ∃ (_ : w ∈ hmyV2 G q δ),
        ∃ dw : HmyV2Data G q δ w, dw.v2 = u ∧ ¬ dw.Extendable) := by
    intro w hw
    have hw_m := (mem_sdiff.mp hw).1
    have hw_nW := (mem_sdiff.mp hw).2
    have hwV2 := (mem_inter.mp hw_m).2
    let dw := HmyV2Data.get hq_even hq2 hV hδq G hfree hR hwV2
    have hu_w : u ∈ G.neighborFinset w :=
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp hw_m).1).symm
    by_cases hdw1 : dw.v1 = u
    · exact mem_union_left _ (mem_filter.mpr ⟨hw_m, dw, hdw1⟩)
    · have hdw2 : dw.v2 = u := by
        by_contra hdw2
        have huA := dw.hA_rest u hu_w (Ne.symm hdw1) (Ne.symm hdw2)
        have := (mem_filter.mp (mem_sdiff.mp huA).1).2; omega
      have hdw_ne : ¬ dw.Extendable := fun hext =>
        hw_nW (mem_filter.mpr ⟨hw_m, hwV2, dw, hdw2, hext⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hw_m, hwV2, dw, hdw2, hdw_ne⟩)
  have hbad1_le : (NuV2.filter fun w => ∃ dw : HmyV2Data G q δ w, dw.v1 = u).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨da, hda⟩ := (mem_filter.mp ha).2
    obtain ⟨db, hdb⟩ := (mem_filter.mp hb).2
    exact h2a a (mem_filter.mp ha).1 da hda b (mem_filter.mp hb).1 db hdb
  have hbad2_le : ((NuV2.filter fun w => ∃ (_ : w ∈ hmyV2 G q δ),
      ∃ dw : HmyV2Data G q δ w, dw.v2 = u ∧ ¬ dw.Extendable).card : ℚ) ≤ 4 * δ * (q : ℚ) :=
    hmy_claim_5_14 hq_even hq4 hV hδ_pos hδq hq_big G hfree hmax hfV hB_le hR hu _
      (fun _ hw => (mem_filter.mp hw).2)
  have hW_ge : (18 : ℚ) ≤ (W.card : ℚ) := by
    have hcu := Finset.card_le_card hNuV2_sub
    have hcu2 := Finset.card_union_le
      (NuV2.filter fun w => ∃ dw : HmyV2Data G q δ w, dw.v1 = u)
      (NuV2.filter fun w => ∃ (_ : w ∈ hmyV2 G q δ),
        ∃ dw : HmyV2Data G q δ w, dw.v2 = u ∧ ¬ dw.Extendable)
    have hsd := card_sdiff_ge_sub NuV2 W
    have hbad1_q : ((NuV2.filter fun w => ∃ dw : HmyV2Data G q δ w, dw.v1 = u).card : ℚ) ≤ 1 := by
      exact_mod_cast hbad1_le
    have hNuV2_le : (NuV2.card : ℚ) ≤ (W.card : ℚ) + ((NuV2 \ W).card : ℚ) := by
      have : NuV2.card ≤ W.card + (NuV2 \ W).card := by omega
      exact_mod_cast this
    have hdiff_le : ((NuV2 \ W).card : ℚ) ≤ 1 + 4 * δ * (q : ℚ) := by
      have : (NuV2 \ W).card ≤
          (NuV2.filter fun w => ∃ dw : HmyV2Data G q δ w, dw.v1 = u).card +
          (NuV2.filter fun w => ∃ (_ : w ∈ hmyV2 G q δ),
            ∃ dw : HmyV2Data G q δ w, dw.v2 = u ∧ ¬ dw.Extendable).card := by omega
      have hq : ((NuV2 \ W).card : ℚ) ≤
          ((NuV2.filter fun w => ∃ dw : HmyV2Data G q δ w, dw.v1 = u).card : ℚ) +
          ((NuV2.filter fun w => ∃ (_ : w ∈ hmyV2 G q δ),
            ∃ dw : HmyV2Data G q δ w, dw.v2 = u ∧ ¬ dw.Extendable).card : ℚ) := by
        exact_mod_cast this
      linarith
    linarith
  -- At least one of the 3 pairs from {s1, s2, s3} misses ≥ 2/3 of W, wait: by pigeonhole,
  -- for any 2 distinct s_a, s_b ∈ {s1, s2, s3}, Wait: among s1, s2, s3, let F_i = {w ∈ W : dw.vstar
  -- = s_i}.
  -- Since F_1, F_2, F_3 are pairwise disjoint subsets of W, one of them, say F_3, has size?
  -- Wait: F_1, F_2, F_3 have sum ≤ |W|, so min(|F_1|+|F_2|, |F_1|+|F_3|, |F_2|+|F_3|) ≤ 2|W|/3!
  -- So there exist distinct a, b ∈ {1,2,3} such that |W \ (F_a ∪ F_b)| ≥ |W|/3 ≥ 7!
  -- Even simpler: let d_w be chosen for w ∈ W.
  choose hw_fn dw_fn hdw2 hdw_ext using fun w (hw : w ∈ W) => (mem_filter.mp hw).2
  have hdw1_inj : ∀ a (ha : a ∈ W) b (hb : b ∈ W), (dw_fn a ha).v1 = (dw_fn b hb).v1 → a = b := by
    intro a ha b hb heq
    by_contra hne
    have h1a : a ∈ G.neighborFinset (dw_fn a ha).v1 :=
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp (dw_fn a
        ha).hv1_mem).1).symm
    have h1b : b ∈ G.neighborFinset (dw_fn a ha).v1 := heq ▸
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp (dw_fn b
        hb).hv1_mem).1).symm
    have h2a : a ∈ G.neighborFinset u := (hdw2 a ha) ▸
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp (dw_fn a
        ha).hv2_mem).1).symm
    have h2b : b ∈ G.neighborFinset u := (hdw2 b hb) ▸
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp (dw_fn b
        hb).hv2_mem).1).symm
    have hsub : {a, b} ⊆ G.neighborFinset (dw_fn a ha).v1 ∩ G.neighborFinset u := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨h1a, h2a⟩
      · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨h1b, h2b⟩
    have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc
    have := hfree _ _ ((hdw2 a ha) ▸ (dw_fn a ha).hv12)
    omega
  -- Helper: if w ∈ W has dw.vstar ∉ {sa, sb} and dw.v1 ∉ {sa, sb}, then sa, sb ∈ N(dw.v1)
  have hmem_u : ∀ (va : V) (hva : va ∈ G.neighborFinset u ∩ hmyV2 G q δ)
      (da : HmyV2Data G q δ va), da.v2 = u → da.Extendable →
      ∀ (w : V) (hw : w ∈ W), (dw_fn w hw).vstar ≠ da.vstar → (dw_fn w hw).v1 ≠ da.vstar →
      da.vstar ∈ G.neighborFinset (dw_fn w hw).v1 := by
    intro va hva da hda2 hda_ext w hw hvs_ne hv1_ne
    let dw := dw_fn w hw
    have hw_V2 := hw_fn w hw
    have hw_u : w ∈ G.neighborFinset u := (mem_inter.mp (mem_filter.mp hw).1).1
    have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hw_V2 dw
    have hs_in : da.vstar ∈ dw.LvI ∪ dw.LvII ∪
        (((G.neighborFinset w).erase dw.v1).erase dw.v2).biUnion (fun z => G.neighborFinset z) := by
      rw [h511.2.2.2.1]; exact mem_univ _
    have hs_nNu : da.vstar ∉ G.neighborFinset u := fun hm =>
      da.hvstar_nNu da.v2 (mem_inter.mp da.hv2_mem).1 (hda2.symm ▸ hm)
    have hs_nII : da.vstar ∉ dw.LvII := by
      intro hm; rcases mem_insert.mp hm with h | h
      · exact hvs_ne h.symm
      · exact hs_nNu ((hdw2 w hw) ▸ h)
    have hs_nR : da.vstar ∉
        (((G.neighborFinset w).erase dw.v1).erase dw.v2).biUnion (fun z => G.neighborFinset z) := by
      intro hm; rcases mem_biUnion.mp hm with ⟨z, hz, hsz⟩
      have hzA := dw.hA_rest z (mem_of_mem_erase (mem_of_mem_erase hz))
        (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1
      have hzR : G.neighborFinset z ∈ hmyR G q δ := mem_image.mpr ⟨z, hzA, rfl⟩
      have hz_deg : G.degree z = q + 1 := (mem_filter.mp (mem_sdiff.mp hzA).1).2
      have hne_F : G.neighborFinset z ≠ da.LvII := fun heq => by
        have hsub : G.neighborFinset u ⊆ G.neighborFinset z := by
          intro x hx; rw [heq, HmyV2Data.LvII, hda2]; exact mem_insert_of_mem hx
        have hc := Finset.card_le_card (Finset.subset_inter hsub (Subset.rfl))
        rw [card_neighborFinset_eq_degree, hu_deg, Finset.inter_comm] at hc
        have hzu : z ≠ u := fun h => by rw [h] at hz_deg; omega
        have := hfree z u hzu; rw [Finset.inter_comm] at this; omega
      have h1 := hda_ext.2 _ (mem_union_left _ hzR) _
        (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) hne_F
      have hsub : {w, da.vstar} ⊆ G.neighborFinset z ∩ da.LvII := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
            ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase (mem_of_mem_erase hz))).symm,
            mem_insert_of_mem (hda2.symm ▸ hw_u)⟩
        · rw [mem_singleton.mp hx']; exact mem_inter.mpr ⟨hsz, mem_insert_self _ _⟩
      have hw_nes : w ≠ da.vstar := fun h => hs_nNu (h ▸ hw_u)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hw_nes] at hc
      omega
    rcases mem_union.mp hs_in with hs12 | hsR
    · rcases mem_union.mp hs12 with hsI | hsII
      · rcases mem_insert.mp hsI with h | h
        · exact absurd h.symm hv1_ne
        · exact h
      · exact absurd hsII hs_nII
    · exact absurd hsR hs_nR
  -- Count how many w ∈ W can hit a given pair (sa, sb)
  have hW_20 : 18 ≤ W.card := by exact_mod_cast hW_ge
  let F1 := W.filter fun w => ∃ hw : w ∈ W, (dw_fn w hw).vstar = dw1.vstar
  let F2 := W.filter fun w => ∃ hw : w ∈ W, (dw_fn w hw).vstar = dw2.vstar
  let F3 := W.filter fun w => ∃ hw : w ∈ W, (dw_fn w hw).vstar = dw3.vstar
  have hd12 : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    obtain ⟨hw1', e1⟩ := (mem_filter.mp h1).2
    obtain ⟨hw2', e2⟩ := (mem_filter.mp h2).2
    exact h12 (e1.symm.trans e2)
  have hd13 : Disjoint F1 F3 := by
    rw [Finset.disjoint_left]; intro w h1 h3
    obtain ⟨hw1', e1⟩ := (mem_filter.mp h1).2
    obtain ⟨hw3', e3⟩ := (mem_filter.mp h3).2
    exact h13 (e1.symm.trans e3)
  have hd23 : Disjoint F2 F3 := by
    rw [Finset.disjoint_left]; intro w h2 h3
    obtain ⟨hw2', e2⟩ := (mem_filter.mp h2).2
    obtain ⟨hw3', e3⟩ := (mem_filter.mp h3).2
    exact h23 (e2.symm.trans e3)
  have hsum_F : F1.card + F2.card + F3.card ≤ W.card := by
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩)]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _))
  -- Pick two of {1,2,3} whose union has card ≤ 2*W.card/3, so W \ (Fa ∪ Fb) has ≥ 7 elements
  have hpair_ex : ∀ (va : V) (hva : va ∈ G.neighborFinset u ∩ hmyV2 G q δ)
      (da : HmyV2Data G q δ va) (hda2 : da.v2 = u) (hda_ext : da.Extendable)
      (vb : V) (hvb : vb ∈ G.neighborFinset u ∩ hmyV2 G q δ)
      (db : HmyV2Data G q δ vb) (hdb2 : db.v2 = u) (hdb_ext : db.Extendable),
      da.vstar ≠ db.vstar →
      (W.filter fun w => ∃ hw : w ∈ W,
        (dw_fn w hw).vstar = da.vstar ∨ (dw_fn w hw).vstar = db.vstar).card + 4 ≤ W.card →
      False := by
    intro va hva da hda2 hda_ext vb hvb db hdb2 hdb_ext hab hsmall
    let BadStar := W.filter fun w => ∃ hw : w ∈ W,
      (dw_fn w hw).vstar = da.vstar ∨ (dw_fn w hw).vstar = db.vstar
    let BadU := W.filter fun w => ∃ hw : w ∈ W,
      (dw_fn w hw).v1 = da.vstar ∨ (dw_fn w hw).v1 = db.vstar
    have hBadU_le : BadU.card ≤ 2 := by
      have hsub : BadU ⊆ (W.filter fun w => ∃ hw : w ∈ W, (dw_fn w hw).v1 = da.vstar) ∪
          (W.filter fun w => ∃ hw : w ∈ W, (dw_fn w hw).v1 = db.vstar) := by
        intro w hw; obtain ⟨hwW', hdisj⟩ := (mem_filter.mp hw).2
        rcases hdisj with hc | hc
        · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hw).1, hwW', hc⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hw).1, hwW', hc⟩)
      have h1 : (W.filter fun w => ∃ hw : w ∈ W, (dw_fn w hw).v1 = da.vstar).card ≤ 1 := by
        rw [Finset.card_le_one]; intro x hx y hy
        obtain ⟨hxW, ex⟩ := (mem_filter.mp hx).2; obtain ⟨hyW, ey⟩ := (mem_filter.mp hy).2
        exact hdw1_inj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (ex.trans ey.symm)
      have h2 : (W.filter fun w => ∃ hw : w ∈ W, (dw_fn w hw).v1 = db.vstar).card ≤ 1 := by
        rw [Finset.card_le_one]; intro x hx y hy
        obtain ⟨hxW, ex⟩ := (mem_filter.mp hx).2; obtain ⟨hyW, ey⟩ := (mem_filter.mp hy).2
        exact hdw1_inj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (ex.trans ey.symm)
      have := Finset.card_le_card hsub
      have := Finset.card_union_le
        (W.filter fun w => ∃ hw : w ∈ W, (dw_fn w hw).v1 = da.vstar)
        (W.filter fun w => ∃ hw : w ∈ W, (dw_fn w hw).v1 = db.vstar)
      omega
    let Good := (W \ BadStar) \ BadU
    have hGood_ge : 2 ≤ Good.card := by
      have h1 := card_sdiff_ge_sub W BadStar
      have h2 := card_sdiff_ge_sub (W \ BadStar) BadU
      change BadStar.card + 4 ≤ W.card at hsmall
      dsimp only [Good]; omega
    obtain ⟨w4, hw4_g, w5, hw5_g, hw45⟩ := Finset.one_lt_card.mp (by omega : 1 < Good.card)
    have hw4 : w4 ∈ W := (mem_sdiff.mp (mem_sdiff.mp hw4_g).1).1
    have hw5 : w5 ∈ W := (mem_sdiff.mp (mem_sdiff.mp hw5_g).1).1
    have h4_sa : da.vstar ∈ G.neighborFinset (dw_fn w4 hw4).v1 :=
      hmem_u va hva da hda2 hda_ext w4 hw4
        (fun h => (mem_sdiff.mp (mem_sdiff.mp hw4_g).1).2 (mem_filter.mpr ⟨hw4, hw4, Or.inl h⟩))
        (fun h => (mem_sdiff.mp hw4_g).2 (mem_filter.mpr ⟨hw4, hw4, Or.inl h⟩))
    have h4_sb : db.vstar ∈ G.neighborFinset (dw_fn w4 hw4).v1 :=
      hmem_u vb hvb db hdb2 hdb_ext w4 hw4
        (fun h => (mem_sdiff.mp (mem_sdiff.mp hw4_g).1).2 (mem_filter.mpr ⟨hw4, hw4, Or.inr h⟩))
        (fun h => (mem_sdiff.mp hw4_g).2 (mem_filter.mpr ⟨hw4, hw4, Or.inr h⟩))
    have h5_sa : da.vstar ∈ G.neighborFinset (dw_fn w5 hw5).v1 :=
      hmem_u va hva da hda2 hda_ext w5 hw5
        (fun h => (mem_sdiff.mp (mem_sdiff.mp hw5_g).1).2 (mem_filter.mpr ⟨hw5, hw5, Or.inl h⟩))
        (fun h => (mem_sdiff.mp hw5_g).2 (mem_filter.mpr ⟨hw5, hw5, Or.inl h⟩))
    have h5_sb : db.vstar ∈ G.neighborFinset (dw_fn w5 hw5).v1 :=
      hmem_u vb hvb db hdb2 hdb_ext w5 hw5
        (fun h => (mem_sdiff.mp (mem_sdiff.mp hw5_g).1).2 (mem_filter.mpr ⟨hw5, hw5, Or.inr h⟩))
        (fun h => (mem_sdiff.mp hw5_g).2 (mem_filter.mpr ⟨hw5, hw5, Or.inr h⟩))
    have hu45 : (dw_fn w4 hw4).v1 ≠ (dw_fn w5 hw5).v1 := fun h => hw45 (hdw1_inj w4 hw4 w5 hw5 h)
    have hsub : {da.vstar, db.vstar} ⊆
        G.neighborFinset (dw_fn w4 hw4).v1 ∩ G.neighborFinset (dw_fn w5 hw5).v1 := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨h4_sa, h5_sa⟩
      · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨h4_sb, h5_sb⟩
    have hc := Finset.card_le_card hsub; rw [Finset.card_pair hab] at hc
    have := hfree _ _ hu45
    omega
  have h12_sub : (W.filter fun w => ∃ hw : w ∈ W,
      (dw_fn w hw).vstar = dw1.vstar ∨ (dw_fn w hw).vstar = dw2.vstar).card ≤ F1.card + F2.card :=
        by
    have hsub : (W.filter fun w => ∃ hw : w ∈ W,
        (dw_fn w hw).vstar = dw1.vstar ∨ (dw_fn w hw).vstar = dw2.vstar) ⊆ F1 ∪ F2 := by
      intro w hw; obtain ⟨hwW', hdisj⟩ := (mem_filter.mp hw).2
      rcases hdisj with hc | hc
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hw).1, hwW', hc⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hw).1, hwW', hc⟩)
    have := Finset.card_le_card hsub; have := Finset.card_union_le F1 F2; omega
  have h13_sub : (W.filter fun w => ∃ hw : w ∈ W,
      (dw_fn w hw).vstar = dw1.vstar ∨ (dw_fn w hw).vstar = dw3.vstar).card ≤ F1.card + F3.card :=
        by
    have hsub : (W.filter fun w => ∃ hw : w ∈ W,
        (dw_fn w hw).vstar = dw1.vstar ∨ (dw_fn w hw).vstar = dw3.vstar) ⊆ F1 ∪ F3 := by
      intro w hw; obtain ⟨hwW', hdisj⟩ := (mem_filter.mp hw).2
      rcases hdisj with hc | hc
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hw).1, hwW', hc⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hw).1, hwW', hc⟩)
    have := Finset.card_le_card hsub; have := Finset.card_union_le F1 F3; omega
  have h23_sub : (W.filter fun w => ∃ hw : w ∈ W,
      (dw_fn w hw).vstar = dw2.vstar ∨ (dw_fn w hw).vstar = dw3.vstar).card ≤ F2.card + F3.card :=
        by
    have hsub : (W.filter fun w => ∃ hw : w ∈ W,
        (dw_fn w hw).vstar = dw2.vstar ∨ (dw_fn w hw).vstar = dw3.vstar) ⊆ F2 ∪ F3 := by
      intro w hw; obtain ⟨hwW', hdisj⟩ := (mem_filter.mp hw).2
      rcases hdisj with hc | hc
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hw).1, hwW', hc⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hw).1, hwW', hc⟩)
    have := Finset.card_le_card hsub; have := Finset.card_union_le F2 F3; omega
  rcases le_or_gt (F1.card + F2.card + 4) W.card with h | h
  · exact hpair_ex w1 hw1 dw1 hw1_2 hw1_e w2 hw2 dw2 hw2_2 hw2_e h12 (by omega)
  · rcases le_or_gt (F1.card + F3.card + 4) W.card with h' | h'
    · exact hpair_ex w1 hw1 dw1 hw1_2 hw1_e w3 hw3 dw3 hw3_2 hw3_e h13 (by omega)
    · exact hpair_ex w2 hw2 dw2 hw2_2 hw2_e w3 hw3 dw3 hw3_2 hw3_e h23 (by omega)

private lemma oneIntersecting_mono {V : Type*} [DecidableEq V] {q : ℕ} {F₁ F₂ : Finset (Finset V)}
    (h : OneIntersecting q F₁) (hsub : F₂ ⊆ F₁) : OneIntersecting q F₂ :=
  ⟨fun f hf => h.1 f (hsub hf), fun f₁ hf₁ f₂ hf₂ hne => h.2 f₁ (hsub hf₁) f₂ (hsub hf₂) hne⟩

/-- Helper for Claims 5.16–5.18: if `R ∪ {L}` is 1-intersecting and `|L ∩ dv.LvI| = 1` or
`|L ∩ dv.LvII| = 1` for an extendable `dv`, then `R ∪ {L, dv.LvI, dv.LvII}` is 1-intersecting. -/
lemma hmy_extend_with_line {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq2 : 2 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {δ : ℚ} (hδq : 2 < δ * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hR : OneIntersecting q (hmyR G q δ))
    {L : Finset V} (hRL : OneIntersecting q (hmyR G q δ ∪ {L}))
    {v : V} (hv : v ∈ hmyV2 G q δ) (dv : HmyV2Data G q δ v) (hdv : dv.Extendable)
    (h1 : (L ∩ dv.LvI).card = 1 ∨ (L ∩ dv.LvII).card = 1) :
    OneIntersecting q (hmyR G q δ ∪ {L, dv.LvI, dv.LvII}) := by
  have hq1 : 1 ≤ q := by omega
  have h511 := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hv dv
  let Rrest := ((G.neighborFinset v).erase dv.v1).erase dv.v2
  have hv_deg : G.degree v = q + 1 := (mem_filter.mp (mem_filter.mp hv).1).2
  have hRrest_card : Rrest.card = q - 1 := by
    have hv2_er : dv.v2 ∈ (G.neighborFinset v).erase dv.v1 :=
      mem_erase.mpr ⟨dv.hv12.symm, (mem_inter.mp dv.hv2_mem).1⟩
    rw [Finset.card_erase_of_mem hv2_er, Finset.card_erase_of_mem (mem_inter.mp dv.hv1_mem).1,
      card_neighborFinset_eq_degree, hv_deg]
    omega
  let e := Rrest.equivFin
  rcases h1 with hI | hII
  · have hRLI : OneIntersecting q (hmyR G q δ ∪ {L, dv.LvI}) := by
      refine ⟨fun f hf => ?_, fun f1 hf1 f2 hf2 hne => ?_⟩
      · rcases mem_union.mp hf with h | h
        · exact hR.1 f h
        · rcases mem_insert.mp h with hL | h'
          · rw [hL]; exact hRL.1 L (mem_union_right _ (mem_singleton_self _))
          · rw [mem_singleton.mp h']; exact h511.1
      · rcases mem_union.mp hf1 with h1' | h1' <;> rcases mem_union.mp hf2 with h2' | h2'
        · exact hR.2 f1 h1' f2 h2' hne
        · rcases mem_insert.mp h2' with h2L | h2''
          · rw [h2L] at hne ⊢
            exact hRL.2 f1 (mem_union_left _ h1') L (mem_union_right _ (mem_singleton_self _)) hne
          · rw [mem_singleton.mp h2''] at hne ⊢
            exact hdv.2 f1 (mem_union_left _ h1') dv.LvI (mem_union_right _ (mem_insert_self
              _ _)) hne
        · rcases mem_insert.mp h1' with h1L | h1''
          · rw [h1L] at hne ⊢
            exact hRL.2 L (mem_union_right _ (mem_singleton_self _)) f2 (mem_union_left _
              h2') hne
          · rw [mem_singleton.mp h1''] at hne ⊢
            exact hdv.2 dv.LvI (mem_union_right _ (mem_insert_self _ _)) f2 (mem_union_left _
              h2') hne
        · rcases mem_insert.mp h1' with h1L | h1'' <;> rcases mem_insert.mp h2' with h2L | h2''
          · exact absurd (h1L.trans h2L.symm) hne
          · rw [h1L, mem_singleton.mp h2'']; exact hI
          · rw [h2L, mem_singleton.mp h1'', Finset.inter_comm]; exact hI
          · rw [mem_singleton.mp h1'', mem_singleton.mp h2''] at hne; exact absurd rfl hne
    have heq : hmyR G q δ ∪ {L, dv.LvI, dv.LvII} = (hmyR G q δ ∪ {L, dv.LvI}) ∪ {dv.LvII} := by
      ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
    rw [heq]
    refine hmy_lemma_2_5 hq1 hV hRLI (fun f hf => by rw [mem_singleton.mp hf]; exact h511.2.1) ?_
    intro f hf; rw [mem_singleton.mp hf]
    let hs : Fin q → Finset V := fun i =>
      if hi : i.1 < q - 1 then G.neighborFinset (e.symm ⟨i.1, by rw [hRrest_card]; exact hi⟩).1
      else dv.LvI
    refine ⟨hs, v, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; by_cases hi : i.1 < q - 1
      · simp only [hs, dite_eq_left hi]
        have hz := (e.symm ⟨i.1, by rw [hRrest_card]; exact hi⟩).2
        exact mem_union_left _ (mem_image.mpr ⟨_, dv.hA_rest _
          (mem_of_mem_erase (mem_of_mem_erase hz))
          (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1, rfl⟩)
      · simp only [hs,
        dite_eq_right hi]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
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
          dv.hv2_mem).1).symm)
    · intro i; by_cases hi : i.1 < q - 1
      · simp only [hs, dite_eq_left hi]
        have hz := (e.symm ⟨i.1, by rw [hRrest_card]; exact hi⟩).2
        exact (mem_neighborFinset _ _ _).mpr
          ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase (mem_of_mem_erase hz))).symm
      · simp only [hs, dite_eq_right hi]
        exact mem_insert_of_mem
          ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
            dv.hv1_mem).1).symm)
    · intro x hxII hx_all
      have hxI := hx_all ⟨q - 1, by omega⟩
      simp only [hs, dite_eq_right (lt_irrefl (q - 1))] at hxI
      have hmem : x ∈ dv.LvI ∩ dv.LvII := mem_inter.mpr ⟨hxI, hxII⟩
      rw [h511.2.2.1, mem_singleton] at hmem; exact hmem
  · have hRLII : OneIntersecting q (hmyR G q δ ∪ {L, dv.LvII}) := by
      refine ⟨fun f hf => ?_, fun f1 hf1 f2 hf2 hne => ?_⟩
      · rcases mem_union.mp hf with h | h
        · exact hR.1 f h
        · rcases mem_insert.mp h with hL | h'
          · rw [hL]; exact hRL.1 L (mem_union_right _ (mem_singleton_self _))
          · rw [mem_singleton.mp h']; exact h511.2.1
      · rcases mem_union.mp hf1 with h1' | h1' <;> rcases mem_union.mp hf2 with h2' | h2'
        · exact hR.2 f1 h1' f2 h2' hne
        · rcases mem_insert.mp h2' with h2L | h2''
          · rw [h2L] at hne ⊢
            exact hRL.2 f1 (mem_union_left _ h1') L (mem_union_right _ (mem_singleton_self _)) hne
          · rw [mem_singleton.mp h2''] at hne ⊢
            exact hdv.2 f1 (mem_union_left _ h1') dv.LvII
              (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) hne
        · rcases mem_insert.mp h1' with h1L | h1''
          · rw [h1L] at hne ⊢
            exact hRL.2 L (mem_union_right _ (mem_singleton_self _)) f2 (mem_union_left _
              h2') hne
          · rw [mem_singleton.mp h1''] at hne ⊢
            exact hdv.2 dv.LvII (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))
              f2 (mem_union_left _ h2') hne
        · rcases mem_insert.mp h1' with h1L | h1'' <;> rcases mem_insert.mp h2' with h2L | h2''
          · exact absurd (h1L.trans h2L.symm) hne
          · rw [h1L, mem_singleton.mp h2'']; exact hII
          · rw [h2L, mem_singleton.mp h1'', Finset.inter_comm]; exact hII
          · rw [mem_singleton.mp h1'', mem_singleton.mp h2''] at hne; exact absurd rfl hne
    have heq : hmyR G q δ ∪ {L, dv.LvI, dv.LvII} = (hmyR G q δ ∪ {L, dv.LvII}) ∪ {dv.LvI} := by
      ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
    rw [heq]
    refine hmy_lemma_2_5 hq1 hV hRLII (fun f hf => by rw [mem_singleton.mp hf]; exact h511.1) ?_
    intro f hf; rw [mem_singleton.mp hf]
    let hs : Fin q → Finset V := fun i =>
      if hi : i.1 < q - 1 then G.neighborFinset (e.symm ⟨i.1, by rw [hRrest_card]; exact hi⟩).1
      else dv.LvII
    refine ⟨hs, v, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; by_cases hi : i.1 < q - 1
      · simp only [hs, dite_eq_left hi]
        have hz := (e.symm ⟨i.1, by rw [hRrest_card]; exact hi⟩).2
        exact mem_union_left _ (mem_image.mpr ⟨_, dv.hA_rest _
          (mem_of_mem_erase (mem_of_mem_erase hz))
          (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1, rfl⟩)
      · simp only [hs,
        dite_eq_right hi]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
    · have huniv := h511.2.2.2.1
      ext x; simp only [mem_union, mem_biUnion, mem_univ, true_and, iff_true]
      have hx := huniv ▸ mem_univ x
      rcases mem_union.mp hx with hI_II | hxR
      · rcases mem_union.mp hI_II with hxI | hxII
        · left; exact hxI
        · right; refine ⟨⟨q - 1, by omega⟩, ?_⟩
          simp only [hs, dite_eq_right (lt_irrefl (q - 1))]; exact hxII
      · rcases mem_biUnion.mp hxR with ⟨z, hz, hxz⟩
        let idx := (e ⟨z, hz⟩).1
        have hidx : idx < q - 1 := by rw [← hRrest_card]; exact (e ⟨z, hz⟩).2
        right; refine ⟨⟨idx, by omega⟩, ?_⟩
        simp only [hs, dite_eq_left hidx]
        have heq_z : (e.symm ⟨idx, by rw [hRrest_card]; exact hidx⟩) = ⟨z, hz⟩ := by simp [idx]
        rw [heq_z]; exact hxz
    · exact mem_insert_of_mem
        ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
          dv.hv1_mem).1).symm)
    · intro i; by_cases hi : i.1 < q - 1
      · simp only [hs, dite_eq_left hi]
        have hz := (e.symm ⟨i.1, by rw [hRrest_card]; exact hi⟩).2
        exact (mem_neighborFinset _ _ _).mpr
          ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase (mem_of_mem_erase hz))).symm
      · simp only [hs, dite_eq_right hi]
        exact mem_insert_of_mem
          ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
            dv.hv2_mem).1).symm)
    · intro x hxI hx_all
      have hxII := hx_all ⟨q - 1, by omega⟩
      simp only [hs, dite_eq_right (lt_irrefl (q - 1))] at hxII
      have hmem : x ∈ dv.LvI ∩ dv.LvII := mem_inter.mpr ⟨hxI, hxII⟩
      rw [h511.2.2.1, mem_singleton] at hmem; exact hmem

/-- HMY Claim 5.16: intersection vector of two independent edges `(LvI, LvII)` and `(LwI, LwII)`. -/
lemma hmy_claim_5_16 {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq_even : Even q) (hq4 : 4 ≤ q) (hV : Fintype.card V = q ^ 2 + q + 1)
    {δ : ℚ} (hδq : 2 < δ * (q : ℚ))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    (hR : OneIntersecting q (hmyR G q δ))
    {v : V} (hv : v ∈ hmyV2 G q δ) (dv : HmyV2Data G q δ v) (hdv : dv.Extendable)
    {w : V} (hw : w ∈ hmyV2 G q δ) (dw : HmyV2Data G q δ w) (hdw : dw.Extendable)
    (hneI : dv.LvI ≠ dw.LvI) (hneII : dv.LvII ≠ dw.LvII) :
    let a := (dv.LvI ∩ dw.LvI).card
    let b := (dv.LvI ∩ dw.LvII).card
    let c := (dv.LvII ∩ dw.LvI).card
    let d := (dv.LvII ∩ dw.LvII).card
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
    (a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 2) ∨
    (a = 0 ∧ b = 2 ∧ c = 2 ∧ d = 0) ∨
    (a = 0 ∧ b = 2 ∧ c = 2 ∧ d = q) := by
  have hq2 : 2 ≤ q := by omega
  have h511v := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hv dv
  have h511w := hmy_claim_5_11 hq_even hq2 hV hδq G hfree hR hw dw
  -- Helper: if R ∪ {dv.LvI, dv.LvII, dw.LvI, dw.LvII} is 1-intersecting, then (1,1,1,1)
  have h1111 : OneIntersecting q (hmyR G q δ ∪ {dv.LvI, dv.LvII, dw.LvI, dw.LvII}) →
      (dv.LvI ∩ dw.LvI).card = 1 ∧ (dv.LvI ∩ dw.LvII).card = 1 ∧
      (dv.LvII ∩ dw.LvI).card = 1 ∧ (dv.LvII ∩ dw.LvII).card = 1 := by
    intro hAll
    have hne_I_II : dv.LvI ≠ dw.LvII := fun heq => by
      have hsub : G.neighborFinset dv.v1 ∩ G.neighborFinset dw.v2 ⊆ dv.LvI := fun z hz =>
        mem_insert_of_mem (mem_inter.mp hz).1
      -- actually N(dv.v1) ⊆ dw.LvII = insert dw.vstar (N(dw.v2))
      have hv1_deg : G.degree dv.v1 = q := (mem_filter.mp (mem_inter.mp dv.hv1_mem).2).2
      have hv2_deg : G.degree dw.v2 = q := (mem_filter.mp (mem_inter.mp dw.hv2_mem).2).2
      have hsub2 : G.neighborFinset dv.v1 \ {dw.vstar} ⊆ G.neighborFinset dw.v2 := by
        intro z hz
        have hzI : z ∈ dv.LvI := mem_insert_of_mem (mem_sdiff.mp hz).1
        rw [heq] at hzI
        rcases mem_insert.mp hzI with rfl | hz2
        · exact False.elim ((mem_sdiff.mp hz).2 (mem_singleton.mpr rfl))
        · exact hz2
      have hne12 : dv.v1 ≠ dw.v2 := by
        intro h
        have hv2_v : dw.v2 ∈ G.neighborFinset v := h ▸ (mem_inter.mp dv.hv1_mem).1
        have hv1_w : dv.v1 ∈ G.neighborFinset w := h.symm ▸ (mem_inter.mp dw.hv2_mem).1
        -- N(v) ∩ N(dw.v2) has size 0 (dv.hv1_iso) vs N(w) ∩ N(dw.v2) has size 1!
        -- Wait: dv.LvI = dw.LvII means insert dv.v1 (N(dv.v1)) = insert dw.vstar (N(dw.v2)).
        -- If dv.v1 = dw.v2, then N(dv.v1) = N(dw.v2), so dw.vstar = dv.v1, impossible since
        -- dw.vstar ∉ N(w)!
        have : dv.v1 ∈ dw.LvII := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp this with heq' | hmem
        · exact dw.hvstar_nNv (mem_insert_of_mem (heq' ▸ h ▸ (mem_inter.mp dw.hv2_mem).1))
        · exact G.notMem_neighborFinset_self dv.v1 (h ▸ hmem)
      have hc := Finset.card_le_card (Finset.subset_inter hsub2 (Subset.rfl))
      have hle1 : (G.neighborFinset dv.v1 \ {dw.vstar}).card ≤
          (G.neighborFinset dv.v1 ∩ G.neighborFinset dw.v2).card := by
        refine Finset.card_le_card fun z hz => mem_inter.mpr ⟨(mem_sdiff.mp hz).1, hsub2 hz⟩
      have hsd := card_sdiff_ge_sub (G.neighborFinset dv.v1) {dw.vstar}
      rw [card_neighborFinset_eq_degree, hv1_deg, card_singleton] at hsd
      have := hfree dv.v1 dw.v2 hne12
      omega
    have hne_II_I : dv.LvII ≠ dw.LvI := fun heq => by
      have hv1_deg : G.degree dw.v1 = q := (mem_filter.mp (mem_inter.mp dw.hv1_mem).2).2
      have hsub2 : G.neighborFinset dw.v1 \ {dv.vstar} ⊆ G.neighborFinset dv.v2 := by
        intro z hz
        have hzI : z ∈ dw.LvI := mem_insert_of_mem (mem_sdiff.mp hz).1
        rw [← heq] at hzI
        rcases mem_insert.mp hzI with rfl | hz2
        · exact False.elim ((mem_sdiff.mp hz).2 (mem_singleton.mpr rfl))
        · exact hz2
      have hne12 : dw.v1 ≠ dv.v2 := by
        intro h
        have : dw.v1 ∈ dv.LvII := heq.symm ▸ mem_insert_self _ _
        rcases mem_insert.mp this with heq' | hmem
        · exact dv.hvstar_nNv (mem_insert_of_mem (heq' ▸ h ▸ (mem_inter.mp dv.hv2_mem).1))
        · exact G.notMem_neighborFinset_self dw.v1 (h ▸ hmem)
      have hle1 : (G.neighborFinset dw.v1 \ {dv.vstar}).card ≤
          (G.neighborFinset dw.v1 ∩ G.neighborFinset dv.v2).card :=
        Finset.card_le_card fun z hz => mem_inter.mpr ⟨(mem_sdiff.mp hz).1, hsub2 hz⟩
      have hsd := card_sdiff_ge_sub (G.neighborFinset dw.v1) {dv.vstar}
      rw [card_neighborFinset_eq_degree, hv1_deg, card_singleton] at hsd
      have := hfree dw.v1 dv.v2 hne12
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hAll.2 _ (mem_union_right _ (mem_insert_self _ _)) _
        (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) hneI
    · exact hAll.2 _ (mem_union_right _ (mem_insert_self _ _)) _
        (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
          (mem_singleton_self _))))) hne_I_II
    · exact hAll.2 _ (mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _))) _
        (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))) hne_II_I
    · rw [Finset.inter_comm]
      exact hAll.2 _ (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem
        (mem_insert_of_mem (mem_singleton_self _))))) _
        (mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _))) hneII.symm
  by_cases ha1 : (dv.LvI ∩ dw.LvI).card = 1
  · left
    have hRw : OneIntersecting q (hmyR G q δ ∪ {dv.LvI, dw.LvI, dw.LvII}) :=
      hmy_extend_with_line hq_even hq2 hV hδq G hfree hR
        (oneIntersecting_mono hdv (Finset.union_subset_union_right
          (Finset.singleton_subset_iff.mpr (mem_insert_self _ _))))
        hw dw hdw (Or.inl ha1)
    have hAll : OneIntersecting q (hmyR G q δ ∪ {dv.LvI, dv.LvII, dw.LvI, dw.LvII}) := by
      -- apply hmy_extend_with_line to L = dw.LvI on v? No, L = dw.LvI + L = dw.LvII!
      have h1 := hmy_extend_with_line hq_even hq2 hV hδq G hfree hR
        (oneIntersecting_mono hdw (Finset.union_subset_union_right
          (Finset.singleton_subset_iff.mpr (mem_insert_self _ _))))
        hv dv hdv (Or.inl (by rw [Finset.inter_comm]; exact ha1))
      have h2 := hmy_extend_with_line hq_even hq2 hV hδq G hfree hR
        (oneIntersecting_mono hdw (Finset.union_subset_union_right
          (Finset.singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _)))))
        hv dv hdv (Or.inl (by
          -- (dw.LvII ∩ dv.LvI).card = 1 from hRw!
          have hne_I_II : dv.LvI ≠ dw.LvII := fun heq => by
            have := hRw.2 dv.LvI (mem_union_right _ (mem_insert_self _ _))
              dw.LvI (mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _))) hneI
            have := h511w.2.2.1
            rw [← heq] at this
            -- wait: dw.LvI ∩ dw.LvII = {w}, while dv.LvI = dw.LvII -> |dv.LvI ∩ dw.LvI| = 1 (ok),
            -- wait: we already know dv.LvI ≠ dw.LvII? Let's just use hRw directly for dw.LvII ∩
            -- dv.LvI!
            -- Actually we don't need hne_I_II if we check h1 and hRw!
            exact absurd (heq ▸ rfl : dv.LvI = dw.LvII) (fun h => by
              have hsub : G.neighborFinset dv.v1 \ {dw.vstar} ⊆ G.neighborFinset dw.v2 := by
                intro z hz; have hzI : z ∈ dv.LvI := mem_insert_of_mem (mem_sdiff.mp hz).1
                rw [h] at hzI; rcases mem_insert.mp hzI with rfl | hz2
                · exact False.elim ((mem_sdiff.mp hz).2 (mem_singleton.mpr rfl))
                · exact hz2
              have hv1_deg : G.degree dv.v1 = q := (mem_filter.mp (mem_inter.mp dv.hv1_mem).2).2
              have hne12 : dv.v1 ≠ dw.v2 := fun heq' => by
                have : dv.v1 ∈ dw.LvII := h ▸ mem_insert_self _ _
                rcases mem_insert.mp this with heq'' | hmem
                · exact dw.hvstar_nNv
                    (mem_insert_of_mem (heq'' ▸ heq' ▸ (mem_inter.mp dw.hv2_mem).1))
                · exact G.notMem_neighborFinset_self dv.v1 (heq' ▸ hmem)
              have hle1 : (G.neighborFinset dv.v1 \ {dw.vstar}).card ≤
                  (G.neighborFinset dv.v1 ∩ G.neighborFinset dw.v2).card :=
                Finset.card_le_card fun z hz => mem_inter.mpr ⟨(mem_sdiff.mp hz).1, hsub hz⟩
              have hsd := card_sdiff_ge_sub (G.neighborFinset dv.v1) {dw.vstar}
              rw [card_neighborFinset_eq_degree, hv1_deg, card_singleton] at hsd
              have := hfree dv.v1 dw.v2 hne12; omega)
          rw [Finset.inter_comm]
          exact hRw.2 dv.LvI (mem_union_right _ (mem_insert_self _ _))
            dw.LvII (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self
              _))))
            hne_I_II))
      refine ⟨fun f hf => ?_, fun f1 hf1 f2 hf2 hne => ?_⟩
      · rcases mem_union.mp hf with h | h
        · exact hR.1 f h
        · rcases mem_insert.mp h with rfl | h
          · exact h511v.1
          · rcases mem_insert.mp h with rfl | h
            · exact h511v.2.1
            · rcases mem_insert.mp h with rfl | h
              · exact h511w.1
              · rw [mem_singleton.mp h]; exact h511w.2.1
      · have m1 : ∀ x ∈ hmyR G q δ ∪ {dv.LvI, dv.LvII, dw.LvI, dw.LvII},
            x = dw.LvII ∨ x ∈ hmyR G q δ ∪ {dw.LvI, dv.LvI, dv.LvII} := by
          intro x hx; rcases mem_union.mp hx with h | h
          · exact Or.inr (mem_union_left _ h)
          · rcases mem_insert.mp h with rfl | h
            · exact Or.inr (mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _)))
            · rcases mem_insert.mp h with rfl | h
              · exact Or.inr (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem
                  (mem_singleton_self _))))
              · rcases mem_insert.mp h with rfl | h
                · exact Or.inr (mem_union_right _ (mem_insert_self _ _))
                · rw [mem_singleton.mp h]; exact Or.inl rfl
        have m2 : ∀ x ∈ hmyR G q δ ∪ {dv.LvI, dv.LvII, dw.LvI, dw.LvII},
            x = dw.LvI ∨ x ∈ hmyR G q δ ∪ {dw.LvII, dv.LvI, dv.LvII} := by
          intro x hx; rcases mem_union.mp hx with h | h
          · exact Or.inr (mem_union_left _ h)
          · rcases mem_insert.mp h with rfl | h
            · exact Or.inr (mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _)))
            · rcases mem_insert.mp h with rfl | h
              · exact Or.inr (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem
                  (mem_singleton_self _))))
              · rcases mem_insert.mp h with rfl | h
                · exact Or.inl rfl
                · rw [mem_singleton.mp h]; exact Or.inr (mem_union_right _ (mem_insert_self _ _))
        rcases m1 f1 hf1 with rfl | h1a <;> rcases m1 f2 hf2 with rfl | h2a
        · exact absurd rfl hne
        · rcases m2 f2 hf2 with rfl | h2b
          · exact hdw.2 _ (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) _
              (mem_union_right _ (mem_insert_self _ _)) hne
          · exact h2.2 _ (mem_union_right _ (mem_insert_self _ _)) _ h2b hne
        · rcases m2 f1 hf1 with rfl | h1b
          · exact hdw.2 _ (mem_union_right _ (mem_insert_self _ _)) _
              (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) hne
          · exact h2.2 _ h1b _ (mem_union_right _ (mem_insert_self _ _)) hne
        · exact h1.2 _ h1a _ h2a hne
    exact h1111 hAll
  -- For the remaining cases, we need the sunflower count for L ∈ {dw.LvI, dw.LvII} on v (when v ∉
  -- L)
  -- and for L ∈ {dv.LvI, dv.LvII} on w (when w ∉ L).
  have hsunflower_v : ∀ L : Finset V, OneIntersecting q (hmyR G q δ ∪ {L}) →
      L.card = q + 1 → v ∉ L → (L ∩ dv.LvI).card + (L ∩ dv.LvII).card = 2 := by
    intro L hRL hLcard hvL
    let Rrest := ((G.neighborFinset v).erase dv.v1).erase dv.v2
    have hv_deg : G.degree v = q + 1 := (mem_filter.mp (mem_filter.mp hv).1).2
    have hRrest_card : Rrest.card = q - 1 := by
      have hv2_er : dv.v2 ∈ (G.neighborFinset v).erase dv.v1 :=
        mem_erase.mpr ⟨dv.hv12.symm, (mem_inter.mp dv.hv2_mem).1⟩
      rw [Finset.card_erase_of_mem hv2_er, Finset.card_erase_of_mem (mem_inter.mp dv.hv1_mem).1,
        card_neighborFinset_eq_degree, hv_deg]
      omega
    have hL_split : L = (L ∩ dv.LvI) ∪ (L ∩ dv.LvII) ∪
        Rrest.biUnion (fun z => L ∩ G.neighborFinset z) := by
      ext x; simp only [mem_union, mem_inter, mem_biUnion]
      constructor
      · intro hx
        have hxu : x ∈ dv.LvI ∪ dv.LvII ∪ Rrest.biUnion (fun z => G.neighborFinset z) := by
          rw [h511v.2.2.2.1]; exact mem_univ x
        rcases mem_union.mp hxu with hI_II | hR'
        · rcases mem_union.mp hI_II with h1 | h2
          · exact Or.inl (Or.inl ⟨hx, h1⟩)
          · exact Or.inl (Or.inr ⟨hx, h2⟩)
        · rcases mem_biUnion.mp hR' with ⟨z, hz, hxz⟩
          exact Or.inr ⟨z, hz, hx, hxz⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨z, _, hx, _⟩) <;> exact hx
    have hd_12 : Disjoint (L ∩ dv.LvI) (L ∩ dv.LvII) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hxI2 : x ∈ dv.LvI ∩ dv.LvII := mem_inter.mpr ⟨(mem_inter.mp hx1).2, (mem_inter.mp hx2).2⟩
      rw [h511v.2.2.1, mem_singleton] at hxI2
      exact hvL (hxI2 ▸ (mem_inter.mp hx1).1)
    have hd_12_R : Disjoint ((L ∩ dv.LvI) ∪ (L ∩ dv.LvII))
        (Rrest.biUnion (fun z => L ∩ G.neighborFinset z)) := by
      rw [Finset.disjoint_left]; intro x hx12 hxR
      rcases mem_biUnion.mp hxR with ⟨z, hz, hz_inter⟩
      have hxL := (mem_inter.mp hz_inter).1
      have hxz := (mem_inter.mp hz_inter).2
      have hx_nev : x ≠ v := fun h => hvL (h ▸ hxL)
      have hzv : z ∈ G.neighborFinset v := mem_of_mem_erase (mem_of_mem_erase hz)
      have hzv1 : z ≠ dv.v1 := (mem_erase.mp (mem_of_mem_erase hz)).1
      have hzv2 : z ≠ dv.v2 := (mem_erase.mp hz).1
      rcases mem_union.mp hx12 with hx1 | hx2
      · rcases mem_insert.mp (mem_inter.mp hx1).2 with rfl | hxv1
        · exact Finset.disjoint_left.mp dv.hv1_iso
            ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hxz).symm) hzv
        · have hv_in : v ∈ G.neighborFinset dv.v1 ∩ G.neighborFinset z :=
            mem_inter.mpr
              ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                dv.hv1_mem).1).symm,
              (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hzv).symm⟩
          have hsub : {v, x} ⊆ G.neighborFinset dv.v1 ∩ G.neighborFinset z := by
            intro y hy; rcases mem_insert.mp hy with rfl | hy'
            · exact hv_in
            · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨hxv1, hxz⟩
          have hc := Finset.card_le_card hsub; rw [Finset.card_pair hx_nev.symm] at hc
          have := hfree dv.v1 z hzv1.symm; omega
      · rcases mem_insert.mp (mem_inter.mp hx2).2 with rfl | hxv2
        · exact dv.hvstar_nNu z hzv hxz
        · have hv_in : v ∈ G.neighborFinset dv.v2 ∩ G.neighborFinset z :=
            mem_inter.mpr
              ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                dv.hv2_mem).1).symm,
              (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hzv).symm⟩
          have hsub : {v, x} ⊆ G.neighborFinset dv.v2 ∩ G.neighborFinset z := by
            intro y hy; rcases mem_insert.mp hy with rfl | hy'
            · exact hv_in
            · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨hxv2, hxz⟩
          have hc := Finset.card_le_card hsub; rw [Finset.card_pair hx_nev.symm] at hc
          have := hfree dv.v2 z hzv2.symm; omega
    have hd_RR : (Rrest : Set V).PairwiseDisjoint (fun z => L ∩ G.neighborFinset z) := by
      intro z1 hz1 z2 hz2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hx_nev : x ≠ v := fun h => hvL (h ▸ (mem_inter.mp hx1).1)
      have hv1 : v ∈ G.neighborFinset z1 :=
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase
          (mem_of_mem_erase
          hz1))).symm
      have hv2 : v ∈ G.neighborFinset z2 :=
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase
          (mem_of_mem_erase
          hz2))).symm
      have hsub : {v, x} ⊆ G.neighborFinset z1 ∩ G.neighborFinset z2 := by
        intro y hy; rcases mem_insert.mp hy with rfl | hy'
        · exact mem_inter.mpr ⟨hv1, hv2⟩
        · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨(mem_inter.mp hx1).2,
          (mem_inter.mp hx2).2⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_pair hx_nev.symm] at hc
      have := hfree z1 z2 hne; omega
    have hcard : L.card = (L ∩ dv.LvI).card + (L ∩ dv.LvII).card + Rrest.card := by
      conv_lhs => rw [hL_split]
      rw [Finset.card_union_of_disjoint hd_12_R, Finset.card_union_of_disjoint hd_12,
        Finset.card_biUnion hd_RR]
      congr 1
      calc ∑ z ∈ Rrest, (L ∩ G.neighborFinset z).card
          = ∑ _z ∈ Rrest, 1 := Finset.sum_congr rfl fun z hz => by
            have hzA := dv.hA_rest z (mem_of_mem_erase (mem_of_mem_erase hz))
              (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1
            have hne : L ≠ G.neighborFinset z := fun h => hvL (h ▸ (mem_neighborFinset _ _ _).mpr
              ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase (mem_of_mem_erase hz))).symm)
            exact hRL.2 L (mem_union_right _ (mem_singleton_self _))
              (G.neighborFinset z) (mem_union_left _ (mem_image.mpr ⟨z, hzA, rfl⟩)) hne
        _ = Rrest.card := by simp
    omega
  -- Symmetric helper on w:
  have hsunflower_w : ∀ L : Finset V, OneIntersecting q (hmyR G q δ ∪ {L}) →
      L.card = q + 1 → w ∉ L → (L ∩ dw.LvI).card + (L ∩ dw.LvII).card = 2 := by
    intro L hRL hLcard hwL
    let Rrest := ((G.neighborFinset w).erase dw.v1).erase dw.v2
    have hw_deg : G.degree w = q + 1 := (mem_filter.mp (mem_filter.mp hw).1).2
    have hRrest_card : Rrest.card = q - 1 := by
      have hw2_er : dw.v2 ∈ (G.neighborFinset w).erase dw.v1 :=
        mem_erase.mpr ⟨dw.hv12.symm, (mem_inter.mp dw.hv2_mem).1⟩
      rw [Finset.card_erase_of_mem hw2_er, Finset.card_erase_of_mem (mem_inter.mp dw.hv1_mem).1,
        card_neighborFinset_eq_degree, hw_deg]
      omega
    have hL_split : L = (L ∩ dw.LvI) ∪ (L ∩ dw.LvII) ∪
        Rrest.biUnion (fun z => L ∩ G.neighborFinset z) := by
      ext x; simp only [mem_union, mem_inter, mem_biUnion]
      constructor
      · intro hx
        have hxu : x ∈ dw.LvI ∪ dw.LvII ∪ Rrest.biUnion (fun z => G.neighborFinset z) := by
          rw [h511w.2.2.2.1]; exact mem_univ x
        rcases mem_union.mp hxu with hI_II | hR'
        · rcases mem_union.mp hI_II with h1 | h2
          · exact Or.inl (Or.inl ⟨hx, h1⟩)
          · exact Or.inl (Or.inr ⟨hx, h2⟩)
        · rcases mem_biUnion.mp hR' with ⟨z, hz, hxz⟩
          exact Or.inr ⟨z, hz, hx, hxz⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨z, _, hx, _⟩) <;> exact hx
    have hd_12 : Disjoint (L ∩ dw.LvI) (L ∩ dw.LvII) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hxI2 : x ∈ dw.LvI ∩ dw.LvII := mem_inter.mpr ⟨(mem_inter.mp hx1).2, (mem_inter.mp hx2).2⟩
      rw [h511w.2.2.1, mem_singleton] at hxI2
      exact hwL (hxI2 ▸ (mem_inter.mp hx1).1)
    have hd_12_R : Disjoint ((L ∩ dw.LvI) ∪ (L ∩ dw.LvII))
        (Rrest.biUnion (fun z => L ∩ G.neighborFinset z)) := by
      rw [Finset.disjoint_left]; intro x hx12 hxR
      rcases mem_biUnion.mp hxR with ⟨z, hz, hz_inter⟩
      have hxL := (mem_inter.mp hz_inter).1
      have hxz := (mem_inter.mp hz_inter).2
      have hx_new : x ≠ w := fun h => hwL (h ▸ hxL)
      have hzw : z ∈ G.neighborFinset w := mem_of_mem_erase (mem_of_mem_erase hz)
      have hzw1 : z ≠ dw.v1 := (mem_erase.mp (mem_of_mem_erase hz)).1
      have hzw2 : z ≠ dw.v2 := (mem_erase.mp hz).1
      rcases mem_union.mp hx12 with hx1 | hx2
      · rcases mem_insert.mp (mem_inter.mp hx1).2 with rfl | hxw1
        · exact Finset.disjoint_left.mp dw.hv1_iso
            ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hxz).symm) hzw
        · have hw_in : w ∈ G.neighborFinset dw.v1 ∩ G.neighborFinset z :=
            mem_inter.mpr
              ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                dw.hv1_mem).1).symm,
              (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hzw).symm⟩
          have hsub : {w, x} ⊆ G.neighborFinset dw.v1 ∩ G.neighborFinset z := by
            intro y hy; rcases mem_insert.mp hy with rfl | hy'
            · exact hw_in
            · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨hxw1, hxz⟩
          have hc := Finset.card_le_card hsub; rw [Finset.card_pair hx_new.symm] at hc
          have := hfree dw.v1 z hzw1.symm; omega
      · rcases mem_insert.mp (mem_inter.mp hx2).2 with rfl | hxw2
        · exact dw.hvstar_nNu z hzw hxz
        · have hw_in : w ∈ G.neighborFinset dw.v2 ∩ G.neighborFinset z :=
            mem_inter.mpr
              ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                dw.hv2_mem).1).symm,
              (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hzw).symm⟩
          have hsub : {w, x} ⊆ G.neighborFinset dw.v2 ∩ G.neighborFinset z := by
            intro y hy; rcases mem_insert.mp hy with rfl | hy'
            · exact hw_in
            · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨hxw2, hxz⟩
          have hc := Finset.card_le_card hsub; rw [Finset.card_pair hx_new.symm] at hc
          have := hfree dw.v2 z hzw2.symm; omega
    have hd_RR : (Rrest : Set V).PairwiseDisjoint (fun z => L ∩ G.neighborFinset z) := by
      intro z1 hz1 z2 hz2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hx_new : x ≠ w := fun h => hwL (h ▸ (mem_inter.mp hx1).1)
      have hw1 : w ∈ G.neighborFinset z1 :=
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase
          (mem_of_mem_erase
          hz1))).symm
      have hw2 : w ∈ G.neighborFinset z2 :=
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase
          (mem_of_mem_erase
          hz2))).symm
      have hsub : {w, x} ⊆ G.neighborFinset z1 ∩ G.neighborFinset z2 := by
        intro y hy; rcases mem_insert.mp hy with rfl | hy'
        · exact mem_inter.mpr ⟨hw1, hw2⟩
        · rw [mem_singleton.mp hy']; exact mem_inter.mpr ⟨(mem_inter.mp hx1).2,
          (mem_inter.mp hx2).2⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_pair hx_new.symm] at hc
      have := hfree z1 z2 hne; omega
    have hcard : L.card = (L ∩ dw.LvI).card + (L ∩ dw.LvII).card + Rrest.card := by
      conv_lhs => rw [hL_split]
      rw [Finset.card_union_of_disjoint hd_12_R, Finset.card_union_of_disjoint hd_12,
        Finset.card_biUnion hd_RR]
      congr 1
      calc ∑ z ∈ Rrest, (L ∩ G.neighborFinset z).card
          = ∑ _z ∈ Rrest, 1 := Finset.sum_congr rfl fun z hz => by
            have hzA := dw.hA_rest z (mem_of_mem_erase (mem_of_mem_erase hz))
              (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1
            have hne : L ≠ G.neighborFinset z := fun h => hwL (h ▸ (mem_neighborFinset _ _ _).mpr
              ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase (mem_of_mem_erase hz))).symm)
            exact hRL.2 L (mem_union_right _ (mem_singleton_self _))
              (G.neighborFinset z) (mem_union_left _ (mem_image.mpr ⟨z, hzA, rfl⟩)) hne
        _ = Rrest.card := by simp
    omega
  -- Show v ∉ dw.LvI and w ∉ dv.LvI
  have hv_ndwI : v ∉ dw.LvI := by
    intro hvm
    have hv_deg : G.degree v = q + 1 := (mem_filter.mp (mem_filter.mp hv).1).2
    have hw1_deg : G.degree dw.v1 = q := (mem_filter.mp (mem_inter.mp dw.hv1_mem).2).2
    have hv_nw1 : v ∈ G.neighborFinset dw.v1 := by
      rcases mem_insert.mp hvm with rfl | hm
      · omega
      · exact hm
    have hw1_nv : dw.v1 ∈ G.neighborFinset v :=
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hv_nw1).symm
    have hw1_dv2 : dw.v1 = dv.v2 := by
      by_contra hne2
      have hne1 : dw.v1 ≠ dv.v1 := fun h => hneI (by rw [HmyV2Data.LvI, HmyV2Data.LvI, h])
      have := dv.hA_rest dw.v1 hw1_nv hne1 hne2
      have := (mem_filter.mp (mem_sdiff.mp this).1).2
      omega
    have hu2_card : (G.neighborFinset dv.v2 ∩ G.neighborFinset v).card = 1 :=
      dv.hmatch dv.v2 (mem_inter.mp dv.hv2_mem).1 dv.hv12.symm
    obtain ⟨u2, hu2_eq⟩ := Finset.card_eq_one.mp hu2_card
    have hu2_m : u2 ∈ G.neighborFinset dv.v2 ∩ G.neighborFinset v := by rw [hu2_eq]; simp
    have hvA : v ∈ hmyA G q δ := (hmy_claim_5_10 hq_even hq2 hV hδq G hfree hR hv).1
    have hdwI_R : OneIntersecting q (hmyR G q δ ∪ {dw.LvI}) :=
      oneIntersecting_mono hdw (Finset.union_subset_union_right
        (Finset.singleton_subset_iff.mpr (mem_insert_self _ _)))
    have hne_v : G.neighborFinset v ≠ dw.LvI := fun h =>
      G.notMem_neighborFinset_self v (h ▸ hvm)
    have h1 := hdwI_R.2 _ (mem_union_left _ (mem_image.mpr ⟨v, hvA, rfl⟩)) _
      (mem_union_right _ (mem_singleton_self _)) hne_v
    have hsub : {dw.v1, u2} ⊆ G.neighborFinset v ∩ dw.LvI := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨hw1_nv, mem_insert_self _ _⟩
      · rw [mem_singleton.mp hz']
        exact mem_inter.mpr ⟨(mem_inter.mp hu2_m).2,
          mem_insert_of_mem (hw1_dv2.symm ▸ (mem_inter.mp hu2_m).1)⟩
    have hne_1u : dw.v1 ≠ u2 := fun h =>
      let h1 : u2 ∈ G.neighborFinset dw.v1 := hw1_dv2.symm ▸ (mem_inter.mp hu2_m).1
      G.notMem_neighborFinset_self dw.v1 (by rw [← h] at h1; exact h1)
    have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne_1u] at hc
    omega
  have hw_ndvI : w ∉ dv.LvI := by
    intro hwm
    have hw_deg : G.degree w = q + 1 := (mem_filter.mp (mem_filter.mp hw).1).2
    have hv1_deg : G.degree dv.v1 = q := (mem_filter.mp (mem_inter.mp dv.hv1_mem).2).2
    have hw_nv1 : w ∈ G.neighborFinset dv.v1 := by
      rcases mem_insert.mp hwm with rfl | hm
      · omega
      · exact hm
    have hv1_nw : dv.v1 ∈ G.neighborFinset w :=
      (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hw_nv1).symm
    have hv1_dw2 : dv.v1 = dw.v2 := by
      by_contra hne2
      have hne1 : dv.v1 ≠ dw.v1 := fun h => hneI (by rw [HmyV2Data.LvI, HmyV2Data.LvI, h])
      have := dw.hA_rest dv.v1 hv1_nw hne1 hne2
      have := (mem_filter.mp (mem_sdiff.mp this).1).2
      omega
    have hu2_card : (G.neighborFinset dw.v2 ∩ G.neighborFinset w).card = 1 :=
      dw.hmatch dw.v2 (mem_inter.mp dw.hv2_mem).1 dw.hv12.symm
    obtain ⟨u2, hu2_eq⟩ := Finset.card_eq_one.mp hu2_card
    have hu2_m : u2 ∈ G.neighborFinset dw.v2 ∩ G.neighborFinset w := by rw [hu2_eq]; simp
    have hwA : w ∈ hmyA G q δ := (hmy_claim_5_10 hq_even hq2 hV hδq G hfree hR hw).1
    have hdvI_R : OneIntersecting q (hmyR G q δ ∪ {dv.LvI}) :=
      oneIntersecting_mono hdv (Finset.union_subset_union_right
        (Finset.singleton_subset_iff.mpr (mem_insert_self _ _)))
    have hne_w : G.neighborFinset w ≠ dv.LvI := fun h =>
      G.notMem_neighborFinset_self w (h ▸ hwm)
    have h1 := hdvI_R.2 _ (mem_union_left _ (mem_image.mpr ⟨w, hwA, rfl⟩)) _
      (mem_union_right _ (mem_singleton_self _)) hne_w
    have hsub : {dv.v1, u2} ⊆ G.neighborFinset w ∩ dv.LvI := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨hv1_nw, mem_insert_self _ _⟩
      · rw [mem_singleton.mp hz']
        exact mem_inter.mpr ⟨(mem_inter.mp hu2_m).2,
          mem_insert_of_mem (hv1_dw2.symm ▸ (mem_inter.mp hu2_m).1)⟩
    have hne_1u : dv.v1 ≠ u2 := fun h =>
      let h1 : u2 ∈ G.neighborFinset dv.v1 := hv1_dw2.symm ▸ (mem_inter.mp hu2_m).1
      G.notMem_neighborFinset_self dv.v1 (by rw [← h] at h1; exact h1)
    have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne_1u] at hc
    omega
  have hsum_ac : (dv.LvI ∩ dw.LvI).card + (dv.LvII ∩ dw.LvI).card = 2 := by
    have := hsunflower_v dw.LvI
      (oneIntersecting_mono hdw (Finset.union_subset_union_right
        (Finset.singleton_subset_iff.mpr (mem_insert_self _ _))))
      h511w.1 hv_ndwI
    rw [Finset.inter_comm dw.LvI dv.LvI, Finset.inter_comm dw.LvI dv.LvII] at this
    exact this
  have hsum_ab : (dv.LvI ∩ dw.LvI).card + (dv.LvI ∩ dw.LvII).card = 2 :=
    hsunflower_w dv.LvI
      (oneIntersecting_mono hdv (Finset.union_subset_union_right
        (Finset.singleton_subset_iff.mpr (mem_insert_self _ _))))
      h511v.1 hw_ndvI
  have ha_cases : (dv.LvI ∩ dw.LvI).card = 2 ∨ (dv.LvI ∩ dw.LvI).card = 0 := by omega
  rcases ha_cases with ha2 | ha0
  · right; left
    have hb0 : (dv.LvI ∩ dw.LvII).card = 0 := by omega
    have hc0 : (dv.LvII ∩ dw.LvI).card = 0 := by omega
    have hv_ndwII : v ∉ dw.LvII := fun hm => by
      have hv1 : v ∈ dv.LvI := mem_insert_of_mem
        ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
          dv.hv1_mem).1).symm)
      have := Finset.card_pos.mpr ⟨v, mem_inter.mpr ⟨hv1, hm⟩⟩
      omega
    have hsum_bd := hsunflower_v dw.LvII
      (oneIntersecting_mono hdw (Finset.union_subset_union_right
        (Finset.singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _)))))
      h511w.2.1 hv_ndwII
    rw [Finset.inter_comm dw.LvII dv.LvI, Finset.inter_comm dw.LvII dv.LvII] at hsum_bd
    exact ⟨ha2, hb0, hc0, by omega⟩
  · have hb2 : (dv.LvI ∩ dw.LvII).card = 2 := by omega
    have hc2 : (dv.LvII ∩ dw.LvI).card = 2 := by omega
    by_cases hv_ndwII : v ∉ dw.LvII
    · right; right; left
      have hsum_bd := hsunflower_v dw.LvII
        (oneIntersecting_mono hdw (Finset.union_subset_union_right
          (Finset.singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _)))))
        h511w.2.1 hv_ndwII
      rw [Finset.inter_comm dw.LvII dv.LvI, Finset.inter_comm dw.LvII dv.LvII] at hsum_bd
      exact ⟨ha0, hb2, hc2, by omega⟩
    · push Not at hv_ndwII
      right; right; right
      have hv_nw2 : v ∈ G.neighborFinset dw.v2 := by
        rcases mem_insert.mp hv_ndwII with rfl | hm
        · exfalso
          have hvA : dw.vstar ∈ hmyA G q δ :=
            (hmy_claim_5_10 hq_even hq2 hV hδq G hfree hR hv).1
          have hwA : w ∈ hmyA G q δ := (hmy_claim_5_10 hq_even hq2 hV hδq G hfree hR hw).1
          have hdisj : G.neighborFinset dw.vstar ∩ G.neighborFinset w = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            exact dw.hvstar_nNu z (mem_inter.mp hz).2
              ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp (mem_inter.mp
                hz).1).symm)
          have h1 := hR.2 _ (mem_image.mpr ⟨dw.vstar, hvA, rfl⟩) _
            (mem_image.mpr ⟨w, hwA, rfl⟩) (fun h => by
              have : (G.neighborFinset dw.vstar ∩ G.neighborFinset w).card = q + 1 := by
                rw [h, Finset.inter_self, card_neighborFinset_eq_degree]
                exact (mem_filter.mp (mem_sdiff.mp hwA).1).2
              rw [hdisj] at this; simp at this)
          rw [hdisj] at h1; simp at h1
        · exact hm
      have hw2_nv : dw.v2 ∈ G.neighborFinset v :=
        (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp hv_nw2).symm
      have hw2_eq : dw.v2 = dv.v2 := by
        by_contra hne2
        have hne1 : dw.v2 ≠ dv.v1 := by
          intro h
          have hsub : G.neighborFinset dw.v2 ⊆ dv.LvI ∩ dw.LvII := fun z hz => by
            refine mem_inter.mpr ⟨?_, mem_insert_of_mem hz⟩
            change z ∈ insert dv.v1 (G.neighborFinset dv.v1)
            rw [← h]; exact mem_insert_of_mem hz
          have hc := Finset.card_le_card hsub
          rw [card_neighborFinset_eq_degree,
            (mem_filter.mp (mem_inter.mp dw.hv2_mem).2).2] at hc
          omega
        have := dv.hA_rest dw.v2 hw2_nv hne1 hne2
        have := (mem_filter.mp (mem_sdiff.mp this).1).2
        have := (mem_filter.mp (mem_inter.mp dw.hv2_mem).2).2
        omega
      have hsub : G.neighborFinset dv.v2 ⊆ dv.LvII ∩ dw.LvII := fun z hz =>
        mem_inter.mpr ⟨mem_insert_of_mem hz, mem_insert_of_mem (hw2_eq ▸ hz)⟩
      have hsup : dv.LvII ∩ dw.LvII ⊆ G.neighborFinset dv.v2 := by
        intro z hz
        rcases mem_insert.mp (mem_inter.mp hz).1 with rfl | hz1
        · exfalso
          rcases mem_insert.mp (mem_inter.mp hz).2 with h | h
          · exact hneII (by rw [HmyV2Data.LvII, HmyV2Data.LvII, hw2_eq, h])
          · have hdv_adj : G.Adj dv.v2 dv.vstar :=
              (mem_neighborFinset _ _ _).mp (by rw [hw2_eq] at h; exact h)
            exact dv.hvstar_nNu dv.v2 (mem_inter.mp dv.hv2_mem).1
              ((mem_neighborFinset _ _ _).mpr hdv_adj)
        · exact hz1
      have heq_set : dv.LvII ∩ dw.LvII = G.neighborFinset dv.v2 := Subset.antisymm hsup hsub
      rw [heq_set, card_neighborFinset_eq_degree,
        (mem_filter.mp (mem_inter.mp dv.hv2_mem).2).2]
      exact ⟨ha0, hb2, hc2, rfl⟩

/-- Every type-I good line is distinct from every type-II good line. -/
lemma hmy_LvI_ne_LvII {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq4 : 4 ≤ q)
    {δ : ℚ} (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    {v : V} (dv : HmyV2Data G q δ v) {w : V} (dw : HmyV2Data G q δ w) :
    dv.LvI ≠ dw.LvII := by
  intro heq
  have hv1_deg : G.degree dv.v1 = q := (mem_filter.mp (mem_inter.mp dv.hv1_mem).2).2
  have hsub : G.neighborFinset dv.v1 \ {dw.vstar} ⊆ G.neighborFinset dw.v2 := by
    intro z hz
    have hzI : z ∈ dv.LvI := mem_insert_of_mem (mem_sdiff.mp hz).1
    rw [heq] at hzI
    rcases mem_insert.mp hzI with rfl | hz2
    · exact False.elim ((mem_sdiff.mp hz).2 (mem_singleton.mpr rfl))
    · exact hz2
  have hne12 : dv.v1 ≠ dw.v2 := by
    intro h
    have : dv.v1 ∈ dw.LvII := heq ▸ mem_insert_self _ _
    rcases mem_insert.mp this with heq' | hmem
    · exact dw.hvstar_nNv (mem_insert_of_mem (heq' ▸ h ▸ (mem_inter.mp dw.hv2_mem).1))
    · exact G.notMem_neighborFinset_self dv.v1 (h ▸ hmem)
  have hle1 : (G.neighborFinset dv.v1 \ {dw.vstar}).card ≤
      (G.neighborFinset dv.v1 ∩ G.neighborFinset dw.v2).card :=
    Finset.card_le_card fun z hz => mem_inter.mpr ⟨(mem_sdiff.mp hz).1, hsub hz⟩
  have hsd := card_sdiff_ge_sub (G.neighborFinset dv.v1) {dw.vstar}
  rw [card_neighborFinset_eq_degree, hv1_deg, card_singleton] at hsd
  have := hfree dv.v1 dw.v2 hne12
  omega


end HmySection5_2

end Erdos60Ws45
