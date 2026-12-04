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
public import Erdos60.Ws45.Ws45Deficiency1
public import Erdos60.Ws45.Ws45Deficiency2
public import Erdos60.Ws45.Ws45Deficiency3

/-!
# Deficiency Analysis Part 3 and Bounded Structure for Erdős Problem 60 Disproof (WS45)

Proves `JStarOf_card_le`, `reg_posPartners_le_of`, `propagation`, and Section 6,
culminating in `exists_bounded_structure`.
-/


@[expose] public section

namespace Erdos60Ws45

open SimpleGraph Finset

section Section5

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma JStarOf_single_deg_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (hfree : C4Free G) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (C_high : ℕ) (hhigh : (highSet G q).card ≤ C_high)
    (hFpos : Fpos G q ≤ 2 * q + C_high)
    (K0 : ℕ) (θ : ℚ) (_hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 8)
    (L : Finset V) (hL_sub : L ⊆ lightSet G q θ)
    (C_nl : ℕ) (hnl_J : ∀ v ∈ JStarOf G q L, (G.neighborFinset v ∩ (lowSet G q \ L)).card ≤ C_nl)
    (hhub_bd : ∀ w ∈ lowSet G q \ L,
      w ∈ hubSet G q θ ∨ deficiency G q w ≤ (K0 : ℤ))
    (hhub_def : ∀ u ∈ hubSet G q θ, (deficiency G q u : ℚ) ≤ 9 / 16 * (q : ℚ) + 1)
    (hq_big : 16 * (K0 * C_nl + 20 + 3 * C_high) ≤ q)
    {v : V} (hv_J : v ∈ JStarOf G q L)
    (hv_single_hub : (G.neighborFinset v ∩ hubSet G q θ).card ≤ 1) :
    (1 / 4 : ℚ) * (q : ℚ) ≤ ((G.neighborFinset v ∩ L).card : ℚ) := by
  have hL_low : L ⊆ lowSet G q := fun l hl => (Finset.mem_filter.mp (hL_sub hl)).1
  have hv_J' := hv_J
  simp only [JStarOf, mem_filter] at hv_J'
  obtain ⟨hv_reg, l, hlL, hvl, w, hvw, hlw⟩ := hv_J'
  have hl_light := hL_sub hlL
  simp only [lightSet, mem_filter] at hl_light
  have hcf_ge := triReg_cfPos_ge hfree q hcard hl_light.2.2.1 hv_reg hvl.symm ⟨w, hlw, hvw⟩
  have hdR_ge : (1 - θ) * (q : ℚ) - (C_high : ℚ) ≤
      ((G.neighborFinset l ∩ regSet G q).card : ℚ) := by
    have hdeg_eq : G.degree l =
        (G.neighborFinset l ∩ regSet G q).card +
        (G.neighborFinset l ∩ lowSet G q).card +
        (G.neighborFinset l ∩ highSet G q).card := by
      rw [← card_neighborFinset_eq_degree]
      have h1 : G.neighborFinset l =
          (G.neighborFinset l ∩ regSet G q) ∪
          ((G.neighborFinset l ∩ lowSet G q) ∪ (G.neighborFinset l ∩ highSet G q)) := by
        ext x
        simp only [mem_union, mem_inter, mem_neighborFinset, mem_regSet, mem_lowSet,
          mem_highSet]
        by_cases hx : G.Adj l x <;> (simp [hx]; try omega)
      have hd1 : Disjoint (G.neighborFinset l ∩ regSet G q)
          ((G.neighborFinset l ∩ lowSet G q) ∪ (G.neighborFinset l ∩ highSet G q)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet] at hx1 hx2
        omega
      have hd2 : Disjoint (G.neighborFinset l ∩ lowSet G q)
          (G.neighborFinset l ∩ highSet G q) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_inter, mem_lowSet, mem_highSet] at hx1 hx2
        omega
      conv_lhs => rw [h1]
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
      ring
    have hfl1 := hl_light.2.2.1
    have hdeg_l : (G.degree l : ℚ) = (q : ℚ) := by
      unfold deficiency at hfl1
      exact_mod_cast (by omega : G.degree l = q)
    have hhigh_N : ((G.neighborFinset l ∩ highSet G q).card : ℚ) ≤ (C_high : ℚ) := by
      exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
    have hlow_N : ((G.neighborFinset l ∩ lowSet G q).card : ℚ) ≤ θ * (q : ℚ) :=
      hl_light.2.1.le
    have hdeg_q : (G.degree l : ℚ) =
        ((G.neighborFinset l ∩ regSet G q).card : ℚ) +
        ((G.neighborFinset l ∩ lowSet G q).card : ℚ) +
        ((G.neighborFinset l ∩ highSet G q).card : ℚ) := by exact_mod_cast hdeg_eq
    linarith only [hdeg_l, hhigh_N, hlow_N, hdeg_q]
  have hul_le : triRegDeg G q l ≤ 16 + C_high := by
    have hdich := triRegDeg_dichotomy hfree q hcard C_high hFpos hl_light.1 1 (by omega)
    have hq80 : 80 ≤ q := by omega
    have hC_q : (C_high : ℚ) + 1 ≤ (q : ℚ) / 8 := by
      have : (16 : ℚ) * ((C_high : ℚ) + 1) ≤ (q : ℚ) := by
        exact_mod_cast (by omega : 16 * (C_high + 1) ≤ q)
      linarith only [this]
    have hul_q : (triRegDeg G q l : ℚ) ≤ (q : ℚ) / 2 := by
      have : 2 * (triRegDeg G q l : ℚ) ≤ (q : ℚ) := by
        exact_mod_cast (by omega : 2 * triRegDeg G q l ≤ q)
      linarith only [this]
    have hθq : θ * (q : ℚ) ≤ (q : ℚ) / 8 := by
      nlinarith only [hθ_le, show (0 : ℚ) ≤ (q : ℚ) by positivity]
    have hgap : q / 4 ≤ (G.neighborFinset l ∩ regSet G q).card - triRegDeg G q l - 1 := by
      have h1 : (q : ℚ) / 4 ≤ ((G.neighborFinset l ∩ regSet G q).card : ℚ) -
          (triRegDeg G q l : ℚ) - 1 := by linarith only [hdR_ge, hC_q, hul_q, hθq]
      have h2 : ((q / 4 : ℕ) : ℚ) ≤ (q : ℚ) / 4 := by
        have := Nat.div_mul_le_self q 4
        have hq4 : ((q / 4 : ℕ) : ℚ) * 4 ≤ (q : ℚ) := by exact_mod_cast this
        linarith only [hq4]
      have h3 : ((q / 4 : ℕ) : ℤ) + (triRegDeg G q l : ℤ) + 1 ≤
          ((G.neighborFinset l ∩ regSet G q).card : ℤ) := by
        exact_mod_cast (by linarith only [h1, h2] : ((q / 4 : ℕ) : ℚ) + (triRegDeg G q l : ℚ) + 1 ≤
          ((G.neighborFinset l ∩ regSet G q).card : ℚ))
      omega
    have hmul : triRegDeg G q l * (q / 4) ≤ 1 * (q + 1) + 2 * q + C_high :=
      le_trans (Nat.mul_le_mul_left _ hgap) hdich
    have hq4_pos : 0 < q / 4 := by omega
    have hmul2 : triRegDeg G q l * (q / 4) ≤ (16 + C_high) * (q / 4) := by
      have h3q : 3 * q + 1 ≤ 16 * (q / 4) := by omega
      have hC_mul : C_high ≤ C_high * (q / 4) := Nat.le_mul_of_pos_right C_high hq4_pos
      calc triRegDeg G q l * (q / 4)
          ≤ 1 * (q + 1) + 2 * q + C_high := hmul
        _ ≤ 16 * (q / 4) + C_high * (q / 4) := by omega
        _ = (16 + C_high) * (q / 4) := by ring
    exact Nat.le_of_mul_le_mul_right hmul2 hq4_pos
  have hcf_q : (1 - θ) * (q : ℚ) - (18 + 2 * (C_high : ℚ)) ≤ (cfPos G q v : ℚ) := by
    have h1 : ((G.neighborFinset l ∩ regSet G q).card : ℤ) - (triRegDeg G q l : ℤ) - 1 ≤
        (cfPos G q v : ℤ) := by omega
    have h2 : ((G.neighborFinset l ∩ regSet G q).card : ℚ) - (triRegDeg G q l : ℚ) - 1 ≤
        (cfPos G q v : ℚ) := by exact_mod_cast h1
    have hu : (triRegDeg G q l : ℚ) ≤ 16 + (C_high : ℚ) := by exact_mod_cast hul_le
    linarith only [hdR_ge, h2, hu]
  have hcf_split : (cfPos G q v : ℚ) ≤
      ((G.neighborFinset v ∩ L).card : ℚ) +
      (K0 : ℚ) * (C_nl : ℚ) + (9 / 16 * (q : ℚ) + 1) := by
    have h1 : cfPos G q v =
        (∑ w ∈ G.neighborFinset v ∩ L, (deficiency G q w).toNat) +
        (∑ w ∈ G.neighborFinset v ∩ (lowSet G q \ L), (deficiency G q w).toNat) := by
      unfold cfPos
      have hsub : G.neighborFinset v ∩ lowSet G q ⊆ G.neighborFinset v :=
        Finset.inter_subset_left
      rw [← Finset.sum_subset hsub]
      · have hpart : G.neighborFinset v ∩ lowSet G q =
            (G.neighborFinset v ∩ L) ∪ (G.neighborFinset v ∩ (lowSet G q \ L)) := by
          ext w; simp only [mem_union, mem_inter, mem_sdiff]
          exact ⟨fun ⟨h1, h2⟩ => if hL : w ∈ L then Or.inl ⟨h1, hL⟩ else Or.inr ⟨h1, h2, hL⟩,
            fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, hL_low h2⟩) (fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩)⟩
        have hdisj : Disjoint (G.neighborFinset v ∩ L) (G.neighborFinset v ∩ (lowSet G q \ L)) := by
          rw [Finset.disjoint_left]; intro w h1 h2; simp at h1 h2; exact h2.2.2 h1.2
        rw [hpart, Finset.sum_union hdisj]
      · intro w hw hnot
        have hx_nlow : w ∉ lowSet G q := fun hlx => hnot (mem_inter.mpr ⟨hw, hlx⟩)
        rw [mem_lowSet, not_lt] at hx_nlow
        exact Int.toNat_of_nonpos hx_nlow
    have hL_sum : ∑ w ∈ G.neighborFinset v ∩ L, (deficiency G q w).toNat =
        (G.neighborFinset v ∩ L).card := by
      calc ∑ w ∈ G.neighborFinset v ∩ L, (deficiency G q w).toNat
          = ∑ _w ∈ G.neighborFinset v ∩ L, 1 := by
            refine Finset.sum_congr rfl fun w hw => ?_
            have := (Finset.mem_filter.mp (hL_sub (mem_inter.mp hw).2)).2.2.1
            omega
        _ = (G.neighborFinset v ∩ L).card := by simp
    have hnl_sum : (∑ w ∈ G.neighborFinset v ∩ (lowSet G q \ L),
          ((deficiency G q w).toNat : ℚ)) ≤
        (K0 : ℚ) * (C_nl : ℚ) + (9 / 16 * (q : ℚ) + 1) := by
      let S_h := (G.neighborFinset v ∩ (lowSet G q \ L)) ∩ hubSet G q θ
      let S_nh := (G.neighborFinset v ∩ (lowSet G q \ L)) \ hubSet G q θ
      have hpart : G.neighborFinset v ∩ (lowSet G q \ L) = S_h ∪ S_nh := by
        ext w; simp [S_h, S_nh]; tauto
      have hdisj : Disjoint S_h S_nh := by
        rw [Finset.disjoint_left]; intro w h1 h2; simp [S_h, S_nh] at h1 h2; exact h2.2 h1.2.2
      rw [hpart, Finset.sum_union hdisj]
      have hS_h_card : S_h.card ≤ 1 :=
        le_trans (Finset.card_le_card (fun w hw =>
          mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hw).1).1, (mem_inter.mp hw).2⟩))
          hv_single_hub
      have hS_h_sum : ∑ w ∈ S_h, ((deficiency G q w).toNat : ℚ) ≤ 9 / 16 * (q : ℚ) + 1 := by
        calc ∑ w ∈ S_h, ((deficiency G q w).toNat : ℚ)
            ≤ ∑ _w ∈ S_h, (9 / 16 * (q : ℚ) + 1) := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hw_hub := (mem_inter.mp hw).2
              have hw_low : w ∈ lowSet G q :=
                (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hw).1).2).1
              have htoNat : ((deficiency G q w).toNat : ℚ) = (deficiency G q w : ℚ) := by
                exact_mod_cast Int.toNat_of_nonneg (mem_lowSet.mp hw_low).le
              rw [htoNat]
              exact hhub_def w hw_hub
          _ = (S_h.card : ℚ) * (9 / 16 * (q : ℚ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * (9 / 16 * (q : ℚ) + 1) := by
              refine mul_le_mul_of_nonneg_right (by exact_mod_cast hS_h_card) (by positivity)
          _ = 9 / 16 * (q : ℚ) + 1 := by ring
      have hS_nh_card : S_nh.card ≤ C_nl :=
        le_trans (Finset.card_le_card Finset.sdiff_subset) (hnl_J v hv_J)
      have hS_nh_sum : ∑ w ∈ S_nh, ((deficiency G q w).toNat : ℚ) ≤ (K0 : ℚ) * (C_nl : ℚ) := by
        calc ∑ w ∈ S_nh, ((deficiency G q w).toNat : ℚ)
            ≤ ∑ _w ∈ S_nh, (K0 : ℚ) := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hw_sdiff := (mem_sdiff.mp hw).1
              have hw_nhub := (mem_sdiff.mp hw).2
              rcases hhub_bd w (mem_inter.mp hw_sdiff).2 with hh | hk
              · exact absurd hh hw_nhub
              · exact_mod_cast (by omega : (deficiency G q w).toNat ≤ K0)
          _ = (S_nh.card : ℚ) * (K0 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (C_nl : ℚ) * (K0 : ℚ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hS_nh_card) (Nat.cast_nonneg _)
          _ = (K0 : ℚ) * (C_nl : ℚ) := mul_comm _ _
      linarith only [hS_h_sum, hS_nh_sum]
    have h1_q : (cfPos G q v : ℚ) = ((G.neighborFinset v ∩ L).card : ℚ) +
        ∑ w ∈ G.neighborFinset v ∩ (lowSet G q \ L), ((deficiency G q w).toNat : ℚ) := by
      rw [h1]; push_cast [hL_sum]; rfl
    linarith only [h1_q, hnl_sum]
  have hbig_q : 16 * ((K0 : ℚ) * (C_nl : ℚ) + 20 + 3 * (C_high : ℚ)) ≤ (q : ℚ) := by
    exact_mod_cast hq_big
  have hθq : θ * (q : ℚ) ≤ (q : ℚ) / 8 := by
    nlinarith only [hθ_le, show (0 : ℚ) ≤ (q : ℚ) by positivity]
  linarith only [hcf_q, hcf_split, hbig_q, hθq]

/-- Bound on `|JStarOf G q L|` (Lemma 5.1 part 6). -/
lemma JStarOf_card_le {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (hfree : C4Free G) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (C_high : ℕ) (hhigh : (highSet G q).card ≤ C_high)
    (hFpos : Fpos G q ≤ 2 * q + C_high)
    (K0 : ℕ) (θ : ℚ) (_hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 8)
    (L : Finset V) (hL_sub : L ⊆ lightSet G q θ)
    (C_nl : ℕ) (hnl_J : ∀ v ∈ JStarOf G q L, (G.neighborFinset v ∩ (lowSet G q \ L)).card ≤ C_nl)
    (hhub_bd : ∀ w ∈ lowSet G q \ L,
      w ∈ hubSet G q θ ∨ deficiency G q w ≤ (K0 : ℤ))
    (hhub_def : ∀ u ∈ hubSet G q θ, (deficiency G q u : ℚ) ≤ 9 / 16 * (q : ℚ) + 1)
    (C_hub : ℕ) (hhub_card : (hubSet G q θ).card ≤ C_hub)
    (hq_big : 16 * (K0 * C_nl + 20 + 3 * C_high) ≤ q) (hCq : C_high ≤ q) :
    (JStarOf G q L).card ≤ C_hub ^ 2 + 576 := by
  let J := JStarOf G q L
  let J_multi := J.filter fun v => 2 ≤ (G.neighborFinset v ∩ hubSet G q θ).card
  let J_single := J \ J_multi
  have hJ_split : J.card = J_multi.card + J_single.card := by
    have h1 : J = J_multi ∪ J_single := by ext v; simp [J_multi, J_single]; tauto
    have hd : Disjoint J_multi J_single := by
      rw [Finset.disjoint_left]; intro v h1 h2; simp [J_single] at h2; exact h2.2 h1
    rw [h1, Finset.card_union_of_disjoint hd]
  have hmulti_le : J_multi.card ≤ C_hub ^ 2 := by
    have h1 : J_multi.card ≤ ∑ v ∈ J_multi, (G.neighborFinset v ∩ hubSet G q θ).card.choose 2 := by
      calc J_multi.card
          = ∑ _v ∈ J_multi, 1 := by simp
        _ ≤ ∑ v ∈ J_multi, (G.neighborFinset v ∩ hubSet G q θ).card.choose 2 := by
            refine Finset.sum_le_sum fun v hv => ?_
            have h2 := (Finset.mem_filter.mp hv).2
            exact Nat.choose_pos h2
    have h2 := c4free_bipartite_choose_two_le hfree J_multi (hubSet G q θ)
    have h3 : (hubSet G q θ).card.choose 2 ≤ C_hub ^ 2 := by
      rw [Nat.choose_two_right]
      have hle : (hubSet G q θ).card * ((hubSet G q θ).card - 1) ≤ C_hub ^ 2 := by
        have : (hubSet G q θ).card - 1 ≤ C_hub := by omega
        nlinarith
      exact Nat.div_le_of_le_mul (by omega)
    omega
  have hsingle_le : J_single.card ≤ 576 := by
    have hL_low : L ⊆ lowSet G q := fun l hl => (Finset.mem_filter.mp (hL_sub hl)).1
    have hL_card : L.card ≤ 2 * q + C_high :=
      le_trans (Finset.card_le_card hL_low) (le_trans (lowSet_card_le_Fpos G q) hFpos)
    have hsingle_deg : ∀ v ∈ J_single, (1 / 4 : ℚ) * (q : ℚ) ≤
        ((G.neighborFinset v ∩ L).card : ℚ) := fun v hv => by
      have hv_J : v ∈ J := (Finset.mem_sdiff.mp hv).1
      have hv_not_multi : ¬ 2 ≤ (G.neighborFinset v ∩ hubSet G q θ).card := fun hm =>
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hv_J, hm⟩)
      exact JStarOf_single_deg_aux hfree hcard C_high hhigh hFpos K0 θ _hθ_pos hθ_le L hL_sub
        C_nl hnl_J hhub_bd hhub_def hq_big hv_J (by omega)
    have hhub := c4free_hub_card_le hfree J_single L (1 / 4) (by norm_num) hsingle_deg 2 C_high
      hL_card (by norm_num; omega) hCq
    have hnum : 4 * ((2 : ℕ) + 1 : ℚ) ^ 2 / (1 / 4 : ℚ) ^ 2 = 576 := by push_cast; norm_num
    rw [hnum] at hhub
    exact_mod_cast hhub
  change J.card ≤ C_hub ^ 2 + 576
  omega

/-- Bound on `|(posPartners G q x).card|` for regular `x` (Lemma 5.1 part 7 and Lemma 6.1). -/
lemma reg_posPartners_le_of {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (L : Finset V) (hL_sub : ∀ l ∈ L, deficiency G q l = 1) (hL_indep : G.IsIndepSet (L : Set V))
    (C_high : ℕ) (hhigh : (highSet G q).card ≤ C_high)
    (C_J : ℕ) (hJ : (JStarOf G q L).card ≤ C_J)
    (C_nl : ℕ) {x : V} (hnl_x : (G.neighborFinset x ∩ (lowSet G q \ L)).card ≤ C_nl)
    (hx_reg : x ∈ regSet G q) :
    (posPartners G q x).card ≤
      1 + (C_J + C_high + C_nl) +
      ∑ y ∈ G.neighborFinset x ∩ (lowSet G q \ L), (1 + (deficiency G q y).toNat) := by
  have hfx : deficiency G q x = 0 := mem_regSet.mp hx_reg
  have hrow := Z0Mat_row_sum G hfree q hcard x
  have hZx_sum : ∑ y : V, ZMat G q x y = 1 := by
    have h1 := ZMat_row_sum G q hcard x
    exact h1
  let S_neg := Finset.univ.filter fun y : V => ZMat G q x y < 0
  have hP_sub : (posPartners G q x).card ≤
      ((Finset.univ.filter fun y => ZMat G q x y < 0).sum fun y => (-ZMat G q x y)) + 1 := by
    -- Actually, Z_{xy} is an integer, ≥ 1 on posPartners, ≤ 0 elsewhere, and ∑ Z_{xy} = 1!
    have h1 : ((posPartners G q x).card : ℚ) ≤ ∑ y ∈ posPartners G q x, ZMat G q x y := by
      calc ((posPartners G q x).card : ℚ)
          = ∑ _y ∈ posPartners G q x, (1 : ℚ) := by simp
        _ ≤ ∑ y ∈ posPartners G q x, ZMat G q x y := by
            refine Finset.sum_le_sum fun y hy => ?_
            obtain ⟨z, hz⟩ := ZMat_is_int G q x y
            have hpos : 0 < ZMat G q x y := (Finset.mem_filter.mp hy).2
            rw [hz] at hpos ⊢
            have : (1 : ℤ) ≤ z := by
              have : (0 : ℤ) < z := by exact_mod_cast hpos
              omega
            exact_mod_cast this
    have hsplit : ∑ y : V, ZMat G q x y =
        (∑ y ∈ posPartners G q x, ZMat G q x y) +
        (∑ y ∈ Finset.univ \ posPartners G q x, ZMat G q x y) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right]
      congr 1; ext y; simp [posPartners]
    have hnonpos : ∑ y ∈ Finset.univ \ posPartners G q x, ZMat G q x y =
        - ∑ y ∈ S_neg, (-ZMat G q x y) := by
      have hsub : S_neg ⊆ Finset.univ \ posPartners G q x := by
        intro y hy
        simp only [S_neg, mem_filter, mem_univ, true_and, mem_sdiff, posPartners, not_lt] at hy ⊢
        exact hy.le
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_neg_distrib]; ring
      · intro y hy hnot
        simp only [S_neg, mem_filter, mem_univ, true_and, not_lt] at hnot
        simp only [mem_sdiff, mem_univ, true_and, posPartners, mem_filter, not_lt] at hy
        linarith
    linarith
  -- Now bound ∑ y ∈ S_neg, (-ZMat G q x y)
  have hS_neg_sub : S_neg ⊆
      ((G.neighborFinset x ∩ L).filter fun l => ∃ w : V, G.Adj l w ∧ G.Adj x w) ∪
      (G.neighborFinset x ∩ (lowSet G q \ L)) := by
    intro y hy
    simp only [S_neg, mem_filter, mem_univ, true_and] at hy
    have hy_ne : y ≠ x := by
      rintro rfl
      rw [ZMat_diag G q y, hfx] at hy
      norm_num at hy
    have hxy_adj : G.Adj x y := by
      by_contra hnadj
      rw [ZMat_offDiag G q hy_ne.symm, ite_eq_right hnadj] at hy
      have hcod : (codeg G x y : ℚ) ≤ 1 := by exact_mod_cast hfree x y hy_ne.symm
      linarith
    have hy_low : y ∈ lowSet G q := by
      rw [ZMat_offDiag G q hy_ne.symm, ite_eq_left hxy_adj, hfx] at hy
      push_cast at hy
      have hcod : (codeg G x y : ℚ) ≤ 1 := by exact_mod_cast hfree x y hy_ne.symm
      rw [mem_lowSet]
      have : (deficiency G q y : ℚ) > 0 := by linarith
      exact_mod_cast this
    by_cases hyL : y ∈ L
    · rw [Finset.mem_union]; left
      refine Finset.mem_filter.mpr ⟨mem_inter.mpr ⟨mem_nf_of_adj hxy_adj, hyL⟩, ?_⟩
      rw [ZMat_offDiag G q hy_ne.symm, ite_eq_left hxy_adj, hfx, hL_sub y hyL] at hy
      push_cast at hy
      have hcod_pos : 0 < codeg G x y := by
        have : (0 : ℚ) < (codeg G x y : ℚ) := by linarith
        exact_mod_cast this
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hcod_pos
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
      exact ⟨w, hw.2, hw.1⟩
    · rw [Finset.mem_union]; right
      exact mem_inter.mpr ⟨mem_nf_of_adj hxy_adj, mem_sdiff.mpr ⟨hy_low, hyL⟩⟩
  let T_L := (G.neighborFinset x ∩ L).filter fun l => ∃ w : V, G.Adj l w ∧ G.Adj x w
  have hT_L_card : T_L.card ≤ C_J + C_high + C_nl := by
    let f : V → V := fun l =>
      if hl : l ∈ T_L then Classical.choose (Finset.mem_filter.mp hl).2 else l
    have hf : ∀ l (hl : l ∈ T_L), G.Adj l (f l) ∧ G.Adj x (f l) := fun l hl => by
      simp only [f, dite_eq_left hl]
      exact Classical.choose_spec (Finset.mem_filter.mp hl).2
    have hinj : Set.InjOn f (T_L : Set V) := by
      intro l1 hl1 l2 hl2 heq
      by_contra hne
      have h1 := hf l1 hl1
      have h2 := hf l2 hl2
      have hx1 : G.Adj x l1 := adj_of_mem_nf (mem_inter.mp (Finset.mem_filter.mp hl1).1).1
      have hx2 : G.Adj x l2 := adj_of_mem_nf (mem_inter.mp (Finset.mem_filter.mp hl2).1).1
      have hxw : x ≠ f l1 := G.ne_of_adj h1.2
      have hm1 : l1 ∈ G.neighborFinset x ∩ G.neighborFinset (f l1) :=
        mem_inter.mpr ⟨mem_nf_of_adj hx1, mem_nf_of_adj h1.1.symm⟩
      have hm2 : l2 ∈ G.neighborFinset x ∩ G.neighborFinset (f l1) :=
        mem_inter.mpr ⟨mem_nf_of_adj hx2, mem_nf_of_adj (heq ▸ h2.1.symm)⟩
      have h2c := Finset.one_lt_card.mpr ⟨l1, hm1, l2, hm2, hne⟩
      exact absurd (hfree x (f l1) hxw) (by omega)
    have himg : T_L.image f ⊆ JStarOf G q L ∪ highSet G q ∪ (G.neighborFinset x ∩ (lowSet G q \ L))
      := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
      have hfl := hf l hl
      have hlL : l ∈ L := (mem_inter.mp (Finset.mem_filter.mp hl).1).2
      have hxl : G.Adj x l := adj_of_mem_nf (mem_inter.mp (Finset.mem_filter.mp hl).1).1
      by_cases hw_reg : f l ∈ regSet G q
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hw_reg, l, hlL, hfl.1.symm, x, hfl.2.symm, hxl.symm⟩))
      · by_cases hw_high : f l ∈ highSet G q
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hw_high)
        · have hw_low : f l ∈ lowSet G q := by
            rw [mem_regSet] at hw_reg
            rw [mem_highSet] at hw_high
            rw [mem_lowSet]
            omega
          have hw_not_L : f l ∉ L := fun hfL =>
            hL_indep hlL hfL (G.ne_of_adj hfl.1) hfl.1
          exact Finset.mem_union_right _
            (mem_inter.mpr ⟨mem_nf_of_adj hfl.2, mem_sdiff.mpr ⟨hw_low, hw_not_L⟩⟩)
    calc T_L.card = (T_L.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (JStarOf G q L ∪ highSet G q ∪ (G.neighborFinset x ∩ (lowSet G q \ L))).card :=
          Finset.card_le_card himg
      _ ≤ (JStarOf G q L ∪ highSet G q).card + (G.neighborFinset x ∩ (lowSet G q \ L)).card :=
          Finset.card_union_le _ _
      _ ≤ (JStarOf G q L).card + (highSet G q).card +
        (G.neighborFinset x ∩ (lowSet G q \ L)).card := by
          have := Finset.card_union_le (JStarOf G q L) (highSet G q)
          omega
      _ ≤ C_J + C_high + C_nl := by omega
  have hS_neg_sum : ∑ y ∈ S_neg, (-ZMat G q x y) ≤
      (T_L.card : ℚ) +
      ∑ y ∈ G.neighborFinset x ∩ (lowSet G q \ L), (1 + ((deficiency G q y).toNat : ℚ)) := by
    have heach : ∀ y ∈ S_neg, -ZMat G q x y ≤
        if y ∈ T_L then (1 : ℚ) else (1 + ((deficiency G q y).toNat : ℚ)) := by
      intro y hy
      have hy_mem := hS_neg_sub hy
      have hy_ne : y ≠ x := by
        rintro rfl
        simp only [S_neg, mem_filter, mem_univ, true_and] at hy
        rw [ZMat_diag G q y, hfx] at hy
        norm_num at hy
      have hxy_adj : G.Adj x y := by
        rcases Finset.mem_union.mp hy_mem with h1 | h2
        · exact adj_of_mem_nf (mem_inter.mp (Finset.mem_filter.mp h1).1).1
        · exact adj_of_mem_nf (mem_inter.mp h2).1
      rw [ZMat_offDiag G q hy_ne.symm, ite_eq_left hxy_adj, hfx]
      push_cast
      have hcod : (codeg G x y : ℚ) ≤ 1 := by exact_mod_cast hfree x y hy_ne.symm
      split_ifs with hyT
      · have hyL : y ∈ L := (mem_inter.mp (Finset.mem_filter.mp hyT).1).2
        rw [hL_sub y hyL]
        push_cast; linarith
      · have hy_low : y ∈ lowSet G q := by
          rcases Finset.mem_union.mp hy_mem with h1 | h2
          · exact absurd h1 hyT
          · exact (mem_sdiff.mp (mem_inter.mp h2).2).1
        have hfy_eq : (deficiency G q y : ℚ) = ((deficiency G q y).toNat : ℚ) := by
          exact_mod_cast (Int.toNat_of_nonneg (mem_lowSet.mp hy_low).le).symm
        linarith
    have hsplit : ∑ y ∈ S_neg, (-ZMat G q x y) ≤
        (∑ y ∈ T_L, (1 : ℚ)) +
        ∑ y ∈ G.neighborFinset x ∩ (lowSet G q \ L), (1 + ((deficiency G q y).toNat : ℚ)) := by
      calc ∑ y ∈ S_neg, (-ZMat G q x y)
          ≤ ∑ y ∈ S_neg, (if y ∈ T_L then (1 : ℚ) else (1 + ((deficiency G q y).toNat : ℚ))) :=
            Finset.sum_le_sum heach
        _ ≤ ∑ y ∈ T_L ∪ (G.neighborFinset x ∩ (lowSet G q \ L)),
              (if y ∈ T_L then (1 : ℚ) else (1 + ((deficiency G q y).toNat : ℚ))) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hS_neg_sub fun y _ _ => ?_
            split_ifs <;> positivity
        _ ≤ (∑ y ∈ T_L, (1 : ℚ)) +
            ∑ y ∈ G.neighborFinset x ∩ (lowSet G q \ L), (1 + ((deficiency G q y).toNat : ℚ)) := by
            have hT1 : ∑ y ∈ T_L ∪ (G.neighborFinset x ∩ (lowSet G q \ L)),
                  (if y ∈ T_L then (1 : ℚ) else (1 + ((deficiency G q y).toNat : ℚ))) ≤
                ∑ y ∈ T_L, (1 : ℚ) +
                ∑ y ∈ G.neighborFinset x ∩ (lowSet G q \ L),
                  (if y ∈ T_L then (1 : ℚ) else (1 + ((deficiency G q y).toNat : ℚ))) := by
              -- Use sum_union_inter or simply split into T_L and (G.neighborFinset x ∩ (lowSet \
              -- L)) \ T_L
              have hpart : T_L ∪ (G.neighborFinset x ∩ (lowSet G q \ L)) =
                  T_L ∪ ((G.neighborFinset x ∩ (lowSet G q \ L)) \ T_L) := by
                ext w; simp
              have hdisj : Disjoint T_L ((G.neighborFinset x ∩ (lowSet G q \ L)) \ T_L) :=
                disjoint_sdiff_self_right
              rw [hpart, Finset.sum_union hdisj]
              have h1 : ∑ y ∈ T_L, (if y ∈ T_L then (1 : ℚ) else (1 +
                ((deficiency G q y).toNat : ℚ))) =
                  ∑ y ∈ T_L, (1 : ℚ) := Finset.sum_congr rfl fun y hy => ite_eq_left hy
              have h2 : ∑ y ∈ (G.neighborFinset x ∩ (lowSet G q \ L)) \ T_L,
                    (if y ∈ T_L then (1 : ℚ) else (1 + ((deficiency G q y).toNat : ℚ))) ≤
                  ∑ y ∈ G.neighborFinset x ∩ (lowSet G q \ L),
                    (if y ∈ T_L then (1 : ℚ) else (1 + ((deficiency G q y).toNat : ℚ))) :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by
                  split_ifs <;> positivity
              linarith
            have hT2 : ∑ y ∈ G.neighborFinset x ∩ (lowSet G q \ L),
                  (if y ∈ T_L then (1 : ℚ) else (1 + ((deficiency G q y).toNat : ℚ))) ≤
                ∑ y ∈ G.neighborFinset x ∩ (lowSet G q \ L), (1 +
                  ((deficiency G q y).toNat : ℚ)) := by
              refine Finset.sum_le_sum fun y _ => ?_
              split_ifs
              · linarith [Nat.cast_nonneg (α := ℚ) (deficiency G q y).toNat]
              · exact le_rfl
            linarith
    simpa using hsplit
  have hfinal_q : ((posPartners G q x).card : ℚ) ≤
      1 + ((C_J + C_high + C_nl : ℕ) : ℚ) +
      ((∑ y ∈ G.neighborFinset x ∩ (lowSet G q \ L), (1 + (deficiency G q y).toNat) : ℕ) : ℚ) := by
    have h1 : (T_L.card : ℚ) ≤ ((C_J + C_high + C_nl : ℕ) : ℚ) := by exact_mod_cast hT_L_card
    push_cast at h1 ⊢
    linarith
  exact_mod_cast hfinal_q

/-- Propagation (Lemma 5.2): `|P_l ∩ (R ∪ L)| ≤ C` for `l ∈ lowSet \ H_bad`. -/
lemma propagation {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (_hcard : Fintype.card V = q ^ 2 + q + 2)
    (eps : ℚ) (_heps_pos : 0 < eps)
    (hgamma : ∀ u v : V, u ≠ v → ¬ G.Adj u v → eps * (q : ℚ) ≤ (N4 (addEdge G u v) : ℚ))
    (K0 : ℕ) (L : Finset V) (hL_sub : ∀ l ∈ L, deficiency G q l = 1)
    (hL_indep : G.IsIndepSet (L : Set V))
    (H_bad : Finset V) (C_hub : ℕ) (hH_bad : H_bad.card ≤ C_hub)
    (C_high : ℕ) (hhigh : (highSet G q).card ≤ C_high)
    (C_J : ℕ) (hJ : (JStarOf G q L).card ≤ C_J)
    (C_nl : ℕ) (hnl_RL : ∀ y ∈ regSet G q ∪ L, (G.neighborFinset y ∩ (lowSet G q \ L)).card ≤ C_nl)
    (B0 : ℕ) (hB0_pos : 1 ≤ B0)
    (hx_pos_bd : ∀ x ∈ regSet G q ∪ L,
      Disjoint (G.neighborFinset x) (JStarOf G q L ∪ H_bad) → (posPartners G q x).card ≤ B0)
    {l : V} (hl_low : l ∈ lowSet G q) (hl_def : deficiency G q l ≤ (K0 : ℤ))
    (hl_nbad : l ∉ H_bad) (hl_nl : (G.neighborFinset l ∩ (lowSet G q \ L)).card ≤ C_nl)
    (hq_big : K0 + C_high + 5 * C_nl + C_J + 2 * C_hub + 20 ≤ q)
    (hq_eps : ((K0 + C_high + 3 * C_nl + C_J + 2 * C_hub + 1 : ℕ) : ℚ) < eps * (q : ℚ)) :
    (posPartners G q l ∩ (regSet G q ∪ L)).card ≤ C_J + 2 * B0 * (4 * B0 + 3) + 1 := by
  let Y_l := (posPartners G q l ∩ (regSet G q ∪ L)) \ JStarOf G q L
  have hcard_split : (posPartners G q l ∩ (regSet G q ∪ L)).card ≤ C_J + Y_l.card := by
    have hsub : posPartners G q l ∩ (regSet G q ∪ L) ⊆ JStarOf G q L ∪ Y_l := by
      intro y hy
      by_cases hyJ : y ∈ JStarOf G q L
      · exact Finset.mem_union_left _ hyJ
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy, hyJ⟩)
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
  by_contra hgt
  have hY_ge : 2 * B0 * (4 * B0 + 3) + 2 ≤ Y_l.card := by omega
  let X_sel := (G.neighborFinset l ∩ (regSet G q ∪ L)).filter fun x =>
    Disjoint (G.neighborFinset x) (JStarOf G q L ∪ H_bad) ∧ x ∉ H_bad
  have hX_sel_sub : ∀ x ∈ X_sel, x ∈ G.neighborFinset l ∧ x ∈ regSet G q ∪ L ∧
      Disjoint (G.neighborFinset x) (JStarOf G q L ∪ H_bad) ∧ x ∉ H_bad := fun x hx => by
    have hx1 := Finset.mem_filter.mp hx
    have hx2 := Finset.mem_inter.mp hx1.1
    exact ⟨hx2.1, hx2.2, hx1.2.1, hx1.2.2⟩
  -- Lower bound on X_sel.card
  have hX_sel_ge : q + 1 - K0 - C_high - C_nl - C_J - 2 * C_hub ≤ X_sel.card := by
    let E1 := G.neighborFinset l ∩ highSet G q
    let E2 := G.neighborFinset l ∩ (lowSet G q \ L)
    let E3 := (G.neighborFinset l).filter fun x => ¬ Disjoint (G.neighborFinset x) (JStarOf G q L ∪
      H_bad)
    let E4 := G.neighborFinset l ∩ H_bad
    have hE1 : E1.card ≤ C_high := le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
    have hE2 : E2.card ≤ C_nl := hl_nl
    have hE4 : E4.card ≤ C_hub := le_trans (Finset.card_le_card Finset.inter_subset_right) hH_bad
    have hE3 : E3.card ≤ C_J + C_hub := by
      let f : V → V := fun x =>
        if hx : x ∈ E3 then
          Classical.choose (Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hx).2)
        else x
      have hf : ∀ x (hx : x ∈ E3), f x ∈ JStarOf G q L ∪ H_bad ∧ G.Adj x (f x) := fun x hx => by
        simp only [f, dite_eq_left hx]
        have hspec := Classical.choose_spec (Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hx).2)
        exact ⟨hspec.2, adj_of_mem_nf hspec.1⟩
      have hinj : Set.InjOn f (E3 : Set V) := by
        intro x1 hx1 x2 hx2 heq
        by_contra hne
        have h1 := hf x1 hx1
        have h2 := hf x2 hx2
        have hlx1 : G.Adj l x1 := adj_of_mem_nf (Finset.mem_filter.mp hx1).1
        have hlx2 : G.Adj l x2 := adj_of_mem_nf (Finset.mem_filter.mp hx2).1
        have hlw : l ≠ f x1 := by
          intro h
          rw [← h] at h1
          rcases Finset.mem_union.mp h1.1 with hJ | hH
          · have : l ∈ regSet G q := (Finset.mem_filter.mp hJ).1
            rw [mem_regSet] at this
            have := mem_lowSet.mp hl_low
            omega
          · exact hl_nbad hH
        have hm1 : x1 ∈ G.neighborFinset l ∩ G.neighborFinset (f x1) :=
          mem_inter.mpr ⟨mem_nf_of_adj hlx1, mem_nf_of_adj h1.2.symm⟩
        have hm2 : x2 ∈ G.neighborFinset l ∩ G.neighborFinset (f x1) :=
          mem_inter.mpr ⟨mem_nf_of_adj hlx2, mem_nf_of_adj (heq ▸ h2.2.symm)⟩
        have h2c := Finset.one_lt_card.mpr ⟨x1, hm1, x2, hm2, hne⟩
        exact absurd (hfree l (f x1) hlw) (by omega)
      have himg : E3.image f ⊆ JStarOf G q L ∪ H_bad := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
        exact (hf x hx).1
      calc E3.card = (E3.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (JStarOf G q L ∪ H_bad).card := Finset.card_le_card himg
        _ ≤ (JStarOf G q L).card + H_bad.card := Finset.card_union_le _ _
        _ ≤ C_J + C_hub := by omega
    have hcov : G.neighborFinset l ⊆ X_sel ∪ E1 ∪ E2 ∪ E3 ∪ E4 := by
      intro x hx
      by_cases hx1 : x ∈ highSet G q
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (mem_inter.mpr ⟨hx, hx1⟩))))
      · by_cases hx2 : x ∈ lowSet G q \ L
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_inter.mpr ⟨hx, hx2⟩)))
        · by_cases hx3 : ¬ Disjoint (G.neighborFinset x) (JStarOf G q L ∪ H_bad)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,
            hx3⟩))
          · by_cases hx4 : x ∈ H_bad
            · exact Finset.mem_union_right _ (mem_inter.mpr ⟨hx, hx4⟩)
            · push Not at hx3
              have hxRL : x ∈ regSet G q ∪ L := by
                by_cases hxL : x ∈ L
                · exact Finset.mem_union_right _ hxL
                · have hx_nlow : x ∉ lowSet G q := fun hlx => hx2 (mem_sdiff.mpr ⟨hlx, hxL⟩)
                  rw [mem_lowSet, not_lt] at hx_nlow
                  rw [mem_highSet, not_lt] at hx1
                  exact Finset.mem_union_left _ (mem_regSet.mpr (by omega))
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_inter.mpr ⟨hx, hxRL⟩, hx3,
                  hx4⟩))))
    have hdeg_l : q + 1 - K0 ≤ (G.neighborFinset l).card := by
      rw [card_neighborFinset_eq_degree]
      unfold deficiency at hl_def
      omega
    have hu1 := Finset.card_union_le (X_sel ∪ E1 ∪ E2 ∪ E3) E4
    have hu2 := Finset.card_union_le (X_sel ∪ E1 ∪ E2) E3
    have hu3 := Finset.card_union_le (X_sel ∪ E1) E2
    have hu4 := Finset.card_union_le X_sel E1
    have hsub_le := Finset.card_le_card hcov
    omega
  -- Define bad pairs (x, y) where (B * Z) x y < 1
  let bad : V → V → Prop := fun x y => (BMat G q * ZMat G q) x y < 1
  have hbad_per_y : ∀ y ∈ Y_l, (X_sel.filter fun x => bad x y).card ≤ C_nl := by
    intro y hy
    have hy' := Finset.mem_sdiff.mp hy
    have hy_P : y ∈ posPartners G q l := (Finset.mem_inter.mp hy'.1).1
    have hy_RL : y ∈ regSet G q ∪ L := (Finset.mem_inter.mp hy'.1).2
    have hy_nJ : y ∉ JStarOf G q L := hy'.2
    have hfy_01 : deficiency G q y = 0 ∨ deficiency G q y = 1 := by
      rcases Finset.mem_union.mp hy_RL with hyR | hyL
      · exact Or.inl (mem_regSet.mp hyR)
      · exact Or.inr (hL_sub y hyL)
    have hbad_ex : ∀ x ∈ X_sel.filter (fun x => bad x y),
        ∃ w ∈ (G.neighborFinset y ∩ (lowSet G q \ L)).erase l, G.Adj x w := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hxs := hX_sel_sub x hx'.1
      have hbadxy : (BMat G q * ZMat G q) x y < 1 := hx'.2
      by_contra hnone
      push Not at hnone
      have hsum_ge1 : 1 ≤ (BMat G q * ZMat G q) x y := by
        rw [Matrix.mul_apply]
        have hl_term : 1 ≤ BMat G q x l * ZMat G q l y := by
          have hxl : x ≠ l := G.ne_of_adj (adj_of_mem_nf hxs.1).symm
          have hBxl : BMat G q x l = 1 := by
            simp [BMat, hxl, (adj_of_mem_nf hxs.1).symm]
          have hZly : 1 ≤ ZMat G q l y := by
            obtain ⟨z, hz⟩ := ZMat_is_int G q l y
            have hpos : 0 < ZMat G q l y := (Finset.mem_filter.mp hy_P).2
            rw [hz] at hpos ⊢
            have : (1 : ℤ) ≤ z := by
              have : (0 : ℤ) < z := by exact_mod_cast hpos
              omega
            exact_mod_cast this
          rw [hBxl, one_mul]; exact hZly
        have hother_nonneg : ∀ w : V, w ≠ l → 0 ≤ BMat G q x w * ZMat G q w y := by
          intro w hwl
          by_cases hwx : w = x
          · subst hwx
            have hBxx : BMat G q w w = (deficiency G q w : ℚ) := by
              simp [BMat]
            rw [hBxx]
            rcases Finset.mem_union.mp hxs.2.1 with hxR | hxL
            · rw [mem_regSet.mp hxR]; simp
            · have hfw : (deficiency G q w : ℚ) = 1 := by exact_mod_cast hL_sub w hxL
              rw [hfw, one_mul]
              rcases Finset.mem_union.mp hy_RL with hyR | hyL
              · have hwy : w ≠ y := by
                  intro h; subst h; rw [mem_regSet.mp hyR] at hfw; norm_num at hfw
                rw [ZMat_offDiag G q hwy]
                by_cases hadj : G.Adj w y
                · rw [ite_eq_left hadj, hfw, mem_regSet.mp hyR]
                  have hcod0 : codeg G w y = 0 := by
                    by_contra hne0
                    have hpos : 1 ≤ codeg G w y := Nat.pos_of_ne_zero hne0
                    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
                    rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
                    exact hy_nJ (Finset.mem_filter.mpr ⟨hyR, w, hxL, hadj.symm, z, hz.2, hz.1⟩)
                  rw [hcod0]; norm_num
                · rw [ite_eq_right hadj]
                  have : (codeg G w y : ℚ) ≤ 1 := by exact_mod_cast hfree w y hwy
                  linarith
              · by_cases hwy : w = y
                · subst hwy; rw [ZMat_diag G q w, hfw]; norm_num
                · have hnadj : ¬ G.Adj w y := fun hadj => hL_indep hxL hyL hwy hadj
                  rw [ZMat_offDiag G q hwy, ite_eq_right hnadj]
                  have : (codeg G w y : ℚ) ≤ 1 := by exact_mod_cast hfree w y hwy
                  linarith
          · have hBxw : BMat G q x w = if G.Adj x w then 1 else 0 := by
              simp [BMat, Ne.symm hwx]
            rw [hBxw]
            split_ifs with hadj
            · rw [one_mul]
              by_cases hwy : w = y
              · subst hwy
                rw [ZMat_diag G q w]
                rcases hfy_01 with h0 | h1
                · rw [h0]; norm_num
                · rw [h1]; norm_num
              · rw [ZMat_offDiag G q hwy]
                by_cases hwy_adj : G.Adj w y
                · rw [ite_eq_left hwy_adj]
                  have hcod : (codeg G w y : ℚ) ≤ 1 := by exact_mod_cast hfree w y hwy
                  by_cases hw_high : w ∈ highSet G q
                  · have hfw : (deficiency G q w : ℚ) ≤ -1 := by
                      exact_mod_cast (by have := mem_highSet.mp hw_high; omega :
                        deficiency G q w ≤ -1)
                    rcases hfy_01 with h0 | h1
                    · rw [h0]; push_cast; linarith
                    · rw [h1]; push_cast; linarith
                  · by_cases hw_reg : w ∈ regSet G q
                    · have hfw : deficiency G q w = 0 := mem_regSet.mp hw_reg
                      rcases Finset.mem_union.mp hy_RL with hyR | hyL
                      · rw [hfw, mem_regSet.mp hyR]; push_cast; linarith
                      · have hcod0 : codeg G w y = 0 := by
                          by_contra hne0
                          obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
                          rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
                          have hwJ : w ∈ JStarOf G q L :=
                            Finset.mem_filter.mpr ⟨hw_reg, y, hyL, hwy_adj, z, hz.1, hz.2⟩
                          exact Finset.disjoint_left.mp hxs.2.2.1 (mem_nf_of_adj hadj)
                            (Finset.mem_union_left _ hwJ)
                        rw [hcod0, hfw, hL_sub y hyL]; norm_num
                    · have hw_low : w ∈ lowSet G q := by
                        rw [mem_highSet, not_lt] at hw_high
                        rw [mem_regSet] at hw_reg
                        rw [mem_lowSet]; omega
                      by_cases hwL : w ∈ L
                      · rcases Finset.mem_union.mp hy_RL with hyR | hyL
                        · have hcod0 : codeg G w y = 0 := by
                            by_contra hne0
                            obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
                            rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
                            exact hy_nJ (Finset.mem_filter.mpr ⟨hyR, w, hwL, hwy_adj.symm, z,
                              hz.2, hz.1⟩)
                          rw [hcod0, hL_sub w hwL, mem_regSet.mp hyR]; norm_num
                        · exact absurd hwy_adj (hL_indep hwL hyL hwy)
                      · exfalso
                        exact hnone w (Finset.mem_erase.mpr ⟨hwl,
                          mem_inter.mpr ⟨mem_nf_of_adj hwy_adj.symm,
                            mem_sdiff.mpr ⟨hw_low, hwL⟩⟩⟩) hadj
                · rw [ite_eq_right hwy_adj]
                  have : (codeg G w y : ℚ) ≤ 1 := by exact_mod_cast hfree w y hwy
                  linarith
            · simp
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
        have hrest : 0 ≤ ∑ w ∈ Finset.univ.erase l, BMat G q x w * ZMat G q w y :=
          Finset.sum_nonneg fun w hw => hother_nonneg w (Finset.mem_erase.mp hw).1
        linarith
      linarith
    let f : V → V := fun x =>
      if hx : x ∈ X_sel.filter fun x => bad x y then (hbad_ex x hx).choose else x
    have hf : ∀ x (hx : x ∈ X_sel.filter fun x => bad x y),
        f x ∈ (G.neighborFinset y ∩ (lowSet G q \ L)).erase l ∧ G.Adj x (f x) := fun x hx => by
      simp only [f, dite_eq_left hx]
      exact (hbad_ex x hx).choose_spec
    have hinj : Set.InjOn f ((X_sel.filter fun x => bad x y) : Set V) := by
      intro x1 hx1 x2 hx2 heq
      by_contra hne
      have h1 := hf x1 hx1
      have h2 := hf x2 hx2
      have hxs1 := hX_sel_sub x1 (Finset.mem_filter.mp hx1).1
      have hxs2 := hX_sel_sub x2 (Finset.mem_filter.mp hx2).1
      have hlw : l ≠ f x1 := (Finset.mem_erase.mp h1.1).1.symm
      have hm1 : x1 ∈ G.neighborFinset l ∩ G.neighborFinset (f x1) :=
        mem_inter.mpr ⟨hxs1.1, mem_nf_of_adj h1.2.symm⟩
      have hm2 : x2 ∈ G.neighborFinset l ∩ G.neighborFinset (f x1) :=
        mem_inter.mpr ⟨hxs2.1, mem_nf_of_adj (heq ▸ h2.2.symm)⟩
      have h2c := Finset.one_lt_card.mpr ⟨x1, hm1, x2, hm2, hne⟩
      exact absurd (hfree l (f x1) hlw) (by omega)
    have himg : (X_sel.filter fun x => bad x y).image f ⊆
        (G.neighborFinset y ∩ (lowSet G q \ L)).erase l := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      exact (hf x hx).1
    calc (X_sel.filter fun x => bad x y).card
        = ((X_sel.filter fun x => bad x y).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((G.neighborFinset y ∩ (lowSet G q \ L)).erase l).card := Finset.card_le_card himg
      _ ≤ (G.neighborFinset y ∩ (lowSet G q \ L)).card :=
        Finset.card_le_card (Finset.erase_subset _ _)
      _ ≤ C_nl := hnl_RL y hy_RL
  -- Double count bad pairs on X_sel × Y_l to find x0
  have hbad_total : ∑ x ∈ X_sel, (Y_l.filter fun y => bad x y).card ≤ C_nl * Y_l.card := by
    have h1 : ∑ x ∈ X_sel, (Y_l.filter fun y => bad x y).card =
        ∑ y ∈ Y_l, (X_sel.filter fun x => bad x y).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1]
    calc ∑ y ∈ Y_l, (X_sel.filter fun x => bad x y).card
        ≤ ∑ _y ∈ Y_l, C_nl := Finset.sum_le_sum hbad_per_y
      _ = Y_l.card * C_nl := by simp
      _ = C_nl * Y_l.card := mul_comm _ _
  have hX_sel_pos : 0 < X_sel.card := by omega
  have hX_sel_2C : 2 * C_nl + 1 ≤ X_sel.card := by omega
  have hx0_ex : ∃ x0 ∈ X_sel, 2 * (Y_l.filter fun y => bad x0 y).card ≤ Y_l.card := by
    by_contra hall
    push Not at hall
    have hsum_gt : X_sel.card * Y_l.card < 2 * ∑ x ∈ X_sel, (Y_l.filter fun y => bad x y).card := by
      calc X_sel.card * Y_l.card
          = ∑ _x ∈ X_sel, Y_l.card := by simp
        _ < ∑ x ∈ X_sel, 2 * (Y_l.filter fun y => bad x y).card := by
            refine Finset.sum_lt_sum (fun x hx => (hall x hx).le) ?_
            obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hX_sel_pos
            exact ⟨x0, hx0, hall x0 hx0⟩
        _ = 2 * ∑ x ∈ X_sel, (Y_l.filter fun y => bad x y).card := (Finset.mul_sum _ _ _).symm
    nlinarith
  obtain ⟨x0, hx0_mem, hx0_bad⟩ := hx0_ex
  let Y0 := Y_l.filter fun y => ¬ bad x0 y
  have hY0_card : B0 * (4 * B0 + 3) + 1 ≤ Y0.card := by
    have hsplit : Y_l.card = Y0.card + (Y_l.filter fun y => bad x0 y).card :=
      (Finset.card_filter_add_card_filter_not (fun y => bad x0 y)).symm.trans (add_comm _ _)
    have hassoc : 2 * B0 * (4 * B0 + 3) = 2 * (B0 * (4 * B0 + 3)) := mul_assoc _ _ _
    omega
  -- Every y ∈ Y0 has a B-neighbor z ∈ P_{x0}
  have hY0_cover : ∀ y ∈ Y0, ∃ z ∈ posPartners G q x0, z = y ∨ G.Adj z y := by
    intro y hy
    have hy' := Finset.mem_filter.mp hy
    have hyY := Finset.mem_sdiff.mp hy'.1
    have hyRL := (Finset.mem_inter.mp hyY.1).2
    have hnot_bad : 1 ≤ (BMat G q * ZMat G q) x0 y := by
      simpa [bad, not_lt] using hy'.2
    rw [BMat_mul_ZMat_comm, Matrix.mul_apply] at hnot_bad
    by_contra hnone
    push Not at hnone
    have hle0 : ∑ z : V, ZMat G q x0 z * BMat G q z y ≤ 0 := by
      refine Finset.sum_nonpos fun z _ => ?_
      have hBzy_nonneg : 0 ≤ BMat G q z y := by
        simp only [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
        have hfy_nonneg : 0 ≤ (deficiency G q y : ℚ) := by
          rcases Finset.mem_union.mp hyRL with hyR | hyL
          · rw [mem_regSet.mp hyR]; norm_num
          · rw [hL_sub y hyL]; norm_num
        by_cases hzy : z = y
        · subst hzy; split_ifs <;> linarith only [hfy_nonneg]
        · simp [hzy]; split_ifs <;> norm_num
      by_cases hzP : z ∈ posPartners G q x0
      · have hnot : ¬ (z = y ∨ G.Adj z y) := not_or.mpr (hnone z hzP)
        push Not at hnot
        have hB0 : BMat G q z y = 0 := by
          simp [BMat, hnot.1, hnot.2]
        rw [hB0, mul_zero]
      · have hz_le : ZMat G q x0 z ≤ 0 := by
          simp only [posPartners, mem_filter, mem_univ, true_and, not_lt] at hzP
          exact hzP
        exact mul_nonpos_of_nonpos_of_nonneg hz_le hBzy_nonneg
    linarith
  -- Pigeonhole over z ∈ P_{x0}
  have hx0_P_le : (posPartners G q x0).card ≤ B0 := by
    have hxs := hX_sel_sub x0 hx0_mem
    exact hx_pos_bd x0 hxs.2.1 hxs.2.2.1
  have hz_ex : ∃ z ∈ posPartners G q x0,
      4 * B0 + 4 ≤ (Y0.filter fun y => z = y ∨ G.Adj z y).card := by
    by_contra hall
    push Not at hall
    have hcov : Y0 ⊆ (posPartners G q x0).biUnion fun z => Y0.filter fun y => z = y ∨ G.Adj z y :=
      by
      intro y hy
      obtain ⟨z, hzP, hzy⟩ := hY0_cover y hy
      exact Finset.mem_biUnion.mpr ⟨z, hzP, Finset.mem_filter.mpr ⟨hy, hzy⟩⟩
    have hle : Y0.card ≤ ∑ z ∈ posPartners G q x0, (Y0.filter fun y => z = y ∨ G.Adj z y).card :=
      le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    have hle2 : ∑ z ∈ posPartners G q x0, (Y0.filter fun y => z = y ∨ G.Adj z y).card ≤
        (posPartners G q x0).card * (4 * B0 + 3) := by
      calc ∑ z ∈ posPartners G q x0, (Y0.filter fun y => z = y ∨ G.Adj z y).card
          ≤ ∑ _z ∈ posPartners G q x0, (4 * B0 + 3) := Finset.sum_le_sum fun z hz => by
            have := hall z hz; omega
        _ = (posPartners G q x0).card * (4 * B0 + 3) := by simp
    have hle3 : (posPartners G q x0).card * (4 * B0 + 3) ≤ B0 * (4 * B0 + 3) :=
      Nat.mul_le_mul_right _ hx0_P_le
    linarith only [hY0_card, hle, hle2, hle3]
  obtain ⟨z, hz_x0P, hz_Y1⟩ := hz_ex
  let Y1 := (Y0.filter fun y => z = y ∨ G.Adj z y).erase z
  have hY1_card : 4 * B0 + 3 ≤ Y1.card := by
    have := Finset.pred_card_le_card_erase (s := Y0.filter fun y => z = y ∨ G.Adj z y) (a := z)
    dsimp only [Y1]; omega
  -- Every x ∈ X_sel with z ∉ P_x has at least Y1.card - 2*B0 bad y ∈ Y1
  let X_bad := X_sel.filter fun x => z ∉ posPartners G q x
  have hX_bad_each : ∀ x ∈ X_bad, Y1.card - 2 * B0 ≤ (Y1.filter fun y => bad x y).card := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxs := hX_sel_sub x hx'.1
    have hx_P_le : (posPartners G q x).card ≤ B0 := hx_pos_bd x hxs.2.1 hxs.2.2.1
    have hxz_nP : z ∉ posPartners G q x := hx'.2
    let Y1_good := Y1.filter fun y => ¬ bad x y
    have hY1_good_cov : Y1_good ⊆
        (posPartners G q x).biUnion fun w => Y1.filter fun y => w = y ∨ G.Adj w y := by
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      have hyY1 := Finset.mem_erase.mp hy'.1
      have hyY0 := (Finset.mem_filter.mp hyY1.2).1
      have hyRL := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyY0).1).1).2
      have hnot_bad : 1 ≤ (BMat G q * ZMat G q) x y := by
        simpa [bad, not_lt] using hy'.2
      rw [BMat_mul_ZMat_comm, Matrix.mul_apply] at hnot_bad
      by_contra hnone
      rw [Finset.mem_biUnion] at hnone
      push Not at hnone
      have hle0 : ∑ w : V, ZMat G q x w * BMat G q w y ≤ 0 := by
        refine Finset.sum_nonpos fun w _ => ?_
        have hBwy_nonneg : 0 ≤ BMat G q w y := by
          simp only [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
          have hfy_nonneg : 0 ≤ (deficiency G q y : ℚ) := by
            rcases Finset.mem_union.mp hyRL with hyR | hyL
            · rw [mem_regSet.mp hyR]; norm_num
            · rw [hL_sub y hyL]; norm_num
          by_cases hwy : w = y
          · subst hwy; split_ifs <;> linarith only [hfy_nonneg]
          · simp [hwy]; split_ifs <;> norm_num
        by_cases hwP : w ∈ posPartners G q x
        · have hnot := hnone w hwP
          rw [Finset.mem_filter] at hnot
          have hnot2 : ¬ (w = y ∨ G.Adj w y) := fun h => hnot ⟨hy'.1, h⟩
          push Not at hnot2
          have hB0 : BMat G q w y = 0 := by simp [BMat, hnot2.1, hnot2.2]
          rw [hB0, mul_zero]
        · have hw_le : ZMat G q x w ≤ 0 := by
            simp only [posPartners, mem_filter, mem_univ, true_and, not_lt] at hwP
            exact hwP
          exact mul_nonpos_of_nonpos_of_nonneg hw_le hBwy_nonneg
      linarith
    have hY1_good_le : Y1_good.card ≤ 2 * B0 := by
      have heach_w : ∀ w ∈ posPartners G q x, (Y1.filter fun y => w = y ∨ G.Adj w y).card ≤ 2 := by
        intro w hw
        have hwz : w ≠ z := fun h => hxz_nP (h ▸ hw)
        have hsub : Y1.filter (fun y => w = y ∨ G.Adj w y) ⊆
            insert w (G.neighborFinset w ∩ G.neighborFinset z) := by
          intro y hy
          have hy' := Finset.mem_filter.mp hy
          have hyY1 := Finset.mem_erase.mp hy'.1
          have hy_z : G.Adj z y := by
            rcases (Finset.mem_filter.mp hyY1.2).2 with rfl | hzy
            · exact absurd rfl hyY1.1
            · exact hzy
          rcases hy'.2 with rfl | hwy
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (mem_inter.mpr ⟨mem_nf_of_adj hwy, mem_nf_of_adj hy_z⟩)
        have hcod : (G.neighborFinset w ∩ G.neighborFinset z).card ≤ 1 := hfree w z hwz
        exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by omega))
      calc Y1_good.card
          ≤ ((posPartners G q x).biUnion fun w => Y1.filter fun y => w = y ∨ G.Adj w y).card :=
            Finset.card_le_card hY1_good_cov
        _ ≤ ∑ w ∈ posPartners G q x, (Y1.filter fun y => w = y ∨ G.Adj w y).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ posPartners G q x, 2 := Finset.sum_le_sum heach_w
        _ = (posPartners G q x).card * 2 := by simp
        _ ≤ B0 * 2 := Nat.mul_le_mul_right 2 hx_P_le
        _ = 2 * B0 := mul_comm _ _
    have hsplit : Y1.card = Y1_good.card + (Y1.filter fun y => bad x y).card :=
      (Finset.card_filter_add_card_filter_not (fun y => bad x y)).symm.trans (add_comm _ _)
    omega
  have hX_bad_le : X_bad.card ≤ 2 * C_nl := by
    have hsum_lo : X_bad.card * (Y1.card - 2 * B0) ≤
        ∑ x ∈ X_bad, (Y1.filter fun y => bad x y).card := by
      calc X_bad.card * (Y1.card - 2 * B0)
          = ∑ _x ∈ X_bad, (Y1.card - 2 * B0) := by simp
        _ ≤ ∑ x ∈ X_bad, (Y1.filter fun y => bad x y).card := Finset.sum_le_sum hX_bad_each
    have hsum_hi : ∑ x ∈ X_bad, (Y1.filter fun y => bad x y).card ≤ C_nl * Y1.card := by
      have h1 : ∑ x ∈ X_bad, (Y1.filter fun y => bad x y).card =
          ∑ y ∈ Y1, (X_bad.filter fun x => bad x y).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [h1]
      calc ∑ y ∈ Y1, (X_bad.filter fun x => bad x y).card
          ≤ ∑ y ∈ Y1, (X_sel.filter fun x => bad x y).card := by
            refine Finset.sum_le_sum fun y _ => Finset.card_le_card ?_
            exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)
        _ ≤ ∑ _y ∈ Y1, C_nl := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hyY0 : y ∈ Y0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).1
            exact hbad_per_y y (Finset.mem_filter.mp hyY0).1
        _ = Y1.card * C_nl := by simp
        _ = C_nl * Y1.card := mul_comm _ _
    have h2 : Y1.card ≤ 2 * (Y1.card - 2 * B0) := by omega
    have hpos : 0 < Y1.card - 2 * B0 := by omega
    nlinarith only [hsum_lo, hsum_hi, h2, hpos]
  let X_good := X_sel \ X_bad
  have hX_good_ge : q + 1 - K0 - C_high - 3 * C_nl - C_J - 2 * C_hub ≤ X_good.card := by
    have hsub : X_bad ⊆ X_sel := Finset.filter_subset _ _
    have hcard_diff : X_good.card + X_bad.card = X_sel.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hX_good_prop : ∀ x ∈ X_good, x ∈ X_sel ∧ z ∈ posPartners G q x := fun x hx => by
    have hx' := Finset.mem_sdiff.mp hx
    refine ⟨hx'.1, ?_⟩
    by_contra hnot
    exact hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, hnot⟩)
  -- Show z ≠ l
  have hz_ne_l : z ≠ l := by
    intro hzl
    subst hzl
    have hxs := hX_sel_sub x0 hx0_mem
    have hx0l : x0 ≠ z := G.ne_of_adj (adj_of_mem_nf hxs.1).symm
    have hZx0z : ZMat G q x0 z ≤ 0 := by
      rw [ZMat_offDiag G q hx0l, ite_eq_left (adj_of_mem_nf hxs.1).symm]
      have hfx0 : 0 ≤ (deficiency G q x0 : ℚ) := by
        rcases Finset.mem_union.mp hxs.2.1 with hR | hL
        · rw [mem_regSet.mp hR]; norm_num
        · rw [hL_sub x0 hL]; norm_num
      have hfz : 1 ≤ (deficiency G q z : ℚ) := by
        exact_mod_cast mem_lowSet.mp hl_low
      linarith
    have hz_pos : 0 < ZMat G q x0 z := (Finset.mem_filter.mp hz_x0P).2
    linarith
  -- Show ¬ G.Adj l z
  have hlnadj_z : ¬ G.Adj l z := by
    intro hadj
    have hsub : X_good.erase z ⊆ G.neighborFinset l ∩ G.neighborFinset z := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      obtain ⟨hx_sel, hz_xP⟩ := hX_good_prop x hx'.2
      have hxs := hX_sel_sub x hx_sel
      have hl_mem : l ∈ G.neighborFinset x ∩ G.neighborFinset z :=
        mem_inter.mpr ⟨mem_nf_of_adj (adj_of_mem_nf hxs.1).symm,
          mem_nf_of_adj hadj.symm⟩
      have hcod_pos : 1 ≤ codeg G x z := Finset.card_pos.mpr ⟨l, hl_mem⟩
      have hZ_pos : 0 < ZMat G q x z := (Finset.mem_filter.mp hz_xP).2
      rw [ZMat_offDiag G q hx'.1] at hZ_pos
      have hxz_adj : G.Adj x z := by
        by_contra hnadj
        rw [ite_eq_right hnadj] at hZ_pos
        have : (codeg G x z : ℚ) ≥ 1 := by exact_mod_cast hcod_pos
        linarith
      exact mem_inter.mpr ⟨hxs.1, mem_nf_of_adj hxz_adj.symm⟩
    have hle : (X_good.erase z).card ≤ codeg G l z := Finset.card_le_card hsub
    have hcod1 : codeg G l z ≤ 1 := hfree l z hz_ne_l.symm
    have hX_good_3 : 3 ≤ X_good.card := by omega
    have := Finset.pred_card_le_card_erase (s := X_good) (a := z)
    omega
  -- Apply N4_addEdge_le_paths3 to (l, z) and contradict hgamma
  have hN4_le : N4 (addEdge G l z) ≤ K0 + C_high + 3 * C_nl + C_J + 2 * C_hub + 1 := by
    have hpaths := N4_addEdge_le_paths3 G hfree hz_ne_l.symm hlnadj_z
    let P := (G.neighborFinset l ×ˢ G.neighborFinset z).filter fun p => G.Adj p.1 p.2
    have hP_proj : P.card ≤
        ((G.neighborFinset l \ X_good) ∪ (G.neighborFinset l ∩ G.neighborFinset z)).card := by
      let S_b := (G.neighborFinset l \ X_good) ∪ (G.neighborFinset l ∩ G.neighborFinset z)
      have hsub_P : P ⊆ S_b.biUnion fun b =>
          ((G.neighborFinset z).filter (G.Adj b)).map
            ⟨fun a => (b, a), fun a1 a2 h => (Prod.ext_iff.mp h).2⟩ := by
        rintro ⟨b, a⟩ hp
        have hp' := Finset.mem_filter.mp hp
        have hba := Finset.mem_product.mp hp'.1
        have hbadj : G.Adj b a := hp'.2
        have hbS : b ∈ S_b := by
          by_cases hbX : b ∈ X_good
          · refine Finset.mem_union_right _ ?_
            obtain ⟨_, hz_bP⟩ := hX_good_prop b hbX
            have hbz : b ≠ z := fun h => hlnadj_z (h ▸ adj_of_mem_nf hba.1)
            have hcod_pos : 1 ≤ codeg G b z := Finset.card_pos.mpr
              ⟨a, mem_inter.mpr ⟨mem_nf_of_adj hbadj, hba.2⟩⟩
            have hZ_pos : 0 < ZMat G q b z := (Finset.mem_filter.mp hz_bP).2
            rw [ZMat_offDiag G q hbz] at hZ_pos
            have hbz_adj : G.Adj b z := by
              by_contra hnadj
              rw [ite_eq_right hnadj] at hZ_pos
              have : (codeg G b z : ℚ) ≥ 1 := by exact_mod_cast hcod_pos
              linarith
            exact mem_inter.mpr ⟨hba.1, mem_nf_of_adj hbz_adj.symm⟩
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hba.1, hbX⟩)
        exact Finset.mem_biUnion.mpr ⟨b, hbS, Finset.mem_map.mpr
          ⟨a, Finset.mem_filter.mpr ⟨hba.2, hbadj⟩, rfl⟩⟩
      calc P.card
          ≤ (S_b.biUnion fun b => ((G.neighborFinset z).filter (G.Adj b)).map
              ⟨fun a => (b, a), fun a1 a2 h => (Prod.ext_iff.mp h).2⟩).card :=
            Finset.card_le_card hsub_P
        _ ≤ ∑ b ∈ S_b, (((G.neighborFinset z).filter (G.Adj b)).map
              ⟨fun a => (b, a), fun a1 a2 h => (Prod.ext_iff.mp h).2⟩).card :=
            Finset.card_biUnion_le
        _ = ∑ b ∈ S_b, ((G.neighborFinset z).filter (G.Adj b)).card := by
            refine Finset.sum_congr rfl fun b _ => Finset.card_map _
        _ ≤ ∑ _b ∈ S_b, 1 := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hbl : b ∈ G.neighborFinset l := by
              rcases Finset.mem_union.mp hb with h1 | h2
              · exact (Finset.mem_sdiff.mp h1).1
              · exact (Finset.mem_inter.mp h2).1
            have hbz : b ≠ z := fun h => hlnadj_z (h ▸ adj_of_mem_nf hbl)
            have heq : (G.neighborFinset z).filter (G.Adj b) =
                G.neighborFinset b ∩ G.neighborFinset z := by
              ext a; simp [and_comm]
            rw [heq]
            exact hfree b z hbz
        _ = S_b.card := by simp
    have hX_good_sub_l : X_good ⊆ G.neighborFinset l := fun x hx =>
      (hX_sel_sub x (Finset.mem_sdiff.mp hx).1).1
    have hdiff_le : (G.neighborFinset l \ X_good).card ≤ K0 + C_high + 3 * C_nl + C_J +
      2 * C_hub := by
      have h1 : (G.neighborFinset l \ X_good).card + X_good.card = (G.neighborFinset l).card :=
        Finset.card_sdiff_add_card_eq_card hX_good_sub_l
      have hdeg_le : (G.neighborFinset l).card ≤ q + 1 := by
        rw [card_neighborFinset_eq_degree]
        have hfl_pos := mem_lowSet.mp hl_low
        unfold deficiency at hfl_pos
        omega
      omega
    have hcod_lz : (G.neighborFinset l ∩ G.neighborFinset z).card ≤ 1 := hfree l z hz_ne_l.symm
    have hU_le :=
      Finset.card_union_le (G.neighborFinset l \ X_good) (G.neighborFinset l ∩ G.neighborFinset z)
    change N4 (addEdge G l z) ≤ P.card at hpaths
    omega
  have hgam := hgamma l z hz_ne_l.symm hlnadj_z
  have hN4_q : (N4 (addEdge G l z) : ℚ) ≤ ((K0 + C_high + 3 * C_nl + C_J + 2 * C_hub +
    1 : ℕ) : ℚ) := by
    exact_mod_cast hN4_le
  linarith

end Section5

section Section6

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- From Lemma 4.1 (`growing_deficiency_low_deg`), any vertex with sufficiently large deficiency
must have `≥ θ0 * q` low neighbors for large `i`. -/
lemma exists_hub_threshold (S : AssumedSeq)
    (hmax_deg : ∀ i v, (S.G i).degree v ≤ S.q i + 2)
    (C_high : ℕ)
    (hhigh_card : ∀ i, (highSet (S.G i) (S.q i)).card ≤ C_high)
    (hFpos_le : ∀ i, Fpos (S.G i) (S.q i) ≤ 2 * S.q i + C_high)
    (hmin_deg : ∀ δ : ℚ, 0 < δ → ∃ I0 : ℕ, ∀ i, I0 ≤ i → ∀ v,
      (1 / 2 - δ) * (S.q i : ℚ) ≤ ((S.G i).degree v : ℚ)) :
    ∃ K0 : ℕ, ∃ θ0 : ℚ, ∃ I0 : ℕ, 1 ≤ K0 ∧ 0 < θ0 ∧
      ∀ i, I0 ≤ i → ∀ v, (K0 : ℤ) < deficiency (S.G i) (S.q i) v →
        θ0 * (S.q i : ℚ) ≤ (((S.G i).neighborFinset v ∩ lowSet (S.G i) (S.q i)).card : ℚ) := by
  by_contra hnone
  push Not at hnone
  have hstep : ∀ n I_min : ℕ, ∃ i, I_min ≤ i ∧
      ∃ v : Fin ((S.q i) ^ 2 + S.q i + 2),
        ((n + 1 : ℕ) : ℤ) < deficiency (S.G i) (S.q i) v ∧
        (((S.G i).neighborFinset v ∩ lowSet (S.G i) (S.q i)).card : ℚ) <
          (1 / ((n + 1 : ℕ) : ℚ)) * (S.q i : ℚ) := fun n I_min =>
    hnone (n + 1) (1 / ((n + 1 : ℕ) : ℚ)) I_min (by omega) (by positivity)
  let seq : ℕ → Σ i : ℕ, Fin ((S.q i) ^ 2 + S.q i + 2) :=
    Nat.rec
      (let p := Classical.choose (hstep 0 0); ⟨p,
        Classical.choose (Classical.choose_spec (hstep 0 0)).2⟩)
      (fun n prev =>
        let p := Classical.choose (hstep (n + 1) (prev.1 + 1))
        ⟨p, Classical.choose (Classical.choose_spec (hstep (n + 1) (prev.1 + 1))).2⟩)
  let φ : ℕ → ℕ := fun n => (seq n).1
  let l : ∀ n, Fin ((S.q (φ n)) ^ 2 + S.q (φ n) + 2) := fun n => (seq n).2
  have hφ_step : ∀ n, φ n < φ (n + 1) := fun n => by
    have hsp := Classical.choose_spec (hstep (n + 1) ((seq n).1 + 1))
    change (seq n).1 < Classical.choose (hstep (n + 1) ((seq n).1 + 1))
    exact Nat.lt_of_succ_le hsp.1
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ hφ_step
  have hseq_prop : ∀ n, ((n + 1 : ℕ) : ℤ) < deficiency (S.G (φ n)) (S.q (φ n)) (l n) ∧
      (((S.G (φ n)).neighborFinset (l n) ∩ lowSet (S.G (φ n)) (S.q (φ n))).card : ℚ) <
        (1 / ((n + 1 : ℕ) : ℚ)) * (S.q (φ n) : ℚ) := by
    intro n
    cases n with
    | zero =>
      exact Classical.choose_spec (Classical.choose_spec (hstep 0 0)).2
    | succ m =>
      exact Classical.choose_spec (Classical.choose_spec (hstep (m + 1) ((seq m).1 + 1))).2
  have hl : ∀ n, l n ∈ lowSet (S.G (φ n)) (S.q (φ n)) := fun n => by
    rw [mem_lowSet]
    have := (hseq_prop n).1
    omega
  have hk_grow : ∀ M : ℕ, ∃ N : ℕ, ∀ n, N ≤ n →
      (M : ℤ) ≤ deficiency (S.G (φ n)) (S.q (φ n)) (l n) := fun M => ⟨M, fun n hn => by
    have := (hseq_prop n).1
    omega⟩
  have hδ_small : ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      (((S.G (φ n)).neighborFinset (l n) ∩ lowSet (S.G (φ n)) (S.q (φ n))).card : ℚ) ≤
        ε * (S.q (φ n) : ℚ) := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : 1 / ((n + 1 : ℕ) : ℚ) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have hN_q : 1 / ε < (N : ℚ) := hN
      have hn_q : (N : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      have hlt : 1 / ε < ((n + 1 : ℕ) : ℚ) := by push_cast; linarith
      have := (div_lt_iff₀ hε).mp hlt
      linarith
    have hq_nonneg : (0 : ℚ) ≤ (S.q (φ n) : ℚ) := Nat.cast_nonneg _
    have h2 : (1 / ((n + 1 : ℕ) : ℚ)) * (S.q (φ n) : ℚ) ≤ ε * (S.q (φ n) : ℚ) :=
      mul_le_mul_of_nonneg_right h1 hq_nonneg
    exact le_trans (hseq_prop n).2.le h2
  exact growing_deficiency_low_deg S hmax_deg C_high hhigh_card hFpos_le hmin_deg φ hφ l hl
    hk_grow hδ_small

/-- Nonlight low degree bound for `v ∉ hubSet` in the growing-deficiency regime. -/
lemma nonlight_deg_growing_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (hmax : ∀ v, G.degree v ≤ q + 2)
    (C_high : ℕ) (hhigh : (highSet G q).card ≤ C_high)
    (hFpos : Fpos G q ≤ 2 * q + C_high)
    (eps : ℚ) (_hgamma : ∀ u v : V, u ≠ v → ¬ G.Adj u v → eps * (q : ℚ) ≤ (N4 (addEdge G u v) : ℚ))
    (K0 : ℕ) (b0 θ : ℚ) (hb0 : 0 < b0) (hθ : 0 < θ)
    (r : ℕ) (hr_gt : 4 / b0 < (r : ℚ))
    (hθ_r : 2 * (K0 : ℚ) * θ * (r : ℚ) ^ 2 ≤ b0 * (r : ℚ) / 4)
    (hq_r : (r : ℚ) ^ 2 * (2 + (K0 : ℚ) ^ 2) + (C_high : ℚ) < b0 * (r : ℚ) / 4 * (q : ℚ))
    (hloc : ∀ l ∈ lowSet G q, deficiency G q l ≤ (K0 : ℤ) →
      ((G.neighborFinset l ∩ lowSet G q).card : ℚ) ≤ θ * (q : ℚ) →
      (cfPos G q l : ℚ) ≤ (K0 : ℚ) * θ * (q : ℚ) →
      2 ≤ deficiency G q l ∨ q ≤ 2 * triRegDeg G q l →
      b0 * (q : ℚ) ≤ ((posPartners G q l ∩ lowSet G q).card : ℚ))
    (hhub_K0 : ∀ w ∈ lowSet G q \ hubSet G q θ, deficiency G q w ≤ (K0 : ℤ))
    (C_hub : ℕ) (hhub_card : (hubSet G q θ).card ≤ C_hub)
    {v : V} (hv_nhub : v ∉ hubSet G q θ) :
    (G.neighborFinset v ∩ (lowSet G q \ lightSetNoHub G q θ)).card ≤ 2 * C_hub + r := by
  let L := lightSetNoHub G q θ
  let A := ((lowSet G q \ L) \ hubSet G q θ).filter fun a => Disjoint (G.neighborFinset a) (hubSet
    G q θ)
  let B1 := G.neighborFinset v ∩ hubSet G q θ
  let B2 := (G.neighborFinset v).filter fun a => ¬ Disjoint (G.neighborFinset a) (hubSet G q θ)
  have hB1 : B1.card ≤ C_hub := le_trans (Finset.card_le_card Finset.inter_subset_right) hhub_card
  have hB2 : B2.card ≤ C_hub := by
    let f : V → V := fun a =>
      if ha : a ∈ B2 then
        Classical.choose (Finset.not_disjoint_iff.mp (Finset.mem_filter.mp ha).2)
      else v
    have hf : ∀ a (ha : a ∈ B2), f a ∈ hubSet G q θ ∧ G.Adj a (f a) := fun a ha => by
      simp only [f, dite_eq_left ha]
      have hspec := Classical.choose_spec (Finset.not_disjoint_iff.mp (Finset.mem_filter.mp ha).2)
      exact ⟨hspec.2, adj_of_mem_nf hspec.1⟩
    have hinj : Set.InjOn f (B2 : Set V) := by
      intro a1 ha1 a2 ha2 heq
      by_contra hne
      have h1 := hf a1 ha1
      have h2 := hf a2 ha2
      have hva1 : G.Adj v a1 := adj_of_mem_nf (Finset.mem_filter.mp ha1).1
      have hva2 : G.Adj v a2 := adj_of_mem_nf (Finset.mem_filter.mp ha2).1
      have hvu : v ≠ f a1 := fun h => hv_nhub (h ▸ h1.1)
      have hm1 : a1 ∈ G.neighborFinset v ∩ G.neighborFinset (f a1) :=
        mem_inter.mpr ⟨mem_nf_of_adj hva1, mem_nf_of_adj h1.2.symm⟩
      have hm2 : a2 ∈ G.neighborFinset v ∩ G.neighborFinset (f a1) :=
        mem_inter.mpr ⟨mem_nf_of_adj hva2, mem_nf_of_adj (heq ▸ h2.2.symm)⟩
      have h2c := Finset.one_lt_card.mpr ⟨a1, hm1, a2, hm2, hne⟩
      exact absurd (hfree v (f a1) hvu) (by omega)
    have himg : B2.image f ⊆ hubSet G q θ := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
      exact (hf a ha).1
    calc B2.card = (B2.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (hubSet G q θ).card := Finset.card_le_card himg
      _ ≤ C_hub := hhub_card
  have hA_sub : A ⊆ lowSet G q := fun a ha =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1).1
  have hA_def : ∀ a ∈ A, deficiency G q a ≤ (K0 : ℤ) := fun a ha => by
    have ha1 := Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1
    exact hhub_K0 a (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha1.1).1, ha1.2⟩)
  have hA_deg : ∀ a ∈ A, ((G.neighborFinset a ∩ lowSet G q).card : ℚ) ≤ θ * (q : ℚ) :=
    fun a ha => by
    have ha_nhub := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).2
    have ha_low := hA_sub ha
    simp only [hubSet, Finset.mem_filter, not_and, not_le] at ha_nhub
    exact (ha_nhub ha_low).le
  have hA_part : ∀ a ∈ A, b0 * (q : ℚ) ≤ ((posPartners G q a ∩ lowSet G q).card : ℚ) := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    have ha1 := Finset.mem_sdiff.mp ha'.1
    have ha2 := Finset.mem_sdiff.mp ha1.1
    have ha_low := ha2.1
    have ha_nL := ha2.2
    have ha_nhub := ha1.2
    have ha_disj := ha'.2
    have ha_deg := hA_deg a ha
    have ha_C : (cfPos G q a : ℚ) ≤ (K0 : ℚ) * θ * (q : ℚ) := by
      have hsum_le : cfPos G q a ≤ K0 * (G.neighborFinset a ∩ lowSet G q).card := by
        unfold cfPos
        calc ∑ w ∈ G.neighborFinset a, (deficiency G q w).toNat
            = ∑ w ∈ G.neighborFinset a ∩ lowSet G q, (deficiency G q w).toNat := by
              rw [← Finset.sum_subset Finset.inter_subset_left]
              intro w hw hnot
              have hw_nlow : w ∉ lowSet G q := fun hl => hnot (mem_inter.mpr ⟨hw, hl⟩)
              rw [mem_lowSet, not_lt] at hw_nlow
              exact Int.toNat_of_nonpos hw_nlow
          _ ≤ ∑ _w ∈ G.neighborFinset a ∩ lowSet G q, K0 := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hw_nhub : w ∉ hubSet G q θ := Finset.disjoint_left.mp ha_disj (mem_inter.mp hw).1
              have := hhub_K0 w (mem_sdiff.mpr ⟨(mem_inter.mp hw).2, hw_nhub⟩)
              omega
          _ = (G.neighborFinset a ∩ lowSet G q).card * K0 := by simp
          _ = K0 * (G.neighborFinset a ∩ lowSet G q).card := mul_comm _ _
      have h1 : (cfPos G q a : ℚ) ≤ (K0 : ℚ) * ((G.neighborFinset a ∩ lowSet G q).card : ℚ) := by
        exact_mod_cast hsum_le
      have hK0_nonneg : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
      linarith [mul_le_mul_of_nonneg_left ha_deg hK0_nonneg]
    have ha_case : 2 ≤ deficiency G q a ∨ q ≤ 2 * triRegDeg G q a := by
      by_contra hnot
      push Not at hnot
      have ha_pos := mem_lowSet.mp ha_low
      have ha_f1 : deficiency G q a = 1 := by omega
      have ha_lt : ((G.neighborFinset a ∩ lowSet G q).card : ℚ) < θ * (q : ℚ) := by
        simp only [hubSet, Finset.mem_filter, not_and, not_le] at ha_nhub
        exact ha_nhub ha_low
      exact ha_nL (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨ha_low, ha_lt, ha_f1, hnot.2⟩, ha_disj⟩)
    exact hloc a ha_low (hA_def a ha) ha_deg ha_C ha_case
  have hact :=
    active_low_deg_le hfree hcard hmax C_high hhigh hFpos K0 b0 θ hb0 hθ r hr_gt hθ_r hq_r
    A hA_sub hA_def (fun a ha w hw => by
      have ha_disj := (Finset.mem_filter.mp ha).2
      have hw_nhub : w ∉ hubSet G q θ := Finset.disjoint_left.mp ha_disj (mem_inter.mp hw).1
      exact hhub_K0 w (mem_sdiff.mpr ⟨(mem_inter.mp hw).2, hw_nhub⟩)) hA_deg hA_part v
  have hcov : G.neighborFinset v ∩ (lowSet G q \ L) ⊆ B1 ∪ B2 ∪ (G.neighborFinset v ∩ A) := by
    intro a ha
    have ha' := mem_inter.mp ha
    by_cases h1 : a ∈ hubSet G q θ
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_inter.mpr ⟨ha'.1, h1⟩))
    · by_cases h2 : ¬ Disjoint (G.neighborFinset a) (hubSet G q θ)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha'.1, h2⟩))
      · push Not at h2
        exact Finset.mem_union_right _ (mem_inter.mpr ⟨ha'.1, Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨ha'.2, h1⟩, h2⟩⟩)
  have hu1 := Finset.card_union_le (B1 ∪ B2) (G.neighborFinset v ∩ A)
  have hu2 := Finset.card_union_le B1 B2
  have hsub := Finset.card_le_card hcov
  dsimp only [L] at hsub
  omega

/-- Nonlight low degree bound for ALL `v` in the bounded-deficiency regime. -/
lemma nonlight_deg_bounded_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : C4Free G) (q : ℕ) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (hmax : ∀ v, G.degree v ≤ q + 2)
    (C_high : ℕ) (hhigh : (highSet G q).card ≤ C_high)
    (hFpos : Fpos G q ≤ 2 * q + C_high)
    (K0 : ℕ) (b0 θ : ℚ) (hb0 : 0 < b0) (hθ : 0 < θ)
    (r : ℕ) (hr_gt : 4 / b0 < (r : ℚ))
    (hθ_r : 2 * (K0 : ℚ) * θ * (r : ℚ) ^ 2 ≤ b0 * (r : ℚ) / 4)
    (hq_r : (r : ℚ) ^ 2 * (2 + (K0 : ℚ) ^ 2) + (C_high : ℚ) < b0 * (r : ℚ) / 4 * (q : ℚ))
    (hloc : ∀ l ∈ lowSet G q, deficiency G q l ≤ (K0 : ℤ) →
      ((G.neighborFinset l ∩ lowSet G q).card : ℚ) ≤ θ * (q : ℚ) →
      (cfPos G q l : ℚ) ≤ (K0 : ℚ) * θ * (q : ℚ) →
      2 ≤ deficiency G q l ∨ q ≤ 2 * triRegDeg G q l →
      b0 * (q : ℚ) ≤ ((posPartners G q l ∩ lowSet G q).card : ℚ))
    (hK0_all : ∀ w : V, deficiency G q w ≤ (K0 : ℤ))
    (C_hub : ℕ) (hhub_card : (hubSet G q θ).card ≤ C_hub)
    (v : V) :
    (G.neighborFinset v ∩ (lowSet G q \ lightSet G q θ)).card ≤ C_hub + r := by
  let L := lightSet G q θ
  let A := (lowSet G q \ L) \ hubSet G q θ
  let B1 := G.neighborFinset v ∩ hubSet G q θ
  have hB1 : B1.card ≤ C_hub := le_trans (Finset.card_le_card Finset.inter_subset_right) hhub_card
  have hA_sub : A ⊆ lowSet G q := fun a ha =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1
  have hA_def : ∀ a ∈ A, deficiency G q a ≤ (K0 : ℤ) := fun a _ => hK0_all a
  have hA_deg : ∀ a ∈ A, ((G.neighborFinset a ∩ lowSet G q).card : ℚ) ≤ θ * (q : ℚ) :=
    fun a ha => by
    have ha_nhub := (Finset.mem_sdiff.mp ha).2
    have ha_low := hA_sub ha
    simp only [hubSet, Finset.mem_filter, not_and, not_le] at ha_nhub
    exact (ha_nhub ha_low).le
  have hA_part : ∀ a ∈ A, b0 * (q : ℚ) ≤ ((posPartners G q a ∩ lowSet G q).card : ℚ) := by
    intro a ha
    have ha1 := Finset.mem_sdiff.mp ha
    have ha2 := Finset.mem_sdiff.mp ha1.1
    have ha_low := ha2.1
    have ha_nL := ha2.2
    have ha_nhub := ha1.2
    have ha_deg := hA_deg a ha
    have ha_C : (cfPos G q a : ℚ) ≤ (K0 : ℚ) * θ * (q : ℚ) := by
      have hsum_le : cfPos G q a ≤ K0 * (G.neighborFinset a ∩ lowSet G q).card := by
        unfold cfPos
        calc ∑ w ∈ G.neighborFinset a, (deficiency G q w).toNat
            = ∑ w ∈ G.neighborFinset a ∩ lowSet G q, (deficiency G q w).toNat := by
              rw [← Finset.sum_subset Finset.inter_subset_left]
              intro w hw hnot
              have hw_nlow : w ∉ lowSet G q := fun hl => hnot (mem_inter.mpr ⟨hw, hl⟩)
              rw [mem_lowSet, not_lt] at hw_nlow
              exact Int.toNat_of_nonpos hw_nlow
          _ ≤ ∑ _w ∈ G.neighborFinset a ∩ lowSet G q, K0 := by
              refine Finset.sum_le_sum fun w _ => ?_
              have := hK0_all w
              omega
          _ = (G.neighborFinset a ∩ lowSet G q).card * K0 := by simp
          _ = K0 * (G.neighborFinset a ∩ lowSet G q).card := mul_comm _ _
      have h1 : (cfPos G q a : ℚ) ≤ (K0 : ℚ) * ((G.neighborFinset a ∩ lowSet G q).card : ℚ) := by
        exact_mod_cast hsum_le
      have hK0_nonneg : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
      linarith [mul_le_mul_of_nonneg_left ha_deg hK0_nonneg]
    have ha_case : 2 ≤ deficiency G q a ∨ q ≤ 2 * triRegDeg G q a := by
      by_contra hnot
      push Not at hnot
      have ha_pos := mem_lowSet.mp ha_low
      have ha_f1 : deficiency G q a = 1 := by omega
      have ha_lt : ((G.neighborFinset a ∩ lowSet G q).card : ℚ) < θ * (q : ℚ) := by
        simp only [hubSet, Finset.mem_filter, not_and, not_le] at ha_nhub
        exact ha_nhub ha_low
      exact ha_nL (Finset.mem_filter.mpr ⟨ha_low, ha_lt, ha_f1, hnot.2⟩)
    exact hloc a ha_low (hA_def a ha) ha_deg ha_C ha_case
  have hact :=
    active_low_deg_le hfree hcard hmax C_high hhigh hFpos K0 b0 θ hb0 hθ r hr_gt hθ_r hq_r
    A hA_sub hA_def (fun _ _ w _ => hK0_all w) hA_deg hA_part v
  have hcov : G.neighborFinset v ∩ (lowSet G q \ L) ⊆ B1 ∪ (G.neighborFinset v ∩ A) := by
    intro a ha
    have ha' := mem_inter.mp ha
    by_cases h1 : a ∈ hubSet G q θ
    · exact Finset.mem_union_left _ (mem_inter.mpr ⟨ha'.1, h1⟩)
    · exact Finset.mem_union_right _ (mem_inter.mpr ⟨ha'.1, Finset.mem_sdiff.mpr ⟨ha'.2, h1⟩⟩)
  have hu1 := Finset.card_union_le B1 (G.neighborFinset v ∩ A)
  have hsub := Finset.card_le_card hcov
  dsimp only [L] at hsub
  omega

private lemma h2_aux (K0 C_high C_hub C_nl C_J B0 C_prop C_x : ℕ) :
    C_nl * 2 + C_high + C_J ≤
      100 * (K0 + C_high + C_hub + C_nl + C_J + B0 + C_prop + C_x + 100) := by omega

private lemma hA_lt_k_aux {A_const M_eps M_big k : ℕ} {eps : ℚ}
    (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hM_eps : 16 * (A_const : ℚ) / eps + 100 < (M_eps : ℚ))
    (hM_big : M_eps ≤ M_big) (hk_ge : M_big ≤ k) :
    (A_const : ℚ) < (k : ℚ) := by
  have h1 : (A_const : ℚ) ≤ 16 * (A_const : ℚ) / eps := by
    rw [le_div_iff₀ heps_pos]
    nlinarith only [heps_lt, Nat.cast_nonneg (α := ℚ) A_const]
  have hA_lt_q : (A_const : ℚ) < (M_eps : ℚ) := by linarith only [h1, hM_eps]
  have hA_M : A_const < M_eps := by exact_mod_cast hA_lt_q
  exact_mod_cast lt_of_lt_of_le (lt_of_lt_of_le hA_M hM_big) hk_ge

private lemma hA_aux (C_nl C_x C_high C_J : ℕ) :
    C_nl + 6 ≤ C_nl + C_x + C_high + C_J + 20 := by omega

private lemma hYg_ge_aux {k q C_nl C_high C_J A_const Y_good_card : ℕ}
    (hY_good_card : k * q - (C_nl + 5) * q - C_nl * 2 - C_high - C_J ≤ Y_good_card)
    (hle_q : C_nl * 2 + C_high + C_J ≤ q) (hle_A : C_nl + 6 ≤ A_const) :
    (k : ℚ) * (q : ℚ) - (A_const : ℚ) * (q : ℚ) ≤ (Y_good_card : ℚ) := by
  have h1 : ((k * q - (C_nl + 5) * q - C_nl * 2 - C_high - C_J : ℕ) : ℚ) ≤ (Y_good_card : ℚ) :=
    by exact_mod_cast hY_good_card
  have h2 : (C_nl : ℚ) * 2 + (C_high : ℚ) + (C_J : ℚ) ≤ (q : ℚ) := by exact_mod_cast hle_q
  have h3 : ((C_nl : ℚ) + 5 + 1) * (q : ℚ) ≤ (A_const : ℚ) * (q : ℚ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hle_A) (Nat.cast_nonneg q)
  have hsub_q : ∀ a b : ℕ, (a : ℚ) - (b : ℚ) ≤ ((a - b : ℕ) : ℚ) := fun a b => by
    by_cases h : b ≤ a
    · rw [Nat.cast_sub h]
    · have hz : a - b = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
      rw [hz, Nat.cast_zero]
      have hlt : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast le_of_not_ge h
      linarith only [hlt]
  have h4 : (k : ℚ) * (q : ℚ) - ((C_nl : ℚ) + 5) * (q : ℚ) - (C_nl : ℚ) * 2 - (C_high : ℚ) -
      (C_J : ℚ) ≤ ((k * q - (C_nl + 5) * q - C_nl * 2 - C_high - C_J : ℕ) : ℚ) := by
    have c1 := hsub_q (k * q - (C_nl + 5) * q - C_nl * 2 - C_high) C_J
    have c2 := hsub_q (k * q - (C_nl + 5) * q - C_nl * 2) C_high
    have c3 := hsub_q (k * q - (C_nl + 5) * q) (C_nl * 2)
    have c4 := hsub_q (k * q) ((C_nl + 5) * q)
    push_cast at c3 c4
    linarith only [c1, c2, c3, c4]
  linarith only [h1, h2, h3, h4]

private lemma hz_ex_bounded_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q k C_x A_const M_eps : ℕ) (eps : ℚ)
    (x : V) (Y_good : Finset V)
    (heps_pos : 0 < eps) (heps_lt : eps < 1) (hq_pos : 0 < q) (hk_pos : 0 < k)
    (hM_eps : 16 * (A_const : ℚ) / eps ≤ (M_eps : ℚ))
    (hM_le : M_eps ≤ k)
    (hCx_le : C_x ≤ A_const)
    (_hq_big : 100 * C_x + 100 ≤ q)
    (hq_eps : (100 : ℚ) ≤ eps * (q : ℚ))
    (hx_P : (posPartners G q x).card ≤ k + C_x)
    (hYg_ge : (k : ℚ) * (q : ℚ) - (A_const : ℚ) * (q : ℚ) ≤ (Y_good.card : ℚ))
    (hY_good_cover : ∀ y ∈ Y_good, ∃ z ∈ posPartners G q x, z = y ∨ G.Adj z y) :
    ∃ z ∈ posPartners G q x,
      (1 - eps / 4) * (q : ℚ) ≤ ((Y_good.filter fun y => G.Adj z y).card : ℚ) := by
  by_contra hall
  push Not at hall
  have hcov : Y_good ⊆ (posPartners G q x).biUnion fun z =>
      Y_good.filter fun y => z = y ∨ G.Adj z y := by
    intro y hy
    obtain ⟨z, hzP, hzy⟩ := hY_good_cover y hy
    exact Finset.mem_biUnion.mpr ⟨z, hzP, Finset.mem_filter.mpr ⟨hy, hzy⟩⟩
  have hle : (Y_good.card : ℚ) ≤
      ∑ z ∈ posPartners G q x, ((Y_good.filter fun y => z = y ∨ G.Adj z y).card : ℚ) := by
    exact_mod_cast le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hle2 : ∑ z ∈ posPartners G q x, ((Y_good.filter fun y => z = y ∨ G.Adj z y).card : ℚ) ≤
      ((posPartners G q x).card : ℚ) * ((1 - eps / 4) * (q : ℚ) + 1) := by
    calc ∑ z ∈ posPartners G q x, ((Y_good.filter fun y => z = y ∨ G.Adj z y).card : ℚ)
        ≤ ∑ _z ∈ posPartners G q x, ((1 - eps / 4) * (q : ℚ) + 1) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hsub : Y_good.filter (fun y => z = y ∨ G.Adj z y) ⊆
              insert z (Y_good.filter fun y => G.Adj z y) := by
            intro y hy
            rcases (Finset.mem_filter.mp hy).2 with rfl | hadj
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp
                hy).1, hadj⟩)
          have hc : ((Y_good.filter fun y => z = y ∨ G.Adj z y).card : ℚ) ≤
              ((Y_good.filter fun y => G.Adj z y).card : ℚ) + 1 := by
            exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
          linarith [hall z hz]
      _ = ((posPartners G q x).card : ℚ) * ((1 - eps / 4) * (q : ℚ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hPx_q : ((posPartners G q x).card : ℚ) ≤ (k : ℚ) + (C_x : ℚ) := by exact_mod_cast hx_P
  have h14_pos : (0 : ℚ) ≤ (1 - eps / 4) * (q : ℚ) + 1 := by
    have hq_p : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _; nlinarith
  have hle3 : ((posPartners G q x).card : ℚ) * ((1 - eps / 4) * (q : ℚ) + 1) ≤
      ((k : ℚ) + (C_x : ℚ)) * ((1 - eps / 4) * (q : ℚ) + 1) :=
    mul_le_mul_of_nonneg_right hPx_q h14_pos
  have hk_M : (M_eps : ℚ) ≤ (k : ℚ) := by exact_mod_cast hM_le
  have hMeps_bd : 16 * (A_const : ℚ) / eps ≤ (k : ℚ) := by linarith [hM_eps]
  have h_mul_eps : 16 * (A_const : ℚ) ≤ eps * (k : ℚ) := by
    linarith only [(div_le_iff₀ heps_pos).mp hMeps_bd]
  have hCx_q : (C_x : ℚ) ≤ (A_const : ℚ) := by exact_mod_cast hCx_le
  have hk_nn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg _
  have hq_p : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_pos
  have hk_q_p : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk_pos
  have h1 : (k : ℚ) * (q : ℚ) - (A_const : ℚ) * (q : ℚ) ≤
      ((k : ℚ) + (C_x : ℚ)) * ((1 - eps / 4) * (q : ℚ) + 1) := by
    linarith only [hYg_ge, hle, hle2, hle3]
  have hA_q : (A_const : ℚ) * (q : ℚ) ≤ eps / 16 * (k : ℚ) * (q : ℚ) := by
    have := mul_le_mul_of_nonneg_right h_mul_eps hq_p.le
    linarith only [this]
  have hCx_q_bd : (C_x : ℚ) * (q : ℚ) ≤ eps / 16 * (k : ℚ) * (q : ℚ) := by
    have := mul_le_mul_of_nonneg_right hCx_q hq_p.le
    linarith only [this, hA_q]
  have hCx_eps : (C_x : ℚ) ≤ (k : ℚ) := by
    have : eps * (k : ℚ) ≤ (k : ℚ) := mul_le_of_le_one_left hk_nn heps_lt.le
    linarith only [h_mul_eps, hCx_q, this]
  have h_kCx : (k : ℚ) + (C_x : ℚ) ≤ eps / 50 * (k : ℚ) * (q : ℚ) := by
    have := mul_le_mul_of_nonneg_right hq_eps hk_nn
    linarith only [this, hCx_eps]
  have h_eps_kq : 0 < eps * (k : ℚ) * (q : ℚ) := by positivity
  have h_eps_Cq : 0 ≤ eps * (C_x : ℚ) * (q : ℚ) := by positivity
  linarith only [h1, hA_q, hCx_q_bd, h_kCx, h_eps_kq, h_eps_Cq,
    show ((k : ℚ) + (C_x : ℚ)) * ((1 - eps / 4) * (q : ℚ) + 1) =
      (k : ℚ) * (q : ℚ) - eps / 4 * (k : ℚ) * (q : ℚ) + (C_x : ℚ) * (q : ℚ) -
      eps / 4 * (C_x : ℚ) * (q : ℚ) + ((k : ℚ) + (C_x : ℚ)) by ring]

private lemma hno_small_Px_bounded_aux {q k K0 C_high C_hub C_nl C_J B0 C_prop C_x A_const
    M_eps : ℕ}
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj]
    (eps θ : ℚ) (L : Finset (Fin (q ^ 2 + q + 2))) (u : Fin (q ^ 2 + q + 2))
    (hfree : C4Free G) (hmax : ∀ v, G.degree v ≤ q + 2)
    (hgamma : ∀ u v : Fin (q ^ 2 + q + 2), u ≠ v → ¬ G.Adj u v →
      eps * (q : ℚ) ≤ (N4 (addEdge G u v) : ℚ))
    (heps_pos : 0 < eps) (heps_lt : eps < 1) (hq_pos : 0 < q)
    (hL_def1 : ∀ w ∈ L, deficiency G q w = 1)
    (hhub_K0 : ∀ w ∈ lowSet G q \ hubSet G q θ, deficiency G q w ≤ (K0 : ℤ))
    (hnl_nhub : ∀ v, v ∉ hubSet G q θ → (G.neighborFinset v ∩ (lowSet G q \ L)).card ≤ C_nl)
    (hk_eq : (k : ℤ) = deficiency G q u) (hu_low : u ∈ lowSet G q)
    (hM_eps : 16 * (A_const : ℚ) / eps + 100 < (M_eps : ℚ))
    (hM_le : M_eps ≤ k)
    (hA_eq : A_const = C_nl + C_x + C_high + C_J + 20)
    (hq_big_100 : 100 * (K0 + C_high + C_hub + C_nl + C_J + B0 + C_prop + C_x + 100) ≤ q)
    (hq_eps_100 : (100 : ℚ) ≤ eps * (q : ℚ))
    (Y_u : Finset (Fin (q ^ 2 + q + 2)))
    (hYu_sub : Y_u ⊆ (posPartners G q u ∩ regSet G q) \ JStarOf G q L)
    (hYu_card : k * q - 4 * q - C_high - C_J ≤ Y_u.card) :
    ∀ x ∈ G.neighborFinset u \ hubSet G q θ,
      x ∈ regSet G q ∪ lowSet G q → (posPartners G q x).card ≤ k + C_x → False := by
  intro x hx hxRS hx_P
  have hxu : G.Adj u x := adj_of_mem_nf (Finset.mem_sdiff.mp hx).1
  have hx_nhub : x ∉ hubSet G q θ := (Finset.mem_sdiff.mp hx).2
  have hfx_le : deficiency G q x ≤ (K0 : ℤ) := by
    rcases Finset.mem_union.mp hxRS with hxR | hxS
    · rw [mem_regSet.mp hxR]; omega
    · exact hhub_K0 x (mem_sdiff.mpr ⟨hxS, hx_nhub⟩)
  have hfx_nonneg : 0 ≤ deficiency G q x := by
    rcases Finset.mem_union.mp hxRS with hxR | hxS
    · rw [mem_regSet.mp hxR]
    · exact (mem_lowSet.mp hxS).le
  have hYu_prop : ∀ y ∈ Y_u, y ∈ posPartners G q u ∧ y ∈ regSet G q ∧ y ∉ JStarOf G q L ∧
      y ≠ u ∧ ¬ G.Adj u y ∧ codeg G u y = 0 ∧ ¬ G.Adj x y := by
    intro y hy
    have hy' := Finset.mem_sdiff.mp (hYu_sub hy)
    have hyP := (Finset.mem_inter.mp hy'.1).1
    have hyR := (Finset.mem_inter.mp hy'.1).2
    have hprop := posPartners_low_nonhigh hu_low hyP (fun hH => by
      have h1 := mem_regSet.mp hyR; have h2 := mem_highSet.mp hH; omega)
    have hxnadj_y : ¬ G.Adj x y := fun hxy => by
      have hmem : x ∈ G.neighborFinset u ∩ G.neighborFinset y :=
        mem_inter.mpr ⟨mem_nf_of_adj hxu, mem_nf_of_adj hxy.symm⟩
      have hpos : 0 < codeg G u y := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    exact ⟨hyP, hyR, hy'.2, hprop.1, hprop.2.1, hprop.2.2, hxnadj_y⟩
  let Y_bad := (G.neighborFinset x ∩ (lowSet G q \ L)).biUnion fun w => G.neighborFinset w
  have hY_bad_card : Y_bad.card ≤ C_nl * (q + 2) := by
    calc Y_bad.card
        ≤ ∑ w ∈ G.neighborFinset x ∩ (lowSet G q \ L), (G.neighborFinset w).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ G.neighborFinset x ∩ (lowSet G q \ L), (q + 2) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [card_neighborFinset_eq_degree]
          exact hmax w
      _ = (G.neighborFinset x ∩ (lowSet G q \ L)).card * (q + 2) := by simp
      _ ≤ C_nl * (q + 2) := Nat.mul_le_mul_right _ (hnl_nhub x hx_nhub)
  let Y_good := Y_u \ Y_bad
  have hY_good_card : k * q - (C_nl + 5) * q - C_nl * 2 - C_high - C_J ≤ Y_good.card := by
    have hdiff_eq : Y_good.card + (Y_u ∩ Y_bad).card = Y_u.card :=
      Finset.card_sdiff_add_card_inter Y_u Y_bad
    have hinter : (Y_u ∩ Y_bad).card ≤ C_nl * (q + 2) :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) hY_bad_card
    have hmul_nl : C_nl * (q + 2) = C_nl * q + 2 * C_nl := by ring
    have hinter' : (Y_u ∩ Y_bad).card ≤ C_nl * q + 2 * C_nl := by
      simpa [hmul_nl] using hinter
    have h1 : (k * q - 4 * q - C_high - C_J) - (C_nl * q + 2 * C_nl) ≤
        Y_u.card - (Y_u ∩ Y_bad).card :=
      le_trans (Nat.sub_le_sub_right hYu_card _) (Nat.sub_le_sub_left hinter' _)
    have h2 : Y_u.card - (Y_u ∩ Y_bad).card = Y_good.card := by omega
    rw [h2] at h1
    have h3 : (k * q - 4 * q - C_high - C_J) - (C_nl * q + 2 * C_nl) =
        k * q - (4 * q + C_high + C_J + C_nl * q + 2 * C_nl) := by
      simp only [Nat.sub_sub, add_assoc]
    have h4 : k * q - (C_nl + 5) * q - C_nl * 2 - C_high - C_J =
        k * q - ((C_nl + 5) * q + C_nl * 2 + C_high + C_J) := by
      simp only [Nat.sub_sub, add_assoc]
    have h5 : 4 * q + C_high + C_J + C_nl * q + 2 * C_nl ≤
        (C_nl + 5) * q + C_nl * 2 + C_high + C_J := by
      have : (C_nl + 5) * q = C_nl * q + 5 * q := by ring
      nlinarith only [this, Nat.zero_le q]
    rw [h3] at h1
    rw [h4]
    exact le_trans (Nat.sub_le_sub_left h5 (k * q)) h1
  have hY_good_cover : ∀ y ∈ Y_good, ∃ z ∈ posPartners G q x, z = y ∨ G.Adj z y := by
    intro y hy
    have hy' := Finset.mem_sdiff.mp hy
    have hyP := hYu_prop y hy'.1
    have hy_nbad : y ∉ Y_bad := hy'.2
    have hBZ : 1 ≤ (BMat G q * ZMat G q) x y := by
      rw [Matrix.mul_apply]
      have hu_term : 1 ≤ BMat G q x u * ZMat G q u y := by
        have hxu_ne : x ≠ u := G.ne_of_adj hxu.symm
        have hBxu : BMat G q x u = 1 := by simp [BMat, hxu_ne, hxu.symm]
        have hZuy : 1 ≤ ZMat G q u y := by
          obtain ⟨z, hz⟩ := ZMat_is_int G q u y
          have hpos : 0 < ZMat G q u y := (Finset.mem_filter.mp hyP.1).2
          rw [hz] at hpos ⊢
          have h0z : (0 : ℤ) < z := by exact_mod_cast hpos
          exact_mod_cast (by omega : (1 : ℤ) ≤ z)
        rw [hBxu, one_mul]; exact hZuy
      have hother : ∀ w : Fin (q ^ 2 + q + 2), w ≠ u → 0 ≤ BMat G q x w * ZMat G q w y := by
        intro w hwu
        by_cases hwx : w = x
        · subst hwx
          have hBxx : BMat G q w w = (deficiency G q w : ℚ) := by simp [BMat]
          rw [hBxx]
          by_cases hwy2 : w = y
          · subst hwy2; rw [mem_regSet.mp hyP.2.1]; simp
          · rw [ZMat_offDiag G q hwy2, ite_eq_right hyP.2.2.2.2.2.2]
            have hcod : (codeg G w y : ℚ) ≤ 1 := by exact_mod_cast hfree w y hwy2
            have hfw_q : 0 ≤ (deficiency G q w : ℚ) := by exact_mod_cast hfx_nonneg
            exact mul_nonneg hfw_q (by linarith)
        · have hBxw : BMat G q x w = if G.Adj x w then 1 else 0 := by
            simp [BMat, Ne.symm hwx]
          rw [hBxw]
          split_ifs with hadj
          · rw [one_mul]
            by_cases hwy : w = y
            · subst hwy; rw [ZMat_diag G q w, mem_regSet.mp hyP.2.1]; norm_num
            · rw [ZMat_offDiag G q hwy]
              by_cases hwy_adj : G.Adj w y
              · rw [ite_eq_left hwy_adj]
                have hcod : (codeg G w y : ℚ) ≤ 1 := by exact_mod_cast hfree w y hwy
                by_cases hw_high : w ∈ highSet G q
                · have hfw : (deficiency G q w : ℚ) ≤ -1 := by
                    exact_mod_cast (by have := mem_highSet.mp hw_high; omega :
                      deficiency G q w ≤ -1)
                  simp only [mem_regSet.mp hyP.2.1, Int.cast_zero] at *; linarith
                · by_cases hw_reg : w ∈ regSet G q
                  · simp only [mem_regSet.mp hw_reg, mem_regSet.mp hyP.2.1, Int.cast_zero]
                    linarith
                  · have hw_low : w ∈ lowSet G q := by
                      rw [mem_highSet, not_lt] at hw_high
                      rw [mem_regSet] at hw_reg
                      rw [mem_lowSet]; omega
                    by_cases hwL : w ∈ L
                    · have hcod0 : codeg G w y = 0 := by
                        by_contra hne0
                        obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
                        rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
                        have hmemJ : y ∈ JStarOf G q L := by
                          simp only [JStarOf, Finset.mem_filter]
                          exact ⟨hyP.2.1, w, hwL, hwy_adj.symm, z, hz.2, hz.1⟩
                        exact hyP.2.2.1 hmemJ
                      rw [hcod0, hL_def1 w hwL, mem_regSet.mp hyP.2.1]; norm_num
                    · exfalso
                      exact hy_nbad (Finset.mem_biUnion.mpr
                        ⟨w, mem_inter.mpr ⟨mem_nf_of_adj hadj, mem_sdiff.mpr ⟨hw_low,
                          hwL⟩⟩,
                          mem_nf_of_adj hwy_adj⟩)
              · rw [ite_eq_right hwy_adj]
                have : (codeg G w y : ℚ) ≤ 1 := by exact_mod_cast hfree w y hwy
                linarith
          · simp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hrest : 0 ≤ ∑ w ∈ Finset.univ.erase u, BMat G q x w * ZMat G q w y :=
        Finset.sum_nonneg fun w hw => hother w (Finset.mem_erase.mp hw).1
      linarith
    rw [BMat_mul_ZMat_comm, Matrix.mul_apply] at hBZ
    by_contra hnone
    push Not at hnone
    have hle0 : ∑ z : Fin (q ^ 2 + q + 2), ZMat G q x z * BMat G q z y ≤ 0 := by
      refine Finset.sum_nonpos fun z _ => ?_
      have hBzy_nonneg : 0 ≤ BMat G q z y := by
        simp only [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
        have hfy0 : (deficiency G q y : ℚ) = 0 := by simp [mem_regSet.mp hyP.2.1]
        by_cases hzy : z = y
        · subst hzy; split_ifs <;> linarith only [hfy0]
        · simp [hzy]; split_ifs <;> norm_num
      by_cases hzP : z ∈ posPartners G q x
      · have hnot := hnone z hzP
        have hB0 : BMat G q z y = 0 := by simp [BMat, hnot.1, hnot.2]
        rw [hB0, mul_zero]
      · have hz_le : ZMat G q x z ≤ 0 := by
          simp only [posPartners, mem_filter, mem_univ, true_and, not_lt] at hzP
          exact hzP
        exact mul_nonpos_of_nonpos_of_nonneg hz_le hBzy_nonneg
    linarith only [hBZ, hle0]
  have hYg_ge : (k : ℚ) * (q : ℚ) - (A_const : ℚ) * (q : ℚ) ≤ (Y_good.card : ℚ) := by
    refine hYg_ge_aux hY_good_card
      (le_trans (h2_aux K0 C_high C_hub C_nl C_J B0 C_prop C_x) hq_big_100) ?_
    rw [hA_eq]; omega
  have hk_pos : 0 < k := by
    have hM_gt : (100 : ℚ) < (M_eps : ℚ) := by
      have : 0 ≤ 16 * (A_const : ℚ) / eps := by positivity
      linarith only [hM_eps, this]
    have hM_nat : 100 < M_eps := by exact_mod_cast hM_gt
    omega
  have hz_ex : ∃ z ∈ posPartners G q x,
      (1 - eps / 4) * (q : ℚ) ≤ ((Y_good.filter fun y => G.Adj z y).card : ℚ) := by
    refine hz_ex_bounded_aux G q k C_x A_const M_eps eps x Y_good
      heps_pos heps_lt hq_pos hk_pos (by linarith only [hM_eps]) hM_le
      (by rw [hA_eq]; omega) ?_ hq_eps_100 hx_P hYg_ge hY_good_cover
    have hle_Cx : 100 * C_x + 100 ≤
        100 * (K0 + C_high + C_hub + C_nl + C_J + B0 + C_prop + C_x + 100) := by omega
    exact le_trans hle_Cx hq_big_100
  obtain ⟨z, hz_xP, hz_Y⟩ := hz_ex
  have hz_ne_u : z ≠ u := by
    intro hzu; subst hzu
    have hxz : x ≠ z := G.ne_of_adj hxu.symm
    have hZ_pos : 0 < ZMat G q x z := (Finset.mem_filter.mp hz_xP).2
    rw [ZMat_offDiag G q hxz, ite_eq_left hxu.symm] at hZ_pos
    have hk2 : (2 : ℚ) ≤ (deficiency G q z : ℚ) := by
      have hM100 : (100 : ℚ) < (M_eps : ℚ) := by
        have hnonneg : (0 : ℚ) ≤ 16 * (A_const : ℚ) / eps := by positivity
        linarith only [hM_eps, hnonneg]
      have h100 : 100 ≤ M_eps := by exact_mod_cast hM100.le
      have : 2 ≤ k := le_trans (by decide : 2 ≤ 100) (le_trans h100 hM_le)
      rw [← hk_eq]; exact_mod_cast this
    have hfx_q : 0 ≤ (deficiency G q x : ℚ) := by exact_mod_cast hfx_nonneg
    linarith only [hZ_pos, hk2, hfx_q]
  have hunadj_z : ¬ G.Adj u z := by
    intro hadj
    have hsub : Y_good.filter (fun y => G.Adj z y) ⊆ G.neighborFinset u ∩ G.neighborFinset z := by
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      exfalso
      have hmem : z ∈ G.neighborFinset u ∩ G.neighborFinset y :=
        mem_inter.mpr ⟨mem_nf_of_adj hadj, mem_nf_of_adj hy'.2.symm⟩
      have hpos : 0 < codeg G u y := Finset.card_pos.mpr ⟨z, hmem⟩
      have hcod0 := (hYu_prop y (Finset.sdiff_subset hy'.1)).2.2.2.2.2.1
      omega
    have hcard_0 : (Y_good.filter fun y => G.Adj z y).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun y hy => by
        have := hsub hy; exact absurd this (by
          have hy' := Finset.mem_filter.mp hy
          have hmem : z ∈ G.neighborFinset u ∩ G.neighborFinset y :=
            mem_inter.mpr ⟨mem_nf_of_adj hadj, mem_nf_of_adj hy'.2.symm⟩
          have hpos : 0 < codeg G u y := Finset.card_pos.mpr ⟨z, hmem⟩
          have hcod0 := (hYu_prop y (Finset.sdiff_subset hy'.1)).2.2.2.2.2.1
          omega))
    rw [hcard_0] at hz_Y
    have hq_p : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_pos
    nlinarith only [hz_Y, heps_lt, hq_p]
  have hN4_le : (N4 (addEdge G u z) : ℚ) ≤ (eps / 4) * (q : ℚ) + 2 := by
    have hpaths := N4_addEdge_le_paths3 G hfree hz_ne_u.symm hunadj_z
    let P := (G.neighborFinset u ×ˢ G.neighborFinset z).filter fun p => G.Adj p.1 p.2
    let S_a := G.neighborFinset z \ (Y_good.filter fun y => G.Adj z y)
    have hsub_P : P ⊆ S_a.biUnion fun a =>
        ((G.neighborFinset u).filter fun b => G.Adj b a).map
          ⟨fun b => (b, a), fun b1 b2 h => (Prod.ext_iff.mp h).1⟩ := by
      rintro ⟨b, a⟩ hp
      have hp' := Finset.mem_filter.mp hp
      have hba := Finset.mem_product.mp hp'.1
      have hbadj : G.Adj b a := hp'.2
      have ha_nY : a ∉ Y_good.filter (fun y => G.Adj z y) := fun haY => by
        have ha_cod0 := (hYu_prop a (Finset.sdiff_subset (Finset.mem_filter.mp haY).1)).2.2.2.2.2.1
        have hmem : b ∈ G.neighborFinset u ∩ G.neighborFinset a :=
          mem_inter.mpr ⟨hba.1, mem_nf_of_adj hbadj.symm⟩
        have hpos : 0 < codeg G u a := Finset.card_pos.mpr ⟨b, hmem⟩
        omega
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_sdiff.mpr ⟨hba.2, ha_nY⟩,
        Finset.mem_map.mpr ⟨b, Finset.mem_filter.mpr ⟨hba.1, hbadj⟩, rfl⟩⟩
    have hP_le : P.card ≤ S_a.card := by
      calc P.card
          ≤ (S_a.biUnion fun a => ((G.neighborFinset u).filter fun b => G.Adj b a).map
              ⟨fun b => (b, a), fun b1 b2 h => (Prod.ext_iff.mp h).1⟩).card :=
            Finset.card_le_card hsub_P
        _ ≤ ∑ a ∈ S_a, (((G.neighborFinset u).filter fun b => G.Adj b a).map
              ⟨fun b => (b, a), fun b1 b2 h => (Prod.ext_iff.mp h).1⟩).card :=
            Finset.card_biUnion_le
        _ = ∑ a ∈ S_a, ((G.neighborFinset u).filter fun b => G.Adj b a).card := by
            refine Finset.sum_congr rfl fun a _ => Finset.card_map _
        _ ≤ ∑ _a ∈ S_a, 1 := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha_z := (Finset.mem_sdiff.mp ha).1
            have hua : u ≠ a := fun h => hunadj_z (h ▸ (adj_of_mem_nf ha_z).symm)
            have heq : (G.neighborFinset u).filter (fun b => G.Adj b a) =
                G.neighborFinset u ∩ G.neighborFinset a := by
              ext b; simp only [Finset.mem_filter, mem_inter, mem_neighborFinset]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
            rw [heq]
            exact hfree u a hua
        _ = S_a.card := by simp
    have hSa_q : (S_a.card : ℚ) ≤ (eps / 4) * (q : ℚ) + 2 := by
      have hsub_z : Y_good.filter (fun y => G.Adj z y) ⊆ G.neighborFinset z := fun y hy =>
        mem_nf_of_adj (Finset.mem_filter.mp hy).2
      have hsdiff := Finset.card_sdiff_of_subset hsub_z
      have hdeg_z : (G.neighborFinset z).card ≤ q + 2 := by
        rw [card_neighborFinset_eq_degree]; exact hmax z
      have hSa_nat : S_a.card = (G.neighborFinset z).card -
        (Y_good.filter fun y => G.Adj z y).card := hsdiff
      have h1 : (S_a.card : ℚ) ≤ (q : ℚ) + 2 - ((Y_good.filter fun y => G.Adj z y).card : ℚ) := by
        have : (Y_good.filter fun y => G.Adj z y).card ≤ (G.neighborFinset z).card :=
          Finset.card_le_card hsub_z
        have h2 : (S_a.card : ℚ) + ((Y_good.filter fun y => G.Adj z y).card : ℚ) =
            ((G.neighborFinset z).card : ℚ) := by exact_mod_cast (by omega : S_a.card +
              (Y_good.filter fun y => G.Adj z y).card = (G.neighborFinset z).card)
        have h3 : ((G.neighborFinset z).card : ℚ) ≤ (q : ℚ) + 2 := by exact_mod_cast hdeg_z
        linarith only [h2, h3]
      linarith only [h1, hz_Y]
    have hN4_q : (N4 (addEdge G u z) : ℚ) ≤ (S_a.card : ℚ) := by
      exact_mod_cast le_trans hpaths hP_le
    linarith only [hN4_q, hSa_q]
  have hgam := hgamma u z hz_ne_u.symm hunadj_z
  linarith only [hN4_le, hgam, hq_eps_100]

private lemma hx_P_ge_bounded_aux {q k K0 C_high C_hub C_nl C_J B0 C_prop C_x C_lower : ℕ}
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj]
    (θ : ℚ) (u x : Fin (q ^ 2 + q + 2))
    (hfree : C4Free G) (hmax : ∀ v, G.degree v ≤ q + 2)
    (hcard : Fintype.card (Fin (q ^ 2 + q + 2)) = q ^ 2 + q + 2)
    (hhigh : (highSet G q).card ≤ C_high) (hFpos : Fpos G q ≤ 2 * q + C_high)
    (hx_Nu : x ∈ G.neighborFinset u) (hx_low : x ∈ lowSet G q) (hx_nhub : x ∉ hubSet G q θ)
    (hx_low_deg : (G.neighborFinset x ∩ lowSet G q).card ≤ 11)
    (hx_cf_ge : (k : ℤ) - (C_high : ℤ) ≤ cf G q x)
    (hx_cfPos_le : cfPos G q x ≤ k + 10 * K0)
    (hk_eq : (k : ℤ) = deficiency G q u)
    (hC_lower_eq : C_lower = 10 * K0 + 2 * C_high + 20)
    (hC_x_ge : C_x ≥ 1 + C_J + C_high + 16 + 3 * C_high + (K0 + 1) * 100)
    (hq_big_100 : 100 * (K0 + C_high + C_hub + C_nl + C_J + B0 + C_prop + C_x + 100) ≤ q)
    (hno_small_Px : ∀ y ∈ G.neighborFinset u \ hubSet G q θ,
      y ∈ regSet G q ∪ lowSet G q → (posPartners G q y).card ≤ k + C_x → False) :
    k + q - C_lower ≤ (posPartners G q x).card := by
  have hPl := (posPartners_low_card_bounds hfree q hmax hcard hx_low).1
  by_cases hfx1 : deficiency G q x = 1
  · by_cases hu_lt : 2 * triRegDeg G q x < q
    · exfalso
      have hdR_ge : q - K0 - 11 - C_high ≤ (G.neighborFinset x ∩ regSet G q).card := by
        have hdeg_eq : G.degree x =
            (G.neighborFinset x ∩ regSet G q).card +
            (G.neighborFinset x ∩ lowSet G q).card +
            (G.neighborFinset x ∩ highSet G q).card := by
          rw [← card_neighborFinset_eq_degree]
          have h1 : G.neighborFinset x =
              (G.neighborFinset x ∩ regSet G q) ∪
              ((G.neighborFinset x ∩ lowSet G q) ∪ (G.neighborFinset x ∩ highSet G q)) := by
            ext w; simp only [mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet]
            by_cases hw : w ∈ G.neighborFinset x
            · simp only [hw, true_and, true_iff]; omega
            · simp only [hw, false_and, or_self]
          have hd1 : Disjoint (G.neighborFinset x ∩ regSet G q)
              ((G.neighborFinset x ∩ lowSet G q) ∪ (G.neighborFinset x ∩ highSet G q)) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            simp only [mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet] at h1 h2; omega
          have hd2 : Disjoint (G.neighborFinset x ∩ lowSet G q)
              (G.neighborFinset x ∩ highSet G q) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            simp only [mem_inter, mem_lowSet, mem_highSet] at h1 h2; omega
          conv_lhs => rw [h1]
          rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]; ring
        have hhigh_N : (G.neighborFinset x ∩ highSet G q).card ≤ C_high :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
        have hdeg_x : G.degree x = q := by unfold deficiency at hfx1; omega
        omega
      have hdich := triRegDeg_dichotomy hfree q hcard C_high hFpos hx_low 1 (by omega)
      have hgap : q / 4 ≤ (G.neighborFinset x ∩ regSet G q).card - triRegDeg G q x - 1 := by omega
      have hmul : triRegDeg G q x * (q / 4) ≤ 3 * q + C_high + 1 := by
        have := le_trans (Nat.mul_le_mul_left _ hgap) hdich
        omega
      have hk_le_q : k ≤ q + 1 := by unfold deficiency at hk_eq; omega
      have hq4_pos : 0 < q / 4 := by omega
      have hmul2 : triRegDeg G q x * (q / 4) ≤ (17 + C_high) * (q / 4) := by
        have : 3 * q + 1 ≤ 17 * (q / 4) := by omega
        have hC_mul : C_high ≤ C_high * (q / 4) := Nat.le_mul_of_pos_right C_high hq4_pos
        nlinarith only [hmul, this, hC_mul]
      have htri_reg_le : triRegDeg G q x ≤ 17 + C_high := Nat.le_of_mul_le_mul_right hmul2 hq4_pos
      have htri2 := (two_mul_triCount_between_triRegDeg hfree (q := q) (l := x)).2
      have hhigh_N : (G.neighborFinset x ∩ highSet G q).card ≤ C_high :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
      have hPl_hi := (posPartners_low_card_bounds hfree q hmax hcard hx_low).2
      rw [hfx1] at hPl_hi
      have hcf_le : cf G q x ≤ (cfPos G q x : ℤ) := cf_le_cfPos G q x
      have hPx_le : (posPartners G q x).card ≤ k + C_x := by
        have : (C_high : ℤ) ≥ 0 := Nat.cast_nonneg _
        omega
      exact hno_small_Px x (mem_sdiff.mpr ⟨mem_nf_of_adj (adj_of_mem_nf hx_Nu), hx_nhub⟩)
        (Finset.mem_union_right _ hx_low) hPx_le
    · push Not at hu_lt
      have hdR_ge : q - 11 - C_high ≤ (G.neighborFinset x ∩ regSet G q).card := by
        have hdeg_eq : G.degree x =
            (G.neighborFinset x ∩ regSet G q).card +
            (G.neighborFinset x ∩ lowSet G q).card +
            (G.neighborFinset x ∩ highSet G q).card := by
          rw [← card_neighborFinset_eq_degree]
          have h1 : G.neighborFinset x =
              (G.neighborFinset x ∩ regSet G q) ∪
              ((G.neighborFinset x ∩ lowSet G q) ∪ (G.neighborFinset x ∩ highSet G q)) := by
            ext w; simp only [mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet]
            by_cases hw : w ∈ G.neighborFinset x
            · simp only [hw, true_and, true_iff]; omega
            · simp only [hw, false_and, or_self]
          have hd1 : Disjoint (G.neighborFinset x ∩ regSet G q)
              ((G.neighborFinset x ∩ lowSet G q) ∪ (G.neighborFinset x ∩ highSet G q)) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            simp only [mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet] at h1 h2; omega
          have hd2 : Disjoint (G.neighborFinset x ∩ lowSet G q)
              (G.neighborFinset x ∩ highSet G q) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            simp only [mem_inter, mem_lowSet, mem_highSet] at h1 h2; omega
          conv_lhs => rw [h1]
          rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]; ring
        have hhigh_N : (G.neighborFinset x ∩ highSet G q).card ≤ C_high :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
        have hdeg_x : G.degree x = q := by unfold deficiency at hfx1; omega
        omega
      have hdich := triRegDeg_dichotomy hfree q hcard C_high hFpos hx_low 1 (by omega)
      have hgap_le : (G.neighborFinset x ∩ regSet G q).card - triRegDeg G q x - 1 ≤ 8 := by
        by_contra hgt
        have h9 : 9 ≤ (G.neighborFinset x ∩ regSet G q).card - triRegDeg G q x - 1 := by omega
        have hmul : (q / 2) * 9 ≤ triRegDeg G q x * ((G.neighborFinset x ∩ regSet G q).card -
          triRegDeg G q x - 1) :=
          Nat.mul_le_mul (by omega) h9
        have hk_le_q : k ≤ q + 1 := by unfold deficiency at hk_eq; omega
        have hle2 := le_trans hmul (le_trans hdich (by omega : 1 * (q + 1) + 2 * q +
          C_high ≤ 3 * q + 10 * K0 + C_high + 1))
        omega
      have htri_reg_ge : q - 20 - C_high ≤ triRegDeg G q x := by omega
      have htri1 := (two_mul_triCount_between_triRegDeg hfree (q := q) (l := x)).1
      rw [hfx1] at hPl
      omega
  · have hfx2 : (2 : ℤ) ≤ deficiency G q x := by
      have := mem_lowSet.mp hx_low
      omega
    have h1 : (q : ℤ) ≤ (deficiency G q x - 1) * (q : ℤ) := by
      have : (1 : ℤ) ≤ deficiency G q x - 1 := by omega
      nlinarith only [this, Nat.zero_le q]
    omega

private lemma hq_big_to_prop_aux {K0 C_high C_hub C_nl C_J B0 C_prop C_x q : ℕ}
    (h : 100 * (K0 + C_high + C_hub + C_nl + C_J + B0 + C_prop + C_x + 100) ≤ q) :
    K0 + C_high + 5 * C_nl + C_J + 2 * C_hub + 20 ≤ q := by omega

private lemma hq_big_to_hub_high_aux {K0 C_high C_hub C_nl C_J B0 C_prop C_x q : ℕ}
    (h : 100 * (K0 + C_high + C_hub + C_nl + C_J + B0 + C_prop + C_x + 100) ≤ q) :
    100 * (C_hub + C_high + 10) ≤ q := by omega

private lemma hx_P_le_bounded_aux {q K0 C_high C_hub C_nl C_J B0 C_prop : ℕ}
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj]
    (hfree : C4Free G) (hcard : Fintype.card (Fin (q ^ 2 + q + 2)) = q ^ 2 + q + 2)
    (eps : ℚ) (heps_pos : 0 < eps)
    (hgamma : ∀ u v : Fin (q ^ 2 + q + 2),
      u ≠ v → ¬ G.Adj u v → eps * (q : ℚ) ≤ (N4 (addEdge G u v) : ℚ))
    (L : Finset (Fin (q ^ 2 + q + 2))) (hL_def1 : ∀ l ∈ L, deficiency G q l = 1)
    (hL_indep : G.IsIndepSet (L : Set (Fin (q ^ 2 + q + 2))))
    (θ : ℚ) (hhub_card : (hubSet G q θ).card ≤ C_hub)
    (hhigh : (highSet G q).card ≤ C_high) (hJ_le : (JStarOf G q L).card ≤ C_J)
    (hnl_RL : ∀ y ∈ regSet G q ∪ L, (G.neighborFinset y ∩ (lowSet G q \ L)).card ≤ C_nl)
    (hB0_pos : 1 ≤ B0)
    (hreg_B0 : ∀ x ∈ regSet G q ∪ L,
      Disjoint (G.neighborFinset x) (JStarOf G q L ∪ hubSet G q θ) → (posPartners G q x).card ≤ B0)
    (hC_prop_eq : C_prop = C_J + 2 * B0 * (4 * B0 + 3) + 1)
    (u x : Fin (q ^ 2 + q + 2))
    (hx_Nu : x ∈ G.neighborFinset u) (hx_low : x ∈ lowSet G q)
    (hx_def_le : deficiency G q x ≤ (K0 : ℤ)) (hx_nhub : x ∉ hubSet G q θ)
    (hx_low_deg : (G.neighborFinset x ∩ lowSet G q).card ≤ 11) (h11_Cnl : 11 ≤ C_nl)
    (hq_big : K0 + C_high + 5 * C_nl + C_J + 2 * C_hub + 20 ≤ q)
    (hq_eps : ((K0 + C_high + 3 * C_nl + C_J + 2 * C_hub + 1 : ℕ) : ℚ) < eps * (q : ℚ)) :
    (posPartners G q x).card ≤
      C_prop + C_high + 11 + ((lowSet G q).card - (G.neighborFinset u ∩ lowSet G q).card) := by
  have hprop := propagation hfree q hcard eps heps_pos hgamma K0 L hL_def1 hL_indep
    (hubSet G q θ) C_hub hhub_card C_high hhigh C_J hJ_le C_nl hnl_RL B0 hB0_pos
    hreg_B0 hx_low hx_def_le hx_nhub
    (le_trans (Finset.card_le_card
      (Finset.inter_subset_inter Finset.Subset.rfl Finset.sdiff_subset))
      (le_trans hx_low_deg h11_Cnl))
    hq_big hq_eps
  have hsplit : posPartners G q x ⊆
      (posPartners G q x ∩ (regSet G q ∪ L)) ∪
      (posPartners G q x ∩ highSet G q) ∪
      (G.neighborFinset x ∩ lowSet G q) ∪
      (lowSet G q \ (G.neighborFinset u ∩ lowSet G q)) := by
    intro w hw
    by_cases hw1 : w ∈ regSet G q ∪ L
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (mem_inter.mpr ⟨hw, hw1⟩)))
    · by_cases hw2 : w ∈ highSet G q
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_inter.mpr ⟨hw, hw2⟩)))
      · have hw_low : w ∈ lowSet G q := by
          have hwR : w ∉ regSet G q := fun h => hw1 (Finset.mem_union_left _ h)
          rw [mem_regSet] at hwR; rw [mem_highSet, not_lt] at hw2; rw [mem_lowSet]; omega
        by_cases hw3 : w ∈ G.neighborFinset x ∩ lowSet G q
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hw3)
        · refine Finset.mem_union_right _ (mem_sdiff.mpr ⟨hw_low, fun hwu => ?_⟩)
          have hwx : w ≠ x := fun h => by
            subst h; exact absurd hw (not_mem_posPartners_self q w)
          have hxnadj : ¬ G.Adj x w := fun hadj =>
            hw3 (mem_inter.mpr ⟨mem_nf_of_adj hadj, hw_low⟩)
          have hZ_pos : 0 < ZMat G q x w := (Finset.mem_filter.mp hw).2
          rw [ZMat_offDiag G q hwx.symm, ite_eq_right hxnadj] at hZ_pos
          have hcod_pos : 1 ≤ codeg G x w := Finset.card_pos.mpr
            ⟨u, mem_inter.mpr ⟨mem_nf_of_adj (adj_of_mem_nf hx_Nu).symm,
              mem_nf_of_adj (adj_of_mem_nf (mem_inter.mp hwu).1).symm⟩⟩
          have : (1 : ℚ) ≤ (codeg G x w : ℚ) := by exact_mod_cast hcod_pos
          linarith only [hZ_pos, this]
  have hu1 := Finset.card_union_le
    ((posPartners G q x ∩ (regSet G q ∪ L)) ∪ (posPartners G q x ∩ highSet G q) ∪
      (G.neighborFinset x ∩ lowSet G q))
    (lowSet G q \ (G.neighborFinset u ∩ lowSet G q))
  have hu2 := Finset.card_union_le
    ((posPartners G q x ∩ (regSet G q ∪ L)) ∪ (posPartners G q x ∩ highSet G q))
    (G.neighborFinset x ∩ lowSet G q)
  have hu3 := Finset.card_union_le
    (posPartners G q x ∩ (regSet G q ∪ L)) (posPartners G q x ∩ highSet G q)
  have hhigh_P : (posPartners G q x ∩ highSet G q).card ≤ C_high :=
    le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
  have hsdiff := Finset.card_sdiff_of_subset
    (Finset.inter_subset_right (s₁ := G.neighborFinset u) (s₂ := lowSet G q))
  have hsub := Finset.card_le_card hsplit
  omega

private lemma hFpos_ge_bounded_aux {q k : ℕ}
    (G : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel G.Adj]
    (u : Fin (q ^ 2 + q + 2)) (hu_low : u ∈ lowSet G q)
    (hk_eq : (k : ℤ) = deficiency G q u) :
    (lowSet G q).card - 1 + k ≤ Fpos G q := by
  unfold Fpos
  have hk_toNat : (deficiency G q u).toNat = k := by omega
  have hsub : lowSet G q ⊆ Finset.univ := Finset.subset_univ _
  calc (lowSet G q).card - 1 + k
      = ((lowSet G q).erase u).card + (deficiency G q u).toNat := by
        rw [Finset.card_erase_of_mem hu_low, hk_toNat]
    _ ≤ ∑ v ∈ (lowSet G q).erase u, (deficiency G q v).toNat + (deficiency G q u).toNat := by
        have : ((lowSet G q).erase u).card ≤ ∑ v ∈ (lowSet G q).erase u,
          (deficiency G q v).toNat := by
          calc ((lowSet G q).erase u).card
              = ∑ _v ∈ (lowSet G q).erase u, 1 := by simp
            _ ≤ ∑ v ∈ (lowSet G q).erase u, (deficiency G q v).toNat := by
                refine Finset.sum_le_sum fun v hv => ?_
                have := mem_lowSet.mp (Finset.mem_erase.mp hv).2
                omega
        exact Nat.add_le_add_right this _
    _ = ∑ v ∈ lowSet G q, (deficiency G q v).toNat := by
        rw [add_comm, Finset.add_sum_erase (lowSet G q) (fun v => (deficiency G q v).toNat) hu_low]
    _ ≤ ∑ v : Fin (q ^ 2 + q + 2), (deficiency G q v).toNat :=
        Finset.sum_le_sum_of_subset hsub

private lemma bounded_max_contradiction_aux
    {q k C_high C_hub C_lower C_prop low_card nu_low_card fpos px_card : ℕ}
    (h1 : q + 1 - k - C_hub - C_high ≤ nu_low_card)
    (h2 : nu_low_card ≤ low_card)
    (h3 : 1 ≤ low_card)
    (h4 : low_card - 1 + k ≤ fpos)
    (h5 : fpos ≤ 2 * q + C_high)
    (h6 : k + q - C_lower ≤ px_card)
    (h7 : px_card ≤ C_prop + C_high + 11 + (low_card - nu_low_card))
    (h8 : C_lower + C_prop + 3 * C_high + C_hub + 100 ≤ k) : False := by omega

/-- Lemma 6.1: The maximum positive deficiency `K` remains bounded along `S`. -/
lemma bounded_max_deficiency (S : AssumedSeq)
    (hmax_deg : ∀ i v, (S.G i).degree v ≤ S.q i + 2)
    (C_high : ℕ)
    (hhigh_card : ∀ i, (highSet (S.G i) (S.q i)).card ≤ C_high)
    (hFpos_le : ∀ i, Fpos (S.G i) (S.q i) ≤ 2 * S.q i + C_high)
    (hmin_deg : ∀ δ : ℚ, 0 < δ → ∃ I0 : ℕ, ∀ i, I0 ≤ i → ∀ v,
      (1 / 2 - δ) * (S.q i : ℚ) ≤ ((S.G i).degree v : ℚ)) :
    ∃ K_max : ℕ, ∃ I0 : ℕ, ∀ i, I0 ≤ i → ∀ v,
      deficiency (S.G i) (S.q i) v ≤ (K_max : ℤ) := by
  by_contra h_unbd
  push Not at h_unbd
  obtain ⟨K0, θ0, I0_hub, hK0_pos, hθ0_pos, hhub_thresh⟩ :=
    exists_hub_threshold S hmax_deg C_high hhigh_card hFpos_le hmin_deg
  obtain ⟨b0, hb0_pos, θ_star, hθ_star_pos, Q0, hQ0_pos, hloc⟩ :=
    bounded_local_deficiency K0 hK0_pos S.eps S.heps_pos S.heps_lt C_high
  obtain ⟨r, hr_gt⟩ := exists_nat_gt (4 / b0)
  have hr_pos : 1 ≤ r := by
    have : (0 : ℚ) < 4 / b0 := by positivity
    have : (0 : ℚ) < (r : ℚ) := lt_trans this hr_gt
    exact_mod_cast this
  let θ : ℚ := min (min θ0 θ_star)
    (min (1 / (8 * ((K0 : ℚ) + 1))) (min (1 / 8) (b0 / (8 * ((K0 : ℚ) + 1) * (r : ℚ) ^ 2))))
  have hθ_pos : 0 < θ := by positivity
  have hθ_le_θ0 : θ ≤ θ0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hθ_le_star : θ ≤ θ_star := le_trans (min_le_left _ _) (min_le_right _ _)
  have hθ_lt_4K : θ < 1 / (4 * ((K0 : ℚ) + 1)) := by
    have h1 : θ ≤ 1 / (8 * ((K0 : ℚ) + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : 1 / (8 * ((K0 : ℚ) + 1)) < 1 / (4 * ((K0 : ℚ) + 1)) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity)
      linarith
    exact lt_of_le_of_lt h1 h2
  have hθ_le_8 : θ ≤ 1 / 8 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hθ_r : 2 * (K0 : ℚ) * θ * (r : ℚ) ^ 2 ≤ b0 * (r : ℚ) / 4 := by
    have h1 : θ ≤ b0 / (8 * ((K0 : ℚ) + 1) * (r : ℚ) ^ 2) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hK_le : (K0 : ℚ) ≤ (K0 : ℚ) + 1 := by linarith
    have hr_sq_pos : (0 : ℚ) < (r : ℚ) ^ 2 := by positivity
    have hmul : θ * (8 * ((K0 : ℚ) + 1) * (r : ℚ) ^ 2) ≤ b0 :=
      (le_div_iff₀ (by positivity)).mp h1
    have h2 : 8 * (K0 : ℚ) * θ * (r : ℚ) ^ 2 ≤ b0 := by
      nlinarith only [hmul, hK_le, hr_sq_pos, hθ_pos.le]
    have h3 : b0 ≤ b0 * (r : ℚ) := by
      nlinarith only [hb0_pos.le, show (1 : ℚ) ≤ (r : ℚ) by exact_mod_cast hr_pos]
    linarith only [h2, h3]
  obtain ⟨I_min, hI_min⟩ := hmin_deg (1 / 16) (by norm_num)
  let C_hub : ℕ := Nat.ceil (36 / θ ^ 2) + 1
  let C_nl : ℕ := 2 * C_hub + r
  have h2304_Cnl : 2304 ≤ C_nl := by
    have hθ_sq : θ ^ 2 ≤ 1 / 64 := by
      calc θ ^ 2 = θ * θ := sq θ
        _ ≤ (1 / 8) * (1 / 8) := mul_self_le_mul_self hθ_pos.le hθ_le_8
        _ = 1 / 64 := by norm_num
    have h36 : (2304 : ℚ) ≤ 36 / θ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hθ_pos)]
      calc (2304 : ℚ) * θ ^ 2 ≤ 2304 * (1 / 64) :=
            mul_le_mul_of_nonneg_left hθ_sq (by norm_num)
        _ = 36 := by norm_num
    have hceil : 2304 ≤ Nat.ceil (36 / θ ^ 2) := by exact_mod_cast le_trans h36 (Nat.le_ceil _)
    dsimp only [C_nl, C_hub]
    exact le_trans hceil
      (le_trans (Nat.le_add_right _ 1)
        (le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_add_right _ r)))
  have h11_Cnl : 11 ≤ C_nl := le_trans (by decide : 11 ≤ 2304) h2304_Cnl
  let C_J : ℕ := C_hub ^ 2 + 576
  let B0 : ℕ := 1 + C_J + C_high + C_nl + C_nl * (1 + K0) + 16 + 3 * C_high + (K0 + 1) * C_nl + 1
  let C_prop : ℕ := C_J + 2 * B0 * (4 * B0 + 3) + 1
  let C_x : ℕ := 1 + C_J + C_high + C_nl + C_nl * (1 + K0) + 16 + 3 * C_high + (K0 + 1) * C_nl
  let C_lower : ℕ := 10 * K0 + 2 * C_high + 20
  let A_const : ℕ := C_nl + C_x + C_high + C_J + 20
  obtain ⟨M_eps, hM_eps⟩ := exists_nat_gt (16 * (A_const : ℚ) / S.eps + 100)
  let M_big : ℕ := max (K0 + 1) (max M_eps (C_lower + C_prop + 3 * C_high + C_hub + 100))
  -- Choose Q_big large enough for all asymptotic bounds at index i
  obtain ⟨Q_r, hQ_r⟩ :=
    exists_nat_gt (((r : ℚ) ^ 2 * (2 + (K0 : ℚ) ^ 2) + (C_high : ℚ)) / (b0 * (r : ℚ) / 4))
  obtain ⟨Q_hub, hQ_hub⟩ := exists_nat_gt (4 * ((C_high : ℚ) + 1) / θ)
  obtain ⟨Q_eps, hQ_eps⟩ :=
    exists_nat_gt (((K0 + C_high + 3 * C_nl + C_J + 2 * C_hub + 100 : ℕ) : ℚ) / S.eps)
  let Q_big : ℕ := max Q0 (max Q_r (max Q_hub (max Q_eps
    (100 * (K0 + C_high + C_hub + C_nl + C_J + B0 + C_prop + C_x + 100)))))
  -- Find i large enough so S.q i ≥ Q_big, i ≥ max I0_hub I_min, and max deficiency ≥ M_big
  have hI_ex : ∃ i, max I0_hub (max I_min Q_big) ≤ i ∧
      ∃ u0 : Fin ((S.q i) ^ 2 + S.q i + 2), (M_big : ℤ) < deficiency (S.G i) (S.q i) u0 :=
    h_unbd M_big (max I0_hub (max I_min Q_big))
  obtain ⟨i, hi_ge, u0, hu0⟩ := hI_ex
  let q := S.q i
  let G := S.G i
  have hfree : C4Free G := (S.ext i).c4free
  have hcard : Fintype.card (Fin (q ^ 2 + q + 2)) = q ^ 2 + q + 2 := Fintype.card_fin _
  have hmax : ∀ v, G.degree v ≤ q + 2 := hmax_deg i
  have hhigh : (highSet G q).card ≤ C_high := hhigh_card i
  have hFpos : Fpos G q ≤ 2 * q + C_high := hFpos_le i
  have hgamma : ∀ u v : Fin (q ^ 2 + q + 2), u ≠ v → ¬ G.Adj u v →
      S.eps * (q : ℚ) ≤ (N4 (addEdge G u v) : ℚ) := fun u v huv hadj => by
    have h4 : (4 : ℚ) ^ S.k i = (q : ℚ) := by exact_mod_cast (rfl : 4 ^ S.k i = S.q i)
    rw [← h4]; exact S.hgamma i u v huv hadj
  have hq_ge_i : Q_big ≤ q := by
    have h1 : Q_big ≤ i := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hi_ge)
    have h2 : i + 1 ≤ S.k i := S.k_ge i
    have h3 : S.k i ≤ 4 ^ (S.k i) := Nat.le_of_lt (Nat.lt_pow_self (by norm_num))
    exact le_trans h1 (le_trans (by omega) h3)
  have hq_big_100 : 100 * (K0 + C_high + C_hub + C_nl + C_J + B0 + C_prop + C_x + 100) ≤ q :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq_ge_i)))
  have hq_pos : 0 < q := by omega
  have hq0 : Q0 ≤ q := le_trans (le_max_left _ _) hq_ge_i
  have hq_r : (r : ℚ) ^ 2 * (2 + (K0 : ℚ) ^ 2) + (C_high : ℚ) < b0 * (r : ℚ) / 4 * (q : ℚ) := by
    have h1 : (Q_r : ℚ) ≤ (q : ℚ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hq_ge_i)
    have h2 : ((r : ℚ) ^ 2 * (2 + (K0 : ℚ) ^ 2) + (C_high : ℚ)) / (b0 * (r : ℚ) / 4) < (q : ℚ) :=
      lt_of_lt_of_le hQ_r h1
    linarith only [(div_lt_iff₀ (by positivity)).mp h2]
  have hq_hub : 4 / θ ≤ (q : ℚ) := by
    have h1 : (Q_hub : ℚ) ≤ (q : ℚ) := by
      exact_mod_cast le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq_ge_i))
    have h2 : 4 * ((C_high : ℚ) + 1) / θ ≤ (q : ℚ) := le_trans hQ_hub.le h1
    have h3 : 4 * ((C_high : ℚ) + 1) ≤ θ * (q : ℚ) := by
      linarith only [(div_le_iff₀ hθ_pos).mp h2]
    exact (div_le_iff₀ hθ_pos).mpr (by linarith [Nat.cast_nonneg (α := ℚ) C_high])
  have hhub_q : (C_high : ℚ) + 1 ≤ θ * (q : ℚ) / 2 := by
    have h1 : (Q_hub : ℚ) ≤ (q : ℚ) := by
      exact_mod_cast le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq_ge_i))
    have h2 : 4 * ((C_high : ℚ) + 1) / θ ≤ (q : ℚ) := le_trans hQ_hub.le h1
    have h3 : 4 * ((C_high : ℚ) + 1) ≤ θ * (q : ℚ) := by
      linarith only [(div_le_iff₀ hθ_pos).mp h2]
    linarith
  have hCq : C_high + 1 ≤ q / 8 := by
    dsimp only [q] at hq_big_100
    omega
  have hhub_card : (hubSet G q θ).card ≤ C_hub := by
    have h1 := c4free_hub_card_le hfree (hubSet G q θ) (lowSet G q) θ hθ_pos
      (fun v hv => (Finset.mem_filter.mp hv).2) 2 C_high (le_trans (lowSet_card_le_Fpos G q) hFpos)
      hq_hub (by omega)
    have hnum : 4 * ((2 : ℕ) + 1 : ℚ) ^ 2 / θ ^ 2 = 36 / θ ^ 2 := by push_cast; ring
    rw [hnum] at h1
    have h2 : ((hubSet G q θ).card : ℚ) ≤ (C_hub : ℚ) :=
      le_trans h1 (le_trans (Nat.le_ceil (36 / θ ^ 2))
        (by exact_mod_cast Nat.le_succ (Nat.ceil (36 / θ ^ (2 : ℕ)))))
    exact_mod_cast h2
  have hhub_K0 : ∀ w ∈ lowSet G q \ hubSet G q θ, deficiency G q w ≤ (K0 : ℤ) := by
    intro w hw
    by_contra hgt
    push Not at hgt
    have hi_hub : I0_hub ≤ i := le_trans (le_max_left _ _) hi_ge
    have h1 := hhub_thresh i hi_hub w hgt
    have h2 : θ * (q : ℚ) ≤ ((G.neighborFinset w ∩ lowSet G q).card : ℚ) :=
      le_trans (mul_le_mul_of_nonneg_right hθ_le_θ0 (Nat.cast_nonneg _)) h1
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, h2⟩)
  have hhub_def : ∀ w ∈ hubSet G q θ, (deficiency G q w : ℚ) ≤ 9 / 16 * (q : ℚ) + 1 := by
    intro w _
    have hi_min : I_min ≤ i := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hi_ge)
    have hdeg := hI_min i hi_min w
    have hdef : (deficiency G q w : ℚ) = (q : ℚ) + 1 - (G.degree w : ℚ) := by
      unfold deficiency; push_cast; ring
    linarith
  let L := lightSetNoHub G q θ
  have hL_sub : L ⊆ lightSet G q θ := Finset.filter_subset _ _
  have hL_def1 : ∀ l ∈ L, deficiency G q l = 1 := fun l hl =>
    (Finset.mem_filter.mp (hL_sub hl)).2.2.1
  have hL_nbr_K0 : ∀ l ∈ L, ∀ w ∈ G.neighborFinset l ∩ lowSet G q, deficiency G q w ≤ (K0 : ℤ) := by
    intro l hl w hw
    have hdisj := (Finset.mem_filter.mp hl).2
    have hw_nhub : w ∉ hubSet G q θ := Finset.disjoint_left.mp hdisj (mem_inter.mp hw).1
    exact hhub_K0 w (mem_sdiff.mpr ⟨(mem_inter.mp hw).2, hw_nhub⟩)
  have hθ_K0 : ((K0 : ℚ) + 2) * θ ≤ 1 / 4 := by
    have h1 : θ ≤ 1 / (8 * ((K0 : ℚ) + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hK_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left h1 (by linarith only [hK_nn] : 0 ≤ (K0 : ℚ) + 2)
    have h2 : ((K0 : ℚ) + 2) * (1 / (8 * ((K0 : ℚ) + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hK_nn]
    exact le_trans hmul h2
  have hL_indep : G.IsIndepSet (L : Set (Fin (q ^ 2 + q + 2))) :=
    lightSet_indep_of hfree hcard hmax C_high hhigh hFpos K0 θ hθ_pos hθ_le_8 hθ_K0 L hL_sub
      hL_nbr_K0 (by dsimp only [q] at hq_big_100; omega) hCq
  have hnl_nhub : ∀ v, v ∉ hubSet G q θ →
      (G.neighborFinset v ∩ (lowSet G q \ L)).card ≤ C_nl := fun v hv =>
    nonlight_deg_growing_le hfree q hcard hmax C_high hhigh hFpos S.eps hgamma K0 b0 θ hb0_pos
      hθ_pos r hr_gt hθ_r hq_r
      (fun l hl hdef hdeg hC hcase =>
        hloc q hq0 (Fin (q ^ 2 + q + 2)) G hfree hcard hmax hhigh hFpos hgamma
          l hl hdef θ hθ_pos hθ_le_star hdeg hC hcase)
      hhub_K0 C_hub hhub_card hv
  have hnl_RL : ∀ v ∈ regSet G q ∪ L, (G.neighborFinset v ∩ (lowSet G q \ L)).card ≤ C_nl := by
    intro v hv
    apply hnl_nhub
    rcases Finset.mem_union.mp hv with hR | hL
    · intro hH
      have h1 := mem_regSet.mp hR
      have h2 := mem_lowSet.mp (Finset.mem_filter.mp hH).1
      omega
    · intro hH
      have h1 := (Finset.mem_filter.mp (hL_sub hL)).2.1
      have h2 := (Finset.mem_filter.mp hH).2
      linarith
  have hnl_J : ∀ v ∈ JStarOf G q L, (G.neighborFinset v ∩ (lowSet G q \ L)).card ≤ C_nl := by
    intro v hv
    have hv_reg : v ∈ regSet G q := by
      simp only [JStarOf, Finset.mem_filter] at hv; exact hv.1
    exact hnl_RL v (Finset.mem_union_left _ hv_reg)
  have hJ_le : (JStarOf G q L).card ≤ C_J := by
    have hKC : K0 * C_nl ≤ C_x := by dsimp only [C_x]; nlinarith
    have hq_unfold : 100 * (K0 + C_high + C_hub + C_nl + C_J + B0 + C_prop + C_x + 100) ≤ q :=
      hq_big_100
    exact JStarOf_card_le hfree hcard C_high hhigh hFpos K0 θ hθ_pos hθ_le_8 L hL_sub C_nl hnl_J
      (fun w hw => if hh : w ∈ hubSet G q θ then Or.inl hh
        else Or.inr (hhub_K0 w (mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1, hh⟩)))
      hhub_def C_hub hhub_card (by omega) (by omega)
  have hL_bounds : ∀ l ∈ L,
      (G.neighborFinset l ∩ lowSet G q).card ≤ C_nl ∧
      triCount G l ≤ 16 + C_high + C_nl ∧
      (posPartners G q l).card ≤ 1 + (K0 + 1) * C_nl + 16 + 3 * C_high := by
    intro l hl
    have hb := lightSet_bounds_of hfree hcard hmax C_high hhigh hFpos K0 θ hθ_pos
      (by linarith) L hL_sub hL_indep hL_nbr_K0 C_nl (fun w hw => hnl_RL w (Finset.mem_union_right
        _ hw))
      (by omega) hCq hl
    exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
  have hreg_B0 : ∀ x ∈ regSet G q ∪ L,
      Disjoint (G.neighborFinset x) (JStarOf G q L ∪ hubSet G q θ) →
      (posPartners G q x).card ≤ B0 := by
    intro x hx hdisj
    rcases Finset.mem_union.mp hx with hxR | hxL
    · have h1 := reg_posPartners_le_of hfree q hcard L hL_def1 hL_indep C_high hhigh C_J hJ_le C_nl
        (hnl_RL x hx) hxR
      have hsum_le : ∑ y ∈ G.neighborFinset x ∩ (lowSet G q \ L), (1 + (deficiency G q y).toNat) ≤
          C_nl * (1 + K0) := by
        calc ∑ y ∈ G.neighborFinset x ∩ (lowSet G q \ L), (1 + (deficiency G q y).toNat)
            ≤ ∑ _y ∈ G.neighborFinset x ∩ (lowSet G q \ L), (1 + K0) := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hy_nhub : y ∉ hubSet G q θ :=
                Finset.disjoint_left.mp hdisj (mem_inter.mp hy).1 |> fun h => fun hh => h
                  (Finset.mem_union_right _ hh)
              have := hhub_K0 y (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_inter.mp hy).2).1, hy_nhub⟩)
              omega
          _ = (G.neighborFinset x ∩ (lowSet G q \ L)).card * (1 + K0) := by simp
          _ ≤ C_nl * (1 + K0) := Nat.mul_le_mul_right _ (hnl_RL x hx)
      dsimp [B0]
      omega
    · have h1 := (hL_bounds x hxL).2.2
      dsimp [B0]
      omega
  -- Pick u maximizing deficiency
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ (fun v => deficiency G q v)
    ⟨u0, Finset.mem_univ u0⟩
  let k : ℕ := (deficiency G q u).toNat
  have hk_ge_M : M_big ≤ k := by
    have := hu_max u0 (Finset.mem_univ u0)
    dsimp only [k, G, q] at *; omega
  have hk_eq : (k : ℤ) = deficiency G q u := Int.toNat_of_nonneg (by omega)
  have hu_low : u ∈ lowSet G q := mem_lowSet.mpr (by omega)
  have hu_hub : u ∈ hubSet G q θ := by
    by_contra hnhub
    have := hhub_K0 u (mem_sdiff.mpr ⟨hu_low, hnhub⟩)
    omega
  -- Y_u = (posPartners u ∩ regSet) \ JStarOf
  let Y_u := (posPartners G q u ∩ regSet G q) \ JStarOf G q L
  have hYu_card : k * q - 4 * q - C_high - C_J ≤ Y_u.card := by
    have hPl := (posPartners_low_card_bounds hfree q hmax hcard hu_low).1
    have hsplit : (posPartners G q u).card =
        (posPartners G q u ∩ regSet G q).card +
        (posPartners G q u ∩ lowSet G q).card +
        (posPartners G q u ∩ highSet G q).card := by
      have h1 : posPartners G q u =
          (posPartners G q u ∩ regSet G q) ∪
          ((posPartners G q u ∩ lowSet G q) ∪ (posPartners G q u ∩ highSet G q)) := by
        ext w; simp only [mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet]
        constructor
        · intro hw
          rcases lt_trichotomy (deficiency G q w) 0 with h | h | h
          · exact Or.inr (Or.inr ⟨hw, h⟩)
          · exact Or.inl ⟨hw, h⟩
          · exact Or.inr (Or.inl ⟨hw, h⟩)
        · rintro (⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
      have hd1 : Disjoint (posPartners G q u ∩ regSet G q)
          ((posPartners G q u ∩ lowSet G q) ∪ (posPartners G q u ∩ highSet G q)) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet] at h1 h2; omega
      have hd2 : Disjoint (posPartners G q u ∩ lowSet G q) (posPartners G q u ∩ highSet G q) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [mem_inter, mem_lowSet, mem_highSet] at h1 h2; omega
      conv_lhs => rw [h1]
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
      ring
    have hlow_P : (posPartners G q u ∩ lowSet G q).card ≤ 2 * q + C_high :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (le_trans (lowSet_card_le_Fpos G q)
        hFpos)
    have hhigh_P : (posPartners G q u ∩ highSet G q).card ≤ C_high :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
    have hcf_ge : -(C_high : ℤ) ≤ cf G q u := by
      have h1 : -((highSet G q).card : ℤ) ≤ cf G q u := by
        unfold cf
        calc -((highSet G q).card : ℤ)
            ≤ ∑ _w ∈ G.neighborFinset u ∩ highSet G q, (-1 : ℤ) := by
              simp
              exact_mod_cast Finset.card_le_card Finset.inter_subset_right
          _ ≤ ∑ w ∈ G.neighborFinset u ∩ highSet G q, deficiency G q w := by
              refine Finset.sum_le_sum fun w _ => deficiency_ge_neg_one hmax w
          _ ≤ ∑ w ∈ G.neighborFinset u, deficiency G q w := by
              refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun w hw hnot
                => ?_
              have hw_nh : w ∉ highSet G q := fun hh => hnot (mem_inter.mpr ⟨hw, hh⟩)
              rw [mem_highSet, not_lt] at hw_nh
              exact hw_nh
      omega
    have hreg_ge : k * q - 4 * q - C_high ≤ (posPartners G q u ∩ regSet G q).card := by
      have hk_mul : (deficiency G q u - 1) * (q : ℤ) = (k : ℤ) * (q : ℤ) - (q : ℤ) := by
        rw [← hk_eq]; ring
      omega
    have hdiff := Finset.card_sdiff_add_card_inter (posPartners G q u ∩ regSet G q) (JStarOf G q L)
    have hinter_le : ((posPartners G q u ∩ regSet G q) ∩ JStarOf G q L).card ≤ C_J :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) hJ_le
    dsimp only [Y_u]; omega
  -- Key Claim: no x ∈ N(u) \ U with x ∈ R ∪ S can have |P_x| ≤ k + C_x
  have hno_small_Px : ∀ x ∈ G.neighborFinset u \ hubSet G q θ,
      x ∈ regSet G q ∪ lowSet G q → (posPartners G q x).card ≤ k + C_x → False := by
    have hq_eps_100 : (100 : ℚ) ≤ S.eps * (q : ℚ) := by
      have h1 : (Q_eps : ℚ) ≤ (q : ℚ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq_ge_i)))
      have h2 : ((K0 + C_high + 3 * C_nl + C_J + 2 * C_hub + 100 : ℕ) : ℚ) / S.eps <
          (q : ℚ) := lt_of_lt_of_le hQ_eps h1
      have h3 := (div_lt_iff₀ S.heps_pos).mp h2
      have h4 : (100 : ℚ) ≤
          ((K0 + C_high + 3 * C_nl + C_J + 2 * C_hub + 100 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 100 ≤ K0 + C_high + 3 * C_nl + C_J + 2 * C_hub + 100)
      linarith only [h3, h4]
    exact hno_small_Px_bounded_aux G S.eps θ L u hfree hmax hgamma S.heps_pos S.heps_lt hq_pos
      hL_def1 hhub_K0 hnl_nhub hk_eq hu_low hM_eps
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk_ge_M) rfl hq_big_100
      hq_eps_100 Y_u Finset.Subset.rfl hYu_card
  -- Step 3: No regular neighbor of u with no second hub neighbor can exist
  have hreg_u_le : (G.neighborFinset u ∩ regSet G q).card ≤ C_hub := by
    let B2 := (G.neighborFinset u ∩ regSet G q).filter fun x =>
      ∃ w ∈ hubSet G q θ, w ≠ u ∧ G.Adj x w
    have hcov : G.neighborFinset u ∩ regSet G q ⊆ B2 := by
      intro x hx
      by_contra hnot
      have hx' := mem_inter.mp hx
      have hPx_le : (posPartners G q x).card ≤ k + C_x := by
        have h1 := reg_posPartners_le_of hfree q hcard L hL_def1 hL_indep C_high hhigh C_J hJ_le
          C_nl
          (hnl_RL x (Finset.mem_union_left _ hx'.2)) hx'.2
        have hsum : ∑ y ∈ G.neighborFinset x ∩ (lowSet G q \ L), (1 + (deficiency G q y).toNat) ≤
            C_nl * (1 + K0) + 1 + k := by
          let S_u := (G.neighborFinset x ∩ (lowSet G q \ L)) ∩ {u}
          let S_nu := (G.neighborFinset x ∩ (lowSet G q \ L)) \ {u}
          have hpart : G.neighborFinset x ∩ (lowSet G q \ L) = S_u ∪ S_nu := by
            ext y; dsimp only [S_u, S_nu]
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
            by_cases heq : y = u
            · exact ⟨fun hy => Or.inl ⟨hy, heq⟩,
                fun h => h.elim (fun h1 => h1.1) (fun h2 => absurd heq h2.2)⟩
            · exact ⟨fun hy => Or.inr ⟨hy, heq⟩,
                fun h => h.elim (fun h1 => absurd h1.2 heq) (fun h2 => h2.1)⟩
          have hdisj : Disjoint S_u S_nu := by
            rw [Finset.disjoint_left]; intro y h1 h2; dsimp only [S_u, S_nu] at h1 h2
            exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          rw [hpart, Finset.sum_union hdisj]
          have hSu : ∑ y ∈ S_u, (1 + (deficiency G q y).toNat) ≤ 1 + k := by
            have hsub : S_u ⊆ {u} := Finset.inter_subset_right
            calc ∑ y ∈ S_u, (1 + (deficiency G q y).toNat)
                ≤ ∑ y ∈ ({u} : Finset _), (1 + (deficiency G q y).toNat) :=
                  Finset.sum_le_sum_of_subset hsub
              _ = 1 + k := by simp [k]
          have hSnu : ∑ y ∈ S_nu, (1 + (deficiency G q y).toNat) ≤ C_nl * (1 + K0) := by
            calc ∑ y ∈ S_nu, (1 + (deficiency G q y).toNat)
                ≤ ∑ _y ∈ S_nu, (1 + K0) := by
                  refine Finset.sum_le_sum fun y hy => ?_
                  have hy' := Finset.mem_sdiff.mp hy
                  have hy_ne : y ≠ u := by simpa using hy'.2
                  have hy_nhub : y ∉ hubSet G q θ := fun hh =>
                    hnot (Finset.mem_filter.mpr ⟨hx, y, hh, hy_ne,
                      adj_of_mem_nf (mem_inter.mp hy'.1).1⟩)
                  have := hhub_K0 y (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_inter.mp hy'.1).2).1,
                    hy_nhub⟩)
                  omega
              _ = S_nu.card * (1 + K0) := by simp
              _ ≤ C_nl * (1 + K0) := Nat.mul_le_mul_right _
                  (le_trans (Finset.card_le_card Finset.sdiff_subset) (hnl_RL x
                    (Finset.mem_union_left _ hx'.2)))
          linarith only [hSu, hSnu]
        have hPx_le_num : 1 + (C_J + C_high + C_nl) + (C_nl * (1 + K0) + 1) ≤ C_x := by
          dsimp only [C_x]; omega
        linarith only [h1, hsum, hPx_le_num]
      exact hno_small_Px x (mem_sdiff.mpr ⟨hx'.1, fun hh => by
        have h1 := mem_regSet.mp hx'.2; have h2 :=
          mem_lowSet.mp (Finset.mem_filter.mp hh).1; omega⟩)
        (Finset.mem_union_left _ hx'.2) hPx_le
    have hB2_le : B2.card ≤ C_hub := by
      have hch : ∀ x ∈ B2, ∃ w ∈ hubSet G q θ, w ≠ u ∧ G.Adj x w := fun x hx =>
        (Finset.mem_filter.mp hx).2
      let f : Fin (S.q i ^ 2 + S.q i + 2) → Fin (S.q i ^ 2 + S.q i + 2) :=
        fun x => if hx : x ∈ B2 then (hch x hx).choose else x
      have hf : ∀ x (hx : x ∈ B2),
          f x ∈ hubSet G q θ ∧ f x ≠ u ∧ G.Adj x (f x) := fun x hx => by
        dsimp only [f]; rw [dite_eq_left hx]; exact (hch x hx).choose_spec
      have hinj : Set.InjOn f (B2 : Set (Fin (S.q i ^ 2 + S.q i + 2))) := by
        intro x1 hx1 x2 hx2 heq
        by_contra hne
        have h1 := hf x1 hx1
        have h2 := hf x2 hx2
        have hux1 : G.Adj u x1 :=
          adj_of_mem_nf (mem_inter.mp (Finset.mem_filter.mp hx1).1).1
        have hux2 : G.Adj u x2 :=
          adj_of_mem_nf (mem_inter.mp (Finset.mem_filter.mp hx2).1).1
        have hm1 : x1 ∈ G.neighborFinset u ∩ G.neighborFinset (f x1) :=
          mem_inter.mpr ⟨mem_nf_of_adj hux1, mem_nf_of_adj h1.2.2.symm⟩
        have hm2 : x2 ∈ G.neighborFinset u ∩ G.neighborFinset (f x1) :=
          mem_inter.mpr ⟨mem_nf_of_adj hux2, mem_nf_of_adj (heq ▸ h2.2.2).symm⟩
        have h2c := Finset.one_lt_card.mpr ⟨x1, hm1, x2, hm2, hne⟩
        exact absurd (hfree u (f x1) h1.2.1.symm) (by omega)
      have himg : B2.image f ⊆ hubSet G q θ := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
        exact (hf x hx).1
      calc B2.card = (B2.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (hubSet G q θ).card := Finset.card_le_card himg
        _ ≤ C_hub := hhub_card
    exact le_trans (Finset.card_le_card hcov) hB2_le
  have hu_low_ge : q + 1 - k - C_hub - C_high ≤ (G.neighborFinset u ∩ lowSet G q).card := by
    have hdeg_eq : G.degree u =
        (G.neighborFinset u ∩ regSet G q).card +
        (G.neighborFinset u ∩ lowSet G q).card +
        (G.neighborFinset u ∩ highSet G q).card := by
      rw [← card_neighborFinset_eq_degree]
      have h1 : G.neighborFinset u =
          (G.neighborFinset u ∩ regSet G q) ∪
          ((G.neighborFinset u ∩ lowSet G q) ∪ (G.neighborFinset u ∩ highSet G q)) := by
        ext x
        simp only [mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet]
        by_cases hx : x ∈ G.neighborFinset u
        · simp only [hx, true_and, true_iff]; omega
        · simp only [hx, false_and, or_self]
      have hd1 : Disjoint (G.neighborFinset u ∩ regSet G q)
          ((G.neighborFinset u ∩ lowSet G q) ∪ (G.neighborFinset u ∩ highSet G q)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet] at h1 h2; omega
      have hd2 : Disjoint (G.neighborFinset u ∩ lowSet G q) (G.neighborFinset u ∩ highSet G q) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [mem_inter, mem_lowSet, mem_highSet] at h1 h2; omega
      conv_lhs => rw [h1]
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
      ring
    have hhigh_N : (G.neighborFinset u ∩ highSet G q).card ≤ C_high :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
    have hdeg_u : G.degree u = q + 1 - k := by
      unfold deficiency at hk_eq
      have hk_int : (k : ℤ) = (q : ℤ) + 1 - (G.degree u : ℤ) := hk_eq
      have h1 : (G.degree u : ℤ) = (q : ℤ) + 1 - (k : ℤ) := by linarith only [hk_int]
      have h2 : k ≤ q + 1 := by
        have : (k : ℤ) ≤ (q : ℤ) + 1 := by linarith only [hk_int, Int.natCast_nonneg (G.degree u)]
        exact_mod_cast this
      exact_mod_cast (by
        rw [Nat.cast_sub h2, Nat.cast_add, Nat.cast_one]; exact h1 :
        (G.degree u : ℤ) = ((q + 1 - k : ℕ) : ℤ))
    refine Nat.sub_le_of_le_add (Nat.sub_le_of_le_add ?_)
    rw [← hdeg_u, hdeg_eq]
    linarith only [hreg_u_le, hhigh_N]
  -- Step 4: Choose x ∈ N(u) ∩ lowSet \ hubSet with no second hub neighbor and ≤ 11 low neighbors
  have hu_low_q4 : q / 4 ≤ (G.neighborFinset u ∩ lowSet G q).card := by
    have hi_min : I_min ≤ i := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hi_ge)
    have hdeg := hI_min i hi_min u
    have hk_q : (k : ℚ) ≤ 9 / 16 * (q : ℚ) + 1 := by
      have hdeg' : (1 / 2 - 1 / 16) * (q : ℚ) ≤ (G.degree u : ℚ) := hdeg
      have hdef : (k : ℚ) = (q : ℚ) + 1 - (G.degree u : ℚ) := by
        unfold deficiency at hk_eq
        have hk_int : (k : ℤ) = (q : ℤ) + 1 - (G.degree u : ℤ) := by omega
        exact_mod_cast hk_int
      linarith only [hdeg', hdef]
    have h1 : (q : ℚ) / 4 ≤ (q : ℚ) + 1 - (k : ℚ) - (C_hub : ℚ) - (C_high : ℚ) := by
      have hq100 : 100 * (C_hub + C_high + 10) ≤ q := hq_big_to_hub_high_aux hq_big_100
      have hq_c : (100 : ℚ) * ((C_hub : ℚ) + (C_high : ℚ) + 10) ≤ (q : ℚ) := by
        exact_mod_cast hq100
      linarith only [hk_q, hq_c,
        Nat.cast_nonneg (α := ℚ) C_hub, Nat.cast_nonneg (α := ℚ) C_high]
    have h2 : ((q / 4 : ℕ) : ℚ) ≤ (q : ℚ) / 4 := by
      have hdiv := Nat.div_mul_le_self q 4
      have hdiv_q : ((q / 4 : ℕ) : ℚ) * 4 ≤ (q : ℚ) := by exact_mod_cast hdiv
      linarith only [hdiv_q]
    have h3 : ((q / 4 : ℕ) : ℚ) ≤ ((G.neighborFinset u ∩ lowSet G q).card : ℚ) := by
      have hu_low_ge_q : ((q + 1 - k - C_hub - C_high : ℕ) : ℚ) ≤
          ((G.neighborFinset u ∩ lowSet G q).card : ℚ) := by
        exact_mod_cast hu_low_ge
      have hcast_sub : (q : ℚ) + 1 - (k : ℚ) - (C_hub : ℚ) - (C_high : ℚ) ≤
          ((q + 1 - k - C_hub - C_high : ℕ) : ℚ) := by
        by_cases hle : k + C_hub + C_high ≤ q + 1
        · rw [show q + 1 - k - C_hub - C_high = q + 1 - (k + C_hub + C_high) by omega,
            Nat.cast_sub hle]
          push_cast; linarith only []
        · have hz : q + 1 - k - C_hub - C_high = 0 := by omega
          rw [hz, Nat.cast_zero]
          have hlt : (q : ℚ) + 1 < (k : ℚ) + (C_hub : ℚ) + (C_high : ℚ) := by
            exact_mod_cast (by omega : q + 1 < k + C_hub + C_high)
          linarith only [hlt]
      linarith only [h1, h2, hu_low_ge_q, hcast_sub]
    exact_mod_cast h3
  let S_cand := (G.neighborFinset u ∩ lowSet G q).filter fun x =>
    x ∉ hubSet G q θ ∧ (∀ w ∈ hubSet G q θ, w ≠ u → ¬ G.Adj x w) ∧
    (G.neighborFinset x ∩ lowSet G q).card ≤ 11
  have hS_cand_ne : S_cand.Nonempty := by
    by_contra h_emp
    rw [Finset.not_nonempty_iff_eq_empty] at h_emp
    let E_h1 := (G.neighborFinset u ∩ lowSet G q) ∩ hubSet G q θ
    let E_h2 := (G.neighborFinset u ∩ lowSet G q).filter fun x =>
      ∃ w ∈ hubSet G q θ, w ≠ u ∧ G.Adj x w
    let E_deg := (G.neighborFinset u ∩ lowSet G q).filter fun x =>
      12 ≤ (G.neighborFinset x ∩ lowSet G q).card
    have hEh1 : E_h1.card ≤ C_hub :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) hhub_card
    have hEh2 : E_h2.card ≤ C_hub := by
      have hch : ∀ x ∈ E_h2, ∃ w ∈ hubSet G q θ, w ≠ u ∧ G.Adj x w := fun x hx =>
        (Finset.mem_filter.mp hx).2
      let f : Fin (q ^ 2 + q + 2) → Fin (q ^ 2 + q + 2) := fun x =>
        if hx : x ∈ E_h2 then (hch x hx).choose else x
      have hf : ∀ x ∈ E_h2, f x ∈ hubSet G q θ ∧ f x ≠ u ∧ G.Adj x (f x) := fun x hx => by
        dsimp only [f]; rw [dite_eq_left hx]; exact (hch x hx).choose_spec
      have hinj : Set.InjOn f (E_h2 : Set (Fin (q ^ 2 + q + 2))) := by
        intro x1 hx1 x2 hx2 heq
        by_contra hne
        have h1 := hf x1 hx1
        have h2 := hf x2 hx2
        have hux1 : G.Adj u x1 :=
          adj_of_mem_nf (mem_inter.mp (Finset.mem_filter.mp hx1).1).1
        have hux2 : G.Adj u x2 :=
          adj_of_mem_nf (mem_inter.mp (Finset.mem_filter.mp hx2).1).1
        have hm1 : x1 ∈ G.neighborFinset u ∩ G.neighborFinset (f x1) :=
          mem_inter.mpr ⟨mem_nf_of_adj hux1, mem_nf_of_adj h1.2.2.symm⟩
        have hm2 : x2 ∈ G.neighborFinset u ∩ G.neighborFinset (f x1) :=
          mem_inter.mpr ⟨mem_nf_of_adj hux2, mem_nf_of_adj (heq ▸ h2.2.2).symm⟩
        have h2c := Finset.one_lt_card.mpr ⟨x1, hm1, x2, hm2, hne⟩
        exact absurd (hfree u (f x1) h1.2.1.symm) (by omega)
      have himg : E_h2.image f ⊆ hubSet G q θ := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩; exact (hf x hx).1
      calc E_h2.card = (E_h2.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (hubSet G q θ).card := Finset.card_le_card himg
        _ ≤ C_hub := hhub_card
    have hEdeg : 11 * E_deg.card ≤ 2 * q + C_high := by
      have hsum_deg : ∑ x ∈ E_deg, ((G.neighborFinset x ∩ lowSet G q).erase u).card ≤
          (lowSet G q).card := by
        have hdisj : ∀ w ∈ lowSet G q,
            (E_deg.filter fun x => w ∈ (G.neighborFinset x ∩ lowSet G q).erase u).card ≤ 1 := by
          intro w _
          by_contra hgt
          push Not at hgt
          obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp hgt
          have hx1' := Finset.mem_filter.mp hx1
          have hx2' := Finset.mem_filter.mp hx2
          have hwu : w ≠ u := (Finset.mem_erase.mp hx1'.2).1
          have hx1u : G.Adj u x1 :=
            adj_of_mem_nf (mem_inter.mp (Finset.mem_filter.mp hx1'.1).1).1
          have hx2u : G.Adj u x2 :=
            adj_of_mem_nf (mem_inter.mp (Finset.mem_filter.mp hx2'.1).1).1
          have hx1w : G.Adj x1 w :=
            adj_of_mem_nf (mem_inter.mp (Finset.mem_erase.mp hx1'.2).2).1
          have hx2w : G.Adj x2 w :=
            adj_of_mem_nf (mem_inter.mp (Finset.mem_erase.mp hx2'.2).2).1
          have h2c := Finset.one_lt_card.mpr ⟨x1, mem_inter.mpr ⟨mem_nf_of_adj hx1u,
            mem_nf_of_adj hx1w.symm⟩,
            x2, mem_inter.mpr ⟨mem_nf_of_adj hx2u, mem_nf_of_adj hx2w.symm⟩, hne⟩
          exact absurd (hfree u w hwu.symm) (by omega)
        calc ∑ x ∈ E_deg, ((G.neighborFinset x ∩ lowSet G q).erase u).card
            = ∑ x ∈ E_deg, ∑ w ∈ lowSet G q,
                (if w ∈ (G.neighborFinset x ∩ lowSet G q).erase u then 1 else 0) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.card_filter]
              congr 1; ext w
              rw [Finset.mem_filter]
              exact ⟨fun h => ⟨(mem_inter.mp (Finset.mem_erase.mp h).2).2, h⟩, fun ⟨_, h⟩ => h⟩
          _ = ∑ w ∈ lowSet G q, ∑ x ∈ E_deg,
                (if w ∈ (G.neighborFinset x ∩ lowSet G q).erase u then 1 else 0) := Finset.sum_comm
          _ = ∑ w ∈ lowSet G q,
                (E_deg.filter fun x => w ∈ (G.neighborFinset x ∩ lowSet G q).erase u).card := by
              refine Finset.sum_congr rfl fun w _ => (Finset.card_filter _ _).symm
          _ ≤ ∑ _w ∈ lowSet G q, 1 := Finset.sum_le_sum hdisj
          _ = (lowSet G q).card := by simp
      have hlow_le : (lowSet G q).card ≤ 2 * q + C_high := le_trans (lowSet_card_le_Fpos G q) hFpos
      have hge11 : 11 * E_deg.card ≤ ∑ x ∈ E_deg,
        ((G.neighborFinset x ∩ lowSet G q).erase u).card := by
        calc 11 * E_deg.card
            = ∑ _x ∈ E_deg, 11 := by simp [mul_comm]
          _ ≤ ∑ x ∈ E_deg, ((G.neighborFinset x ∩ lowSet G q).erase u).card := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hx1 := (Finset.mem_filter.mp hx).2
              have := Finset.pred_card_le_card_erase (s := G.neighborFinset x ∩ lowSet G q) (a := u)
              omega
      exact le_trans hge11 (le_trans hsum_deg hlow_le)
    have hcov : G.neighborFinset u ∩ lowSet G q ⊆ E_h1 ∪ E_h2 ∪ E_deg := by
      intro x hx
      by_cases h1 : x ∈ hubSet G q θ
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_inter.mpr ⟨hx, h1⟩))
      · by_cases h2 : ∃ w ∈ hubSet G q θ, w ≠ u ∧ G.Adj x w
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h2⟩))
        · by_cases h3 : 12 ≤ (G.neighborFinset x ∩ lowSet G q).card
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h3⟩)
          · exfalso
            have hmem : x ∈ S_cand := Finset.mem_filter.mpr ⟨hx, h1, fun w hw hne hadj => h2 ⟨w,
              hw, hne, hadj⟩, by omega⟩
            rw [h_emp] at hmem; simp at hmem
    have hu1 := Finset.card_union_le (E_h1 ∪ E_h2) E_deg
    have hu2 := Finset.card_union_le E_h1 E_h2
    have hsub := Finset.card_le_card hcov
    omega
  obtain ⟨x, hx_cand⟩ := hS_cand_ne
  have hx_cand' := Finset.mem_filter.mp hx_cand
  have hx_Nu : x ∈ G.neighborFinset u := (mem_inter.mp hx_cand'.1).1
  have hx_low : x ∈ lowSet G q := (mem_inter.mp hx_cand'.1).2
  have hx_nhub : x ∉ hubSet G q θ := hx_cand'.2.1
  have hx_no2 : ∀ w ∈ hubSet G q θ, w ≠ u → ¬ G.Adj x w := hx_cand'.2.2.1
  have hx_low_deg : (G.neighborFinset x ∩ lowSet G q).card ≤ 11 := hx_cand'.2.2.2
  have hx_def_le : deficiency G q x ≤ (K0 : ℤ) := hhub_K0 x (mem_sdiff.mpr ⟨hx_low, hx_nhub⟩)
  have hx_cf_ge : (k : ℤ) - (C_high : ℤ) ≤ cf G q x := by
    have h1 : cf G q x = (∑ w ∈ G.neighborFinset x ∩ lowSet G q, deficiency G q w) +
        (∑ w ∈ G.neighborFinset x ∩ highSet G q, deficiency G q w) := by
      unfold cf
      have hsub : G.neighborFinset x ∩ (lowSet G q ∪ highSet G q) ⊆ G.neighborFinset x :=
        Finset.inter_subset_left
      rw [← Finset.sum_subset hsub]
      · have hpart : G.neighborFinset x ∩ (lowSet G q ∪ highSet G q) =
            (G.neighborFinset x ∩ lowSet G q) ∪ (G.neighborFinset x ∩ highSet G q) :=
          Finset.inter_union_distrib_left _ _ _
        have hdisj : Disjoint (G.neighborFinset x ∩ lowSet G q) (G.neighborFinset x ∩ highSet G q)
          := by
          rw [Finset.disjoint_left]; intro w h1 h2
          simp only [mem_inter, mem_lowSet, mem_highSet] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj]
      · intro w hw hnot
        have hw_nl : w ∉ lowSet G q := fun hl => hnot (mem_inter.mpr ⟨hw,
          Finset.mem_union_left _ hl⟩)
        have hw_nh : w ∉ highSet G q := fun hh => hnot (mem_inter.mpr ⟨hw,
          Finset.mem_union_right _ hh⟩)
        rw [mem_lowSet, not_lt] at hw_nl
        rw [mem_highSet, not_lt] at hw_nh
        omega
    have hlow_sum : (k : ℤ) ≤ ∑ w ∈ G.neighborFinset x ∩ lowSet G q, deficiency G q w := by
      have hu_mem : u ∈ G.neighborFinset x ∩ lowSet G q :=
        mem_inter.mpr ⟨mem_nf_of_adj (adj_of_mem_nf hx_Nu).symm, hu_low⟩
      rw [← Finset.add_sum_erase _ _ hu_mem, hk_eq]
      have hrest : 0 ≤ ∑ w ∈ (G.neighborFinset x ∩ lowSet G q).erase u, deficiency G q w :=
        Finset.sum_nonneg fun w hw => (mem_lowSet.mp (mem_inter.mp (Finset.mem_erase.mp hw).2).2).le
      linarith only [hrest]
    have hhigh_sum : -(C_high : ℤ) ≤ ∑ w ∈ G.neighborFinset x ∩ highSet G q, deficiency G q w := by
      calc -(C_high : ℤ)
          ≤ ∑ _w ∈ G.neighborFinset x ∩ highSet G q, (-1 : ℤ) := by
            simp
            exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
        _ ≤ ∑ w ∈ G.neighborFinset x ∩ highSet G q, deficiency G q w :=
            Finset.sum_le_sum fun w _ => deficiency_ge_neg_one hmax w
    linarith only [h1, hlow_sum, hhigh_sum]
  have hx_cfPos_le : cfPos G q x ≤ k + 10 * K0 := by
    unfold cfPos
    calc ∑ w ∈ G.neighborFinset x, (deficiency G q w).toNat
        = ∑ w ∈ G.neighborFinset x ∩ lowSet G q, (deficiency G q w).toNat := by
          rw [← Finset.sum_subset Finset.inter_subset_left]
          intro w hw hnot
          have hw_nl : w ∉ lowSet G q := fun hl => hnot (mem_inter.mpr ⟨hw, hl⟩)
          rw [mem_lowSet, not_lt] at hw_nl
          exact Int.toNat_of_nonpos hw_nl
      _ = (deficiency G q u).toNat +
            ∑ w ∈ (G.neighborFinset x ∩ lowSet G q).erase u, (deficiency G q w).toNat := by
          exact (Finset.add_sum_erase _ _ (mem_inter.mpr
            ⟨mem_nf_of_adj (adj_of_mem_nf hx_Nu).symm, hu_low⟩)).symm
      _ ≤ k + 10 * K0 := by
          have h1 : (deficiency G q u).toNat = k := rfl
          have h2 : ∑ w ∈ (G.neighborFinset x ∩ lowSet G q).erase u, (deficiency G q w).toNat ≤
            10 * K0 := by
            calc ∑ w ∈ (G.neighborFinset x ∩ lowSet G q).erase u, (deficiency G q w).toNat
                ≤ ∑ _w ∈ (G.neighborFinset x ∩ lowSet G q).erase u, K0 := by
                  refine Finset.sum_le_sum fun w hw => ?_
                  have hw' := Finset.mem_erase.mp hw
                  have hw_nhub : w ∉ hubSet G q θ := fun hh =>
                    hx_no2 w hh hw'.1 (adj_of_mem_nf (mem_inter.mp hw'.2).1)
                  have := hhub_K0 w (mem_sdiff.mpr ⟨(mem_inter.mp hw'.2).2, hw_nhub⟩)
                  exact Int.toNat_le.mpr this
              _ = ((G.neighborFinset x ∩ lowSet G q).erase u).card * K0 := by
                  rw [Finset.sum_const, smul_eq_mul]
              _ ≤ 10 * K0 := by
                  have hcard_er := Finset.card_erase_add_one (mem_inter.mpr
                    ⟨mem_nf_of_adj (adj_of_mem_nf hx_Nu).symm, hu_low⟩)
                  exact Nat.mul_le_mul_right K0 (Nat.le_of_add_le_add_right
                    (by rw [hcard_er]; exact hx_low_deg))
          rw [h1]; exact Nat.add_le_add_left h2 k
  -- Lower bound |P_x| ≥ k + q - C_lower
  have hx_P_ge : k + q - C_lower ≤ (posPartners G q x).card :=
    hx_P_ge_bounded_aux G θ u x hfree hmax hcard hhigh hFpos hx_Nu hx_low hx_nhub hx_low_deg
      hx_cf_ge hx_cfPos_le hk_eq rfl
      (by dsimp only [C_x]; nlinarith only [h2304_Cnl, Nat.zero_le K0])
      hq_big_100 hno_small_Px
  -- Upper bound |P_x| ≤ C_prop + C_high + 11 + ((lowSet G q).card - (N(u) ∩ lowSet G q).card)
  have hx_P_le : (posPartners G q x).card ≤
      C_prop + C_high + 11 + ((lowSet G q).card - (G.neighborFinset u ∩ lowSet G q).card) :=
    hx_P_le_bounded_aux G hfree hcard S.eps S.heps_pos hgamma L hL_def1 hL_indep θ hhub_card
      hhigh hJ_le hnl_RL
      (by dsimp only [B0]; exact Nat.le_add_left 1 _)
      hreg_B0 rfl u x hx_Nu hx_low hx_def_le hx_nhub hx_low_deg h11_Cnl
      (hq_big_to_prop_aux hq_big_100) (by
        have h1 : (Q_eps : ℚ) ≤ (q : ℚ) := by
          exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq_ge_i)))
        have h2 : ((K0 + C_high + 3 * C_nl + C_J + 2 * C_hub + 100 : ℕ) : ℚ) / S.eps < (q : ℚ) :=
          lt_of_lt_of_le hQ_eps h1
        have h3 := (div_lt_iff₀ S.heps_pos).mp h2
        have h4 : ((K0 + C_high + 3 * C_nl + C_J + 2 * C_hub + 1 : ℕ) : ℚ) <
            ((K0 + C_high + 3 * C_nl + C_J + 2 * C_hub + 100 : ℕ) : ℚ) := by
          exact_mod_cast (by omega : K0 + C_high + 3 * C_nl + C_J + 2 * C_hub + 1 <
            K0 + C_high + 3 * C_nl + C_J + 2 * C_hub + 100)
        linarith only [h3, h4])
  -- Combine to get Fpos G q ≥ 2 * q + k - O(1), contradicting hFpos
  have hFpos_ge : (lowSet G q).card - 1 + k ≤ Fpos G q :=
    hFpos_ge_bounded_aux G u hu_low hk_eq
  have hM_sub : C_lower + C_prop + 3 * C_high + C_hub + 100 ≤ k :=
    le_trans (le_max_right M_eps _) (le_trans (le_max_right (K0 + 1) _) hk_ge_M)
  exact bounded_max_contradiction_aux hu_low_ge (Finset.card_le_card Finset.inter_subset_right)
    (Finset.card_pos.mpr ⟨u, hu_low⟩) hFpos_ge hFpos hx_P_ge hx_P_le hM_sub

/-- Main theorem of Sections 3–6: passing to a tail subsequence yields a `BoundedStructure`. -/
theorem exists_bounded_structure (S : AssumedSeq)
    (hmax_deg : ∀ i v, (S.G i).degree v ≤ S.q i + 2)
    (C_high : ℕ)
    (hhigh_card : ∀ i, (highSet (S.G i) (S.q i)).card ≤ C_high)
    (hFpos_le : ∀ i, Fpos (S.G i) (S.q i) ≤ 2 * S.q i + C_high)
    (hmin_deg : ∀ δ : ℚ, 0 < δ → ∃ I0 : ℕ, ∀ i, I0 ≤ i → ∀ v,
      (1 / 2 - δ) * (S.q i : ℚ) ≤ ((S.G i).degree v : ℚ)) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), Nonempty (BoundedStructure (S.subseq φ hφ)) := by
  obtain ⟨K0, I0_bd, hK0_bd⟩ :=
    bounded_max_deficiency S hmax_deg C_high hhigh_card hFpos_le hmin_deg
  let K : ℕ := max 1 K0
  have hK_pos : 1 ≤ K := le_max_left 1 K0
  obtain ⟨b0, hb0_pos, θ_star, hθ_star_pos, Q0, hQ0_pos, hloc⟩ :=
    bounded_local_deficiency K hK_pos S.eps S.heps_pos S.heps_lt C_high
  obtain ⟨r, hr_gt⟩ := exists_nat_gt (4 / b0)
  have hr_pos : 1 ≤ r := by
    have : (0 : ℚ) < 4 / b0 := by positivity
    have : (0 : ℚ) < (r : ℚ) := lt_trans this hr_gt
    exact_mod_cast this
  let θ : ℚ := min θ_star
    (min (1 / (8 * ((K : ℚ) + 1))) (min (1 / 8) (b0 / (8 * ((K : ℚ) + 1) * (r : ℚ) ^ 2))))
  have hθ_pos : 0 < θ := by positivity
  have hθ_le_star : θ ≤ θ_star := min_le_left _ _
  have hθ_small : θ < 1 / (4 * ((K : ℚ) + 1)) := by
    have h1 : θ ≤ 1 / (8 * ((K : ℚ) + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : 1 / (8 * ((K : ℚ) + 1)) < 1 / (4 * ((K : ℚ) + 1)) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity)
      linarith
    exact lt_of_le_of_lt h1 h2
  have hθ_le_8 : θ ≤ 1 / 8 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hθ_r : 2 * (K : ℚ) * θ * (r : ℚ) ^ 2 ≤ b0 * (r : ℚ) / 4 := by
    have h1 : θ ≤ b0 / (8 * ((K : ℚ) + 1) * (r : ℚ) ^ 2) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hK_le : (K : ℚ) ≤ (K : ℚ) + 1 := by linarith
    have hr_sq_pos : (0 : ℚ) < (r : ℚ) ^ 2 := by positivity
    have hmul : θ * (8 * ((K : ℚ) + 1) * (r : ℚ) ^ 2) ≤ b0 :=
      (le_div_iff₀ (by positivity)).mp h1
    have h2 : 8 * (K : ℚ) * θ * (r : ℚ) ^ 2 ≤ b0 := by
      nlinarith only [hmul, hK_le, hr_sq_pos, hθ_pos.le]
    have h3 : b0 ≤ b0 * (r : ℚ) := by
      nlinarith only [hb0_pos.le, show (1 : ℚ) ≤ (r : ℚ) by exact_mod_cast hr_pos]
    linarith only [h2, h3]
  obtain ⟨I_min, hI_min⟩ := hmin_deg (1 / 16) (by norm_num)
  let C_hub : ℕ := Nat.ceil (36 / θ ^ 2) + 1
  let C_nl : ℕ := C_hub + r
  let C_J : ℕ := C_hub ^ 2 + 576
  let B0 : ℕ := 1 + C_J + C_high + C_nl + C_nl * (1 + K) + 16 + 3 * C_high + (K + 1) * C_nl + 1
  let C_prop : ℕ := C_J + 2 * B0 * (4 * B0 + 3) + 1
  let C_all : ℕ := max C_high (max C_hub (max C_nl (max C_J (max B0 C_prop))))
  obtain ⟨Q_r, hQ_r⟩ :=
    exists_nat_gt (((r : ℚ) ^ 2 * (2 + (K : ℚ) ^ 2) + (C_high : ℚ)) / (b0 * (r : ℚ) / 4))
  obtain ⟨Q_hub, hQ_hub⟩ := exists_nat_gt (4 * ((C_high : ℚ) + 1) / θ)
  obtain ⟨Q_eps, hQ_eps⟩ :=
    exists_nat_gt (((K + C_high + 3 * C_nl + C_J + 100 : ℕ) : ℚ) / S.eps)
  let Q_big : ℕ := max Q0 (max Q_r (max Q_hub (max Q_eps
    (100 * (K + C_high + C_hub + C_nl + C_J + B0 + C_prop + 100)))))
  let I1 : ℕ := max I0_bd (max I_min Q_big)
  let φ : ℕ → ℕ := fun n => n + I1
  have hφ : StrictMono φ := fun a b hab => by dsimp [φ]; omega
  have hslice : ∀ n : ℕ,
      let q := S.q (φ n); let G := S.G (φ n)
      (hubSet G q θ).card ≤ C_all ∧
      (∀ v, (G.neighborFinset v ∩ (lowSet G q \ lightSet G q θ)).card ≤ C_all) ∧
      G.IsIndepSet (lightSet G q θ : Set (Fin (q ^ 2 + q + 2))) ∧
      (∀ l ∈ lightSet G q θ, (G.neighborFinset l ∩ lowSet G q).card ≤ C_all) ∧
      (∀ l ∈ lightSet G q θ, triCount G l ≤ C_all) ∧
      (∀ l ∈ lightSet G q θ, (posPartners G q l).card ≤ C_all) ∧
      (∀ l ∈ lightSet G q θ,
        ((lowSet G q).filter fun w => w ≠ l ∧ codeg G l w = 0).card ≤ C_all) ∧
      (JStar G q θ).card ≤ C_all ∧
      (∀ v ∈ regSet G q, (posPartners G q v).card ≤ C_all) ∧
      (∀ l ∈ lowSet G q,
        (posPartners G q l ∩ (regSet G q ∪ lightSet G q θ)).card ≤ C_all) := by
    intro n
    let i := φ n
    let q := S.q i
    let G := S.G i
    have hfree : C4Free G := (S.ext i).c4free
    have hcard : Fintype.card (Fin (q ^ 2 + q + 2)) = q ^ 2 + q + 2 := Fintype.card_fin _
    have hmax : ∀ v, G.degree v ≤ q + 2 := hmax_deg i
    have hhigh : (highSet G q).card ≤ C_high := hhigh_card i
    have hFpos : Fpos G q ≤ 2 * q + C_high := hFpos_le i
    have hgamma : ∀ u v : Fin (q ^ 2 + q + 2), u ≠ v → ¬ G.Adj u v →
        S.eps * (q : ℚ) ≤ (N4 (addEdge G u v) : ℚ) := fun u v huv hadj => by
      dsimp only [q, G]
      rw [← (by exact_mod_cast (rfl : 4 ^ S.k i = S.q i) : (4 : ℚ) ^ S.k i = (S.q i : ℚ))]
      exact S.hgamma i u v huv hadj
    have hi_ge : I1 ≤ i := by dsimp [i, φ]; omega
    have hq_ge_i : Q_big ≤ q := by
      have h1 : Q_big ≤ i := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hi_ge)
      have h2 : i + 1 ≤ S.k i := S.k_ge i
      have h3 : S.k i ≤ 4 ^ (S.k i) := Nat.le_of_lt (Nat.lt_pow_self (by norm_num))
      exact le_trans h1 (le_trans (by omega) h3)
    have hq_big_100 : 100 * (K + C_high + C_hub + C_nl + C_J + B0 + C_prop + 100) ≤ q :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq_ge_i)))
    have hq0 : Q0 ≤ q := le_trans (le_max_left _ _) hq_ge_i
    have hq_r : (r : ℚ) ^ 2 * (2 + (K : ℚ) ^ 2) + (C_high : ℚ) < b0 * (r : ℚ) / 4 * (q : ℚ) := by
      have h1 : (Q_r : ℚ) ≤ (q : ℚ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hq_ge_i)
      have h2 : ((r : ℚ) ^ 2 * (2 + (K : ℚ) ^ 2) + (C_high : ℚ)) / (b0 * (r : ℚ) / 4) < (q : ℚ) :=
        lt_of_lt_of_le hQ_r h1
      linarith only [(div_lt_iff₀ (by positivity)).mp h2]
    have hq_hub : 4 / θ ≤ (q : ℚ) := by
      have h1 : (Q_hub : ℚ) ≤ (q : ℚ) := by
        exact_mod_cast le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq_ge_i))
      have h2 : 4 * ((C_high : ℚ) + 1) / θ ≤ (q : ℚ) := le_trans hQ_hub.le h1
      have h3 : 4 * ((C_high : ℚ) + 1) ≤ θ * (q : ℚ) := by
        linarith only [(div_le_iff₀ hθ_pos).mp h2]
      exact (div_le_iff₀ hθ_pos).mpr (by linarith [Nat.cast_nonneg (α := ℚ) C_high])
    have hhub_q : (C_high : ℚ) + 1 ≤ θ * (q : ℚ) / 2 := by
      have h1 : (Q_hub : ℚ) ≤ (q : ℚ) := by
        exact_mod_cast le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq_ge_i))
      have h2 : 4 * ((C_high : ℚ) + 1) / θ ≤ (q : ℚ) := le_trans hQ_hub.le h1
      have h3 : 4 * ((C_high : ℚ) + 1) ≤ θ * (q : ℚ) := by
        linarith only [(div_le_iff₀ hθ_pos).mp h2]
      linarith
    have hCq : C_high + 1 ≤ q / 8 := by dsimp only [q] at hq_big_100; omega
    have hhub_card : (hubSet G q θ).card ≤ C_hub := by
      have h1 := c4free_hub_card_le hfree (hubSet G q θ) (lowSet G q) θ hθ_pos
        (fun v hv => (Finset.mem_filter.mp hv).2) 2 C_high (le_trans (lowSet_card_le_Fpos G q)
          hFpos)
        hq_hub (by omega)
      have hnum : 4 * ((2 : ℕ) + 1 : ℚ) ^ 2 / θ ^ 2 = 36 / θ ^ 2 := by push_cast; ring
      rw [hnum] at h1
      have h2 : ((hubSet G q θ).card : ℚ) ≤ (C_hub : ℚ) :=
        le_trans h1 (le_trans (Nat.le_ceil (36 / θ ^ 2))
          (by exact_mod_cast Nat.le_succ (Nat.ceil (36 / θ ^ (2 : ℕ)))))
      exact_mod_cast h2
    have hK_all : ∀ v, deficiency G q v ≤ (K : ℤ) := fun v =>
      le_trans (hK0_bd i (le_trans (le_max_left _ _) hi_ge) v) (by exact_mod_cast le_max_right 1 K0)
    have hnl_all : ∀ v, (G.neighborFinset v ∩ (lowSet G q \ lightSet G q θ)).card ≤ C_nl :=
      nonlight_deg_bounded_le hfree q hcard hmax C_high hhigh hFpos K b0 θ hb0_pos hθ_pos r hr_gt
        hθ_r hq_r
        (fun l hl hdef hdeg hC hcase =>
          hloc q hq0 (Fin (q ^ 2 + q + 2)) G hfree hcard hmax hhigh hFpos hgamma
            l hl hdef θ hθ_pos hθ_le_star hdeg hC hcase)
        hK_all C_hub hhub_card
    have hθ_K : ((K : ℚ) + 2) * θ ≤ 1 / 4 := by
      have h1 : θ ≤ 1 / (8 * ((K : ℚ) + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hK_nn : (0 : ℚ) ≤ (K : ℚ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left h1 (by linarith only [hK_nn] : 0 ≤ (K : ℚ) + 2)
      have h2 : ((K : ℚ) + 2) * (1 / (8 * ((K : ℚ) + 1))) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hK_nn]
      exact le_trans hmul h2
    have hL_indep : G.IsIndepSet (lightSet G q θ : Set (Fin (q ^ 2 + q + 2))) :=
      lightSet_indep_of hfree hcard hmax C_high hhigh hFpos K θ hθ_pos hθ_le_8 hθ_K
        (lightSet G q θ) Subset.rfl (fun _ _ w _ => hK_all w)
        (by dsimp only [q] at hq_big_100; omega) hCq
    have hhub_def : ∀ w ∈ hubSet G q θ, (deficiency G q w : ℚ) ≤ 9 / 16 * (q : ℚ) + 1 := by
      intro w _
      have hi_min : I_min ≤ i := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hi_ge)
      have hdeg := hI_min i hi_min w
      have hdef : (deficiency G q w : ℚ) = (q : ℚ) + 1 - (G.degree w : ℚ) := by
        unfold deficiency; push_cast; ring
      dsimp only [q, G] at hdef
      linarith only [hdeg, hdef]
    have hKC_B0 : K * C_nl ≤ B0 := by
      have h1 : K * C_nl ≤ C_nl * (1 + K) := by
        rw [mul_comm C_nl (1 + K), add_mul, one_mul]; exact Nat.le_add_left _ _
      dsimp only [B0]; omega
    have hJ_le : (JStar G q θ).card ≤ C_J := by
      rw [← JStarOf_lightSet]
      exact JStarOf_card_le hfree hcard C_high hhigh hFpos K θ hθ_pos hθ_le_8
        (lightSet G q θ) Subset.rfl C_nl (fun v _ => hnl_all v)
        (fun w _ => Or.inr (hK_all w)) hhub_def C_hub hhub_card
        (by linarith only [hq_big_100, hKC_B0]) (by linarith only [hq_big_100])
    have hL_bounds : ∀ l ∈ lightSet G q θ,
        (G.neighborFinset l ∩ lowSet G q).card ≤ C_nl ∧
        triCount G l ≤ 16 + C_high + C_nl ∧
        (posPartners G q l).card ≤ 1 + (K + 1) * C_nl + 16 + 3 * C_high ∧
        ((lowSet G q).filter fun w => w ≠ l ∧ codeg G l w = 0).card ≤
          C_nl + (posPartners G q l).card :=
      fun l hl => lightSet_bounds_of hfree hcard hmax C_high hhigh hFpos K θ hθ_pos
        (by linarith) (lightSet G q θ) Subset.rfl hL_indep (fun _ _ w _ => hK_all w)
        C_nl (fun v _ => hnl_all v) (by linarith only [hq_big_100, hKC_B0]) hCq hl
    have hL_def1 : ∀ l ∈ lightSet G q θ, deficiency G q l = 1 := fun l hl =>
      (Finset.mem_filter.mp hl).2.2.1
    have hreg_B0_raw : ∀ x ∈ regSet G q ∪ lightSet G q θ, (posPartners G q x).card ≤ B0 := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxR | hxL
      · have h1 := reg_posPartners_le_of hfree q hcard (lightSet G q θ) hL_def1 hL_indep
          C_high hhigh C_J (by simpa [JStarOf_lightSet] using hJ_le) C_nl (hnl_all x) hxR
        have hsum_le : ∑ y ∈ G.neighborFinset x ∩ (lowSet G q \ lightSet G q θ),
              (1 + (deficiency G q y).toNat) ≤ C_nl * (1 + K) := by
          calc ∑ y ∈ G.neighborFinset x ∩ (lowSet G q \ lightSet G q θ),
                (1 + (deficiency G q y).toNat)
              ≤ ∑ _y ∈ G.neighborFinset x ∩ (lowSet G q \ lightSet G q θ), (1 + K) := by
                refine Finset.sum_le_sum fun y _ => ?_
                have := hK_all y
                omega
            _ = (G.neighborFinset x ∩ (lowSet G q \ lightSet G q θ)).card * (1 + K) := by simp
            _ ≤ C_nl * (1 + K) := Nat.mul_le_mul_right _ (hnl_all x)
        dsimp only [B0]; omega
      · have h1 := (hL_bounds x hxL).2.2.1
        dsimp only [B0]; omega
    have hreg_B0 : ∀ x ∈ regSet G q ∪ lightSet G q θ,
        Disjoint (G.neighborFinset x) (JStarOf G q (lightSet G q θ) ∪ ∅) →
        (posPartners G q x).card ≤ B0 := fun x hx _ => hreg_B0_raw x hx
    have hB0_le_all : B0 ≤ C_all :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hCprop_le_all : C_prop ≤ C_all :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hCJ_le_all : C_J ≤ C_all :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hCnl_le_all : C_nl ≤ C_all :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact le_trans hhub_card (le_trans (le_max_left _ _) (le_max_right _ _))
    · intro v; exact le_trans (hnl_all v) hCnl_le_all
    · exact hL_indep
    · intro l hl; exact le_trans (hL_bounds l hl).1 hCnl_le_all
    · intro l hl
      have h1 := (hL_bounds l hl).2.1
      have h2 : 16 + C_high + C_nl ≤ B0 := by dsimp only [B0]; omega
      exact le_trans h1 (le_trans h2 hB0_le_all)
    · intro l hl
      have h1 := (hL_bounds l hl).2.2.1
      have h2 : 1 + (K + 1) * C_nl + 16 + 3 * C_high ≤ B0 := by dsimp only [B0]; omega
      exact le_trans h1 (le_trans h2 hB0_le_all)
    · intro l hl
      have h1 := (hL_bounds l hl).2.2.1
      have h2 := (hL_bounds l hl).2.2.2
      have h3 : C_nl + (1 + (K + 1) * C_nl + 16 + 3 * C_high) ≤ B0 := by dsimp only [B0]; omega
      exact le_trans h2 (le_trans (Nat.add_le_add_left h1 _) (le_trans h3 hB0_le_all))
    · exact le_trans hJ_le hCJ_le_all
    · intro v hv
      exact le_trans (hreg_B0_raw v (Finset.mem_union_left _ hv)) hB0_le_all
    · intro l hl
      have h1 := propagation hfree q hcard S.eps S.heps_pos hgamma K (lightSet G q θ) hL_def1
        hL_indep ∅ 0 (by simp) C_high hhigh C_J (by simpa [JStarOf_lightSet] using hJ_le) C_nl
        (fun y _ => hnl_all y) B0 (by dsimp only [B0]; omega) hreg_B0
        hl (hK_all l) (by simp) (hnl_all l)
        (by linarith only [hq_big_100]) (by
          have h1 : (Q_eps : ℚ) ≤ (q : ℚ) := by
            exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq_ge_i)))
          have h2 : ((K + C_high + 3 * C_nl + C_J + 100 : ℕ) : ℚ) / S.eps < (q : ℚ) :=
            lt_of_lt_of_le hQ_eps h1
          have h3 := (div_lt_iff₀ S.heps_pos).mp h2
          have h4 : ((K + C_high + 3 * C_nl + C_J + 2 * 0 + 1 : ℕ) : ℚ) <
              ((K + C_high + 3 * C_nl + C_J + 100 : ℕ) : ℚ) := by
            exact_mod_cast (by omega : K + C_high + 3 * C_nl + C_J + 1 < K + C_high + 3 * C_nl +
              C_J + 100)
          linarith only [h3, h4])
      exact le_trans h1 hCprop_le_all
  exact ⟨φ, hφ, ⟨{
    K0 := K
    hK0_pos := hK_pos
    θ := θ
    hθ_pos := hθ_pos
    hθ_small := hθ_small
    b0 := b0
    hb0_pos := hb0_pos
    C := C_all
    hmax_deg := fun n v => hmax_deg (φ n) v
    hhigh_card := fun n => le_trans (hhigh_card (φ n)) (le_max_left _ _)
    hFpos_le := fun n => le_trans (hFpos_le (φ n)) (Nat.add_le_add_left (le_max_left _ _) _)
    hK0 := fun n v => le_trans (hK0_bd (φ n) (by dsimp [φ]; omega) v)
      (by exact_mod_cast (le_max_right 1 K0 : K0 ≤ K))
    hhubs_card := fun n => (hslice n).1
    hnonlight_deg := fun n => (hslice n).2.1
    hlight_indep := fun n => (hslice n).2.2.1
    hlight_low_deg := fun n => (hslice n).2.2.2.1
    hlight_tri := fun n => (hslice n).2.2.2.2.1
    hlight_pos := fun n => (hslice n).2.2.2.2.2.1
    hlight_zero_low := fun n => (hslice n).2.2.2.2.2.2.1
    hJStar_card := fun n => (hslice n).2.2.2.2.2.2.2.1
    hreg_pos := fun n => (hslice n).2.2.2.2.2.2.2.2.1
    hprop := fun n => (hslice n).2.2.2.2.2.2.2.2.2
  }⟩⟩

end Section6

end Erdos60Ws45
