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

/-!
# Deficiency Analysis Part 2 for Erdős Problem 60 Disproof (WS45)

Proves `bounded_local_deficiency`, `growing_deficiency_low_deg`, and Section 5 lemmas.
-/


@[expose] public section

namespace Erdos60Ws45

open SimpleGraph Finset

section Section4

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hgap_case2_aux (K0 C_high q ul dR : ℕ) (eps : ℚ)
    (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hM_q : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 < (q : ℚ))
    (hq2ul : q ≤ 2 * ul)
    (hdich : ul * (dR - ul - 1) ≤ K0 * (q + 1) + 2 * q + C_high) :
    dR - ul - 1 ≤ 2 * K0 + 5 + C_high := by
  by_contra hgt
  push Not at hgt
  have h1 : (2 * K0 + 6 + C_high) * (q / 2) ≤ (dR - ul - 1) * ul := by
    have : q / 2 ≤ ul := by omega
    exact Nat.mul_le_mul (by omega) this
  have h2 : (dR - ul - 1) * ul ≤ K0 * (q + 1) + 2 * q + C_high := by
    rw [Nat.mul_comm]; exact hdich
  have hlt_q2 : K0 * (q + 1) + 2 * q + C_high < (2 * K0 + 6 + C_high) * (q / 2) := by
    have hq_mod : q ≤ 2 * (q / 2) + 1 := by omega
    have hK_q2 : (K0 : ℚ) + 1 + (C_high : ℚ) < (q : ℚ) / 100 := by
      have h4 : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 < (q : ℚ) := by
        calc (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4
            ≤ (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 := by
              exact pow_le_pow_left₀ (by positivity)
                (le_div_self (by positivity) heps_pos heps_lt.le) 4
          _ < (q : ℚ) := hM_q
      have hge1 : 1 ≤ 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) := by
        linarith [Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
      have hpow : 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ≤
          (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 := le_self_pow₀ hge1 (by norm_num)
      linarith only [h4, hpow]
    have hK_nat : K0 + 2 ≤ q / 2 := by
      have : (K0 : ℚ) + 2 < ((q / 2 : ℕ) : ℚ) := by
        have : (q : ℚ) < (((q / 2 : ℕ) : ℚ) + 1) * 2 := by
          exact_mod_cast (by omega : q < (q / 2 + 1) * 2)
        linarith only [hK_q2, this, Nat.cast_nonneg (α := ℚ) C_high]
      exact_mod_cast this.le
    have hq_ge100 : 100 ≤ q := by
      have h1 : (1 : ℚ) ≤ (K0 : ℚ) + 1 + (C_high : ℚ) := by
        linarith only [Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
      exact_mod_cast (by linarith only [hK_q2, h1] : (100 : ℚ) ≤ (q : ℚ))
    have hq2_ge50 : 50 ≤ q / 2 := by omega
    nlinarith only [hq_mod, hK_nat, hq2_ge50]
  omega

private lemma hul_bd_case1_aux (K0 C_high q ul dR : ℕ) (eps θ : ℚ)
    (heps_pos : 0 < eps) (heps_lt : eps < 1) (hθ_18 : θ ≤ 1 / 8)
    (hM_q : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 < (q : ℚ))
    (hul : 2 * ul < q)
    (hdR_ge : (1 - θ) * (q : ℚ) - (K0 : ℚ) - (C_high : ℚ) ≤ (dR : ℚ))
    (hdich : ul * (dR - ul - 1) ≤ K0 * (q + 1) + 2 * q + C_high) :
    ul ≤ 4 * (K0 + 3) + C_high := by
  have hKC_lt : (K0 : ℚ) + 1 + (C_high : ℚ) < (q : ℚ) / 100 := by
    have h4 : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 < (q : ℚ) := by
      calc (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4
          ≤ (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 := by
            have hle : 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ≤
                10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps :=
              le_div_self (by positivity) heps_pos heps_lt.le
            exact pow_le_pow_left₀ (by positivity) hle 4
        _ < (q : ℚ) := hM_q
    have hge1 : 1 ≤ 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) := by
      linarith [Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
    have hpow : 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ≤
        (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 := le_self_pow₀ hge1 (by norm_num)
    linarith only [h4, hpow]
  have hgap : q / 4 ≤ dR - ul - 1 := by
    have h1 : (q : ℚ) / 4 ≤ (dR : ℚ) - (ul : ℚ) - 1 := by
      have hul_q2 : (2 * ul : ℚ) ≤ (q : ℚ) := by exact_mod_cast (by omega : 2 * ul ≤ q)
      have hul_q : (ul : ℚ) ≤ (q : ℚ) / 2 := by linarith only [hul_q2]
      have hKC_q : ((K0 : ℚ) + (C_high : ℚ) + 1) ≤ (q : ℚ) / 8 := by linarith only [hKC_lt]
      have h78 : (7 / 8 : ℚ) * (q : ℚ) ≤ (1 - θ) * (q : ℚ) := by
        nlinarith only [hθ_18, Nat.cast_nonneg (α := ℚ) q]
      linarith only [hdR_ge, hul_q, hKC_q, h78]
    have hdiv4 : ((q / 4 : ℕ) : ℚ) ≤ (q : ℚ) / 4 := by
      have h : (q / 4) * 4 ≤ q := Nat.div_mul_le_self q 4
      have hq4 : ((q / 4 : ℕ) : ℚ) * 4 ≤ (q : ℚ) := by exact_mod_cast h
      linarith only [hq4]
    have hul_le_dR : ul + 1 + q / 4 ≤ dR := by
      have : ((q / 4 : ℕ) : ℤ) + (ul : ℤ) + 1 ≤ (dR : ℤ) := by
        exact_mod_cast
          (by linarith only [h1, hdiv4] : ((q / 4 : ℕ) : ℚ) + (ul : ℚ) + 1 ≤ (dR : ℚ))
      omega
    omega
  have hmul : ul * (q / 4) ≤ K0 * (q + 1) + 2 * q + C_high :=
    le_trans (Nat.mul_le_mul_left ul hgap) hdich
  have hq4_pos : 0 < q / 4 := by
    have : (100 : ℚ) < (q : ℚ) := by
      have : (1 : ℚ) ≤ (K0 : ℚ) + 1 + (C_high : ℚ) := by
        linarith only [Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
      linarith only [hKC_lt, this]
    have : 100 ≤ q := by exact_mod_cast this.le
    omega
  have hKC_nat : K0 + C_high + 2 ≤ q / 4 := by
    have hle1 : (K0 : ℚ) + (C_high : ℚ) + 2 ≤ (q : ℚ) / 4 - 1 := by linarith only [hKC_lt]
    have hdiv4' : (q : ℚ) / 4 - 1 < ((q / 4 : ℕ) : ℚ) := by
      have : q < (q / 4 + 1) * 4 := by omega
      have : (q : ℚ) < (((q / 4 : ℕ) : ℚ) + 1) * 4 := by exact_mod_cast this
      linarith only [this]
    have hle2 : ((K0 + C_high + 2 : ℕ) : ℚ) ≤ ((q / 4 : ℕ) : ℚ) := by
      push_cast; linarith only [hle1, hdiv4']
    exact_mod_cast hle2
  have hmul2 : ul * (q / 4) ≤ (4 * (K0 + 3) + C_high) * (q / 4) := by
    have hq_mod : q ≤ 4 * (q / 4) + 3 := by omega
    have hrem : 4 * K0 + 6 + C_high ≤ 4 * (q / 4) := by omega
    have h1 : K0 * (q + 1) + 2 * q + C_high ≤
        K0 * (4 * (q / 4) + 4) + 2 * (4 * (q / 4) + 3) + C_high := by
      nlinarith only [hq_mod]
    have h2 : K0 * (4 * (q / 4) + 4) + 2 * (4 * (q / 4) + 3) + C_high =
        (4 * K0 + 8) * (q / 4) + (4 * K0 + 6 + C_high) := by ring
    have h3 : (4 * K0 + 8) * (q / 4) + (4 * K0 + 6 + C_high) ≤
        (4 * (K0 + 3) + C_high) * (q / 4) := by
      nlinarith only [hrem]
    exact le_trans hmul (le_trans h1 (le_trans h2.le h3))
  exact Nat.le_of_mul_le_mul_right hmul2 hq4_pos

private lemma hm_lt_t2_bounded_aux (m K0 C_high q t F1 : ℕ) (eps α θ : ℚ)
    (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hM_q : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 < (q : ℚ))
    (hF1_K : F1 + 1 ≤ K0) (hα_le_one : α ≤ 1) (hθ_K0 : (K0 : ℚ) * θ ≤ 1 / 2)
    (hm_hi : (m : ℚ) ≤ ((F1 : ℚ) + α) * (q : ℚ) + (K0 : ℚ) * θ * (q : ℚ) + (K0 : ℚ) + (C_high : ℚ))
    (hq_pos : 0 < q) (ht_lo : q ^ 3 / 4 ≤ t ^ 4) (ht_pos : 0 < t) :
    (m : ℚ) < (t : ℚ) ^ 2 := by
  have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
  have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
  have h4_noeps : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 < (q : ℚ) := by
    have hnn : 0 ≤ 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) := by linarith only [hK0_nn, hC_nn]
    calc (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4
        ≤ (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 :=
          pow_le_pow_left₀ hnn (le_div_self hnn heps_pos heps_lt.le) 4
      _ < (q : ℚ) := hM_q
  have hX_ge1 : (1 : ℚ) ≤ 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) := by linarith only [hK0_nn, hC_nn]
  have hX_lt_q : 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) < (q : ℚ) :=
    lt_of_le_of_lt (le_self_pow₀ hX_ge1 (by norm_num)) h4_noeps
  have hm_le : (m : ℚ) ≤ ((K0 : ℚ) + 2) * (q : ℚ) := by
    have hF1_Kq : (F1 : ℚ) + 1 ≤ (K0 : ℚ) := by exact_mod_cast hF1_K
    have h1 : (K0 : ℚ) + (C_high : ℚ) ≤ (q : ℚ) / 2 := by linarith only [hX_lt_q, hK0_nn, hC_nn]
    have hq_nn : (0 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pos.le
    have hcoeff : (F1 : ℚ) + α + (K0 : ℚ) * θ ≤ (K0 : ℚ) + 1 / 2 := by
      linarith only [hF1_Kq, hα_le_one, hθ_K0]
    have hmul : ((F1 : ℚ) + α + (K0 : ℚ) * θ) * (q : ℚ) ≤ ((K0 : ℚ) + 1 / 2) * (q : ℚ) :=
      mul_le_mul_of_nonneg_right hcoeff hq_nn
    linarith only [hm_hi, hmul, h1]
  have ht4 : (q : ℚ) ^ 3 / 4 - 1 ≤ (t : ℚ) ^ 4 := by
    have hdiv : (q : ℚ) ^ 3 / 4 - 1 ≤ ((q ^ 3 / 4 : ℕ) : ℚ) := by
      have := Nat.lt_div_mul_add (a := q ^ 3) (b := 4) (by omega)
      have hq3 : (q : ℚ) ^ 3 < ((q ^ 3 / 4 : ℕ) : ℚ) * 4 + 4 := by exact_mod_cast this
      linarith only [hq3]
    have ht4_q : ((q ^ 3 / 4 : ℕ) : ℚ) ≤ (t : ℚ) ^ 4 := by exact_mod_cast ht_lo
    linarith only [hdiv, ht4_q]
  have hm2_lt : ((K0 : ℚ) + 2) ^ 2 * (q : ℚ) ^ 2 < (t : ℚ) ^ 4 := by
    have hK_q : 8 * ((K0 : ℚ) + 2) ^ 2 < (q : ℚ) := by
      have hK2 : (K0 : ℚ) + 2 ≤ 2 * ((K0 : ℚ) + 1 + (C_high : ℚ)) := by
        linarith only [hK0_nn, hC_nn]
      have hsq : ((K0 : ℚ) + 2) ^ 2 ≤ 4 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 := by
        have h1 : ((K0 : ℚ) + 2) ^ 2 ≤ (2 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hK0_nn]) hK2 2
        linarith only [h1]
      have hsq_X : 32 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 ≤
          (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 2 := by
        have : 0 ≤ ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 := sq_nonneg _
        linarith only [this]
      have hX2_X4 : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 2 ≤
          (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 := by
        have h2 : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 2 * 1 ≤
            (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 2 *
            (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hX_ge1]) (sq_nonneg _)
        linarith only [h2]
      linarith only [hsq, hsq_X, hX2_X4, h4_noeps]
    have hq_pos_q : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_pos
    have hq3_big : 8 * ((K0 : ℚ) + 2) ^ 2 * (q : ℚ) ^ 2 < (q : ℚ) ^ 3 := by
      have h1 := mul_lt_mul_of_pos_right hK_q (pow_pos hq_pos_q 2)
      linarith only [h1]
    have h1_lt : (1 : ℚ) ≤ ((K0 : ℚ) + 2) ^ 2 * (q : ℚ) ^ 2 := by
      have hK1 : (1 : ℚ) ≤ (K0 : ℚ) + 2 := by linarith only [hK0_nn]
      have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pos
      have hsq1 : (1 : ℚ) ≤ ((K0 : ℚ) + 2) ^ 2 := one_le_pow₀ hK1
      have hsq2 : (1 : ℚ) ≤ (q : ℚ) ^ 2 := one_le_pow₀ hq1
      nlinarith only [hsq1, hsq2]
    linarith only [hq3_big, ht4, h1_lt]
  have ht2_pos : 0 < (t : ℚ) ^ 2 := pow_pos (by exact_mod_cast ht_pos) 2
  have hm_sq : (m : ℚ) ^ 2 < ((t : ℚ) ^ 2) ^ 2 := by
    have hm_nn : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg _
    have hm2_le : (m : ℚ) ^ 2 ≤ ((K0 : ℚ) + 2) ^ 2 * (q : ℚ) ^ 2 := by
      have h1 : (m : ℚ) ^ 2 ≤ (((K0 : ℚ) + 2) * (q : ℚ)) ^ 2 :=
        pow_le_pow_left₀ hm_nn hm_le 2
      linarith only [h1,
        show (((K0 : ℚ) + 2) * (q : ℚ)) ^ 2 = ((K0 : ℚ) + 2) ^ 2 * (q : ℚ) ^ 2 by ring]
    linarith only [hm2_le, hm2_lt]
  nlinarith only [hm_sq, ht2_pos, Nat.cast_nonneg (α := ℚ) m]

private lemma hnh_small_bounded_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q k : ℕ}
    (hfree : C4Free G) (hmax : ∀ v, G.degree v ≤ q + 2)
    {l : V} (hl : l ∈ lowSet G q) (hfl_eq : deficiency G q l = (k : ℤ))
    (t : ℕ) (T_small : Finset V) (hT_small : ∀ v ∈ T_small, mv G q l v < t) :
    ∑ v ∈ T_small \ highSet G q, ((mv G q l v).choose 2 : ℚ) ≤
      (∑ v : V, ((Dv G q l v).choose 2 : ℚ)) +
      ((k : ℚ) + 1) * (∑ v : V, RL G q l v) +
      (∑ v ∈ Finset.univ \ highSet G q, (RL G q l v) ^ 2) / 2 +
      (t : ℚ) * (∑ v : V, RN G q l v) := by
  have heach : ∀ v ∈ T_small \ highSet G q, ((mv G q l v).choose 2 : ℚ) ≤
      ((Dv G q l v).choose 2 : ℚ) + ((k : ℚ) + 1) * RL G q l v +
      (RL G q l v) ^ 2 / 2 + (t : ℚ) * RN G q l v := by
    intro v hv
    rw [mem_sdiff] at hv
    have hbd := mv_choose_two_le_no_bv hfree hmax hl hv.2
    have hk_toNat : (deficiency G q l).toNat = k := by
      rw [hfl_eq]; exact Int.toNat_natCast k
    rw [hk_toNat] at hbd
    have hRL0 : 0 ≤ RL G q l v := Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hRN0 : 0 ≤ RN G q l v := Finset.sum_nonneg fun _ _ => le_max_left _ _
    have hRL_sq : RL G q l v * (RL G q l v - 1) / 2 ≤ (RL G q l v) ^ 2 / 2 := by nlinarith
    have hEv_bd : EvNoBv G q l v ≤ (t : ℚ) * RN G q l v := by
      unfold EvNoBv
      split_ifs with hle
      · exact mul_nonneg (Nat.cast_nonneg _) hRN0
      · have hlt : (Dv G q l v : ℚ) + RL G q l v < (mv G q l v : ℚ) := lt_of_not_ge hle
        have hvt : (mv G q l v : ℚ) ≤ (t : ℚ) := by
          exact_mod_cast (hT_small v hv.1).le
        have h1 : ((mv G q l v : ℚ) + (Dv G q l v : ℚ) + RL G q l v) / 2 ≤ (t : ℚ) := by
          linarith only [hvt, hlt]
        have h2 := mul_le_mul_of_nonneg_right h1 hRN0
        linarith only [h2,
          show ((mv G q l v : ℚ) + (Dv G q l v : ℚ) + RL G q l v) * RN G q l v / 2 =
            (((mv G q l v : ℚ) + (Dv G q l v : ℚ) + RL G q l v) / 2) * RN G q l v by ring]
    linarith only [hbd, hRL_sq, hEv_bd]
  calc ∑ v ∈ T_small \ highSet G q, ((mv G q l v).choose 2 : ℚ)
      ≤ ∑ v ∈ T_small \ highSet G q, (((Dv G q l v).choose 2 : ℚ) +
          ((k : ℚ) + 1) * RL G q l v + (RL G q l v) ^ 2 / 2 + (t : ℚ) * RN G q l v) :=
        Finset.sum_le_sum heach
    _ = (∑ v ∈ T_small \ highSet G q, ((Dv G q l v).choose 2 : ℚ)) +
        ((k : ℚ) + 1) * (∑ v ∈ T_small \ highSet G q, RL G q l v) +
        (∑ v ∈ T_small \ highSet G q, (RL G q l v) ^ 2) / 2 +
        (t : ℚ) * (∑ v ∈ T_small \ highSet G q, RN G q l v) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    _ ≤ _ := by
        have h1 : ∑ v ∈ T_small \ highSet G q, ((Dv G q l v).choose 2 : ℚ) ≤
            ∑ v : V, ((Dv G q l v).choose 2 : ℚ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
        have h2 : ∑ v ∈ T_small \ highSet G q, RL G q l v ≤ ∑ v : V, RL G q l v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
            le_max_left _ _
        have h3 : ∑ v ∈ T_small \ highSet G q, (RL G q l v) ^ 2 ≤
            ∑ v ∈ Finset.univ \ highSet G q, (RL G q l v) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun v hv => by rw [mem_sdiff] at hv ⊢; exact ⟨Finset.mem_univ v, hv.2⟩)
            (fun _ _ _ => sq_nonneg _)
        have h4 : ∑ v ∈ T_small \ highSet G q, RN G q l v ≤ ∑ v : V, RN G q l v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
            le_max_left _ _
        have hk0 : 0 ≤ (k : ℚ) + 1 := by positivity
        have ht0 : 0 ≤ (t : ℚ) := Nat.cast_nonneg _
        linarith [mul_le_mul_of_nonneg_left h2 hk0, mul_le_mul_of_nonneg_left h4 ht0]

private lemma hDv_sum_bounded_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q k F1 : ℕ}
    (hfree : C4Free G) (hmax : ∀ v, G.degree v ≤ q + 2) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (C_high : ℕ) (hhigh : (highSet G q).card ≤ C_high)
    (K0 : ℕ) (eps θ α : ℚ) (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hθ_pos : 0 < θ) (hθ_18 : θ ≤ 1 / 8)
    (hM_q : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 < (q : ℚ))
    {l : V} (hl : l ∈ lowSet G q) (hfl_eq : deficiency G q l = (k : ℤ))
    (hk_le : k ≤ K0) (hF1_add : F1 + 1 = k)
    (hδ : ((G.neighborFinset l ∩ lowSet G q).card : ℚ) ≤ θ * (q : ℚ))
    (hC : (cfPos G q l : ℚ) ≤ (K0 : ℚ) * θ * (q : ℚ))
    (hα_def : α = 2 * (triCount G l : ℚ) / (q : ℚ))
    (h2tri_le_deg : 2 * triCount G l ≤ G.degree l) (hdeg_le_q : G.degree l ≤ q)
    (hq_pos : 0 < (q : ℚ)) :
    ∑ v : V, ((Dv G q l v).choose 2 : ℚ) ≤
      ((q : ℚ) ^ 2 * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α)) +
      ((K0 : ℚ) ^ 2 * θ * (q : ℚ) ^ 2 + 10 * ((K0 : ℚ) + 1) ^ 2 * (q : ℚ)) := by
  have h1 := sum_Dv_choose_two_le q hmax hcard hl
  have h1_q : ∑ v : V, ((Dv G q l v).choose 2 : ℚ) ≤
      (((q : ℚ) ^ 2 + (k : ℚ)) * ((F1.choose 2 : ℕ) : ℚ)) +
      (F1 : ℚ) * (((posPartners G q l).card : ℚ) + 2 * (triCount G l : ℚ) * ((q : ℚ) + 2)) +
      (k : ℚ) * (((G.neighborFinset l ∩ lowSet G q).card : ℚ) * (q : ℚ)) := by
    have hk_toNat : (deficiency G q l).toNat = k := by
      rw [hfl_eq]; exact Int.toNat_natCast k
    have hkm1 : k - 1 = F1 := by omega
    rw [hk_toNat, hkm1] at h1
    exact_mod_cast h1
  rw [choose_two_cast F1] at h1_q
  have hαq : 2 * (triCount G l : ℚ) = α * (q : ℚ) := by rw [hα_def]; field_simp
  have hPl_le : ((posPartners G q l).card : ℚ) ≤ 2 * ((K0 : ℚ) + 1) * (q : ℚ) := by
    have hhi := (posPartners_low_card_bounds hfree q hmax hcard hl).2
    rw [hfl_eq] at hhi
    have hhi_q : ((posPartners G q l).card : ℚ) ≤
        ((k : ℚ) - 1) * (q : ℚ) + (k : ℚ) + (cf G q l : ℚ) +
          2 * (triCount G l : ℚ) + ((highSet G q).card : ℚ) := by
      have hhi_q0 : ((posPartners G q l).card : ℚ) ≤
          (((k : ℤ) - 1 : ℤ) : ℚ) * (q : ℚ) + (k : ℚ) + (cf G q l : ℚ) +
            2 * (triCount G l : ℚ) + ((highSet G q).card : ℚ) := by
        exact_mod_cast hhi
      push_cast at hhi_q0
      exact hhi_q0
    have hcf_q : (cf G q l : ℚ) ≤ (K0 : ℚ) * θ * (q : ℚ) :=
      le_trans (by exact_mod_cast cf_le_cfPos G q l) hC
    have hhigh_q : ((highSet G q).card : ℚ) ≤ (C_high : ℚ) := by exact_mod_cast hhigh
    have hk_q : (k : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hk_le
    have h2tri_q : 2 * (triCount G l : ℚ) ≤ (q : ℚ) := by
      exact_mod_cast le_trans h2tri_le_deg hdeg_le_q
    have hK_C : (K0 : ℚ) + (C_high : ℚ) ≤ (q : ℚ) := by
      have h4 : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 < (q : ℚ) := by
        calc (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4
            ≤ (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 :=
              pow_le_pow_left₀ (by positivity) (le_div_self (by positivity) heps_pos
                heps_lt.le) 4
          _ < (q : ℚ) := hM_q
      have hX_ge1 : (1 : ℚ) ≤ 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) := by
        linarith only [Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
      have hX_pow : 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ≤
          (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 := le_self_pow₀ hX_ge1 (by norm_num)
      linarith only [h4, hX_pow, Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
    nlinarith only [hhi_q, hcf_q, hhigh_q, hk_q, h2tri_q, hK_C,
      Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k, hθ_pos, hθ_18,
      Nat.cast_nonneg (α := ℚ) K0]
  have hF1_le : (F1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast (by omega : F1 ≤ K0)
  have hk_q : (k : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hk_le
  have hK_C2 : (K0 : ℚ) + (C_high : ℚ) ≤ (q : ℚ) := by
    have h4 : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 < (q : ℚ) := by
      calc (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4
          ≤ (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (le_div_self (by positivity) heps_pos
              heps_lt.le) 4
        _ < (q : ℚ) := hM_q
    have hX_ge1 : (1 : ℚ) ≤ 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) := by
      linarith only [Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
    have hX_pow : 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ≤
        (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 := le_self_pow₀ hX_ge1 (by norm_num)
    linarith only [h4, hX_pow, Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
  have h2tri_q : 2 * (triCount G l : ℚ) ≤ (q : ℚ) := by
    exact_mod_cast le_trans h2tri_le_deg hdeg_le_q
  have h_t1 : ((q : ℚ) ^ 2 + (k : ℚ)) * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2) ≤
      (q : ℚ) ^ 2 * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2) + ((K0 : ℚ) + 1) ^ 2 * (q : ℚ) := by
    have hF1_nn : (0 : ℚ) ≤ (F1 : ℚ) := Nat.cast_nonneg _
    have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
    have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    have h_f1 : (F1 : ℚ) * ((F1 : ℚ) - 1) / 2 ≤ (K0 : ℚ) ^ 2 / 2 := by
      nlinarith only [hF1_le, hF1_nn, hK0_nn]
    have hF1_ge0 : 0 ≤ (F1 : ℚ) * ((F1 : ℚ) - 1) / 2 := by
      rcases eq_or_ne F1 0 with rfl | hne
      · norm_num
      · have : (1 : ℚ) ≤ (F1 : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        positivity
    have h_kK0 : (k : ℚ) * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2) ≤ (K0 : ℚ) * ((K0 : ℚ) ^ 2 / 2) :=
      mul_le_mul hk_q h_f1 hF1_ge0 hK0_nn
    have h_K0q : (K0 : ℚ) ≤ (q : ℚ) := by linarith only [hK_C2, hC_nn]
    have h_K03 : (K0 : ℚ) * ((K0 : ℚ) ^ 2 / 2) ≤ ((K0 : ℚ) + 1) ^ 2 * (q : ℚ) := by
      have h1 : (K0 : ℚ) ^ 2 / 2 ≤ ((K0 : ℚ) + 1) ^ 2 := by nlinarith only [hK0_nn]
      have h2 : (K0 : ℚ) * ((K0 : ℚ) ^ 2 / 2) ≤ (q : ℚ) * ((K0 : ℚ) + 1) ^ 2 :=
        mul_le_mul h_K0q h1 (by positivity) (by positivity)
      linarith only [h2]
    linarith only [h_kK0, h_K03,
      show ((q : ℚ) ^ 2 + (k : ℚ)) * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2) =
        (q : ℚ) ^ 2 * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2) +
        (k : ℚ) * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2) by ring]
  have h_t2 : (F1 : ℚ) * ((posPartners G q l).card : ℚ) ≤ 2 * ((K0 : ℚ) + 1) ^ 2 * (q : ℚ) := by
    have hF1_nn : (0 : ℚ) ≤ (F1 : ℚ) := Nat.cast_nonneg _
    have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
    nlinarith only [hF1_le, hPl_le, hF1_nn, hq_nn]
  have h_t3 : (F1 : ℚ) * (2 * (triCount G l : ℚ) * ((q : ℚ) + 2)) ≤
      (q : ℚ) ^ 2 * ((F1 : ℚ) * α) + 2 * ((K0 : ℚ) + 1) ^ 2 * (q : ℚ) := by
    have h1 : 2 * (triCount G l : ℚ) * ((q : ℚ) + 2) =
        α * (q : ℚ) ^ 2 + 2 * (2 * (triCount G l : ℚ)) := by
      rw [hαq]; ring
    rw [h1]
    have hF1_nn : (0 : ℚ) ≤ (F1 : ℚ) := Nat.cast_nonneg _
    have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
    have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
    have h_fa : (F1 : ℚ) * (α * (q : ℚ) ^ 2) = (q : ℚ) ^ 2 * ((F1 : ℚ) * α) := by ring
    have h_f2 : (F1 : ℚ) * (2 * (2 * (triCount G l : ℚ))) ≤
        2 * ((K0 : ℚ) + 1) ^ 2 * (q : ℚ) := by
      have h1' : 2 * (2 * (triCount G l : ℚ)) ≤ 2 * (q : ℚ) := by linarith only [h2tri_q]
      have h2' := mul_le_mul hF1_le h1' (by positivity) hK0_nn
      have h3' : (K0 : ℚ) * (2 * (q : ℚ)) ≤ 2 * ((K0 : ℚ) + 1) ^ 2 * (q : ℚ) := by
        have : (K0 : ℚ) ≤ ((K0 : ℚ) + 1) ^ 2 := by nlinarith only [hK0_nn]
        nlinarith only [this, hq_nn]
      linarith only [h2', h3']
    linarith only [h_fa, h_f2,
      show (F1 : ℚ) * (α * (q : ℚ) ^ 2 + 2 * (2 * (triCount G l : ℚ))) =
        (F1 : ℚ) * (α * (q : ℚ) ^ 2) + (F1 : ℚ) * (2 * (2 * (triCount G l : ℚ))) by ring]
  have h_t4 : (k : ℚ) * (((G.neighborFinset l ∩ lowSet G q).card : ℚ) * (q : ℚ)) ≤
      (K0 : ℚ) ^ 2 * θ * (q : ℚ) ^ 2 := by
    have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
    have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
    have hK0_1 : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast (by omega : 1 ≤ K0)
    have hK0_sq : (K0 : ℚ) ≤ (K0 : ℚ) ^ 2 := by nlinarith only [hK0_1]
    have h1 : (k : ℚ) * (((G.neighborFinset l ∩ lowSet G q).card : ℚ) * (q : ℚ)) ≤
        (K0 : ℚ) * (θ * (q : ℚ) * (q : ℚ)) :=
      mul_le_mul hk_q (mul_le_mul_of_nonneg_right hδ hq_nn)
        (mul_nonneg (Nat.cast_nonneg _) hq_nn) hK0_nn
    have h2 : (K0 : ℚ) * (θ * (q : ℚ) ^ 2) ≤ (K0 : ℚ) ^ 2 * (θ * (q : ℚ) ^ 2) :=
      mul_le_mul_of_nonneg_right hK0_sq (by positivity)
    linarith only [h1, h2,
      show (K0 : ℚ) * (θ * (q : ℚ) * (q : ℚ)) = (K0 : ℚ) * (θ * (q : ℚ) ^ 2) by ring,
      show (K0 : ℚ) ^ 2 * (θ * (q : ℚ) ^ 2) = (K0 : ℚ) ^ 2 * θ * (q : ℚ) ^ 2 by ring]
  linarith only [h1_q, h_t1, h_t2, h_t3, h_t4,
    show 0 ≤ ((K0 : ℚ) + 1) ^ 2 * (q : ℚ) by positivity,
    show (q : ℚ) ^ 2 * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) =
      (q : ℚ) ^ 2 * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2) + (q : ℚ) ^ 2 * ((F1 : ℚ) * α) by ring,
    show (F1 : ℚ) * (((posPartners G q l).card : ℚ) +
        2 * (triCount G l : ℚ) * ((q : ℚ) + 2)) =
      (F1 : ℚ) * ((posPartners G q l).card : ℚ) +
        (F1 : ℚ) * (2 * (triCount G l : ℚ) * ((q : ℚ) + 2)) by ring]

private lemma hRL_sum_bounded_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q k : ℕ}
    (hfree : C4Free G) (hmax : ∀ v, G.degree v ≤ q + 2) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (C_high : ℕ) (hhigh : (highSet G q).card ≤ C_high) (hFpos : Fpos G q ≤ 2 * q + C_high)
    (K0 : ℕ) (θ : ℚ) (_hθ_pos : 0 < θ) (hθ_18 : θ ≤ 1 / 8)
    {l : V} (hfl_eq : deficiency G q l = (k : ℤ))
    (hk_le : k ≤ K0)
    (hδ : ((G.neighborFinset l ∩ lowSet G q).card : ℚ) ≤ θ * (q : ℚ))
    (hC : (cfPos G q l : ℚ) ≤ (K0 : ℚ) * θ * (q : ℚ))
    (hq1 : 1 ≤ q) :
    ∑ v : V, RL G q l v ≤
      (K0 : ℚ) * θ * (q : ℚ) ^ 2 + 5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) * (q : ℚ) := by
  have h1 := sum_RL_le hfree q hmax hcard l
  have hFpos_q : (Fpos G q : ℚ) ≤ 2 * (q : ℚ) + (C_high : ℚ) := by exact_mod_cast hFpos
  have hhigh_q : ((highSet G q).card : ℚ) ≤ (C_high : ℚ) := by exact_mod_cast hhigh
  have hk_q : (k : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hk_le
  rw [hfl_eq, Int.toNat_natCast] at h1
  have hδ_le_q : ((G.neighborFinset l ∩ lowSet G q).card : ℚ) ≤ (q : ℚ) := by
    have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
    nlinarith only [hδ, hθ_18, hq_nn]
  have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
  have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
  have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
  have hq1_q : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq1
  have ht1 : (q : ℚ) * (cfPos G q l : ℚ) ≤ (K0 : ℚ) * θ * (q : ℚ) ^ 2 := by
    have ha : (q : ℚ) * (cfPos G q l : ℚ) ≤ (q : ℚ) * ((K0 : ℚ) * θ * (q : ℚ)) :=
      mul_le_mul_of_nonneg_left hC hq_nn
    linarith only [ha,
      show (q : ℚ) * ((K0 : ℚ) * θ * (q : ℚ)) = (K0 : ℚ) * θ * (q : ℚ) ^ 2 by ring]
  have ht2 : (cfPos G q l : ℚ) ≤ (K0 : ℚ) * (q : ℚ) := by
    have ha : θ ≤ 1 := by linarith only [hθ_18]
    have h1' : (K0 : ℚ) * θ * (q : ℚ) ≤ (K0 : ℚ) * 1 * (q : ℚ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hK0_nn) hq_nn
    linarith only [hC, h1']
  have ht3 : (k : ℚ) * ((G.neighborFinset l ∩ lowSet G q).card : ℚ) ≤ (K0 : ℚ) * (q : ℚ) :=
    mul_le_mul hk_q hδ_le_q (Nat.cast_nonneg _) hK0_nn
  have ht4 : (Fpos G q : ℚ) ≤ 2 * (q : ℚ) + (C_high : ℚ) * (q : ℚ) := by
    have hb : (C_high : ℚ) ≤ (C_high : ℚ) * (q : ℚ) := le_mul_of_one_le_right hC_nn hq1_q
    linarith only [hFpos_q, hb]
  have ht5 : ((G.neighborFinset l ∩ lowSet G q).card : ℚ) * ((highSet G q).card : ℚ) ≤
      (C_high : ℚ) * (q : ℚ) := by
    have := mul_le_mul hδ_le_q hhigh_q (Nat.cast_nonneg _) hq_nn
    linarith only [this]
  have hrem : (K0 : ℚ) * (q : ℚ) + (K0 : ℚ) * (q : ℚ) +
      (2 * (q : ℚ) + (C_high : ℚ) * (q : ℚ)) + (C_high : ℚ) * (q : ℚ) ≤
      5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) * (q : ℚ) := by
    nlinarith only [hK0_nn, hC_nn, hq_nn]
  linarith only [h1, ht1, ht2, ht3, ht4, ht5, hrem]

private lemma hRL_sq_bounded_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q k : ℕ}
    (hfree : C4Free G) (hmax : ∀ v, G.degree v ≤ q + 2) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (C_high : ℕ) (hFpos : Fpos G q ≤ 2 * q + C_high)
    (K0 : ℕ) (hK0_pos : 1 ≤ K0) (θ : ℚ) (hθ_pos : 0 < θ) (hθ_18 : θ ≤ 1 / 8)
    {l : V} (hfl_eq : deficiency G q l = (k : ℤ))
    (hk_le : k ≤ K0)
    (hδ : ((G.neighborFinset l ∩ lowSet G q).card : ℚ) ≤ θ * (q : ℚ))
    (hC : (cfPos G q l : ℚ) ≤ (K0 : ℚ) * θ * (q : ℚ))
    (hRL_sum : ∑ v : V, RL G q l v ≤
      (K0 : ℚ) * θ * (q : ℚ) ^ 2 + 5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) * (q : ℚ))
    (_hK_C_bd : (K0 : ℚ) + (C_high : ℚ) ≤ (q : ℚ)) :
    ∑ v ∈ Finset.univ \ highSet G q, (RL G q l v) ^ 2 ≤
      4 * ((K0 : ℚ) + 1) ^ 2 * θ * (q : ℚ) ^ 2 +
      10 * ((K0 : ℚ) + 1 + (C_high : ℚ)) * (q : ℚ) := by
  have h1 := sum_RL_sq_le hfree q hmax hcard l
  have hFpos_q : (Fpos G q : ℚ) ≤ 2 * (q : ℚ) + (C_high : ℚ) := by exact_mod_cast hFpos
  have hk_q : (k : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hk_le
  have hθ2 : θ ^ 2 ≤ θ := by nlinarith only [hθ_pos, hθ_18]
  rw [hfl_eq, Int.toNat_natCast] at h1
  have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
  have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
  have hk_nn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg _
  have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
  have hδ_nn : (0 : ℚ) ≤ ((G.neighborFinset l ∩ lowSet G q).card : ℚ) := Nat.cast_nonneg _
  have hK0_1 : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hK0_pos
  have hδ2 : 2 * ((G.neighborFinset l ∩ lowSet G q).card : ℚ) ^ 2 ≤ 2 * θ * (q : ℚ) ^ 2 := by
    have hsq : ((G.neighborFinset l ∩ lowSet G q).card : ℚ) ^ 2 ≤ (θ * (q : ℚ)) ^ 2 :=
      pow_le_pow_left₀ hδ_nn hδ 2
    have hq2 : (θ * (q : ℚ)) ^ 2 ≤ θ * (q : ℚ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hθ2 (sq_nonneg (q : ℚ))
      linarith only [this, show (θ * (q : ℚ)) ^ 2 = θ ^ 2 * (q : ℚ) ^ 2 by ring]
    linarith only [hsq, hq2]
  have hcf2 : (cfPos G q l : ℚ) ^ 2 ≤ (K0 : ℚ) ^ 2 * θ * (q : ℚ) ^ 2 := by
    have hsq : (cfPos G q l : ℚ) ^ 2 ≤ ((K0 : ℚ) * θ * (q : ℚ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hC 2
    have hθq2 : θ ^ 2 * ((K0 : ℚ) ^ 2 * (q : ℚ) ^ 2) ≤ θ * ((K0 : ℚ) ^ 2 * (q : ℚ) ^ 2) :=
      mul_le_mul_of_nonneg_right hθ2 (by positivity)
    linarith only [hsq, hθq2,
      show ((K0 : ℚ) * θ * (q : ℚ)) ^ 2 = θ ^ 2 * ((K0 : ℚ) ^ 2 * (q : ℚ) ^ 2) by ring,
      show θ * ((K0 : ℚ) ^ 2 * (q : ℚ) ^ 2) = (K0 : ℚ) ^ 2 * θ * (q : ℚ) ^ 2 by ring]
  have hcross : 2 * ((G.neighborFinset l ∩ lowSet G q).card : ℚ) *
      ((k : ℚ) * ((G.neighborFinset l ∩ lowSet G q).card : ℚ) + (Fpos G q : ℚ)) ≤
      (2 * (K0 : ℚ) + 4) * θ * (q : ℚ) ^ 2 + 2 * (C_high : ℚ) * (q : ℚ) := by
    have h_in : (k : ℚ) * ((G.neighborFinset l ∩ lowSet G q).card : ℚ) + (Fpos G q : ℚ) ≤
        (K0 : ℚ) * (θ * (q : ℚ)) + 2 * (q : ℚ) + (C_high : ℚ) := by
      have := mul_le_mul hk_q hδ hδ_nn hK0_nn
      linarith only [this, hFpos_q]
    have hθq_nn : 0 ≤ θ * (q : ℚ) := mul_nonneg hθ_pos.le hq_nn
    have h_in_nn : 0 ≤ (k : ℚ) * ((G.neighborFinset l ∩ lowSet G q).card : ℚ) +
        (Fpos G q : ℚ) := add_nonneg (mul_nonneg hk_nn hδ_nn) (Nat.cast_nonneg _)
    have h_prod : 2 * ((G.neighborFinset l ∩ lowSet G q).card : ℚ) *
        ((k : ℚ) * ((G.neighborFinset l ∩ lowSet G q).card : ℚ) + (Fpos G q : ℚ)) ≤
        2 * (θ * (q : ℚ)) * ((K0 : ℚ) * (θ * (q : ℚ)) + 2 * (q : ℚ) + (C_high : ℚ)) :=
      mul_le_mul (by linarith only [hδ]) h_in h_in_nn (mul_nonneg (by norm_num) hθq_nn)
    have hθ_le1 : θ ≤ 1 := by linarith only [hθ_18]
    have h_k : 2 * (K0 : ℚ) * θ ^ 2 * (q : ℚ) ^ 2 ≤ 2 * (K0 : ℚ) * θ * (q : ℚ) ^ 2 := by
      have h1' := mul_le_mul_of_nonneg_right hθ2 (sq_nonneg (q : ℚ))
      have h2' := mul_le_mul_of_nonneg_left h1' (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) hK0_nn)
      linarith only [h2',
        show 2 * (K0 : ℚ) * (θ ^ 2 * (q : ℚ) ^ 2) = 2 * (K0 : ℚ) * θ ^ 2 * (q : ℚ) ^ 2 by ring,
        show 2 * (K0 : ℚ) * (θ * (q : ℚ) ^ 2) = 2 * (K0 : ℚ) * θ * (q : ℚ) ^ 2 by ring]
    have h_c : 2 * θ * (q : ℚ) * (C_high : ℚ) ≤ 2 * (C_high : ℚ) * (q : ℚ) := by
      have h1' : 2 * θ ≤ 2 := by linarith only [hθ_le1]
      have h2' := mul_le_mul_of_nonneg_right h1' (mul_nonneg hq_nn hC_nn)
      linarith only [h2',
        show 2 * θ * ((q : ℚ) * (C_high : ℚ)) = 2 * θ * (q : ℚ) * (C_high : ℚ) by ring,
        show 2 * ((q : ℚ) * (C_high : ℚ)) = 2 * (C_high : ℚ) * (q : ℚ) by ring]
    linarith only [h_prod, h_k, h_c,
      show 2 * (θ * (q : ℚ)) * ((K0 : ℚ) * (θ * (q : ℚ)) + 2 * (q : ℚ) + (C_high : ℚ)) =
        2 * (K0 : ℚ) * θ ^ 2 * (q : ℚ) ^ 2 + 4 * θ * (q : ℚ) ^ 2 +
        2 * θ * (q : ℚ) * (C_high : ℚ) by ring,
      show (2 * (K0 : ℚ) + 4) * θ * (q : ℚ) ^ 2 =
        2 * (K0 : ℚ) * θ * (q : ℚ) ^ 2 + 4 * θ * (q : ℚ) ^ 2 by ring]
  have hcoeff : ((K0 : ℚ) + 2 + (K0 : ℚ) ^ 2 + (2 * (K0 : ℚ) + 4)) * θ * (q : ℚ) ^ 2 ≤
      4 * ((K0 : ℚ) + 1) ^ 2 * θ * (q : ℚ) ^ 2 := by
    have h3K : (K0 : ℚ) ^ 2 + 3 * (K0 : ℚ) + 6 ≤ 4 * ((K0 : ℚ) + 1) ^ 2 := by
      nlinarith only [hK0_1]
    have h3K' : (K0 : ℚ) + 2 + (K0 : ℚ) ^ 2 + (2 * (K0 : ℚ) + 4) ≤ 4 * ((K0 : ℚ) + 1) ^ 2 := by
      linarith only [h3K]
    have h1 := mul_le_mul_of_nonneg_right h3K' hθ_pos.le
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg (q : ℚ))
  have hrem : 5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) * (q : ℚ) + 2 * (C_high : ℚ) * (q : ℚ) ≤
      10 * ((K0 : ℚ) + 1 + (C_high : ℚ)) * (q : ℚ) := by
    nlinarith only [hK0_nn, hC_nn, hq_nn]
  linarith only [h1, hRL_sum, hδ2, hcf2, hcross, hcoeff, hrem,
    show ((K0 : ℚ) + 2 + (K0 : ℚ) ^ 2 + (2 * (K0 : ℚ) + 4)) * θ * (q : ℚ) ^ 2 =
      (K0 : ℚ) * θ * (q : ℚ) ^ 2 + 2 * θ * (q : ℚ) ^ 2 + (K0 : ℚ) ^ 2 * θ * (q : ℚ) ^ 2 +
      (2 * (K0 : ℚ) + 4) * θ * (q : ℚ) ^ 2 by ring]

private lemma hRN_sum_bounded_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q k : ℕ}
    (hfree : C4Free G) (hmax : ∀ v, G.degree v ≤ q + 2) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (C_high : ℕ) (hhigh : (highSet G q).card ≤ C_high) (hFpos : Fpos G q ≤ 2 * q + C_high)
    (K0 : ℕ) {l : V} (hl : l ∈ lowSet G q) (hfl_eq : deficiency G q l = (k : ℤ))
    (hk_le : k ≤ K0) (hq1 : 1 ≤ q)
    (hK_C_bd : (K0 : ℚ) + (C_high : ℚ) ≤ (q : ℚ)) :
    ∑ v : V, RN G q l v ≤
      ((K0 : ℚ) + 5 + 3 * (C_high : ℚ)) * (q : ℚ) +
        3 * (C_high : ℚ) ^ 2 + 3 * (C_high : ℚ) + 1 := by
  have h1 := sum_RN_le hfree q hmax hcard hl
  have hFpos_q : (Fpos G q : ℚ) ≤ 2 * (q : ℚ) + (C_high : ℚ) := by exact_mod_cast hFpos
  have hhigh_q : ((highSet G q).card : ℚ) ≤ (C_high : ℚ) := by exact_mod_cast hhigh
  have hk_q : (k : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hk_le
  rw [hfl_eq, Int.toNat_natCast] at h1
  have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
  have hk_nn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg _
  have hK0_q : (K0 : ℚ) ≤ (q : ℚ) := by linarith only [hK_C_bd, hC_nn]
  have h1' : ∑ v : V, RN G q l v ≤
      (k : ℚ) * ((q : ℚ) + 1) + ((q : ℚ) + 1) + (Fpos G q : ℚ) +
      ((highSet G q).card : ℚ) * (3 + (Fpos G q : ℚ)) := by
    have hsub_le2 : (q : ℚ) + 1 - (k : ℚ) ≤ (q : ℚ) + 1 := by linarith only [hk_nn]
    have hmul := mul_le_mul_of_nonneg_left hsub_le2 hk_nn
    linarith only [h1, hmul]
  have hk_q1 : (k : ℚ) * ((q : ℚ) + 1) ≤ (K0 : ℚ) * (q : ℚ) + (q : ℚ) := by
    have := mul_le_mul_of_nonneg_right hk_q (by positivity : 0 ≤ (q : ℚ) + 1)
    linarith only [this, hK0_q]
  have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
  have hhi_f : ((highSet G q).card : ℚ) * (3 + (Fpos G q : ℚ)) ≤
      (C_high : ℚ) * (3 + 2 * (q : ℚ) + (C_high : ℚ)) :=
    mul_le_mul hhigh_q (by linarith only [hFpos_q]) (by positivity) hC_nn
  have hC_q_lin : (C_high : ℚ) ≤ (C_high : ℚ) * (q : ℚ) :=
    le_mul_of_one_le_right hC_nn (by exact_mod_cast hq1)
  have hC_sq_nn : 0 ≤ (C_high : ℚ) ^ 2 := sq_nonneg _
  linarith only [h1', hk_q1, hFpos_q, hhi_f, hK_C_bd, hK0_nn, hC_nn, hC_q_lin, hC_sq_nn,
    show (C_high : ℚ) * (3 + 2 * (q : ℚ) + (C_high : ℚ)) =
      2 * (C_high : ℚ) * (q : ℚ) + (C_high : ℚ) ^ 2 + 3 * (C_high : ℚ) by ring]

private lemma hTsmall_bd_bounded_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q k F1 : ℕ}
    (hfree : C4Free G) (hmax : ∀ v, G.degree v ≤ q + 2) (hcard : Fintype.card V = q ^ 2 + q + 2)
    (C_high : ℕ) (hhigh : (highSet G q).card ≤ C_high) (hFpos : Fpos G q ≤ 2 * q + C_high)
    (K0 : ℕ) (eps θ α : ℚ) (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hθ_pos : 0 < θ) (hθ_18 : θ ≤ 1 / 8)
    (hM_q : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 < (q : ℚ))
    (l : V) (hl : l ∈ lowSet G q) (hfl_eq : deficiency G q l = (k : ℤ))
    (hk_le : k ≤ K0) (hF1_add : F1 + 1 = k)
    (hδ : ((G.neighborFinset l ∩ lowSet G q).card : ℚ) ≤ θ * (q : ℚ))
    (hC : (cfPos G q l : ℚ) ≤ (K0 : ℚ) * θ * (q : ℚ))
    (hα_def : α = 2 * (triCount G l : ℚ) / (q : ℚ))
    (h2tri_le_deg : 2 * triCount G l ≤ G.degree l) (hdeg_le_q : G.degree l ≤ q)
    (t : ℕ) (ht_pos : 0 < t) (ht_bd_2 : (t - 1) ^ 4 ≤ q ^ 3)
    (T_small : Finset V) (hT_small : ∀ v ∈ T_small, mv G q l v < t)
    (hq_pos : 0 < (q : ℚ)) (hq1 : 1 ≤ q) :
    ∑ v ∈ T_small, ((mv G q l v).choose 2 : ℚ) ≤
      ((q : ℚ) ^ 2 * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α)) +
      (12 * ((K0 : ℚ) + 1) ^ 2 * θ * (q : ℚ) ^ 2 +
        50 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) * (q : ℚ)) := by
  have hpart_small : T_small = (T_small \ highSet G q) ∪ (T_small ∩ highSet G q) := by
    ext v; simp; tauto
  have hdisj_small : Disjoint (T_small \ highSet G q) (T_small ∩ highSet G q) := by
    refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
    simp at h1 h2; exact h1.2 h2.2
  rw [hpart_small, Finset.sum_union hdisj_small]
  have hhigh_small : ∑ v ∈ T_small ∩ highSet G q, ((mv G q l v).choose 2 : ℚ) ≤
      (C_high : ℚ) * (t : ℚ) ^ 2 := by
    calc ∑ v ∈ T_small ∩ highSet G q, ((mv G q l v).choose 2 : ℚ)
        ≤ ∑ _v ∈ T_small ∩ highSet G q, (t : ℚ) ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvt : mv G q l v < t := hT_small v (mem_inter.mp hv).1
          rw [choose_two_cast]
          have hmv_le : (mv G q l v : ℚ) ≤ (t : ℚ) := by exact_mod_cast hvt.le
          nlinarith only [hmv_le, Nat.cast_nonneg (α := ℚ) (mv G q l v)]
      _ = ((T_small ∩ highSet G q).card : ℚ) * (t : ℚ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_high : ℚ) * (t : ℚ) ^ 2 := by
          have hle : (T_small ∩ highSet G q).card ≤ C_high :=
            le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg _)
  have hnh_small := hnh_small_bounded_aux hfree hmax hl hfl_eq t T_small hT_small
  have hDv_sum := hDv_sum_bounded_aux hfree hmax hcard C_high hhigh K0 eps θ α heps_pos
    heps_lt hθ_pos hθ_18 hM_q hl hfl_eq hk_le hF1_add hδ hC hα_def h2tri_le_deg hdeg_le_q hq_pos
  have hRL_sum := hRL_sum_bounded_aux hfree hmax hcard C_high hhigh hFpos K0 θ hθ_pos hθ_18
    hfl_eq hk_le hδ hC hq1
  have hK_C_bd : (K0 : ℚ) + (C_high : ℚ) ≤ (q : ℚ) := by
    have h4 : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 < (q : ℚ) := by
      calc (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4
          ≤ (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (le_div_self (by positivity) heps_pos heps_lt.le) 4
        _ < (q : ℚ) := hM_q
    have hX1 : (1 : ℚ) ≤ 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) := by
      linarith only [Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
    have hXp : 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ≤
        (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 := le_self_pow₀ hX1 (by norm_num)
    linarith only [h4, hXp, Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
  have hK0_pos : 1 ≤ K0 := by
    have : 1 ≤ k := by omega
    omega
  have hRL_sq := hRL_sq_bounded_aux hfree hmax hcard C_high hFpos K0 hK0_pos θ hθ_pos hθ_18
    hfl_eq hk_le hδ hC hRL_sum hK_C_bd
  have hRN_sum := hRN_sum_bounded_aux hfree hmax hcard C_high hhigh hFpos K0 hl hfl_eq hk_le
    hq1 hK_C_bd
  have ht_ge1 : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht_pos
  have hq_ge_t : (t : ℚ) ≤ (q : ℚ) := by
    have ht_m1 : ((t - 1 : ℕ) : ℚ) ^ 4 ≤ (q : ℚ) ^ 3 := by exact_mod_cast ht_bd_2
    have hq1_q : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq1
    have hq_ge4 : (4 : ℚ) ≤ (q : ℚ) := by
      have h4 : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 < (q : ℚ) := by
        calc (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4
            ≤ (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 :=
              pow_le_pow_left₀ (by positivity) (le_div_self (by positivity) heps_pos heps_lt.le) 4
          _ < (q : ℚ) := hM_q
      have hX1 : (1 : ℚ) ≤ 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) := by
        linarith only [Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
      have hXp : 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ≤
          (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 := le_self_pow₀ hX1 (by norm_num)
      linarith only [h4, hXp, Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
    by_contra hlt
    push Not at hlt
    have h1 : (q : ℚ) - 1 < (t : ℚ) - 1 := by linarith only [hlt]
    have h4 : ((q : ℚ) - 1) ^ 4 < ((t : ℚ) - 1) ^ 4 :=
      pow_lt_pow_left₀ h1 (by linarith only [hq1_q]) (by norm_num)
    have htm1_eq : ((t - 1 : ℕ) : ℚ) = (t : ℚ) - 1 := by
      rw [Nat.cast_sub ht_pos, Nat.cast_one]
    rw [htm1_eq] at ht_m1
    have hq_2q : 2 * (q : ℚ) ≤ ((q : ℚ) - 1) ^ 2 := by
      nlinarith only [hq_ge4]
    have hq_half : (q : ℚ) ^ 2 / 2 ≤ ((q : ℚ) - 1) ^ 2 := by
      nlinarith only [hq_ge4]
    have hq4 : (q : ℚ) ^ 3 ≤ ((q : ℚ) - 1) ^ 4 := by
      have hmul := mul_le_mul hq_2q hq_half (by positivity) (by positivity)
      linarith only [hmul,
        show (2 * (q : ℚ)) * ((q : ℚ) ^ 2 / 2) = (q : ℚ) ^ 3 by ring,
        show ((q : ℚ) - 1) ^ 2 * ((q : ℚ) - 1) ^ 2 = ((q : ℚ) - 1) ^ 4 by ring]
    linarith only [h4, hq4, ht_m1]
  have hk1_le : (k : ℚ) + 1 ≤ (K0 : ℚ) + 1 := by
    have : (k : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hk_le
    linarith only [this]
  have hk1_nn : (0 : ℚ) ≤ (k : ℚ) + 1 := by positivity
  have hRL_nn : 0 ≤ ∑ v : V, RL G q l v :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hRN_nn : 0 ≤ ∑ v : V, RN G q l v :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hC_q_bd : (C_high : ℚ) ≤ (q : ℚ) := by
    linarith only [hK_C_bd, Nat.cast_nonneg (α := ℚ) K0]
  have h_kRL : ((k : ℚ) + 1) * ∑ v : V, RL G q l v ≤
      ((K0 : ℚ) + 1) ^ 2 * θ * (q : ℚ) ^ 2 +
      5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) * (q : ℚ) := by
    have h1 := mul_le_mul hk1_le hRL_sum hRL_nn (by positivity)
    have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
    have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
    have h2 : ((K0 : ℚ) + 1) * (5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) * (q : ℚ)) ≤
        5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) * (q : ℚ) := by
      have ha : ((K0 : ℚ) + 1) * (5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) * (q : ℚ)) ≤
          5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (q : ℚ) := by
        have hle : (K0 : ℚ) + 1 ≤ (K0 : ℚ) + 1 + (C_high : ℚ) := by linarith only [hC_nn]
        have := mul_le_mul_of_nonneg_right hle
          (by positivity : 0 ≤ 5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) * (q : ℚ))
        linarith only [this,
          show ((K0 : ℚ) + 1 + (C_high : ℚ)) * (5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) * (q : ℚ)) =
            5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (q : ℚ) by ring]
      have hb : 5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (q : ℚ) ≤
          5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (q : ℚ) * (t : ℚ) :=
        le_mul_of_one_le_right (by positivity) ht_ge1
      linarith only [ha, hb]
    have h_term1 : ((K0 : ℚ) + 1) * ((K0 : ℚ) * θ * (q : ℚ) ^ 2) ≤
        ((K0 : ℚ) + 1) ^ 2 * θ * (q : ℚ) ^ 2 := by
      have hle : (K0 : ℚ) ≤ (K0 : ℚ) + 1 := by linarith
      have hnn : 0 ≤ ((K0 : ℚ) + 1) * (θ * (q : ℚ) ^ 2) := by positivity
      have := mul_le_mul_of_nonneg_right hle hnn
      linarith only [this,
        show ((K0 : ℚ) + 1) * ((K0 : ℚ) * θ * (q : ℚ) ^ 2) =
          (K0 : ℚ) * (((K0 : ℚ) + 1) * (θ * (q : ℚ) ^ 2)) by ring,
        show ((K0 : ℚ) + 1) ^ 2 * θ * (q : ℚ) ^ 2 =
          ((K0 : ℚ) + 1) * (((K0 : ℚ) + 1) * (θ * (q : ℚ) ^ 2)) by ring]
    linarith only [h1, h2, h_term1,
      show ((K0 : ℚ) + 1) * ((K0 : ℚ) * θ * (q : ℚ) ^ 2 +
          5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) * (q : ℚ)) =
        ((K0 : ℚ) + 1) * ((K0 : ℚ) * θ * (q : ℚ) ^ 2) +
          ((K0 : ℚ) + 1) * (5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) * (q : ℚ)) by ring]
  have h_tRN : (t : ℚ) * ∑ v : V, RN G q l v ≤
      10 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) * (q : ℚ) := by
    have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
    have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    have hq1_q : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq1
    have hRN1 : ∑ v : V, RN G q l v ≤ 10 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (q : ℚ) := by
      have hC_sq : (C_high : ℚ) ^ 2 ≤ (C_high : ℚ) * (q : ℚ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hC_q_bd hC_nn
      have h1_q : (1 : ℚ) ≤ (q : ℚ) := hq1_q
      have hC_q' : (C_high : ℚ) ≤ (C_high : ℚ) * (q : ℚ) := le_mul_of_one_le_right hC_nn h1_q
      have h_lin : ((K0 : ℚ) + 5 + 3 * (C_high : ℚ)) * (q : ℚ) + 3 * (C_high : ℚ) ^ 2 +
          3 * (C_high : ℚ) + 1 ≤ 10 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (q : ℚ) := by
        have h_coeff :
            (K0 : ℚ) + 6 + 9 * (C_high : ℚ) ≤ 10 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 := by
          nlinarith only [hK0_nn, hC_nn]
        have h_q : ((K0 : ℚ) + 6 + 9 * (C_high : ℚ)) * (q : ℚ) ≤
            10 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (q : ℚ) :=
          mul_le_mul_of_nonneg_right h_coeff (by positivity)
        linarith only [h_q, hC_sq, h1_q, hC_q']
      linarith only [hRN_sum, h_lin]
    have h2 := mul_le_mul_of_nonneg_left hRN1 (Nat.cast_nonneg (α := ℚ) t)
    linarith only [h2]
  have h_hi_t2 : (C_high : ℚ) * (t : ℚ) ^ 2 ≤
      ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) * (q : ℚ) := by
    have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
    have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    have ht_nn : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg _
    have h1 : (C_high : ℚ) * (t : ℚ) ^ 2 ≤ (C_high : ℚ) * (t : ℚ) * (q : ℚ) := by
      have ht2 : (t : ℚ) ^ 2 ≤ (t : ℚ) * (q : ℚ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hq_ge_t ht_nn
      have := mul_le_mul_of_nonneg_left ht2 hC_nn
      linarith only [this]
    have hC_le : (C_high : ℚ) ≤ ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 := by
      nlinarith only [hK0_nn, hC_nn]
    have := mul_le_mul_of_nonneg_right hC_le (mul_nonneg ht_nn (Nat.cast_nonneg (α := ℚ) q))
    linarith only [h1, this]
  have h_rlsq_bd : (∑ v ∈ Finset.univ \ highSet G q, (RL G q l v) ^ 2) / 2 ≤
      2 * ((K0 : ℚ) + 1) ^ 2 * θ * (q : ℚ) ^ 2 +
      5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) * (q : ℚ) := by
    have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
    have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
    have ha : 5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) * (q : ℚ) ≤
        5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (q : ℚ) := by
      have h1 : (1 : ℚ) ≤ (K0 : ℚ) + 1 + (C_high : ℚ) := by linarith only [hK0_nn, hC_nn]
      have := mul_le_mul_of_nonneg_left h1
        (by positivity : 0 ≤ 5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) * (q : ℚ))
      linarith only [this,
        show 5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) * (q : ℚ) * ((K0 : ℚ) + 1 + (C_high : ℚ)) =
          5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (q : ℚ) by ring]
    have hb : 5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (q : ℚ) ≤
        5 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (q : ℚ) * (t : ℚ) :=
      le_mul_of_one_le_right (by positivity) ht_ge1
    linarith only [hRL_sq, ha, hb]
  have hK02_le : (K0 : ℚ) ^ 2 * θ * (q : ℚ) ^ 2 ≤ ((K0 : ℚ) + 1) ^ 2 * θ * (q : ℚ) ^ 2 := by
    have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
    have hsq : (K0 : ℚ) ^ 2 ≤ ((K0 : ℚ) + 1) ^ 2 := pow_le_pow_left₀ hK0_nn (by linarith) 2
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hθ_pos.le)
      (sq_nonneg (q : ℚ))
    linarith only [h1]
  have hK0_q_tq : 10 * ((K0 : ℚ) + 1) ^ 2 * (q : ℚ) ≤
      10 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) * (q : ℚ) := by
    have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
    have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
    have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
    have ha : 10 * ((K0 : ℚ) + 1) ^ 2 * (q : ℚ) ≤
        10 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (q : ℚ) := by
      have hsq : ((K0 : ℚ) + 1) ^ 2 ≤ ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hC_nn]) 2
      have := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 10 * (q : ℚ))
      linarith only [this]
    have hb : 10 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (q : ℚ) ≤
        10 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (q : ℚ) * (t : ℚ) :=
      le_mul_of_one_le_right (by positivity) ht_ge1
    linarith only [ha, hb]
  linarith only [hhigh_small, hnh_small, hDv_sum, h_kRL, h_tRN, h_hi_t2, h_rlsq_bd, hK02_le,
    hK0_q_tq,
    show 0 ≤ ((K0 : ℚ) + 1) ^ 2 * θ * (q : ℚ) ^ 2 by positivity,
    show 0 ≤ ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) * (q : ℚ) by positivity]

private lemma hm_choose_lo_bounded_aux
    (K0 C_high q m F1 : ℕ) (eps b0 α : ℚ)
    (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hb0_def : b0 = eps / (16 * ((K0 : ℚ) + 1))) (hb0_pos : 0 < b0)
    (hM_q2 : ((10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps) ^ 4) < (q : ℚ))
    (hq_pos : 0 < (q : ℚ)) (hF1_le : F1 ≤ K0) (hα_nn : 0 ≤ α) (hα_le_one : α ≤ 1)
    (hm_lo0 : ((F1 : ℚ) + α) * (q : ℚ) - (b0 * (q : ℚ) + 2 * (C_high : ℚ)) ≤ (m : ℚ))
    (hm_le : (m : ℚ) ≤ ((K0 : ℚ) + 2) * (q : ℚ)) :
    (m.choose 2 : ℚ) ≥
      ((q : ℚ) ^ 2 * (((F1 : ℚ) + α) ^ 2 / 2)) -
      (b0 + (C_high : ℚ) / (q : ℚ)) * ((K0 : ℚ) + 2) * (q : ℚ) ^ 2 - (K0 : ℚ) * (q : ℚ) := by
  rw [choose_two_cast m]
  have hFa_le : (F1 : ℚ) + α ≤ (K0 : ℚ) + 1 := by
    have : (F1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hF1_le
    linarith only [this, hα_le_one]
  have hq_nn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg _
  have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
  have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
  let A : ℚ := ((F1 : ℚ) + α) * (q : ℚ)
  let B : ℚ := b0 * (q : ℚ) + 2 * (C_high : ℚ)
  have hA_nn : 0 ≤ A := mul_nonneg (add_nonneg (Nat.cast_nonneg _) hα_nn) hq_nn
  have hm2_ge : (m : ℚ) ^ 2 ≥ A ^ 2 - 2 * A * B := by
    rcases le_or_gt A B with hAB | hBA
    · have h1 : A ^ 2 ≤ 2 * A * B := by nlinarith only [hAB, hA_nn]
      linarith only [h1, sq_nonneg (m : ℚ)]
    · have h1 : (A - B) ^ 2 ≤ (m : ℚ) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hBA]) (by linarith only [hm_lo0]) 2
      linarith only [h1, sq_nonneg B, show (A - B) ^ 2 = A ^ 2 - 2 * A * B + B ^ 2 by ring]
  have hAB_bd : A * B ≤ ((K0 : ℚ) + 1) * (q : ℚ) * (b0 * (q : ℚ) + 2 * (C_high : ℚ)) := by
    have h1 : A ≤ ((K0 : ℚ) + 1) * (q : ℚ) := mul_le_mul_of_nonneg_right hFa_le hq_nn
    exact mul_le_mul_of_nonneg_right h1 (add_nonneg (mul_nonneg hb0_pos.le hq_nn)
      (mul_nonneg (by norm_num) hC_nn))
  have hb0_big : b0 * (q : ℚ) ≥ ((K0 : ℚ) + 2) * ((C_high : ℚ) + 2) := by
    have hX_ge1 : (1 : ℚ) ≤ 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps := by
      have h1' : (1 : ℚ) ≤ 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 := by
        have : (1 : ℚ) ≤ ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 := by nlinarith only [hK0_nn, hC_nn]
        linarith only [this]
      exact le_trans h1' (le_div_self (by positivity) heps_pos heps_lt.le)
    have hpow : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps) ^ 2 ≤
        (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps) ^ 4 := by
      have h_sq_ge1 : (1 : ℚ) ≤ (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps) ^ 2 := by
        nlinarith only [hX_ge1]
      nlinarith only [h_sq_ge1]
    have h_q_gt : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps) ^ 2 < (q : ℚ) :=
      lt_of_le_of_lt hpow hM_q2
    have h_eps_q : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2) ^ 2 / eps < eps * (q : ℚ) := by
      have h_eq : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps) ^ 2 =
          (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2) ^ 2 / eps / eps := by ring
      rw [h_eq] at h_q_gt
      have h_lt := (div_lt_iff₀ heps_pos).mp h_q_gt
      linarith only [h_lt]
    have h_eps_q2 : 10000 ^ 2 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 4 < eps * (q : ℚ) := by
      have h1 : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2) ^ 2 ≤
          (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2) ^ 2 / eps :=
        le_div_self (by positivity) heps_pos heps_lt.le
      linarith only [h1, h_eps_q,
        show (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2) ^ 2 =
          10000 ^ 2 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 4 by ring]
    have hb0_q : b0 * (q : ℚ) = eps * (q : ℚ) / (16 * ((K0 : ℚ) + 1)) := by
      rw [hb0_def]; ring
    rw [hb0_q, ge_iff_le, le_div_iff₀ (by positivity)]
    have hK_bd : ((K0 : ℚ) + 2) * ((C_high : ℚ) + 2) * (16 * ((K0 : ℚ) + 1)) ≤
        64 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 3 := by
      have ha : (K0 : ℚ) + 2 ≤ 2 * ((K0 : ℚ) + 1 + (C_high : ℚ)) := by
        linarith only [hK0_nn, hC_nn]
      have hb : (C_high : ℚ) + 2 ≤ 2 * ((K0 : ℚ) + 1 + (C_high : ℚ)) := by
        linarith only [hK0_nn, hC_nn]
      have hc : 16 * ((K0 : ℚ) + 1) ≤ 16 * ((K0 : ℚ) + 1 + (C_high : ℚ)) := by
        linarith only [hC_nn]
      have hab : ((K0 : ℚ) + 2) * ((C_high : ℚ) + 2) ≤
          4 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 := by
        have := mul_le_mul ha hb (by positivity) (by positivity)
        linarith only [this]
      have habc := mul_le_mul hab hc (by positivity) (by positivity)
      linarith only [habc]
    have h_pow3 : 64 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 3 ≤
        10000 ^ 2 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 4 := by
      have h1 : (1 : ℚ) ≤ (K0 : ℚ) + 1 + (C_high : ℚ) := by linarith only [hK0_nn, hC_nn]
      have h_sq : ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 3 ≤ ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 4 := by
        have h3 : (0 : ℚ) ≤ ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 3 := by positivity
        have := mul_le_mul_of_nonneg_left h1 h3
        linarith only [this, show ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 3 *
          ((K0 : ℚ) + 1 + (C_high : ℚ)) = ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 4 by ring]
      linarith only [h_sq, show (0 : ℚ) ≤ ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 3 by positivity]
    linarith only [h_eps_q2, hK_bd, h_pow3]
  have hCq_div : (C_high : ℚ) / (q : ℚ) * (q : ℚ) = (C_high : ℚ) :=
    div_mul_cancel₀ _ hq_pos.ne'
  have h_slack : ((K0 : ℚ) + 1) * (q : ℚ) * (b0 * (q : ℚ) + 2 * (C_high : ℚ)) +
      (m : ℚ) / 2 ≤
      (b0 + (C_high : ℚ) / (q : ℚ)) * ((K0 : ℚ) + 2) * (q : ℚ) ^ 2 + (K0 : ℚ) * (q : ℚ) := by
    nlinarith only [hm_le, hb0_big, hCq_div, hq_pos, hK0_nn, hC_nn, hb0_pos.le]
  linarith only [hm2_ge, hAB_bd, h_slack,
    show (m : ℚ) * ((m : ℚ) - 1) / 2 = (m : ℚ) ^ 2 / 2 - (m : ℚ) / 2 by ring,
    show A ^ 2 / 2 = (q : ℚ) ^ 2 * (((F1 : ℚ) + α) ^ 2 / 2) by ring]

private lemma hm_over_t2_bounded_aux
    (K0 C_high q t m : ℕ) (eps : ℚ)
    (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hM_q : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 < (q : ℚ))
    (hq4 : 4 ≤ q) (ht_pos : 0 < t) (ht_bd1 : q ^ 3 / 4 ≤ t ^ 4)
    (hm_le : (m : ℚ) ≤ ((K0 : ℚ) + 2) * (q : ℚ)) :
    (m : ℚ) / (t : ℚ) ^ 2 ≤ 1 / 2 := by
  have ht4 : (q : ℚ) ^ 3 / 4 - 1 ≤ (t : ℚ) ^ 4 := by
    have hdiv : (q : ℚ) ^ 3 / 4 - 1 ≤ ((q ^ 3 / 4 : ℕ) : ℚ) := by
      have := Nat.lt_div_mul_add (a := q ^ 3) (b := 4) (by omega)
      have hq3 : (q : ℚ) ^ 3 < ((q ^ 3 / 4 : ℕ) : ℚ) * 4 + 4 := by exact_mod_cast this
      linarith
    have ht4_q : ((q ^ 3 / 4 : ℕ) : ℚ) ≤ (t : ℚ) ^ 4 := by exact_mod_cast ht_bd1
    linarith
  have h4 : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 < (q : ℚ) := by
    calc (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4
        ≤ (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (le_div_self (by positivity) heps_pos heps_lt.le) 4
      _ < (q : ℚ) := hM_q
  have hm2_le : 4 * ((K0 : ℚ) + 2) ^ 2 * (q : ℚ) ^ 2 ≤ (t : ℚ) ^ 4 := by
    have hK_q : 32 * ((K0 : ℚ) + 2) ^ 2 < (q : ℚ) := by
      have hX1 : (1 : ℚ) ≤ 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) := by
        linarith only [Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
      have hX2 : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 2 ≤
          (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 :=
        pow_le_pow_right₀ hX1 (by norm_num)
      have hK_bd : 32 * ((K0 : ℚ) + 2) ^ 2 ≤
          (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 2 := by
        have hK_lin : (K0 : ℚ) + 2 ≤ 2 * ((K0 : ℚ) + 1 + (C_high : ℚ)) := by
          linarith only [Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
        have hK_sq : ((K0 : ℚ) + 2) ^ 2 ≤ (2 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hK_lin 2
        linarith only [hK_sq,
          show (2 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 2 =
            4 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 by ring,
          show (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 2 =
            10000 ^ 2 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 by ring,
          sq_nonneg ((K0 : ℚ) + 1 + (C_high : ℚ))]
      linarith only [h4, hX2, hK_bd]
    have hq2_nn : (0 : ℚ) ≤ (q : ℚ) ^ 2 := sq_nonneg _
    have h_mul : 4 * ((K0 : ℚ) + 2) ^ 2 * (q : ℚ) ^ 2 ≤ (q : ℚ) ^ 3 / 8 := by
      have ha : 32 * ((K0 : ℚ) + 2) ^ 2 * (q : ℚ) ^ 2 ≤ (q : ℚ) * (q : ℚ) ^ 2 :=
        mul_le_mul_of_nonneg_right hK_q.le hq2_nn
      linarith only [ha, show (q : ℚ) * (q : ℚ) ^ 2 = (q : ℚ) ^ 3 by ring]
    have hq3_bd : (q : ℚ) ^ 3 / 8 ≤ (q : ℚ) ^ 3 / 4 - 1 := by
      have hq8 : (8 : ℚ) ≤ (q : ℚ) ^ 3 := by
        have : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq4
        have h2 : (16 : ℚ) ≤ (q : ℚ) ^ 2 := by nlinarith only [this]
        nlinarith only [this, h2]
      linarith only [hq8]
    linarith only [h_mul, hq3_bd, ht4]
  have ht2_pos : 0 < (t : ℚ) ^ 2 := by positivity
  rw [div_le_iff₀ ht2_pos]
  have h4m2 : (2 * (m : ℚ)) ^ 2 ≤ ((t : ℚ) ^ 2) ^ 2 := by
    have hm_nn : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg _
    have h1 : (2 * (m : ℚ)) ^ 2 ≤ 4 * (((K0 : ℚ) + 2) * (q : ℚ)) ^ 2 := by
      have h2m : 2 * (m : ℚ) ≤ 2 * (((K0 : ℚ) + 2) * (q : ℚ)) := by linarith only [hm_le]
      have hpow := pow_le_pow_left₀ (mul_nonneg (by norm_num) hm_nn) h2m 2
      linarith only [hpow,
        show (2 * (((K0 : ℚ) + 2) * (q : ℚ))) ^ 2 = 4 * (((K0 : ℚ) + 2) * (q : ℚ)) ^ 2 by ring]
    linarith only [h1, hm2_le,
      show 4 * (((K0 : ℚ) + 2) * (q : ℚ)) ^ 2 = 4 * ((K0 : ℚ) + 2) ^ 2 * (q : ℚ) ^ 2 by ring,
      show ((t : ℚ) ^ 2) ^ 2 = (t : ℚ) ^ 4 by ring]
  have h2m_t2 : 2 * (m : ℚ) ≤ (t : ℚ) ^ 2 := by
    nlinarith only [h4m2, Nat.cast_nonneg (α := ℚ) m, ht2_pos]
  linarith only [h2m_t2]

private lemma ht_small_q_bounded_aux
    (K0 C_high q t : ℕ) (hK0_pos : 1 ≤ K0) (eps : ℚ) (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hM_q2 : ((10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps) ^ 4) < (q : ℚ))
    (hq_pos : 0 < (q : ℚ)) (ht_pos : 0 < t) (ht_bd2 : (t - 1) ^ 4 ≤ q ^ 3) :
    (t : ℚ) ≤ eps / (2000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2) * (q : ℚ) := by
  have ht_m1 : ((t - 1 : ℕ) : ℚ) ^ 4 ≤ (q : ℚ) ^ 3 := by exact_mod_cast ht_bd2
  have htm1_cast : ((t - 1 : ℕ) : ℚ) = (t : ℚ) - 1 := by
    rw [Nat.cast_sub ht_pos, Nat.cast_one]
  rw [htm1_cast] at ht_m1
  let B : ℚ := 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2
  have hB_pos : 0 < B := by positivity
  have hB_ge : 10000 ≤ B := by
    have h1 : (1 : ℚ) ≤ (K0 : ℚ) + 1 + (C_high : ℚ) := by
      have : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hK0_pos
      linarith [Nat.cast_nonneg (α := ℚ) C_high]
    nlinarith
  have h4 : (B / eps) ^ 4 < (q : ℚ) := hM_q2
  have h1 : 1 < (eps / B) ^ 4 * (q : ℚ) := by
    rw [div_pow, div_lt_iff₀ (pow_pos heps_pos 4)] at h4
    rw [div_pow, mul_comm, ← mul_div_assoc, lt_div_iff₀ (pow_pos hB_pos 4)]
    linarith
  have htm1_le : (t : ℚ) - 1 ≤ (eps / B) * (q : ℚ) := by
    have hpow : ((t : ℚ) - 1) ^ 4 ≤ ((eps / B) * (q : ℚ)) ^ 4 := by
      calc ((t : ℚ) - 1) ^ 4 ≤ (q : ℚ) ^ 3 := ht_m1
        _ ≤ ((eps / B) ^ 4 * (q : ℚ)) * (q : ℚ) ^ 3 := by
          nlinarith [pow_nonneg hq_pos.le 3]
        _ = ((eps / B) * (q : ℚ)) ^ 4 := by ring
    by_contra hgt
    push Not at hgt
    have h0 : 0 ≤ (eps / B) * (q : ℚ) := by positivity
    have := pow_lt_pow_left₀ hgt h0 (by norm_num : 4 ≠ 0)
    linarith
  have h_epsB_le : (eps / B) ^ 4 ≤ eps / B := by
    have hle1 : eps / B ≤ 1 := by rw [div_le_one hB_pos]; linarith
    have hnn : 0 ≤ eps / B := by positivity
    calc (eps / B) ^ 4 = (eps / B) * (eps / B) * (eps / B) * (eps / B) := by ring
      _ ≤ 1 * 1 * 1 * (eps / B) := by gcongr
      _ = eps / B := by ring
  have h1_le : 1 ≤ (eps / B) * (q : ℚ) := by
    calc (1 : ℚ) ≤ (eps / B) ^ 4 * (q : ℚ) := h1.le
      _ ≤ (eps / B) * (q : ℚ) := mul_le_mul_of_nonneg_right h_epsB_le hq_pos.le
  have h2 : (t : ℚ) ≤ 2 * (eps / B) * (q : ℚ) := by linarith
  have hB_simp : 2 * (eps / B) ≤ eps / (2000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2) := by
    have h_eq : 2 * (eps / B) = eps / (5000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2) := by
      simp only [B]; field_simp; norm_num
    rw [h_eq]
    exact div_le_div_of_nonneg_left heps_pos.le (by positivity)
      (by linarith only [show (0 : ℚ) ≤ ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 by positivity])
  nlinarith

private lemma hm_sq_over_t2_bounded_aux
    (K0 C_high q t m : ℕ) (hK0_pos : 1 ≤ K0) (eps : ℚ) (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hM_q2 : ((10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps) ^ 4) < (q : ℚ))
    (hq100 : 100 ≤ q) (hq_pos : 0 < (q : ℚ)) (ht_pos : 0 < t) (ht_bd1 : q ^ 3 / 4 ≤ t ^ 4)
    (hm_le : (m : ℚ) ≤ ((K0 : ℚ) + 2) * (q : ℚ)) :
    (m : ℚ) ^ 2 / (t : ℚ) ^ 2 ≤ eps / 1000 * (q : ℚ) := by
  have ht4 : (q : ℚ) ^ 3 / 8 ≤ (t : ℚ) ^ 4 := by
    have hdiv : (q : ℚ) ^ 3 / 4 - 1 ≤ ((q ^ 3 / 4 : ℕ) : ℚ) := by
      have := Nat.lt_div_mul_add (a := q ^ 3) (b := 4) (by omega)
      have hq3 : (q : ℚ) ^ 3 < ((q ^ 3 / 4 : ℕ) : ℚ) * 4 + 4 := by exact_mod_cast this
      linarith
    have ht4_q : ((q ^ 3 / 4 : ℕ) : ℚ) ≤ (t : ℚ) ^ 4 := by exact_mod_cast ht_bd1
    have hq3_8 : (q : ℚ) ^ 3 / 8 ≤ (q : ℚ) ^ 3 / 4 - 1 := by
      have : (100 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq100
      have hq3 : (1000000 : ℚ) ≤ (q : ℚ) ^ 3 :=
        calc (1000000 : ℚ) = 100 ^ 3 := by norm_num
          _ ≤ (q : ℚ) ^ 3 := pow_le_pow_left₀ (by norm_num) this 3
      linarith only [hq3]
    linarith
  have hK_le_B : (K0 : ℚ) + 2 ≤ ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 := by
    have : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hK0_pos
    nlinarith [Nat.cast_nonneg (α := ℚ) C_high]
  have hpow_le : (8 * ((K0 : ℚ) + 2) ^ 4 / eps ^ 4) < (q : ℚ) / 1000 ^ 4 := by
    have hB4 : (10000 * ((K0 : ℚ) + 2) / eps) ^ 4 ≤
        (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps) ^ 4 := by
      gcongr
    have hlt : (10000 * ((K0 : ℚ) + 2) / eps) ^ 4 < (q : ℚ) := lt_of_le_of_lt hB4 hM_q2
    have h1000 : (10000 : ℚ) ^ 4 = 10 ^ 4 * 1000 ^ 4 := by norm_num
    have hK_pos : 0 < (K0 : ℚ) + 2 := by positivity
    calc 8 * ((K0 : ℚ) + 2) ^ 4 / eps ^ 4
        < (10 ^ 4 : ℚ) * ((K0 : ℚ) + 2) ^ 4 / eps ^ 4 := by gcongr; norm_num
      _ = (10000 * ((K0 : ℚ) + 2) / eps) ^ 4 / 1000 ^ 4 := by rw [div_pow, mul_pow, h1000]; ring
      _ < (q : ℚ) / 1000 ^ 4 := div_lt_div_of_pos_right hlt (by positivity)
  have hm4_le : ((m : ℚ) ^ 2 / (t : ℚ) ^ 2) ^ 2 ≤ (eps / 1000 * (q : ℚ)) ^ 2 := by
    have ht4_pos : 0 < (t : ℚ) ^ 4 := by positivity
    have hnum : (m : ℚ) ^ 4 ≤ ((K0 : ℚ) + 2) ^ 4 * (q : ℚ) ^ 4 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 4
      rwa [mul_pow] at h1
    have hmul : 8 * ((K0 : ℚ) + 2) ^ 4 * (q : ℚ) ^ 4 ≤
      (eps / 1000 * (q : ℚ)) ^ 2 * (q : ℚ) ^ 3 := by
      have h1 : 8 * ((K0 : ℚ) + 2) ^ 4 ≤ (eps / 1000) ^ 4 * (q : ℚ) := by
        rw [div_lt_iff₀ (pow_pos heps_pos 4)] at hpow_le
        have : (eps / 1000) ^ 4 * (q : ℚ) = (q : ℚ) / 1000 ^ 4 * eps ^ 4 := by ring
        linarith
      have heps4 : (eps / 1000) ^ 4 ≤ (eps / 1000) ^ 2 := by
        have h1e : eps / 1000 ≤ 1 := by linarith only [heps_lt]
        have hnn : 0 ≤ eps / 1000 := by positivity
        have h_sq1 : (eps / 1000) ^ 2 ≤ 1 := by nlinarith only [h1e, hnn]
        nlinarith only [h_sq1, sq_nonneg (eps / 1000)]
      have h2 : 8 * ((K0 : ℚ) + 2) ^ 4 ≤ (eps / 1000) ^ 2 * (q : ℚ) :=
        le_trans h1 (mul_le_mul_of_nonneg_right heps4 hq_pos.le)
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hq_pos.le 4)
      linarith only [h3,
        show (eps / 1000) ^ 2 * (q : ℚ) * (q : ℚ) ^ 4 =
          (eps / 1000 * (q : ℚ)) ^ 2 * (q : ℚ) ^ 3 by ring]
    calc ((m : ℚ) ^ 2 / (t : ℚ) ^ 2) ^ 2
        = (m : ℚ) ^ 4 / (t : ℚ) ^ 4 := by ring
      _ ≤ ((K0 : ℚ) + 2) ^ 4 * (q : ℚ) ^ 4 / ((q : ℚ) ^ 3 / 8) := by gcongr
      _ = (8 * ((K0 : ℚ) + 2) ^ 4 * (q : ℚ) ^ 4) / (q : ℚ) ^ 3 := by ring
      _ ≤ ((eps / 1000 * (q : ℚ)) ^ 2 * (q : ℚ) ^ 3) / (q : ℚ) ^ 3 :=
        div_le_div_of_nonneg_right hmul (pow_nonneg hq_pos.le 3)
      _ = (eps / 1000 * (q : ℚ)) ^ 2 := by
        have hq3_ne : (q : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 hq_pos.ne'
        field_simp
  by_contra hgt
  push Not at hgt
  have h0 : 0 ≤ eps / 1000 * (q : ℚ) := by positivity
  have := pow_lt_pow_left₀ hgt h0 (by norm_num : 2 ≠ 0)
  linarith

private lemma bounded_local_deficiency_contradiction_aux
    (K0 C_high q t m F1 fpos : ℕ) (hK0_pos : 1 ≤ K0) (hF1_le : F1 ≤ K0)
    (eps b0 θ θ_star α : ℚ) (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (hb0_def : b0 = eps / (16 * ((K0 : ℚ) + 1)))
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ θ_star)
    (hθ_star_def : θ_star = min (1 / 8) (eps / (200 * ((K0 : ℚ) + 1) ^ 2)))
    (hq_pos : 0 < (q : ℚ))
    (hM_q : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 < (q : ℚ))
    (hM_q2 : ((10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps) ^ 4) < (q : ℚ))
    (hfpos : fpos ≤ 2 * q + C_high) (_ht_nn : (0 : ℚ) ≤ (t : ℚ))
    (_hα_nn : 0 ≤ α) (hα_le1 : α ≤ 1)
    (hα_dich : (F1 : ℚ) + α ≥ 1 - θ - (4 * (K0 : ℚ) + 2 * (C_high : ℚ) + 20) / (q : ℚ) ∧
      α ^ 2 - α ≥ -θ - (4 * (K0 : ℚ) + 2 * (C_high : ℚ) + 20) / (q : ℚ))
    (s_small s_large s_low s_tlarge_def : ℚ)
    (hmiss_q : (m.choose 2 : ℚ) ≤ s_small + s_large + ((m : ℚ) + s_low) / 2)
    (hlow_split : s_low ≤ (t : ℚ) * (fpos : ℚ) + s_tlarge_def)
    (hTlarge_bd : s_large + s_tlarge_def / 2 ≤
      ((1 - eps) * (q : ℚ) + 2) / 2 * ((m : ℚ) / (1 - (m : ℚ) / (t : ℚ) ^ 2)))
    (hTsmall_bd : s_small ≤
      ((q : ℚ) ^ 2 * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α)) +
      (12 * ((K0 : ℚ) + 1) ^ 2 * θ * (q : ℚ) ^ 2 +
        50 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) * (q : ℚ)))
    (hm_le2 : (m : ℚ) ≤ ((F1 : ℚ) + α) * (q : ℚ) + (K0 : ℚ) * θ * (q : ℚ) +
      (K0 : ℚ) + (C_high : ℚ))
    (hm_choose_lo : (m.choose 2 : ℚ) ≥
      ((q : ℚ) ^ 2 * (((F1 : ℚ) + α) ^ 2 / 2)) -
      (b0 + (C_high : ℚ) / (q : ℚ)) * ((K0 : ℚ) + 2) * (q : ℚ) ^ 2 - (K0 : ℚ) * (q : ℚ))
    (_hm_over_t2 : (m : ℚ) / (t : ℚ) ^ 2 ≤ 1 / 2)
    (hlarge_m_bd : (m : ℚ) / (1 - (m : ℚ) / (t : ℚ) ^ 2) ≤
      (m : ℚ) + 2 * (m : ℚ) ^ 2 / (t : ℚ) ^ 2)
    (ht_small_q : (t : ℚ) ≤ eps / (2000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2) * (q : ℚ))
    (hm_sq_over_t2 : (m : ℚ) ^ 2 / (t : ℚ) ^ 2 ≤ eps / 1000 * (q : ℚ)) :
    False := by
  have hgap_pos : (eps * ((F1 : ℚ) + α) + α ^ 2 - α) * (q : ℚ) ^ 2 / 2 ≥
      eps / 4 * (q : ℚ) ^ 2 := by
    have h1 : eps * ((F1 : ℚ) + α) + α ^ 2 - α ≥
        eps * (1 - θ - (4 * (K0 : ℚ) + 2 * (C_high : ℚ) + 20) / (q : ℚ)) -
        θ - (4 * (K0 : ℚ) + 2 * (C_high : ℚ) + 20) / (q : ℚ) := by
      nlinarith only [hα_dich.1, hα_dich.2, heps_pos]
    have hθ_eps : θ ≤ eps / 200 := by
      have hK1 : (1 : ℚ) ≤ ((K0 : ℚ) + 1) ^ 2 := by
        have hK0_q : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hK0_pos
        nlinarith only [hK0_q]
      have h2 : θ ≤ eps / (200 * ((K0 : ℚ) + 1) ^ 2) :=
        le_trans hθ_le (hθ_star_def ▸ min_le_right _ _)
      have h3 : eps / (200 * ((K0 : ℚ) + 1) ^ 2) ≤ eps / 200 :=
        div_le_div_of_nonneg_left heps_pos.le (by norm_num) (by linarith only [hK1])
      linarith only [h2, h3]
    have hq_err : (4 * (K0 : ℚ) + 2 * (C_high : ℚ) + 20) / (q : ℚ) ≤ eps / 100 := by
      rw [div_le_iff₀ hq_pos]
      have h4 : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 < (q : ℚ) := hM_q
      have hbig : 100 * (4 * (K0 : ℚ) + 2 * (C_high : ℚ) + 20) ≤ eps * (q : ℚ) := by
        have hB_ge : 1 ≤ 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps := by
          have hK0_q : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hK0_pos
          have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
          rw [le_div_iff₀ heps_pos]
          linarith only [hK0_q, hC_nn, heps_lt]
        have hpow_ge : 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps ≤ (q : ℚ) := by
          have h1 : 1 ≤ (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 2 := by
            nlinarith only [hB_ge]
          nlinarith only [h4, h1, hB_ge]
        rw [div_le_iff₀ heps_pos] at hpow_ge
        have hK0_q : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hK0_pos
        have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
        linarith only [hpow_ge, hK0_q, hC_nn]
      linarith only [hbig]
    have h2 : eps / 2 ≤ eps * ((F1 : ℚ) + α) + α ^ 2 - α := by
      nlinarith only [h1, hθ_eps, hq_err, heps_pos, heps_lt]
    have hq2_nn : 0 ≤ (q : ℚ) ^ 2 / 2 := by positivity
    nlinarith only [h2, hq2_nn]
  have hcomb : (m.choose 2 : ℚ) ≤
      (q : ℚ) ^ 2 * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) +
      ((1 - eps) * (q : ℚ) + 3) / 2 * (m : ℚ) +
      ((1 - eps) * (q : ℚ) + 2) * (eps / 1000 * (q : ℚ)) +
      (t : ℚ) * (fpos : ℚ) / 2 +
      12 * ((K0 : ℚ) + 1) ^ 2 * θ * (q : ℚ) ^ 2 +
      50 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) * (q : ℚ) := by
    have h1m : 0 ≤ ((1 - eps) * (q : ℚ) + 2) := by nlinarith only [heps_lt, hq_pos]
    have hlarge_mul := mul_le_mul_of_nonneg_left hlarge_m_bd
      (by linarith only [h1m] : 0 ≤ ((1 - eps) * (q : ℚ) + 2) / 2)
    have hsq_mul := mul_le_mul_of_nonneg_left hm_sq_over_t2 h1m
    have h2eq : ((1 - eps) * (q : ℚ) + 2) / 2 * (2 * (m : ℚ) ^ 2 / (t : ℚ) ^ 2) =
        ((1 - eps) * (q : ℚ) + 2) * ((m : ℚ) ^ 2 / (t : ℚ) ^ 2) := by ring
    linarith only [hmiss_q, hlow_split, hTlarge_bd, hTsmall_bd, hlarge_mul, hsq_mul, h2eq]
  have hRHS_bd : (m.choose 2 : ℚ) ≤
      (q : ℚ) ^ 2 * (((F1 : ℚ) + α) ^ 2 / 2 - (eps * ((F1 : ℚ) + α) + α ^ 2 - α) / 2) +
      (12 * ((K0 : ℚ) + 1) ^ 2 * θ + (1 - eps) * (K0 : ℚ) * θ / 2 +
        50 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) / (q : ℚ) +
        eps / 1000) * (q : ℚ) ^ 2 +
      10 * ((K0 : ℚ) + 2 + (C_high : ℚ)) * (q : ℚ) + 2 * (t : ℚ) * (q : ℚ) := by
    have hfac_m : 0 ≤ ((1 - eps) * (q : ℚ) + 3) / 2 := by nlinarith only [heps_lt, hq_pos]
    have hm_prod : ((1 - eps) * (q : ℚ) + 3) / 2 * (m : ℚ) ≤
        ((1 - eps) * (q : ℚ) + 3) / 2 *
          (((F1 : ℚ) + α) * (q : ℚ) + (K0 : ℚ) * θ * (q : ℚ) + (K0 : ℚ) + (C_high : ℚ)) :=
      mul_le_mul_of_nonneg_left hm_le2 hfac_m
    have hFpos_t : (t : ℚ) * (fpos : ℚ) / 2 ≤ 2 * (t : ℚ) * (q : ℚ) := by
      have h1 : (fpos : ℚ) ≤ 2 * (q : ℚ) + (C_high : ℚ) := by exact_mod_cast hfpos
      have hC_q : (C_high : ℚ) ≤ (q : ℚ) := by
        have hB_ge : 1 ≤ 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps := by
          have hK0_q : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hK0_pos
          have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
          rw [le_div_iff₀ heps_pos]
          linarith only [hK0_q, hC_nn, heps_lt]
        have hpow_ge : 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps ≤ (q : ℚ) := by
          have h1' : 1 ≤ (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 2 := by
            nlinarith only [hB_ge]
          nlinarith only [hM_q, h1', hB_ge]
        rw [div_le_iff₀ heps_pos] at hpow_ge
        have hK0_q : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hK0_pos
        have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
        have heps_q : eps * (q : ℚ) ≤ (q : ℚ) := mul_le_of_le_one_left hq_pos.le heps_lt.le
        linarith only [hpow_ge, hK0_q, hC_nn, heps_q]
      nlinarith only [h1, hC_q, Nat.cast_nonneg (α := ℚ) t]
    have hFa_le : (F1 : ℚ) + α ≤ (K0 : ℚ) + 1 := by
      have : (F1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hF1_le
      linarith only [this, hα_le1]
    have hθ_1 : θ ≤ 1 :=
      le_trans (le_trans hθ_le (hθ_star_def ▸ min_le_left _ _)) (by norm_num)
    have hK_θ_q : (K0 : ℚ) * θ * (q : ℚ) ≤ (K0 : ℚ) * (q : ℚ) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hθ_1) hq_pos.le
    have hq_ne : (q : ℚ) ≠ 0 := hq_pos.ne'
    have h_alg : ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) +
        (1 - eps) * ((F1 : ℚ) + α) / 2 =
        ((F1 : ℚ) + α) ^ 2 / 2 - (eps * ((F1 : ℚ) + α) + α ^ 2 - α) / 2 := by ring
    have h_t_div : 50 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) / (q : ℚ) * (q : ℚ) ^ 2 =
        50 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) * (q : ℚ) := by field_simp
    have h_eps_q : ((1 - eps) * (q : ℚ) + 2) * (eps / 1000 * (q : ℚ)) ≤
        eps / 1000 * (q : ℚ) ^ 2 + 2 * (q : ℚ) := by
      have h1 : (1 - eps) * (q : ℚ) ≤ (q : ℚ) :=
        mul_le_of_le_one_left hq_pos.le (by linarith only [heps_pos])
      have h2 : eps / 1000 ≤ 1 := by linarith only [heps_lt]
      have h3 : ((1 - eps) * (q : ℚ) + 2) * (eps / 1000 * (q : ℚ)) ≤
          ((q : ℚ) + 2) * (eps / 1000 * (q : ℚ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity)
      have h3' : ((q : ℚ) + 2) * (eps / 1000 * (q : ℚ)) =
          (q : ℚ) * (eps / 1000 * (q : ℚ)) + 2 * (eps / 1000 * (q : ℚ)) := by ring
      have h4 : (q : ℚ) * (eps / 1000 * (q : ℚ)) = eps / 1000 * (q : ℚ) ^ 2 := by ring
      have h5 : 2 * (eps / 1000 * (q : ℚ)) ≤ 2 * (1 * (q : ℚ)) := by
        gcongr
      linarith only [h3, h3', h4, h5]
    have h_lin_m : 3 / 2 * (((F1 : ℚ) + α) * (q : ℚ) + (K0 : ℚ) * θ * (q : ℚ)) +
        ((1 - eps) * (q : ℚ) + 3) / 2 * ((K0 : ℚ) + (C_high : ℚ)) ≤
        10 * ((K0 : ℚ) + 2 + (C_high : ℚ)) * (q : ℚ) - 2 * (q : ℚ) := by
      have hq1 : (1 : ℚ) ≤ (q : ℚ) := by
        have hq_nat : 0 < q := by exact_mod_cast hq_pos
        exact_mod_cast (by omega : 1 ≤ q)
      have h_t1 : 3 / 2 * (((F1 : ℚ) + α) * (q : ℚ) + (K0 : ℚ) * θ * (q : ℚ)) ≤
          3 * ((K0 : ℚ) + 1) * (q : ℚ) := by
        have h1 : ((F1 : ℚ) + α) * (q : ℚ) ≤ ((K0 : ℚ) + 1) * (q : ℚ) :=
          mul_le_mul_of_nonneg_right hFa_le hq_pos.le
        linarith only [h1, hK_θ_q, hq_pos]
      have h_t2 : ((1 - eps) * (q : ℚ) + 3) / 2 * ((K0 : ℚ) + (C_high : ℚ)) ≤
          2 * ((K0 : ℚ) + (C_high : ℚ)) * (q : ℚ) := by
        have hfac : ((1 - eps) * (q : ℚ) + 3) / 2 ≤ 2 * (q : ℚ) := by
          have h_eq : (1 - eps) * (q : ℚ) ≤ (q : ℚ) :=
            mul_le_of_le_one_left hq_pos.le (by linarith only [heps_pos])
          linarith only [h_eq, hq1]
        have hKC_nn : 0 ≤ (K0 : ℚ) + (C_high : ℚ) := by positivity
        calc ((1 - eps) * (q : ℚ) + 3) / 2 * ((K0 : ℚ) + (C_high : ℚ))
            ≤ 2 * (q : ℚ) * ((K0 : ℚ) + (C_high : ℚ)) :=
              mul_le_mul_of_nonneg_right hfac hKC_nn
          _ = 2 * ((K0 : ℚ) + (C_high : ℚ)) * (q : ℚ) := by ring
      have h_diff : 0 ≤ (5 * (K0 : ℚ) + 8 * (C_high : ℚ) + 15) * (q : ℚ) := by positivity
      have h_lin_eq : (5 * (K0 : ℚ) + 8 * (C_high : ℚ) + 15) * (q : ℚ) =
          (10 * ((K0 : ℚ) + 2 + (C_high : ℚ)) * (q : ℚ) - 2 * (q : ℚ)) -
          (3 * ((K0 : ℚ) + 1) * (q : ℚ) + 2 * ((K0 : ℚ) + (C_high : ℚ)) * (q : ℚ)) := by ring
      linarith only [h_t1, h_t2, h_diff, h_lin_eq]
    have h_rem_alg : ((1 - eps) * (q : ℚ) + 3) / 2 *
          (((F1 : ℚ) + α) * (q : ℚ) + (K0 : ℚ) * θ * (q : ℚ) + (K0 : ℚ) + (C_high : ℚ)) =
        (1 - eps) * ((F1 : ℚ) + α) / 2 * (q : ℚ) ^ 2 +
        (1 - eps) * (K0 : ℚ) * θ / 2 * (q : ℚ) ^ 2 +
        3 / 2 * (((F1 : ℚ) + α) * (q : ℚ) + (K0 : ℚ) * θ * (q : ℚ)) +
        ((1 - eps) * (q : ℚ) + 3) / 2 * ((K0 : ℚ) + (C_high : ℚ)) := by ring
    linarith only [hcomb, hm_prod, hFpos_t, h_alg, h_t_div, h_eps_q, h_lin_m, h_rem_alg,
      show (q : ℚ) ^ 2 * (((F1 : ℚ) + α) ^ 2 / 2 - (eps * ((F1 : ℚ) + α) + α ^ 2 - α) / 2) =
        (q : ℚ) ^ 2 * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α) +
        (1 - eps) * ((F1 : ℚ) + α) / 2 * (q : ℚ) ^ 2 by
        rw [← sub_eq_zero]; linear_combination (q : ℚ) ^ 2 * h_alg]
  have herr_sum : (12 * ((K0 : ℚ) + 1) ^ 2 * θ + (1 - eps) * (K0 : ℚ) * θ / 2 +
      50 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) / (q : ℚ) + eps / 1000) * (q : ℚ) ^ 2 +
      (b0 + (C_high : ℚ) / (q : ℚ)) * ((K0 : ℚ) + 2) * (q : ℚ) ^ 2 +
      (K0 : ℚ) * (q : ℚ) + 10 * ((K0 : ℚ) + 2 + (C_high : ℚ)) * (q : ℚ) + 2 * (t : ℚ) * (q : ℚ) <
      eps / 4 * (q : ℚ) ^ 2 := by
    have h1 : 12 * ((K0 : ℚ) + 1) ^ 2 * θ ≤ 12 / 200 * eps := by
      have hle : θ ≤ eps / (200 * ((K0 : ℚ) + 1) ^ 2) := by
        rw [hθ_star_def] at hθ_le; exact le_trans hθ_le (min_le_right _ _)
      have hpos_d : (0 : ℚ) < ((K0 : ℚ) + 1) ^ 2 := by positivity
      calc 12 * ((K0 : ℚ) + 1) ^ 2 * θ
          ≤ 12 * ((K0 : ℚ) + 1) ^ 2 * (eps / (200 * ((K0 : ℚ) + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 12 / 200 * eps := by field_simp
    have h2 : (1 - eps) * (K0 : ℚ) * θ / 2 ≤ 1 / 400 * eps := by
      have hle : θ ≤ eps / (200 * ((K0 : ℚ) + 1) ^ 2) := by
        rw [hθ_star_def] at hθ_le; exact le_trans hθ_le (min_le_right _ _)
      have hK_le : (K0 : ℚ) ≤ ((K0 : ℚ) + 1) ^ 2 := by
        have hK0_q : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hK0_pos
        nlinarith only [hK0_q]
      have h1e : 1 - eps ≤ 1 := by linarith only [heps_pos]
      have h1e_nn : 0 ≤ 1 - eps := by linarith only [heps_lt]
      have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
      have h_mul1 : (1 - eps) * (K0 : ℚ) ≤ 1 * ((K0 : ℚ) + 1) ^ 2 :=
        mul_le_mul h1e hK_le hK0_nn (by norm_num)
      have h_mul2 : (1 - eps) * (K0 : ℚ) * θ ≤
          1 * ((K0 : ℚ) + 1) ^ 2 * (eps / (200 * ((K0 : ℚ) + 1) ^ 2)) :=
        mul_le_mul h_mul1 hle hθ_pos.le (by positivity)
      have hpos_d : (0 : ℚ) < ((K0 : ℚ) + 1) ^ 2 := by positivity
      calc (1 - eps) * (K0 : ℚ) * θ / 2
          ≤ 1 * ((K0 : ℚ) + 1) ^ 2 * (eps / (200 * ((K0 : ℚ) + 1) ^ 2)) / 2 :=
            div_le_div_of_nonneg_right h_mul2 (by norm_num)
        _ = 1 / 400 * eps := by field_simp; norm_num
    have h3 : 50 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) / (q : ℚ) ≤ 1 / 40 * eps := by
      have hpos_d : (0 : ℚ) < ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 := by positivity
      calc 50 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) / (q : ℚ)
          ≤ 50 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 *
              (eps / (2000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2) * (q : ℚ)) / (q : ℚ) := by gcongr
        _ = 1 / 40 * eps := by
            have hq_ne : (q : ℚ) ≠ 0 := hq_pos.ne'
            field_simp; norm_num
    have h4 : b0 * ((K0 : ℚ) + 2) ≤ 3 / 32 * eps := by
      have hK1 : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hK0_pos
      have hfrac : ((K0 : ℚ) + 2) / (16 * ((K0 : ℚ) + 1)) ≤ 3 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hK1]
      calc b0 * ((K0 : ℚ) + 2) = eps * (((K0 : ℚ) + 2) / (16 * ((K0 : ℚ) + 1))) := by
            rw [hb0_def]; ring
        _ ≤ eps * (3 / 32) := mul_le_mul_of_nonneg_left hfrac heps_pos.le
        _ = 3 / 32 * eps := by ring
    have h5 : (C_high : ℚ) / (q : ℚ) * ((K0 : ℚ) + 2) * (q : ℚ) ^ 2 +
        (K0 : ℚ) * (q : ℚ) + 10 * ((K0 : ℚ) + 2 + (C_high : ℚ)) * (q : ℚ) ≤
        eps / 100 * (q : ℚ) ^ 2 := by
      have hq_ne : (q : ℚ) ≠ 0 := hq_pos.ne'
      have hsimp : (C_high : ℚ) / (q : ℚ) * ((K0 : ℚ) + 2) * (q : ℚ) ^ 2 =
          (C_high : ℚ) * ((K0 : ℚ) + 2) * (q : ℚ) := by field_simp
      rw [hsimp]
      have hKC2 : (C_high : ℚ) * ((K0 : ℚ) + 2) + (K0 : ℚ) + 10 * ((K0 : ℚ) + 2 + (C_high : ℚ)) ≤
          20 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 := by
        have hK0_q : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hK0_pos
        nlinarith only [hK0_q, Nat.cast_nonneg (α := ℚ) C_high]
      have hbig : 2000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 < eps * (q : ℚ) := by
        have hB_ge : 1 ≤ 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps := by
          have hK0_q : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hK0_pos
          have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
          rw [le_div_iff₀ heps_pos]
          nlinarith only [hK0_q, hC_nn, heps_lt]
        have hpow_ge : 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps < (q : ℚ) := by
          have h1' : 1 ≤ (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps) ^ 2 := by
            nlinarith only [hB_ge]
          nlinarith only [hM_q2, h1', hB_ge]
        rw [div_lt_iff₀ heps_pos] at hpow_ge
        have hK0_q : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hK0_pos
        have hC_nn : (0 : ℚ) ≤ (C_high : ℚ) := Nat.cast_nonneg _
        nlinarith only [hpow_ge, hK0_q, hC_nn]
      nlinarith only [hKC2, hbig, hq_pos]
    have h6 : 2 * (t : ℚ) * (q : ℚ) ≤ eps / 1000 * (q : ℚ) ^ 2 := by
      have hK_ge : (1 : ℚ) ≤ ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 := by
        have hK0_q : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hK0_pos
        nlinarith only [hK0_q, Nat.cast_nonneg (α := ℚ) C_high]
      have ht_le2 : (t : ℚ) ≤ eps / 2000 * (q : ℚ) := by
        have hden : 2000 ≤ 2000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 := by
          linarith only [hK_ge]
        have hfrac : eps / (2000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2) ≤ eps / 2000 :=
          div_le_div_of_nonneg_left heps_pos.le (by norm_num) hden
        exact le_trans ht_small_q (mul_le_mul_of_nonneg_right hfrac hq_pos.le)
      nlinarith only [ht_le2, hq_pos]
    have hq2_pos : 0 < (q : ℚ) ^ 2 := by positivity
    have hcoeff : 12 * ((K0 : ℚ) + 1) ^ 2 * θ + (1 - eps) * (K0 : ℚ) * θ / 2 +
        50 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) / (q : ℚ) + eps / 1000 +
        b0 * ((K0 : ℚ) + 2) ≤ (12 / 200 + 1 / 400 + 1 / 40 + 1 / 1000 + 3 / 32) * eps := by
      linarith only [h1, h2, h3, h4]
    have h_mul_q2 := mul_le_mul_of_nonneg_right hcoeff hq2_pos.le
    have h_eps_q2 : (12 / 200 + 1 / 400 + 1 / 40 + 1 / 1000 + 3 / 32) * eps * (q : ℚ) ^ 2 +
        eps / 100 * (q : ℚ) ^ 2 + eps / 1000 * (q : ℚ) ^ 2 < eps / 4 * (q : ℚ) ^ 2 := by
      nlinarith only [heps_pos, hq2_pos]
    linarith only [h_mul_q2, h5, h6, h_eps_q2]
  linarith only [hm_choose_lo, hRHS_bd, hgap_pos, herr_sum]

lemma bounded_local_deficiency (K0 : ℕ) (hK0_pos : 1 ≤ K0) (eps : ℚ)
    (heps_pos : 0 < eps) (heps_lt : eps < 1) (C_high : ℕ) :
    ∃ b0 : ℚ, 0 < b0 ∧ ∃ θ_star : ℚ, 0 < θ_star ∧ ∃ Q0 : ℕ, 1 ≤ Q0 ∧
      ∀ (q : ℕ), Q0 ≤ q →
      ∀ (V : Type*) [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (_hfree : C4Free G) (_hcard : Fintype.card V = q ^ 2 + q + 2)
        (_hmax : ∀ v, G.degree v ≤ q + 2)
        (_hhigh : (highSet G q).card ≤ C_high)
        (_hFpos : Fpos G q ≤ 2 * q + C_high)
        (_hgamma : ∀ u v : V, u ≠ v → ¬ G.Adj u v → eps * (q : ℚ) ≤ (N4 (addEdge G u v) : ℚ))
        (l : V) (_hl : l ∈ lowSet G q)
        (_hfl_le : deficiency G q l ≤ (K0 : ℤ))
        (θ : ℚ) (_hθ_pos : 0 < θ) (_hθ_le : θ ≤ θ_star)
        (_hδ : ((G.neighborFinset l ∩ lowSet G q).card : ℚ) ≤ θ * (q : ℚ))
        (_hC : (cfPos G q l : ℚ) ≤ (K0 : ℚ) * θ * (q : ℚ))
        (_hcase : 2 ≤ deficiency G q l ∨ q ≤ 2 * triRegDeg G q l),
        b0 * (q : ℚ) ≤ (((posPartners G q l ∩ lowSet G q).card : ℕ) : ℚ) := by
  let b0 : ℚ := eps / (16 * ((K0 : ℚ) + 1))
  let θ_star : ℚ := min (1 / 8) (eps / (200 * ((K0 : ℚ) + 1) ^ 2))
  have hb0_pos : 0 < b0 := by positivity
  have hθ_star_pos : 0 < θ_star := by positivity
  -- Choose Q0 large enough for all lower-order terms.
  obtain ⟨M, hM⟩ :=
    exists_nat_gt ((10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps) ^ 4)
  let Q0 : ℕ := max 100 M
  refine ⟨b0, hb0_pos, θ_star, hθ_star_pos, Q0, le_trans (by omega) (le_max_left 100 M), ?_⟩
  intro q hq V _ _ G _ hfree hcard hmax hhigh hFpos hgamma l hl hfl_le θ hθ_pos hθ_le hδ hC hcase
  have hq100 : 100 ≤ q := le_trans (le_max_left 100 M) hq
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  have hM_q2 : ((10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps) ^ 4) < (q : ℚ) := by
    have h1 : (M : ℚ) ≤ (q : ℚ) := by exact_mod_cast le_trans (le_max_right 100 M) hq
    linarith
  have hM_q : ((10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4) < (q : ℚ) := by
    have h1 : (1 : ℚ) ≤ (K0 : ℚ) + 1 + (C_high : ℚ) := by
      have : (1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hK0_pos
      linarith [Nat.cast_nonneg (α := ℚ) C_high]
    have h2 : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ≤
        (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps) := by
      have hsq : ((K0 : ℚ) + 1 + (C_high : ℚ)) ≤ ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 := by
        nlinarith
      exact div_le_div_of_nonneg_right (by linarith) heps_pos.le
    calc ((10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4)
        ≤ ((10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 / eps) ^ 4) :=
          pow_le_pow_left₀ (by positivity) h2 4
      _ < (q : ℚ) := hM_q2
  by_contra hlt_b
  push Not at hlt_b
  let k := (deficiency G q l).toNat
  have hk_pos : 1 ≤ k := by have := mem_lowSet.mp hl; omega
  have hk_le : k ≤ K0 := by omega
  let F1 : ℕ := k - 1
  have hF1_add : F1 + 1 = k := Nat.sub_add_cancel hk_pos
  have hfl_eq : (deficiency G q l : ℤ) = (k : ℤ) :=
    (Int.toNat_of_nonneg (mem_lowSet.mp hl).le).symm
  let α : ℚ := 2 * (triCount G l : ℚ) / (q : ℚ)
  have hα_nn : 0 ≤ α := by positivity
  have h2tri_le_deg : 2 * triCount G l ≤ G.degree l := by
    rw [← two_mul_triCount_eq (G := G) l]
    calc ∑ w ∈ G.neighborFinset l, codeg G l w
        ≤ ∑ _w ∈ G.neighborFinset l, 1 := Finset.sum_le_sum fun w hw =>
          hfree l w (G.ne_of_adj (adj_of_mem_nf hw))
      _ = G.degree l := by simp [card_neighborFinset_eq_degree]
  have hdeg_le_q : G.degree l ≤ q := by
    have := mem_lowSet.mp hl
    unfold deficiency at this
    omega
  have hα_le_one : α ≤ 1 := by
    rw [div_le_one hq_pos]
    exact_mod_cast le_trans h2tri_le_deg hdeg_le_q
  -- Prove α^2 - α ≥ -θ - O(1/q) and F1 + α ≥ 1 - θ - O(1/q).
  let dR := (G.neighborFinset l ∩ regSet G q).card
  let ul := triRegDeg G q l
  have hdR_ge : (1 - θ) * (q : ℚ) - (K0 : ℚ) - (C_high : ℚ) ≤ (dR : ℚ) := by
    have hdeg_eq : G.degree l =
        dR + (G.neighborFinset l ∩ lowSet G q).card + (G.neighborFinset l ∩ highSet G q).card := by
      rw [← card_neighborFinset_eq_degree]
      have h1 : G.neighborFinset l =
          (G.neighborFinset l ∩ regSet G q) ∪
          ((G.neighborFinset l ∩ lowSet G q) ∪ (G.neighborFinset l ∩ highSet G q)) := by
        ext x
        simp only [mem_union, mem_inter, mem_neighborFinset, mem_regSet, mem_lowSet, mem_highSet]
        by_cases hx : G.Adj l x
        · simp [hx]; omega
        · simp [hx]
      have hd1 : Disjoint (G.neighborFinset l ∩ regSet G q)
          ((G.neighborFinset l ∩ lowSet G q) ∪ (G.neighborFinset l ∩ highSet G q)) := by
        refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
        simp only [mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet] at hx1 hx2
        omega
      have hd2 : Disjoint (G.neighborFinset l ∩ lowSet G q)
          (G.neighborFinset l ∩ highSet G q) := by
        refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
        simp only [mem_inter, mem_lowSet, mem_highSet] at hx1 hx2
        omega
      conv_lhs => rw [h1]
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
      dsimp only [dR]; omega
    have hhigh_N : ((G.neighborFinset l ∩ highSet G q).card : ℚ) ≤ (C_high : ℚ) := by
      exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
    have hdeg_l : (G.degree l : ℚ) = (q : ℚ) + 1 - (k : ℚ) := by
      unfold deficiency at hfl_eq
      exact_mod_cast (by omega : (G.degree l : ℤ) = (q : ℤ) + 1 - (k : ℤ))
    have hk_q : (k : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hk_le
    have hdeg_eq_q : (G.degree l : ℚ) = (dR : ℚ) +
        ((G.neighborFinset l ∩ lowSet G q).card : ℚ) +
        ((G.neighborFinset l ∩ highSet G q).card : ℚ) := by exact_mod_cast hdeg_eq
    linarith
  have htri_bd := two_mul_triCount_between_triRegDeg hfree (q := q) (l := l)
  have hdich := triRegDeg_dichotomy hfree q hcard C_high hFpos hl K0 hfl_le
  have hθ_18 : θ ≤ 1 / 8 := le_trans hθ_le (min_le_left _ _)
  have hα_dich : (F1 : ℚ) + α ≥ 1 - θ - (4 * (K0 : ℚ) + 2 * (C_high : ℚ) + 20) / (q : ℚ) ∧
      α ^ 2 - α ≥ -θ - (4 * (K0 : ℚ) + 2 * (C_high : ℚ) + 20) / (q : ℚ) := by
    by_cases hul : 2 * ul < q
    · have hF1_ge : 1 ≤ F1 := by
        rcases hcase with h2 | hq2
        · omega
        · omega
      have hul_bd : ul ≤ 4 * (K0 + 3) + C_high :=
        hul_bd_case1_aux K0 C_high q ul dR eps θ heps_pos heps_lt hθ_18 hM_q hul hdR_ge hdich
      have h2tri_bd : (2 * triCount G l : ℚ) ≤
          θ * (q : ℚ) + (4 * ((K0 : ℚ) + 3) + 2 * (C_high : ℚ)) := by
        have hhigh_N : ((G.neighborFinset l ∩ highSet G q).card : ℚ) ≤ (C_high : ℚ) := by
          exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
        have h2t : (2 * triCount G l : ℚ) ≤ (ul : ℚ) +
            ((G.neighborFinset l ∩ lowSet G q).card : ℚ) +
            ((G.neighborFinset l ∩ highSet G q).card : ℚ) := by exact_mod_cast htri_bd.2
        have hul_q : (ul : ℚ) ≤ 4 * ((K0 : ℚ) + 3) + (C_high : ℚ) := by exact_mod_cast hul_bd
        linarith
      have hα_bd : α ≤ θ + (4 * (K0 : ℚ) + 2 * (C_high : ℚ) + 20) / (q : ℚ) := by
        rw [show α = (2 * (triCount G l : ℚ)) / (q : ℚ) from rfl, div_le_iff₀ hq_pos]
        have h1 : (θ + (4 * (K0 : ℚ) + 2 * (C_high : ℚ) + 20) / (q : ℚ)) * (q : ℚ) =
            θ * (q : ℚ) + (4 * (K0 : ℚ) + 2 * (C_high : ℚ) + 20) := by field_simp
        rw [h1]; linarith
      constructor
      · have hF1_q : (1 : ℚ) ≤ (F1 : ℚ) := by exact_mod_cast hF1_ge
        have herr : 0 ≤ (4 * (K0 : ℚ) + 2 * (C_high : ℚ) + 20) / (q : ℚ) := by positivity
        linarith
      · have hsq : 0 ≤ α ^ 2 := sq_nonneg α
        linarith
    · -- Case q ≤ 2 * ul
      have hq2ul : q ≤ 2 * ul := by omega
      have hgap : dR - ul - 1 ≤ 2 * K0 + 5 + C_high :=
        hgap_case2_aux K0 C_high q ul dR eps heps_pos heps_lt hM_q hq2ul hdich
      have hul_ge : (1 - θ) * (q : ℚ) - (3 * (K0 : ℚ) + 6 + 2 * (C_high : ℚ)) ≤ (ul : ℚ) := by
        have h1 : (dR : ℚ) - (ul : ℚ) - 1 ≤ (2 * (K0 : ℚ) + 5 + (C_high : ℚ)) := by
          have : (dR : ℚ) ≤ (ul : ℚ) + 1 + (2 * (K0 : ℚ) + 5 + (C_high : ℚ)) := by
            exact_mod_cast (by omega : dR ≤ ul + 1 + (2 * K0 + 5 + C_high))
          linarith only [this]
        linarith only [h1, hdR_ge]
      have hα_ge : 1 - θ - (4 * (K0 : ℚ) + 2 * (C_high : ℚ) + 20) / (q : ℚ) ≤ α := by
        have h2t : (ul : ℚ) ≤ 2 * (triCount G l : ℚ) := by exact_mod_cast htri_bd.1
        rw [show α = (2 * (triCount G l : ℚ)) / (q : ℚ) from rfl, le_div_iff₀ hq_pos]
        have h1 : (1 - θ - (4 * (K0 : ℚ) + 2 * (C_high : ℚ) + 20) / (q : ℚ)) * (q : ℚ) =
            (1 - θ) * (q : ℚ) - (4 * (K0 : ℚ) + 2 * (C_high : ℚ) + 20) := by
          have hq_ne : (q : ℚ) ≠ 0 := hq_pos.ne'
          rw [sub_mul, div_mul_cancel₀ _ hq_ne]
        rw [h1]; linarith only [hul_ge, h2t]
      constructor
      · linarith only [Nat.cast_nonneg (α := ℚ) F1, hα_ge]
      · have h1 : -(1 - α) ≤ α ^ 2 - α := by
          have : α ^ 2 - α + (1 - α) = (1 - α) ^ 2 := by ring
          linarith only [this, sq_nonneg (1 - α)]
        linarith only [h1, hα_ge]
  -- Now bound m and compare m.choose 2 with small + large blocks!
  let S_m := posPartners G q l ∩ regSet G q
  let S_b := posPartners G q l ∩ lowSet G q
  let m := S_m.card
  let b := S_b.card
  have hb_lt : (b : ℚ) < b0 * (q : ℚ) := hlt_b
  have hPl_split : (posPartners G q l).card =
      m + b + (posPartners G q l ∩ highSet G q).card := by
    have h1 : posPartners G q l = S_m ∪ (S_b ∪ (posPartners G q l ∩ highSet G q)) := by
      ext v
      simp only [S_m, S_b, mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet]
      by_cases hv : v ∈ posPartners G q l
      · simp only [hv, true_and, true_iff]; omega
      · simp only [hv, false_and, or_self]
    have hd1 : Disjoint S_m (S_b ∪ (posPartners G q l ∩ highSet G q)) := by
      refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
      simp only [S_m, S_b, mem_union, mem_inter, mem_regSet, mem_lowSet, mem_highSet] at h1 h2
      omega
    have hd2 : Disjoint S_b (posPartners G q l ∩ highSet G q) := by
      refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
      simp only [S_b, mem_inter, mem_lowSet, mem_highSet] at h1 h2
      omega
    conv_lhs => rw [h1]
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, ← Nat.add_assoc]
  have hPl_bd := posPartners_low_card_bounds hfree q hmax hcard hl
  have hm_bounds : ((F1 : ℚ) + α) * (q : ℚ) - (b0 * (q : ℚ) + (C_high : ℚ) + (C_high : ℚ)) ≤
    (m : ℚ) ∧
      (m : ℚ) ≤ ((F1 : ℚ) + α) * (q : ℚ) + (K0 : ℚ) * θ * (q : ℚ) + (K0 : ℚ) + (C_high : ℚ) := by
    have hF1_q : (deficiency G q l - 1 : ℤ) = (F1 : ℤ) := by omega
    have hcf_ge : -(C_high : ℚ) ≤ (cf G q l : ℚ) := by
      have h1 := cfPos_sub_high_le_cf hmax l
      have h2 : (G.neighborFinset l ∩ highSet G q).card ≤ C_high :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
      have h3 : -(C_high : ℤ) ≤ cf G q l := by omega
      exact_mod_cast h3
    have hcf_le : (cf G q l : ℚ) ≤ (K0 : ℚ) * θ * (q : ℚ) :=
      le_trans (by exact_mod_cast cf_le_cfPos G q l) hC
    have hhigh_p : ((posPartners G q l ∩ highSet G q).card : ℚ) ≤ (C_high : ℚ) := by
      exact_mod_cast le_trans (Finset.card_le_card Finset.inter_subset_right) hhigh
    have hhigh_q : ((highSet G q).card : ℚ) ≤ (C_high : ℚ) := by exact_mod_cast hhigh
    have hPl_lo : ((F1 : ℚ) + α) * (q : ℚ) + (deficiency G q l : ℚ) + (cf G q l : ℚ) ≤
        ((posPartners G q l).card : ℚ) := by
      have hlo : (((F1 : ℤ) * (q : ℤ) + deficiency G q l + cf G q l +
          2 * (triCount G l : ℤ) : ℤ) : ℚ) ≤ ((posPartners G q l).card : ℚ) := by
        rw [← hF1_q]; exact_mod_cast hPl_bd.1
      have hαq : α * (q : ℚ) = 2 * (triCount G l : ℚ) := by
        unfold α; field_simp
      push_cast at hlo
      linarith
    have hPl_hi : ((posPartners G q l).card : ℚ) ≤
        ((F1 : ℚ) + α) * (q : ℚ) + (deficiency G q l : ℚ) + (cf G q l : ℚ) + (C_high : ℚ) := by
      have hhi : ((posPartners G q l).card : ℚ) ≤
          (((F1 : ℤ) * (q : ℤ) + deficiency G q l + cf G q l +
            2 * (triCount G l : ℤ) + ((highSet G q).card : ℤ) : ℤ) : ℚ) := by
        rw [← hF1_q]; exact_mod_cast hPl_bd.2
      have hαq : α * (q : ℚ) = 2 * (triCount G l : ℚ) := by
        unfold α; field_simp
      push_cast at hhi
      linarith
    have hsplit_q : ((posPartners G q l).card : ℚ) =
        (m : ℚ) + (b : ℚ) + ((posPartners G q l ∩ highSet G q).card : ℚ) := by
      exact_mod_cast hPl_split
    have hfl_nn : 0 ≤ (deficiency G q l : ℚ) := by exact_mod_cast (mem_lowSet.mp hl).le
    have hfl_K0 : (deficiency G q l : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast hfl_le
    constructor
    · linarith only [hPl_lo, hsplit_q, hb_lt, hhigh_p, hcf_ge, hfl_nn]
    · have hb_nn : (0 : ℚ) ≤ (b : ℚ) := Nat.cast_nonneg _
      have hhp_nn : (0 : ℚ) ≤ ((posPartners G q l ∩ highSet G q).card : ℚ) := Nat.cast_nonneg _
      linarith only [hPl_hi, hsplit_q, hcf_le, hfl_K0, hhigh_q, hb_nn, hhp_nn]
  -- Choose t ≈ q^(3/4)
  let t : ℕ := Nat.sqrt (Nat.sqrt (q ^ 3)) + 1
  have ht_pos : 0 < t := Nat.succ_pos _
  have ht_bd := nat_sqrt_fourth_bounds q (by omega)
  have hθ_K0_bd : (K0 : ℚ) * θ ≤ 1 / 2 := by
    have h1 : θ ≤ eps / (200 * ((K0 : ℚ) + 1) ^ 2) := le_trans hθ_le (min_le_right _ _)
    have hK0_nn : (0 : ℚ) ≤ (K0 : ℚ) := Nat.cast_nonneg _
    have h2 : θ ≤ 1 / (200 * ((K0 : ℚ) + 1)) := by
      have hden : 200 * ((K0 : ℚ) + 1) ≤ 200 * ((K0 : ℚ) + 1) ^ 2 := by nlinarith only [hK0_nn]
      calc θ ≤ eps / (200 * ((K0 : ℚ) + 1) ^ 2) := h1
        _ ≤ 1 / (200 * ((K0 : ℚ) + 1) ^ 2) :=
          div_le_div_of_nonneg_right heps_lt.le (by positivity)
        _ ≤ 1 / (200 * ((K0 : ℚ) + 1)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have hmul := mul_le_mul_of_nonneg_left h2 hK0_nn
    have h3 : (K0 : ℚ) * (1 / (200 * ((K0 : ℚ) + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hK0_nn]
    exact le_trans hmul h3
  have hm_lt_t2 : (m : ℚ) < (t : ℚ) ^ 2 :=
    hm_lt_t2_bounded_aux m K0 C_high q t F1 eps α θ heps_pos heps_lt hM_q
      (by omega) hα_le_one hθ_K0_bd hm_bounds.2 (by omega) ht_bd.1 ht_pos
  -- Split V into T_small and T_large
  let T_small := Finset.univ.filter fun v => mv G q l v < t
  let T_large := Finset.univ.filter fun v => t ≤ mv G q l v
  have hpart_V : (Finset.univ : Finset V) = T_small ∪ T_large := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, T_small, T_large]
    exact (iff_true_intro (lt_or_ge (mv G q l v) t)).symm
  have hdisj_V : Disjoint T_small T_large := by
    refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, T_small, T_large] at h1 h2
    exact absurd h1 (not_lt.mpr h2)
  -- Apply missing_reg_pairs_le and bound T_small
  have hmiss := missing_reg_pairs_le hfree q hcard l
  have hmiss_q : (m.choose 2 : ℚ) ≤
      (∑ v ∈ T_small, ((mv G q l v).choose 2 : ℚ)) +
      (∑ v ∈ T_large, ((mv G q l v).choose 2 : ℚ)) +
      ((m : ℚ) + ∑ v ∈ lowSet G q, ((deficiency G q v).toNat : ℚ) * (mv G q l v : ℚ)) / 2 := by
    have h1 : ∑ v : V, (mv G q l v).choose 2 =
        (∑ v ∈ T_small, (mv G q l v).choose 2) + (∑ v ∈ T_large, (mv G q l v).choose 2) := by
      rw [← Finset.sum_union hdisj_V, ← hpart_V]
    have h2 : (m.choose 2 : ℚ) ≤
        ((∑ v : V, (mv G q l v).choose 2 : ℕ) : ℚ) +
        ((m + ∑ v ∈ lowSet G q, (deficiency G q v).toNat * mv G q l v : ℕ) : ℚ) / 2 := by
      have hmiss' : m.choose 2 ≤ ∑ v, (mv G q l v).choose 2 +
          (m + ∑ v ∈ lowSet G q, (deficiency G q v).toNat * mv G q l v) / 2 := hmiss
      have hcast := (Nat.cast_le (α := ℚ)).mpr hmiss'
      rw [Nat.cast_add] at hcast
      have hdiv : (((m + ∑ v ∈ lowSet G q, (deficiency G q v).toNat * mv G q l v) / 2 : ℕ) : ℚ) ≤
          ((m + ∑ v ∈ lowSet G q, (deficiency G q v).toNat * mv G q l v : ℕ) : ℚ) / 2 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self _ 2
      linarith only [hcast, hdiv]
    push_cast [h1] at h2
    exact h2
  -- Split ∑ v ∈ lowSet, f_v * mv into T_small ∩ lowSet and T_large ∩ lowSet!
  have hlow_split : ∑ v ∈ lowSet G q, ((deficiency G q v).toNat : ℚ) * (mv G q l v : ℚ) ≤
      (t : ℚ) * (Fpos G q : ℚ) +
      ∑ v ∈ T_large, ((deficiency G q v).toNat : ℚ) * (mv G q l v : ℚ) := by
    have hsub1 : lowSet G q ∩ T_small ⊆ lowSet G q := Finset.inter_subset_left
    have hpart_low : lowSet G q = (lowSet G q ∩ T_small) ∪ (lowSet G q ∩ T_large) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        T_small, T_large]
      by_cases hv : v ∈ lowSet G q
      · simp only [hv, true_and, true_iff]; exact lt_or_ge (mv G q l v) t
      · simp only [hv, false_and, or_self]
    have hdisj_low : Disjoint (lowSet G q ∩ T_small) (lowSet G q ∩ T_large) := by
      refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        T_small, T_large] at h1 h2
      exact absurd h1.2 (not_lt.mpr h2.2)
    rw [hpart_low, Finset.sum_union hdisj_low]
    refine add_le_add ?_ ?_
    · calc ∑ v ∈ lowSet G q ∩ T_small, ((deficiency G q v).toNat : ℚ) * (mv G q l v : ℚ)
          ≤ ∑ v ∈ lowSet G q ∩ T_small, ((deficiency G q v).toNat : ℚ) * (t : ℚ) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hvt : mv G q l v ≤ t := le_of_lt (Finset.mem_filter.mp (mem_inter.mp hv).2).2
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hvt) (Nat.cast_nonneg _)
        _ = (t : ℚ) * ∑ v ∈ lowSet G q ∩ T_small, ((deficiency G q v).toNat : ℚ) := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ (t : ℚ) * (Fpos G q : ℚ) := by
            have hle : ∑ v ∈ lowSet G q ∩ T_small, ((deficiency G q v).toNat : ℚ) ≤
              (Fpos G q : ℚ) := by
              unfold Fpos; push_cast
              exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
            exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  -- Bound T_large sum using mv_add_defPos_le_of_hgamma and large_blocks_total_size
  have hTlarge_bd : (∑ v ∈ T_large, ((mv G q l v).choose 2 : ℚ)) +
      (∑ v ∈ T_large, ((deficiency G q v).toNat : ℚ) * (mv G q l v : ℚ)) / 2 ≤
      ((1 - eps) * (q : ℚ) + 2) / 2 *
        ((m : ℚ) / (1 - (m : ℚ) / (t : ℚ) ^ 2)) := by
    have heach : ∀ v ∈ T_large,
        ((mv G q l v).choose 2 : ℚ) + ((deficiency G q v).toNat : ℚ) * (mv G q l v : ℚ) / 2 ≤
        ((1 - eps) * (q : ℚ) + 2) / 2 * (mv G q l v : ℚ) := by
      intro v hv
      have hvt : t ≤ mv G q l v := (Finset.mem_filter.mp hv).2
      have hmv_pos : 0 < mv G q l v := lt_of_lt_of_le ht_pos hvt
      have hbd := mv_add_defPos_le_of_hgamma hfree hmax eps hgamma hl hmv_pos
      rw [choose_two_cast (mv G q l v)]
      have hmv0 : (0 : ℚ) ≤ (mv G q l v : ℚ) := Nat.cast_nonneg _
      have h1 : (mv G q l v : ℚ) * ((mv G q l v : ℚ) - 1) / 2 +
          ((deficiency G q v).toNat : ℚ) * (mv G q l v : ℚ) / 2 =
          ((mv G q l v : ℚ) - 1 + ((deficiency G q v).toNat : ℚ)) / 2 * (mv G q l v : ℚ) := by
        ring
      have h2 : ((mv G q l v : ℚ) - 1 + ((deficiency G q v).toNat : ℚ)) / 2 ≤
          ((1 - eps) * (q : ℚ) + 2) / 2 := by
        linarith only [hbd]
      rw [h1]
      exact mul_le_mul_of_nonneg_right h2 hmv0
    have hsum_le : (∑ v ∈ T_large, ((mv G q l v).choose 2 : ℚ)) +
        (∑ v ∈ T_large, ((deficiency G q v).toNat : ℚ) * (mv G q l v : ℚ)) / 2 ≤
        ((1 - eps) * (q : ℚ) + 2) / 2 * (∑ v ∈ T_large, (mv G q l v : ℚ)) := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum heach
    have hlarge := (large_blocks_total_size hfree q l T_large t ht_pos
      (fun v hv => (Finset.mem_filter.mp hv).2) hm_lt_t2).1
    have hfac : 0 ≤ ((1 - eps) * (q : ℚ) + 2) / 2 := by
      have : 0 ≤ 1 - eps := by linarith
      positivity
    exact le_trans hsum_le (mul_le_mul_of_nonneg_left hlarge hfac)
  -- Bound T_small sum
  have hTsmall_bd : ∑ v ∈ T_small, ((mv G q l v).choose 2 : ℚ) ≤
      ((q : ℚ) ^ 2 * ((F1 : ℚ) * ((F1 : ℚ) - 1) / 2 + (F1 : ℚ) * α)) +
      (12 * ((K0 : ℚ) + 1) ^ 2 * θ * (q : ℚ) ^ 2 +
        50 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2 * (t : ℚ) * (q : ℚ)) :=
    hTsmall_bd_bounded_aux hfree hmax hcard C_high hhigh hFpos K0 eps θ α heps_pos heps_lt
      hθ_pos hθ_18 hM_q l hl hfl_eq hk_le hF1_add hδ hC rfl h2tri_le_deg hdeg_le_q
      t ht_pos ht_bd.2 T_small (fun v hv => (Finset.mem_filter.mp hv).2) hq_pos (by omega)
  -- Now combine hmiss_q, hlow_split, hTlarge_bd, hTsmall_bd, and hm_bounds to get contradiction!
  have hm_le : (m : ℚ) ≤ ((K0 : ℚ) + 2) * (q : ℚ) := by
    have hF1_K : (F1 : ℚ) ≤ (K0 : ℚ) := by exact_mod_cast (by omega : F1 ≤ K0)
    have h1 : (K0 : ℚ) + (C_high : ℚ) ≤ (q : ℚ) / 100 := by
      have h4 : (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 < (q : ℚ) := by
        calc (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4
            ≤ (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) / eps) ^ 4 :=
              pow_le_pow_left₀ (by positivity) (le_div_self (by positivity) heps_pos heps_lt.le) 4
          _ < (q : ℚ) := hM_q
      have hX_ge1 : (1 : ℚ) ≤ 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) := by
        linarith only [Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
      have hX_pow : 10000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ≤
          (10000 * ((K0 : ℚ) + 1 + (C_high : ℚ))) ^ 4 := le_self_pow₀ hX_ge1 (by norm_num)
      linarith only [h4, hX_pow, Nat.cast_nonneg (α := ℚ) K0, Nat.cast_nonneg (α := ℚ) C_high]
    have h1_q : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (by omega : 1 ≤ q)
    nlinarith only [hm_bounds.2, hF1_K, h1, hα_le_one, hθ_K0_bd, hq_pos, h1_q,
      Nat.cast_nonneg (α := ℚ) C_high, Nat.cast_nonneg (α := ℚ) K0]
  have hm_choose_lo : (m.choose 2 : ℚ) ≥
      ((q : ℚ) ^ 2 * (((F1 : ℚ) + α) ^ 2 / 2)) -
      (b0 + (C_high : ℚ) / (q : ℚ)) * ((K0 : ℚ) + 2) * (q : ℚ) ^ 2 - (K0 : ℚ) * (q : ℚ) :=
    hm_choose_lo_bounded_aux K0 C_high q m F1 eps b0 α heps_pos heps_lt rfl hb0_pos hM_q2
      hq_pos (by omega) hα_nn hα_le_one (by linarith only [hm_bounds.1]) hm_le
  -- Also m / (1 - m / t^2) ≤ m + 2 * m^2 / t^2 (since m / t^2 ≤ 1/2)
  have hm_over_t2 : (m : ℚ) / (t : ℚ) ^ 2 ≤ 1 / 2 :=
    hm_over_t2_bounded_aux K0 C_high q t m eps heps_pos heps_lt hM_q (by omega) ht_pos ht_bd.1
      hm_le
  have hlarge_m_bd : (m : ℚ) / (1 - (m : ℚ) / (t : ℚ) ^ 2) ≤ (m : ℚ) +
    2 * (m : ℚ) ^ 2 / (t : ℚ) ^ 2 := by
    have hden_pos : 0 < 1 - (m : ℚ) / (t : ℚ) ^ 2 := by linarith only [hm_over_t2]
    rw [div_le_iff₀ hden_pos]
    have h_alg : ((m : ℚ) + 2 * (m : ℚ) ^ 2 / (t : ℚ) ^ 2) * (1 - (m : ℚ) / (t : ℚ) ^ 2) -
        (m : ℚ) = (m : ℚ) ^ 2 / (t : ℚ) ^ 2 * (1 - 2 * ((m : ℚ) / (t : ℚ) ^ 2)) := by ring
    have h_nonneg : 0 ≤ (m : ℚ) ^ 2 / (t : ℚ) ^ 2 * (1 - 2 * ((m : ℚ) / (t : ℚ) ^ 2)) :=
      mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith only [hm_over_t2])
    linarith only [h_alg, h_nonneg]
  have ht_small_q : (t : ℚ) ≤ eps / (2000 * ((K0 : ℚ) + 1 + (C_high : ℚ)) ^ 2) * (q : ℚ) :=
    ht_small_q_bounded_aux K0 C_high q t hK0_pos eps heps_pos heps_lt hM_q2 hq_pos ht_pos ht_bd.2
  have hm_sq_over_t2 : (m : ℚ) ^ 2 / (t : ℚ) ^ 2 ≤ eps / 1000 * (q : ℚ) :=
    hm_sq_over_t2_bounded_aux K0 C_high q t m hK0_pos eps heps_pos heps_lt hM_q2 (by omega)
      hq_pos ht_pos ht_bd.1 hm_le
  exact bounded_local_deficiency_contradiction_aux K0 C_high q t m F1 (Fpos G q)
    hK0_pos (by omega) eps b0 θ θ_star α heps_pos heps_lt rfl hθ_pos hθ_le rfl hq_pos
    hM_q hM_q2 hFpos (Nat.cast_nonneg _) hα_nn hα_le_one hα_dich
    (∑ v ∈ T_small, ((mv G q l v).choose 2 : ℚ))
    (∑ v ∈ T_large, ((mv G q l v).choose 2 : ℚ))
    (∑ v ∈ lowSet G q, ((deficiency G q v).toNat : ℚ) * (mv G q l v : ℚ))
    (∑ v ∈ T_large, ((deficiency G q v).toNat : ℚ) * (mv G q l v : ℚ))
    hmiss_q hlow_split hTlarge_bd
    hTsmall_bd hm_bounds.2 hm_choose_lo hm_over_t2 hlarge_m_bd ht_small_q hm_sq_over_t2


end Section4

end Erdos60Ws45
