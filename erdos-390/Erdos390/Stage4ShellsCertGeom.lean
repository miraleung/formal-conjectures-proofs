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
public import Erdos390.Stage4ShellsCertCommon

/-!
# Stage 4.2 Shell Solver — Finite-`T0` Grid Geometry, Convolutions, and Operator Reduction
-/

@[expose] public section

open scoped Nat BigOperators
open Finset Erdos390Stage4ShellsCore Erdos390Stage4ShellsBin Erdos390Stage4ShellsBridge
open Erdos390Stage4ShellsCertCommon

namespace Erdos390Stage4ShellsCertGeom

/-! ### Section 5a: Finite-`T0` Partner, Triple, Difference, and Regime Index Lemmas -/

/-- Exact 4-regime classification of a shell `k` based on where its partner `T - k` lands:
`0` if `T - k ∉ Icc A B`, `1` if `k_split ≤ T - k ≤ B`,
`2` if `A0 + 228 * hf ≤ T - k < k_split`, `3` if `A ≤ T - k < A0 + 228 * hf`. -/
def regOf (T0 T A B k_split k : ℕ) : Fin 4 :=
  if T < k + A ∨ B < T - k then 0
  else if k_split ≤ T - k then 1
  else if A0 T0 k_split + 228 * hf T0 ≤ T - k then 2
  else 3

/-- Exact sound 4-regime indicator for fine bin `q` on cell `[tL_num / 6400, tR_num / 6400]`. -/
def regMask (tL_num tR_num q : ℕ) (r : Fin 4) : Bool :=
  let ylo : ℤ := 3 * (tL_num : ℤ) - 16 * (72 + (q : ℤ) + 1)
  let yhi : ℤ := 3 * (tR_num : ℤ) - 16 * (72 + (q : ℤ))
  match r.1 with
  | 0 => decide (16 * 780 ≤ yhi ∨ ylo ≤ 16 * 72)
  | 1 => decide (16 * 420 < yhi ∧ (ylo < 16 * 780 ∨ 345 ≤ q))
  | 2 => decide (16 * 300 < yhi ∧ ylo ≤ 16 * 420)
  | _ => decide (16 * 72 < yhi ∧ ylo ≤ 16 * 300)

/-- Partner fine-bin lower/upper indices on cell `[tL_num / 6400, tR_num / 6400]`. -/
def partnerQMin (tL_num q : ℕ) : ℕ :=
  let ylo : ℤ := 3 * (tL_num : ℤ) - 16 * (72 + (q : ℤ) + 1)
  Int.toNat ((ylo - 16 * 72 - 1) / 16)

def partnerQMax (tR_num q : ℕ) : ℕ :=
  let yhi : ℤ := 3 * (tR_num : ℤ) - 16 * (72 + (q : ℤ))
  min 707 (Int.toNat ((yhi - 16 * 72 - 1) / 16))

/-- Auxiliary `ℤ` sandwich for `1200 * hf T0`. -/
private lemma hf_mul_1200_bounds {T0 : ℕ} :
    (T0 : ℤ) + 1201 ≤ 1200 * (hf T0 : ℤ) ∧ 1200 * (hf T0 : ℤ) ≤ (T0 : ℤ) + 2400 := by
  unfold hf
  omega

/-- Auxiliary `ℤ` sandwich for `k` inside its fine bin `q = fineBin T0 k_split k`. -/
private lemma fineBin_mem_int_bounds {T0 A k_split k : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hks_hi : k_split ≤ 35 * T0 / 100 + 2) (hAk : A ≤ k) :
    (A0 T0 k_split : ℤ) + (fineBin T0 k_split k : ℤ) * (hf T0 : ℤ) ≤ (k : ℤ) ∧
    (k : ℤ) < (A0 T0 k_split : ℤ) + ((fineBin T0 k_split k : ℤ) + 1) * (hf T0 : ℤ) := by
  have hA0 := A0_lt_A hT0 hA_lo hks_hi
  have hhf : 0 < hf T0 := by unfold hf; omega
  have h1 : fineBin T0 k_split k * hf T0 ≤ k - A0 T0 k_split := by
    unfold fineBin
    exact Nat.div_mul_le_self (k - A0 T0 k_split) (hf T0)
  have h2 : k - A0 T0 k_split < (fineBin T0 k_split k + 1) * hf T0 := by
    unfold fineBin
    have := Nat.lt_mul_div_succ (k - A0 T0 k_split) hhf
    rw [Nat.mul_comm] at this
    exact this
  have h1z : (fineBin T0 k_split k : ℤ) * (hf T0 : ℤ) ≤ ((k - A0 T0 k_split : ℕ) : ℤ) := by
    exact_mod_cast h1
  have h2z : ((k - A0 T0 k_split : ℕ) : ℤ) < ((fineBin T0 k_split k + 1 : ℕ) : ℤ) * (hf T0 : ℤ) := by
    exact_mod_cast h2
  push_cast at h2z
  omega
private lemma grid_point_19200_bounds {T0 k_split m : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hm : m ≤ 708) :
    16 * (72 + (m : ℤ)) * (T0 : ℤ) - 10 ^ 8 ≤
      19200 * ((A0 T0 k_split : ℤ) + (m : ℤ) * (hf T0 : ℤ)) ∧
    19200 * ((A0 T0 k_split : ℤ) + (m : ℤ) * (hf T0 : ℤ)) ≤
      16 * (72 + (m : ℤ)) * (T0 : ℤ) + 10 ^ 8 := by
  have h348 : (A0 T0 k_split : ℤ) + 348 * (hf T0 : ℤ) = (k_split : ℤ) := by
    exact_mod_cast A0_add_348_hf hT0 hks_lo
  have ⟨hhf_lo, hhf_hi⟩ := hf_mul_1200_bounds (T0 := T0)
  have hrew : 19200 * ((A0 T0 k_split : ℤ) + (m : ℤ) * (hf T0 : ℤ)) =
      19200 * (k_split : ℤ) + 16 * ((m : ℤ) - 348) * (1200 * (hf T0 : ℤ)) := by
    rw [← h348]; ring
  rw [hrew]
  have hks1 : 192 * (35 * (T0 : ℤ)) - 60000 ≤ 19200 * (k_split : ℤ) := by omega
  have hks2 : 19200 * (k_split : ℤ) ≤ 192 * (35 * (T0 : ℤ)) + 60000 := by omega
  have hdiff_lo : ((m : ℤ) - 348) * (1200 * (hf T0 : ℤ)) ≥
      ((m : ℤ) - 348) * (T0 : ℤ) - 360 * 2400 := by
    have hm1 : -360 ≤ (m : ℤ) - 348 := by omega
    have hm2 : (m : ℤ) - 348 ≤ 360 := by omega
    nlinarith only [hhf_lo, hhf_hi, hm1, hm2]
  have hdiff_hi : ((m : ℤ) - 348) * (1200 * (hf T0 : ℤ)) ≤
      ((m : ℤ) - 348) * (T0 : ℤ) + 360 * 2400 := by
    have hm1 : -360 ≤ (m : ℤ) - 348 := by omega
    have hm2 : (m : ℤ) - 348 ≤ 360 := by omega
    nlinarith only [hhf_lo, hhf_hi, hm1, hm2]
  constructor <;> linarith only [hks1, hks2, hdiff_lo, hdiff_hi]

/-- Exact upper bound for `T - k` against any grid boundary `A0 + m * hf`: whenever
`3 * tR_num ≤ 16 * (144 + q + m)` and `4800 ≤ tR_num`, we have `T - k < A0 + m * hf` strictly! -/
lemma partner_lt_grid_of_yhi_le {T0 T A k_split k tR_num m : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hAk : A ≤ k) (hT_hi : 6400 * T ≤ tR_num * T0) (htR_lo : 4800 ≤ tR_num)
    (hcond : 3 * (tR_num : ℤ) ≤ 16 * (144 + (fineBin T0 k_split k : ℤ) + (m : ℤ))) :
    T < k + (A0 T0 k_split + m * hf T0) := by
  have hk_bd := fineBin_mem_int_bounds hT0 hA_lo hks_hi hAk
  have h348 : (A0 T0 k_split : ℤ) + 348 * (hf T0 : ℤ) = (k_split : ℤ) := by
    exact_mod_cast A0_add_348_hf hT0 hks_lo
  have ⟨hhf_lo, _⟩ := hf_mul_1200_bounds (T0 := T0)
  set q : ℤ := (fineBin T0 k_split k : ℤ)
  set N : ℤ := q + (m : ℤ) - 696
  have hN_ge : 60 ≤ N := by
    have : 3 * (tR_num : ℤ) ≥ 3 * 4800 := by omega
    omega
  have hN_mul : 16 * N * (1200 * (hf T0 : ℤ)) ≥ 16 * N * ((T0 : ℤ) + 1201) := by
    nlinarith only [hN_ge, hhf_lo]
  have hT_z : 19200 * (T : ℤ) ≤ 3 * (tR_num : ℤ) * (T0 : ℤ) := by
    have : 6400 * (T : ℤ) ≤ (tR_num : ℤ) * (T0 : ℤ) := by exact_mod_cast hT_hi
    linarith only [this]
  have h3tR : 3 * (tR_num : ℤ) * (T0 : ℤ) ≤ 16 * (144 + q + (m : ℤ)) * (T0 : ℤ) := by
    have hT0_nn : (0 : ℤ) ≤ (T0 : ℤ) := by omega
    exact mul_le_mul_of_nonneg_right hcond hT0_nn
  have hks_z2 : 16 * 840 * (T0 : ℤ) - 200000 ≤ 19200 * (2 * (k_split : ℤ)) := by omega
  have hrew : 19200 * (2 * (A0 T0 k_split : ℤ) + (q + (m : ℤ)) * (hf T0 : ℤ)) =
      19200 * (2 * (k_split : ℤ)) + 16 * N * (1200 * (hf T0 : ℤ)) := by
    have hlin : 2 * (A0 T0 k_split : ℤ) + (q + (m : ℤ)) * (hf T0 : ℤ) =
        2 * ((A0 T0 k_split : ℤ) + 348 * (hf T0 : ℤ)) + N * (hf T0 : ℤ) := by
      dsimp only [N]; ring
    rw [hlin, h348]; ring
  have hN_big : 16 * N * 1201 ≥ 16 * 60 * 1201 := by linarith only [hN_ge]
  have hN_id : 16 * (144 + q + (m : ℤ)) * (T0 : ℤ) = 16 * 840 * (T0 : ℤ) + 16 * N * (T0 : ℤ) := by
    dsimp only [N]; ring
  have hstrict : 19200 * (T : ℤ) <
      19200 * (2 * (A0 T0 k_split : ℤ) + (q + (m : ℤ)) * (hf T0 : ℤ)) := by
    linarith only [hT_z, h3tR, hks_z2, hrew, hN_mul, hN_big, hN_id]
  have hfinal : (T : ℤ) < (k : ℤ) + ((A0 T0 k_split : ℤ) + (m : ℤ) * (hf T0 : ℤ)) := by
    linarith only [hstrict, hk_bd.1]
  exact_mod_cast hfinal

/-- Exact finite-`T0` lemma: if `ylo ≥ 16 * 780` and `q ≤ 344`, then `B < T - k` strictly! -/
lemma partner_gt_B_of_ylo_ge {T0 T A B k_split k tL_num : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hAk : A ≤ k) (hT_lo : tL_num * T0 ≤ 6400 * T)
    (hq344 : fineBin T0 k_split k ≤ 344)
    (hcond : 16 * (780 + 72 + (fineBin T0 k_split k : ℤ) + 1) ≤ 3 * (tL_num : ℤ)) :
    B < T - k := by
  have hk_bd := fineBin_mem_int_bounds hT0 hA_lo hks_hi hAk
  have h348 : (A0 T0 k_split : ℤ) + 348 * (hf T0 : ℤ) = (k_split : ℤ) := by
    exact_mod_cast A0_add_348_hf hT0 hks_lo
  have ⟨hhf_lo, _⟩ := hf_mul_1200_bounds (T0 := T0)
  set q : ℤ := (fineBin T0 k_split k : ℤ)
  set M : ℤ := 347 - q
  have hM_ge : 3 ≤ M := by omega
  have hM_mul : 16 * M * (1200 * (hf T0 : ℤ)) ≥ 16 * M * ((T0 : ℤ) + 1201) := by
    nlinarith only [hM_ge, hhf_lo]
  have hT_z : 3 * (tL_num : ℤ) * (T0 : ℤ) ≤ 19200 * (T : ℤ) := by
    have : (tL_num : ℤ) * (T0 : ℤ) ≤ 6400 * (T : ℤ) := by exact_mod_cast hT_lo
    linarith only [this]
  have h3tL : 16 * (853 + q) * (T0 : ℤ) ≤ 3 * (tL_num : ℤ) * (T0 : ℤ) := by
    have hT0_nn : (0 : ℤ) ≤ (T0 : ℤ) := by omega
    have hc : 16 * (853 + q) ≤ 3 * (tL_num : ℤ) := by linarith only [hcond]
    exact mul_le_mul_of_nonneg_right hc hT0_nn
  have hks_z : 19200 * (k_split : ℤ) ≤ 16 * 420 * (T0 : ℤ) + 38400 := by omega
  have hB_z : 19200 * (B : ℤ) ≤ 16 * 780 * (T0 : ℤ) + 38400 := by omega
  have hrew : 19200 * ((A0 T0 k_split : ℤ) + (q + 1) * (hf T0 : ℤ)) =
      19200 * (k_split : ℤ) - 16 * M * (1200 * (hf T0 : ℤ)) := by
    have hlin : (A0 T0 k_split : ℤ) + (q + 1) * (hf T0 : ℤ) =
        ((A0 T0 k_split : ℤ) + 348 * (hf T0 : ℤ)) - M * (hf T0 : ℤ) := by
      dsimp only [M]; ring
    rw [hlin, h348]; ring
  have hM_big : 16 * M * 1201 ≥ 16 * 3 * 1201 := by linarith only [hM_ge]
  have hM_id : 16 * (853 + q) * (T0 : ℤ) = 16 * 1200 * (T0 : ℤ) - 16 * M * (T0 : ℤ) := by
    dsimp only [M]; ring
  have hstrict : 19200 * ((B : ℤ) + (k : ℤ)) < 19200 * (T : ℤ) := by
    have hk_int : 19200 * (k : ℤ) ≤ 19200 * ((A0 T0 k_split : ℤ) + (q + 1) * (hf T0 : ℤ)) - 19200 := by
      linarith only [hk_bd.2]
    linarith only [hT_z, h3tL, hks_z, hB_z, hrew, hM_mul, hM_big, hM_id, hk_int]
  omega

/-- Every shell `k ∈ Icc A B` has its actual regime `regOf k` contained in `regMask tL_num tR_num (fineBin k)`. -/
theorem regOf_mem_regMask {T0 T A B k_split k tL_num tR_num : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ tR_num * T0)
    (htL_lo : 4800 ≤ tL_num) (ht_le : tL_num ≤ tR_num)
    (hAk : A ≤ k) (hkB : k ≤ B) :
    regMask tL_num tR_num (fineBin T0 k_split k) (regOf T0 T A B k_split k) = true := by
  have hq_lt : fineBin T0 k_split k < 708 := fineBin_lt_708 hT0 hB_hi hks_lo hkB
  have hk_bd := fineBin_mem_int_bounds hT0 hA_lo hks_hi hAk
  have hgp_lo := grid_point_19200_bounds hT0 hks_lo hks_hi (m := fineBin T0 k_split k) (by omega)
  have hgp_hi := grid_point_19200_bounds hT0 hks_lo hks_hi (m := fineBin T0 k_split k + 1) (by omega)
  push_cast at hgp_hi
  have hT_lo_z : 3 * (tL_num : ℤ) * (T0 : ℤ) ≤ 19200 * (T : ℤ) := by
    have : (tL_num : ℤ) * (T0 : ℤ) ≤ 6400 * (T : ℤ) := by exact_mod_cast hT_lo
    linarith
  have hT_hi_z : 19200 * (T : ℤ) ≤ 3 * (tR_num : ℤ) * (T0 : ℤ) := by
    have : 6400 * (T : ℤ) ≤ (tR_num : ℤ) * (T0 : ℤ) := by exact_mod_cast hT_hi
    linarith
  set q := fineBin T0 k_split k
  set ylo : ℤ := 3 * (tL_num : ℤ) - 16 * (72 + (q : ℤ) + 1)
  set yhi : ℤ := 3 * (tR_num : ℤ) - 16 * (72 + (q : ℤ))
  unfold regOf
  split_ifs with h0 h1 h2
  · -- Regime 0: `T < k + A ∨ B < T - k`
    simp only [regMask, Fin.val_zero, decide_eq_true_eq]
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hyhi, hylo⟩
    have hyhi1 : 3 * (tR_num : ℤ) ≤ 16 * (780 + 72 + (q : ℤ)) - 1 := by omega
    have hylo1 : 16 * (72 + 72 + (q : ℤ) + 1) + 1 ≤ 3 * (tL_num : ℤ) := by omega
    rcases h0 with hTA | hBT
    · have hA_z : 19200 * (A : ℤ) ≤ 16 * 72 * (T0 : ℤ) + 40000 := by omega
      have h1_z : (16 * (145 + (q : ℤ)) + 1) * (T0 : ℤ) ≤ 19200 * (T : ℤ) :=
        le_trans (mul_le_mul_of_nonneg_right (by omega) (by omega)) hT_lo_z
      have h2_z : 19200 * (k : ℤ) ≤ 16 * (73 + (q : ℤ)) * (T0 : ℤ) + 10 ^ 8 := by
        linarith only [hk_bd.2, hgp_hi.2]
      have hT0_z : (10 ^ 12 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hT0
      have h3_z : 19200 * ((k : ℤ) + (A : ℤ)) < 19200 * (T : ℤ) := by
        linarith only [hA_z, h1_z, h2_z, hT0_z]
      omega
    · have hB_z : 16 * 780 * (T0 : ℤ) - 60000 ≤ 19200 * (B : ℤ) := by omega
      have h1_z : 19200 * (T : ℤ) ≤ (16 * (852 + (q : ℤ)) - 1) * (T0 : ℤ) :=
        le_trans hT_hi_z (mul_le_mul_of_nonneg_right (by omega) (by omega))
      have h2_z : 16 * (72 + (q : ℤ)) * (T0 : ℤ) - 10 ^ 8 ≤ 19200 * (k : ℤ) := by
        linarith only [hk_bd.1, hgp_lo.1]
      have hT0_z : (10 ^ 12 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hT0
      have h3_z : 19200 * (T : ℤ) < 19200 * ((k : ℤ) + (B : ℤ)) := by
        linarith only [hB_z, h1_z, h2_z, hT0_z]
      omega
  · -- Regime 1: `k_split ≤ T - k ≤ B`
    simp only [regMask, Fin.val_one, decide_eq_true_eq]
    have hlt_ks : ¬(3 * (tR_num : ℤ) ≤ 16 * (144 + (q : ℤ) + 348)) := by
      intro hle
      have hlt := partner_lt_grid_of_yhi_le hT0 hA_lo hks_lo hks_hi hAk hT_hi (m := 348) (by omega)
        (by push_cast; simpa only [q] using hle)
      have h348 := A0_add_348_hf hT0 hks_lo
      omega
    have hyhi_gt : 16 * 420 < yhi := by omega
    refine ⟨hyhi_gt, ?_⟩
    by_cases hq344 : q ≤ 344
    · left
      by_contra hge
      have hgt := partner_gt_B_of_ylo_ge hT0 hA_lo hB_hi hks_lo hks_hi hAk hT_lo hq344 (by omega)
      omega
    · right; omega
  · -- Regime 2: `A0 + 228 * hf ≤ T - k < k_split`
    simp only [regMask, Fin.val_two, decide_eq_true_eq]
    have hlt_228 : ¬(3 * (tR_num : ℤ) ≤ 16 * (144 + (q : ℤ) + 228)) := by
      intro hle
      have hlt := partner_lt_grid_of_yhi_le hT0 hA_lo hks_lo hks_hi hAk hT_hi (m := 228) (by omega)
        (by push_cast; simpa only [q] using hle)
      omega
    refine ⟨by omega, ?_⟩
    by_contra hgt
    have hylo1 : 16 * (420 + 72 + (q : ℤ) + 1) + 1 ≤ 3 * (tL_num : ℤ) := by omega
    have hks_z : 19200 * (k_split : ℤ) ≤ 16 * 420 * (T0 : ℤ) + 40000 := by omega
    have h1_z : (16 * (493 + (q : ℤ)) + 1) * (T0 : ℤ) ≤ 19200 * (T : ℤ) :=
      le_trans (mul_le_mul_of_nonneg_right (by omega) (by omega)) hT_lo_z
    have h2_z : 19200 * (k : ℤ) ≤ 16 * (73 + (q : ℤ)) * (T0 : ℤ) + 10 ^ 8 := by
      linarith only [hk_bd.2, hgp_hi.2]
    have hT0_z : (10 ^ 12 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hT0
    have h3_z : 19200 * ((k : ℤ) + (k_split : ℤ)) < 19200 * (T : ℤ) := by
      linarith only [hks_z, h1_z, h2_z, hT0_z]
    omega
  · -- Regime 3: `A ≤ T - k < A0 + 228 * hf`
    simp only [regMask, decide_eq_true_eq]
    have hlt_0 : ¬(3 * (tR_num : ℤ) ≤ 16 * (144 + (q : ℤ) + 0)) := by
      intro hle
      have hlt := partner_lt_grid_of_yhi_le hT0 hA_lo hks_lo hks_hi hAk hT_hi (m := 0) (by omega)
        (by push_cast; simpa only [q] using hle)
      have hA0 := A0_lt_A hT0 hA_lo hks_hi
      omega
    refine ⟨by omega, ?_⟩
    by_contra hgt
    have hylo1 : 16 * (300 + 72 + (q : ℤ) + 1) + 1 ≤ 3 * (tL_num : ℤ) := by omega
    have hgp228 := grid_point_19200_bounds hT0 hks_lo hks_hi (m := 228) (by omega)
    push_cast at hgp228
    have h1_z : (16 * (373 + (q : ℤ)) + 1) * (T0 : ℤ) ≤ 19200 * (T : ℤ) :=
      le_trans (mul_le_mul_of_nonneg_right (by omega) (by omega)) hT_lo_z
    have h2_z : 19200 * (k : ℤ) ≤ 16 * (73 + (q : ℤ)) * (T0 : ℤ) + 10 ^ 8 := by
      linarith only [hk_bd.2, hgp_hi.2]
    have hT0_z : (10 ^ 12 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hT0
    have h3_z : 19200 * ((k : ℤ) + ((A0 T0 k_split : ℤ) + 228 * (hf T0 : ℤ))) < 19200 * (T : ℤ) := by
      linarith only [hgp228.2, h1_z, h2_z, hT0_z]
    omega

/-- Exact finite-`T0` partner fine-bin bounds: when `k, T - k ∈ Icc A B`,
`partnerQMin tL_num (fineBin k) ≤ fineBin (T - k) ≤ partnerQMax tR_num (fineBin k)`. -/
theorem partner_fineBin_bounds {T0 T A B k_split k tL_num tR_num : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ tR_num * T0)
    (htL_lo : 4800 ≤ tL_num) (ht_le : tL_num ≤ tR_num)
    (hAk : A ≤ k) (hkB : k ≤ B) (hATk : A ≤ T - k) (hTkB : T - k ≤ B) (hkT : k ≤ T) :
    partnerQMin tL_num (fineBin T0 k_split k) ≤ fineBin T0 k_split (T - k) ∧
    fineBin T0 k_split (T - k) ≤ partnerQMax tR_num (fineBin T0 k_split k) := by
  set q := fineBin T0 k_split k
  set qp := fineBin T0 k_split (T - k)
  have hq_lt : q < 708 := fineBin_lt_708 hT0 hB_hi hks_lo hkB
  have hqp_lt : qp < 708 := fineBin_lt_708 hT0 hB_hi hks_lo hTkB
  have hk_bd := fineBin_mem_int_bounds hT0 hA_lo hks_hi hAk
  have hTk_bd := fineBin_mem_int_bounds hT0 hA_lo hks_hi hATk
  constructor
  · -- Lower bound: `partnerQMin tL_num q ≤ qp`
    unfold partnerQMin
    by_contra hlt
    push Not at hlt
    dsimp only at hlt
    have hqp1_le : (qp : ℤ) + 1 ≤ (3 * (tL_num : ℤ) - 16 * (72 + (q : ℤ) + 1) - 16 * 72 - 1) / 16 := by
      omega
    have hmul16 : 16 * ((qp : ℤ) + 1) ≤ 3 * (tL_num : ℤ) - 16 * (144 + (q : ℤ) + 1) - 1 := by
      omega
    have hgp_q := grid_point_19200_bounds hT0 hks_lo hks_hi (m := q + 1) (by omega)
    have hgp_qp := grid_point_19200_bounds hT0 hks_lo hks_hi (m := qp + 1) (by omega)
    push_cast at hgp_q hgp_qp
    have hT_lo_z : 3 * (tL_num : ℤ) * (T0 : ℤ) ≤ 19200 * (T : ℤ) := by
      have : (tL_num : ℤ) * (T0 : ℤ) ≤ 6400 * (T : ℤ) := by exact_mod_cast hT_lo
      linarith
    have h1 : (16 * (146 + (q : ℤ) + (qp : ℤ)) + 1) * (T0 : ℤ) ≤ 19200 * (T : ℤ) :=
      le_trans (mul_le_mul_of_nonneg_right (by omega) (by omega)) hT_lo_z
    have h2 : 19200 * (k : ℤ) ≤ 16 * (73 + (q : ℤ)) * (T0 : ℤ) + 10 ^ 8 := by
      linarith only [hk_bd.2, hgp_q.2]
    have h3 : 19200 * ((T - k : ℕ) : ℤ) ≤ 16 * (73 + (qp : ℤ)) * (T0 : ℤ) + 10 ^ 8 := by
      linarith only [hTk_bd.2, hgp_qp.2]
    have hsum : (k : ℤ) + ((T - k : ℕ) : ℤ) = (T : ℤ) := by omega
    have hT0_z : (10 ^ 12 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hT0
    linarith only [h1, h2, h3, hsum, hT0_z]
  · -- Upper bound: `qp ≤ partnerQMax tR_num q`
    unfold partnerQMax
    refine le_min (by omega) ?_
    by_contra hgt
    push Not at hgt
    have hle : 3 * (tR_num : ℤ) ≤ 16 * (144 + (q : ℤ) + (qp : ℤ)) := by omega
    have hlt := partner_lt_grid_of_yhi_le hT0 hA_lo hks_lo hks_hi hAk hT_hi (m := qp) (by omega)
      (by simpa only [q] using hle)
    have hlt_z : (T : ℤ) < (k : ℤ) + ((A0 T0 k_split : ℤ) + (qp : ℤ) * (hf T0 : ℤ)) := by
      exact_mod_cast hlt
    dsimp only [qp] at hlt_z
    omega

/-- Exact finite-`T0` triple `z = T - k - l` fine-bin bounds. -/
theorem triple_fineBin_bounds {T0 T A B k_split k l tL_num tR_num : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ tR_num * T0)
    (htR_hi : tR_num ≤ 6408) (ht_le : tL_num ≤ tR_num)
    (hAk : A ≤ k) (hkB : k ≤ B) (hAl : A ≤ l) (hlB : l ≤ B)
    (hAz : A ≤ T - k - l) (hzB : T - k - l ≤ B) (hklT : k + l ≤ T) :
    let qk := fineBin T0 k_split k
    let ql := fineBin T0 k_split l
    let qz := fineBin T0 k_split (T - k - l)
    let z_lo : ℤ := 3 * (tL_num : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1)
    let z_hi : ℤ := 3 * (tR_num : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ))
    (z_lo - 16 * 72) / 16 ≤ (qz : ℤ) ∧ (qz : ℤ) ≤ (z_hi - 16 * 72) / 16 := by
  intro qk ql qz z_lo z_hi
  have hqk_lt : qk < 708 := fineBin_lt_708 hT0 hB_hi hks_lo hkB
  have hql_lt : ql < 708 := fineBin_lt_708 hT0 hB_hi hks_lo hlB
  have hqz_lt : qz < 708 := fineBin_lt_708 hT0 hB_hi hks_lo hzB
  have hk_bd := fineBin_mem_int_bounds hT0 hA_lo hks_hi hAk
  have hl_bd := fineBin_mem_int_bounds hT0 hA_lo hks_hi hAl
  have hz_bd := fineBin_mem_int_bounds hT0 hA_lo hks_hi hAz
  have h348 : (A0 T0 k_split : ℤ) + 348 * (hf T0 : ℤ) = (k_split : ℤ) := by
    exact_mod_cast A0_add_348_hf hT0 hks_lo
  have ⟨hhf_lo, _⟩ := hf_mul_1200_bounds (T0 := T0)
  constructor
  · -- Lower bound: `z_lo - 16*72` uses exact shift sign `M = qk + ql + qz + 3 - 1044 ≤ -58 < 0`!
    by_contra hlt
    have hmul : 16 * ((qz : ℤ) + 1) ≤ z_lo - 16 * 72 := by omega
    set M : ℤ := 1044 - ((qk : ℤ) + (ql : ℤ) + (qz : ℤ) + 3)
    have hM_ge : 58 ≤ M := by
      have : 3 * (tL_num : ℤ) ≤ 3 * 6408 := by omega
      omega
    have hM_mul : 16 * M * (1200 * (hf T0 : ℤ)) ≥ 16 * M * ((T0 : ℤ) + 1201) := by
      nlinarith only [hM_ge, hhf_lo]
    have hT_lo_z : 3 * (tL_num : ℤ) * (T0 : ℤ) ≤ 19200 * (T : ℤ) := by
      have : (tL_num : ℤ) * (T0 : ℤ) ≤ 6400 * (T : ℤ) := by exact_mod_cast hT_lo
      linarith only [this]
    have h3tL : 16 * (216 + (qk : ℤ) + (ql : ℤ) + (qz : ℤ) + 3) * (T0 : ℤ) ≤ 3 * (tL_num : ℤ) * (T0 : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hks_z : 19200 * (3 * (k_split : ℤ)) ≤ 16 * 1260 * (T0 : ℤ) + 200000 := by omega
    have hrew : 19200 * (3 * (A0 T0 k_split : ℤ) + ((qk : ℤ) + (ql : ℤ) + (qz : ℤ) + 3) * (hf T0 : ℤ)) =
        19200 * (3 * (k_split : ℤ)) - 16 * M * (1200 * (hf T0 : ℤ)) := by
      have hlin : 3 * (A0 T0 k_split : ℤ) + ((qk : ℤ) + (ql : ℤ) + (qz : ℤ) + 3) * (hf T0 : ℤ) =
          3 * ((A0 T0 k_split : ℤ) + 348 * (hf T0 : ℤ)) - M * (hf T0 : ℤ) := by
        dsimp only [M]; ring
      rw [hlin, h348]; ring
    have hsum : (k : ℤ) + (l : ℤ) + ((T - k - l : ℕ) : ℤ) = (T : ℤ) := by omega
    have hM_big : 16 * M * 1201 ≥ 16 * 58 * 1201 := by linarith only [hM_ge]
    have hM_id : 16 * (216 + (qk : ℤ) + (ql : ℤ) + (qz : ℤ) + 3) * (T0 : ℤ) =
        16 * 1260 * (T0 : ℤ) - 16 * M * (T0 : ℤ) := by
      dsimp only [M]; ring
    have hklz : 19200 * (T : ℤ) <
        19200 * (3 * (A0 T0 k_split : ℤ) + ((qk : ℤ) + (ql : ℤ) + (qz : ℤ) + 3) * (hf T0 : ℤ)) := by
      linarith only [hk_bd.2, hl_bd.2, hz_bd.2, hsum]
    linarith only [hT_lo_z, h3tL, hks_z, hrew, hM_mul, hM_big, hM_id, hklz]
  · -- Upper bound: 1-unit gap `T0 / 19200 >> 10^8`!
    by_contra hgt
    have hmul : z_hi - 16 * 72 + 1 ≤ 16 * (qz : ℤ) := by omega
    have hgp_k := grid_point_19200_bounds hT0 hks_lo hks_hi (m := qk) (by omega)
    have hgp_l := grid_point_19200_bounds hT0 hks_lo hks_hi (m := ql) (by omega)
    have hgp_z := grid_point_19200_bounds hT0 hks_lo hks_hi (m := qz) (by omega)
    have hT_hi_z : 19200 * (T : ℤ) ≤ 3 * (tR_num : ℤ) * (T0 : ℤ) := by
      have : 6400 * (T : ℤ) ≤ (tR_num : ℤ) * (T0 : ℤ) := by exact_mod_cast hT_hi
      linarith only [this]
    have h1 : 19200 * (T : ℤ) ≤ (16 * (216 + (qk : ℤ) + (ql : ℤ) + (qz : ℤ)) - 1) * (T0 : ℤ) :=
      le_trans hT_hi_z (mul_le_mul_of_nonneg_right (by omega) (by omega))
    have hsum : (k : ℤ) + (l : ℤ) + ((T - k - l : ℕ) : ℤ) = (T : ℤ) := by omega
    have hT0_z : (10 ^ 12 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hT0
    linarith only [h1, hsum, hk_bd.1, hl_bd.1, hz_bd.1, hgp_k.1, hgp_l.1, hgp_z.1, hT0_z]

/-- Exact finite-`T0` difference `k - l` fine-bin bounds: `qk - ql - 73 ≤ qd ≤ qk - ql - 71`. -/
theorem diff_fineBin_bounds {T0 A k_split k l : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hAk : A ≤ k) (hAl : A ≤ l) (hAd : A ≤ k - l) (hlk : l ≤ k) :
    let qk := fineBin T0 k_split k
    let ql := fineBin T0 k_split l
    let qd := fineBin T0 k_split (k - l)
    (qk : ℤ) - (ql : ℤ) - 73 ≤ (qd : ℤ) ∧ (qd : ℤ) ≤ (qk : ℤ) - (ql : ℤ) - 71 := by
  intro qk ql qd
  have hk_bd := fineBin_mem_int_bounds hT0 hA_lo hks_hi hAk
  have hl_bd := fineBin_mem_int_bounds hT0 hA_lo hks_hi hAl
  have hd_bd := fineBin_mem_int_bounds hT0 hA_lo hks_hi hAd
  have hA0_bd := A0_bounds hT0 hks_lo hks_hi
  have ⟨hhf_lo, hhf_hi⟩ := hf_mul_1200_bounds (T0 := T0)
  have hhf_pos : (0 : ℤ) < (hf T0 : ℤ) := by unfold hf; omega
  have hA0_vs_72 : 71 * (hf T0 : ℤ) < (A0 T0 k_split : ℤ) ∧ (A0 T0 k_split : ℤ) < 72 * (hf T0 : ℤ) := by
    have hA0_1n := hA0_bd.1
    have hA0_2n := hA0_bd.2
    have h1 : 1200 * (71 * (hf T0 : ℤ)) < 1200 * (A0 T0 k_split : ℤ) := by omega
    have h2 : 1200 * (A0 T0 k_split : ℤ) < 1200 * (72 * (hf T0 : ℤ)) := by omega
    omega
  have hsub : ((k - l : ℕ) : ℤ) = (k : ℤ) - (l : ℤ) := by omega
  constructor
  · have hmul : ((qk : ℤ) - (ql : ℤ) - 73) * (hf T0 : ℤ) < ((qd : ℤ) + 1) * (hf T0 : ℤ) := by
      linarith only [hk_bd.1, hl_bd.2, hd_bd.2, hA0_vs_72.2, hsub]
    have : (qk : ℤ) - (ql : ℤ) - 73 < (qd : ℤ) + 1 := lt_of_mul_lt_mul_right hmul hhf_pos.le
    omega
  · have hmul : (qd : ℤ) * (hf T0 : ℤ) < ((qk : ℤ) - (ql : ℤ) - 70) * (hf T0 : ℤ) := by
      linarith only [hk_bd.2, hl_bd.1, hd_bd.1, hA0_vs_72.1, hsub]
    have : (qd : ℤ) < (qk : ℤ) - (ql : ℤ) - 70 := lt_of_mul_lt_mul_right hmul hhf_pos.le
    omega

/-- Exact finite-`T0` out-of-range criterion for partner `T - k ∉ Icc A B`. -/
lemma partner_not_mem_Icc_of_out {T0 T A B k_split k tL_num tR_num : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ tR_num * T0)
    (htR_lo : 4800 ≤ tR_num) (hAk : A ≤ k)
    (hout : 3 * (tR_num : ℤ) - 16 * (72 + (fineBin T0 k_split k : ℤ)) ≤ 16 * 72 ∨
      (16 * 780 ≤ 3 * (tL_num : ℤ) - 16 * (72 + (fineBin T0 k_split k : ℤ) + 1) ∧
        fineBin T0 k_split k ≤ 344)) :
    T - k ∉ Finset.Icc A B := by
  intro hmem
  rcases Finset.mem_Icc.mp hmem with ⟨hATk, hTkB⟩
  rcases hout with hlo | ⟨hhi, hq344⟩
  · have hlt := partner_lt_grid_of_yhi_le hT0 hA_lo hks_lo hks_hi hAk hT_hi htR_lo (m := 0) (by omega)
    have hA0 := A0_lt_A hT0 hA_lo hks_hi
    omega
  · have hgt := partner_gt_B_of_ylo_ge hT0 hA_lo hB_hi hks_lo hks_hi hAk hT_lo hq344 (by omega)
    omega

/-- Exact finite-`T0` strictly-inside criterion for partner `T - k ∈ Icc A B`. -/
lemma partner_mem_Icc_of_in {T0 T A B k_split k tL_num tR_num : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ tR_num * T0)
    (hAk : A ≤ k) (hkB : k ≤ B)
    (hin_lo : 16 * 72 < 3 * (tL_num : ℤ) - 16 * (72 + (fineBin T0 k_split k : ℤ) + 1))
    (hin_hi : 3 * (tR_num : ℤ) - 16 * (72 + (fineBin T0 k_split k : ℤ)) < 16 * 780) :
    T - k ∈ Finset.Icc A B := by
  have hq_lt : fineBin T0 k_split k < 708 := fineBin_lt_708 hT0 hB_hi hks_lo hkB
  have hk_bd := fineBin_mem_int_bounds hT0 hA_lo hks_hi hAk
  have hgp_lo := grid_point_19200_bounds hT0 hks_lo hks_hi (m := fineBin T0 k_split k) (by omega)
  have hgp_hi := grid_point_19200_bounds hT0 hks_lo hks_hi (m := fineBin T0 k_split k + 1) (by omega)
  push_cast at hgp_hi
  have hT_lo_z : 3 * (tL_num : ℤ) * (T0 : ℤ) ≤ 19200 * (T : ℤ) := by
    have : (tL_num : ℤ) * (T0 : ℤ) ≤ 6400 * (T : ℤ) := by exact_mod_cast hT_lo
    linarith
  have hT_hi_z : 19200 * (T : ℤ) ≤ 3 * (tR_num : ℤ) * (T0 : ℤ) := by
    have : 6400 * (T : ℤ) ≤ (tR_num : ℤ) * (T0 : ℤ) := by exact_mod_cast hT_hi
    linarith
  set q := fineBin T0 k_split k
  rw [Finset.mem_Icc]
  have hA_z : 19200 * (A : ℤ) ≤ 16 * 72 * (T0 : ℤ) + 40000 := by omega
  have hB_z : 16 * 780 * (T0 : ℤ) - 60000 ≤ 19200 * (B : ℤ) := by omega
  have h1 : (16 * (145 + (q : ℤ)) + 1) * (T0 : ℤ) ≤ 19200 * (T : ℤ) :=
    le_trans (mul_le_mul_of_nonneg_right (by omega) (by omega)) hT_lo_z
  have h2 : 19200 * (k : ℤ) ≤ 16 * (73 + (q : ℤ)) * (T0 : ℤ) + 10 ^ 8 := by
    linarith only [hk_bd.2, hgp_hi.2]
  have h3 : 19200 * (T : ℤ) ≤ (16 * (852 + (q : ℤ)) - 1) * (T0 : ℤ) :=
    le_trans hT_hi_z (mul_le_mul_of_nonneg_right (by omega) (by omega))
  have h4 : 16 * (72 + (q : ℤ)) * (T0 : ℤ) - 10 ^ 8 ≤ 19200 * (k : ℤ) := by
    linarith only [hk_bd.1, hgp_lo.1]
  have hT0_z : (10 ^ 12 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hT0
  have hlo_z : 19200 * ((k : ℤ) + (A : ℤ)) ≤ 19200 * (T : ℤ) := by
    linarith only [hA_z, h1, h2, hT0_z]
  have hhi_z : 19200 * (T : ℤ) ≤ 19200 * ((k : ℤ) + (B : ℤ)) := by
    linarith only [hB_z, h3, h4, hT0_z]
  omega

/-- Exact partner regime determined uniquely by `q = fineBin k` whenever `k, T - k ∈ Icc A B`. -/
def partnerRegOf (q : ℕ) : Fin 4 :=
  if 348 ≤ q then 1 else if 228 ≤ q then 2 else 3

/-- Whenever `k, T - k ∈ Icc A B`, `regOf (T - k)` is uniquely determined by `fineBin k`
(and is never `0`!), because `T - (T - k) = k ∈ Icc A B`. -/
theorem regOf_partner {T0 T A B k_split k : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hAk : A ≤ k) (hkB : k ≤ B) (hkT : k ≤ T) :
    regOf T0 T A B k_split (T - k) = partnerRegOf (fineBin T0 k_split k) := by
  have hsub : T - (T - k) = k := Nat.sub_sub_self hkT
  have hks_iff : fineBin T0 k_split k < 348 ↔ k < k_split :=
    fineBin_lt_348_iff hT0 hA_lo hks_lo hks_hi hAk
  have hk_bd := fineBin_mem_int_bounds hT0 hA_lo hks_hi hAk
  have hhf_pos : (0 : ℤ) < (hf T0 : ℤ) := by unfold hf; omega
  have h228_iff : 228 ≤ fineBin T0 k_split k ↔ A0 T0 k_split + 228 * hf T0 ≤ k := by
    constructor
    · intro h228
      have hmul : (228 : ℤ) * (hf T0 : ℤ) ≤ (fineBin T0 k_split k : ℤ) * (hf T0 : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) hhf_pos.le
      omega
    · intro hle
      by_contra hlt
      have hle' : (fineBin T0 k_split k : ℤ) + 1 ≤ 228 := by omega
      have hmul : ((fineBin T0 k_split k : ℤ) + 1) * (hf T0 : ℤ) ≤ 228 * (hf T0 : ℤ) :=
        mul_le_mul_of_nonneg_right hle' hhf_pos.le
      omega
  unfold regOf partnerRegOf
  rw [hsub]
  have hnot0 : ¬(T < T - k + A ∨ B < k) := by omega
  rw [ite_eq_right hnot0]
  by_cases h348 : 348 ≤ fineBin T0 k_split k
  · have hks : k_split ≤ k := by omega
    rw [ite_eq_left hks, ite_eq_left h348]
  · have hks : ¬(k_split ≤ k) := by omega
    rw [ite_eq_right hks, ite_eq_right h348]
    by_cases h228 : 228 ≤ fineBin T0 k_split k
    · rw [ite_eq_left (h228_iff.mp h228), ite_eq_left h228]
    · rw [ite_eq_right (mt h228_iff.mpr h228), ite_eq_right h228]

/-- Whenever `k, T - k ∈ Icc A B`, `regOf k ≠ 0`. -/
theorem regOf_ne_zero_of_partner_mem {T0 T A B k_split k : ℕ}
    (hATk : A ≤ T - k) (hTkB : T - k ≤ B) (hkT : k ≤ T) :
    regOf T0 T A B k_split k ≠ 0 := by
  unfold regOf
  have hnot0 : ¬(T < k + A ∨ B < T - k) := by omega
  rw [ite_eq_right hnot0]
  split_ifs <;> decide

/-! ### Section 5b: Combined B-Spline Enclosures, Grid Holes, and `boxConv` Step-Up -/

/-- Exact unit-cell evaluation formulas for order `2, 3, 4` cardinal B-spline sums at `n + s`. -/
def evalBSpline2 (M : ℕ) (c : ℕ → ℝ) (n : ℤ) (s : ℝ) : ℝ :=
  coeffZ M c (n - 1) * (1 - s) + coeffZ M c n * s

noncomputable def evalBSpline3 (M : ℕ) (c : ℕ → ℝ) (n : ℤ) (s : ℝ) : ℝ :=
  (coeffZ M c (n - 2) * (1 - s) ^ 2 + coeffZ M c (n - 1) * (1 + 2 * s * (1 - s)) +
    coeffZ M c n * s ^ 2) / 2

noncomputable def evalBSpline4 (M : ℕ) (c : ℕ → ℝ) (n : ℤ) (s : ℝ) : ℝ :=
  (coeffZ M c (n - 3) * (1 - s) ^ 3 +
    coeffZ M c (n - 2) * (3 * s ^ 3 - 6 * s ^ 2 + 4) +
    coeffZ M c (n - 1) * (-3 * s ^ 3 + 3 * s ^ 2 + 3 * s + 1) +
    coeffZ M c n * s ^ 3) / 6

/-- Combined shifted B-spline sum `∑ c2 * M_2(y - 144 - t) + ∑ c3 * M_3(y - 216 - t) + ∑ c4 * M_4(y - 288 - t)`. -/
noncomputable def combinedBSplineSum (M : ℕ) (c2 c3 c4 : ℕ → ℝ) (y : ℝ) : ℝ :=
  (∑ t ∈ Finset.range M, c2 t * cardinalBSpline 2 (y - 144 - (t : ℝ))) +
  (∑ t ∈ Finset.range M, c3 t * cardinalBSpline 3 (y - 216 - (t : ℝ))) +
  (∑ t ∈ Finset.range M, c4 t * cardinalBSpline 4 (y - 288 - (t : ℝ)))

lemma combined_bspline_unit_cell_eval (M : ℕ) (c2 c3 c4 : ℕ → ℝ) (n : ℤ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    combinedBSplineSum M c2 c3 c4 ((n : ℝ) + s) =
      evalBSpline2 M c2 (n - 144) s + evalBSpline3 M c3 (n - 216) s +
        evalBSpline4 M c4 (n - 288) s := by
  unfold combinedBSplineSum evalBSpline2 evalBSpline3 evalBSpline4
  have h2 : ∑ t ∈ Finset.range M, c2 t * cardinalBSpline 2 ((n : ℝ) + s - 144 - (t : ℝ)) =
      coeffZ M c2 (n - 144 - 1) * (1 - s) + coeffZ M c2 (n - 144) * s := by
    have hrw : ∀ t : ℕ, (n : ℝ) + s - 144 - (t : ℝ) = ((n - 144 : ℤ) : ℝ) + s - (t : ℝ) := by
      intro t; push_cast; ring
    simp_rw [hrw]
    rw [bspline_sum_unit_two M c2 (n - 144) hs0 hs1]
  have h3 : ∑ t ∈ Finset.range M, c3 t * cardinalBSpline 3 ((n : ℝ) + s - 216 - (t : ℝ)) =
      (coeffZ M c3 (n - 216 - 2) * (1 - s) ^ 2 +
        coeffZ M c3 (n - 216 - 1) * (1 + 2 * s * (1 - s)) +
        coeffZ M c3 (n - 216) * s ^ 2) / 2 := by
    have hrw : ∀ t : ℕ, (n : ℝ) + s - 216 - (t : ℝ) = ((n - 216 : ℤ) : ℝ) + s - (t : ℝ) := by
      intro t; push_cast; ring
    simp_rw [hrw]
    rw [bspline_sum_unit_three M c3 (n - 216) hs0 hs1]
    ring
  have h4 : ∑ t ∈ Finset.range M, c4 t * cardinalBSpline 4 ((n : ℝ) + s - 288 - (t : ℝ)) =
      (coeffZ M c4 (n - 288 - 3) * (1 - s) ^ 3 +
        coeffZ M c4 (n - 288 - 2) * (3 * s ^ 3 - 6 * s ^ 2 + 4) +
        coeffZ M c4 (n - 288 - 1) * (-3 * s ^ 3 + 3 * s ^ 2 + 3 * s + 1) +
        coeffZ M c4 (n - 288) * s ^ 3) / 6 := by
    have hrw : ∀ t : ℕ, (n : ℝ) + s - 288 - (t : ℝ) = ((n - 288 : ℤ) : ℝ) + s - (t : ℝ) := by
      intro t; push_cast; ring
    simp_rw [hrw]
    rw [bspline_sum_unit_four M c4 (n - 288) hs0 hs1]
    ring
  rw [h2, h3, h4]

/-- Combined chord enclosure for `combinedBSplineSum` on any subinterval `[u, v] ⊆ [n, n + 1]`. -/
theorem combined_bspline_unit_cell_bounds (M : ℕ) (c2 c3 c4 : ℕ → ℝ) (n : ℤ) {u v x : ℝ}
    (hu0 : (n : ℝ) ≤ u) (hux : u ≤ x) (hxv : x ≤ v) (hv1 : v ≤ (n : ℝ) + 1) :
    let F := combinedBSplineSum M c2 c3 c4
    let err := ((bsplineCellD2 3 M c3 (n - 216) + bsplineCellD2 4 M c4 (n - 288)) / 8) *
      (v - u) ^ 2
    min (F u) (F v) - err ≤ F x ∧ F x ≤ max (F u) (F v) + err := by
  intro F err
  set a := u - (n : ℝ)
  set b := v - (n : ℝ)
  set s := x - (n : ℝ)
  have ha0 : 0 ≤ a := by linarith
  have has : a ≤ s := by linarith
  have hsb : s ≤ b := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hs0 : 0 ≤ s := le_trans ha0 has
  have hs1 : s ≤ 1 := le_trans hsb hb1
  have hu_eq : u = (n : ℝ) + a := by ring
  have hv_eq : v = (n : ℝ) + b := by ring
  have hx_eq : x = (n : ℝ) + s := by ring
  have hba_eq : b - a = v - u := by ring
  set n2 := n - 144
  set n3 := n - 216
  set n4 := n - 288
  set d3 := coeffZ M c3 (n3 - 2) - 2 * coeffZ M c3 (n3 - 1) + coeffZ M c3 n3
  set d4a := coeffZ M c4 (n4 - 3) - 2 * coeffZ M c4 (n4 - 2) + coeffZ M c4 (n4 - 1)
  set d4b := coeffZ M c4 (n4 - 2) - 2 * coeffZ M c4 (n4 - 1) + coeffZ M c4 n4
  have hD3 : bsplineCellD2 3 M c3 n3 = |d3| := by simp [bsplineCellD2, d3]
  have hD4 : bsplineCellD2 4 M c4 n4 = max |d4a| |d4b| := by simp [bsplineCellD2, d4a, d4b]
  set p := (d4b - d4a) / 6
  set q := (d3 + d4a) / 2
  set rr := (coeffZ M c2 n2 - coeffZ M c2 (n2 - 1)) +
    (coeffZ M c3 (n3 - 1) - coeffZ M c3 (n3 - 2)) +
    (coeffZ M c4 (n4 - 1) - coeffZ M c4 (n4 - 3)) / 2
  set uu := coeffZ M c2 (n2 - 1) +
    (coeffZ M c3 (n3 - 2) + coeffZ M c3 (n3 - 1)) / 2 +
    (coeffZ M c4 (n4 - 3) + 4 * coeffZ M c4 (n4 - 2) + coeffZ M c4 (n4 - 1)) / 6
  have hspec : ∀ t, 0 ≤ t → t ≤ 1 → F ((n : ℝ) + t) = p * t ^ 3 + q * t ^ 2 + rr * t + uu := by
    intro t ht0 ht1
    dsimp only [F]
    rw [combined_bspline_unit_cell_eval M c2 c3 c4 n ht0 ht1]
    unfold evalBSpline2 evalBSpline3 evalBSpline4
    dsimp only [p, q, rr, uu, d3, d4a, d4b, n2, n3, n4]
    ring
  have hconv : ∀ t, 0 ≤ t → t ≤ 1 → |6 * p * t + 2 * q| ≤ |d3| + max |d4a| |d4b| := by
    intro t ht0 ht1
    have heq : 6 * p * t + 2 * q = d3 + ((1 - t) * d4a + t * d4b) := by dsimp only [p, q]; ring
    rw [heq]
    have h4bd : |(1 - t) * d4a + t * d4b| ≤ max |d4a| |d4b| := by
      calc |(1 - t) * d4a + t * d4b|
          ≤ |(1 - t) * d4a| + |t * d4b| := abs_add_le _ _
        _ = (1 - t) * |d4a| + t * |d4b| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ ≤ (1 - t) * max |d4a| |d4b| + t * max |d4a| |d4b| :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
        _ = max |d4a| |d4b| := by ring
    exact le_trans (abs_add_le _ _) (add_le_add (le_refl _) h4bd)
  have hD_nn : 0 ≤ |d3| + max |d4a| |d4b| :=
    add_nonneg (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
  have hc := cubic_chord_error_le (p := p) (q := q) (r := rr) (u := uu)
    (D2 := |d3| + max |d4a| |d4b|) has hsb hD_nn
    (hconv a ha0 (le_trans has hs1)) (hconv b (le_trans hs0 hsb) hb1) (hconv s hs0 hs1)
  dsimp only at hc
  rw [← hspec a ha0 (le_trans has hs1), ← hspec b (le_trans hs0 hsb) hb1, ← hspec s hs0 hs1,
    ← hu_eq, ← hv_eq, ← hx_eq, hba_eq] at hc
  dsimp only [err]
  rw [hD3, hD4]
  exact hc

/-- Interval enclosure for `combinedBSplineSum` over `[xlo_num / 16, xhi_num / 16]` by splitting
across integer unit cells `n ∈ Icc (xlo_num / 16) (xhi_num / 16)`. -/
theorem combined_bspline_interval_bounds (M : ℕ) (c2 c3 c4 : ℕ → ℝ) (xlo_num xhi_num : ℤ)
    {lo hi x : ℝ} (hx_lo : (xlo_num : ℝ) / 16 ≤ x) (hx_hi : x ≤ (xhi_num : ℝ) / 16)
    (hcells : ∀ n ∈ Finset.Icc (xlo_num / 16) (xhi_num / 16),
      let u_num : ℤ := max xlo_num (16 * n)
      let v_num : ℤ := min xhi_num (16 * (n + 1))
      u_num ≤ v_num →
      let F := combinedBSplineSum M c2 c3 c4
      let err := ((bsplineCellD2 3 M c3 (n - 216) + bsplineCellD2 4 M c4 (n - 288)) / 8) *
        (((v_num - u_num : ℤ) : ℝ) / 16) ^ 2
      lo ≤ min (F ((u_num : ℝ) / 16)) (F ((v_num : ℝ) / 16)) - err ∧
      max (F ((u_num : ℝ) / 16)) (F ((v_num : ℝ) / 16)) + err ≤ hi) :
    lo ≤ combinedBSplineSum M c2 c3 c4 x ∧ combinedBSplineSum M c2 c3 c4 x ≤ hi := by
  set n : ℤ := ⌊x⌋
  have hn_le : (n : ℝ) ≤ x := Int.floor_le x
  have hx_lt : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
  have hn_lo : xlo_num / 16 ≤ n := by
    have h1 : (16 * (xlo_num / 16) : ℤ) ≤ xlo_num := by omega
    have h2 : ((xlo_num / 16 : ℤ) : ℝ) ≤ (xlo_num : ℝ) / 16 := by
      have : (16 : ℝ) * ((xlo_num / 16 : ℤ) : ℝ) ≤ (xlo_num : ℝ) := by exact_mod_cast h1
      linarith
    exact Int.le_floor.mpr (le_trans h2 hx_lo)
  have hn_hi : n ≤ xhi_num / 16 := by
    by_contra hgt
    have h1 : xhi_num < 16 * n := by omega
    have h2 : (xhi_num : ℝ) / 16 < (n : ℝ) := by
      have : (xhi_num : ℝ) < 16 * (n : ℝ) := by exact_mod_cast h1
      linarith
    linarith
  have hn_mem : n ∈ Finset.Icc (xlo_num / 16) (xhi_num / 16) := Finset.mem_Icc.mpr ⟨hn_lo, hn_hi⟩
  set u_num : ℤ := max xlo_num (16 * n)
  set v_num : ℤ := min xhi_num (16 * (n + 1))
  have hu_le_x : (u_num : ℝ) / 16 ≤ x := by
    dsimp only [u_num]
    rw [Int.cast_max]
    rcases max_choice (xlo_num : ℝ) ((16 * n : ℤ) : ℝ) with h | h
    · rw [h]; exact hx_lo
    · rw [h]; push_cast; linarith
  have hx_le_v : x ≤ (v_num : ℝ) / 16 := by
    dsimp only [v_num]
    rw [Int.cast_min]
    rcases min_choice (xhi_num : ℝ) ((16 * (n + 1) : ℤ) : ℝ) with h | h
    · rw [h]; exact hx_hi
    · rw [h]; push_cast; linarith
  have huv_z : u_num ≤ v_num := by
    have h1 : (u_num : ℝ) ≤ (v_num : ℝ) := by linarith
    exact_mod_cast h1
  have hu0 : (n : ℝ) ≤ (u_num : ℝ) / 16 := by
    have : 16 * n ≤ u_num := le_max_right _ _
    have : (16 : ℝ) * (n : ℝ) ≤ (u_num : ℝ) := by exact_mod_cast this
    linarith
  have hv1 : (v_num : ℝ) / 16 ≤ (n : ℝ) + 1 := by
    have : v_num ≤ 16 * (n + 1) := min_le_right _ _
    have : (v_num : ℝ) ≤ 16 * ((n : ℝ) + 1) := by exact_mod_cast this
    linarith
  have hcell := hcells n hn_mem huv_z
  have hunit := combined_bspline_unit_cell_bounds M c2 c3 c4 n hu0 hu_le_x hx_le_v hv1
  have hsub : (v_num : ℝ) / 16 - (u_num : ℝ) / 16 = ((v_num - u_num : ℤ) : ℝ) / 16 := by
    push_cast; ring
  dsimp only at hcell hunit
  rw [hsub] at hunit
  exact ⟨le_trans hcell.1 hunit.1, le_trans hunit.2 hcell.2⟩

/-- Fine-bin integer interval `[A0 + q * hf, A0 + (q + 1) * hf)`. -/
def gridInterval (T0 k_split q : ℕ) : Finset ℕ :=
  Finset.Ico (A0 T0 k_split + q * hf T0) (A0 T0 k_split + (q + 1) * hf T0)

/-- Fine-bin grid prefix `[A0, A0 + m_bins * hf)`. -/
def gridPref (T0 k_split m_bins : ℕ) : Finset ℕ :=
  Finset.Ico (A0 T0 k_split) (A0 T0 k_split + m_bins * hf T0)

lemma gridInterval_card (T0 k_split q : ℕ) :
    (gridInterval T0 k_split q).card = hf T0 := by
  unfold gridInterval
  rw [Nat.card_Ico]
  have : A0 T0 k_split + (q + 1) * hf T0 - (A0 T0 k_split + q * hf T0) = hf T0 := by
    have hmul : (q + 1) * hf T0 = q * hf T0 + hf T0 := by ring
    omega
  exact this

lemma mem_gridInterval_iff {T0 k_split q k : ℕ} (hA0k : A0 T0 k_split ≤ k) :
    k ∈ gridInterval T0 k_split q ↔ fineBin T0 k_split k = q := by
  unfold gridInterval fineBin
  rw [Finset.mem_Ico]
  have hhf : 0 < hf T0 := by unfold hf; omega
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : q * hf T0 ≤ k - A0 T0 k_split := by omega
    have h2' : k - A0 T0 k_split < (q + 1) * hf T0 := by
      have : (q + 1) * hf T0 = q * hf T0 + hf T0 := by ring
      omega
    have hge : q ≤ (k - A0 T0 k_split) / hf T0 := (Nat.le_div_iff_mul_le hhf).mpr h1'
    have hlt : (k - A0 T0 k_split) / hf T0 < q + 1 := (Nat.div_lt_iff_lt_mul hhf).mpr h2'
    omega
  · intro heq
    have h1 : ((k - A0 T0 k_split) / hf T0) * hf T0 ≤ k - A0 T0 k_split :=
      Nat.div_mul_le_self _ _
    have h2 : k - A0 T0 k_split < ((k - A0 T0 k_split) / hf T0 + 1) * hf T0 := by
      have := Nat.lt_mul_div_succ (k - A0 T0 k_split) hhf
      rw [Nat.mul_comm] at this
      exact this
    rw [heq] at h1 h2
    omega

/-- Total missing points in any grid prefix `gridPref T0 k_split m_bins` (`m_bins ≤ 708`) relative
to `U' = Icc A B \ S_bad` (`S_bad.card ≤ 40`) is at most `1500`. -/
lemma gridPref_sdiff_U_card_le {T0 A B k_split m_bins : ℕ} {S_bad : Finset ℕ}
    (hT0 : 10 ^ 12 ≤ T0)
    (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hSbad : S_bad.card ≤ 40) (hm : m_bins ≤ 708) :
    (gridPref T0 k_split m_bins \ (Finset.Icc A B \ S_bad)).card ≤ 1500 := by
  have hsub : gridPref T0 k_split m_bins \ (Finset.Icc A B \ S_bad) ⊆
      Finset.Ico (A0 T0 k_split) A ∪
        (Finset.Ico (B + 1) (A0 T0 k_split + 708 * hf T0) ∪ S_bad) := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxG, hxU⟩
    rcases Finset.mem_Ico.mp hxG with ⟨hlo, hhi⟩
    have hhi708 : x < A0 T0 k_split + 708 * hf T0 := by
      have : m_bins * hf T0 ≤ 708 * hf T0 := Nat.mul_le_mul_right _ hm
      omega
    by_cases h1 : x < A
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hlo, h1⟩)
    · by_cases h2 : B < x
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, hhi708⟩))
      · have hxIcc : x ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hxS : x ∈ S_bad := by
          by_contra hnot
          exact hxU (Finset.mem_sdiff.mpr ⟨hxIcc, hnot⟩)
        exact Finset.mem_union_right _ (Finset.mem_union_right _ hxS)
  have hA0_bd := A0_bounds hT0 hks_lo hks_hi
  have h348 := A0_add_348_hf hT0 hks_lo
  have h1 : (Finset.Ico (A0 T0 k_split) A).card ≤ 704 := by
    rw [Nat.card_Ico]; omega
  have h2 : (Finset.Ico (B + 1) (A0 T0 k_split + 708 * hf T0)).card ≤ 740 := by
    rw [Nat.card_Ico]
    have hhf_ub : hf T0 = T0 / 1200 + 2 := rfl
    have h708 : A0 T0 k_split + 708 * hf T0 = k_split + 360 * hf T0 := by omega
    omega
  calc (gridPref T0 k_split m_bins \ (Finset.Icc A B \ S_bad)).card
      ≤ (Finset.Ico (A0 T0 k_split) A ∪
          (Finset.Ico (B + 1) (A0 T0 k_split + 708 * hf T0) ∪ S_bad)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Ico (A0 T0 k_split) A).card +
          (Finset.Ico (B + 1) (A0 T0 k_split + 708 * hf T0) ∪ S_bad).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.Ico (A0 T0 k_split) A).card +
          ((Finset.Ico (B + 1) (A0 T0 k_split + 708 * hf T0)).card + S_bad.card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ 1500 := by omega

/-- Missing finishing shells in `Ico (A0 + max 228 u0 * hf) (A0 + 708 * hf)` relative to
`U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T)` is at most `1500` when `fin_cut = 25 * T0 / 100`. -/
lemma gridFin_sdiff_U_card_le {T0 T A B k_split u0 : ℕ} {S_bad : Finset ℕ}
    (hT0 : 10 ^ 12 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T)
    (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hSbad : S_bad.card ≤ 40) :
    let fin_cut := 25 * T0 / 100
    let U' := Finset.Icc A B \ S_bad
    (Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0) \
      U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T)).card ≤ 1500 := by
  intro fin_cut U'
  have hsub : Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0) \
      U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T) ⊆
      Finset.Ico (A0 T0 k_split + 228 * hf T0) fin_cut ∪
        (Finset.Ico (B + 1) (A0 T0 k_split + 708 * hf T0) ∪ S_bad) := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxI, hxF⟩
    rcases Finset.mem_Ico.mp hxI with ⟨hlo, hhi⟩
    have h228 : A0 T0 k_split + 228 * hf T0 ≤ x := by
      have : 228 * hf T0 ≤ max 228 u0 * hf T0 := Nat.mul_le_mul_right _ (le_max_left _ _)
      omega
    by_cases h1 : x < fin_cut
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨h228, h1⟩)
    · by_cases h2 : B < x
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, hhi⟩))
      · have hxIcc : x ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hxT : x ≤ T := by omega
        have hxS : x ∈ S_bad := by
          by_contra hnot
          exact hxF (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxIcc, hnot⟩, by omega, hxT⟩)
        exact Finset.mem_union_right _ (Finset.mem_union_right _ hxS)
  have h348 := A0_add_348_hf hT0 hks_lo
  have hhf_def : hf T0 = T0 / 1200 + 2 := rfl
  have h1 : (Finset.Ico (A0 T0 k_split + 228 * hf T0) fin_cut).card ≤ 260 := by
    rw [Nat.card_Ico]
    have h228 : A0 T0 k_split + 228 * hf T0 + 120 * hf T0 = k_split := by omega
    dsimp only [fin_cut]; omega
  have h2 : (Finset.Ico (B + 1) (A0 T0 k_split + 708 * hf T0)).card ≤ 740 := by
    rw [Nat.card_Ico]
    have h708 : A0 T0 k_split + 708 * hf T0 = k_split + 360 * hf T0 := by omega
    omega
  calc (Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0) \
          U'.filter (fun fin => fin_cut ≤ fin ∧ fin ≤ T)).card
      ≤ (Finset.Ico (A0 T0 k_split + 228 * hf T0) fin_cut ∪
          (Finset.Ico (B + 1) (A0 T0 k_split + 708 * hf T0) ∪ S_bad)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Ico (A0 T0 k_split + 228 * hf T0) fin_cut).card +
          ((Finset.Ico (B + 1) (A0 T0 k_split + 708 * hf T0)).card + S_bad.card) :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ 1500 := by omega

lemma ordConv_scale (S : Finset ℕ) (m : ℕ) (a : ℕ → ℝ) (c : ℝ) (s : ℕ) :
    ordConv S m (fun x => a x * c) s = c ^ m * ordConv S m a s := by
  unfold ordConv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlen : l.length = m := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
  have hprod : ∀ xs : List ℕ, (xs.map (fun x => a x * c)).prod = c ^ xs.length * (xs.map a).prod := by
    intro xs
    induction xs with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      rw [ih]; ring
  rw [hprod, hlen]

lemma ordConv_mono_fn {S : Finset ℕ} {a b : ℕ → ℝ}
    (ha : ∀ x ∈ S, 0 ≤ a x) (hab : ∀ x ∈ S, a x ≤ b x) (m s : ℕ) :
    ordConv S m a s ≤ ordConv S m b s := by
  unfold ordConv
  refine Finset.sum_le_sum fun l hl => ?_
  have hmem := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2
  have haux : ∀ xs : List ℕ, (∀ x ∈ xs, x ∈ S) → (xs.map a).prod ≤ (xs.map b).prod := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons y ys ih =>
      intro hxs
      have hy : y ∈ S := hxs y (by simp)
      have hys : ∀ x ∈ ys, x ∈ S := fun x hx => hxs x (by simp [hx])
      simp only [List.map_cons, List.prod_cons]
      refine mul_le_mul (hab y hy) (ih hys) ?_ (le_trans (ha y hy) (hab y hy))
      exact List.prod_nonneg fun z hz => by
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        exact ha x (hys x hx)
  exact haux l hmem

/-- Exact `r`-fold discrete bin-index sum polynomial coefficient `polyP a r u s`. -/
def polyP (a : ℕ → ℝ) (r u s : ℕ) : ℝ :=
  ∑ idx ∈ (listsOfLen (Finset.range u) r).filter (fun idx => idx.sum = s), (idx.map a).prod

/-- Lower/upper `Q` and `C` bin-index sum polynomials matching `build_PQ_int`. -/
def polyQ_lo (a : ℕ → ℝ) (r u0 s : ℕ) : ℝ :=
  ∑ bi ∈ Finset.Ico (max 228 u0) 708,
    if bi ≤ s then a bi * polyP a (r - 1) bi (s - bi) else 0

def polyQ_hi (a : ℕ → ℝ) (r u0 s : ℕ) : ℝ :=
  ∑ bi ∈ Finset.Ico (max 228 u0) 708,
    if bi ≤ s then a bi * polyP a (r - 1) (bi + 1) (s - bi) else 0

def polyC_lo (a : ℕ → ℝ) (r q s : ℕ) : ℝ :=
  (if 228 ≤ q then polyP a r q s else 0) + (r : ℝ) * polyQ_lo a r (q + 1) s

def polyC_hi (a : ℕ → ℝ) (r q s : ℕ) : ℝ :=
  (if 228 ≤ q then polyP a r (q + 1) s else 0) + (r : ℝ) * polyQ_hi a r q s

lemma polyP_nonneg {a : ℕ → ℝ} (ha : ∀ q, 0 ≤ a q) (r u s : ℕ) :
    0 ≤ polyP a r u s := by
  unfold polyP
  refine Finset.sum_nonneg fun idx _ => List.prod_nonneg fun y hy => ?_
  rcases List.mem_map.mp hy with ⟨q, _, rfl⟩
  exact ha q

lemma sum_polyP_eq_pow (a : ℕ → ℝ) (r u : ℕ) :
    ∑ s ∈ Finset.range (r * u + 1), polyP a r u s = (∑ q ∈ Finset.range u, a q) ^ r := by
  unfold polyP
  rw [Finset.sum_fiberwise_of_maps_to (g := List.sum)]
  · induction r with
    | zero =>
      simp [listsOfLen]
    | succ r ih =>
      have hcard :
          ∑ idx ∈ listsOfLen (Finset.range u) (r + 1), (idx.map a).prod =
            (∑ q ∈ Finset.range u, a q) *
              ∑ idx ∈ listsOfLen (Finset.range u) r, (idx.map a).prod := by
        change ∑ idx ∈ (Finset.range u).biUnion (fun q => (listsOfLen (Finset.range u) r).image (q :: ·)),
            (idx.map a).prod = _
        rw [Finset.sum_biUnion]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2), Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ => by simp
        · intro x _ y _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro l hl₁ hl₂
          simp only [Finset.mem_image] at hl₁ hl₂
          rcases hl₁ with ⟨_, _, rfl⟩
          rcases hl₂ with ⟨_, _, heq⟩
          exact hne (List.cons.inj heq).1.symm
      rw [hcard, ih, pow_succ']
  · intro idx hidx
    rcases mem_listsOfLen.mp hidx with ⟨hlen, hmem⟩
    rw [Finset.mem_range]
    have hsum_le : ∀ xs : List ℕ, (∀ q ∈ xs, q < u) → xs.sum ≤ xs.length * u := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons y ys ih =>
        intro hxs
        have hy : y < u := hxs y (by simp)
        have hys := ih (fun q hq => hxs q (by simp [hq]))
        simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        omega
    have h1 := hsum_le idx (fun q hq => Finset.mem_range.mp (hmem q hq))
    rw [hlen] at h1
    omega

lemma discreteConv_eq_sum_polyP {r A₀ h m_bins : ℕ} (hh : 1 ≤ h) (c : ℕ → ℝ) (s : ℕ) :
    discreteConv r A₀ h m_bins (binPiecewise A₀ h m_bins c) s =
      ∑ t ∈ Finset.range (r * m_bins + 1),
        polyP c r m_bins t *
          (boxConv r h ((s : ℤ) - (r : ℤ) * (A₀ : ℤ) - (t : ℤ) * (h : ℤ)) : ℝ) := by
  rw [discreteConv_binPiecewise_eq_boxConv hh c s]
  rw [← Finset.sum_fiberwise_of_maps_to (s := listsOfLen (Finset.range m_bins) r)
    (t := Finset.range (r * m_bins + 1)) (g := List.sum)]
  · refine Finset.sum_congr rfl fun t _ => ?_
    unfold polyP
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx hidx => ?_
    have hsum : idx.sum = t := (Finset.mem_filter.mp hidx).2
    rw [hsum]
  · intro idx hidx
    rcases mem_listsOfLen.mp hidx with ⟨hlen, hmem⟩
    rw [Finset.mem_range]
    have hsum_le : ∀ xs : List ℕ, (∀ q ∈ xs, q < m_bins) → xs.sum ≤ xs.length * m_bins := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons y ys ih =>
        intro hxs
        have hy : y < m_bins := hxs y (by simp)
        have hys := ih (fun q hq => hxs q (by simp [hq]))
        simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        omega
    have h1 := hsum_le idx (fun q hq => Finset.mem_range.mp (hmem q hq))
    rw [hlen] at h1
    omega

lemma boxConv_eq_zero_of_neg (r h : ℕ) {d : ℤ} (hd : d < 0) :
    boxConv r h d = 0 := by
  rw [boxConv_eq_card_lists]
  have hemp : (listsOfLen (Finset.range h) r).filter (fun l => (l.sum : ℤ) = d) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro l _
    omega
  rw [hemp, Finset.card_empty, Nat.cast_zero]

/-- Exact `boxConv` step-up identity when summing `discreteConv r` over a full fine bin
`fin ∈ gridInterval T0 k_split bi`. -/
theorem sum_gridInterval_discreteConv_eq_boxConv {T0 k_split bi r m_bins s_target : ℕ}
    (c : ℕ → ℝ) :
    ∑ fin ∈ gridInterval T0 k_split bi,
      (if fin ≤ s_target then
        discreteConv r (A0 T0 k_split) (hf T0) m_bins
          (binPiecewise (A0 T0 k_split) (hf T0) m_bins c) (s_target - fin)
      else 0) =
    ∑ t ∈ Finset.range (r * m_bins + 1),
      polyP c r m_bins t *
        (boxConv (r + 1) (hf T0)
          ((s_target : ℤ) - ((r + 1 : ℕ) : ℤ) * (A0 T0 k_split : ℤ) -
            ((bi + t : ℕ) : ℤ) * (hf T0 : ℤ)) : ℝ) := by
  have hhf : 1 ≤ hf T0 := by unfold hf; omega
  have hsub_len : A0 T0 k_split + (bi + 1) * hf T0 - (A0 T0 k_split + bi * hf T0) = hf T0 := by
    have : (bi + 1) * hf T0 = bi * hf T0 + hf T0 := by ring
    omega
  rw [gridInterval, Finset.sum_Ico_eq_sum_range, hsub_len]
  have hterm : ∀ u ∈ Finset.range (hf T0),
      (if A0 T0 k_split + bi * hf T0 + u ≤ s_target then
        discreteConv r (A0 T0 k_split) (hf T0) m_bins
          (binPiecewise (A0 T0 k_split) (hf T0) m_bins c)
          (s_target - (A0 T0 k_split + bi * hf T0 + u))
      else 0) =
      ∑ t ∈ Finset.range (r * m_bins + 1),
        polyP c r m_bins t *
          (boxConv r (hf T0)
            (((s_target : ℤ) - ((r + 1 : ℕ) : ℤ) * (A0 T0 k_split : ℤ) -
              ((bi + t : ℕ) : ℤ) * (hf T0 : ℤ)) - (u : ℤ)) : ℝ) := by
    intro u _
    by_cases hle : A0 T0 k_split + bi * hf T0 + u ≤ s_target
    · rw [ite_eq_left hle, discreteConv_eq_sum_polyP hhf c]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine congrArg (fun d : ℤ => polyP c r m_bins t * (boxConv r (hf T0) d : ℝ)) ?_
      have hsub : ((s_target - (A0 T0 k_split + bi * hf T0 + u) : ℕ) : ℤ) =
          (s_target : ℤ) - (A0 T0 k_split : ℤ) - (bi : ℤ) * (hf T0 : ℤ) - (u : ℤ) := by
        omega
      rw [hsub]
      push_cast
      linarith
    · rw [ite_eq_right hle]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      have hneg : ((s_target : ℤ) - ((r + 1 : ℕ) : ℤ) * (A0 T0 k_split : ℤ) -
          ((bi + t : ℕ) : ℤ) * (hf T0 : ℤ)) - (u : ℤ) < 0 := by
        have h1 : (s_target : ℤ) < (A0 T0 k_split : ℤ) + (bi : ℤ) * (hf T0 : ℤ) + (u : ℤ) := by
          omega
        have h2 : (0 : ℤ) ≤ (r : ℤ) * (A0 T0 k_split : ℤ) :=
          mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg _)
        have h3 : (0 : ℤ) ≤ (t : ℤ) * (hf T0 : ℤ) :=
          mul_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg _)
        push_cast
        linarith only [h1, h2, h3]
      rw [boxConv_eq_zero_of_neg r (hf T0) hneg, Int.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  change (∑ u ∈ Finset.range (hf T0),
      (boxConv r (hf T0) (((s_target : ℤ) - ((r + 1 : ℕ) : ℤ) * (A0 T0 k_split : ℤ) -
        ((bi + t : ℕ) : ℤ) * (hf T0 : ℤ)) - (u : ℤ)) : ℝ)) =
    ((∑ u ∈ Finset.range (hf T0),
      boxConv r (hf T0) (((s_target : ℤ) - ((r + 1 : ℕ) : ℤ) * (A0 T0 k_split : ℤ) -
        ((bi + t : ℕ) : ℤ) * (hf T0 : ℤ)) - (u : ℤ)) : ℤ) : ℝ)
  rw [Int.cast_sum]

/-- Master `boxConv`-to-`cardinalBSpline` approximation for any nonnegative coefficient array
`coeff` (`r ∈ {2, 3, 4}`) at target `y ≤ 995` with argument shift `≤ δ`. -/
theorem sum_poly_boxConv_approx_bspline {T0 A0_val r M s_target : ℕ}
    (hT0 : 10 ^ 12 ≤ T0) (hr : r = 2 ∨ r = 3 ∨ r = 4) (hM : 1000 ≤ M)
    {coeff : ℕ → ℝ} (hc_nn : ∀ t < M, 0 ≤ coeff t) {B_sum y δ : ℝ}
    (hB : ∑ t ∈ Finset.range M, coeff t ≤ B_sum)
    (hy_le : y ≤ 1144) (hδ_nn : 0 ≤ δ)
    (hshift : |((s_target : ℝ) - (r : ℝ) * (A0_val : ℝ)) / (hf T0 : ℝ) - (y - 72 * (r : ℝ))| ≤ δ) :
    |(1 / (T0 : ℝ)) ^ (r - 1) *
        (∑ t ∈ Finset.range M, coeff t *
          (boxConv r (hf T0) ((s_target : ℤ) - (r : ℤ) * (A0_val : ℤ) - (t : ℤ) * (hf T0 : ℤ)) : ℝ)) -
      (1 / (1200 : ℝ)) ^ (r - 1) *
        (∑ t ∈ Finset.range 1000, coeff t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ)))| ≤
      B_sum * ((2 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ (r - 2) +
        (1 / (600 : ℝ)) ^ (r - 1) * δ + (20 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ (r - 2)) := by
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhf_ge1 : 1 ≤ hf T0 := by unfold hf; omega
  have hhf_pos : (0 : ℝ) < (hf T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_nn : 0 ≤ B_sum := le_trans (Finset.sum_nonneg fun t ht => hc_nn t (Finset.mem_range.mp ht)) hB
  have hratio_lo : (1 / 1200 : ℝ) ≤ (hf T0 : ℝ) / (T0 : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hT0_pos]
    have : (T0 : ℝ) ≤ 1200 * (hf T0 : ℝ) := by unfold hf; exact_mod_cast (by omega : T0 ≤ 1200 * (T0 / 1200 + 2))
    linarith
  have hratio_hi : (hf T0 : ℝ) / (T0 : ℝ) ≤ 1 / 1200 + 2 / (T0 : ℝ) := by
    have : 1200 * (hf T0 : ℝ) ≤ (T0 : ℝ) + 2400 := by
      unfold hf; exact_mod_cast (by omega : 1200 * (T0 / 1200 + 2) ≤ T0 + 2400)
    have h1 : (hf T0 : ℝ) / (T0 : ℝ) - 1 / 1200 ≤ 2 / (T0 : ℝ) := by
      rw [div_sub_div _ _ hT0_pos.ne' (by norm_num), div_le_div_iff₀ (by positivity) hT0_pos]
      nlinarith only [this, hT0_pos]
    linarith
  have hratio_le600 : (hf T0 : ℝ) / (T0 : ℝ) ≤ 1 / 600 := by
    have hT0r : (10 ^ 12 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
    have : 2 / (T0 : ℝ) ≤ 1 / 1200 := by rw [div_le_div_iff₀ hT0_pos (by norm_num)]; linarith
    linarith
  have htrunc :
      ∑ t ∈ Finset.range M, coeff t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ)) =
      ∑ t ∈ Finset.range 1000, coeff t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ)) := by
    rw [← Finset.sum_subset (Finset.range_mono hM)]
    intro t _ ht1000
    simp only [Finset.mem_range, not_lt] at ht1000
    have ht_ge : (1000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1000
    have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by rcases hr with rfl | rfl | rfl <;> norm_num
    have hneg : y - 72 * (r : ℝ) - (t : ℝ) ≤ 0 ∨ (r : ℝ) ≤ y - 72 * (r : ℝ) - (t : ℝ) :=
      Or.inl (by linarith)
    rw [cardinalBSpline_eq_zero_of_not_mem hr hneg, mul_zero]
  rw [← htrunc]
  -- Split into (1) `boxConv -> cardinalBSpline` at exact argument `x_t`,
  -- (2) Lipschitz shift `x_t -> y - 72*r - t`, and (3) scaling `(hf/T0)^(r-1) -> (1/1200)^(r-1)`.
  set S_box := (1 / (T0 : ℝ)) ^ (r - 1) *
    ∑ t ∈ Finset.range M, coeff t *
      (boxConv r (hf T0) ((s_target : ℤ) - (r : ℤ) * (A0_val : ℤ) - (t : ℤ) * (hf T0 : ℤ)) : ℝ)
  set S_mid := ((hf T0 : ℝ) / (T0 : ℝ)) ^ (r - 1) *
    ∑ t ∈ Finset.range M, coeff t *
      cardinalBSpline r (((s_target : ℝ) - (r : ℝ) * (A0_val : ℝ)) / (hf T0 : ℝ) - (t : ℝ))
  set S_sh := ((hf T0 : ℝ) / (T0 : ℝ)) ^ (r - 1) *
    ∑ t ∈ Finset.range M, coeff t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ))
  set S_fin := (1 / (1200 : ℝ)) ^ (r - 1) *
    ∑ t ∈ Finset.range M, coeff t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ))
  -- Step 1: `|S_box - S_mid| ≤ B_sum * (2 / T0) * (1 / 600)^(r - 2)`.
  have h1 : |S_box - S_mid| ≤ B_sum * ((2 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ (r - 2)) := by
    have hSmid_rw : S_mid = (1 / (T0 : ℝ)) ^ (r - 1) *
        ∑ t ∈ Finset.range M, coeff t *
          ((hf T0 : ℝ) ^ (r - 1) *
            cardinalBSpline r (((s_target : ℝ) - (r : ℝ) * (A0_val : ℝ)) / (hf T0 : ℝ) - (t : ℝ))) := by
      dsimp only [S_mid]
      rw [div_pow, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hSmid_rw]
    dsimp only [S_box]
    rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg zero_le_one hT0_pos.le) _),
      ← Finset.sum_sub_distrib]
    have hpt : ∀ t ∈ Finset.range M,
        |coeff t * (boxConv r (hf T0) ((s_target : ℤ) - (r : ℤ) * (A0_val : ℤ) - (t : ℤ) * (hf T0 : ℤ)) : ℝ) -
         coeff t * ((hf T0 : ℝ) ^ (r - 1) *
           cardinalBSpline r (((s_target : ℝ) - (r : ℝ) * (A0_val : ℝ)) / (hf T0 : ℝ) - (t : ℝ)))| ≤
        coeff t * (2 * (hf T0 : ℝ) ^ (r - 2)) := by
      intro t ht
      rw [← mul_sub, abs_mul, abs_of_nonneg (hc_nn t (Finset.mem_range.mp ht))]
      refine mul_le_mul_of_nonneg_left ?_ (hc_nn t (Finset.mem_range.mp ht))
      have harg : (((s_target : ℤ) - (r : ℤ) * (A0_val : ℤ) - (t : ℤ) * (hf T0 : ℤ) : ℤ) : ℝ) / (hf T0 : ℝ) =
          ((s_target : ℝ) - (r : ℝ) * (A0_val : ℝ)) / (hf T0 : ℝ) - (t : ℝ) := by
        push_cast; field_simp [hhf_pos.ne']
      rw [← harg]
      set d : ℤ := (s_target : ℤ) - (r : ℤ) * (A0_val : ℤ) - (t : ℤ) * (hf T0 : ℤ)
      rcases hr with rfl | rfl | rfl
      · simpa only [Nat.reduceSub, pow_one, pow_zero, mul_one] using
          le_trans (boxConv_approx_cardinalBSpline_two hhf_ge1 d) (by norm_num : (1 : ℝ) ≤ 2)
      · simpa only [Nat.reduceSub, pow_one] using
          le_trans (boxConv_approx_cardinalBSpline_three hhf_ge1 d)
            (by linarith : (3 / 2 : ℝ) * (hf T0 : ℝ) ≤ 2 * (hf T0 : ℝ))
      · simpa only [Nat.reduceSub] using boxConv_approx_cardinalBSpline_four hhf_ge1 d
    have hsum_bd := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hpt)
    rw [← Finset.sum_mul] at hsum_bd
    have hpow_fac : (1 / (T0 : ℝ)) ^ (r - 1) * (2 * (hf T0 : ℝ) ^ (r - 2)) =
        (2 / (T0 : ℝ)) * ((hf T0 : ℝ) / (T0 : ℝ)) ^ (r - 2) := by
      rcases hr with rfl | rfl | rfl <;> (simp only [Nat.reduceSub]; field_simp [hT0_pos.ne'])
    have hmono : ((hf T0 : ℝ) / (T0 : ℝ)) ^ (r - 2) ≤ (1 / (600 : ℝ)) ^ (r - 2) :=
      pow_le_pow_left₀ (div_nonneg hhf_pos.le hT0_pos.le) hratio_le600 _
    calc (1 / (T0 : ℝ)) ^ (r - 1) * |∑ t ∈ Finset.range M, _|
        ≤ (1 / (T0 : ℝ)) ^ (r - 1) * ((∑ t ∈ Finset.range M, coeff t) * (2 * (hf T0 : ℝ) ^ (r - 2))) :=
          mul_le_mul_of_nonneg_left hsum_bd (pow_nonneg (div_nonneg zero_le_one hT0_pos.le) _)
      _ = (∑ t ∈ Finset.range M, coeff t) * ((1 / (T0 : ℝ)) ^ (r - 1) * (2 * (hf T0 : ℝ) ^ (r - 2))) := by ring
      _ = (∑ t ∈ Finset.range M, coeff t) * ((2 / (T0 : ℝ)) * ((hf T0 : ℝ) / (T0 : ℝ)) ^ (r - 2)) := by
          rw [hpow_fac]
      _ ≤ B_sum * ((2 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ (r - 2)) :=
          mul_le_mul hB (mul_le_mul_of_nonneg_left hmono (div_nonneg (by norm_num) hT0_pos.le))
            (by positivity) hB_nn
  -- Step 2: `|S_mid - S_sh| ≤ B_sum * (1 / 600)^(r - 1) * δ`.
  have h2 : |S_mid - S_sh| ≤ B_sum * ((1 / (600 : ℝ)) ^ (r - 1) * δ) := by
    dsimp only [S_mid, S_sh]
    rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg hhf_pos.le hT0_pos.le) _),
      ← Finset.sum_sub_distrib]
    have hpt : ∀ t ∈ Finset.range M,
        |coeff t * cardinalBSpline r (((s_target : ℝ) - (r : ℝ) * (A0_val : ℝ)) / (hf T0 : ℝ) - (t : ℝ)) -
         coeff t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ))| ≤ coeff t * δ := by
      intro t ht
      rw [← mul_sub, abs_mul, abs_of_nonneg (hc_nn t (Finset.mem_range.mp ht))]
      refine mul_le_mul_of_nonneg_left ?_ (hc_nn t (Finset.mem_range.mp ht))
      have hlip := cardinalBSpline_lipschitz hr
        (((s_target : ℝ) - (r : ℝ) * (A0_val : ℝ)) / (hf T0 : ℝ) - (t : ℝ))
        (y - 72 * (r : ℝ) - (t : ℝ))
      have hsub_eq : (((s_target : ℝ) - (r : ℝ) * (A0_val : ℝ)) / (hf T0 : ℝ) - (t : ℝ)) -
          (y - 72 * (r : ℝ) - (t : ℝ)) =
          ((s_target : ℝ) - (r : ℝ) * (A0_val : ℝ)) / (hf T0 : ℝ) - (y - 72 * (r : ℝ)) := by ring
      rw [hsub_eq] at hlip
      exact le_trans hlip hshift
    have hsum_bd := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hpt)
    rw [← Finset.sum_mul] at hsum_bd
    have hpow_le : ((hf T0 : ℝ) / (T0 : ℝ)) ^ (r - 1) ≤ (1 / (600 : ℝ)) ^ (r - 1) :=
      pow_le_pow_left₀ (div_nonneg hhf_pos.le hT0_pos.le) hratio_le600 _
    calc ((hf T0 : ℝ) / (T0 : ℝ)) ^ (r - 1) * |∑ t ∈ Finset.range M, _|
        ≤ ((hf T0 : ℝ) / (T0 : ℝ)) ^ (r - 1) * ((∑ t ∈ Finset.range M, coeff t) * δ) :=
          mul_le_mul_of_nonneg_left hsum_bd (pow_nonneg (div_nonneg hhf_pos.le hT0_pos.le) _)
      _ ≤ (1 / (600 : ℝ)) ^ (r - 1) * (B_sum * δ) :=
          mul_le_mul hpow_le (mul_le_mul_of_nonneg_right hB hδ_nn)
            (mul_nonneg (Finset.sum_nonneg fun t ht => hc_nn t (Finset.mem_range.mp ht)) hδ_nn)
            (by positivity)
      _ = B_sum * ((1 / (600 : ℝ)) ^ (r - 1) * δ) := by ring
  -- Step 3: `|S_sh - S_fin| ≤ B_sum * (20 / T0) * (1 / 600)^(r - 2)`.
  have h3 : |S_sh - S_fin| ≤ B_sum * ((20 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ (r - 2)) := by
    dsimp only [S_sh, S_fin]
    rw [← sub_mul, abs_mul]
    have hdiff_pow : |((hf T0 : ℝ) / (T0 : ℝ)) ^ (r - 1) - (1 / (1200 : ℝ)) ^ (r - 1)| ≤
        (20 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ (r - 2) := by
      have hge0 : 0 ≤ ((hf T0 : ℝ) / (T0 : ℝ)) ^ (r - 1) - (1 / (1200 : ℝ)) ^ (r - 1) :=
        sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) hratio_lo _)
      rw [abs_of_nonneg hge0]
      set a := (hf T0 : ℝ) / (T0 : ℝ)
      set b := (1 / 1200 : ℝ)
      have hab : a - b ≤ 2 / (T0 : ℝ) := by linarith
      have ha600 : a ≤ 1 / 600 := hratio_le600
      have hb600 : b ≤ 1 / 600 := by norm_num [b]
      have ha0 : 0 ≤ a := div_nonneg hhf_pos.le hT0_pos.le
      have hb0 : 0 ≤ b := by norm_num [b]
      have h2T0_nn : 0 ≤ 2 / (T0 : ℝ) := div_nonneg (by norm_num) hT0_pos.le
      have h20_ge : 6 * (2 / (T0 : ℝ)) ≤ 20 / (T0 : ℝ) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hT0_pos]; norm_num
      rcases hr with rfl | rfl | rfl
      · simp only [Nat.reduceSub, pow_one, pow_zero, mul_one]
        linarith only [hab, h20_ge, h2T0_nn]
      · have hfac : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
        simp only [Nat.reduceSub, pow_one]
        rw [hfac]
        have hsum_le2 : a + b ≤ 2 * (1 / 600 : ℝ) := by linarith
        have hm := mul_le_mul hab hsum_le2 (add_nonneg ha0 hb0) h2T0_nn
        linarith only [hm, h20_ge, h2T0_nn]
      · have hfac : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
        simp only [Nat.reduceSub]
        rw [hfac]
        have hsq : a ^ 2 + a * b + b ^ 2 ≤ 3 * (1 / 600 : ℝ) ^ 2 := by
          nlinarith only [ha600, hb600, ha0, hb0]
        have hsq_nn : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith only [ha0, hb0]
        have hm := mul_le_mul hab hsq hsq_nn h2T0_nn
        linarith only [hm, h20_ge, h2T0_nn]
    have hsum_le : |∑ t ∈ Finset.range M, coeff t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ))| ≤
        B_sum := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun t ht =>
        mul_nonneg (hc_nn t (Finset.mem_range.mp ht)) (cardinalBSpline_nonneg hr _))]
      exact le_trans (Finset.sum_le_sum fun t ht =>
        mul_le_of_le_one_right (hc_nn t (Finset.mem_range.mp ht)) (cardinalBSpline_le_one hr _)) hB
    calc |((hf T0 : ℝ) / (T0 : ℝ)) ^ (r - 1) - (1 / (1200 : ℝ)) ^ (r - 1)| * |∑ t ∈ Finset.range M, _|
        ≤ ((20 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ (r - 2)) * B_sum :=
          mul_le_mul hdiff_pow hsum_le (abs_nonneg _) (by positivity)
      _ = B_sum * ((20 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ (r - 2)) := by ring
  have htri : |S_box - S_fin| ≤ |S_box - S_mid| + |S_mid - S_sh| + |S_sh - S_fin| := by
    have t1 := abs_add_le (S_box - S_mid) (S_mid - S_fin)
    have t2 := abs_add_le (S_mid - S_sh) (S_sh - S_fin)
    have e1 : S_box - S_fin = (S_box - S_mid) + (S_mid - S_fin) := by ring
    have e2 : S_mid - S_fin = (S_mid - S_sh) + (S_sh - S_fin) := by ring
    rw [e1]; rw [e2] at t1 ⊢; linarith only [t1, t2]
  linarith only [htri, h1, h2, h3]

end Erdos390Stage4ShellsCertGeom
