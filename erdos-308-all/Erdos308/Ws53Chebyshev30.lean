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

public import Erdos308.Defs

/-!
# Erdős Problem 308: Explicit 30-Factorial Chebyshev Bounds and Discrete Abel Summation

Proves the classical 30-factorial Chebyshev bounds on `Chebyshev.psi` and `Chebyshev.theta`
(plus the `(7, 10)` self-bootstrap improving the upper constant from `(6/5) A` to
`(90/77) A`), together with discrete Abel summation bounds on prime reciprocal sums and
prime counts.
-/

@[expose] public section

namespace Erdos308Ws53Chebyshev30

open Finset

/-! ### Section 1: The Chebyshev constant `A_cheb` and rational logarithm bounds -/

/-- The classical 30-factorial Chebyshev constant
`log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30 ≈ 0.92129202`. -/
noncomputable def A_cheb : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

private lemma log_six_eq : Real.log 6 = Real.log 2 + Real.log 3 := by
  have h : (6 : ℝ) = 2 * 3 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num)]

private lemma log_thirty_eq : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  have h : (30 : ℝ) = 2 * 3 * 5 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

private lemma log_six_bounds : (1.791759 : ℝ) < Real.log 6 ∧ Real.log 6 < (1.791760 : ℝ) := by
  rw [log_six_eq]
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  constructor <;> linarith

private lemma log_ten_bounds : (2.302585 : ℝ) < Real.log 10 ∧ Real.log 10 < (2.302586 : ℝ) := by
  rw [Real.log_ten_eq]
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h5l := Real.log_five_gt_d9
  have h5u := Real.log_five_lt_d9
  constructor <;> linarith

private lemma log_thirty_bounds : (3.401197 : ℝ) < Real.log 30 ∧ Real.log 30 < (3.401198 : ℝ) := by
  rw [log_thirty_eq]
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  have h5l := Real.log_five_gt_d9
  have h5u := Real.log_five_lt_d9
  constructor <;> linarith

private lemma log_seven_gt : (1.935 : ℝ) < Real.log 7 := by
  have h1 : (48 : ℝ) < 7 ^ 2 := by norm_num
  have h2 : Real.log 48 < Real.log (7 ^ 2) := Real.log_lt_log (by norm_num) h1
  have h48 : Real.log 48 = 4 * Real.log 2 + Real.log 3 := by
    have h : (48 : ℝ) = (2 : ℝ) ^ 4 * 3 := by norm_num
    rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  rw [h48, Real.log_pow] at h2
  push_cast at h2
  have h2l := Real.log_two_gt_d9
  have h3l := Real.log_three_gt_d9
  linarith

private lemma log_210_gt : (5.33 : ℝ) < Real.log 210 := by
  have h : (210 : ℝ) = 30 * 7 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_thirty_bounds.1, log_seven_gt]

/-- Explicit numerical bounds `0.92129 < A_cheb < 0.92130`. -/
theorem A_cheb_bounds : (0.92129 : ℝ) < A_cheb ∧ A_cheb < (0.92130 : ℝ) := by
  unfold A_cheb
  rw [log_thirty_eq]
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  have h5l := Real.log_five_gt_d9
  have h5u := Real.log_five_lt_d9
  constructor <;> linarith

/-! ### Section 2: Zero-integral bounds on `T(x) = log(⌊x⌋!)` and `S(x)` -/

/-- The log-factorial function `T(x) = ∑_{1 ≤ n ≤ ⌊x⌋} log n`. -/
noncomputable def T (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (n : ℝ)

/-- The Stirling main term `g(x) = x log x - x` (with `g 0 = 0`). -/
noncomputable def g (x : ℝ) : ℝ :=
  if x = 0 then 0 else x * Real.log x - x

/-- The 30-factorial Chebyshev difference `S(x) = T(x) - T(x/2) - T(x/3) - T(x/5) + T(x/30)`. -/
noncomputable def S (x : ℝ) : ℝ :=
  T x - T (x / 2) - T (x / 3) - T (x / 5) + T (x / 30)

private lemma g_of_pos {x : ℝ} (hx : 0 < x) : g x = x * Real.log x - x := by
  simp [g, hx.ne']

private lemma g_step_bounds (k : ℕ) (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤ g ((k : ℝ) + 1) - g (k : ℝ) ∧
    g ((k : ℝ) + 1) - g (k : ℝ) ≤ Real.log ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [g_of_pos hk1_pos, g_of_pos hk_pos]
  constructor
  · have hlog : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hk1_pos.le
    have hsimpl : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1) - 1) = -1 := by
      field_simp; ring
    rw [hsimpl] at hmul
    nlinarith
  · have hlog : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hk_pos.le
    have hsimpl : (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) = 1 := by
      field_simp; ring
    rw [hsimpl] at hmul
    nlinarith

private lemma T_nat_bounds (N : ℕ) (hN : 1 ≤ N) :
    g (N : ℝ) + 1 ≤ T (N : ℝ) ∧ T (N : ℝ) ≤ g (N : ℝ) + Real.log (N : ℝ) + 1 := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [T, g]
  | succ k hk ih =>
    have hT : T ((k + 1 : ℕ) : ℝ) = T (k : ℝ) + Real.log ((k + 1 : ℕ) : ℝ) := by
      unfold T
      rw [Nat.floor_natCast, Nat.floor_natCast]
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      ring
    rw [hT]
    have hstep := g_step_bounds k hk
    push_cast at hstep ⊢
    constructor <;> linarith

private lemma g_diff_bounds {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ g b - g a ∧ g b - g a ≤ (b - a) * Real.log b := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  rw [g_of_pos hb_pos, g_of_pos ha_pos]
  constructor
  · have hlog : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div ha_pos.ne' hb_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hb_pos.le
    have hsimpl : b * (a / b - 1) = a - b := by field_simp
    rw [hsimpl] at hmul
    have hlog_a : 0 ≤ Real.log a := Real.log_nonneg ha
    nlinarith
  · have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
    have hsimpl : a * (b / a - 1) = b - a := by field_simp
    rw [hsimpl] at hmul
    nlinarith

private lemma T_bounds {x : ℝ} (hx : 1 ≤ x) :
    g x - Real.log x + 1 ≤ T x ∧ T x ≤ g x + Real.log x + 1 := by
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfl_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hfl_ge1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
  have hT_eq : T x = T (⌊x⌋₊ : ℝ) := by simp [T]
  rw [hT_eq]
  have hnat := T_nat_bounds ⌊x⌋₊ h1
  have hgd := g_diff_bounds hfl_ge1 hfl_le
  have hlog_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by linarith) hfl_le
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hdiff_le : (x - (⌊x⌋₊ : ℝ)) * Real.log x ≤ Real.log x := by
    nlinarith
  constructor <;> linarith

private lemma g_cancel {x : ℝ} (hx : 0 < x) :
    g x - g (x / 2) - g (x / 3) - g (x / 5) + g (x / 30) = A_cheb * x := by
  rw [g_of_pos hx, g_of_pos (by positivity), g_of_pos (by positivity),
      g_of_pos (by positivity), g_of_pos (by positivity)]
  rw [Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num),
      Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num)]
  unfold A_cheb
  ring

private lemma S_lower {x : ℝ} (hx : 30 ≤ x) :
    A_cheb * x - 5 * Real.log x + (2 * Real.log 30 - 1) ≤ S x := by
  have hx_pos : 0 < x := by linarith
  have h1 := T_bounds (x := x) (by linarith)
  have h2 := T_bounds (x := x / 2) (by linarith)
  have h3 := T_bounds (x := x / 3) (by linarith)
  have h5 := T_bounds (x := x / 5) (by linarith)
  have h30 := T_bounds (x := x / 30) (by linarith)
  have hcan := g_cancel hx_pos
  have hl2 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx_pos.ne' (by norm_num)
  have hl3 : Real.log (x / 3) = Real.log x - Real.log 3 := Real.log_div hx_pos.ne' (by norm_num)
  have hl5 : Real.log (x / 5) = Real.log x - Real.log 5 := Real.log_div hx_pos.ne' (by norm_num)
  have hl30 : Real.log (x / 30) = Real.log x - Real.log 30 := Real.log_div hx_pos.ne' (by norm_num)
  have h30eq := log_thirty_eq
  unfold S
  linarith [h1.1, h2.2, h3.2, h5.2, h30.1]

private lemma S_upper {x : ℝ} (hx : 30 ≤ x) :
    S x ≤ A_cheb * x + 5 * Real.log x - (2 * Real.log 30 + 1) := by
  have hx_pos : 0 < x := by linarith
  have h1 := T_bounds (x := x) (by linarith)
  have h2 := T_bounds (x := x / 2) (by linarith)
  have h3 := T_bounds (x := x / 3) (by linarith)
  have h5 := T_bounds (x := x / 5) (by linarith)
  have h30 := T_bounds (x := x / 30) (by linarith)
  have hcan := g_cancel hx_pos
  have hl2 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx_pos.ne' (by norm_num)
  have hl3 : Real.log (x / 3) = Real.log x - Real.log 3 := Real.log_div hx_pos.ne' (by norm_num)
  have hl5 : Real.log (x / 5) = Real.log x - Real.log 5 := Real.log_div hx_pos.ne' (by norm_num)
  have hl30 : Real.log (x / 30) = Real.log x - Real.log 30 := Real.log_div hx_pos.ne' (by norm_num)
  have h30eq := log_thirty_eq
  unfold S
  linarith [h1.2, h2.1, h3.1, h5.1, h30.2]

/-! ### Section 3: Pure-`ℕ` step function and von Mangoldt double-sum identities -/

/-- The 30-periodic step function `m - ⌊m/2⌋ - ⌊m/3⌋ - ⌊m/5⌋ + ⌊m/30⌋ ∈ {0, 1}`. -/
def fStep (m : ℕ) : ℤ :=
  (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ)

private lemma fStep_bounds (m : ℕ) : 0 ≤ fStep m ∧ fStep m ≤ 1 := by
  simp only [fStep]; omega

private lemma fStep_zero : fStep 0 = 0 := by
  simp [fStep]

private lemma fStep_eq_one_of_lt_six {m : ℕ} (h1 : 1 ≤ m) (h6 : m < 6) : fStep m = 1 := by
  simp only [fStep]; omega

private lemma fStep_eq_one_of_seven_to_nine {m : ℕ} (h7 : 7 ≤ m) (h10 : m < 10) : fStep m = 1 := by
  simp only [fStep]; omega

private lemma floor_div_nat_eq {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd_pos : (0 : ℝ) < d := by positivity
    apply le_antisymm
    · rw [Nat.le_div_iff_mul_le hd]
      have h := Nat.floor_le (div_nonneg hx hd_pos.le)
      have hmul := (le_div_iff₀ hd_pos).mp h
      exact Nat.le_floor (by push_cast; linarith)
    · rw [Nat.le_floor_iff (div_nonneg hx hd_pos.le), le_div_iff₀ hd_pos]
      have h : ((⌊x⌋₊ / d * d : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d
      push_cast at h
      exact le_trans h (Nat.floor_le hx)

private lemma card_multiples_Icc (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
  have h_eq : (Finset.Icc 1 N).filter (fun n => d ∣ n) =
      (Finset.Icc 1 (N / d)).image (fun k => d * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, hN⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · omega
        · exact hk
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, ⟨k, rfl⟩⟩
      have := (Nat.le_div_iff_mul_le (by omega)).mp hkN
      linarith
  rw [h_eq, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega))]
  simp

private lemma T_eq_sum_vonMangoldt {x : ℝ} (hx : 0 ≤ x) :
    T x = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d * (⌊x / (d : ℝ)⌋₊ : ℝ) := by
  unfold T
  have hlog : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      Real.log (n : ℝ) = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        if d ∣ n then ArithmeticFunction.vonMangoldt d else 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [← ArithmeticFunction.vonMangoldt_sum (n := n)]
    symm
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hdn⟩
      exact ⟨hdn, by omega⟩
    · rintro ⟨hdn, hn0⟩
      refine ⟨⟨Nat.pos_of_dvd_of_pos hdn (by omega), le_trans (Nat.le_of_dvd (by omega) hdn) hn.2⟩, hdn⟩
  rw [Finset.sum_congr rfl hlog, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_multiples_Icc ⌊x⌋₊ d hd.1,
      floor_div_nat_eq hx d, mul_comm]

private lemma T_div_eq_sum_vonMangoldt {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
    T (x / (k : ℝ)) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d * ((⌊x / (d : ℝ)⌋₊ / k : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [T_eq_sum_vonMangoldt (div_nonneg hx hk_pos.le)]
  have hsub : Finset.Icc 1 ⌊x / (k : ℝ)⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro d hd
    rw [Finset.mem_Icc] at hd ⊢
    refine ⟨hd.1, le_trans hd.2 ?_⟩
    exact Nat.floor_mono (div_le_self hx (by exact_mod_cast hk))
  rw [Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro d _
    congr 2
    rw [floor_div_nat_eq (div_nonneg hx hk_pos.le) d, floor_div_nat_eq hx k,
        floor_div_nat_eq hx d, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  · intro d hd hnot
    rw [Finset.mem_Icc] at hd hnot
    push Not at hnot
    have hgt : ⌊x / (k : ℝ)⌋₊ < d := hnot hd.1
    have hzero : ⌊x / (k : ℝ) / (d : ℝ)⌋₊ = 0 := by
      rw [floor_div_nat_eq (div_nonneg hx hk_pos.le) d]
      exact Nat.div_eq_of_lt hgt
    rw [hzero]
    simp

private lemma S_eq_sum_vonMangoldt {x : ℝ} (hx : 0 ≤ x) :
    S x = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d * (fStep ⌊x / (d : ℝ)⌋₊ : ℝ) := by
  unfold S
  rw [T_eq_sum_vonMangoldt hx,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, T_div_eq_sum_vonMangoldt hx 2 (by omega),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, T_div_eq_sum_vonMangoldt hx 3 (by omega),
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, T_div_eq_sum_vonMangoldt hx 5 (by omega),
      show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, T_div_eq_sum_vonMangoldt hx 30 (by omega)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  simp only [fStep, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

private lemma psi_eq_sum_Icc_one (x : ℝ) :
    Chebyshev.psi x = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt d := by
  unfold Chebyshev.psi
  congr 1

private lemma psi_div_eq_sum_Icc_one {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : 1 ≤ k) :
    Chebyshev.psi (x / (k : ℝ)) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        if k ≤ ⌊x / (d : ℝ)⌋₊ then ArithmeticFunction.vonMangoldt d else 0 := by
  rw [psi_eq_sum_Icc_one, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro ⟨hd1, hdk⟩
    have hdx : d ≤ ⌊x⌋₊ := le_trans hdk (Nat.floor_mono (div_le_self hx (by exact_mod_cast hk)))
    refine ⟨⟨hd1, hdx⟩, ?_⟩
    rw [floor_div_nat_eq hx d, Nat.le_div_iff_mul_le (by omega), mul_comm]
    rw [floor_div_nat_eq hx k] at hdk
    exact (Nat.le_div_iff_mul_le (by omega)).mp hdk
  · intro ⟨⟨hd1, _⟩, hkd⟩
    refine ⟨hd1, ?_⟩
    rw [floor_div_nat_eq hx k, Nat.le_div_iff_mul_le (by omega), mul_comm]
    rw [floor_div_nat_eq hx d] at hkd
    exact (Nat.le_div_iff_mul_le (by omega)).mp hkd

private lemma S_le_psi {x : ℝ} (hx : 0 ≤ x) : S x ≤ Chebyshev.psi x := by
  rw [S_eq_sum_vonMangoldt hx, psi_eq_sum_Icc_one]
  apply Finset.sum_le_sum
  intro d _
  have hf : (fStep ⌊x / (d : ℝ)⌋₊ : ℝ) ≤ 1 := by exact_mod_cast (fStep_bounds _).2
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
  nlinarith

private lemma psi_sub_psi_div_six_le_S {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) ≤ S x := by
  rw [psi_eq_sum_Icc_one,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, psi_div_eq_sum_Icc_one hx 6 (by omega),
      S_eq_sum_vonMangoldt hx, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro d hd
  rw [Finset.mem_Icc] at hd
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
  have h1 : 1 ≤ ⌊x / (d : ℝ)⌋₊ := by
    rw [floor_div_nat_eq hx d]
    exact Nat.div_pos hd.2 hd.1
  by_cases h6 : 6 ≤ ⌊x / (d : ℝ)⌋₊
  · simp only [h6, ↓reduceIte, sub_self]
    have hf : (0 : ℝ) ≤ (fStep ⌊x / (d : ℝ)⌋₊ : ℝ) := by exact_mod_cast (fStep_bounds _).1
    exact mul_nonneg hΛ hf
  · simp only [h6, ↓reduceIte, sub_zero]
    have hf : fStep ⌊x / (d : ℝ)⌋₊ = 1 := fStep_eq_one_of_lt_six h1 (by omega)
    rw [hf]; simp

private lemma psi_boot_step_le_S {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) +
      (Chebyshev.psi (x / 7) - Chebyshev.psi (x / 10)) ≤ S x := by
  rw [psi_eq_sum_Icc_one,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, psi_div_eq_sum_Icc_one hx 6 (by omega),
      show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, psi_div_eq_sum_Icc_one hx 7 (by omega),
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, psi_div_eq_sum_Icc_one hx 10 (by omega),
      S_eq_sum_vonMangoldt hx]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  rw [Finset.mem_Icc] at hd
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
  set m := ⌊x / (d : ℝ)⌋₊
  have hm1 : 1 ≤ m := by
    change 1 ≤ ⌊x / (d : ℝ)⌋₊
    rw [floor_div_nat_eq hx d]
    exact Nat.div_pos hd.2 hd.1
  by_cases h6 : 6 ≤ m
  · by_cases h7 : 7 ≤ m
    · by_cases h10 : 10 ≤ m
      · simp only [h6, h7, h10, ↓reduceIte, sub_self, add_zero]
        have hf : (0 : ℝ) ≤ (fStep m : ℝ) := by exact_mod_cast (fStep_bounds m).1
        exact mul_nonneg hΛ hf
      · simp only [h6, h7, h10, ↓reduceIte, sub_self, sub_zero, zero_add]
        have hf : fStep m = 1 := fStep_eq_one_of_seven_to_nine h7 (by omega)
        rw [hf]; simp
    · have h10 : ¬ (10 ≤ m) := by omega
      simp only [h6, h7, h10, ↓reduceIte, sub_self, add_zero]
      have hf : (0 : ℝ) ≤ (fStep m : ℝ) := by exact_mod_cast (fStep_bounds m).1
      exact mul_nonneg hΛ hf
  · have h7 : ¬ (7 ≤ m) := by omega
    have h10 : ¬ (10 ≤ m) := by omega
    simp only [h6, h7, h10, ↓reduceIte, sub_zero, add_zero]
    have hf : fStep m = 1 := fStep_eq_one_of_lt_six hm1 (by omega)
    rw [hf]; simp

/-! ### Section 4: Explicit lower and upper bounds on `Chebyshev.psi` and `Chebyshev.theta` -/

/-- Stronger lower bound on `Chebyshev.psi` retaining the `+(2 log 30 - 1)` slack. -/
theorem psi_lower_strong (x : ℝ) (hx : 30 ≤ x) :
    A_cheb * x - 5 * Real.log x + (2 * Real.log 30 - 1) ≤ Chebyshev.psi x :=
  le_trans (S_lower hx) (S_le_psi (by linarith))

/-- Classical 30-factorial Chebyshev lower bound on `Chebyshev.psi`. -/
theorem psi_lower (x : ℝ) (hx : 30 ≤ x) :
    A_cheb * x - 5 * Real.log x ≤ Chebyshev.psi x := by
  have h := psi_lower_strong x hx
  linarith [log_thirty_bounds.1]

private lemma psi_nat_le_pow_two (n k : ℕ) (h : Nat.lcmUpto n ≤ 2 ^ k) :
    Chebyshev.psi (n : ℝ) ≤ (k : ℝ) * Real.log 2 := by
  rw [Chebyshev.psi_eq_log_lcmUpto]
  have hpos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  have hle : (Nat.lcmUpto n : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h
  calc Real.log (Nat.lcmUpto n : ℝ)
      ≤ Real.log ((2 : ℝ) ^ k) := Real.log_le_log hpos hle
    _ = (k : ℝ) * Real.log 2 := by rw [Real.log_pow]

private lemma psi_upper_plain_small {x : ℝ} (hx1 : 1 ≤ x) (hx30 : x < 30) :
    Chebyshev.psi x ≤ (6 / 5 : ℝ) * A_cheb * x + (7 / 5 : ℝ) * (Real.log x) ^ 2 := by
  have hAl := A_cheb_bounds.1
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have hlog_mono : ∀ {a : ℝ}, 0 < a → a ≤ x → Real.log a ≤ Real.log x :=
    fun ha hax => Real.log_le_log ha hax
  by_cases h2 : x < 2
  · rw [Chebyshev.psi_eq_zero_of_lt_two h2]
    nlinarith [sq_nonneg (Real.log x)]
  · push Not at h2
    by_cases h4 : x < 4
    · have hfl : ⌊x⌋₊ ≤ 3 := by
        have : ⌊x⌋₊ < 4 := (Nat.floor_lt (by linarith)).mpr h4
        omega
      have hpsi : Chebyshev.psi x ≤ Chebyshev.psi (3 : ℕ) := by
        rw [Chebyshev.psi_eq_psi_coe_floor x]
        exact Chebyshev.psi_mono (by exact_mod_cast hfl)
      have hlcm : Chebyshev.psi (3 : ℕ) ≤ 3 * Real.log 2 :=
        psi_nat_le_pow_two 3 3 (by decide)
      have hlog : Real.log 2 ≤ Real.log x := hlog_mono (by norm_num) h2
      nlinarith
    · push Not at h4
      by_cases h8 : x < 8
      · have hfl : ⌊x⌋₊ ≤ 7 := by
          have : ⌊x⌋₊ < 8 := (Nat.floor_lt (by linarith)).mpr h8
          omega
        have hpsi : Chebyshev.psi x ≤ Chebyshev.psi (7 : ℕ) := by
          rw [Chebyshev.psi_eq_psi_coe_floor x]
          exact Chebyshev.psi_mono (by exact_mod_cast hfl)
        have hlcm : Chebyshev.psi (7 : ℕ) ≤ 9 * Real.log 2 :=
          psi_nat_le_pow_two 7 9 (by decide)
        have hlog : 2 * Real.log 2 ≤ Real.log x := by
          have : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
          linarith [hlog_mono (by norm_num) h4]
        nlinarith
      · push Not at h8
        by_cases h16 : x < 16
        · have hfl : ⌊x⌋₊ ≤ 15 := by
            have : ⌊x⌋₊ < 16 := (Nat.floor_lt (by linarith)).mpr h16
            omega
          have hpsi : Chebyshev.psi x ≤ Chebyshev.psi (15 : ℕ) := by
            rw [Chebyshev.psi_eq_psi_coe_floor x]
            exact Chebyshev.psi_mono (by exact_mod_cast hfl)
          have hlcm : Chebyshev.psi (15 : ℕ) ≤ 19 * Real.log 2 :=
            psi_nat_le_pow_two 15 19 (by decide)
          have hlog : 3 * Real.log 2 ≤ Real.log x := by
            have : Real.log 8 = 3 * Real.log 2 := by
              rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
            linarith [hlog_mono (by norm_num) h8]
          nlinarith
        · push Not at h16
          by_cases h23 : x < 23
          · have hfl : ⌊x⌋₊ ≤ 22 := by
              have : ⌊x⌋₊ < 23 := (Nat.floor_lt (by linarith)).mpr h23
              omega
            have hpsi : Chebyshev.psi x ≤ Chebyshev.psi (22 : ℕ) := by
              rw [Chebyshev.psi_eq_psi_coe_floor x]
              exact Chebyshev.psi_mono (by exact_mod_cast hfl)
            have hlcm : Chebyshev.psi (22 : ℕ) ≤ 28 * Real.log 2 :=
              psi_nat_le_pow_two 22 28 (by decide)
            have hlog : 4 * Real.log 2 ≤ Real.log x := by
              have : Real.log 16 = 4 * Real.log 2 := by
                rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
              linarith [hlog_mono (by norm_num) h16]
            nlinarith
          · push Not at h23
            have hfl : ⌊x⌋₊ ≤ 29 := by
              have : ⌊x⌋₊ < 30 := (Nat.floor_lt (by linarith)).mpr hx30
              omega
            have hpsi : Chebyshev.psi x ≤ Chebyshev.psi (29 : ℕ) := by
              rw [Chebyshev.psi_eq_psi_coe_floor x]
              exact Chebyshev.psi_mono (by exact_mod_cast hfl)
            have hlcm : Chebyshev.psi (29 : ℕ) ≤ 42 * Real.log 2 :=
              psi_nat_le_pow_two 29 42 (by decide)
            have hlog : 4 * Real.log 2 ≤ Real.log x := by
              have : Real.log 16 = 4 * Real.log 2 := by
                rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
              linarith [hlog_mono (by norm_num) (by linarith : (16 : ℝ) ≤ x)]
            nlinarith

/-- Plain 30-factorial Chebyshev upper bound on `Chebyshev.psi` (with zero additive constant). -/
theorem psi_upper_plain (x : ℝ) (hx : 1 ≤ x) :
    Chebyshev.psi x ≤ (6 / 5 : ℝ) * A_cheb * x + (7 / 5 : ℝ) * (Real.log x) ^ 2 := by
  suffices ∀ n : ℕ, ∀ y : ℝ, 1 ≤ y → ⌊y⌋₊ = n →
      Chebyshev.psi y ≤ (6 / 5 : ℝ) * A_cheb * y + (7 / 5 : ℝ) * (Real.log y) ^ 2 by
    exact this ⌊x⌋₊ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy hfl
    by_cases hy30 : y < 30
    · exact psi_upper_plain_small hy hy30
    · push Not at hy30
      have h6_ge1 : (1 : ℝ) ≤ y / 6 := by linarith
      have h6_lt : ⌊y / 6⌋₊ < n := by
        rw [← hfl]
        have hfl_ge : 30 ≤ ⌊y⌋₊ := Nat.le_floor hy30
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, floor_div_nat_eq (by linarith) 6]
        omega
      have hih := ih ⌊y / 6⌋₊ h6_lt (y / 6) h6_ge1 rfl
      have hstep := psi_sub_psi_div_six_le_S (by linarith : 0 ≤ y)
      have hS := S_upper hy30
      have hlog6_eq : Real.log (y / 6) = Real.log y - Real.log 6 :=
        Real.log_div (by linarith) (by norm_num)
      rw [hlog6_eq] at hih
      have hL_ge : Real.log 30 ≤ Real.log y := Real.log_le_log (by norm_num) hy30
      have h6b := log_six_bounds
      have h30b := log_thirty_bounds
      nlinarith

/-- Rational 5th-root AM-GM: `v^(12/5) ≤ (1024/3645) v^3 + (243/320) v^2` for `0 ≤ v`. -/
private lemma rpow_twelve_fifths_le {v : ℝ} (hv : 0 ≤ v) :
    v ^ ((12 : ℝ) / 5) ≤ (1024 / 3645 : ℝ) * v ^ 3 + (243 / 320 : ℝ) * v ^ 2 := by
  set a : ℝ := (512 / 729 : ℝ) * v ^ 3
  set b : ℝ := (81 / 64 : ℝ) * v ^ 2
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  -- Show (v^(12/5))^5 ≤ ((2a + 3b)/5)^5 using a^2 * b^3 = v^12 and weighted AM-GM.
  have hprod : a ^ 2 * b ^ 3 = v ^ 12 := by
    simp only [a, b]; ring
  have hamgm : a ^ 2 * b ^ 3 ≤ ((2 * a + 3 * b) / 5) ^ 5 := by
    -- Elementary polynomial identity: ((2a+3b)/5)^5 - a^2 b^3 ≥ 0 for a, b ≥ 0.
    -- Rewrite (2a + 3b)^5 - 3125 a^2 b^3 = (a - b)^2 * (32 a^3 + 304 a^2 b + 1122 a b^2 + 1297 b^3 + ...).
    have hpoly : (2 * a + 3 * b) ^ 5 - 3125 * a ^ 2 * b ^ 3 =
        (a - b) ^ 2 * (32 * a ^ 3 + 304 * a ^ 2 * b + 1296 * a * b ^ 2 + 243 * b ^ 3) := by ring
    have hnn : 0 ≤ (2 * a + 3 * b) ^ 5 - 3125 * a ^ 2 * b ^ 3 := by
      rw [hpoly]; positivity
    have hdiv : ((2 * a + 3 * b) / 5) ^ 5 = (2 * a + 3 * b) ^ 5 / 3125 := by ring
    rw [hdiv]
    linarith
  have h5_lhs : (v ^ ((12 : ℝ) / 5)) ^ 5 = v ^ 12 := by
    rw [← Real.rpow_natCast (v ^ ((12 : ℝ) / 5)) 5, ← Real.rpow_mul hv]
    norm_num
  have h5_le : (v ^ ((12 : ℝ) / 5)) ^ 5 ≤ ((2 * a + 3 * b) / 5) ^ 5 := by
    rw [h5_lhs, ← hprod]; exact hamgm
  have hle : v ^ ((12 : ℝ) / 5) ≤ (2 * a + 3 * b) / 5 := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 ≤ (2 * a + 3 * b) / 5 := by positivity
    have hpow : ((2 * a + 3 * b) / 5) ^ 5 < (v ^ ((12 : ℝ) / 5)) ^ 5 :=
      pow_lt_pow_left₀ hlt hpos (by norm_num)
    linarith
  have hrhs : (2 * a + 3 * b) / 5 = (1024 / 3645 : ℝ) * v ^ 3 + (243 / 320 : ℝ) * v ^ 2 := by
    simp only [a, b]; ring
  linarith

/-- Pure polynomial certificate for `theta_lower`, kept separate so `v` stays opaque. -/
private lemma theta_lower_poly {v : ℝ} (hv : 1 ≤ v) :
    1.10556 * (v ^ 6 + v ^ 4 + (1024 / 3645 : ℝ) * v ^ 3 + (243 / 320 : ℝ) * v ^ 2) +
      0.56156 * ((160 / 27 : ℝ) * v - 3.533) ^ 2 ≤ 1.6 * v ^ 6 + 25 + 5.8023 := by
  have hv_nn : 0 ≤ v := by linarith
  have hcoeff_reduce :
      (0.4944 : ℝ) * v ^ 6 - 1.1056 * v ^ 4 - 0.3106 * v ^ 3 - 20.56 * v ^ 2 +
        23.513 * v + 23.792 ≤
      (1.6 * v ^ 6 + 25 + 5.8023) -
        (1.10556 * (v ^ 6 + v ^ 4 + (1024 / 3645 : ℝ) * v ^ 3 + (243 / 320 : ℝ) * v ^ 2) +
          0.56156 * ((160 / 27 : ℝ) * v - 3.533) ^ 2) := by
    apply sub_nonneg.mp
    have hdiff : ((1.6 * v ^ 6 + 25 + 5.8023) -
        (1.10556 * (v ^ 6 + v ^ 4 + (1024 / 3645 : ℝ) * v ^ 3 + (243 / 320 : ℝ) * v ^ 2) +
          0.56156 * ((160 / 27 : ℝ) * v - 3.533) ^ 2)) -
        ((0.4944 : ℝ) * v ^ 6 - 1.1056 * v ^ 4 - 0.3106 * v ^ 3 - 20.56 * v ^ 2 +
          23.513 * v + 23.792) =
        (1 / 25000 : ℝ) * v ^ 6 + (1 / 25000 : ℝ) * v ^ 4 +
          (121 / 10125000 : ℝ) * v ^ 3 + (2266067 / 5832000000 : ℝ) * v ^ 2 +
          (16421 / 16875000 : ℝ) * v + (21452529 / 25000000000 : ℝ) := by ring
    rw [hdiff]
    positivity
  have hQ : 0 ≤ (0.4944 : ℝ) * v ^ 6 - 1.1056 * v ^ 4 - 0.3106 * v ^ 3 - 20.56 * v ^ 2 +
      23.513 * v + 23.792 := by
    by_cases hv2 : 2 ≤ v
    · set t : ℝ := v - 2 with ht_def
      have ht : 0 ≤ t := by linarith
      have hv_eq : v = t + 2 := by linarith
      rw [hv_eq]
      have hshift : (0.4944 : ℝ) * (t + 2) ^ 6 - 1.1056 * (t + 2) ^ 4 -
          0.3106 * (t + 2) ^ 3 - 20.56 * (t + 2) ^ 2 + 23.513 * (t + 2) + 23.792 =
          (47 * (t - 14543 / 470000) ^ 2 + 941151 / 4700000000) +
          ((11349 / 500 : ℝ) * t ^ 2 + (349743 / 5000 : ℝ) * t ^ 3 +
            (17849 / 625 : ℝ) * t ^ 4 + (3708 / 625 : ℝ) * t ^ 5 + (309 / 625 : ℝ) * t ^ 6) := by
        ring
      rw [hshift]
      positivity
    · push Not at hv2
      set u : ℝ := 2 - v with hu_def
      have hu0 : 0 ≤ u := by linarith
      have hu1 : u ≤ 1 := by linarith
      have hv_eq : v = 2 - u := by linarith
      rw [hv_eq]
      have hshift : (0.4944 : ℝ) * (2 - u) ^ 6 - 1.1056 * (2 - u) ^ 4 -
          0.3106 * (2 - u) ^ 3 - 20.56 * (2 - u) ^ 2 + 23.513 * (2 - u) + 23.792 =
          (113 / 2500 : ℝ) + (14543 / 5000 : ℝ) * u + (34849 / 500 : ℝ) * u ^ 2 -
          (349743 / 5000 : ℝ) * u ^ 3 + (17849 / 625 : ℝ) * u ^ 4 -
          (3708 / 625 : ℝ) * u ^ 5 + (309 / 625 : ℝ) * u ^ 6 := by ring
      rw [hshift]
      have hu2 : u ^ 2 ≤ u := by nlinarith
      have hu3 : u ^ 3 ≤ u ^ 2 := by nlinarith
      have hu4 : 0 ≤ u ^ 4 := by positivity
      have hu5 : u ^ 5 ≤ u ^ 4 := by nlinarith
      have hu6 : 0 ≤ u ^ 6 := by positivity
      linarith
  linarith

/-- Explicit 30-factorial Chebyshev lower bound on `Chebyshev.theta`. -/
theorem theta_lower (x : ℝ) (hx : 30 ≤ x) :
    A_cheb * x - 1.6 * Real.sqrt x - 5 * Real.log x - 25 ≤ Chebyshev.theta x := by
  have hx_pos : 0 < x := by linarith
  have hx_ge1 : (1 : ℝ) ≤ x := by linarith
  have hpsi := psi_lower_strong x hx
  have hdiff := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have h2_ge1 : (1 : ℝ) ≤ x ^ ((2 : ℝ)⁻¹) := Real.one_le_rpow hx_ge1 (by norm_num)
  have h3_ge1 : (1 : ℝ) ≤ x ^ ((3 : ℝ)⁻¹) := Real.one_le_rpow hx_ge1 (by norm_num)
  have h5_ge1 : (1 : ℝ) ≤ x ^ ((5 : ℝ)⁻¹) := Real.one_le_rpow hx_ge1 (by norm_num)
  have hp2 := psi_upper_plain (x ^ ((2 : ℝ)⁻¹)) h2_ge1
  have hp3 := psi_upper_plain (x ^ ((3 : ℝ)⁻¹)) h3_ge1
  have hp5 := psi_upper_plain (x ^ ((5 : ℝ)⁻¹)) h5_ge1
  rw [Real.log_rpow hx_pos] at hp2 hp3 hp5
  -- Express everything in terms of v = x^(1/12) ≥ 1.
  set v : ℝ := x ^ ((1 : ℝ) / 12)
  have hv1 : 1 ≤ v := Real.one_le_rpow hx_ge1 (by norm_num)
  have hv_pos : 0 < v := by linarith
  have hv6 : x ^ ((2 : ℝ)⁻¹) = v ^ 6 := by
    rw [← Real.rpow_natCast v 6, ← Real.rpow_mul hx_pos.le]; congr 1; norm_num
  have hsqrt : Real.sqrt x = v ^ 6 := by
    rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, hv6]
  have hv4 : x ^ ((3 : ℝ)⁻¹) = v ^ 4 := by
    rw [← Real.rpow_natCast v 4, ← Real.rpow_mul hx_pos.le]; congr 1; norm_num
  have hv5 : x ^ ((5 : ℝ)⁻¹) = v ^ ((12 : ℝ) / 5) := by
    rw [← Real.rpow_mul hx_pos.le]; congr 1; norm_num
  have hv5_le := rpow_twelve_fifths_le hv_pos.le
  -- Bound log x = 12 log v ≤ (160/27) v - 3.533 via log(v / (81/40)) ≤ v / (81/40) - 1.
  have hlogx_eq : Real.log x = 12 * Real.log v := by
    have : x = v ^ 12 := by
      rw [← Real.rpow_natCast v 12, ← Real.rpow_mul hx_pos.le]
      norm_num
    conv_lhs => rw [this]
    rw [Real.log_pow]
    push_cast; ring
  have hlog_v_ub : Real.log v ≤ (40 / 81 : ℝ) * v + (4 * Real.log 3 - 3 * Real.log 2 - Real.log 5 - 1) := by
    have h := Real.log_le_sub_one_of_pos (x := v / (81 / 40 : ℝ)) (by positivity)
    rw [Real.log_div hv_pos.ne' (by norm_num)] at h
    have h8140 : Real.log (81 / 40 : ℝ) = 4 * Real.log 3 - 3 * Real.log 2 - Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num),
          show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow,
          show (40 : ℝ) = 2 ^ 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow]
      push_cast; ring
    rw [h8140] at h
    linarith
  have hlogx_ub : Real.log x ≤ (160 / 27 : ℝ) * v - 3.533 := by
    have h2l := Real.log_two_gt_d9
    have h3u := Real.log_three_lt_d9
    have h5l := Real.log_five_gt_d9
    linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
  have hlogx_sq : (Real.log x) ^ 2 ≤ ((160 / 27 : ℝ) * v - 3.533) ^ 2 := by
    nlinarith
  have hC0 : (6 / 5 : ℝ) * A_cheb ≤ 1.10556 := by linarith [A_cheb_bounds.2]
  have h30l : (5.8023 : ℝ) ≤ 2 * Real.log 30 - 1 := by linarith [log_thirty_bounds.1]
  -- Reduce to polynomial inequality P(v) ≥ 0 for v ≥ 1.
  have hsum_psi : Chebyshev.psi (x ^ ((2 : ℝ)⁻¹)) + Chebyshev.psi (x ^ ((3 : ℝ)⁻¹)) +
      Chebyshev.psi (x ^ ((5 : ℝ)⁻¹)) ≤
      1.10556 * (v ^ 6 + v ^ 4 + (1024 / 3645 : ℝ) * v ^ 3 + (243 / 320 : ℝ) * v ^ 2) +
      0.56156 * ((160 / 27 : ℝ) * v - 3.533) ^ 2 := by
    have hv_sum_nn : 0 ≤ v ^ 6 + v ^ 4 + ((1024 / 3645 : ℝ) * v ^ 3 + (243 / 320 : ℝ) * v ^ 2) := by
      positivity
    have hC0_nn : 0 ≤ (6 / 5 : ℝ) * A_cheb := by linarith [A_cheb_bounds.1]
    have hcomb : (6 / 5 : ℝ) * A_cheb * (x ^ ((2 : ℝ)⁻¹) + x ^ ((3 : ℝ)⁻¹) + x ^ ((5 : ℝ)⁻¹)) ≤
        1.10556 * (v ^ 6 + v ^ 4 + (1024 / 3645 : ℝ) * v ^ 3 + (243 / 320 : ℝ) * v ^ 2) := by
      rw [hv6, hv4, hv5]
      have h1 : v ^ 6 + v ^ 4 + v ^ ((12 : ℝ) / 5) ≤
          v ^ 6 + v ^ 4 + ((1024 / 3645 : ℝ) * v ^ 3 + (243 / 320 : ℝ) * v ^ 2) := by linarith
      nlinarith
    have hlog_coeff : (7 / 5 : ℝ) * ((2 : ℝ)⁻¹ * Real.log x) ^ 2 +
        (7 / 5 : ℝ) * ((3 : ℝ)⁻¹ * Real.log x) ^ 2 +
        (7 / 5 : ℝ) * ((5 : ℝ)⁻¹ * Real.log x) ^ 2 ≤
        0.56156 * ((160 / 27 : ℝ) * v - 3.533) ^ 2 := by
      have hsq_eq : (7 / 5 : ℝ) * ((2 : ℝ)⁻¹ * Real.log x) ^ 2 +
          (7 / 5 : ℝ) * ((3 : ℝ)⁻¹ * Real.log x) ^ 2 +
          (7 / 5 : ℝ) * ((5 : ℝ)⁻¹ * Real.log x) ^ 2 = (2527 / 4500 : ℝ) * (Real.log x) ^ 2 := by
        ring
      rw [hsq_eq]
      nlinarith [sq_nonneg (Real.log x)]
    linarith
  have hpoly := theta_lower_poly hv1
  rw [hsqrt]
  linarith

/-- Elementary log-squared bound `(log x)^2 ≤ 4 √x` for `x ≥ 1`. -/
private lemma log_sq_le_four_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 4 * Real.sqrt x := by
  set y : ℝ := Real.sqrt (Real.sqrt x)
  have hx_nn : 0 ≤ x := by linarith
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hy2 : y ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hy4 : y ^ 4 = x := by
    have : y ^ 4 = (y ^ 2) ^ 2 := by ring
    rw [this, hy2, Real.sq_sqrt hx_nn]
  have hlog : Real.log x = 4 * Real.log y := by
    conv_lhs => rw [← hy4]
    rw [Real.log_pow]; push_cast; ring
  have hly : Real.log y ≤ y / 2 := by
    have h := Real.log_le_sub_one_of_pos (x := y / 2) (by positivity)
    rw [Real.log_div hy_pos.ne' (by norm_num)] at h
    linarith [Real.log_two_lt_d9]
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_le : Real.log x ≤ 2 * y := by linarith
  nlinarith [hy2]

/-- Direct `(7, 10)` self-bootstrapped Chebyshev upper bound on `Chebyshev.psi` with the
exact optimal leading constant `(90 / 77) * A_cheb ≈ 1.076835`. -/
theorem psi_upper_boot_sqrt (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ (90 / 77 : ℝ) * A_cheb * x + 10 * Real.sqrt x := by
  suffices ∀ n : ℕ, ∀ y : ℝ, 0 ≤ y → ⌊y⌋₊ = n →
      Chebyshev.psi y ≤ (90 / 77 : ℝ) * A_cheb * y + 10 * Real.sqrt y by
    exact this ⌊x⌋₊ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy hfl
    by_cases hy1 : y < 1
    · rw [Chebyshev.psi_eq_zero_of_lt_two (by linarith)]
      have hA : 0 ≤ A_cheb := by linarith [A_cheb_bounds.1]
      positivity
    · push Not at hy1
      by_cases hy210 : y < 210
      · have hp := psi_upper_plain y hy1
        have hlsq := log_sq_le_four_sqrt hy1
        have hsq_le : Real.sqrt y ≤ 15 := by
          rw [Real.sqrt_le_left (by norm_num)]; linarith
        have hy_eq : y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy).symm
        have hAu := A_cheb_bounds.2
        have hsq_nn : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
        nlinarith
      · push Not at hy210
        have h6_lt : ⌊y / 6⌋₊ < n := by
          rw [← hfl]
          have hfl_ge : 210 ≤ ⌊y⌋₊ := Nat.le_floor hy210
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, floor_div_nat_eq hy 6]
          omega
        have h10_lt : ⌊y / 10⌋₊ < n := by
          rw [← hfl]
          have hfl_ge : 210 ≤ ⌊y⌋₊ := Nat.le_floor hy210
          rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, floor_div_nat_eq hy 10]
          omega
        have hih6 := ih ⌊y / 6⌋₊ h6_lt (y / 6) (by linarith) rfl
        have hih10 := ih ⌊y / 10⌋₊ h10_lt (y / 10) (by linarith) rfl
        have hlow7 := psi_lower_strong (y / 7) (by linarith)
        have hstep := psi_boot_step_le_S hy
        have hS := S_upper (x := y) (by linarith)
        have hlog7_div : Real.log (y / 7) = Real.log y - Real.log 7 :=
          Real.log_div (by linarith) (by norm_num)
        rw [hlog7_div] at hlow7
        -- Bound √(y/6) + √(y/10) ≤ 0.726 √y
        have hsq6 : Real.sqrt (y / 6) ≤ (0.409 : ℝ) * Real.sqrt y := by
          rw [Real.sqrt_div hy]
          have h6 : (1 : ℝ) / Real.sqrt 6 ≤ 0.409 := by
            rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
            have : (1 : ℝ) ≤ (0.409 * Real.sqrt 6) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg 6]
          have := mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg y)
          linarith [show (1 : ℝ) / Real.sqrt 6 * Real.sqrt y = Real.sqrt y / Real.sqrt 6 by ring]
        have hsq10 : Real.sqrt (y / 10) ≤ (0.317 : ℝ) * Real.sqrt y := by
          rw [Real.sqrt_div hy]
          have h10 : (1 : ℝ) / Real.sqrt 10 ≤ 0.317 := by
            rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
            have : (1 : ℝ) ≤ (0.317 * Real.sqrt 10) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg 10]
          have := mul_le_mul_of_nonneg_right h10 (Real.sqrt_nonneg y)
          linarith [show (1 : ℝ) / Real.sqrt 10 * Real.sqrt y = Real.sqrt y / Real.sqrt 10 by ring]
        -- Bound 10 log y ≤ 2 √y + 20 (log 10 - 1)
        have hlogy : Real.log y ≤ (1 / 5 : ℝ) * Real.sqrt y + 2 * (Real.log 10 - 1) := by
          have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
          have h := Real.log_le_sub_one_of_pos (x := Real.sqrt y / 10) (by positivity)
          rw [Real.log_div hsq_pos.ne' (by norm_num)] at h
          have hlog_sq : Real.log y = 2 * Real.log (Real.sqrt y) := by
            conv_lhs => rw [← Real.sq_sqrt hy]
            rw [Real.log_pow]; push_cast; ring
          linarith
        have hsq210 : (14 : ℝ) ≤ Real.sqrt y := by
          rw [Real.le_sqrt (by norm_num) hy]; linarith
        have h30l := log_thirty_bounds.1
        have h10u := log_ten_bounds.2
        have h7l := log_seven_gt
        nlinarith

/-- Direct `(7, 10)` self-bootstrapped Chebyshev upper bound on `Chebyshev.theta` with the
exact optimal leading constant `(90 / 77) * A_cheb ≈ 1.076835`. -/
theorem theta_upper_boot_sqrt (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.theta x ≤ (90 / 77 : ℝ) * A_cheb * x + 10 * Real.sqrt x :=
  le_trans (Chebyshev.theta_le_psi x) (psi_upper_boot_sqrt x hx)

/-- First non-recursive `(7, 10)` bootstrap pass on `Chebyshev.psi`
(`(1026 / 875) * A_cheb ≈ 1.080281`). -/
theorem psi_upper_boot1 (x : ℝ) (hx : 1 ≤ x) :
    Chebyshev.psi x ≤ (1026 / 875 : ℝ) * A_cheb * x + (1 / 2 : ℝ) * (Real.log x) ^ 3 + 8 := by
  suffices ∀ n : ℕ, ∀ y : ℝ, 1 ≤ y → ⌊y⌋₊ = n →
      Chebyshev.psi y ≤ (1026 / 875 : ℝ) * A_cheb * y + (1 / 2 : ℝ) * (Real.log y) ^ 3 + 8 by
    exact this ⌊x⌋₊ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy hfl
    by_cases hy210 : y < 210
    · have hp := psi_upper_plain y hy
      set L := Real.log y
      have hL_nn : 0 ≤ L := Real.log_nonneg hy
      -- (7/5) L^2 - (1/2) L^3 ≤ 2 for all L ≥ 0
      have hcub : (7 / 5 : ℝ) * L ^ 2 ≤ (1 / 2 : ℝ) * L ^ 3 + 2 := by
        have h : 0 ≤ (L - 2) ^ 2 * (5 * L + 5) := by positivity
        nlinarith
      have hAu := A_cheb_bounds.2
      nlinarith
    · push Not at hy210
      have h6_lt : ⌊y / 6⌋₊ < n := by
        rw [← hfl]
        have hfl_ge : 210 ≤ ⌊y⌋₊ := Nat.le_floor hy210
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, floor_div_nat_eq (by linarith) 6]
        omega
      have hih := ih ⌊y / 6⌋₊ h6_lt (y / 6) (by linarith) rfl
      have hlow7 := psi_lower_strong (y / 7) (by linarith)
      have hup10 := psi_upper_plain (y / 10) (by linarith)
      have hstep := psi_boot_step_le_S (x := y) (by linarith)
      have hS := S_upper (x := y) (by linarith)
      rw [Real.log_div (by linarith) (by norm_num)] at hih hlow7 hup10
      set L := Real.log y
      have hL_ge : (5.3 : ℝ) ≤ L := by
        have : Real.log 210 ≤ L := Real.log_le_log (by norm_num) hy210
        linarith [log_210_gt]
      set s := L - 5.3 with hs_def
      have hs : 0 ≤ s := by linarith
      have hL_eq : L = s + 5.3 := by linarith
      have h6l := log_six_bounds.1
      have h6u := log_six_bounds.2
      have h10l := log_ten_bounds.1
      have h10u := log_ten_bounds.2
      have h30l := log_thirty_bounds.1
      have h7l := log_seven_gt
      have herr : (1 / 2 : ℝ) * (L - Real.log 6) ^ 3 + (7 / 5 : ℝ) * (L - Real.log 10) ^ 2 +
          10 * L - 4 * Real.log 30 - 5 * Real.log 7 ≤ (1 / 2 : ℝ) * L ^ 3 := by
        have h6_sq : (Real.log 6) ^ 2 ≤ (1.79176 : ℝ) ^ 2 := by nlinarith
        have h6_cu : (1.791759 : ℝ) ^ 3 ≤ (Real.log 6) ^ 3 := by nlinarith
        have h10_sq : (Real.log 10) ^ 2 ≤ (2.302586 : ℝ) ^ 2 := by nlinarith
        have hq : (-3 * (1 / 2 : ℝ) * 1.791759 + 7 / 5 : ℝ) * L ^ 2 +
            (3 * (1 / 2 : ℝ) * 1.79176 ^ 2 - 2 * (7 / 5 : ℝ) * 2.302585 + 10) * L +
            (-(1 / 2 : ℝ) * 1.791759 ^ 3 + (7 / 5 : ℝ) * 2.302586 ^ 2 - 4 * 3.401197 - 5 * 1.935) ≤ 0 := by
          rw [hL_eq]; nlinarith [sq_nonneg s]
        nlinarith [sq_nonneg L]
      linarith

/-- Second non-recursive `(7, 10)` bootstrap pass on `Chebyshev.psi`
(`(25578 / 21875) * A_cheb ≈ 1.077248`, polylogarithmic error term). -/
theorem psi_upper_boot (x : ℝ) (hx : 1 ≤ x) :
    Chebyshev.psi x ≤ (25578 / 21875 : ℝ) * A_cheb * x + (1 / 10 : ℝ) * (Real.log x) ^ 4 + 16 := by
  suffices ∀ n : ℕ, ∀ y : ℝ, 1 ≤ y → ⌊y⌋₊ = n →
      Chebyshev.psi y ≤ (25578 / 21875 : ℝ) * A_cheb * y + (1 / 10 : ℝ) * (Real.log y) ^ 4 + 16 by
    exact this ⌊x⌋₊ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy hfl
    by_cases hy210 : y < 210
    · have hp := psi_upper_boot1 y hy
      set L := Real.log y
      have hL_nn : 0 ≤ L := Real.log_nonneg hy
      -- (1/2) L^3 - (1/10) L^4 ≤ 7 for all L ≥ 0
      have hquar : (1 / 2 : ℝ) * L ^ 3 ≤ (1 / 10 : ℝ) * L ^ 4 + 7 := by
        have h : 0 ≤ (L - 15 / 4) ^ 2 * (L ^ 2 + 5 / 2 * L + 75 / 16) + 1045 / 256 := by positivity
        nlinarith
      have hAu := A_cheb_bounds.2
      nlinarith
    · push Not at hy210
      have h6_lt : ⌊y / 6⌋₊ < n := by
        rw [← hfl]
        have hfl_ge : 210 ≤ ⌊y⌋₊ := Nat.le_floor hy210
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, floor_div_nat_eq (by linarith) 6]
        omega
      have hih := ih ⌊y / 6⌋₊ h6_lt (y / 6) (by linarith) rfl
      have hlow7 := psi_lower_strong (y / 7) (by linarith)
      have hup10 := psi_upper_boot1 (y / 10) (by linarith)
      have hstep := psi_boot_step_le_S (x := y) (by linarith)
      have hS := S_upper (x := y) (by linarith)
      rw [Real.log_div (by linarith) (by norm_num)] at hih hlow7 hup10
      set L := Real.log y
      have hL_ge : (5.3 : ℝ) ≤ L := by
        have : Real.log 210 ≤ L := Real.log_le_log (by norm_num) hy210
        linarith [log_210_gt]
      set s := L - 5.3 with hs_def
      have hs : 0 ≤ s := by linarith
      have hL_eq : L = s + 5.3 := by linarith
      have h6l := log_six_bounds.1
      have h6u := log_six_bounds.2
      have h10l := log_ten_bounds.1
      have h10u := log_ten_bounds.2
      have h30l := log_thirty_bounds.1
      have h7l := log_seven_gt
      have herr : (1 / 10 : ℝ) * (L - Real.log 6) ^ 4 + (1 / 2 : ℝ) * (L - Real.log 10) ^ 3 +
          10 * L + 8 - 4 * Real.log 30 - 5 * Real.log 7 ≤ (1 / 10 : ℝ) * L ^ 4 := by
        have h6_sq : (Real.log 6) ^ 2 ≤ (1.79176 : ℝ) ^ 2 := by nlinarith
        have h6_cu : (1.791759 : ℝ) ^ 3 ≤ (Real.log 6) ^ 3 := by nlinarith
        have h6_4 : (Real.log 6) ^ 4 ≤ (1.79176 : ℝ) ^ 4 := by nlinarith
        have h10_sq : (Real.log 10) ^ 2 ≤ (2.302586 : ℝ) ^ 2 := by nlinarith
        have h10_cu : (2.302585 : ℝ) ^ 3 ≤ (Real.log 10) ^ 3 := by nlinarith
        have hL_pos : 0 ≤ L := by linarith
        have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
        have hL3 : 0 ≤ L ^ 3 := by positivity
        have hcub : (-4 * (1 / 10 : ℝ) * 1.791759 + 1 / 2 : ℝ) * L ^ 3 +
            (6 * (1 / 10 : ℝ) * 1.79176 ^ 2 - 3 * (1 / 2 : ℝ) * 2.302585) * L ^ 2 +
            (-4 * (1 / 10 : ℝ) * 1.791759 ^ 3 + 3 * (1 / 2 : ℝ) * 2.302586 ^ 2 + 10) * L +
            ((1 / 10 : ℝ) * 1.79176 ^ 4 - (1 / 2 : ℝ) * 2.302585 ^ 3 + 8 - 4 * 3.401197 - 5 * 1.935) ≤ 0 := by
          rw [hL_eq]; nlinarith [sq_nonneg s, mul_nonneg hs (sq_nonneg s)]
        nlinarith
      linarith

/-- Second non-recursive `(7, 10)` bootstrap pass on `Chebyshev.theta`
(`(25578 / 21875) * A_cheb ≈ 1.077248`, polylogarithmic error term). -/
theorem theta_upper_boot (x : ℝ) (hx : 1 ≤ x) :
    Chebyshev.theta x ≤ (25578 / 21875 : ℝ) * A_cheb * x + (1 / 10 : ℝ) * (Real.log x) ^ 4 + 16 :=
  le_trans (Chebyshev.theta_le_psi x) (psi_upper_boot x hx)

/-- Clean linear upper bound `Chebyshev.psi x ≤ 1.078 * x` for all `x ≥ 10^7`. -/
theorem psi_upper_1078 (x : ℝ) (hx : (10 ^ 7 : ℝ) ≤ x) :
    Chebyshev.psi x ≤ (1.078 : ℝ) * x := by
  have hx1 : 1 ≤ x := by linarith
  have hboot := psi_upper_boot x hx1
  have hC2 : (25578 / 21875 : ℝ) * A_cheb ≤ 1.07726 := by linarith [A_cheb_bounds.2]
  -- Bound (log x)^4 ≤ (16.5 / 10^(7/4))^4 * ... even simpler: use y = x^(1/8) ≥ 7.498,
  -- log x = 8 log y ≤ 8 (y / 8 + log 8 - 1) ≤ y + 8.64, and for y ≥ 7.49, (y + 8.64)^4 ≤ 0.0073 * y^8!
  set y : ℝ := x ^ ((1 : ℝ) / 8)
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx_pos _
  have hy8 : y ^ 8 = x := by
    rw [← Real.rpow_natCast y 8, ← Real.rpow_mul hx_pos.le]; norm_num
  have hy_ge : (7.49 : ℝ) ≤ y := by
    by_contra hlt
    push Not at hlt
    have : y ^ 8 < (7.49 : ℝ) ^ 8 := pow_lt_pow_left₀ hlt hy_pos.le (by norm_num)
    have hnum : (7.49 : ℝ) ^ 8 < 10 ^ 7 := by norm_num
    linarith
  have hlogx : Real.log x = 8 * Real.log y := by
    conv_lhs => rw [← hy8]
    rw [Real.log_pow]; push_cast; ring
  have hlogy : Real.log y ≤ y / 8 + 3 * Real.log 2 - 1 := by
    have h := Real.log_le_sub_one_of_pos (x := y / 8) (by positivity)
    rw [Real.log_div hy_pos.ne' (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h
    push_cast at h; linarith
  have hlogx_ub : Real.log x ≤ y + 8.64 := by
    linarith [Real.log_two_lt_d9]
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h4 : (Real.log x) ^ 4 ≤ (y + 8.64) ^ 4 := by
    have h2 : (Real.log x) ^ 2 ≤ (y + 8.64) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.log x), sq_nonneg (y + 8.64)]
  -- Show (1/10) (y + 8.64)^4 + 16 ≤ 0.00074 * y^8 for y ≥ 7.49.
  have hpoly : (1 / 10 : ℝ) * (y + 8.64) ^ 4 + 16 ≤ (0.00074 : ℝ) * y ^ 8 := by
    have h1 : y + 8.64 ≤ (2.16 : ℝ) * y := by linarith
    have h2 : (y + 8.64) ^ 4 ≤ ((2.16 : ℝ) * y) ^ 4 := by
      have ha : (y + 8.64) ^ 2 ≤ ((2.16 : ℝ) * y) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (y + 8.64), sq_nonneg ((2.16 : ℝ) * y)]
    have hy4 : (3140 : ℝ) ≤ y ^ 4 := by
      have hy2 : (7.49 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
      nlinarith
    have hbound : ((2.16 : ℝ) * y) ^ 4 = (21.76782336 : ℝ) * y ^ 4 := by ring
    have hy8_eq : y ^ 8 = y ^ 4 * y ^ 4 := by ring
    nlinarith
  nlinarith

/-- Clean linear upper bound `Chebyshev.theta x ≤ 1.078 * x` for all `x ≥ 10^7`. -/
theorem theta_upper_1078 (x : ℝ) (hx : (10 ^ 7 : ℝ) ≤ x) :
    Chebyshev.theta x ≤ (1.078 : ℝ) * x :=
  le_trans (Chebyshev.theta_le_psi x) (psi_upper_1078 x hx)

/-! ### Section 5: Discrete Abel Summation Lemmas -/

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]; ring

private lemma sum_Ico_succ_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]; ring

private lemma mono_Ico_le {a b : ℕ} {f : ℕ → ℝ} (hab : a ≤ b)
    (hf : ∀ n ∈ Finset.Ico a b, f n ≤ f (n + 1)) : f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have ih' := ih (fun n hn => hf n (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hn).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hn).2⟩))
    exact le_trans ih' (hf k (Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_self k⟩))

private lemma theta_nat_sub_prev (n : ℕ) (hn : 1 ≤ n) :
    Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ) =
      if n.Prime then Real.log (n : ℝ) else 0 := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hIoc : Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n - 1)) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hIoc, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (by simp)]; ring
  · ring

/-- Discrete summation by parts against `Chebyshev.theta` on `(a, b]`. -/
theorem sum_primes_mul_log_Ioc_eq {a b : ℕ} (hab : a ≤ b) (w : ℕ → ℝ) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, w p * Real.log (p : ℝ) =
      Chebyshev.theta (b : ℝ) * w b - Chebyshev.theta (a : ℝ) * w a +
        ∑ n ∈ Finset.Ico a b, Chebyshev.theta (n : ℝ) * (w n - w (n + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hstep := theta_nat_sub_prev (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    rw [hIoc, Finset.filter_insert, hIco, Finset.sum_insert (by simp)]
    split_ifs with hp
    · rw [Finset.sum_insert (by simp), ih]
      rw [ite_eq_left hp] at hstep
      push_cast at hstep ⊢
      have hmul : (Chebyshev.theta ((k : ℝ) + 1) - Chebyshev.theta (k : ℝ)) * w (k + 1) =
          Real.log ((k : ℝ) + 1) * w (k + 1) := by rw [hstep]
      linarith
    · rw [ih]
      rw [ite_eq_right hp] at hstep
      push_cast at hstep ⊢
      have hzero : (Chebyshev.theta ((k : ℝ) + 1) - Chebyshev.theta (k : ℝ)) * w (k + 1) = 0 := by
        rw [hstep, zero_mul]
      linarith

/-- Discrete Abel summation upper bound on `∑_{y < p ≤ X} 1 / p`. -/
theorem sum_inv_primes_Ioc_le {y X : ℕ} {c_hi c_lo : ℝ}
    (hy : 3 ≤ y) (hX : y ≤ X) (hc : 0 ≤ c_hi)
    (h_hi : ∀ n ∈ Finset.Icc y X, Chebyshev.theta (n : ℝ) ≤ c_hi * (n : ℝ))
    (h_lo : c_lo * (y : ℝ) ≤ Chebyshev.theta (y : ℝ)) :
    ∑ p ∈ (Finset.Ioc y X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      c_hi * Real.log (Real.log (X : ℝ) / Real.log (y : ℝ)) + (c_hi - c_lo) / Real.log (y : ℝ) := by
  let w : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
  have hsum_eq : ∑ p ∈ (Finset.Ioc y X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ p ∈ (Finset.Ioc y X).filter Nat.Prime, w p * Real.log (p : ℝ) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp_gt1).ne'
    simp only [w]
    field_simp
  rw [hsum_eq, sum_primes_mul_log_Ioc_eq hX w]
  have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hwy_nn : 0 ≤ w y := by simp only [w]; positivity
  have hwX_nn : 0 ≤ w X := by simp only [w]; positivity
  have h_hiX : Chebyshev.theta (X : ℝ) * w X ≤ c_hi / Real.log (X : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (h_hi X (Finset.mem_Icc.mpr ⟨hX, le_rfl⟩)) hwX_nn
    have heq : c_hi * (X : ℝ) * w X = c_hi / Real.log (X : ℝ) := by
      simp only [w]; field_simp
    linarith
  have h_loy : c_lo / Real.log (y : ℝ) ≤ Chebyshev.theta (y : ℝ) * w y := by
    have h := mul_le_mul_of_nonneg_right h_lo hwy_nn
    have heq : c_lo * (y : ℝ) * w y = c_lo / Real.log (y : ℝ) := by
      simp only [w]; field_simp
    linarith
  have h_mid : ∑ n ∈ Finset.Ico y X, Chebyshev.theta (n : ℝ) * (w n - w (n + 1)) ≤
      c_hi * (1 / Real.log (y : ℝ) - 1 / Real.log (X : ℝ) +
        Real.log (Real.log (X : ℝ) / Real.log (y : ℝ))) := by
    have hstep1 : ∑ n ∈ Finset.Ico y X, Chebyshev.theta (n : ℝ) * (w n - w (n + 1)) ≤
        ∑ n ∈ Finset.Ico y X, c_hi * ((n : ℝ) * (w n - w (n + 1))) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
      have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
      have hmono : (n : ℝ) * Real.log (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
        have h1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        have h2 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) h1
        nlinarith
      have hdiff_nn : 0 ≤ w n - w (n + 1) := by
        simp only [w]
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hmono)
      have h := mul_le_mul_of_nonneg_right (h_hi n (Finset.mem_Icc.mpr ⟨hn.1, by omega⟩)) hdiff_nn
      linarith
    have hstep2 : ∑ n ∈ Finset.Ico y X, ((n : ℝ) * (w n - w (n + 1))) ≤
        1 / Real.log (y : ℝ) - 1 / Real.log (X : ℝ) +
          Real.log (Real.log (X : ℝ) / Real.log (y : ℝ)) := by
      have hterm : ∀ n ∈ Finset.Ico y X,
          (n : ℝ) * (w n - w (n + 1)) ≤
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) +
            (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
        have halg : (n : ℝ) * (w n - w (n + 1)) =
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) +
            1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
          simp only [w]
          push_cast
          field_simp
          ring
        rw [halg]
        -- Show 1 / ((n+1) log(n+1)) ≤ log(log(n+1)) - log(log n) using log_le_sub_one_of_pos twice.
        have h1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (x := (n : ℝ) / ((n + 1 : ℕ) : ℝ)) (by positivity)
          rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at h
          have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp; ring
          linarith
        have h2 : (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) ≤
            Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
          have h := Real.log_le_sub_one_of_pos
            (x := Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) (by positivity)
          rw [Real.log_div hln_pos.ne' hln1_pos.ne'] at h
          have hsub : Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) - 1 =
              -((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ)) := by
            field_simp; ring
          linarith
        have h3 : 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤
            (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) := by
          rw [show 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) =
            (1 / ((n + 1 : ℕ) : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) by ring]
          exact div_le_div_of_nonneg_right h1 hln1_pos.le
        linarith
      calc ∑ n ∈ Finset.Ico y X, (n : ℝ) * (w n - w (n + 1))
          ≤ ∑ n ∈ Finset.Ico y X,
              ((1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) +
               (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) :=
            Finset.sum_le_sum hterm
        _ = (∑ n ∈ Finset.Ico y X, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) +
            (∑ n ∈ Finset.Ico y X,
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) :=
            Finset.sum_add_distrib
        _ = (1 / Real.log (y : ℝ) - 1 / Real.log (X : ℝ)) +
            (Real.log (Real.log (X : ℝ)) - Real.log (Real.log (y : ℝ))) := by
            rw [sum_Ico_sub_succ (fun n => 1 / Real.log (n : ℝ)) hX,
                sum_Ico_succ_sub (fun n => Real.log (Real.log (n : ℝ))) hX]
        _ = 1 / Real.log (y : ℝ) - 1 / Real.log (X : ℝ) +
            Real.log (Real.log (X : ℝ) / Real.log (y : ℝ)) := by
            rw [Real.log_div hlX_pos.ne' hly_pos.ne']
    rw [← Finset.mul_sum] at hstep1
    exact le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 hc)
  have hring : c_hi / Real.log (X : ℝ) - c_lo / Real.log (y : ℝ) +
      c_hi * (1 / Real.log (y : ℝ) - 1 / Real.log (X : ℝ) +
        Real.log (Real.log (X : ℝ) / Real.log (y : ℝ))) =
      c_hi * Real.log (Real.log (X : ℝ) / Real.log (y : ℝ)) + (c_hi - c_lo) / Real.log (y : ℝ) := by
    ring
  linarith

/-- Discrete Abel summation upper bound on the prime count in `(y, X]`. -/
theorem prime_count_Ioc_le {y X : ℕ} {c_hi c_lo : ℝ}
    (hy : 3 ≤ y) (hX : y ≤ X) (hc : 0 ≤ c_hi)
    (h_hi : ∀ n ∈ Finset.Icc y X, Chebyshev.theta (n : ℝ) ≤ c_hi * (n : ℝ))
    (h_lo : c_lo * (y : ℝ) ≤ Chebyshev.theta (y : ℝ)) :
    (((Finset.Ioc y X).filter Nat.Prime).card : ℝ) ≤
      c_hi * (X : ℝ) / Real.log (X : ℝ) - c_lo * (y : ℝ) / Real.log (y : ℝ) +
        c_hi * ((X : ℝ) - (y : ℝ)) / (Real.log (y : ℝ)) ^ 2 := by
  let w : ℕ → ℝ := fun n => 1 / Real.log (n : ℝ)
  have hcard_eq : (((Finset.Ioc y X).filter Nat.Prime).card : ℝ) =
      ∑ p ∈ (Finset.Ioc y X).filter Nat.Prime, w p * Real.log (p : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hlp : Real.log (p : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < p))).ne'
    simp only [w, Nat.cast_one]
    field_simp
  rw [hcard_eq, sum_primes_mul_log_Ioc_eq hX w]
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have h_hiX : Chebyshev.theta (X : ℝ) * w X ≤ c_hi * (X : ℝ) / Real.log (X : ℝ) := by
    simp only [w]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (h_hi X (Finset.mem_Icc.mpr ⟨hX, le_rfl⟩)) hlX_pos.le
  have h_loy : c_lo * (y : ℝ) / Real.log (y : ℝ) ≤ Chebyshev.theta (y : ℝ) * w y := by
    simp only [w]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right h_lo hly_pos.le
  have h_mid : ∑ n ∈ Finset.Ico y X, Chebyshev.theta (n : ℝ) * (w n - w (n + 1)) ≤
      c_hi * ((X : ℝ) - (y : ℝ)) / (Real.log (y : ℝ)) ^ 2 := by
    have hterm : ∀ n ∈ Finset.Ico y X,
        Chebyshev.theta (n : ℝ) * (w n - w (n + 1)) ≤ c_hi / (Real.log (y : ℝ)) ^ 2 := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
      have hln_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
      have hly_le : Real.log (y : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hn.1)
      have hdiff_nn : 0 ≤ w n - w (n + 1) := by
        simp only [w]
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hln_pos hln_le)
      have h1 : Chebyshev.theta (n : ℝ) * (w n - w (n + 1)) ≤
          c_hi * (n : ℝ) * (w n - w (n + 1)) :=
        mul_le_mul_of_nonneg_right (h_hi n (Finset.mem_Icc.mpr ⟨hn.1, by omega⟩)) hdiff_nn
      have hlog_step : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (x := ((n + 1 : ℕ) : ℝ) / (n : ℝ)) (by positivity)
        rw [Real.log_div (by positivity) hn_pos.ne'] at h
        have hmul := mul_le_mul_of_nonneg_left h hn_pos.le
        have hsimpl : (n : ℝ) * (((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1) = 1 := by
          push_cast; field_simp; ring
        linarith
      have h2 : (n : ℝ) * (w n - w (n + 1)) ≤ 1 / (Real.log (y : ℝ)) ^ 2 := by
        have heq : (n : ℝ) * (w n - w (n + 1)) =
            ((n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))) /
              (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
          simp only [w]; field_simp
        rw [heq]
        have hden : (Real.log (y : ℝ)) ^ 2 ≤ Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
          nlinarith
        calc ((n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))) /
              (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
            ≤ 1 / (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right hlog_step (by positivity)
          _ ≤ 1 / (Real.log (y : ℝ)) ^ 2 :=
              one_div_le_one_div_of_le (by positivity) hden
      calc Chebyshev.theta (n : ℝ) * (w n - w (n + 1))
          ≤ c_hi * ((n : ℝ) * (w n - w (n + 1))) := by linarith
        _ ≤ c_hi * (1 / (Real.log (y : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left h2 hc
        _ = c_hi / (Real.log (y : ℝ)) ^ 2 := by ring
    calc ∑ n ∈ Finset.Ico y X, Chebyshev.theta (n : ℝ) * (w n - w (n + 1))
        ≤ ∑ _n ∈ Finset.Ico y X, c_hi / (Real.log (y : ℝ)) ^ 2 := Finset.sum_le_sum hterm
      _ = ((X - y : ℕ) : ℝ) * (c_hi / (Real.log (y : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ = c_hi * ((X : ℝ) - (y : ℝ)) / (Real.log (y : ℝ)) ^ 2 := by
          rw [Nat.cast_sub hX]; ring
  linarith

/-- Lower bound on the prime count in `(a, b]` from `Chebyshev.theta b - Chebyshev.theta a`. -/
theorem prime_count_Ioc_ge {a b : ℕ} (ha : 30 ≤ a) (hab : a ≤ b) :
    (Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ)) / Real.log (b : ℝ) ≤
      (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  rw [div_le_iff₀ hlb_pos]
  have hsub : Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) =
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) := by
    have h := sum_primes_mul_log_Ioc_eq hab (fun _ => (1 : ℝ))
    simp at h
    linarith
  rw [hsub]
  calc ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ)
      ≤ ∑ _p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (b : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_filter, Finset.mem_Ioc] at hp
        exact Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hp.1.2)
    _ = (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) * Real.log (b : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Discrete Abel summation upper bound for any nonnegative nondecreasing weight `f` on `[a, b]`. -/
theorem sum_primes_mul_log_Ioc_le {a b : ℕ} {c_hi c_lo : ℝ} {f : ℕ → ℝ}
    (hab : a ≤ b)
    (hf_nonneg : 0 ≤ f a)
    (hf_mono : ∀ n ∈ Finset.Ico a b, f n ≤ f (n + 1))
    (h_hi : Chebyshev.theta (b : ℝ) ≤ c_hi * (b : ℝ))
    (h_lo : ∀ n ∈ Finset.Icc a b, c_lo * (n : ℝ) ≤ Chebyshev.theta (n : ℝ)) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, f p * Real.log (p : ℝ) ≤
      c_hi * (b : ℝ) * f b - c_lo * (a : ℝ) * f a -
        c_lo * ∑ n ∈ Finset.Ico a b, (n : ℝ) * (f (n + 1) - f n) := by
  rw [sum_primes_mul_log_Ioc_eq hab f]
  have hfb_nn : 0 ≤ f b := le_trans hf_nonneg (mono_Ico_le hab hf_mono)
  have h1 : Chebyshev.theta (b : ℝ) * f b ≤ c_hi * (b : ℝ) * f b :=
    mul_le_mul_of_nonneg_right h_hi hfb_nn
  have h2 : c_lo * (a : ℝ) * f a ≤ Chebyshev.theta (a : ℝ) * f a :=
    mul_le_mul_of_nonneg_right (h_lo a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)) hf_nonneg
  have h3 : ∑ n ∈ Finset.Ico a b, Chebyshev.theta (n : ℝ) * (f n - f (n + 1)) ≤
      -(c_lo * ∑ n ∈ Finset.Ico a b, (n : ℝ) * (f (n + 1) - f n)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hdiff : 0 ≤ f (n + 1) - f n := sub_nonneg.mpr (hf_mono n (Finset.mem_Ico.mpr hn))
    have hlo_n := h_lo n (Finset.mem_Icc.mpr ⟨hn.1, by omega⟩)
    have hmul := mul_le_mul_of_nonneg_right hlo_n hdiff
    linarith
  linarith

end Erdos308Ws53Chebyshev30
