/-
Copyright 2025 The Formal Conjectures Authors.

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
public import Arxiv2501.Defs
public import Arxiv2501.Reduction
public import Arxiv2501.LargeNum
public import Arxiv2501.SmallNumB

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Arxiv.«2501.03234».Bridge

private lemma eps_red_eq_large (p n v : ℕ) :
    Reduction.eps p n v = LargeNum.eps p n v := by
  unfold Reduction.eps LargeNum.eps
  have hc : Reduction.c_n p n = LargeNum.c_n p n := rfl
  rw [hc]
  by_cases hn : n = 1
  · subst hn; simp [Nat.mod_one]
  · rw [ite_eq_right hn]
    have hev : Even ((v * LargeNum.c_n p n) % n) ↔ (v * LargeNum.c_n p n) % n % 2 = 0 :=
      Nat.even_iff
    by_cases h : (v * LargeNum.c_n p n) % n % 2 = 0
    · rw [ite_eq_left h, ite_eq_left (hev.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun he => h (hev.mp he))]

private lemma eps_large_eq_small (p n v : ℕ) :
    LargeNum.eps p n v = SmallNum.eps p n v := by
  unfold LargeNum.eps SmallNum.eps
  have hc : LargeNum.c_n p n = SmallNum.c_n p n := rfl
  rw [hc]
  by_cases hn : n = 1
  · subst hn; simp [Nat.mod_one]
  · rw [ite_eq_right hn]
    have hev : Even ((v * SmallNum.c_n p n) % n) ↔ (v * SmallNum.c_n p n) % n % 2 = 0 :=
      Nat.even_iff
    by_cases h : (v * SmallNum.c_n p n) % n % 2 = 0
    · rw [ite_eq_left (hev.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun he => h (hev.mp he)), ite_eq_right h]

private lemma rpsi0_red_eq_large (y : ℝ) :
    Reduction.rpsi0 y = LargeNum.rpsi0 y := by
  unfold Reduction.rpsi0 LargeNum.rpsi0 LargeNum.theta
  rw [neg_div]
  congr 1
  rw [← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
  congr 1
  ext k
  simp [Equiv.pnatEquivNat, Nat.succPNat]

private lemma phi_mid_red_eq_large (p Z : ℕ) :
    Reduction.Phi_mid p Z = LargeNum.Phi_mid p Z := by
  unfold Reduction.Phi_mid LargeNum.Phi_mid
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [eps_red_eq_large, rpsi0_red_eq_large]

private lemma t_small_large_eq_small (p Z B : ℕ) :
    LargeNum.T_small p Z B = SmallNum.T_small p Z B := by
  unfold LargeNum.T_small SmallNum.T_small
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [eps_large_eq_small]

theorem conjecture_4_4_proof (n : ℕ) :
    ∀ᶠ (k : ℕ) in Filter.atTop, k.Prime → Odd k → n * k < Arxiv.«2501.03234».S k := by
  rw [Filter.eventually_atTop]
  refine ⟨max (⌈Real.exp (Real.exp 250)⌉₊ + 1) (⌈Real.exp (20 * ((n : ℝ) + 1))⌉₊ + 1), ?_⟩
  intro p hp_ge hp hp_odd
  have hp2 : 2 < p := by
    rcases hp_odd with ⟨m, hm⟩
    have := hp.two_le
    omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge_e250 : Real.exp (Real.exp 250) ≤ (p : ℝ) := by
    have h1 : ⌈Real.exp (Real.exp 250)⌉₊ ≤ p :=
      le_trans (Nat.le_succ _) ((le_max_left _ _).trans hp_ge)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hlogp_ge_e250 : Real.exp 250 ≤ Real.log (p : ℝ) := by
    calc Real.exp 250 = Real.log (Real.exp (Real.exp 250)) := (Real.log_exp _).symm
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos _) hp_ge_e250
  have hℓ : 250 ≤ Real.log (Real.log (p : ℝ)) := by
    calc (250 : ℝ) = Real.log (Real.exp 250) := (Real.log_exp 250).symm
      _ ≤ Real.log (Real.log (p : ℝ)) := Real.log_le_log (Real.exp_pos _) hlogp_ge_e250
  have hp_ge_en : Real.exp (20 * ((n : ℝ) + 1)) ≤ (p : ℝ) := by
    have h1 : ⌈Real.exp (20 * ((n : ℝ) + 1))⌉₊ ≤ p :=
      le_trans (Nat.le_succ _) ((le_max_right _ _).trans hp_ge)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hlogp_ge_n : 20 * ((n : ℝ) + 1) ≤ Real.log (p : ℝ) := by
    calc 20 * ((n : ℝ) + 1) = Real.log (Real.exp (20 * ((n : ℝ) + 1))) := (Real.log_exp _).symm
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos _) hp_ge_en
  set x := Real.log (p : ℝ)
  set ℓ := Real.log x
  set kB := ⌈32 * ℓ ^ 2 / Real.log 2⌉₊
  set B := 2 ^ kB
  set Z := B ^ 2
  have hℓ_pos : 0 < ℓ := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 250) hlogp_ge_e250
  have hx_eq : x = Real.exp ℓ := (Real.exp_log hx_pos).symm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hkB_pos : 1 ≤ kB := by
    have : (0 : ℝ) < 32 * ℓ ^ 2 / Real.log 2 := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
  have hB_ge2 : 2 ≤ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ kB := Nat.pow_le_pow_right (by norm_num) hkB_pos
  have hZ3 : 3 ≤ Z := by
    have : 4 ≤ B ^ 2 := by nlinarith
    omega
  have hZ_pos : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have hlogZ_le : Real.log (Z : ℝ) ≤ 64 * ℓ ^ 2 + 2 := by
    have hZ_cast : (Z : ℝ) = ((2 : ℝ) ^ kB) ^ 2 := by push_cast [Z, B]; rfl
    rw [hZ_cast, Real.log_pow, Real.log_pow]
    have hceil_lt : (kB : ℝ) < 32 * ℓ ^ 2 / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hmul : (kB : ℝ) * Real.log 2 < 32 * ℓ ^ 2 + Real.log 2 := by
      have h1 := mul_lt_mul_of_pos_right hceil_lt hlog2_pos
      rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at h1
      exact h1
    push_cast
    linarith
  have hlogZ_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z))
  have hlogZ1_sq : (Real.log (Z : ℝ) + 1) ^ 2 ≤ 4225 * ℓ ^ 4 := by
    have h1 : Real.log (Z : ℝ) + 1 ≤ 65 * ℓ ^ 2 := by nlinarith
    have h2 : (Real.log (Z : ℝ) + 1) ^ 2 ≤ (65 * ℓ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    nlinarith
  have hx_ge_pow10 : ℓ ^ 10 / (Nat.factorial 10 : ℝ) ≤ x := by
    rw [hx_eq]
    have hsum := Real.sum_le_exp_of_nonneg hℓ_pos.le 11
    have hmem : 10 ∈ Finset.range 11 := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (fun m _ => by positivity) hmem).trans hsum
  have herr_le : 100 * (Real.log (Z : ℝ) + 1) ^ 2 + 130 ≤ 0.066 * x := by
    have hfac : (Nat.factorial 10 : ℝ) = 3628800 := by norm_num [Nat.factorial]
    rw [hfac] at hx_ge_pow10
    have hℓ4_pos : 0 < ℓ ^ 4 := by positivity
    have hℓ6_ge : (250 : ℝ) ^ 6 ≤ ℓ ^ 6 := pow_le_pow_left₀ (by norm_num) hℓ 6
    have hℓ10 : ℓ ^ 10 = ℓ ^ 6 * ℓ ^ 4 := by ring
    rw [hℓ10] at hx_ge_pow10
    have hx_ge_ℓ4 : 60000000 * ℓ ^ 4 ≤ x := by
      have hnum : (60000000 : ℝ) * 3628800 ≤ (250 : ℝ) ^ 6 := by norm_num
      have h1 : 60000000 * ℓ ^ 4 ≤ (250 : ℝ) ^ 6 / 3628800 * ℓ ^ 4 := by nlinarith
      have h2 : (250 : ℝ) ^ 6 / 3628800 * ℓ ^ 4 ≤ ℓ ^ 6 * ℓ ^ 4 / 3628800 := by
        have : (250 : ℝ) ^ 6 / 3628800 * ℓ ^ 4 = ((250 : ℝ) ^ 6 * ℓ ^ 4) / 3628800 := by ring
        rw [this]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hℓ6_ge hℓ4_pos.le) (by norm_num)
      linarith
    have hℓ4_ge : (1 : ℝ) ≤ ℓ ^ 4 := by nlinarith
    nlinarith
  have hZp : Z < p := by
    have hlogZ_lt : Real.log (Z : ℝ) < Real.log (p : ℝ) := by
      have hsq : Real.log (Z : ℝ) ≤ (Real.log (Z : ℝ) + 1) ^ 2 := by nlinarith
      linarith
    have hZ_lt_R : (Z : ℝ) < (p : ℝ) := by
      rw [← Real.exp_log hZ_pos, ← Real.exp_log hp_pos]
      exact Real.exp_lt_exp.mpr hlogZ_lt
    exact_mod_cast hZ_lt_R
  have hcot := Reduction.cotangent_to_harmonic_lower_bound p hp hp_odd
  have hdig := Reduction.digamma_decomposition p Z hp hp_odd hZ3 hZp
  have hmid := LargeNum.phi_mid_sub_T_small_bound p hp hℓ
  have hsmall := SmallNum.T_small_bound hp hp2 hℓ
  dsimp only at hmid hsmall
  have hhead_lo : -(100 * (Real.log (Z : ℝ) + 1) ^ 2) ≤ Reduction.Phi_head p Z :=
    (abs_le.mp hdig.2).1
  have hmid_lo : LargeNum.T_small p Z B - 10 ≤ Reduction.Phi_mid p Z := by
    rw [phi_mid_red_eq_large]
    linarith [(abs_le.mp hmid).1]
  have hsmall_lo : -(0.20 * x) ≤ LargeNum.T_small p Z B := by
    rw [t_small_large_eq_small]
    exact (abs_le.mp hsmall).1
  have hpi_lo : (0.616 : ℝ) ≤ Real.pi ^ 2 / 16 := by
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    nlinarith only [hpi]
  have hpi_hi : Real.pi ^ 2 / 8 ≤ 2 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 < Real.pi := Real.pi_pos
    nlinarith only [hpi, hpi0]
  have hpi_pos : 0 < Real.pi ^ 2 / 8 := by positivity
  have hS_lb : 0.10 * x ≤ (Real.pi ^ 2 / 8) * (Arxiv.«2501.03234».S p : ℝ) / p := by
    have h1 : (Real.pi ^ 2 / 16 - 0.45) * x - 100 * (Real.log (Z : ℝ) + 1) ^ 2 - 130 ≤
        (Real.pi ^ 2 / 8) * (Arxiv.«2501.03234».S p : ℝ) / p := by
      linarith only [hcot, hdig.1, hhead_lo, hmid_lo, hsmall_lo]
    have h2 : 0.166 * x ≤ (Real.pi ^ 2 / 16 - 0.45) * x := by nlinarith only [hpi_lo, hx_pos]
    linarith only [h1, h2, herr_le]
  have hS_div : 0.05 * x ≤ (Arxiv.«2501.03234».S p : ℝ) / p := by
    have h1 : (Real.pi ^ 2 / 8) * (Arxiv.«2501.03234».S p : ℝ) / p =
        (Real.pi ^ 2 / 8) * ((Arxiv.«2501.03234».S p : ℝ) / p) := by ring
    rw [h1] at hS_lb
    have hprod_nn : 0 ≤ (Real.pi ^ 2 / 8) * ((Arxiv.«2501.03234».S p : ℝ) / p) := by
      linarith only [hS_lb, hx_pos]
    have hS_nn : 0 ≤ (Arxiv.«2501.03234».S p : ℝ) / p :=
      nonneg_of_mul_nonneg_right hprod_nn hpi_pos
    nlinarith only [hS_lb, hpi_hi, hS_nn]
  have hS_gt_R : (n : ℝ) * (p : ℝ) < (Arxiv.«2501.03234».S p : ℝ) := by
    have h1 : (n : ℝ) + 1 ≤ (Arxiv.«2501.03234».S p : ℝ) / p := by
      linarith only [hS_div, hlogp_ge_n]
    have h2 : (n : ℝ) < (Arxiv.«2501.03234».S p : ℝ) / p := by linarith only [h1]
    exact (lt_div_iff₀ hp_pos).mp h2
  have hS_gt_Z : ((n : ℤ) * (p : ℤ) : ℝ) < (Arxiv.«2501.03234».S p : ℝ) := by
    simpa using hS_gt_R
  exact_mod_cast hS_gt_Z

end Arxiv.«2501.03234».Bridge
