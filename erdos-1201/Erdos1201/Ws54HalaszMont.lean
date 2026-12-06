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

public import Erdos1201.Defs
public import Erdos1201.Ws54ExpSums
public import Erdos1201.Ws54MVT

/-!
# WS54 Halász–Montgomery Duality Inequalities for Dirichlet Polynomials
-/

@[expose] public section

open Finset

namespace Erdos1201.Ws54

/-
## Section 1: Polynomial-range trapezoidal Dirichlet kernel bound (`trap_dirichlet_bound_poly`)
-/

private lemma sum_Icc_trapWeight_split {N : ℕ} (hN : 8 ≤ N) (t : ℝ) :
    ∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n =
      (∑ n ∈ Finset.Ioc (N / 2) (N - 1), (trapWeight N (n : ℝ) : ℂ) * nit t n) +
      ((trapWeight N (N : ℝ) : ℂ) * nit t N) +
      (∑ n ∈ Finset.Ioc N (2 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n) +
      (∑ n ∈ Finset.Ioc (2 * N) (2 * N + N / 2), (trapWeight N (n : ℝ) : ℂ) * nit t n) := by
  let f : ℕ → ℂ := fun n ↦ (trapWeight N (n : ℝ) : ℂ) * nit t n
  have h1 : Finset.Icc 1 (3 * N) =
      Finset.Icc 1 (N / 2) ∪
      (Finset.Ioc (N / 2) (N - 1) ∪
      ({N} ∪
      (Finset.Ioc N (2 * N) ∪
      (Finset.Ioc (2 * N) (2 * N + N / 2) ∪
      Finset.Ioc (2 * N + N / 2) (3 * N))))) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hd1 : Disjoint (Finset.Icc 1 (N / 2))
      (Finset.Ioc (N / 2) (N - 1) ∪ ({N} ∪ (Finset.Ioc N (2 * N) ∪
        (Finset.Ioc (2 * N) (2 * N + N / 2) ∪ Finset.Ioc (2 * N + N / 2) (3 * N))))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union, Finset.mem_singleton] at hn1 hn2
    omega
  have hd2 : Disjoint (Finset.Ioc (N / 2) (N - 1))
      ({N} ∪ (Finset.Ioc N (2 * N) ∪
        (Finset.Ioc (2 * N) (2 * N + N / 2) ∪ Finset.Ioc (2 * N + N / 2) (3 * N)))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_singleton] at hn1 hn2
    omega
  have hd3 : Disjoint ({N} : Finset ℕ)
      (Finset.Ioc N (2 * N) ∪
        (Finset.Ioc (2 * N) (2 * N + N / 2) ∪ Finset.Ioc (2 * N + N / 2) (3 * N))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_singleton] at hn1 hn2
    omega
  have hd4 : Disjoint (Finset.Ioc N (2 * N))
      (Finset.Ioc (2 * N) (2 * N + N / 2) ∪ Finset.Ioc (2 * N + N / 2) (3 * N)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Ioc, Finset.mem_union] at hn1 hn2
    omega
  have hd5 : Disjoint (Finset.Ioc (2 * N) (2 * N + N / 2))
      (Finset.Ioc (2 * N + N / 2) (3 * N)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Ioc] at hn1 hn2
    omega
  have hzero_left : ∑ n ∈ Finset.Icc 1 (N / 2), f n = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    simp only [f]
    rw [trapWeight_eq_zero_of_le (by exact_mod_cast (Finset.mem_Icc.mp hn).2)]
    simp
  have hzero_right : ∑ n ∈ Finset.Ioc (2 * N + N / 2) (3 * N), f n = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    simp only [f]
    rw [trapWeight_eq_zero_of_ge_right (by omega)
      (by exact_mod_cast le_of_lt (Finset.mem_Ioc.mp hn).1)]
    simp
  change ∑ n ∈ Finset.Icc 1 (3 * N), f n = _
  rw [h1, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3,
    Finset.sum_union hd4, Finset.sum_union hd5, hzero_left, hzero_right,
    Finset.sum_singleton, zero_add, add_zero]
  ring

private lemma trapWeight_mul_nat_mono_left {N : ℕ} (hN : 8 ≤ N) :
    ∀ m n : ℕ, N / 2 < m → m ≤ n → n ≤ N - 1 →
      (m : ℝ) * trapWeight N (m : ℝ) ≤ (n : ℝ) * trapWeight N (n : ℝ) := by
  intro m n hm hmn hn
  have htm : trapWeight N (m : ℝ) = ((m : ℝ) - ((N / 2 : ℕ) : ℝ)) / ((N - N / 2 : ℕ) : ℝ) := by
    unfold trapWeight
    rw [ite_eq_right (by exact_mod_cast (by omega : ¬ m ≤ N / 2)),
      ite_eq_left (by exact_mod_cast (by omega : m < N))]
  have htn : trapWeight N (n : ℝ) = ((n : ℝ) - ((N / 2 : ℕ) : ℝ)) / ((N - N / 2 : ℕ) : ℝ) := by
    unfold trapWeight
    rw [ite_eq_right (by exact_mod_cast (by omega : ¬ n ≤ N / 2)),
      ite_eq_left (by exact_mod_cast (by omega : n < N))]
  rw [htm, htn]
  have hden : (0 : ℝ) < ((N - N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - N / 2)
  have hmnR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hm_ge : ((N / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : N / 2 ≤ m)
  apply mul_le_mul hmnR
  · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
  · exact div_nonneg (by linarith) (le_of_lt hden)
  · positivity

private lemma trapWeight_mul_nat_mono_mid {N : ℕ} (hN : 8 ≤ N) :
    ∀ m n : ℕ, N < m → m ≤ n → n ≤ 2 * N →
      (m : ℝ) * trapWeight N (m : ℝ) ≤ (n : ℝ) * trapWeight N (n : ℝ) := by
  intro m n hm hmn hn
  rw [trapWeight_eq_one_of_mem_Icc (by omega) (by exact_mod_cast (by omega : N ≤ m))
    (by exact_mod_cast (by omega : m ≤ 2 * N))]
  rw [trapWeight_eq_one_of_mem_Icc (by omega) (by exact_mod_cast (by omega : N ≤ n))
    (by exact_mod_cast (by omega : n ≤ 2 * N))]
  simp only [mul_one]
  exact Nat.cast_le.mpr hmn

private lemma trapWeight_mul_nat_anti_right {N : ℕ} :
    ∀ m n : ℕ, 2 * N < m → m ≤ n → n ≤ 2 * N + N / 2 →
      (n : ℝ) * trapWeight N (n : ℝ) ≤ (m : ℝ) * trapWeight N (m : ℝ) := by
  intro m n hm hmn hn
  have htm : trapWeight N (m : ℝ) =
      (((2 * N + N / 2 : ℕ) : ℝ) - (m : ℝ)) / ((N / 2 : ℕ) : ℝ) := by
    unfold trapWeight
    rw [ite_eq_right (by exact_mod_cast (by omega : ¬ m ≤ N / 2)),
      ite_eq_right (by exact_mod_cast (by omega : ¬ m < N)),
      ite_eq_right (by
        have : ¬ (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : ¬ m ≤ 2 * N)
        exact this),
      ite_eq_left (by exact_mod_cast (by omega : m ≤ 2 * N + N / 2))]
  have htn : trapWeight N (n : ℝ) =
      (((2 * N + N / 2 : ℕ) : ℝ) - (n : ℝ)) / ((N / 2 : ℕ) : ℝ) := by
    unfold trapWeight
    rw [ite_eq_right (by exact_mod_cast (by omega : ¬ n ≤ N / 2)),
      ite_eq_right (by exact_mod_cast (by omega : ¬ n < N)),
      ite_eq_right (by
        have : ¬ (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : ¬ n ≤ 2 * N)
        exact this),
      ite_eq_left (by exact_mod_cast (by omega : n ≤ 2 * N + N / 2))]
  rw [htm, htn]
  have hden : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / 2)
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (le_of_lt hden)
  have hmnR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hsum_gt : ((2 * N + N / 2 : ℕ) : ℝ) ≤ (m : ℝ) + (n : ℝ) := by
    exact_mod_cast (by omega : 2 * N + N / 2 ≤ m + n)
  nlinarith

private lemma trap_piece_bound {N A M N' : ℕ} {t δ C₁ : ℝ}
    (hN : 8 ≤ N) (hMN' : M ≤ N')
    (hN'3N : N' ≤ 3 * N) (hA_lo : (N : ℝ) / 3 ≤ (A : ℝ))
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 3) (hC₁_pos : 0 < C₁)
    (hmono : (∀ m n, M < m → m ≤ n → n ≤ N' →
        (m : ℝ) * trapWeight N (m : ℝ) ≤ (n : ℝ) * trapWeight N (n : ℝ)) ∨
      (∀ m n, M < m → m ≤ n → n ≤ N' →
        (n : ℝ) * trapWeight N (n : ℝ) ≤ (m : ℝ) * trapWeight N (m : ℝ)))
    (hzeta_k : ∀ k : ℕ, M ≤ k → k ≤ N' →
      ‖∑ n ∈ Finset.Ioc M k, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n‖ ≤ C₁ * (A : ℝ) ^ (-δ)) :
    ‖∑ n ∈ Finset.Ioc M N', (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
      18 * C₁ * (N : ℝ) ^ (1 - δ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hrewrite : ∑ n ∈ Finset.Ioc M N', (trapWeight N (n : ℝ) : ℂ) * nit t n =
      ∑ n ∈ Finset.Ioc M N',
        ((((n : ℝ) * trapWeight N (n : ℝ) : ℝ) : ℂ)) *
          (((1 : ℝ) / (n : ℝ) : ℂ) * nit t n) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      have : 0 < n := by
        have := (Finset.mem_Ioc.mp hn).1
        omega
      exact_mod_cast ne_of_gt this
    push_cast
    field_simp [hn0]
  rw [hrewrite]
  have hA_pow : (A : ℝ) ^ (-δ) ≤ 3 * (N : ℝ) ^ (-δ) := by
    have h1 : (A : ℝ) ^ (-δ) ≤ ((N : ℝ) / 3) ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hA_lo (by linarith)
    have h2 : ((N : ℝ) / 3) ^ (-δ) = (3 : ℝ) ^ δ * (N : ℝ) ^ (-δ) := by
      rw [div_eq_mul_inv, Real.mul_rpow (le_of_lt hN_pos) (by positivity),
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
        neg_neg, mul_comm]
    have h3 : (3 : ℝ) ^ δ ≤ 3 := by
      conv_rhs => rw [← Real.rpow_one (3 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : (3 : ℝ) ^ δ * (N : ℝ) ^ (-δ) ≤ 3 * (N : ℝ) ^ (-δ) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith
  have habel := abel_summation_Ioc hMN'
    (fun n ↦ (n : ℝ) * trapWeight N (n : ℝ))
    (fun n ↦ ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n)
    (W := 3 * (N : ℝ)) (B := 3 * C₁ * (N : ℝ) ^ (-δ))
    (by positivity) (by positivity)
    (by
      intro n hn
      have hn_le : (n : ℝ) ≤ 3 * (N : ℝ) := by
        have := (Finset.mem_Ioc.mp hn).2
        exact_mod_cast (by omega : n ≤ 3 * N)
      have htw0 : 0 ≤ trapWeight N (n : ℝ) := trapWeight_nonneg N (n : ℝ)
      have htw1 : trapWeight N (n : ℝ) ≤ 1 := trapWeight_le_one N (n : ℝ)
      exact ⟨by positivity, by nlinarith⟩)
    hmono
    (fun k hMk hkN' ↦ le_trans (hzeta_k k hMk hkN') (by
      calc C₁ * (A : ℝ) ^ (-δ) ≤ C₁ * (3 * (N : ℝ) ^ (-δ)) :=
            mul_le_mul_of_nonneg_left hA_pow (le_of_lt hC₁_pos)
        _ = 3 * C₁ * (N : ℝ) ^ (-δ) := by ring))
  refine le_trans habel ?_
  have hrpow : (N : ℝ) * (N : ℝ) ^ (-δ) = (N : ℝ) ^ (1 - δ) := by
    rw [sub_eq_add_neg, Real.rpow_add hN_pos, Real.rpow_one]
  apply le_of_eq
  rw [← hrpow]
  ring

/-- Polynomial-range bound for the trapezoidal Dirichlet kernel `∑ trapWeight(n) n^{-it}`
valid for all `0 < |t| ≤ N^K` (`K ≥ 2`, `N ≥ 8`). -/
theorem trap_dirichlet_bound_poly (K : ℕ) (hK : 2 ≤ K) :
    ∃ (δ C : ℝ), 0 < δ ∧ δ ≤ 1 / 3 ∧ 0 < C ∧
      ∀ (N : ℕ) (t : ℝ), 8 ≤ N → t ≠ 0 → |t| ≤ (N : ℝ) ^ K →
        ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
          C * ((N : ℝ) / t ^ 2 + (N : ℝ) ^ (1 - δ)) := by
  obtain ⟨C₀, hC₀_pos, htrap₀⟩ := trap_dirichlet_bound
  obtain ⟨δ₁, C₁, hδ₁_pos, hC₁_pos, hzeta⟩ := zeta_poly_power_saving (K + 1) (by omega)
  set δ : ℝ := min δ₁ (1 / 3) with hδ_def
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by norm_num)
  have hδ_le_third : δ ≤ 1 / 3 := min_le_right _ _
  have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
  set C : ℝ := max C₀ (max (3 * (3 : ℝ) ^ (K + 1)) (54 * C₁ + 1)) with hC_def
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨δ, C, hδ_pos, hδ_le_third, hC_pos, ?_⟩
  intro N t hN ht ht_hi
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hC₀_le : C₀ ≤ C := le_max_left _ _
  have hCsmall_le : 3 * (3 : ℝ) ^ (K + 1) ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hClarge_le : 54 * C₁ + 1 ≤ C :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  -- Case 1: Short range `|t| ≤ 4 * N` via `trap_dirichlet_bound`
  by_cases hshort : |t| ≤ 4 * (N : ℝ)
  · have hbd := htrap₀ N t (by omega) ht hshort
    have hpow : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n‖
        ≤ C₀ * ((N : ℝ) / t ^ 2 + (N : ℝ) ^ ((2 : ℝ) / 3)) := hbd
      _ ≤ C₀ * ((N : ℝ) / t ^ 2 + (N : ℝ) ^ (1 - δ)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow) (le_of_lt hC₀_pos)
      _ ≤ C * ((N : ℝ) / t ^ 2 + (N : ℝ) ^ (1 - δ)) :=
          mul_le_mul_of_nonneg_right hC₀_le (by positivity)
  push Not at hshort
  -- Case 2: Bounded small `N < 3 ^ (K + 1)` via trivial triangle inequality
  by_cases hN_small : N < 3 ^ (K + 1)
  · have htriv : ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
        3 * (N : ℝ) := by
      calc ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n‖
          ≤ ∑ n ∈ Finset.Icc 1 (3 * N), ‖(trapWeight N (n : ℝ) : ℂ) * nit t n‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 (3 * N), (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (trapWeight_nonneg N (n : ℝ)), norm_nit, mul_one]
            exact trapWeight_le_one N (n : ℝ)
        _ = 3 * (N : ℝ) := by simp
    have hN_pow_δ : (N : ℝ) ^ δ ≤ (3 : ℝ) ^ (K + 1) := by
      have h1 : (N : ℝ) ^ δ ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      rw [Real.rpow_one] at h1
      have h2 : (N : ℝ) ≤ (3 : ℝ) ^ (K + 1) := by exact_mod_cast le_of_lt hN_small
      linarith
    have hsplit_N : (N : ℝ) = (N : ℝ) ^ δ * (N : ℝ) ^ (1 - δ) := by
      rw [← Real.rpow_add hN_pos]
      have : δ + (1 - δ) = 1 := by ring
      rw [this, Real.rpow_one]
    have hnonneg_t : 0 ≤ (N : ℝ) / t ^ 2 := by positivity
    calc ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n‖
        ≤ 3 * (N : ℝ) := htriv
      _ = 3 * (N : ℝ) ^ δ * (N : ℝ) ^ (1 - δ) := by
          conv_lhs => rw [hsplit_N]
          ring
      _ ≤ 3 * (3 : ℝ) ^ (K + 1) * (N : ℝ) ^ (1 - δ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hN_pow_δ (by norm_num)
      _ ≤ C * (N : ℝ) ^ (1 - δ) :=
          mul_le_mul_of_nonneg_right hCsmall_le (by positivity)
      _ ≤ C * ((N : ℝ) / t ^ 2 + (N : ℝ) ^ (1 - δ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hC_pos)
  -- Case 3: Large `N ≥ 3 ^ (K + 1)` and `4 * N < |t| ≤ N ^ K`
  push Not at hN_small
  have hhalf_ge : (N : ℝ) / 3 ≤ ((N / 2 : ℕ) : ℝ) := by
    have : N ≤ 3 * (N / 2) := by omega
    have hR : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have ht_le_half : |t| ≤ ((N / 2 : ℕ) : ℝ) ^ (K + 1) := by
    have h1 : ((N : ℝ) / 3) ^ (K + 1) ≤ ((N / 2 : ℕ) : ℝ) ^ (K + 1) :=
      pow_le_pow_left₀ (by positivity) hhalf_ge (K + 1)
    have h2 : (N : ℝ) ^ K ≤ ((N : ℝ) / 3) ^ (K + 1) := by
      rw [div_pow, pow_succ]
      have h3 : (3 : ℝ) ^ (K + 1) ≤ (N : ℝ) := by exact_mod_cast hN_small
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ (K + 1) := by positivity
      rw [le_div_iff₀ h3pos]
      nlinarith [pow_nonneg (le_of_lt hN_pos) K]
    linarith
  have hzeta_piece : ∀ (A M N' : ℕ), 4 ≤ A → A ≤ M → M ≤ N' → N' ≤ 2 * A →
      ((N / 2 : ℕ) : ℝ) ≤ (A : ℝ) → A ≤ 2 * N →
      ∀ k : ℕ, M ≤ k → k ≤ N' →
        ‖∑ n ∈ Finset.Ioc M k, ((1 : ℝ) / (n : ℝ) : ℂ) * nit t n‖ ≤ C₁ * (A : ℝ) ^ (-δ) := by
    intro A M N' hA hAM hMN' hN'2A hA_ge hA_le k hMk hkN'
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
    have hA_lo : (A : ℝ) ^ ((1 : ℝ) / 2) ≤ |t| := by
      have h1 : (A : ℝ) ^ ((1 : ℝ) / 2) ≤ (A : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (A : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
      have h2 : (A : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hA_le
      linarith
    have hA_hi : |t| ≤ (A : ℝ) ^ (K + 1) :=
      le_trans ht_le_half (pow_le_pow_left₀ (by positivity) hA_ge (K + 1))
    have hbd := hzeta A M k t hA hAM hMk (le_trans hkN' hN'2A) hA_lo hA_hi
    refine le_trans hbd ?_
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₁_pos)
    exact Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
  have hp1 : ‖∑ n ∈ Finset.Ioc (N / 2) (N - 1), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
      18 * C₁ * (N : ℝ) ^ (1 - δ) :=
    trap_piece_bound hN (by omega : N / 2 ≤ N - 1)
      (by omega : N - 1 ≤ 3 * N) hhalf_ge
      hδ_pos hδ_le_third hC₁_pos (Or.inl (trapWeight_mul_nat_mono_left hN))
      (hzeta_piece (N / 2) (N / 2) (N - 1) (by omega) le_rfl (by omega) (by omega) le_rfl
        (by omega))
  have hp2 : ‖∑ n ∈ Finset.Ioc N (2 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
      18 * C₁ * (N : ℝ) ^ (1 - δ) :=
    trap_piece_bound hN (by omega : N ≤ 2 * N)
      (by omega : 2 * N ≤ 3 * N) (by linarith) hδ_pos hδ_le_third hC₁_pos
      (Or.inl (trapWeight_mul_nat_mono_mid hN))
      (hzeta_piece N N (2 * N) (by omega) le_rfl (by omega) le_rfl
        (by exact_mod_cast Nat.div_le_self N 2) (by omega))
  have hp3 : ‖∑ n ∈ Finset.Ioc (2 * N) (2 * N + N / 2), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
      18 * C₁ * (N : ℝ) ^ (1 - δ) :=
    trap_piece_bound hN (by omega : 2 * N ≤ 2 * N + N / 2)
      (by omega : 2 * N + N / 2 ≤ 3 * N)
      (by push_cast; linarith) hδ_pos hδ_le_third hC₁_pos
      (Or.inr trapWeight_mul_nat_anti_right)
      (hzeta_piece (2 * N) (2 * N) (2 * N + N / 2) (by omega) le_rfl (by omega) (by omega)
        (by exact_mod_cast (by omega : N / 2 ≤ 2 * N)) le_rfl)
  have hpN : ‖(trapWeight N (N : ℝ) : ℂ) * nit t N‖ ≤ (N : ℝ) ^ (1 - δ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (trapWeight_nonneg N (N : ℝ)), norm_nit, mul_one]
    exact le_trans (trapWeight_le_one N (N : ℝ)) (Real.one_le_rpow hN1 (by linarith))
  rw [sum_Icc_trapWeight_split hN t]
  have htri :
      ‖(∑ n ∈ Finset.Ioc (N / 2) (N - 1), (trapWeight N (n : ℝ) : ℂ) * nit t n) +
        (trapWeight N (N : ℝ) : ℂ) * nit t N +
        (∑ n ∈ Finset.Ioc N (2 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n) +
        (∑ n ∈ Finset.Ioc (2 * N) (2 * N + N / 2), (trapWeight N (n : ℝ) : ℂ) * nit t n)‖ ≤
      ‖∑ n ∈ Finset.Ioc (N / 2) (N - 1), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ +
        ‖(trapWeight N (N : ℝ) : ℂ) * nit t N‖ +
        ‖∑ n ∈ Finset.Ioc N (2 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ +
        ‖∑ n ∈ Finset.Ioc (2 * N) (2 * N + N / 2), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ := by
    calc _ ≤ ‖(∑ n ∈ Finset.Ioc (N / 2) (N - 1), (trapWeight N (n : ℝ) : ℂ) * nit t n) +
              (trapWeight N (N : ℝ) : ℂ) * nit t N +
              (∑ n ∈ Finset.Ioc N (2 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n)‖ +
            ‖∑ n ∈ Finset.Ioc (2 * N) (2 * N + N / 2), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ :=
          norm_add_le _ _
      _ ≤ ‖(∑ n ∈ Finset.Ioc (N / 2) (N - 1), (trapWeight N (n : ℝ) : ℂ) * nit t n) +
              (trapWeight N (N : ℝ) : ℂ) * nit t N‖ +
            ‖∑ n ∈ Finset.Ioc N (2 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ +
            ‖∑ n ∈ Finset.Ioc (2 * N) (2 * N + N / 2), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
  have htot : ‖∑ n ∈ Finset.Ioc (N / 2) (N - 1), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ +
      ‖(trapWeight N (N : ℝ) : ℂ) * nit t N‖ +
      ‖∑ n ∈ Finset.Ioc N (2 * N), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ +
      ‖∑ n ∈ Finset.Ioc (2 * N) (2 * N + N / 2), (trapWeight N (n : ℝ) : ℂ) * nit t n‖ ≤
      (54 * C₁ + 1) * (N : ℝ) ^ (1 - δ) := by
    linarith
  have hnonneg_t : 0 ≤ (N : ℝ) / t ^ 2 := by positivity
  calc _ ≤ (54 * C₁ + 1) * (N : ℝ) ^ (1 - δ) := le_trans htri htot
    _ ≤ C * (N : ℝ) ^ (1 - δ) := mul_le_mul_of_nonneg_right hClarge_le (by positivity)
    _ ≤ C * ((N : ℝ) / t ^ 2 + (N : ℝ) ^ (1 - δ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hC_pos)

/-
## Section 2: Core Halász–Montgomery duality lemma (`halasz_montgomery_of_kernel`)
-/

/-- Core Halász–Montgomery duality inequality: given a uniform `ℓ¹` bound `B ≥ 0` on the
trapezoidal Dirichlet kernel over a finite frequency set `W`, bounds the discrete mean
square of any dyadic Dirichlet polynomial over `W`. -/
theorem halasz_montgomery_of_kernel (N : ℕ) (W : Finset ℝ) (a : ℕ → ℂ) (B : ℝ)
    (hN : 4 ≤ N) (hB_nn : 0 ≤ B)
    (hB : ∀ t₁ ∈ W,
      ∑ t₂ ∈ W, ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₂) n‖ ≤ B) :
    ∑ t ∈ W, ‖∑ n ∈ Finset.Icc N (2 * N), a n * nit t n‖ ^ 2 ≤
      B * ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ 2 := by
  set D : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc N (2 * N), a n * nit t n
  set S : ℝ := ∑ t ∈ W, ‖D t‖ ^ 2
  set A : ℝ := ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0]
    exact mul_nonneg hB_nn hA_nn
  set c : ℝ → ℂ := fun t ↦ starRingEnd ℂ (D t)
  set H : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit u n
  have hsum_c_sq : ∑ t ∈ W, ‖c t‖ ^ 2 = S := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [c]
  have hS_eq : (S : ℂ) = ∑ n ∈ Finset.Icc N (2 * N), a n * (∑ t ∈ W, c t * nit t n) := by
    calc (S : ℂ)
        = ∑ t ∈ W, ((‖D t‖ ^ 2 : ℝ) : ℂ) := by simp [S]
      _ = ∑ t ∈ W, c t * D t := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [c]
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ∑ t ∈ W, ∑ n ∈ Finset.Icc N (2 * N), c t * (a n * nit t n) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [D, Finset.mul_sum]
      _ = ∑ n ∈ Finset.Icc N (2 * N), ∑ t ∈ W, c t * (a n * nit t n) := Finset.sum_comm
      _ = ∑ n ∈ Finset.Icc N (2 * N), a n * (∑ t ∈ W, c t * nit t n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hS_le_sum : S ≤ ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ * ‖∑ t ∈ W, c t * nit t n‖ := by
    have h1 : ‖(S : ℂ)‖ = S := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nn]
    rw [← h1, hS_eq]
    calc ‖∑ n ∈ Finset.Icc N (2 * N), a n * (∑ t ∈ W, c t * nit t n)‖
        ≤ ∑ n ∈ Finset.Icc N (2 * N), ‖a n * (∑ t ∈ W, c t * nit t n)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ * ‖∑ t ∈ W, c t * nit t n‖ := by
          refine Finset.sum_congr rfl fun n _ ↦ norm_mul _ _
  have hCS : S ^ 2 ≤ A * ∑ n ∈ Finset.Icc N (2 * N), ‖∑ t ∈ W, c t * nit t n‖ ^ 2 := by
    have hsq : S ^ 2 ≤ (∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ * ‖∑ t ∈ W, c t * nit t n‖) ^ 2 :=
      pow_le_pow_left₀ hS_nn hS_le_sum 2
    exact le_trans hsq (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hweight_le :
      ∑ n ∈ Finset.Icc N (2 * N), ‖∑ t ∈ W, c t * nit t n‖ ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 (3 * N), trapWeight N (n : ℝ) * ‖∑ t ∈ W, c t * nit t n‖ ^ 2 := by
    have hcongr : ∑ n ∈ Finset.Icc N (2 * N), ‖∑ t ∈ W, c t * nit t n‖ ^ 2 =
        ∑ n ∈ Finset.Icc N (2 * N), trapWeight N (n : ℝ) * ‖∑ t ∈ W, c t * nit t n‖ ^ 2 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      rw [trapWeight_eq_one_of_mem_Icc (by omega) (by exact_mod_cast hn.1)
        (by exact_mod_cast hn.2), one_mul]
    rw [hcongr]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦
      mul_nonneg (trapWeight_nonneg N (n : ℝ)) (sq_nonneg _)
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  set Q : ℝ := ∑ n ∈ Finset.Icc 1 (3 * N), trapWeight N (n : ℝ) * ‖∑ t ∈ W, c t * nit t n‖ ^ 2
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun n _ ↦
    mul_nonneg (trapWeight_nonneg N (n : ℝ)) (sq_nonneg _)
  have hQ_eq : (Q : ℂ) = ∑ t₁ ∈ W, ∑ t₂ ∈ W, c t₁ * starRingEnd ℂ (c t₂) * H (t₁ - t₂) := by
    calc (Q : ℂ)
        = ∑ n ∈ Finset.Icc 1 (3 * N),
            (trapWeight N (n : ℝ) : ℂ) * ((‖∑ t ∈ W, c t * nit t n‖ ^ 2 : ℝ) : ℂ) := by
          simp [Q]
      _ = ∑ n ∈ Finset.Icc 1 (3 * N),
            (trapWeight N (n : ℝ) : ℂ) *
              ((∑ t₁ ∈ W, c t₁ * nit t₁ n) * starRingEnd ℂ (∑ t₂ ∈ W, c t₂ * nit t₂ n)) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ∑ n ∈ Finset.Icc 1 (3 * N),
            ∑ t₁ ∈ W, ∑ t₂ ∈ W,
              c t₁ * starRingEnd ℂ (c t₂) * ((trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₂) n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
          rw [map_mul, nit_conj, sub_eq_add_neg, nit_add]
          ring
      _ = ∑ t₁ ∈ W, ∑ n ∈ Finset.Icc 1 (3 * N), ∑ t₂ ∈ W,
            c t₁ * starRingEnd ℂ (c t₂) * ((trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₂) n) :=
          Finset.sum_comm
      _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ n ∈ Finset.Icc 1 (3 * N),
            c t₁ * starRingEnd ℂ (c t₂) * ((trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₂) n) := by
          refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_comm
      _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W, c t₁ * starRingEnd ℂ (c t₂) * H (t₁ - t₂) := by
          refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
          simp only [H, Finset.mul_sum]
  have hH_symm : ∀ u : ℝ, ‖H (-u)‖ = ‖H u‖ := by
    intro u
    have hconj : starRingEnd ℂ (H u) = H (-u) := by
      simp only [H, map_sum, map_mul, Complex.conj_ofReal, nit_conj]
    rw [← hconj, Complex.norm_conj]
  have hQ_le : Q ≤ B * S := by
    have hQ_norm : ‖(Q : ℂ)‖ = Q := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQ_nn]
    have hstep1 : Q ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖c t₁‖ * ‖c t₂‖ * ‖H (t₁ - t₂)‖ := by
      rw [← hQ_norm, hQ_eq]
      calc ‖∑ t₁ ∈ W, ∑ t₂ ∈ W, c t₁ * starRingEnd ℂ (c t₂) * H (t₁ - t₂)‖
          ≤ ∑ t₁ ∈ W, ‖∑ t₂ ∈ W, c t₁ * starRingEnd ℂ (c t₂) * H (t₁ - t₂)‖ := norm_sum_le _ _
        _ ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖c t₁ * starRingEnd ℂ (c t₂) * H (t₁ - t₂)‖ :=
            Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
        _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖c t₁‖ * ‖c t₂‖ * ‖H (t₁ - t₂)‖ := by
            refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
            simp
    have hstep2 : ∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖c t₁‖ * ‖c t₂‖ * ‖H (t₁ - t₂)‖ ≤
        (1 / 2 : ℝ) * (∑ t₁ ∈ W, ‖c t₁‖ ^ 2 * ∑ t₂ ∈ W, ‖H (t₁ - t₂)‖) +
        (1 / 2 : ℝ) * (∑ t₂ ∈ W, ‖c t₂‖ ^ 2 * ∑ t₁ ∈ W, ‖H (t₁ - t₂)‖) := by
      have hterm : ∀ t₁ ∈ W, ∀ t₂ ∈ W,
          ‖c t₁‖ * ‖c t₂‖ * ‖H (t₁ - t₂)‖ ≤
            (1 / 2 : ℝ) * (‖c t₁‖ ^ 2 * ‖H (t₁ - t₂)‖) +
            (1 / 2 : ℝ) * (‖c t₂‖ ^ 2 * ‖H (t₁ - t₂)‖) := by
        intro t₁ _ t₂ _
        have ham : 2 * (‖c t₁‖ * ‖c t₂‖) ≤ ‖c t₁‖ ^ 2 + ‖c t₂‖ ^ 2 := by
          nlinarith [sq_nonneg (‖c t₁‖ - ‖c t₂‖)]
        have hH_nn : 0 ≤ ‖H (t₁ - t₂)‖ := norm_nonneg _
        nlinarith
      calc ∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖c t₁‖ * ‖c t₂‖ * ‖H (t₁ - t₂)‖
          ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W,
              ((1 / 2 : ℝ) * (‖c t₁‖ ^ 2 * ‖H (t₁ - t₂)‖) +
               (1 / 2 : ℝ) * (‖c t₂‖ ^ 2 * ‖H (t₁ - t₂)‖)) :=
            Finset.sum_le_sum fun t₁ ht₁ ↦ Finset.sum_le_sum fun t₂ ht₂ ↦ hterm t₁ ht₁ t₂ ht₂
        _ = (1 / 2 : ℝ) * (∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖c t₁‖ ^ 2 * ‖H (t₁ - t₂)‖) +
            (1 / 2 : ℝ) * (∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖c t₂‖ ^ 2 * ‖H (t₁ - t₂)‖) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (1 / 2 : ℝ) * (∑ t₁ ∈ W, ‖c t₁‖ ^ 2 * ∑ t₂ ∈ W, ‖H (t₁ - t₂)‖) +
            (1 / 2 : ℝ) * (∑ t₂ ∈ W, ‖c t₂‖ ^ 2 * ∑ t₁ ∈ W, ‖H (t₁ - t₂)‖) := by
            congr 1
            · congr 1
              refine Finset.sum_congr rfl fun t₁ _ ↦ (Finset.mul_sum _ _ _).symm
            · congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t₂ _ ↦ (Finset.mul_sum _ _ _).symm
    have hsum1 : ∑ t₁ ∈ W, ‖c t₁‖ ^ 2 * ∑ t₂ ∈ W, ‖H (t₁ - t₂)‖ ≤ B * S := by
      calc ∑ t₁ ∈ W, ‖c t₁‖ ^ 2 * ∑ t₂ ∈ W, ‖H (t₁ - t₂)‖
          ≤ ∑ t₁ ∈ W, ‖c t₁‖ ^ 2 * B :=
            Finset.sum_le_sum fun t₁ ht₁ ↦ mul_le_mul_of_nonneg_left (hB t₁ ht₁) (sq_nonneg _)
        _ = (∑ t₁ ∈ W, ‖c t₁‖ ^ 2) * B := (Finset.sum_mul _ _ _).symm
        _ = B * S := by rw [hsum_c_sq, mul_comm]
    have hsum2 : ∑ t₂ ∈ W, ‖c t₂‖ ^ 2 * ∑ t₁ ∈ W, ‖H (t₁ - t₂)‖ ≤ B * S := by
      have hsym : ∀ t₂ ∈ W, ∑ t₁ ∈ W, ‖H (t₁ - t₂)‖ ≤ B := by
        intro t₂ ht₂
        have heq : ∑ t₁ ∈ W, ‖H (t₁ - t₂)‖ = ∑ t₁ ∈ W, ‖H (t₂ - t₁)‖ := by
          refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
          rw [show t₁ - t₂ = -(t₂ - t₁) by ring, hH_symm]
        rw [heq]
        exact hB t₂ ht₂
      calc ∑ t₂ ∈ W, ‖c t₂‖ ^ 2 * ∑ t₁ ∈ W, ‖H (t₁ - t₂)‖
          ≤ ∑ t₂ ∈ W, ‖c t₂‖ ^ 2 * B :=
            Finset.sum_le_sum fun t₂ ht₂ ↦ mul_le_mul_of_nonneg_left (hsym t₂ ht₂) (sq_nonneg _)
        _ = (∑ t₂ ∈ W, ‖c t₂‖ ^ 2) * B := (Finset.sum_mul _ _ _).symm
        _ = B * S := by rw [hsum_c_sq, mul_comm]
    linarith
  have hS2 : S ^ 2 ≤ A * (B * S) :=
    le_trans hCS (mul_le_mul_of_nonneg_left (le_trans hweight_le hQ_le) hA_nn)
  nlinarith

/-
## Section 3: Well-spaced inverse-square sum (`wellSpaced_inv_sq_sum_le`)
-/

private lemma sum_inv_sq_Icc_le_two (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have haux : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hdiff : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
          have : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp [hmpos.ne', hm1pos.ne']
            ring
          rw [this]
          apply one_div_le_one_div_of_le (mul_pos hmpos hm1pos)
          nlinarith
        push_cast
        linarith
    have hle := haux M (Nat.pos_of_ne_zero hM)
    have : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
    linarith

open scoped Classical in
/-- For any 1-well-spaced finite set `W ⊂ ℝ` and `t₁ ∈ W`, the off-diagonal inverse-square
sum `∑_{t₂ ∈ W \ {t₁}} 1 / (t₁ - t₂)²` is at most `8` (in fact at most `4`). -/
theorem wellSpaced_inv_sq_sum_le {W : Finset ℝ} (hW : WellSpaced W) {t₁ : ℝ} (ht₁ : t₁ ∈ W) :
    ∑ t₂ ∈ W.erase t₁, (1 : ℝ) / (t₁ - t₂) ^ 2 ≤ 8 := by
  have hsplit : W.erase t₁ =
      ((W.erase t₁).filter (· < t₁)) ∪ ((W.erase t₁).filter (t₁ < ·)) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ⟨hne, hx⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨hne, hx⟩, hlt⟩
      · exact Or.inr ⟨⟨hne, hx⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint ((W.erase t₁).filter (· < t₁)) ((W.erase t₁).filter (t₁ < ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    linarith
  have hhalf : ∀ (S : Finset ℝ) (s : ℝ),
      (s = 1 ∨ s = -1) →
      (∀ x ∈ S, x ∈ W ∧ 1 ≤ s * (x - t₁)) →
      ∑ x ∈ S, (1 : ℝ) / (t₁ - x) ^ 2 ≤ 2 := by
    intro S s hs hS
    let φ : ℝ → ℕ := fun x ↦ Nat.floor (s * (x - t₁))
    have hinj : Set.InjOn φ (S : Set ℝ) := by
      intro x hx y hy hxy
      by_contra hne
      have hxW := (hS x hx).1
      have hyW := (hS y hy).1
      have hsep : 1 ≤ |x - y| := hW x hxW y hyW hne
      have hx_nn : 0 ≤ s * (x - t₁) := by linarith [(hS x hx).2]
      have hy_nn : 0 ≤ s * (y - t₁) := by linarith [(hS y hy).2]
      have hx_lo : (φ x : ℝ) ≤ s * (x - t₁) := Nat.floor_le hx_nn
      have hx_hi : s * (x - t₁) < (φ x : ℝ) + 1 := Nat.lt_floor_add_one _
      have hy_lo : (φ y : ℝ) ≤ s * (y - t₁) := Nat.floor_le hy_nn
      have hy_hi : s * (y - t₁) < (φ y : ℝ) + 1 := Nat.lt_floor_add_one _
      have hφ_eq : (φ x : ℝ) = (φ y : ℝ) := by exact_mod_cast hxy
      have hdiff_abs : |s * (x - t₁) - s * (y - t₁)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hmul : |s * (x - t₁) - s * (y - t₁)| = |x - y| := by
        have : s * (x - t₁) - s * (y - t₁) = s * (x - y) := by ring
        rw [this, abs_mul]
        rcases hs with rfl | rfl <;> simp
      linarith
    have hge1 : ∀ x ∈ S, 1 ≤ φ x := by
      intro x hx
      exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.lt_floor_add_one (s * (x - t₁))
        change s * (x - t₁) < (φ x : ℝ) + 1 at this
        rw [h0] at this
        simp at this
        linarith [(hS x hx).2])
    set M : ℕ := (S.image φ).sup id
    have hsub : S.image φ ⊆ Finset.Icc 1 M := by
      intro k hk
      rw [Finset.mem_Icc]
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      exact ⟨hge1 x hx, Finset.le_sup (f := id) hk⟩
    calc ∑ x ∈ S, (1 : ℝ) / (t₁ - x) ^ 2
        ≤ ∑ x ∈ S, (1 : ℝ) / (φ x : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hφ_pos : (0 : ℝ) < (φ x : ℝ) := by exact_mod_cast (by have := hge1 x hx; omega : 0 < φ x)
          have hx_nn : 0 ≤ s * (x - t₁) := by linarith [(hS x hx).2]
          have hφ_le : (φ x : ℝ) ≤ s * (x - t₁) := Nat.floor_le hx_nn
          have hsq : (φ x : ℝ) ^ 2 ≤ (t₁ - x) ^ 2 := by
            have h1 : (φ x : ℝ) ^ 2 ≤ (s * (x - t₁)) ^ 2 :=
              pow_le_pow_left₀ (le_of_lt hφ_pos) hφ_le 2
            have h2 : (s * (x - t₁)) ^ 2 = (t₁ - x) ^ 2 := by
              rcases hs with rfl | rfl <;> ring
            linarith
          exact one_div_le_one_div_of_le (pow_pos hφ_pos 2) hsq
      _ = ∑ k ∈ S.image φ, (1 : ℝ) / (k : ℝ) ^ 2 := by
          rw [Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)]
      _ ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ 2 := sum_inv_sq_Icc_le_two M
  have hleft : ∑ t₂ ∈ (W.erase t₁).filter (· < t₁), (1 : ℝ) / (t₁ - t₂) ^ 2 ≤ 2 := by
    refine hhalf _ (-1) (Or.inr rfl) fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_erase] at hx
    have hsep := hW t₁ ht₁ x hx.1.2 (Ne.symm hx.1.1)
    rw [abs_of_pos (sub_pos.mpr hx.2)] at hsep
    exact ⟨hx.1.2, by linarith⟩
  have hright : ∑ t₂ ∈ (W.erase t₁).filter (t₁ < ·), (1 : ℝ) / (t₁ - t₂) ^ 2 ≤ 2 := by
    refine hhalf _ 1 (Or.inl rfl) fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_erase] at hx
    have hsep := hW x hx.1.2 t₁ ht₁ hx.1.1
    rw [abs_of_pos (sub_pos.mpr hx.2)] at hsep
    exact ⟨hx.1.2, by linarith⟩
  rw [hsplit, Finset.sum_union hdisj]
  linarith

/-
## Section 4: Short-range and polynomial-range Halász–Montgomery inequalities
-/

/-- Short-range Halász–Montgomery inequality (`|t₁ - t₂| ≤ 4 N`, explicit exponent `2/3`). -/
theorem halasz_montgomery_short :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (W : Finset ℝ) (a : ℕ → ℂ),
      4 ≤ N → WellSpaced W → (∀ t₁ ∈ W, ∀ t₂ ∈ W, |t₁ - t₂| ≤ 4 * (N : ℝ)) →
      ∑ t ∈ W, ‖∑ n ∈ Finset.Icc N (2 * N), a n * nit t n‖ ^ 2 ≤
        C * ((N : ℝ) + (W.card : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)) *
          ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ 2 := by
  open scoped Classical in
  obtain ⟨C₀, hC₀_pos, htrap⟩ := trap_dirichlet_bound
  refine ⟨3 + 8 * C₀, by positivity, fun N W a hN hW hdist ↦ ?_⟩
  set B : ℝ := (3 + 8 * C₀) * ((N : ℝ) + (W.card : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3))
  have hB_nn : 0 ≤ B := by positivity
  refine halasz_montgomery_of_kernel N W a B hN hB_nn fun t₁ ht₁ ↦ ?_
  rw [← Finset.add_sum_erase _ _ ht₁]
  have hdiag :
      ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₁) n‖ ≤
        3 * (N : ℝ) := by
    calc ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₁) n‖
        ≤ ∑ n ∈ Finset.Icc 1 (3 * N),
            ‖(trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₁) n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 (3 * N), (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (trapWeight_nonneg N (n : ℝ)), norm_nit, mul_one]
          exact trapWeight_le_one N (n : ℝ)
      _ = 3 * (N : ℝ) := by simp
  have hoff :
      ∑ t₂ ∈ W.erase t₁,
        ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₂) n‖ ≤
        8 * C₀ * (N : ℝ) + C₀ * (W.card : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) := by
    calc ∑ t₂ ∈ W.erase t₁,
          ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₂) n‖
        ≤ ∑ t₂ ∈ W.erase t₁, C₀ * ((N : ℝ) / (t₁ - t₂) ^ 2 + (N : ℝ) ^ ((2 : ℝ) / 3)) := by
          refine Finset.sum_le_sum fun t₂ ht₂ ↦ ?_
          have hne : t₂ ≠ t₁ := (Finset.mem_erase.mp ht₂).1
          have ht₂W : t₂ ∈ W := (Finset.mem_erase.mp ht₂).2
          exact htrap N (t₁ - t₂) hN (sub_ne_zero.mpr (Ne.symm hne)) (hdist t₁ ht₁ t₂ ht₂W)
      _ = C₀ * ((N : ℝ) * (∑ t₂ ∈ W.erase t₁, (1 : ℝ) / (t₁ - t₂) ^ 2) +
            ((W.erase t₁).card : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.mul_sum]
          congr 1
          congr 1
          refine Finset.sum_congr rfl fun t₂ _ ↦ by ring
      _ ≤ C₀ * ((N : ℝ) * 8 + (W.card : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₀_pos)
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (wellSpaced_inv_sq_sum_le hW ht₁) (by positivity)
          · have hcard : ((W.erase t₁).card : ℝ) ≤ (W.card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.erase_subset t₁ W)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 8 * C₀ * (N : ℝ) + C₀ * (W.card : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) := by ring
  have hW_nn : 0 ≤ (W.card : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  dsimp only [B]
  nlinarith

/-- Polynomial-range Halász–Montgomery inequality (`|t₁ - t₂| ≤ N^K`, any `K ≥ 2`). -/
theorem halasz_montgomery_poly (K : ℕ) (hK : 2 ≤ K) :
    ∃ (δ C : ℝ), 0 < δ ∧ δ ≤ 1 / 3 ∧ 0 < C ∧
      ∀ (N : ℕ) (W : Finset ℝ) (a : ℕ → ℂ),
        8 ≤ N → WellSpaced W → (∀ t₁ ∈ W, ∀ t₂ ∈ W, |t₁ - t₂| ≤ (N : ℝ) ^ K) →
        ∑ t ∈ W, ‖∑ n ∈ Finset.Icc N (2 * N), a n * nit t n‖ ^ 2 ≤
          C * ((N : ℝ) + (W.card : ℝ) * (N : ℝ) ^ (1 - δ)) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ 2 := by
  open scoped Classical in
  obtain ⟨δ, C₀, hδ_pos, hδ_le, hC₀_pos, htrap⟩ := trap_dirichlet_bound_poly K hK
  refine ⟨δ, 3 + 8 * C₀, hδ_pos, hδ_le, by positivity, fun N W a hN hW hdist ↦ ?_⟩
  set B : ℝ := (3 + 8 * C₀) * ((N : ℝ) + (W.card : ℝ) * (N : ℝ) ^ (1 - δ))
  have hB_nn : 0 ≤ B := by positivity
  refine halasz_montgomery_of_kernel N W a B (by omega) hB_nn fun t₁ ht₁ ↦ ?_
  rw [← Finset.add_sum_erase _ _ ht₁]
  have hdiag :
      ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₁) n‖ ≤
        3 * (N : ℝ) := by
    calc ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₁) n‖
        ≤ ∑ n ∈ Finset.Icc 1 (3 * N),
            ‖(trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₁) n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 (3 * N), (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (trapWeight_nonneg N (n : ℝ)), norm_nit, mul_one]
          exact trapWeight_le_one N (n : ℝ)
      _ = 3 * (N : ℝ) := by simp
  have hoff :
      ∑ t₂ ∈ W.erase t₁,
        ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₂) n‖ ≤
        8 * C₀ * (N : ℝ) + C₀ * (W.card : ℝ) * (N : ℝ) ^ (1 - δ) := by
    calc ∑ t₂ ∈ W.erase t₁,
          ‖∑ n ∈ Finset.Icc 1 (3 * N), (trapWeight N (n : ℝ) : ℂ) * nit (t₁ - t₂) n‖
        ≤ ∑ t₂ ∈ W.erase t₁, C₀ * ((N : ℝ) / (t₁ - t₂) ^ 2 + (N : ℝ) ^ (1 - δ)) := by
          refine Finset.sum_le_sum fun t₂ ht₂ ↦ ?_
          have hne : t₂ ≠ t₁ := (Finset.mem_erase.mp ht₂).1
          have ht₂W : t₂ ∈ W := (Finset.mem_erase.mp ht₂).2
          exact htrap N (t₁ - t₂) hN (sub_ne_zero.mpr (Ne.symm hne)) (hdist t₁ ht₁ t₂ ht₂W)
      _ = C₀ * ((N : ℝ) * (∑ t₂ ∈ W.erase t₁, (1 : ℝ) / (t₁ - t₂) ^ 2) +
            ((W.erase t₁).card : ℝ) * (N : ℝ) ^ (1 - δ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.mul_sum]
          congr 1
          congr 1
          refine Finset.sum_congr rfl fun t₂ _ ↦ by ring
      _ ≤ C₀ * ((N : ℝ) * 8 + (W.card : ℝ) * (N : ℝ) ^ (1 - δ)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₀_pos)
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (wellSpaced_inv_sq_sum_le hW ht₁) (by positivity)
          · have hcard : ((W.erase t₁).card : ℝ) ≤ (W.card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.erase_subset t₁ W)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 8 * C₀ * (N : ℝ) + C₀ * (W.card : ℝ) * (N : ℝ) ^ (1 - δ) := by ring
  have hW_nn : 0 ≤ (W.card : ℝ) * (N : ℝ) ^ (1 - δ) := by positivity
  dsimp only [B]
  nlinarith

/-
## Section 5: Convenience corollaries on `Icc X (4 * X)` and `Ioc M N'`
-/

/-- Short-range Halász–Montgomery inequality over the double-dyadic interval `Icc X (4 * X)`. -/
theorem halasz_montgomery_short_Icc4 :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (W : Finset ℝ) (a : ℕ → ℂ),
      4 ≤ X → WellSpaced W → (∀ t₁ ∈ W, ∀ t₂ ∈ W, |t₁ - t₂| ≤ 4 * (X : ℝ)) →
      ∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (4 * X), a n * nit t n‖ ^ 2 ≤
        C * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) *
          ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hhm⟩ := halasz_montgomery_short
  refine ⟨4 * C₀, by positivity, fun X W a hX hW hdist ↦ ?_⟩
  have hsplit_set : Finset.Icc X (4 * X) =
      Finset.Icc X (2 * X) ∪ Finset.Icc (2 * X + 1) (4 * X) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc X (2 * X)) (Finset.Icc (2 * X + 1) (4 * X)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  have hpt : ∀ t ∈ W,
      ‖∑ n ∈ Finset.Icc X (4 * X), a n * nit t n‖ ^ 2 ≤
        2 * ‖∑ n ∈ Finset.Icc X (2 * X), a n * nit t n‖ ^ 2 +
        2 * ‖∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n‖ ^ 2 := by
    intro t _
    rw [hsplit_set, Finset.sum_union hdisj]
    set z₁ : ℂ := ∑ n ∈ Finset.Icc X (2 * X), a n * nit t n
    set z₂ : ℂ := ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n
    have htri : ‖z₁ + z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_add_le z₁ z₂
    have hsq : ‖z₁ + z₂‖ ^ 2 ≤ (‖z₁‖ + ‖z₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖)]
  have hsum_split :
      ∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (4 * X), a n * nit t n‖ ^ 2 ≤
        2 * (∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (2 * X), a n * nit t n‖ ^ 2) +
        2 * (∑ t ∈ W, ‖∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n‖ ^ 2) := by
    calc ∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (4 * X), a n * nit t n‖ ^ 2
        ≤ ∑ t ∈ W, (2 * ‖∑ n ∈ Finset.Icc X (2 * X), a n * nit t n‖ ^ 2 +
            2 * ‖∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n‖ ^ 2) :=
          Finset.sum_le_sum hpt
      _ = 2 * (∑ t ∈ W, ‖∑ n ∈ Finset.Icc X (2 * X), a n * nit t n‖ ^ 2) +
          2 * (∑ t ∈ W, ‖∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpart1 := hhm X W a hX hW hdist
  let a₂ : ℕ → ℂ := fun n ↦ if 2 * X + 1 ≤ n then a n else 0
  have hsub2 : Finset.Icc (2 * X + 1) (4 * X) ⊆ Finset.Icc (2 * X) (2 * (2 * X)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  have ha₂_poly : ∀ t : ℝ,
      ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n =
        ∑ n ∈ Finset.Icc (2 * X) (2 * (2 * X)), a₂ n * nit t n := by
    intro t
    calc ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n
        = ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a₂ n * nit t n := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp only [a₂, ite_eq_left (Finset.mem_Icc.mp hn).1]
      _ = ∑ n ∈ Finset.Icc (2 * X) (2 * (2 * X)), a₂ n * nit t n := by
          refine Finset.sum_subset hsub2 fun n hn hnot ↦ ?_
          rw [Finset.mem_Icc] at hn hnot
          have hlt : ¬ (2 * X + 1 ≤ n) := by omega
          simp only [a₂, ite_eq_right hlt, zero_mul]
  have ha₂_norm :
      ∑ n ∈ Finset.Icc (2 * X) (2 * (2 * X)), ‖a₂ n‖ ^ 2 =
        ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), ‖a n‖ ^ 2 := by
    symm
    calc ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), ‖a n‖ ^ 2
        = ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), ‖a₂ n‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp only [a₂, ite_eq_left (Finset.mem_Icc.mp hn).1]
      _ = ∑ n ∈ Finset.Icc (2 * X) (2 * (2 * X)), ‖a₂ n‖ ^ 2 := by
          refine Finset.sum_subset hsub2 fun n hn hnot ↦ ?_
          rw [Finset.mem_Icc] at hn hnot
          have hlt : ¬ (2 * X + 1 ≤ n) := by omega
          simp only [a₂, ite_eq_right hlt, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  have hdist2 : ∀ t₁ ∈ W, ∀ t₂ ∈ W, |t₁ - t₂| ≤ 4 * ((2 * X : ℕ) : ℝ) := by
    intro t₁ ht₁ t₂ ht₂
    have h1 := hdist t₁ ht₁ t₂ ht₂
    push_cast
    linarith
  have hpart2_raw := hhm (2 * X) W a₂ (by omega) hW hdist2
  simp_rw [← ha₂_poly] at hpart2_raw
  rw [ha₂_norm] at hpart2_raw
  have h2X_pow : ((2 * X : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 * (X : ℝ) ^ ((2 : ℝ) / 3) := by
    push_cast
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hcoeff2 :
      C₀ * (((2 * X : ℕ) : ℝ) + (W.card : ℝ) * ((2 * X : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) ≤
        2 * C₀ * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) := by
    have h1 : ((2 * X : ℕ) : ℝ) + (W.card : ℝ) * ((2 * X : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤
        2 * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) := by
      have hcast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
      have hmul : (W.card : ℝ) * ((2 * X : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤
          (W.card : ℝ) * (2 * (X : ℝ) ^ ((2 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left h2X_pow (by positivity)
      linarith
    nlinarith
  have hnorm_sum :
      ∑ n ∈ Finset.Icc X (4 * X), ‖a n‖ ^ 2 =
        (∑ n ∈ Finset.Icc X (2 * X), ‖a n‖ ^ 2) +
        (∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), ‖a n‖ ^ 2) := by
    rw [hsplit_set, Finset.sum_union hdisj]
  have hpart2 :
      ∑ t ∈ W, ‖∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), a n * nit t n‖ ^ 2 ≤
        2 * C₀ * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) *
          ∑ n ∈ Finset.Icc (2 * X + 1) (4 * X), ‖a n‖ ^ 2 :=
    le_trans hpart2_raw (mul_le_mul_of_nonneg_right hcoeff2
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hA1_nn : 0 ≤ ∑ n ∈ Finset.Icc X (2 * X), ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hF_nn : 0 ≤ C₀ * ((X : ℝ) + (W.card : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 3)) := by positivity
  rw [hnorm_sum]
  nlinarith

/-- Polynomial-range Halász–Montgomery inequality over any sub-dyadic interval `Ioc M N'`
with `8 ≤ M ≤ N' ≤ 2 * M`. -/
theorem halasz_montgomery_poly_Ioc (K : ℕ) (hK : 2 ≤ K) :
    ∃ (δ C : ℝ), 0 < δ ∧ δ ≤ 1 / 3 ∧ 0 < C ∧
      ∀ (M N' : ℕ) (W : Finset ℝ) (a : ℕ → ℂ),
        8 ≤ M → M ≤ N' → N' ≤ 2 * M → WellSpaced W →
        (∀ t₁ ∈ W, ∀ t₂ ∈ W, |t₁ - t₂| ≤ (M : ℝ) ^ K) →
        ∑ t ∈ W, ‖∑ n ∈ Finset.Ioc M N', a n * nit t n‖ ^ 2 ≤
          C * ((M : ℝ) + (W.card : ℝ) * (M : ℝ) ^ (1 - δ)) *
            ∑ n ∈ Finset.Ioc M N', ‖a n‖ ^ 2 := by
  obtain ⟨δ, C, hδ_pos, hδ_le, hC_pos, hhm⟩ := halasz_montgomery_poly K hK
  refine ⟨δ, C, hδ_pos, hδ_le, hC_pos, fun M N' W a hM hMN' hN'2M hW hdist ↦ ?_⟩
  let a' : ℕ → ℂ := fun n ↦ if n ∈ Finset.Ioc M N' then a n else 0
  have hsub : Finset.Ioc M N' ⊆ Finset.Icc M (2 * M) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [Finset.mem_Icc]
    omega
  have hpoly : ∀ t : ℝ,
      ∑ n ∈ Finset.Ioc M N', a n * nit t n =
        ∑ n ∈ Finset.Icc M (2 * M), a' n * nit t n := by
    intro t
    calc ∑ n ∈ Finset.Ioc M N', a n * nit t n
        = ∑ n ∈ Finset.Ioc M N', a' n * nit t n := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp only [a', ite_eq_left hn]
      _ = ∑ n ∈ Finset.Icc M (2 * M), a' n * nit t n := by
          refine Finset.sum_subset hsub fun n _ hnot ↦ ?_
          simp only [a', ite_eq_right hnot, zero_mul]
  have hnorm :
      ∑ n ∈ Finset.Icc M (2 * M), ‖a' n‖ ^ 2 =
        ∑ n ∈ Finset.Ioc M N', ‖a n‖ ^ 2 := by
    symm
    calc ∑ n ∈ Finset.Ioc M N', ‖a n‖ ^ 2
        = ∑ n ∈ Finset.Ioc M N', ‖a' n‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp only [a', ite_eq_left hn]
      _ = ∑ n ∈ Finset.Icc M (2 * M), ‖a' n‖ ^ 2 := by
          refine Finset.sum_subset hsub fun n _ hnot ↦ ?_
          simp only [a', ite_eq_right hnot, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  have hbd := hhm M W a' hM hW hdist
  simp_rw [← hpoly] at hbd
  rwa [hnorm] at hbd

/-- Short-range Halász–Montgomery inequality over any sub-dyadic interval `Ioc M N'`
with `4 ≤ M ≤ N' ≤ 2 * M`. -/
theorem halasz_montgomery_short_Ioc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M N' : ℕ) (W : Finset ℝ) (a : ℕ → ℂ),
        4 ≤ M → M ≤ N' → N' ≤ 2 * M → WellSpaced W →
        (∀ t₁ ∈ W, ∀ t₂ ∈ W, |t₁ - t₂| ≤ 4 * (M : ℝ)) →
        ∑ t ∈ W, ‖∑ n ∈ Finset.Ioc M N', a n * nit t n‖ ^ 2 ≤
          C * ((M : ℝ) + (W.card : ℝ) * (M : ℝ) ^ ((2 : ℝ) / 3)) *
            ∑ n ∈ Finset.Ioc M N', ‖a n‖ ^ 2 := by
  obtain ⟨C, hC_pos, hhm⟩ := halasz_montgomery_short
  refine ⟨C, hC_pos, fun M N' W a hM hMN' hN'2M hW hdist ↦ ?_⟩
  let a' : ℕ → ℂ := fun n ↦ if n ∈ Finset.Ioc M N' then a n else 0
  have hsub : Finset.Ioc M N' ⊆ Finset.Icc M (2 * M) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [Finset.mem_Icc]
    omega
  have hpoly : ∀ t : ℝ,
      ∑ n ∈ Finset.Ioc M N', a n * nit t n =
        ∑ n ∈ Finset.Icc M (2 * M), a' n * nit t n := by
    intro t
    calc ∑ n ∈ Finset.Ioc M N', a n * nit t n
        = ∑ n ∈ Finset.Ioc M N', a' n * nit t n := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp only [a', ite_eq_left hn]
      _ = ∑ n ∈ Finset.Icc M (2 * M), a' n * nit t n := by
          refine Finset.sum_subset hsub fun n _ hnot ↦ ?_
          simp only [a', ite_eq_right hnot, zero_mul]
  have hnorm :
      ∑ n ∈ Finset.Icc M (2 * M), ‖a' n‖ ^ 2 =
        ∑ n ∈ Finset.Ioc M N', ‖a n‖ ^ 2 := by
    symm
    calc ∑ n ∈ Finset.Ioc M N', ‖a n‖ ^ 2
        = ∑ n ∈ Finset.Ioc M N', ‖a' n‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp only [a', ite_eq_left hn]
      _ = ∑ n ∈ Finset.Icc M (2 * M), ‖a' n‖ ^ 2 := by
          refine Finset.sum_subset hsub fun n _ hnot ↦ ?_
          simp only [a', ite_eq_right hnot, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  have hbd := hhm M W a' hM hW hdist
  simp_rw [← hpoly] at hbd
  rwa [hnorm] at hbd

end Erdos1201.Ws54
