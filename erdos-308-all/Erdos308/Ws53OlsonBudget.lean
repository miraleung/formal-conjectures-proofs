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
public import Erdos308.Ws53ClearingCore
public import Erdos308.Ws53Chebyshev30
public import Erdos308.Ws53SmallLoss
public import Erdos308.Ws53OlsonFamily
public import Erdos308.Ws53SkipBound

/-!
# Erdős Problem 308: Olson Regime Budget (`190000 ≤ N ≤ 2^35`)

Combines `Ws53OlsonFamily`, `Ws53SkipBound`, `Ws53Chebyshev30`, `Ws53SmallLoss`, and
`Ws53ClearingCore` to prove that for all `190000 ≤ N ≤ 2^35`, the total Olson clearing loss
is strictly below `11/4` and the reservoir sum is strictly below `2/3`, yielding exact
representation of every integer `1 ≤ k ≤ H_N - 11/4`.
-/

@[expose] public section

namespace Erdos308Ws53OlsonBudget

open Erdos308Ws53ClearingCore
open Erdos308Ws53Chebyshev30
open Erdos308Ws53SmallLoss
open Erdos308Ws53OlsonFamily
open Erdos308Ws53SkipBound

/-! ### Section 1: Elementary Real Analysis and Logarithm Helpers -/

private lemma log_le_of_anchor {x q lq_hi b : ℝ} (hx : 0 < x) (hq : 0 < q)
    (hlq : Real.log q ≤ lq_hi) (hb : lq_hi + (x / q - 1) ≤ b) :
    Real.log x ≤ b := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hq)
  rw [Real.log_div hx.ne' hq.ne'] at h1
  linarith

private lemma log_8_5_le : Real.log ((8 : ℝ) / 5) ≤ (4700037 : ℝ) / 10000000 := by
  rw [Real.log_div (by norm_num) (by norm_num),
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]

private lemma log_25_16_le : Real.log ((25 : ℝ) / 16) ≤ (4462872 : ℝ) / 10000000 := by
  rw [Real.log_div (by norm_num) (by norm_num),
      show (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num,
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
  push_cast
  linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]

private lemma log_3_2_le : Real.log ((3 : ℝ) / 2) ≤ (4054652 : ℝ) / 10000000 := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

private lemma log_40_27_le : Real.log ((40 : ℝ) / 27) ≤ (3930426 : ℝ) / 10000000 := by
  rw [Real.log_div (by norm_num) (by norm_num),
      show (40 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * 5 by norm_num,
      show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]

private lemma log_36_25_le : Real.log ((36 : ℝ) / 25) ≤ (3646432 : ℝ) / 10000000 := by
  rw [Real.log_div (by norm_num) (by norm_num),
      show (36 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (3 : ℝ) ^ (2 : ℕ) by norm_num,
      show (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]

private lemma log_pow2_ge (k : ℕ) :
    (k : ℝ) * 0.6931471803 ≤ Real.log (((2 ^ k : ℕ) : ℝ)) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg k)

private lemma log_pow2_le (k : ℕ) :
    Real.log (((2 ^ k : ℕ) : ℝ)) ≤ (k : ℝ) * 0.6931471808 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg k)

private lemma rpow_one_third_ge {x r : ℝ} (hx : 0 ≤ x) (_hr : 0 ≤ r) (hpow : r ^ 3 ≤ x) :
    r ≤ x ^ ((1 : ℝ) / 3) := by
  have h1 : r ^ 3 ≤ (x ^ ((1 : ℝ) / 3)) ^ 3 := by
    rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hx]
    norm_num
    exact hpow
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (Real.rpow_nonneg hx _) h1

private lemma rpow_one_fourth_ge {x r : ℝ} (hx : 0 ≤ x) (_hr : 0 ≤ r) (hpow : r ^ 4 ≤ x) :
    r ≤ x ^ ((1 : ℝ) / 4) := by
  have h1 : r ^ 4 ≤ (x ^ ((1 : ℝ) / 4)) ^ 4 := by
    rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hx]
    norm_num
    exact hpow
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Real.rpow_nonneg hx _) h1

private lemma rpow_five_twelfths_ge {x r : ℝ} (hx : 0 ≤ x) (_hr : 0 ≤ r)
    (hpow : r ^ 12 ≤ x ^ 5) : r ≤ x ^ ((5 : ℝ) / 12) := by
  have h1 : r ^ 12 ≤ (x ^ ((5 : ℝ) / 12)) ^ 12 := by
    rw [← Real.rpow_natCast (x ^ ((5 : ℝ) / 12)), ← Real.rpow_mul hx]
    norm_num
    exact hpow
  exact le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (Real.rpow_nonneg hx _) h1

private lemma neg_log_one_sub_le_quad {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -Real.log (1 - u) ≤ u * (2 - u) / (2 * (1 - u)) := by
  let φ : ℝ → ℝ := fun t => t * (2 - t) / (2 * (1 - t)) + Real.log (1 - t)
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt φ (t ^ 2 / (2 * (1 - t) ^ 2)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hden : 2 * (1 - t) ≠ 0 := by linarith [ht.2]
    have h1sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
    have h2sub : HasDerivAt (fun s : ℝ => 2 - s) (-1) t :=
      ((hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hnum : HasDerivAt (fun s : ℝ => s * (2 - s)) (2 - 2 * t) t :=
      ((hasDerivAt_id' t).fun_mul h2sub).congr_deriv (by ring)
    have hdenom : HasDerivAt (fun s : ℝ => 2 * (1 - s)) (-2) t :=
      (h1sub.const_mul 2).congr_deriv (by ring)
    have hfrac := hnum.fun_div hdenom hden
    have hlog := h1sub.log h1t
    exact (hfrac.fun_add hlog).congr_deriv (by field_simp [h1t]; ring)
  have hmono : MonotoneOn φ (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (hderiv t ⟨le_of_lt ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [(hderiv t ⟨le_of_lt ht.1, ht.2⟩).deriv]
      positivity
  have hge := hmono (show (0 : ℝ) ∈ Set.Ico 0 1 by simp) ⟨hu0, hu1⟩ hu0
  have h0 : φ 0 = 0 := by simp [φ]
  dsimp only [φ] at hge h0
  linarith

private lemma neg_log_one_sub_div_mono :
    MonotoneOn (fun u : ℝ => -Real.log (1 - u) / u) (Set.Ioo 0 1) := by
  let ψ : ℝ → ℝ := fun u => -Real.log (1 - u) / u
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt ψ ((u / (1 - u) + Real.log (1 - u)) / u ^ 2) u := by
    intro u hu
    have hu_ne : u ≠ 0 := ne_of_gt hu.1
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have h1sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).congr_deriv (by ring)
    have hnum : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (1 / (1 - u)) u :=
      (h1sub.log h1u).fun_neg.congr_deriv (by ring)
    exact (hnum.fun_div (hasDerivAt_id' u) hu_ne).congr_deriv (by field_simp [hu_ne, h1u]; ring)
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  · exact fun u hu => (hderiv u (by rwa [interior_Ioo] at hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    rw [(hderiv u hu).deriv]
    have h1u_pos : 0 < 1 - u := by linarith [hu.2]
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1u_pos)
    rw [Real.log_div one_ne_zero h1u_pos.ne', Real.log_one, zero_sub] at hlog
    have hsub : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp [h1u_pos.ne']; ring
    have hnum_nn : 0 ≤ u / (1 - u) + Real.log (1 - u) := by linarith
    exact div_nonneg hnum_nn (sq_nonneg u)

private lemma sqrt_div_log_mono :
    MonotoneOn (fun t : ℝ => Real.sqrt t / Real.log t) (Set.Ici 8) := by
  have hlog_ge : ∀ t ∈ Set.Ici (8 : ℝ), 2 < Real.log t := by
    intro t ht
    have h8 : Real.log 8 ≤ Real.log t := Real.log_le_log (by norm_num) ht
    have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_gt_d9]
  have hderiv : ∀ t ∈ Set.Ici (8 : ℝ),
      HasDerivAt (fun s : ℝ => Real.sqrt s / Real.log s)
        ((Real.log t - 2) / (2 * Real.sqrt t * (Real.log t) ^ 2)) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [Set.mem_Ici.mp ht]
    have hlt_pos : 0 < Real.log t := by linarith [hlog_ge t ht]
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hq := (Real.hasDerivAt_sqrt ht_pos.ne').fun_div (Real.hasDerivAt_log ht_pos.ne') hlt_pos.ne'
    have hsq2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
    exact hq.congr_deriv (by field_simp [ht_pos.ne', hlt_pos.ne', hsq_pos.ne']; nlinarith [hsq2])
  apply monotoneOn_of_deriv_nonneg (convex_Ici 8)
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · exact fun t ht =>
      (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht_mem : t ∈ Set.Ici (8 : ℝ) := interior_subset ht
    rw [(hderiv t ht_mem).deriv]
    have hlt : 2 < Real.log t := hlog_ge t ht_mem
    have hsq : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    exact div_nonneg (by linarith) (by positivity)

private lemma log_div_self_anti :
    AntitoneOn (fun t : ℝ => Real.log t / t) (Set.Ici 3) := by
  have hderiv : ∀ t ∈ Set.Ici (3 : ℝ),
      HasDerivAt (fun s : ℝ => Real.log s / s) ((1 - Real.log t) / t ^ 2) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [Set.mem_Ici.mp ht]
    have hq := (Real.hasDerivAt_log ht_pos.ne').fun_div (hasDerivAt_id' t) ht_pos.ne'
    exact hq.congr_deriv (by field_simp [ht_pos.ne'])
  apply antitoneOn_of_deriv_nonpos (convex_Ici 3)
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · exact fun t ht =>
      (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht_mem : t ∈ Set.Ici (3 : ℝ) := interior_subset ht
    rw [(hderiv t ht_mem).deriv]
    have hlt : Real.log 3 ≤ Real.log t := Real.log_le_log (by norm_num) ht_mem
    have hnum : 1 - Real.log t ≤ 0 := by linarith [Real.log_three_gt_d9]
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg t)

private lemma log_pow4_div_self_anti :
    AntitoneOn (fun t : ℝ => (Real.log t) ^ 4 / t) (Set.Ici 64) := by
  have hlog_ge : ∀ t ∈ Set.Ici (64 : ℝ), 4 ≤ Real.log t := by
    intro t ht
    have h64 : Real.log 64 ≤ Real.log t := Real.log_le_log (by norm_num) ht
    have hlog64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_gt_d9]
  have hderiv : ∀ t ∈ Set.Ici (64 : ℝ),
      HasDerivAt (fun s : ℝ => (Real.log s) ^ 4 / s)
        ((Real.log t) ^ 3 * (4 - Real.log t) / t ^ 2) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [Set.mem_Ici.mp ht]
    have hnum : HasDerivAt (fun s : ℝ => (Real.log s) ^ 4) (4 * (Real.log t) ^ 3 * t⁻¹) t :=
      ((Real.hasDerivAt_log ht_pos.ne').pow 4).congr_deriv (by ring)
    have hq := hnum.fun_div (hasDerivAt_id' t) ht_pos.ne'
    exact hq.congr_deriv (by field_simp [ht_pos.ne'])
  apply antitoneOn_of_deriv_nonpos (convex_Ici 64)
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · exact fun t ht =>
      (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht_mem : t ∈ Set.Ici (64 : ℝ) := interior_subset ht
    rw [(hderiv t ht_mem).deriv]
    have hlt : 4 ≤ Real.log t := hlog_ge t ht_mem
    have hnum : (Real.log t) ^ 3 * (4 - Real.log t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg t)

private lemma x_log_x_sub_x_add_one_mono :
    MonotoneOn (fun x : ℝ => x * Real.log x - x + 1) (Set.Ici 1) := by
  have hderiv : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun s : ℝ => s * Real.log s - s + 1) (Real.log x) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [Set.mem_Ici.mp hx]
    have h1 := ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx_pos.ne')).fun_sub (hasDerivAt_id' x)
    have h2 := h1.fun_add (hasDerivAt_const x (1 : ℝ))
    exact h2.congr_deriv (by field_simp [hx_pos.ne']; ring)
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  · exact fun x hx =>
      (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx_mem : x ∈ Set.Ici (1 : ℝ) := interior_subset hx
    rw [(hderiv x hx_mem).deriv]
    exact Real.log_nonneg hx_mem

/-! ### Section 2: Monotone Linear Chebyshev Bounds -/

private lemma theta_le_linear_of_ge {x₀ : ℕ} {lx_hi c_hi : ℝ}
    (hx₀ : 64 ≤ x₀) (hlx : Real.log (x₀ : ℝ) ≤ lx_hi)
    (hc : (25578 / 21875 : ℝ) * 0.92130 + ((1 / 10 : ℝ) * lx_hi ^ 4 + 16) / (x₀ : ℝ) ≤ c_hi) :
    ∀ n : ℕ, x₀ ≤ n → Chebyshev.theta (n : ℝ) ≤ c_hi * (n : ℝ) := by
  intro n hn
  have hx₀R : (64 : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast hx₀
  have hnR : (x₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx₀_pos : (0 : ℝ) < (x₀ : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hboot := theta_upper_boot (n : ℝ) (by linarith)
  have hA : (25578 / 21875 : ℝ) * A_cheb ≤ (25578 / 21875 : ℝ) * 0.92130 :=
    mul_le_mul_of_nonneg_left A_cheb_bounds.2.le (by norm_num)
  have hanti : (Real.log (n : ℝ)) ^ 4 / (n : ℝ) ≤ (Real.log (x₀ : ℝ)) ^ 4 / (x₀ : ℝ) :=
    log_pow4_div_self_anti hx₀R (le_trans hx₀R hnR) hnR
  have hlogx₀_nn : 0 ≤ Real.log (x₀ : ℝ) := Real.log_nonneg (by linarith)
  have hlx_pow4 : (Real.log (x₀ : ℝ)) ^ 4 ≤ lx_hi ^ 4 :=
    pow_le_pow_left₀ hlogx₀_nn hlx 4
  have h16 : (16 : ℝ) / (n : ℝ) ≤ 16 / (x₀ : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hx₀_pos hnR
  have hdiv : ((1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ 4 + 16) / (n : ℝ) ≤
      ((1 / 10 : ℝ) * lx_hi ^ 4 + 16) / (x₀ : ℝ) := by
    have hL : ((1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ 4 + 16) / (n : ℝ) =
        (1 / 10 : ℝ) * ((Real.log (n : ℝ)) ^ 4 / (n : ℝ)) + 16 / (n : ℝ) := by ring
    have hR : ((1 / 10 : ℝ) * lx_hi ^ 4 + 16) / (x₀ : ℝ) =
        (1 / 10 : ℝ) * (lx_hi ^ 4 / (x₀ : ℝ)) + 16 / (x₀ : ℝ) := by ring
    rw [hL, hR]
    have hpow_div : (Real.log (x₀ : ℝ)) ^ 4 / (x₀ : ℝ) ≤ lx_hi ^ 4 / (x₀ : ℝ) :=
      div_le_div_of_nonneg_right hlx_pow4 hx₀_pos.le
    linarith
  have herr : (1 / 10 : ℝ) * (Real.log (n : ℝ)) ^ 4 + 16 ≤
      (((1 / 10 : ℝ) * lx_hi ^ 4 + 16) / (x₀ : ℝ)) * (n : ℝ) := by
    exact (div_le_iff₀ hn_pos).mp hdiv
  nlinarith

private lemma linear_le_theta_of_ge {x₀ : ℕ} {s_lo lx_hi c_lo : ℝ}
    (hx₀ : 30 ≤ x₀) (hs_pos : 0 < s_lo) (hs_sq : s_lo ^ 2 ≤ (x₀ : ℝ))
    (hlx : Real.log (x₀ : ℝ) ≤ lx_hi)
    (hc : c_lo ≤ 0.92129 - (1.6 / s_lo + (5 * lx_hi + 25) / (x₀ : ℝ))) :
    ∀ n : ℕ, x₀ ≤ n → c_lo * (n : ℝ) ≤ Chebyshev.theta (n : ℝ) := by
  intro n hn
  have hx₀R : (30 : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast hx₀
  have hnR : (x₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx₀_pos : (0 : ℝ) < (x₀ : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlow := theta_lower (n : ℝ) (by linarith)
  have hA : (0.92129 : ℝ) ≤ A_cheb := A_cheb_bounds.1.le
  have hsq_ge : s_lo ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt hs_pos.le hn_pos.le]
    linarith
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (1 / s_lo) * (n : ℝ) := by
    have h1 : Real.sqrt (n : ℝ) * s_lo ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_left hsq_ge (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hn_pos.le] at h1
    have h2 : Real.sqrt (n : ℝ) ≤ (n : ℝ) / s_lo := (le_div_iff₀ hs_pos).mpr h1
    linarith [show (1 / s_lo) * (n : ℝ) = (n : ℝ) / s_lo by ring]
  have hanti : Real.log (n : ℝ) / (n : ℝ) ≤ Real.log (x₀ : ℝ) / (x₀ : ℝ) :=
    log_div_self_anti (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hnR
  have hlog_le : Real.log (n : ℝ) ≤ (lx_hi / (x₀ : ℝ)) * (n : ℝ) := by
    have h1 : Real.log (n : ℝ) / (n : ℝ) ≤ lx_hi / (x₀ : ℝ) :=
      le_trans hanti (div_le_div_of_nonneg_right hlx hx₀_pos.le)
    exact (div_le_iff₀ hn_pos).mp h1
  have h25_le : (25 : ℝ) ≤ (25 / (x₀ : ℝ)) * (n : ℝ) := by
    have h1 : (25 : ℝ) / (n : ℝ) ≤ 25 / (x₀ : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hx₀_pos hnR
    exact (div_le_iff₀ hn_pos).mp h1
  have hcomb : 1.6 * Real.sqrt (n : ℝ) + 5 * Real.log (n : ℝ) + 25 ≤
      (1.6 / s_lo + (5 * lx_hi + 25) / (x₀ : ℝ)) * (n : ℝ) := by
    have hr : (1.6 / s_lo + (5 * lx_hi + 25) / (x₀ : ℝ)) * (n : ℝ) =
        1.6 * ((1 / s_lo) * (n : ℝ)) + 5 * ((lx_hi / (x₀ : ℝ)) * (n : ℝ)) +
        (25 / (x₀ : ℝ)) * (n : ℝ) := by ring
    linarith
  nlinarith

/-! ### Section 3: Zero-Integral `R_large_olson` Upper Bound -/

private lemma sum_Ico_succ_sub_local (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (g (n + 1) - g n) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]; ring

private lemma sum_Ico_nat_mul_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (a : ℝ) * f a + ∑ n ∈ Finset.Ico a b, (n : ℝ) * (f (n + 1) - f n) =
      (b : ℝ) * f b - ∑ n ∈ Finset.Ioc a b, f n := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [Finset.sum_Ico_succ_top hk, hIoc, Finset.sum_insert (by simp)]
    push_cast
    linarith

private lemma olson_v_mvt_step {y n : ℕ} {V : ℝ} (hn : 1 ≤ n) (hny : n + 1 ≤ y)
    (hV_pos : 0 < V) (hV_lt : V < 1) :
    -Real.log (1 - V * ((n : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2)) / (n : ℝ) ≤
      (V * (((n + 1 : ℕ) : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2) -
        Real.log (1 - V * (((n + 1 : ℕ) : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2))) / 3 -
      (V * ((n : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2) -
        Real.log (1 - V * ((n : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2))) / 3 := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_le_y : ((n + 1 : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hny
  set c_v : ℝ := V / (y : ℝ) ^ ((3 : ℝ) / 2)
  have hcv_pos : 0 < c_v := div_pos hV_pos (Real.rpow_pos_of_pos hy_pos _)
  let v : ℝ → ℝ := fun t => c_v * t ^ ((3 : ℝ) / 2)
  let G : ℝ → ℝ := fun t => (v t - Real.log (1 - v t)) / 3
  have hv_eq : ∀ t : ℝ, 0 ≤ t → V * (t / (y : ℝ)) ^ ((3 : ℝ) / 2) = v t := by
    intro t ht
    dsimp only [v, c_v]
    rw [Real.div_rpow ht hy_pos.le]
    ring
  have hv_lt1 : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), v t < 1 := by
    intro t ht
    have ht_nn : 0 ≤ t := by linarith [ht.1]
    rw [← hv_eq t ht_nn]
    have hty : t / (y : ℝ) ≤ 1 := (div_le_one hy_pos).mpr (le_trans ht.2 hn1_le_y)
    have hrpow : (t / (y : ℝ)) ^ ((3 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one (div_nonneg ht_nn hy_pos.le) hty (by norm_num)
    nlinarith
  have hv_pos : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), 0 < v t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    exact mul_pos hcv_pos (Real.rpow_pos_of_pos ht_pos _)
  have hG_deriv : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt G (c_v / 2 * Real.sqrt t * (1 + 1 / (1 - v t))) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1v_pos : 0 < 1 - v t := by linarith [hv_lt1 t ht]
    have hv_d : HasDerivAt v (c_v * ((3 : ℝ) / 2) * Real.sqrt t) t := by
      have h1 := (Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (Or.inl ht_pos.ne')).const_mul c_v
      exact h1.congr_deriv (by
        rw [show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]
        ring)
    have hlog_d : HasDerivAt (fun s => Real.log (1 - v s))
        (-(c_v * ((3 : ℝ) / 2) * Real.sqrt t) / (1 - v t)) t := by
      have hsub : HasDerivAt (fun s => 1 - v s) (-(c_v * ((3 : ℝ) / 2) * Real.sqrt t)) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub hv_d).congr_deriv (by ring)
      exact hsub.log h1v_pos.ne'
    have hcomb := (hv_d.fun_sub hlog_d).div_const 3
    exact hcomb.congr_deriv (by field_simp [h1v_pos.ne']; ring)
  have hlt_ab : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn G (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
    fun t ht => (hG_deriv t ht).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt G (c_v / 2 * Real.sqrt t * (1 + 1 / (1 - v t))) t :=
    fun t ht => hG_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope G _ hlt_ab hcont hdiff
  have hstep_eq : G ((n + 1 : ℕ) : ℝ) - G (n : ℝ) =
      c_v / 2 * Real.sqrt ξ * (1 + 1 / (1 - v ξ)) := by
    have hden : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hden, div_one] at hξ_eq
    linarith
  -- Monotonicity of G'(t) from n to ξ:
  have hξ_ge : (n : ℝ) ≤ ξ := le_of_lt hξ_mem.1
  have hξ_cc : ξ ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) := ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
  have hn_cc : (n : ℝ) ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) := ⟨le_rfl, le_of_lt hlt_ab⟩
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ξ := Real.sqrt_le_sqrt hξ_ge
  have hv_le : v (n : ℝ) ≤ v ξ := by
    dsimp only [v]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hn_pos.le hξ_ge (by norm_num)) hcv_pos.le
  have h1v_pos_ξ : 0 < 1 - v ξ := by linarith [hv_lt1 ξ hξ_cc]
  have h1v_pos_n : 0 < 1 - v (n : ℝ) := by linarith [hv_lt1 (n : ℝ) hn_cc]
  have hinv_le : 1 + 1 / (1 - v (n : ℝ)) ≤ 1 + 1 / (1 - v ξ) := by
    linarith [one_div_le_one_div_of_le h1v_pos_ξ (by linarith : 1 - v ξ ≤ 1 - v (n : ℝ))]
  have hG'_ge : c_v / 2 * Real.sqrt (n : ℝ) * (1 + 1 / (1 - v (n : ℝ))) ≤
      c_v / 2 * Real.sqrt ξ * (1 + 1 / (1 - v ξ)) := by
    have h1 : c_v / 2 * Real.sqrt (n : ℝ) ≤ c_v / 2 * Real.sqrt ξ :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    exact mul_le_mul h1 hinv_le (by positivity) (by positivity)
  -- Compare -log(1 - v(n)) / n against G'(n):
  have hquad := neg_log_one_sub_le_quad (hv_pos (n : ℝ) hn_cc).le (hv_lt1 (n : ℝ) hn_cc)
  have hvn_eq : v (n : ℝ) = c_v * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    dsimp only [v]
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hn_pos,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hG'_eq : v (n : ℝ) * (2 - v (n : ℝ)) / (2 * (1 - v (n : ℝ))) / (n : ℝ) =
      c_v / 2 * Real.sqrt (n : ℝ) * (1 + 1 / (1 - v (n : ℝ))) := by
    have h2 : 1 + 1 / (1 - v (n : ℝ)) = (2 - v (n : ℝ)) / (1 - v (n : ℝ)) := by
      field_simp [h1v_pos_n.ne']; ring
    rw [h2, hvn_eq]
    field_simp [hn_pos.ne', h1v_pos_n.ne']
  have hdom : -Real.log (1 - v (n : ℝ)) / (n : ℝ) ≤
      c_v / 2 * Real.sqrt (n : ℝ) * (1 + 1 / (1 - v (n : ℝ))) := by
    rw [← hG'_eq]
    exact div_le_div_of_nonneg_right hquad hn_pos.le
  rw [hv_eq (n : ℝ) hn_pos.le, hv_eq ((n + 1 : ℕ) : ℝ) (by positivity)]
  change -Real.log (1 - v (n : ℝ)) / (n : ℝ) ≤ G ((n + 1 : ℕ) : ℝ) - G (n : ℝ)
  linarith

private lemma olson_large_sum_le {N y : ℕ} {V c_hi c_lo : ℝ}
    (hsq_ge : 64 ≤ Nat.sqrt N) (hsq_lt_y : Nat.sqrt N < y)
    (hV_pos : 0 < V) (hV_lt : V < 1)
    (hclo_nn : 0 ≤ c_lo)
    (h_hi : Chebyshev.theta (y : ℝ) ≤ c_hi * (y : ℝ))
    (h_lo : ∀ n ∈ Finset.Icc (Nat.sqrt N) y, c_lo * (n : ℝ) ≤ Chebyshev.theta (n : ℝ))
    (hV_bound : ∀ p, p.Prime → Nat.sqrt N < p → p ≤ y →
      (smallK p : ℝ) / ((N / p : ℕ) : ℝ) ≤ V * ((p : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2))
    (hy_olson : ∀ p, p.Prime → Nat.sqrt N < p → p ≤ y → smallK p + 1 ≤ N / p) :
    ∑ p ∈ (Finset.Ioc (Nat.sqrt N) y).filter Nat.Prime,
      (1 / (p : ℝ)) * Real.log (((N / p : ℕ) : ℝ) / ((N / p - smallK p : ℕ) : ℝ)) ≤
      (c_hi - c_lo) * (-Real.log (1 - V)) / Real.log (y : ℝ) +
      c_lo * ((V - Real.log (1 - V)) / 3 + (-Real.log (1 - V)) / (y : ℝ)) /
        Real.log ((Nat.sqrt N : ℕ) : ℝ) := by
  set a : ℕ := Nat.sqrt N
  have hab : a ≤ y := le_of_lt hsq_lt_y
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hla_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  let v : ℕ → ℝ := fun n => V * ((n : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2)
  let f : ℕ → ℝ := fun n => -Real.log (1 - v n) / ((n : ℝ) * Real.log (n : ℝ))
  have hv_lt1 : ∀ n ∈ Finset.Icc a y, v n < 1 := by
    intro n hn
    have hny : (n : ℝ) / (y : ℝ) ≤ 1 :=
      (div_le_one hy_pos).mpr (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
    have hrpow : ((n : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one (by positivity) hny (by norm_num)
    dsimp only [v]
    nlinarith
  have hv_pos : ∀ n ∈ Finset.Icc a y, 0 < v n := by
    intro n hn
    have hna : a ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact mul_pos hV_pos (Real.rpow_pos_of_pos (div_pos hn_pos hy_pos) _)
  -- Step 1: bound each prime term by f p * log p.
  have hstep1 :
      ∑ p ∈ (Finset.Ioc a y).filter Nat.Prime,
        (1 / (p : ℝ)) * Real.log (((N / p : ℕ) : ℝ) / ((N / p - smallK p : ℕ) : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc a y).filter Nat.Prime, f p * Real.log (p : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp_mem
    rcases Finset.mem_filter.mp hp_mem with ⟨hp_Ioc, hp⟩
    rcases Finset.mem_Ioc.mp hp_Ioc with ⟨hp_gt, hpy⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hK_le : smallK p + 1 ≤ N / p := hy_olson p hp hp_gt hpy
    have hNp_pos : (0 : ℝ) < ((N / p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / p)
    have hsub_pos : (0 : ℝ) < ((N / p - smallK p : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < N / p - smallK p)
    have hratio : ((N / p - smallK p : ℕ) : ℝ) / ((N / p : ℕ) : ℝ) =
        1 - (smallK p : ℝ) / ((N / p : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      field_simp [hNp_pos.ne']
    have hlog_eq : Real.log (((N / p : ℕ) : ℝ) / ((N / p - smallK p : ℕ) : ℝ)) =
        -Real.log (1 - (smallK p : ℝ) / ((N / p : ℕ) : ℝ)) := by
      rw [← hratio, Real.log_div hsub_pos.ne' hNp_pos.ne', Real.log_div hNp_pos.ne' hsub_pos.ne']
      ring
    have hvp_lt1 : v p < 1 := hv_lt1 p (Finset.mem_Icc.mpr ⟨le_of_lt hp_gt, hpy⟩)
    have h1vp_pos : 0 < 1 - v p := by linarith
    have hV_p := hV_bound p hp hp_gt hpy
    have hlog_le : -Real.log (1 - (smallK p : ℝ) / ((N / p : ℕ) : ℝ)) ≤ -Real.log (1 - v p) := by
      have h1 : Real.log (1 - v p) ≤ Real.log (1 - (smallK p : ℝ) / ((N / p : ℕ) : ℝ)) :=
        Real.log_le_log h1vp_pos (by linarith)
      linarith
    have hmul_eq : f p * Real.log (p : ℝ) = (1 / (p : ℝ)) * (-Real.log (1 - v p)) := by
      dsimp only [f]
      field_simp [hp_pos.ne', hlp_pos.ne']
    rw [hlog_eq, hmul_eq]
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  -- Step 2: check f is nonnegative at a and monotone on Ico a y.
  have hf_nn : 0 ≤ f a := by
    dsimp only [f]
    have hva_pos : 0 < v a := hv_pos a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    have hva_lt1 : v a < 1 := hv_lt1 a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    have hlog_np : Real.log (1 - v a) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    exact div_nonneg (by linarith) (by positivity)
  have hf_mono : ∀ n ∈ Finset.Ico a y, f n ≤ f (n + 1) := by
    intro n hn
    rcases Finset.mem_Ico.mp hn with ⟨han, hny⟩
    have hfac : ∀ m ∈ Finset.Icc a y,
        f m = (-Real.log (1 - v m) / v m) * (V / (y : ℝ) ^ ((3 : ℝ) / 2)) *
          (Real.sqrt (m : ℝ) / Real.log (m : ℝ)) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (by omega : 0 < m)
      have hlm_pos : 0 < Real.log (m : ℝ) := by
        have := (Finset.mem_Icc.mp hm).1; exact Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      have hvm_ne : v m ≠ 0 := (hv_pos m hm).ne'
      have hvm_eq : v m = (V / (y : ℝ) ^ ((3 : ℝ) / 2)) * ((m : ℝ) * Real.sqrt (m : ℝ)) := by
        dsimp only [v]
        rw [Real.div_rpow hm_pos.le hy_pos.le,
            show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hm_pos,
            Real.rpow_one, ← Real.sqrt_eq_rpow]
        ring
      have hy32_ne : (y : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy_pos _).ne'
      dsimp only [f]
      field_simp [hvm_ne, hm_pos.ne', hlm_pos.ne', hy32_ne]
      rw [hvm_eq]
      field_simp [hy32_ne]
    have hn_cc : n ∈ Finset.Icc a y := Finset.mem_Icc.mpr ⟨han, le_of_lt hny⟩
    have hn1_cc : n + 1 ∈ Finset.Icc a y := Finset.mem_Icc.mpr ⟨by omega, hny⟩
    rw [hfac n hn_cc, hfac (n + 1) hn1_cc]
    have hvn_oo : v n ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv_pos n hn_cc, hv_lt1 n hn_cc⟩
    have hvn1_oo : v (n + 1) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv_pos (n + 1) hn1_cc, hv_lt1 (n + 1) hn1_cc⟩
    have hv_le : v n ≤ v (n + 1) := by
      dsimp only [v]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) hV_pos.le
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hy_pos.le
    have h1 : -Real.log (1 - v n) / v n ≤ -Real.log (1 - v (n + 1)) / v (n + 1) :=
      neg_log_one_sub_div_mono hvn_oo hvn1_oo hv_le
    have h1_nn : 0 ≤ -Real.log (1 - v n) / v n := by
      have hlog_np : Real.log (1 - v n) ≤ 0 := Real.log_nonpos (by linarith [hvn_oo.2]) (by linarith [hvn_oo.1])
      exact div_nonneg (by linarith) hvn_oo.1.le
    have h2 : Real.sqrt (n : ℝ) / Real.log (n : ℝ) ≤
        Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
      apply sqrt_div_log_mono
      · show (8 : ℝ) ≤ (n : ℝ); exact_mod_cast (by omega : 8 ≤ n)
      · show (8 : ℝ) ≤ ((n + 1 : ℕ) : ℝ); exact_mod_cast (by omega : 8 ≤ n + 1)
      · exact_mod_cast Nat.le_succ n
    have h2_nn : 0 ≤ Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
      have hlm_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      positivity
    have hcv_nn : 0 ≤ V / (y : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    have hprod1 : (-Real.log (1 - v n) / v n) * (V / (y : ℝ) ^ ((3 : ℝ) / 2)) ≤
        (-Real.log (1 - v (n + 1)) / v (n + 1)) * (V / (y : ℝ) ^ ((3 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_right h1 hcv_nn
    exact mul_le_mul hprod1 h2 h2_nn (mul_nonneg (le_trans h1_nn h1) hcv_nn)
  -- Step 3: Apply Abel summation and rewrite via sum_Ico_nat_mul_sub_succ.
  have habel := sum_primes_mul_log_Ioc_le hab hf_nn hf_mono h_hi h_lo
  have hab_id := sum_Ico_nat_mul_sub_succ f hab
  have hvy : v y = V := by
    dsimp only [v]
    rw [div_self hy_pos.ne', Real.one_rpow, mul_one]
  have hyfy : (y : ℝ) * f y = -Real.log (1 - V) / Real.log (y : ℝ) := by
    dsimp only [f]
    rw [hvy]
    field_simp [hy_pos.ne', hly_pos.ne']
  have habel_rw :
      c_hi * (y : ℝ) * f y - c_lo * (a : ℝ) * f a -
        c_lo * ∑ n ∈ Finset.Ico a y, (n : ℝ) * (f (n + 1) - f n) =
      (c_hi - c_lo) * (-Real.log (1 - V)) / Real.log (y : ℝ) +
        c_lo * ∑ n ∈ Finset.Ioc a y, f n := by
    have hsub : (c_lo * (a : ℝ) * f a + c_lo * ∑ n ∈ Finset.Ico a y, (n : ℝ) * (f (n + 1) - f n)) =
        c_lo * ((y : ℝ) * f y - ∑ n ∈ Finset.Ioc a y, f n) := by
      linarith [congrArg (c_lo * ·) hab_id]
    have h1 : (c_hi - c_lo) * ((y : ℝ) * f y) =
        (c_hi - c_lo) * (-Real.log (1 - V)) / Real.log (y : ℝ) := by
      rw [hyfy]; ring
    linarith
  -- Step 4: Bound ∑ n ∈ Ioc a y, f n using 1 / log a and the MVT telescoping sum.
  have hsum_f_le : ∑ n ∈ Finset.Ioc a y, f n ≤
      ((V - Real.log (1 - V)) / 3 + (-Real.log (1 - V)) / (y : ℝ)) / Real.log (a : ℝ) := by
    have hpull : ∑ n ∈ Finset.Ioc a y, f n ≤
        (∑ n ∈ Finset.Ioc a y, -Real.log (1 - v n) / (n : ℝ)) / Real.log (a : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro n hn
      rcases Finset.mem_Ioc.mp hn with ⟨han, hny⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hln_ge : Real.log (a : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log ha_pos (by exact_mod_cast le_of_lt han)
      have hv_n_pos : 0 < v n := hv_pos n (Finset.mem_Icc.mpr ⟨le_of_lt han, hny⟩)
      have hv_n_lt1 : v n < 1 := hv_lt1 n (Finset.mem_Icc.mpr ⟨le_of_lt han, hny⟩)
      have hnum_nn : 0 ≤ -Real.log (1 - v n) / (n : ℝ) := by
        have hlog_np : Real.log (1 - v n) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
        exact div_nonneg (by linarith) hn_pos.le
      dsimp only [f]
      rw [show -Real.log (1 - v n) / ((n : ℝ) * Real.log (n : ℝ)) =
          (-Real.log (1 - v n) / (n : ℝ)) / Real.log (n : ℝ) by ring]
      exact div_le_div_of_nonneg_left hnum_nn hla_pos hln_ge
    -- Split Ioc a y = insert y (Ico (a + 1) y).
    have hsplit : Finset.Ioc a y = insert y (Finset.Ico (a + 1) y) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hy_not_mem : y ∉ Finset.Ico (a + 1) y := by simp
    let Gnat : ℕ → ℝ := fun n => (v n - Real.log (1 - v n)) / 3
    have htele_step :
        ∑ n ∈ Finset.Ico (a + 1) y, -Real.log (1 - v n) / (n : ℝ) ≤
          ∑ n ∈ Finset.Ico (a + 1) y, (Gnat (n + 1) - Gnat n) := by
      apply Finset.sum_le_sum
      intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨hn_ge, hn_lt⟩
      exact olson_v_mvt_step (by omega) (by omega) hV_pos hV_lt
    have htele_eq : ∑ n ∈ Finset.Ico (a + 1) y, (Gnat (n + 1) - Gnat n) = Gnat y - Gnat (a + 1) :=
      sum_Ico_succ_sub_local Gnat (by omega)
    have hGa1_nn : 0 ≤ Gnat (a + 1) := by
      dsimp only [Gnat]
      have hmem : a + 1 ∈ Finset.Icc a y := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hv1_pos : 0 < v (a + 1) := hv_pos (a + 1) hmem
      have hv1_lt1 : v (a + 1) < 1 := hv_lt1 (a + 1) hmem
      have hlog_np : Real.log (1 - v (a + 1)) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      linarith
    have hGy : Gnat y = (V - Real.log (1 - V)) / 3 := by dsimp only [Gnat]; rw [hvy]
    have hsum_inner :
        ∑ n ∈ Finset.Ioc a y, -Real.log (1 - v n) / (n : ℝ) ≤
          (V - Real.log (1 - V)) / 3 + (-Real.log (1 - V)) / (y : ℝ) := by
      rw [hsplit, Finset.sum_insert hy_not_mem, hvy]
      linarith
    exact le_trans hpull (div_le_div_of_nonneg_right hsum_inner hla_pos.le)
  have hmul_lo := mul_le_mul_of_nonneg_left hsum_f_le hclo_nn
  have hring : c_lo * (((V - Real.log (1 - V)) / 3 + (-Real.log (1 - V)) / (y : ℝ)) /
      Real.log (a : ℝ)) =
      c_lo * ((V - Real.log (1 - V)) / 3 + (-Real.log (1 - V)) / (y : ℝ)) /
        Real.log (a : ℝ) := by ring
  linarith

/-! ### Section 4: `forbiddenPowSet` Bridge, `skipF` Rewrite, and `y` Properties -/

private lemma sum_core_forbiddenPowSet_le (N y : ℕ) (hN : 70000 ≤ N) (hy : y ≤ N) :
    ∑ n ∈ Erdos308Ws53ClearingCore.forbiddenPowSet N y, (1 : ℝ) / n ≤
      (Real.log (N : ℝ) / 3 + 1) / (3 * (N : ℝ) ^ ((1 : ℝ) / 3)) +
      (Real.log (N : ℝ) / 4 + 1) / (N : ℝ) ^ ((5 : ℝ) / 12) := by
  classical
  have hEq : Erdos308Ws53ClearingCore.forbiddenPowSet N y =
      (Finset.Icc 1 N).filter (fun n => ∃ q f, q.Prime ∧ 3 ≤ q ∧ q ≤ y ∧ 2 ≤ f ∧
        q ^ f ≤ N ∧ N < q ^ (f + 1) ∧ q ^ f ∣ n) := by
    ext n
    simp only [Erdos308Ws53ClearingCore.mem_forbiddenPowSet, Finset.mem_filter, Finset.mem_Icc,
      and_assoc]
  rw [hEq]
  exact Erdos308Ws53SmallLoss.sum_forbiddenPowSet_le N y hN hy

private lemma skipF_tail_eq {N y : ℕ} (hy : 3 ≤ y) (h4y : 4 * y ≤ N) :
    (skipF (Real.log (N : ℝ)) (Real.log ((N : ℝ) / (y : ℝ))) -
     skipF (Real.log (N : ℝ)) (Real.log ((4 : ℕ) : ℝ))) -
    (Real.log ((N : ℝ) / (y : ℝ)) - Real.log ((4 : ℕ) : ℝ)) * Real.log (Real.log (y : ℝ)) =
    Real.log (y : ℝ) *
      (((Real.log (N : ℝ) - Real.log (4 : ℝ)) / Real.log (y : ℝ)) *
        Real.log ((Real.log (N : ℝ) - Real.log (4 : ℝ)) / Real.log (y : ℝ)) -
        ((Real.log (N : ℝ) - Real.log (4 : ℝ)) / Real.log (y : ℝ)) + 1) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hNy : Real.log ((N : ℝ) / (y : ℝ)) = Real.log (N : ℝ) - Real.log (y : ℝ) :=
    Real.log_div hN_pos.ne' hy_pos.ne'
  have hA_pos : 0 < Real.log (N : ℝ) - Real.log (4 : ℝ) := by
    have h4N : (4 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 4 < N)
    linarith [Real.log_lt_log (by norm_num) h4N]
  have hlog_div : Real.log ((Real.log (N : ℝ) - Real.log (4 : ℝ)) / Real.log (y : ℝ)) =
      Real.log (Real.log (N : ℝ) - Real.log (4 : ℝ)) - Real.log (Real.log (y : ℝ)) :=
    Real.log_div hA_pos.ne' hly_pos.ne'
  simp only [skipF, Nat.cast_ofNat]
  rw [hNy, hlog_div]
  have hsimpl : Real.log (N : ℝ) - (Real.log (N : ℝ) - Real.log (y : ℝ)) = Real.log (y : ℝ) := by
    ring
  rw [hsimpl]
  field_simp [hly_pos.ne']
  ring

private lemma ratio_le_of_le_d {L L_lo d lm : ℝ} (hL : L_lo ≤ L) (hLd : d < L_lo) (hlm : lm ≤ d) :
    (L - lm) / (L - d) ≤ (L_lo - lm) / (L_lo - d) := by
  have h1 : 0 < L_lo - d := by linarith
  have h2 : 0 < L - d := by linarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

private lemma ratio_le_of_d_le {L L_hi d lm : ℝ} (hL : L ≤ L_hi) (hLd : d < L) (hlm : d ≤ lm) :
    (L - lm) / (L - d) ≤ (L_hi - lm) / (L_hi - d) := by
  have h1 : 0 < L - d := by linarith
  have h2 : 0 < L_hi - d := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-! ### Section 5: Generic Interval Certificate Theorem -/

private lemma olson_y_props
    {N N_lo Y_lo sq_lo : ℕ} {c V s_sq yN_hi lc_hi : ℝ}
    (hN_lo : N_lo ≤ N) (hN_lo_ge : 190000 ≤ N_lo)
    (hY_lo_ge : 1000 ≤ Y_lo) (hsq_lo_ge : 400 ≤ sq_lo)
    (hc_gt : 2 < c) (hV_pos : 0 < V) (hV_lt : V < 1)
    (hlc_hi : Real.log c ≤ lc_hi)
    (hY_lo_pow : (Y_lo : ℝ) ^ 3 * c ^ 2 ≤ (N_lo : ℝ) ^ 2)
    (hsq_lo_sq : sq_lo ^ 2 ≤ N_lo)
    (hs_sq_pos : 0 < s_sq) (hs_sq : s_sq ^ 2 ≤ (sq_lo : ℝ))
    (hyN_pos : 0 < yN_hi) (hyN_lt : yN_hi < 1) (hyN : 1 ≤ yN_hi ^ 3 * c ^ 2 * (N_lo : ℝ))
    (hV_cert : (2 / c) * (1 + 1 / (2 * s_sq)) / (1 - yN_hi) ≤ V)
    (hd_hi_lt : lc_hi + 3 / (2 * ((Y_lo : ℝ) - 1)) < 1.098612288) :
    let Y_r : ℝ := ((N : ℝ) / c) ^ ((2 : ℝ) / 3)
    let y : ℕ := ⌊Y_r⌋₊
    (Y_lo : ℝ) ≤ Y_r ∧ Y_lo ≤ y ∧ y ≤ N ∧ 4 * y ≤ N ∧ 10 ≤ N / (y + 1) ∧
    sq_lo ≤ Nat.sqrt N ∧ Nat.sqrt N < y ∧
    (∀ p, p.Prime → Nat.sqrt N < p → p ≤ y →
      (smallK p : ℝ) / ((N / p : ℕ) : ℝ) ≤ V * ((p : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2)) ∧
    (∀ p, p.Prime → Nat.sqrt N < p → p ≤ y → smallK p + 1 ≤ N / p) := by
  intro Y_r y
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_lo_pos : (0 : ℝ) < (N_lo : ℝ) := by exact_mod_cast (by omega : 0 < N_lo)
  have hN_lo_le_R : (N_lo : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_lo
  have hc_pos : 0 < c := by linarith
  have hYr_pos : 0 < Y_r := Real.rpow_pos_of_pos (div_pos hN_pos hc_pos) _
  have hYr_cube : Y_r ^ 3 = ((N : ℝ) / c) ^ 2 := by
    dsimp only [Y_r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hN_pos.le hc_pos.le)]
    norm_num
  have hY_lo_le_Yr : (Y_lo : ℝ) ≤ Y_r := by
    have h1 : (Y_lo : ℝ) ^ 3 ≤ Y_r ^ 3 := by
      rw [hYr_cube, div_pow, le_div_iff₀ (pow_pos hc_pos 2)]
      exact le_trans hY_lo_pow (pow_le_pow_left₀ hN_lo_pos.le hN_lo_le_R 2)
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hYr_pos.le h1
  have hY_lo_le_y : Y_lo ≤ y := Nat.le_floor hY_lo_le_Yr
  have hy_le_Yr : (y : ℝ) ≤ Y_r := Nat.floor_le hYr_pos.le
  have hYr_lt_y1 : Y_r < (y : ℝ) + 1 := Nat.lt_floor_add_one Y_r
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hYr_div_N : Y_r / (N : ℝ) ≤ yN_hi := by
    have hcube : (Y_r / (N : ℝ)) ^ 3 ≤ yN_hi ^ 3 := by
      rw [div_pow, hYr_cube, div_pow, div_le_iff₀ (pow_pos hN_pos 3)]
      have h2 : 1 ≤ yN_hi ^ 3 * c ^ 2 * (N : ℝ) := by
        have : yN_hi ^ 3 * c ^ 2 * (N_lo : ℝ) ≤ yN_hi ^ 3 * c ^ 2 * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hN_lo_le_R (by positivity)
        linarith
      rw [div_le_iff₀ (pow_pos hc_pos 2)]
      have : (N : ℝ) ^ 2 * 1 ≤ (N : ℝ) ^ 2 * (yN_hi ^ 3 * c ^ 2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hyN_pos.le hcube
  have hy_div_N : (y : ℝ) / (N : ℝ) ≤ yN_hi :=
    le_trans (div_le_div_of_nonneg_right hy_le_Yr hN_pos.le) hYr_div_N
  have hYr_le_N_div_20 : Y_r * 20 ≤ (N : ℝ) := by
    have hcube : (Y_r * 20) ^ 3 ≤ (N : ℝ) ^ 3 := by
      rw [mul_pow, hYr_cube, div_pow]
      have h1 : (N : ℝ) ^ 2 / c ^ 2 * 20 ^ 3 ≤ (N : ℝ) ^ 2 / 4 * 8000 := by
        have hc4 : (4 : ℝ) ≤ c ^ 2 := by nlinarith only [hc_gt]
        have hdiv : (N : ℝ) ^ 2 / c ^ 2 ≤ (N : ℝ) ^ 2 / 4 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hc4
        linarith
      have hN2000 : (2000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2000 ≤ N)
      have h2 : (N : ℝ) ^ 2 * 2000 ≤ (N : ℝ) ^ 2 * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hN2000 (sq_nonneg _)
      linarith [show (N : ℝ) ^ 2 * (N : ℝ) = (N : ℝ) ^ 3 by ring]
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hN_pos.le hcube
  have hy_le_N : y ≤ N := by
    have : (y : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have h4y_le_N : 4 * y ≤ N := by
    have : (4 : ℝ) * (y : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have h10_div : 10 ≤ N / (y + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos y)]
    have hy1_le : (10 : ℝ) * ((y + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      have h1 : (10 : ℝ) ≤ (Y_lo : ℝ) := by exact_mod_cast (by omega : 10 ≤ Y_lo)
      linarith
    exact_mod_cast hy1_le
  have hsq_lo_le : sq_lo ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by rw [← sq]; omega)
  have hsq_lt_y : Nat.sqrt N < y := by
    by_contra hge
    push Not at hge
    have h1 : (y : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have : (y : ℝ) ^ 2 ≤ (Nat.sqrt N : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hge 2
      have h2 : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
        exact_mod_cast (by rw [sq]; exact Nat.sqrt_le N)
      rw [Real.le_sqrt hy_pos.le hN_pos.le]; linarith
    have hYr_le_sq1 : Y_r < Real.sqrt (N : ℝ) + 1 := by linarith
    have hc_lt3 : c < 3 := by
      by_contra hc3
      push Not at hc3
      have : Real.log 3 ≤ Real.log c := Real.log_le_log (by norm_num) hc3
      have hY1_pos : (0 : ℝ) < (Y_lo : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (Y_lo : ℝ) := by exact_mod_cast (by omega : 2 ≤ Y_lo)
        linarith
      have : (0 : ℝ) < 3 / (2 * ((Y_lo : ℝ) - 1)) := by positivity
      linarith [Real.log_three_gt_d9]
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hN_pos.le]
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      linarith
    have h1_cube : Y_r ^ 3 ≤ (2 * Real.sqrt (N : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hYr_pos.le (by linarith) 3
    have h2_cube : (2 * Real.sqrt (N : ℝ)) ^ 3 = 8 * (N : ℝ) * Real.sqrt (N : ℝ) := by
      have hsq2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
      calc (2 * Real.sqrt (N : ℝ)) ^ 3 = 8 * Real.sqrt (N : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by ring
        _ = 8 * (N : ℝ) * Real.sqrt (N : ℝ) := by rw [hsq2]
    rw [hYr_cube, h2_cube] at h1_cube
    have hc9 : c ^ 2 ≤ 9 := by nlinarith only [hc_pos, hc_lt3]
    have hdiv9 : (N : ℝ) ^ 2 / 9 ≤ ((N : ℝ) / c) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hc_pos 2) hc9
    have hsq_le72 : Real.sqrt (N : ℝ) ≤ 72 := by
      have hN_le : (N : ℝ) ≤ 72 * Real.sqrt (N : ℝ) := by nlinarith only [hdiv9, h1_cube, hN_pos]
      have hsq2 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      nlinarith only [hN_le, hsq2, hsq_ge1]
    have hN_le5184 : (N : ℝ) ≤ 72 ^ 2 := by
      have hsq2 := Real.sq_sqrt hN_pos.le
      nlinarith only [hsq_le72, hsq2, hsq_ge1]
    have hN190 : (190000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 190000 ≤ N)
    linarith
  have hV_bound : ∀ p, p.Prime → Nat.sqrt N < p → p ≤ y →
      (smallK p : ℝ) / ((N / p : ℕ) : ℝ) ≤ V * ((p : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2) := by
    intro p hp hp_gt hpy
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hs_sq_le_sqp : s_sq ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt hs_sq_pos.le hp_pos.le]
      have : (sq_lo : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : sq_lo ≤ p)
      linarith
    have hK_le_R : (smallK p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) + 1 := by
      have hdef : smallK p = Nat.sqrt (4 * p - 4) + 1 := by
        unfold smallK
        have h3 : p ≠ 3 := by omega
        have h5 : p ≠ 5 := by omega
        simp [h3, h5]
      rw [hdef]; push_cast
      have hsq_nat : (Nat.sqrt (4 * p - 4) : ℝ) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hp_pos.le]
        have hnat : Nat.sqrt (4 * p - 4) ^ 2 ≤ 4 * p - 4 := by rw [sq]; exact Nat.sqrt_le _
        have : ((Nat.sqrt (4 * p - 4) ^ 2 : ℕ) : ℝ) ≤ ((4 * p : ℕ) : ℝ) := by
          exact_mod_cast le_trans hnat (Nat.sub_le _ _)
        push_cast at this; linarith
      have hle : (Nat.sqrt (4 * p - 4) : ℝ) ≤ 2 * Real.sqrt (p : ℝ) :=
        le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq_nat
      linarith
    have hK_fac : (smallK p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) * (1 + 1 / (2 * s_sq)) := by
      have hinv : (1 : ℝ) ≤ (2 * Real.sqrt (p : ℝ)) / (2 * s_sq) := by
        rw [one_le_div (by positivity)]; linarith
      have hr : 2 * Real.sqrt (p : ℝ) * (1 + 1 / (2 * s_sq)) =
          2 * Real.sqrt (p : ℝ) + (2 * Real.sqrt (p : ℝ)) / (2 * s_sq) := by ring
      linarith
    have hp_div_N : (p : ℝ) / (N : ℝ) ≤ yN_hi :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hpy) hN_pos.le) hy_div_N
    have hNp_lb : ((N : ℝ) / (p : ℝ)) * (1 - yN_hi) ≤ ((N / p : ℕ) : ℝ) := by
      have hmod : N < p * (N / p + 1) := by
        have hdm := Nat.div_add_mod N p
        have hlt := Nat.mod_lt N hp.pos
        nlinarith only [hdm, hlt]
      have hmodR : (N : ℝ) < (p : ℝ) * (((N / p : ℕ) : ℝ) + 1) := by exact_mod_cast hmod
      have h1 : (N : ℝ) / (p : ℝ) - 1 < ((N / p : ℕ) : ℝ) := by
        have := (div_lt_iff₀ hp_pos).mpr
          (by linarith : (N : ℝ) < (((N / p : ℕ) : ℝ) + 1) * (p : ℝ))
        linarith
      have h3 : ((N : ℝ) / (p : ℝ)) * (1 - yN_hi) =
          (N : ℝ) / (p : ℝ) - ((N : ℝ) / (p : ℝ)) * yN_hi := by ring
      have h4 : (1 : ℝ) ≤ (N : ℝ) / (p : ℝ) * yN_hi := by
        rw [show (N : ℝ) / (p : ℝ) * yN_hi = yN_hi * (N : ℝ) / (p : ℝ) by ring,
            one_le_div hp_pos]
        exact (div_le_iff₀ hN_pos).mp hp_div_N
      linarith
    have hNp_lb_pos : 0 < ((N : ℝ) / (p : ℝ)) * (1 - yN_hi) := by
      have : 0 < 1 - yN_hi := by linarith
      positivity
    have hstep_div : (smallK p : ℝ) / ((N / p : ℕ) : ℝ) ≤
        (2 * Real.sqrt (p : ℝ) * (1 + 1 / (2 * s_sq))) / (((N : ℝ) / (p : ℝ)) * (1 - yN_hi)) :=
      div_le_div₀ (by positivity) hK_fac hNp_lb_pos hNp_lb
    have hp32_eq : (p : ℝ) ^ ((3 : ℝ) / 2) = (p : ℝ) * Real.sqrt (p : ℝ) := by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hp_pos,
          Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hy32_le : (y : ℝ) ^ ((3 : ℝ) / 2) ≤ (N : ℝ) / c := by
      have h1 : (y : ℝ) ^ ((3 : ℝ) / 2) ≤ Y_r ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hy_pos.le hy_le_Yr (by norm_num)
      have h2 : Y_r ^ ((3 : ℝ) / 2) = (N : ℝ) / c := by
        dsimp only [Y_r]
        rw [← Real.rpow_mul (div_nonneg hN_pos.le hc_pos.le)]
        norm_num
      linarith
    have hpy32 : (p : ℝ) ^ ((3 : ℝ) / 2) / (N : ℝ) ≤
        (1 / c) * ((p : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2) := by
      rw [Real.div_rpow hp_pos.le hy_pos.le]
      have hinv : 1 / (N : ℝ) ≤ (1 / c) / (y : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [div_le_div_iff₀ hN_pos (Real.rpow_pos_of_pos hy_pos _)]
        have : (1 / c) * (N : ℝ) = (N : ℝ) / c := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hp_pos.le ((3 : ℝ) / 2))
      linarith [show (p : ℝ) ^ ((3 : ℝ) / 2) * (1 / (N : ℝ)) = (p : ℝ) ^ ((3 : ℝ) / 2) / (N : ℝ) by ring,
                show (p : ℝ) ^ ((3 : ℝ) / 2) * ((1 / c) / (y : ℝ) ^ ((3 : ℝ) / 2)) =
                  (1 / c) * ((p : ℝ) ^ ((3 : ℝ) / 2) / (y : ℝ) ^ ((3 : ℝ) / 2)) by ring]
    have halg : (2 * Real.sqrt (p : ℝ) * (1 + 1 / (2 * s_sq))) /
        (((N : ℝ) / (p : ℝ)) * (1 - yN_hi)) =
        2 * ((p : ℝ) ^ ((3 : ℝ) / 2) / (N : ℝ)) * ((1 + 1 / (2 * s_sq)) / (1 - yN_hi)) := by
      rw [hp32_eq]
      have h1yN : 1 - yN_hi ≠ 0 := by linarith
      field_simp [hp_pos.ne', hN_pos.ne', h1yN]
    have hcoeff_nn : 0 ≤ (1 + 1 / (2 * s_sq)) / (1 - yN_hi) := by
      have : 0 < 1 - yN_hi := by linarith
      positivity
    have hfinal : 2 * ((p : ℝ) ^ ((3 : ℝ) / 2) / (N : ℝ)) * ((1 + 1 / (2 * s_sq)) / (1 - yN_hi)) ≤
        ((2 / c) * (1 + 1 / (2 * s_sq)) / (1 - yN_hi)) * ((p : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2) := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpy32 (by norm_num : (0 : ℝ) ≤ 2)) hcoeff_nn
      linarith [show 2 * ((1 / c) * ((p : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2)) *
        ((1 + 1 / (2 * s_sq)) / (1 - yN_hi)) =
        ((2 / c) * (1 + 1 / (2 * s_sq)) / (1 - yN_hi)) * ((p : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2) by ring]
    have hV_mul := mul_le_mul_of_nonneg_right hV_cert
      (Real.rpow_nonneg (div_nonneg hp_pos.le hy_pos.le) ((3 : ℝ) / 2))
    linarith
  have hy_olson : ∀ p, p.Prime → Nat.sqrt N < p → p ≤ y → smallK p + 1 ≤ N / p := by
    intro p hp hp_gt hpy
    have h1 := hV_bound p hp hp_gt hpy
    have hpy_le1 : (p : ℝ) / (y : ℝ) ≤ 1 := (div_le_one hy_pos).mpr (by exact_mod_cast hpy)
    have hrpow : ((p : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one (by positivity) hpy_le1 (by norm_num)
    have hlt1 : (smallK p : ℝ) / ((N / p : ℕ) : ℝ) < 1 := by
      have hV1 : V * ((p : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2) ≤ V := by
        have := mul_le_mul_of_nonneg_left hrpow hV_pos.le
        linarith
      linarith
    have hNp_pos : 0 < N / p := Nat.div_pos (le_trans hpy hy_le_N) hp.pos
    have hK_lt : (smallK p : ℝ) < ((N / p : ℕ) : ℝ) :=
      (div_lt_one (by exact_mod_cast hNp_pos)).mp hlt1
    have hK_lt_nat : smallK p < N / p := by exact_mod_cast hK_lt
    omega
  exact ⟨hY_lo_le_Yr, hY_lo_le_y, hy_le_N, h4y_le_N, h10_div, hsq_lo_le, hsq_lt_y, hV_bound, hy_olson⟩

private lemma olson_E_skip_bound
    {N y : ℕ} {L_lo L_hi lc_lo d_hi c_hi_y c_lo_y r1 r2 r3 r4 lr1 lr2 lr3 lr4 : ℝ}
    (hN70 : 70000 ≤ N) (hy1000 : 1000 ≤ y) (h4y_le_N : 4 * y ≤ N) (h10_div : 10 ≤ N / (y + 1))
    (hc_hi_y_nn : 0 ≤ c_hi_y) (hc_lo_y_le : c_lo_y ≤ c_hi_y)
    (h_hi : ∀ n ∈ Finset.Icc y N, Chebyshev.theta (n : ℝ) ≤ c_hi_y * (n : ℝ))
    (h_lo : c_lo_y * (y : ℝ) ≤ Chebyshev.theta (y : ℝ))
    (hL_ge : L_lo ≤ Real.log (N : ℝ)) (hL_le_hi : Real.log (N : ℝ) ≤ L_hi)
    (hB_le_hi : Real.log (y : ℝ) ≤ (2 / 3 : ℝ) * (L_hi - lc_lo))
    (hB_ge_coupled : (2 / 3 : ℝ) * (Real.log (N : ℝ) - d_hi) ≤ Real.log (y : ℝ))
    (hd_lo : 0.6931471808 < d_hi) (hd_hi : d_hi < 1.098612288)
    (hL_lo_gt : 10 < L_lo)
    (hr1_cert : (3 / 2 : ℝ) * L_lo / (L_lo - d_hi) ≤ r1)
    (hr2_cert : (3 / 2 : ℝ) * (L_lo - 0.6931471803) / (L_lo - d_hi) ≤ r2)
    (hr3_cert : (3 / 2 : ℝ) * (L_hi - 1.098612288) / (L_hi - d_hi) ≤ r3)
    (hr4_cert : (3 / 2 : ℝ) * (L_hi - 2 * 0.6931471803) / (L_hi - d_hi) ≤ r4)
    (hlr1 : Real.log r1 ≤ lr1) (hlr2 : Real.log r2 ≤ lr2)
    (hlr3 : Real.log r3 ≤ lr3) (hlr4 : Real.log r4 ≤ lr4) :
    ∑ n ∈ skippedSet N y, (1 : ℝ) / n ≤
      c_hi_y * (lr1 + lr2 / 2 + lr3 / 3 + lr4 / 4 +
          ((2 / 3 : ℝ) * (L_hi - lc_lo)) * (r4 * lr4 - r4 + 1)) +
        (c_hi_y - c_lo_y) * ((1 / 3 : ℝ) * L_hi + (2 / 3 : ℝ) * d_hi + 65 / 100) /
          ((2 / 3 : ℝ) * (L_lo - d_hi)) := by
  set L : ℝ := Real.log (N : ℝ)
  set B : ℝ := Real.log (y : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hB_lo_pos : 0 < (2 / 3 : ℝ) * (L_lo - d_hi) := by linarith
  have hB_ge_lo : (2 / 3 : ℝ) * (L_lo - d_hi) ≤ B := by linarith
  have hB_pos : 0 < B := lt_of_lt_of_le hB_lo_pos hB_ge_lo
  have hraw := sum_skippedSet_le_explicit (N := N) (y := y) (M_cut := 4)
    (c_hi := c_hi_y) (c_lo := c_lo_y) hN70 (by omega) (by omega) (by omega) h10_div
    hc_hi_y_nn hc_lo_y_le h_hi h_lo
  have hratio_gen : ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
      Real.log ((N : ℝ) / (m : ℝ)) / B ≤ (3 / 2 : ℝ) * ((L - Real.log (m : ℝ)) / (L - d_hi)) := by
    intro m hm1 hm4
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [Real.log_div hN_pos.ne' hm_pos.ne']
    have hnum_nn : 0 ≤ L - Real.log (m : ℝ) := by
      have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : m ≤ N)
      linarith [Real.log_le_log hm_pos this]
    have hLd_pos : 0 < (2 / 3 : ℝ) * (L - d_hi) := lt_of_lt_of_le hB_lo_pos (by linarith)
    have hdiv := div_le_div_of_nonneg_left hnum_nn hLd_pos hB_ge_coupled
    have heq : (L - Real.log (m : ℝ)) / ((2 / 3 : ℝ) * (L - d_hi)) =
        (3 / 2 : ℝ) * ((L - Real.log (m : ℝ)) / (L - d_hi)) := by
      rw [div_mul_eq_div_div_swap]; ring
    linarith
  have hrat1 : Real.log ((N : ℝ) / (1 : ℝ)) / B ≤ r1 := by
    have h1 := hratio_gen 1 (by omega) (by omega)
    simp only [Nat.cast_one, Real.log_one, sub_zero] at h1
    have h2 := ratio_le_of_le_d (L := L) (L_lo := L_lo) (d := d_hi) (lm := 0)
      hL_ge (by linarith) (by linarith)
    simp only [sub_zero] at h2
    linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3 / 2),
              show (3 / 2 : ℝ) * (L_lo / (L_lo - d_hi)) = (3 / 2 : ℝ) * L_lo / (L_lo - d_hi) by ring]
  have hrat2 : Real.log ((N : ℝ) / (2 : ℝ)) / B ≤ r2 := by
    have h1 := hratio_gen 2 (by omega) (by omega)
    simp only [Nat.cast_ofNat] at h1
    have hlm_le : Real.log 2 ≤ d_hi := by linarith [Real.log_two_lt_d9]
    have h2 := ratio_le_of_le_d hL_ge (by linarith) hlm_le
    have h3 : (L_lo - Real.log 2) / (L_lo - d_hi) ≤ (L_lo - 0.6931471803) / (L_lo - d_hi) :=
      div_le_div_of_nonneg_right (by linarith [Real.log_two_gt_d9]) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left (le_trans h2 h3) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith [show (3 / 2 : ℝ) * ((L_lo - 0.6931471803) / (L_lo - d_hi)) =
      (3 / 2 : ℝ) * (L_lo - 0.6931471803) / (L_lo - d_hi) by ring]
  have hrat3 : Real.log ((N : ℝ) / (3 : ℝ)) / B ≤ r3 := by
    have h1 := hratio_gen 3 (by omega) (by omega)
    simp only [Nat.cast_ofNat] at h1
    have hlm_ge : d_hi ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
    have h2 := ratio_le_of_d_le hL_le_hi (by linarith) hlm_ge
    have h3 : (L_hi - Real.log 3) / (L_hi - d_hi) ≤ (L_hi - 1.098612288) / (L_hi - d_hi) :=
      div_le_div_of_nonneg_right (by linarith [Real.log_three_gt_d9]) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left (le_trans h2 h3) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith [show (3 / 2 : ℝ) * ((L_hi - 1.098612288) / (L_hi - d_hi)) =
      (3 / 2 : ℝ) * (L_hi - 1.098612288) / (L_hi - d_hi) by ring]
  have hrat4 : Real.log ((N : ℝ) / (4 : ℝ)) / B ≤ r4 := by
    have h1 := hratio_gen 4 (by omega) (by omega)
    simp only [Nat.cast_ofNat] at h1
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have hlm_ge : d_hi ≤ Real.log 4 := by rw [hlog4]; linarith [Real.log_two_gt_d9]
    have h2 := ratio_le_of_d_le hL_le_hi (by linarith) hlm_ge
    have h3 : (L_hi - Real.log 4) / (L_hi - d_hi) ≤ (L_hi - 2 * 0.6931471803) / (L_hi - d_hi) := by
      rw [hlog4]
      exact div_le_div_of_nonneg_right (by linarith [Real.log_two_gt_d9]) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left (le_trans h2 h3) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith [show (3 / 2 : ℝ) * ((L_hi - 2 * 0.6931471803) / (L_hi - d_hi)) =
      (3 / 2 : ℝ) * (L_hi - 2 * 0.6931471803) / (L_hi - d_hi) by ring]
  have hpos_m : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → 0 < Real.log ((N : ℝ) / (m : ℝ)) / B := by
    intro m hm1 hm4
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hgt1 : (1 : ℝ) < (N : ℝ) / (m : ℝ) :=
      (one_lt_div hm_pos).mpr (by exact_mod_cast (by omega : m < N))
    exact div_pos (Real.log_pos hgt1) hB_pos
  have hs4 : ∑ m ∈ Finset.Icc (1 : ℕ) 4,
      (1 / (m : ℝ)) * Real.log (Real.log ((N : ℝ) / (m : ℝ)) / B) ≤
      lr1 + lr2 / 2 + lr3 / 3 + lr4 / 4 := by
    have hIcc4 : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
    rw [hIcc4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_one, Nat.cast_ofNat]
    have hl1 : Real.log (Real.log ((N : ℝ) / 1) / B) ≤ lr1 :=
      le_trans (Real.log_le_log (by simpa using hpos_m 1 (by omega) (by omega)) hrat1) hlr1
    have hl2 : Real.log (Real.log ((N : ℝ) / 2) / B) ≤ lr2 :=
      le_trans (Real.log_le_log (by simpa using hpos_m 2 (by omega) (by omega)) hrat2) hlr2
    have hl3 : Real.log (Real.log ((N : ℝ) / 3) / B) ≤ lr3 :=
      le_trans (Real.log_le_log (by simpa using hpos_m 3 (by omega) (by omega)) hrat3) hlr3
    have hl4 : Real.log (Real.log ((N : ℝ) / 4) / B) ≤ lr4 :=
      le_trans (Real.log_le_log (by simpa using hpos_m 4 (by omega) (by omega)) hrat4) hlr4
    linarith
  have htail_le :
      (skipF L (Real.log ((N : ℝ) / (y : ℝ))) - skipF L (Real.log ((4 : ℕ) : ℝ))) -
      (Real.log ((N : ℝ) / (y : ℝ)) - Real.log ((4 : ℕ) : ℝ)) * Real.log B ≤
      ((2 / 3 : ℝ) * (L_hi - lc_lo)) * (r4 * lr4 - r4 + 1) := by
    rw [skipF_tail_eq (by omega) h4y_le_N]
    set x : ℝ := (L - Real.log (4 : ℝ)) / B
    have hx_eq : x = Real.log ((N : ℝ) / (4 : ℝ)) / B := by
      dsimp only [x]; rw [Real.log_div hN_pos.ne' (by norm_num)]
    have hx_ge1 : 1 ≤ x := by
      dsimp only [x]
      rw [one_le_div hB_pos]
      have h1 : Real.log (4 * (y : ℝ)) ≤ L :=
        Real.log_le_log (by positivity) (by exact_mod_cast h4y_le_N)
      rw [Real.log_mul (by norm_num) hy_pos.ne'] at h1
      linarith
    have hx_le_r4 : x ≤ r4 := by rw [hx_eq]; exact hrat4
    have hr4_ge1 : 1 ≤ r4 := le_trans hx_ge1 hx_le_r4
    have hmono1 : x * Real.log x - x + 1 ≤ r4 * Real.log r4 - r4 + 1 :=
      x_log_x_sub_x_add_one_mono hx_ge1 hr4_ge1 hx_le_r4
    have hmono_nn : 0 ≤ x * Real.log x - x + 1 := by
      have h0 := x_log_x_sub_x_add_one_mono (show (1 : ℝ) ∈ Set.Ici 1 by simp) hx_ge1 hx_ge1
      simp only [Real.log_one, mul_zero, zero_sub, neg_add_cancel] at h0
      exact h0
    have hstep_lr4 : r4 * Real.log r4 - r4 + 1 ≤ r4 * lr4 - r4 + 1 := by
      have := mul_le_mul_of_nonneg_left hlr4 (by linarith : 0 ≤ r4)
      linarith
    have hterm_le : x * Real.log x - x + 1 ≤ r4 * lr4 - r4 + 1 := le_trans hmono1 hstep_lr4
    exact mul_le_mul hB_le_hi hterm_le hmono_nn (by linarith)
  have herr_le :
      (c_hi_y - c_lo_y) * (Real.log ((N : ℝ) / (y : ℝ)) + 65 / 100) / B ≤
      (c_hi_y - c_lo_y) * ((1 / 3 : ℝ) * L_hi + (2 / 3 : ℝ) * d_hi + 65 / 100) /
        ((2 / 3 : ℝ) * (L_lo - d_hi)) := by
    have hNy_le : Real.log ((N : ℝ) / (y : ℝ)) ≤ (1 / 3 : ℝ) * L_hi + (2 / 3 : ℝ) * d_hi := by
      rw [Real.log_div hN_pos.ne' hy_pos.ne']; linarith
    have hcd_nn : 0 ≤ c_hi_y - c_lo_y := sub_nonneg.mpr hc_lo_y_le
    have hnum : (c_hi_y - c_lo_y) * (Real.log ((N : ℝ) / (y : ℝ)) + 65 / 100) ≤
        (c_hi_y - c_lo_y) * ((1 / 3 : ℝ) * L_hi + (2 / 3 : ℝ) * d_hi + 65 / 100) :=
      mul_le_mul_of_nonneg_left (by linarith) hcd_nn
    have hnum_nn : 0 ≤ (c_hi_y - c_lo_y) * ((1 / 3 : ℝ) * L_hi + (2 / 3 : ℝ) * d_hi + 65 / 100) := by
      have : 0 ≤ d_hi := by linarith
      have : 0 ≤ L_hi := by linarith
      positivity
    exact le_trans (div_le_div_of_nonneg_right hnum hB_pos.le)
      (div_le_div_of_nonneg_left hnum_nn hB_lo_pos hB_ge_lo)
  have hmain_mul :
      c_hi_y * (∑ m ∈ Finset.Icc (1 : ℕ) 4,
          (1 / (m : ℝ)) * Real.log (Real.log ((N : ℝ) / (m : ℝ)) / B) +
          (skipF L (Real.log ((N : ℝ) / (y : ℝ))) - skipF L (Real.log ((4 : ℕ) : ℝ))) -
          (Real.log ((N : ℝ) / (y : ℝ)) - Real.log ((4 : ℕ) : ℝ)) * Real.log B) ≤
      c_hi_y * (lr1 + lr2 / 2 + lr3 / 3 + lr4 / 4 +
          ((2 / 3 : ℝ) * (L_hi - lc_lo)) * (r4 * lr4 - r4 + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc_hi_y_nn
  linarith

private lemma olson_log_bounds
    {N N_lo N_hi Y_lo sq_lo : ℕ} {c L_lo L_lo_hi L_hi lc_lo lc_hi : ℝ}
    (hN_lo : N_lo ≤ N) (hN_hi : N ≤ N_hi) (hN_lo_ge : 190000 ≤ N_lo)
    (hY_lo_ge : 1000 ≤ Y_lo) (hsq_lo_ge : 400 ≤ sq_lo)
    (hc_gt : 2 < c)
    (hL_lo : L_lo ≤ Real.log (N_lo : ℝ))
    (hL_lo_hi : Real.log (N_lo : ℝ) ≤ L_lo_hi)
    (hL_hi : Real.log (N_hi : ℝ) ≤ L_hi)
    (hlc_lo : lc_lo ≤ Real.log c)
    (hlc_hi : Real.log c ≤ lc_hi)
    (hY_lo_pow : (Y_lo : ℝ) ^ 3 * c ^ 2 ≤ (N_lo : ℝ) ^ 2)
    (hsq_lo_sq : sq_lo ^ 2 ≤ N_lo)
    (hsq_lo_hi : N_lo < (sq_lo + 1) ^ 2)
    (hsq_lo_le : sq_lo ≤ Nat.sqrt N)
    (hY_lo_le_Yr : (Y_lo : ℝ) ≤ ((N : ℝ) / c) ^ ((2 : ℝ) / 3))
    (hY_lo_le_y : Y_lo ≤ ⌊((N : ℝ) / c) ^ ((2 : ℝ) / 3)⌋₊)
    (hd_bounds : 0.6931471808 < lc_lo ∧ lc_hi + 3 / (2 * ((Y_lo : ℝ) - 1)) < 1.098612288)
    (_hL_lo_gt : 10 < L_lo) :
    let y : ℕ := ⌊((N : ℝ) / c) ^ ((2 : ℝ) / 3)⌋₊
    let d_hi : ℝ := lc_hi + 3 / (2 * ((Y_lo : ℝ) - 1))
    L_lo ≤ Real.log (N : ℝ) ∧
    Real.log (N : ℝ) ≤ L_hi ∧
    Real.log (y : ℝ) ≤ (2 / 3 : ℝ) * (L_hi - lc_lo) ∧
    (2 / 3 : ℝ) * (Real.log (N : ℝ) - d_hi) ≤ Real.log (y : ℝ) ∧
    Real.log (Y_lo : ℝ) ≤ (2 / 3 : ℝ) * (L_lo_hi - lc_lo) ∧
    Real.log (sq_lo : ℝ) ≤ (1 / 2 : ℝ) * L_lo_hi ∧
    (1 / 2 : ℝ) * L_lo - 1 / (sq_lo : ℝ) ≤ Real.log ((Nat.sqrt N : ℕ) : ℝ) ∧
    0.6931471808 < d_hi := by
  intro y d_hi
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_lo_pos : (0 : ℝ) < (N_lo : ℝ) := by exact_mod_cast (by omega : 0 < N_lo)
  have hN_lo_le_R : (N_lo : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_lo
  have hN_le_hi_R : (N : ℝ) ≤ (N_hi : ℝ) := by exact_mod_cast hN_hi
  have hc_pos : 0 < c := by linarith
  set Y_r : ℝ := ((N : ℝ) / c) ^ ((2 : ℝ) / 3)
  have hYr_pos : 0 < Y_r := Real.rpow_pos_of_pos (div_pos hN_pos hc_pos) _
  have hy_le_Yr : (y : ℝ) ≤ Y_r := Nat.floor_le hYr_pos.le
  have hYr_lt_y1 : Y_r < (y : ℝ) + 1 := Nat.lt_floor_add_one Y_r
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < Y_lo) hY_lo_le_y)
  have hL_ge : L_lo ≤ Real.log (N : ℝ) := le_trans hL_lo (Real.log_le_log hN_lo_pos hN_lo_le_R)
  have hL_le_hi : Real.log (N : ℝ) ≤ L_hi := le_trans (Real.log_le_log hN_pos hN_le_hi_R) hL_hi
  have hlogYr : Real.log Y_r = (2 / 3 : ℝ) * (Real.log (N : ℝ) - Real.log c) := by
    dsimp only [Y_r]
    rw [Real.log_rpow (div_pos hN_pos hc_pos), Real.log_div hN_pos.ne' hc_pos.ne']
  have hB_le : Real.log (y : ℝ) ≤ (2 / 3 : ℝ) * (Real.log (N : ℝ) - Real.log c) := by
    rw [← hlogYr]; exact Real.log_le_log hy_pos hy_le_Yr
  have hB_le_hi : Real.log (y : ℝ) ≤ (2 / 3 : ℝ) * (L_hi - lc_lo) := by linarith
  have hY_lo_gt1 : (1 : ℝ) < (Y_lo : ℝ) := by exact_mod_cast (by omega : 1 < Y_lo)
  have hY1_pos : (0 : ℝ) < (Y_lo : ℝ) - 1 := by linarith
  have hB_ge_coupled : (2 / 3 : ℝ) * (Real.log (N : ℝ) - d_hi) ≤ Real.log (y : ℝ) := by
    have h1 : Y_r * (((Y_lo : ℝ) - 1) / (Y_lo : ℝ)) < (y : ℝ) := by
      have hmul : Y_r * (((Y_lo : ℝ) - 1) / (Y_lo : ℝ)) = Y_r - Y_r / (Y_lo : ℝ) := by
        have hY_ne : (Y_lo : ℝ) ≠ 0 := by linarith
        field_simp [hY_ne]
      have hge1 : (1 : ℝ) ≤ Y_r / (Y_lo : ℝ) := (one_le_div (by linarith)).mpr hY_lo_le_Yr
      linarith
    have hlog1 : Real.log (Y_r * (((Y_lo : ℝ) - 1) / (Y_lo : ℝ))) ≤ Real.log (y : ℝ) :=
      Real.log_le_log (by positivity) h1.le
    rw [Real.log_mul hYr_pos.ne' (by positivity), hlogYr] at hlog1
    have hlog_rat : -(1 / ((Y_lo : ℝ) - 1)) ≤ Real.log (((Y_lo : ℝ) - 1) / (Y_lo : ℝ)) := by
      have hinv := Real.log_le_sub_one_of_pos
        (div_pos (by linarith : (0 : ℝ) < (Y_lo : ℝ)) hY1_pos)
      rw [Real.log_div (by linarith) hY1_pos.ne'] at hinv
      rw [Real.log_div hY1_pos.ne' (by linarith)]
      have hsub : (Y_lo : ℝ) / ((Y_lo : ℝ) - 1) - 1 = 1 / ((Y_lo : ℝ) - 1) := by
        field_simp [hY1_pos.ne']; ring
      linarith
    have hd_expand : (2 / 3 : ℝ) * (Real.log (N : ℝ) - d_hi) =
        (2 / 3 : ℝ) * (Real.log (N : ℝ) - lc_hi) - 1 / ((Y_lo : ℝ) - 1) := by
      dsimp only [d_hi]; field_simp [hY1_pos.ne']; ring
    linarith
  have hlogY_lo_le : Real.log (Y_lo : ℝ) ≤ (2 / 3 : ℝ) * (L_lo_hi - lc_lo) := by
    have h1 : (Y_lo : ℝ) ≤ ((N_lo : ℝ) / c) ^ ((2 : ℝ) / 3) := by
      have hcube : (Y_lo : ℝ) ^ 3 ≤ (((N_lo : ℝ) / c) ^ ((2 : ℝ) / 3)) ^ 3 := by
        rw [← Real.rpow_natCast (((N_lo : ℝ) / c) ^ ((2 : ℝ) / 3)),
            ← Real.rpow_mul (div_nonneg hN_lo_pos.le hc_pos.le)]
        norm_num
        rw [div_pow, le_div_iff₀ (pow_pos hc_pos 2)]
        exact hY_lo_pow
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (Real.rpow_nonneg (by positivity) _) hcube
    have h2 := Real.log_le_log (by linarith : (0 : ℝ) < (Y_lo : ℝ)) h1
    rw [Real.log_rpow (div_pos hN_lo_pos hc_pos), Real.log_div hN_lo_pos.ne' hc_pos.ne'] at h2
    linarith
  have hsq_lo_pos : (0 : ℝ) < (sq_lo : ℝ) := by exact_mod_cast (by omega : 0 < sq_lo)
  have hlogsq_le : Real.log (sq_lo : ℝ) ≤ (1 / 2 : ℝ) * L_lo_hi := by
    have h1 : Real.log ((sq_lo : ℝ) ^ 2) ≤ Real.log (N_lo : ℝ) :=
      Real.log_le_log (pow_pos hsq_lo_pos 2) (by exact_mod_cast hsq_lo_sq)
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlogsq_ge : (1 / 2 : ℝ) * L_lo - 1 / (sq_lo : ℝ) ≤ Real.log (sq_lo : ℝ) := by
    have h1 : Real.log (N_lo : ℝ) ≤ Real.log (((sq_lo + 1 : ℕ) : ℝ) ^ 2) :=
      Real.log_le_log hN_lo_pos (by exact_mod_cast le_of_lt hsq_lo_hi)
    rw [Real.log_pow] at h1; push_cast at h1
    have h2 : Real.log ((sq_lo : ℝ) + 1) - Real.log (sq_lo : ℝ) ≤ 1 / (sq_lo : ℝ) := by
      have h := Real.log_le_sub_one_of_pos
        (div_pos (by linarith : (0 : ℝ) < (sq_lo : ℝ) + 1) hsq_lo_pos)
      rw [Real.log_div (by linarith) hsq_lo_pos.ne'] at h
      have hsub : ((sq_lo : ℝ) + 1) / (sq_lo : ℝ) - 1 = 1 / (sq_lo : ℝ) := by
        field_simp [hsq_lo_pos.ne']; ring
      linarith
    linarith
  have hlogsqN_ge : (1 / 2 : ℝ) * L_lo - 1 / (sq_lo : ℝ) ≤ Real.log ((Nat.sqrt N : ℕ) : ℝ) :=
    le_trans hlogsq_ge (Real.log_le_log hsq_lo_pos (by exact_mod_cast hsq_lo_le))
  have hd_lo : 0.6931471808 < d_hi := by
    have : 0 ≤ 3 / (2 * ((Y_lo : ℝ) - 1)) := by positivity
    linarith [hd_bounds.1]
  exact ⟨hL_ge, hL_le_hi, hB_le_hi, hB_ge_coupled, hlogY_lo_le, hlogsq_le, hlogsqN_ge, hd_lo⟩

private lemma olson_R_and_pow_bounds
    {N N_lo Y_lo sq_lo y : ℕ}
    {V L_lo L_lo_hi L_hi lc_lo d_hi lV_hi s_sq r3_lo r4_lo r12_lo c_hi_y c_lo_sq : ℝ}
    (hN_lo : N_lo ≤ N) (hN_lo_ge : 190000 ≤ N_lo) (hN70 : 70000 ≤ N)
    (hY_lo_ge : 1000 ≤ Y_lo) (hsq_lo_ge : 400 ≤ sq_lo)
    (hY_lo_le_y : Y_lo ≤ y) (hy_le_N : y ≤ N)
    (hsq_lo_le : sq_lo ≤ Nat.sqrt N) (hsq_lt_y : Nat.sqrt N < y)
    (hV_pos : 0 < V) (hV_lt : V < 1) (hlV_hi : -Real.log (1 - V) ≤ lV_hi)
    (hL_lo_hi : Real.log (N_lo : ℝ) ≤ L_lo_hi)
    (hL_le_hi : Real.log (N : ℝ) ≤ L_hi)
    (hB_ge_lo : (2 / 3 : ℝ) * (L_lo - d_hi) ≤ Real.log (y : ℝ))
    (hlogsqN_ge : (1 / 2 : ℝ) * L_lo - 1 / (sq_lo : ℝ) ≤ Real.log ((Nat.sqrt N : ℕ) : ℝ))
    (hd_hi_lt : d_hi < 1.098612288) (hL_lo_gt : 10 < L_lo)
    (hs_sq_pos : 0 < s_sq)
    (hr3_pos : 0 < r3_lo) (hr3 : r3_lo ^ 3 ≤ (N_lo : ℝ))
    (hr4_pos : 0 < r4_lo) (hr4 : r4_lo ^ 4 ≤ (N_lo : ℝ))
    (hr12_pos : 0 < r12_lo) (hr12 : r12_lo ^ 12 ≤ (N_lo : ℝ) ^ 5)
    (hc_lo_sq_nn : 0 ≤ c_lo_sq)
    (hc_hi_cert : (25578 / 21875 : ℝ) * 0.92130 +
      ((1 / 10 : ℝ) * ((2 / 3 : ℝ) * (L_lo_hi - lc_lo)) ^ 4 + 16) / (Y_lo : ℝ) ≤ c_hi_y)
    (hc_lo_sq_cert : c_lo_sq ≤ 0.92129 - (1.6 / s_sq +
      (5 * ((1 / 2 : ℝ) * L_lo_hi) + 25) / (sq_lo : ℝ)))
    (h_hi_y : Chebyshev.theta (y : ℝ) ≤ c_hi_y * (y : ℝ))
    (h_lo_sq : ∀ n ∈ Finset.Icc (Nat.sqrt N) y, c_lo_sq * (n : ℝ) ≤ Chebyshev.theta (n : ℝ))
    (hV_bound : ∀ p, p.Prime → Nat.sqrt N < p → p ≤ y →
      (smallK p : ℝ) / ((N / p : ℕ) : ℝ) ≤ V * ((p : ℝ) / (y : ℝ)) ^ ((3 : ℝ) / 2))
    (hy_olson : ∀ p, p.Prime → Nat.sqrt N < p → p ≤ y → smallK p + 1 ≤ N / p) :
    ∑ n ∈ reservoirUnion (olsonFamily N y hN70 hy_le_N hy_olson), (1 : ℝ) / n ≤
      2 / r4_lo +
        ((c_hi_y - c_lo_sq) * lV_hi / ((2 / 3 : ℝ) * (L_lo - d_hi)) +
         c_lo_sq * ((V + lV_hi) / 3 + lV_hi / (Y_lo : ℝ)) /
           ((1 / 2 : ℝ) * L_lo - 1 / (sq_lo : ℝ))) ∧
    ∑ n ∈ forbiddenPowSet N y, (1 : ℝ) / n ≤
      (L_hi / 3 + 1) / (3 * r3_lo) + (L_hi / 4 + 1) / r12_lo := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_lo_pos : (0 : ℝ) < (N_lo : ℝ) := by exact_mod_cast (by omega : 0 < N_lo)
  have hN_lo_le_R : (N_lo : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_lo
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hY_lo_pos : (0 : ℝ) < (Y_lo : ℝ) := by exact_mod_cast (by omega : 0 < Y_lo)
  have hB_lo_pos : 0 < (2 / 3 : ℝ) * (L_lo - d_hi) := by linarith
  have hB_pos : 0 < Real.log (y : ℝ) := lt_of_lt_of_le hB_lo_pos hB_ge_lo
  have hlsq_lo_pos : 0 < (1 / 2 : ℝ) * L_lo - 1 / (sq_lo : ℝ) := by
    have : (1 : ℝ) / (sq_lo : ℝ) ≤ 1 / 400 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hsq_lo_ge)
    linarith
  have hR_sum_le :
      ∑ n ∈ reservoirUnion (olsonFamily N y hN70 hy_le_N hy_olson), (1 : ℝ) / n ≤
        2 / r4_lo +
          ((c_hi_y - c_lo_sq) * lV_hi / ((2 / 3 : ℝ) * (L_lo - d_hi)) +
           c_lo_sq * ((V + lV_hi) / 3 + lV_hi / (Y_lo : ℝ)) /
             ((1 / 2 : ℝ) * L_lo - 1 / (sq_lo : ℝ))) := by
    have hsplit := olsonFamily_reservoirUnion_sum_le N y hN70 hy_le_N hy_olson
    have hR_small : (2 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 / r4_lo :=
      div_le_div_of_nonneg_left (by norm_num) hr4_pos
        (rpow_one_fourth_ge hN_pos.le hr4_pos.le (le_trans hr4 hN_lo_le_R))
    have hR_large_raw := olson_large_sum_le (N := N) (y := y) (V := V) (c_hi := c_hi_y)
      (c_lo := c_lo_sq) (by omega) hsq_lt_y hV_pos hV_lt hc_lo_sq_nn
      h_hi_y h_lo_sq hV_bound hy_olson
    have hlV_nn : 0 ≤ -Real.log (1 - V) := by
      have : Real.log (1 - V) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      linarith
    have hc_diff_nn : 0 ≤ c_hi_y - c_lo_sq := by
      have h1 : (1 : ℝ) ≤ c_hi_y := by
        have : (0 : ℝ) ≤ ((1 / 10 : ℝ) * ((2 / 3 : ℝ) * (L_lo_hi - lc_lo)) ^ 4 + 16) / (Y_lo : ℝ) := by
          positivity
        linarith
      have h2 : c_lo_sq ≤ 0.92129 := by
        have : (0 : ℝ) ≤ 1.6 / s_sq + (5 * ((1 / 2 : ℝ) * L_lo_hi) + 25) / (sq_lo : ℝ) := by
          have : 0 ≤ L_lo_hi := by
            have h1 : (1 : ℝ) ≤ (N_lo : ℝ) := by exact_mod_cast (by omega : 1 ≤ N_lo)
            linarith [Real.log_nonneg h1]
          positivity
        linarith
      linarith
    have hterm1 : (c_hi_y - c_lo_sq) * (-Real.log (1 - V)) / Real.log (y : ℝ) ≤
        (c_hi_y - c_lo_sq) * lV_hi / ((2 / 3 : ℝ) * (L_lo - d_hi)) :=
      le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlV_hi hc_diff_nn) hB_pos.le)
        (div_le_div_of_nonneg_left (mul_nonneg hc_diff_nn (le_trans hlV_nn hlV_hi)) hB_lo_pos hB_ge_lo)
    have hterm2 :
        c_lo_sq * ((V - Real.log (1 - V)) / 3 + (-Real.log (1 - V)) / (y : ℝ)) /
          Real.log ((Nat.sqrt N : ℕ) : ℝ) ≤
        c_lo_sq * ((V + lV_hi) / 3 + lV_hi / (Y_lo : ℝ)) /
          ((1 / 2 : ℝ) * L_lo - 1 / (sq_lo : ℝ)) := by
      have hdiv_y : (-Real.log (1 - V)) / (y : ℝ) ≤ lV_hi / (Y_lo : ℝ) :=
        le_trans (div_le_div_of_nonneg_right hlV_hi hy_pos.le)
          (div_le_div_of_nonneg_left (le_trans hlV_nn hlV_hi) hY_lo_pos (by exact_mod_cast hY_lo_le_y))
      have hnum : c_lo_sq * ((V - Real.log (1 - V)) / 3 + (-Real.log (1 - V)) / (y : ℝ)) ≤
          c_lo_sq * ((V + lV_hi) / 3 + lV_hi / (Y_lo : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_lo_sq_nn
      have hnum_nn : 0 ≤ c_lo_sq * ((V + lV_hi) / 3 + lV_hi / (Y_lo : ℝ)) := by
        have : 0 ≤ lV_hi := le_trans hlV_nn hlV_hi
        positivity
      exact le_trans
        (div_le_div_of_nonneg_right hnum (lt_of_lt_of_le hlsq_lo_pos hlogsqN_ge).le)
        (div_le_div_of_nonneg_left hnum_nn hlsq_lo_pos hlogsqN_ge)
    linarith
  have hE_power_le :
      ∑ n ∈ forbiddenPowSet N y, (1 : ℝ) / n ≤
        (L_hi / 3 + 1) / (3 * r3_lo) + (L_hi / 4 + 1) / r12_lo := by
    have hraw := sum_core_forbiddenPowSet_le N y hN70 hy_le_N
    have hr3_le : r3_lo ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
      rpow_one_third_ge hN_pos.le hr3_pos.le (le_trans hr3 hN_lo_le_R)
    have hr12_le : r12_lo ≤ (N : ℝ) ^ ((5 : ℝ) / 12) :=
      rpow_five_twelfths_ge hN_pos.le hr12_pos.le
        (le_trans hr12 (pow_le_pow_left₀ hN_lo_pos.le hN_lo_le_R 5))
    have hL_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have h1 : (Real.log (N : ℝ) / 3 + 1) / (3 * (N : ℝ) ^ ((1 : ℝ) / 3)) ≤
        (L_hi / 3 + 1) / (3 * r3_lo) :=
      le_trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
        (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith))
    have h2 : (Real.log (N : ℝ) / 4 + 1) / (N : ℝ) ^ ((5 : ℝ) / 12) ≤
        (L_hi / 4 + 1) / r12_lo :=
      le_trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
        (div_le_div_of_nonneg_left (by linarith) hr12_pos hr12_le)
    linarith
  exact ⟨hR_sum_le, hE_power_le⟩

private lemma olson_on_interval
    {N k : ℕ} (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ (harmonic N : ℝ) - (11 : ℝ) / 4)
    (N_lo N_hi Y_lo sq_lo : ℕ)
    (hN_lo : N_lo ≤ N) (hN_hi : N ≤ N_hi) (hN_lo_ge : 190000 ≤ N_lo)
    (hY_lo_ge : 1000 ≤ Y_lo) (hsq_lo_ge : 400 ≤ sq_lo)
    (c V : ℝ) (hc_gt : 2 < c) (hV_pos : 0 < V) (hV_lt : V < 1)
    (L_lo L_lo_hi L_hi lc_lo lc_hi lV_hi : ℝ)
    (hL_lo : L_lo ≤ Real.log (N_lo : ℝ))
    (hL_lo_hi : Real.log (N_lo : ℝ) ≤ L_lo_hi)
    (hL_hi : Real.log (N_hi : ℝ) ≤ L_hi)
    (hlc_lo : lc_lo ≤ Real.log c)
    (hlc_hi : Real.log c ≤ lc_hi)
    (hlV_hi : -Real.log (1 - V) ≤ lV_hi)
    (s_sq s_Y r3_lo r4_lo r12_lo yN_hi : ℝ)
    (hY_lo_pow : (Y_lo : ℝ) ^ 3 * c ^ 2 ≤ (N_lo : ℝ) ^ 2)
    (hsq_lo_sq : sq_lo ^ 2 ≤ N_lo)
    (hsq_lo_hi : N_lo < (sq_lo + 1) ^ 2)
    (hs_sq_pos : 0 < s_sq) (hs_sq : s_sq ^ 2 ≤ (sq_lo : ℝ))
    (hs_Y_pos : 0 < s_Y) (hs_Y : s_Y ^ 2 ≤ (Y_lo : ℝ))
    (hr3_pos : 0 < r3_lo) (hr3 : r3_lo ^ 3 ≤ (N_lo : ℝ))
    (hr4_pos : 0 < r4_lo) (hr4 : r4_lo ^ 4 ≤ (N_lo : ℝ))
    (hr12_pos : 0 < r12_lo) (hr12 : r12_lo ^ 12 ≤ (N_lo : ℝ) ^ 5)
    (hyN_pos : 0 < yN_hi) (hyN_lt : yN_hi < 1) (hyN : 1 ≤ yN_hi ^ 3 * c ^ 2 * (N_lo : ℝ))
    (hV_cert : (2 / c) * (1 + 1 / (2 * s_sq)) / (1 - yN_hi) ≤ V)
    (c_hi_y c_lo_y c_lo_sq : ℝ)
    (hc_lo_sq_nn : 0 ≤ c_lo_sq) (hc_lo_y_le : c_lo_y ≤ c_hi_y)
    (hc_hi_cert : (25578 / 21875 : ℝ) * 0.92130 +
      ((1 / 10 : ℝ) * ((2 / 3 : ℝ) * (L_lo_hi - lc_lo)) ^ 4 + 16) / (Y_lo : ℝ) ≤ c_hi_y)
    (hc_lo_y_cert : c_lo_y ≤ 0.92129 - (1.6 / s_Y +
      (5 * ((2 / 3 : ℝ) * (L_lo_hi - lc_lo)) + 25) / (Y_lo : ℝ)))
    (hc_lo_sq_cert : c_lo_sq ≤ 0.92129 - (1.6 / s_sq +
      (5 * ((1 / 2 : ℝ) * L_lo_hi) + 25) / (sq_lo : ℝ)))
    (r1 r2 r3 r4 lr1 lr2 lr3 lr4 : ℝ)
    (hr1_cert : (3 / 2 : ℝ) * L_lo / (L_lo - (lc_hi + 3 / (2 * ((Y_lo : ℝ) - 1)))) ≤ r1)
    (hr2_cert : (3 / 2 : ℝ) * (L_lo - 0.6931471803) /
      (L_lo - (lc_hi + 3 / (2 * ((Y_lo : ℝ) - 1)))) ≤ r2)
    (hr3_cert : (3 / 2 : ℝ) * (L_hi - 1.098612288) /
      (L_hi - (lc_hi + 3 / (2 * ((Y_lo : ℝ) - 1)))) ≤ r3)
    (hr4_cert : (3 / 2 : ℝ) * (L_hi - 2 * 0.6931471803) /
      (L_hi - (lc_hi + 3 / (2 * ((Y_lo : ℝ) - 1)))) ≤ r4)
    (hlr1 : Real.log r1 ≤ lr1) (hlr2 : Real.log r2 ≤ lr2)
    (hlr3 : Real.log r3 ≤ lr3) (hlr4 : Real.log r4 ≤ lr4)
    (hd_bounds : 0.6931471808 < lc_lo ∧ lc_hi + 3 / (2 * ((Y_lo : ℝ) - 1)) < 1.098612288)
    (hL_lo_gt : 10 < L_lo) (_hL_le : L_lo ≤ L_hi)
    (hR_cert :
      2 / r4_lo +
        ((c_hi_y - c_lo_sq) * lV_hi / ((2 / 3 : ℝ) * (L_lo - (lc_hi + 3 / (2 * ((Y_lo : ℝ) - 1))))) +
         c_lo_sq * ((V + lV_hi) / 3 + lV_hi / (Y_lo : ℝ)) /
           ((1 / 2 : ℝ) * L_lo - 1 / (sq_lo : ℝ))) < (2 : ℝ) / 3)
    (hTot_cert :
      (c_hi_y * (lr1 + lr2 / 2 + lr3 / 3 + lr4 / 4 +
          ((2 / 3 : ℝ) * (L_hi - lc_lo)) * (r4 * lr4 - r4 + 1)) +
        (c_hi_y - c_lo_y) *
          ((1 / 3 : ℝ) * L_hi + (2 / 3 : ℝ) * (lc_hi + 3 / (2 * ((Y_lo : ℝ) - 1))) + 65 / 100) /
          ((2 / 3 : ℝ) * (L_lo - (lc_hi + 3 / (2 * ((Y_lo : ℝ) - 1)))))) +
      ((L_hi / 3 + 1) / (3 * r3_lo) + (L_hi / 4 + 1) / r12_lo) +
      (2 / r4_lo +
        ((c_hi_y - c_lo_sq) * lV_hi / ((2 / 3 : ℝ) * (L_lo - (lc_hi + 3 / (2 * ((Y_lo : ℝ) - 1))))) +
         c_lo_sq * ((V + lV_hi) / 3 + lV_hi / (Y_lo : ℝ)) /
           ((1 / 2 : ℝ) * L_lo - 1 / (sq_lo : ℝ)))) ≤ (11 : ℝ) / 4) :
    ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ) := by
  have hN70 : 70000 ≤ N := by omega
  set y : ℕ := ⌊((N : ℝ) / c) ^ ((2 : ℝ) / 3)⌋₊
  set d_hi : ℝ := lc_hi + 3 / (2 * ((Y_lo : ℝ) - 1))
  obtain ⟨hY_lo_le_Yr, hY_lo_le_y, hy_le_N, h4y_le_N, h10_div, hsq_lo_le, hsq_lt_y, hV_bound,
      hy_olson⟩ :=
    olson_y_props hN_lo hN_lo_ge hY_lo_ge hsq_lo_ge hc_gt hV_pos hV_lt hlc_hi hY_lo_pow hsq_lo_sq
      hs_sq_pos hs_sq hyN_pos hyN_lt hyN hV_cert hd_bounds.2
  obtain ⟨hL_ge, hL_le_hi, hB_le_hi, hB_ge_coupled, hlogY_lo_le, hlogsq_le, hlogsqN_ge, hd_lo⟩ :=
    olson_log_bounds hN_lo hN_hi hN_lo_ge hY_lo_ge hsq_lo_ge hc_gt hL_lo hL_lo_hi hL_hi hlc_lo
      hlc_hi hY_lo_pow hsq_lo_sq hsq_lo_hi hsq_lo_le hY_lo_le_Yr hY_lo_le_y hd_bounds hL_lo_gt
  have hB_ge_lo : (2 / 3 : ℝ) * (L_lo - d_hi) ≤ Real.log (y : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hL_ge d_hi) (by norm_num)) hB_ge_coupled
  have h_hi_y : ∀ n : ℕ, Y_lo ≤ n → Chebyshev.theta (n : ℝ) ≤ c_hi_y * (n : ℝ) :=
    theta_le_linear_of_ge (by omega) hlogY_lo_le hc_hi_cert
  have h_lo_y : ∀ n : ℕ, Y_lo ≤ n → c_lo_y * (n : ℝ) ≤ Chebyshev.theta (n : ℝ) :=
    linear_le_theta_of_ge (by omega) hs_Y_pos hs_Y hlogY_lo_le hc_lo_y_cert
  have h_lo_sq : ∀ n : ℕ, sq_lo ≤ n → c_lo_sq * (n : ℝ) ≤ Chebyshev.theta (n : ℝ) :=
    linear_le_theta_of_ge (by omega) hs_sq_pos hs_sq hlogsq_le hc_lo_sq_cert
  have hc_hi_y_nn : 0 ≤ c_hi_y :=
    le_trans (by positivity : (0 : ℝ) ≤ (25578 / 21875 : ℝ) * 0.92130 +
      ((1 / 10 : ℝ) * ((2 / 3 : ℝ) * (L_lo_hi - lc_lo)) ^ 4 + 16) / (Y_lo : ℝ)) hc_hi_cert
  obtain ⟨hR_sum_le, hE_power_le⟩ :=
    olson_R_and_pow_bounds hN_lo hN_lo_ge hN70 hY_lo_ge hsq_lo_ge hY_lo_le_y hy_le_N hsq_lo_le
      hsq_lt_y hV_pos hV_lt hlV_hi hL_lo_hi hL_le_hi hB_ge_lo hlogsqN_ge hd_bounds.2 hL_lo_gt
      hs_sq_pos hr3_pos hr3 hr4_pos hr4 hr12_pos hr12 hc_lo_sq_nn hc_hi_cert hc_lo_sq_cert
      (h_hi_y y hY_lo_le_y)
      (fun n hn => h_lo_sq n (le_trans hsq_lo_le (Finset.mem_Icc.mp hn).1))
      hV_bound hy_olson
  have hE_skip_le :
      ∑ n ∈ skippedSet N y, (1 : ℝ) / n ≤
        c_hi_y * (lr1 + lr2 / 2 + lr3 / 3 + lr4 / 4 +
            ((2 / 3 : ℝ) * (L_hi - lc_lo)) * (r4 * lr4 - r4 + 1)) +
          (c_hi_y - c_lo_y) * ((1 / 3 : ℝ) * L_hi + (2 / 3 : ℝ) * d_hi + 65 / 100) /
            ((2 / 3 : ℝ) * (L_lo - d_hi)) :=
    olson_E_skip_bound hN70 (le_trans hY_lo_ge hY_lo_le_y) h4y_le_N h10_div hc_hi_y_nn hc_lo_y_le
      (fun n hn => h_hi_y n (le_trans hY_lo_le_y (Finset.mem_Icc.mp hn).1))
      (h_lo_y y hY_lo_le_y) hL_ge hL_le_hi hB_le_hi hB_ge_coupled hd_lo hd_bounds.2 hL_lo_gt
      hr1_cert hr2_cert hr3_cert hr4_cert hlr1 hlr2 hlr3 hlr4
  exact representable_of_clearingFamily (by omega) hy_le_N hk1
    (olsonFamily N y hN70 hy_le_N hy_olson)
    (lt_of_le_of_lt hR_sum_le hR_cert)
    (by linarith only [hk, hE_skip_le, hE_power_le, hR_sum_le, hTot_cert])

/-! ### Section 6: Six-Interval Partition of `[190000, 2^35]` and Main Theorem -/

private lemma olson_I1 {N k : ℕ} (hlo : 190000 ≤ N) (hhi : N ≤ 2 ^ 19)
    (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ (harmonic N : ℝ) - (11 : ℝ) / 4) :
    ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ) := by
  refine olson_on_interval hk1 hk 190000 (2 ^ 19) 1859 435 hlo hhi (by omega)
    (by omega) (by omega) (64 / 27) (7 / 8) (by norm_num) (by norm_num) (by norm_num)
    (24283 / 2000) (121653 / 10000) (65849 / 5000) (863 / 1000) (8631 / 10000) (4159 / 2000)
    ?_ ?_ ?_ ?_ ?_ ?_
    20 43 57 20 158 (49 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (12593 / 10000) (8503 / 10000) (7139 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (323 / 200) (3807 / 2500) (7357 / 5000) (3591 / 2500)
    (2397 / 5000) (4207 / 10000) (3863 / 10000) (1811 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (log_le_of_anchor (by norm_num) (by norm_num) log_8_5_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_3_2_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_40_27_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_36_25_le (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h1 : Real.log ((187500 : ℕ) : ℝ) ≤ Real.log ((190000 : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log ((187500 : ℕ) : ℝ) = 2 * Real.log 2 + Real.log 3 + 6 * Real.log 5 := by
      have : ((187500 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 3 * (5 : ℝ) ^ (6 : ℕ) := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast; ring
    push_cast at h1 h2
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  · have h1 : Real.log ((190000 : ℕ) : ℝ) ≤ Real.log ((192000 : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log ((192000 : ℕ) : ℝ) = 9 * Real.log 2 + Real.log 3 + 3 * Real.log 5 := by
      have : ((192000 : ℕ) : ℝ) = (2 : ℝ) ^ (9 : ℕ) * 3 * (5 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast; ring
    push_cast at h1 h2
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  · linarith [log_pow2_le 19]
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num,
        show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
    push_cast; linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num,
        show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  · rw [show (1 : ℝ) - 7 / 8 = (8 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg,
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]

private lemma olson_I2 {N k : ℕ} (hlo : 2 ^ 19 ≤ N) (hhi : N ≤ 2 ^ 22)
    (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ (harmonic N : ℝ) - (11 : ℝ) / 4) :
    ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ) := by
  refine olson_on_interval hk1 hk (2 ^ 19) (2 ^ 22) 3715 724 hlo hhi (by omega)
    (by omega) (by omega) (125 / 54) (9 / 10) (by norm_num) (by norm_num) (by norm_num)
    (131697 / 10000) (65849 / 5000) (152493 / 10000) (8393 / 10000) (4197 / 5000) (11513 / 5000)
    ?_ ?_ ?_ ?_ ?_ ?_
    26 60 80 26 241 (71 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (2409 / 2000) (548 / 625) (7797 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (8011 / 5000) (15179 / 10000) (14731 / 10000) (902 / 625)
    (2357 / 5000) (2087 / 5000) (1937 / 5000) (3669 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (log_le_of_anchor (by norm_num) (by norm_num) log_8_5_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_3_2_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_40_27_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_36_25_le (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · linarith [log_pow2_ge 19]
  · linarith [log_pow2_le 19]
  · linarith [log_pow2_le 22]
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (125 : ℝ) = (5 : ℝ) ^ (3 : ℕ) by norm_num,
        show (54 : ℝ) = 2 * (3 : ℝ) ^ (3 : ℕ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (125 : ℝ) = (5 : ℝ) ^ (3 : ℕ) by norm_num,
        show (54 : ℝ) = 2 * (3 : ℝ) ^ (3 : ℕ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]
  · rw [show (1 : ℝ) - 9 / 10 = (10 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg,
        show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

private lemma olson_I3 {N k : ℕ} (hlo : 2 ^ 22 ≤ N) (hhi : N ≤ 2 ^ 28)
    (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ (harmonic N : ℝ) - (11 : ℝ) / 4) :
    ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ) := by
  refine olson_on_interval hk1 hk (2 ^ 22) (2 ^ 28) 15146 2048 hlo hhi (by omega)
    (by omega) (by omega) (9 / 4) (11 / 12) (by norm_num) (by norm_num) (by norm_num)
    (38123 / 2500) (152493 / 10000) (97041 / 5000) (8109 / 10000) (811 / 1000) (497 / 200)
    ?_ ?_ ?_ ?_ ?_ ?_
    45 123 161 45 574 (37 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (227 / 200) (4517 / 5000) (8549 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (15843 / 10000) (15123 / 10000) (14769 / 10000) (14537 / 10000)
    (2301 / 5000) (4137 / 10000) (39 / 100) (1871 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (log_le_of_anchor (by norm_num) (by norm_num) log_8_5_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_3_2_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_40_27_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_36_25_le (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · linarith [log_pow2_ge 22]
  · linarith [log_pow2_le 22]
  · linarith [log_pow2_le 28]
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
    push_cast; linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  · rw [show (1 : ℝ) - 11 / 12 = (12 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg,
        show (12 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

private lemma olson_I4 {N k : ℕ} (hlo : 2 ^ 28 ≤ N) (hhi : N ≤ 2 ^ 33)
    (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ (harmonic N : ℝ) - (11 : ℝ) / 4) :
    ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ) := by
  refine olson_on_interval hk1 hk (2 ^ 28) (2 ^ 33) 242347 16384 hlo hhi (by omega)
    (by omega) (by omega) (9 / 4) (9 / 10) (by norm_num) (by norm_num) (by norm_num)
    (194081 / 10000) (97041 / 5000) (228739 / 10000) (8109 / 10000) (811 / 1000) (11513 / 5000)
    ?_ ?_ ?_ ?_ ?_ ?_
    128 492 645 128 3250 (1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (10871 / 10000) (1147 / 1250) (9043 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (3131 / 2000) (1887 / 1250) (2961 / 2000) (14609 / 10000)
    (4483 / 10000) (4119 / 10000) (981 / 2500) (237 / 625)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (log_le_of_anchor (by norm_num) (by norm_num) log_25_16_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_3_2_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_40_27_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_40_27_le (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · linarith [log_pow2_ge 28]
  · linarith [log_pow2_le 28]
  · linarith [log_pow2_le 33]
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
    push_cast; linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  · rw [show (1 : ℝ) - 9 / 10 = (10 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg,
        show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

private lemma olson_I5 {N k : ℕ} (hlo : 2 ^ 33 ≤ N) (hhi : N ≤ 2 ^ 34)
    (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ (harmonic N : ℝ) - (11 : ℝ) / 4) :
    ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ) := by
  refine olson_on_interval hk1 hk (2 ^ 33) (2 ^ 34) 2510098 92681 hlo hhi (by omega)
    (by omega) (by omega) (54 / 25) (14 / 15) (by norm_num) (by norm_num) (by norm_num)
    (114369 / 5000) (228739 / 10000) (235671 / 10000) (7701 / 10000) (3851 / 5000) (27081 / 10000)
    ?_ ?_ ?_ ?_ ?_ ?_
    304 1584 2047 304 13777 (3 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (1349 / 1250) (4601 / 5000) (9151 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (15523 / 10000) (15053 / 10000) (924 / 625) (2919 / 2000)
    (2199 / 5000) (409 / 1000) (391 / 1000) (1891 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (log_le_of_anchor (by norm_num) (by norm_num) log_25_16_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_3_2_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_40_27_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_36_25_le (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · linarith [log_pow2_ge 33]
  · linarith [log_pow2_le 33]
  · linarith [log_pow2_le 34]
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (54 : ℝ) = 2 * (3 : ℝ) ^ (3 : ℕ) by norm_num,
        show (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (54 : ℝ) = 2 * (3 : ℝ) ^ (3 : ℕ) by norm_num,
        show (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]
  · rw [show (1 : ℝ) - 14 / 15 = (15 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg,
        show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_three_lt_d9, Real.log_five_lt_d9]

private lemma olson_I6 {N k : ℕ} (hlo : 2 ^ 34 ≤ N) (hhi : N ≤ 2 ^ 35)
    (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ (harmonic N : ℝ) - (11 : ℝ) / 4) :
    ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ) := by
  refine olson_on_interval hk1 hk (2 ^ 34) (2 ^ 35) 4017668 131072 hlo hhi (by omega)
    (by omega) (by omega) (32 / 15) (17 / 18) (by norm_num) (by norm_num) (by norm_num)
    (23567 / 1000) (235671 / 10000) (121301 / 5000) (947 / 1250) (7577 / 10000) (3613 / 1250)
    ?_ ?_ ?_ ?_ ?_ ?_
    362 2004 2580 362 18390 (3 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (5393 / 5000) (2301 / 2500) (4581 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (15499 / 10000) (15043 / 10000) (14783 / 10000) (14599 / 10000)
    (4383 / 10000) (1021 / 2500) (3909 / 10000) (757 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (log_le_of_anchor (by norm_num) (by norm_num) log_25_16_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_3_2_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_40_27_le (by norm_num))
    (log_le_of_anchor (by norm_num) (by norm_num) log_36_25_le (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · linarith [log_pow2_ge 34]
  · linarith [log_pow2_le 34]
  · linarith [log_pow2_le 35]
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num,
        show (15 : ℝ) = 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [Real.log_two_gt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num,
        show (15 : ℝ) = 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  · rw [show (1 : ℝ) - 17 / 18 = (18 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg,
        show (18 : ℝ) = 2 * (3 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

/-- **Olson Regime Representability (`190000 ≤ N ≤ 2^35`):**
Every integer `1 ≤ k ≤ H_N - 11/4` is a sum of distinct unit fractions with denominators
in `{1, ..., N}`. -/
theorem olson_regime_representable (N k : ℕ) (hN_lo : 190000 ≤ N) (hN_hi : N ≤ 2 ^ 35)
    (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ (harmonic N : ℝ) - (11 : ℝ) / 4) :
    ∃ A ⊆ Finset.Icc 1 N, ∑ n ∈ A, (1 : ℚ) / n = (k : ℚ) := by
  by_cases h1 : N ≤ 2 ^ 19
  · exact olson_I1 hN_lo h1 hk1 hk
  · by_cases h2 : N ≤ 2 ^ 22
    · exact olson_I2 (by omega) h2 hk1 hk
    · by_cases h3 : N ≤ 2 ^ 28
      · exact olson_I3 (by omega) h3 hk1 hk
      · by_cases h4 : N ≤ 2 ^ 33
        · exact olson_I4 (by omega) h4 hk1 hk
        · by_cases h5 : N ≤ 2 ^ 34
          · exact olson_I5 (by omega) h5 hk1 hk
          · exact olson_I6 (by omega) hN_hi hk1 hk

end Erdos308Ws53OlsonBudget
