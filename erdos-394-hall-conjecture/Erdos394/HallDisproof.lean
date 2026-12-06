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

/-!
# Disproof of the Erdős–Hall conjecture (`Erdos394.erdos_394.variants.hall_conjecture`)

Let $t_2(n)$ be the least positive integer $m$ such that $n \mid m(m + 1)$.
Erdős and Hall conjectured that $\sum_{n \le x} t_2(n) = o(x^2 / (\log x)^c)$ for every
$c < \log 2$. We disprove this at $c = 2/3 < \log 2$ by proving that for all sufficiently large
$x$, $\sum_{1 \le n \le \lfloor x \rfloor} t_2(n) \ge x^2 / (\log x)^{2/3}$.

The proof has four self-contained elementary parts:
1. Real-analytic, factorial, and Chebyshev prime-block lower bounds.
2. Elementary Mertens lower bound on $\sum_{y < p \le z} 1/p$ via Legendre's formula and
   summation by parts.
3. Elementary Selberg sieve Brun–Titchmarsh upper bound on primes in arithmetic progressions.
4. Large-deviation counting on $S = \{P p_k \in (x/4, x] : P = p_1 \cdots p_m,\ y < p_i \le z\}$
   with $m = \lfloor \frac{1}{2} \log \log x \rfloor$.
-/

@[expose] public section

namespace Erdos394HallDisproof

open Finset Filter
open scoped Asymptotics Nat ArithmeticFunction.Moebius

/- ### Section 1: Elementary real, factorial, and Chebyshev prime-block bounds -/

private lemma exp_one_le_one_add_inv_pow_succ (m : ℕ) (hm : 1 ≤ m) :
    Real.exp 1 ≤ (((m : ℝ) + 1) / (m : ℝ)) ^ (m + 1) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlog : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ (m : ℝ) / ((m : ℝ) + 1) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
    rw [Real.log_div hm1.ne' hm0.ne']
    rw [Real.log_div hm0.ne' hm1.ne'] at hlog
    have hsub : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
      field_simp; ring
    linarith
  have hmul : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
    have h2 := mul_le_mul_of_nonneg_left h1 hm1.le
    have h3 : ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) = 1 := by field_simp
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hexp := Real.exp_le_exp.mpr hmul
  rwa [← Real.log_pow, Real.exp_log (by positivity)] at hexp

private lemma factorial_le_exp_mul (m : ℕ) (hm : 1 ≤ m) :
    (m ! : ℝ) ≤ Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp [pow_one]
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := by positivity
    have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hstep := exp_one_le_one_add_inv_pow_succ n hn
    have hpow : (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n ≤
        (((n : ℝ) + 1) / Real.exp 1) ^ (n + 1) := by
      have h1 : (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n * Real.exp 1 ≤
          (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n * (((n : ℝ) + 1) / (n : ℝ)) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      have h2 : (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n * (((n : ℝ) + 1) / (n : ℝ)) ^ (n + 1) =
          (((n : ℝ) + 1) / Real.exp 1) ^ (n + 1) * Real.exp 1 := by
        rw [div_pow, div_pow, div_pow, pow_succ, pow_succ, pow_succ]
        field_simp
      nlinarith
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h3 : ((n : ℝ) + 1) * (n ! : ℝ) ≤
        ((n : ℝ) + 1) * (Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have h4 : ((n : ℝ) + 1) * (Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) =
        Real.exp 1 * ((n : ℝ) + 1) * ((n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := by ring
    have h5 : Real.exp 1 * ((n : ℝ) + 1) * ((n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) ≤
        Real.exp 1 * ((n : ℝ) + 1) * (((n : ℝ) + 1) / Real.exp 1) ^ (n + 1) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    linarith

private lemma log_le_four_mul_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)
  rw [Real.log_rpow hx0] at h1
  linarith

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
  rw [Real.log_sqrt hx0.le] at h1
  linarith

private lemma log_succ_le_harmonic (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := by
  induction z with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hdiff : Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      rw [← Real.log_div hk2.ne' hk1.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
      have heq : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by field_simp; ring
      linarith
    push_cast
    have h12 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [h12]
    linarith

private lemma log_le_harmonic {z : ℕ} (hz : 1 ≤ z) :
    Real.log (z : ℝ) ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := by
  have hz0 : (0 : ℝ) < z := by positivity
  exact (Real.log_le_log hz0 (by linarith)).trans (log_succ_le_harmonic z)

private lemma log_factorial_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n ! : ℝ) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hfac : (0 : ℝ) < (n ! : ℝ) := by positivity
  have h1 : (n : ℝ) ^ n / (n ! : ℝ) ≤ Real.exp n :=
    Real.pow_div_factorial_le_exp (n : ℝ) hn0.le n
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_div (pow_pos hn0 n).ne' hfac.ne', Real.log_pow, Real.log_exp] at h2
  linarith

private lemma log_factorial_le {n : ℕ} (_hn : 1 ≤ n) :
    Real.log (n ! : ℝ) ≤ (n : ℝ) * Real.log n := by
  have hle : n ! ≤ n ^ n := Nat.factorial_le_pow n
  have h1 : ((n ! : ℕ) : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hle
  have h2 := Real.log_le_log (by positivity) h1
  rw [Nat.cast_pow, Real.log_pow] at h2
  exact h2

private lemma prime_block_lower {X : ℕ} (hX : 2 * 10 ^ 8 ≤ X) :
    (X : ℝ) / (4 * Real.log X) ≤
      (((Finset.Ioc (X / 4) X).filter Nat.Prime).card : ℝ) := by
  have hXpos : (0 : ℝ) < X := by positivity
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hth_ge : (X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1) -
      2 * Real.sqrt X * Real.log X ≤ Chebyshev.theta X := by
    have h := Chebyshev.theta_ge X
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hth_le : Chebyshev.theta ((X / 4 : ℕ) : ℝ) ≤ Real.log 4 * ((X / 4 : ℕ) : ℝ) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  have hdiv4 : ((X / 4 : ℕ) : ℝ) ≤ (X : ℝ) / 4 := by
    have : 4 * (X / 4) ≤ X := Nat.mul_div_le X 4
    have : (4 : ℝ) * ((X / 4 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
    linarith
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hth_le' : Chebyshev.theta ((X / 4 : ℕ) : ℝ) ≤ (Real.log 2 / 2) * (X : ℝ) := by
    have hlog4pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h1 : Real.log 4 * ((X / 4 : ℕ) : ℝ) ≤ Real.log 4 * ((X : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hdiv4 hlog4pos
    rw [hlog4] at h1 hth_le
    have h2 : 2 * Real.log 2 * ((X : ℝ) / 4) = Real.log 2 / 2 * (X : ℝ) := by ring
    linarith
  have hX_quarter : (104 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (104 : ℝ) ^ (4 : ℕ) ≤ (X : ℝ) := by
      have : 104 ^ 4 ≤ X := by omega
      exact_mod_cast this
    have h2 : ((104 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_natCast (104 : ℝ) 4, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have hX_three_quarter : (X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) := by
    rw [← Real.rpow_add hXpos]
    norm_num
  have hsqrt_mul_q : Real.sqrt (X : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]
    norm_num
  have hlogX_le : Real.log (X : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 4) :=
    log_le_four_mul_rpow_quarter hX1
  have h2sqrtlog : 2 * Real.sqrt X * Real.log X ≤ 8 * (X : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 : 2 * Real.sqrt X * Real.log X ≤ 2 * Real.sqrt X * (4 * (X : ℝ) ^ ((1 : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_left hlogX_le (by positivity)
    linarith [hsqrt_mul_q]
  have hlogX1_le : Real.log ((X : ℝ) + 1) ≤ 2 * (X : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 : Real.log ((X : ℝ) + 1) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log X :=
      Real.log_mul (by norm_num) hXpos.ne'
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hq_le : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) / 104 := by
      have hsq : (104 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 4) ≤
          (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right hX_quarter (by positivity)
      have hsq2 : (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hXpos]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      linarith
    have h1_le : (1 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow hX1 (by positivity)
    linarith
  have hloss : 10 * (X : ℝ) ^ ((3 : ℝ) / 4) ≤ (10 / 104 : ℝ) * (X : ℝ) := by
    have h1 : 104 * (X : ℝ) ^ ((3 : ℝ) / 4) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
      nlinarith [Real.rpow_pos_of_pos hXpos ((3 : ℝ) / 4)]
    rw [hX_three_quarter] at h1
    linarith
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdiff_ge : (X : ℝ) / 4 ≤ Chebyshev.theta X - Chebyshev.theta ((X / 4 : ℕ) : ℝ) := by
    nlinarith
  have hdiff_eq : Chebyshev.theta X - Chebyshev.theta ((X / 4 : ℕ) : ℝ) =
      ∑ p ∈ (Finset.Ioc (X / 4) X).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log X, Chebyshev.theta_eq_sum_primesLE_log (X / 4)]
    have hsub : Nat.primesLE (X / 4) ⊆ Nat.primesLE X := by
      intro p hp
      rw [Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans (Nat.div_le_self X 4), hp.2⟩
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    congr 1
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hle, hp⟩, hnot⟩
      refine ⟨⟨?_, hle⟩, hp⟩
      by_contra hle4
      exact hnot ⟨by omega, hp⟩
    · rintro ⟨⟨hgt, hle⟩, hp⟩
      exact ⟨⟨hle, hp⟩, fun h => by omega⟩
  have hsum_le : ∑ p ∈ (Finset.Ioc (X / 4) X).filter Nat.Prime, Real.log (p : ℝ) ≤
      (((Finset.Ioc (X / 4) X).filter Nat.Prime).card : ℝ) * Real.log X := by
    calc ∑ p ∈ (Finset.Ioc (X / 4) X).filter Nat.Prime, Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Ioc (X / 4) X).filter Nat.Prime, Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
          exact Real.log_le_log (by exact_mod_cast hp.2.pos) (by exact_mod_cast hp.1.2)
      _ = (((Finset.Ioc (X / 4) X).filter Nat.Prime).card : ℝ) * Real.log X := by
          simp
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/- ### Section 2: Elementary Mertens lower bound (no integrals) -/

private lemma sum_log_div_mul_pred_le (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 6 := by
  have hsub : Nat.primesLE n ⊆ Finset.Icc 2 n := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    exact Finset.mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩
  have h1 : ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
    rw [Finset.mem_Icc] at hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
    exact div_nonneg (Real.log_nonneg hm1) (by nlinarith)
  have hterm : ∀ m ∈ Finset.Icc 2 n,
      Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        6 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
    have hlogm : Real.log (m : ℝ) ≤ 2 * Real.sqrt m := log_le_two_mul_sqrt (by linarith)
    have hm1cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    rw [hm1cast]
    have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsm1 : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hden1 : 0 < Real.sqrt (m : ℝ) * ((m : ℝ) - 1) := mul_pos hsm hm1pos
    have hsq_m : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
    have hsq_m1 : Real.sqrt ((m : ℝ) - 1) ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt (by linarith)
    have hstep1 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        2 / (Real.sqrt (m : ℝ) * ((m : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (by nlinarith) hden1]
      have hmul := mul_le_mul_of_nonneg_right hlogm hden1.le
      have heq : 2 * Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) * ((m : ℝ) - 1)) =
          2 * ((m : ℝ) * ((m : ℝ) - 1)) := by nlinarith [hsq_m]
      linarith
    have hstep2 : 2 / (Real.sqrt (m : ℝ) * ((m : ℝ) - 1)) ≤
        6 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) := by
      have hdiff : 1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ) =
          1 / (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) - 1) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1))) := by
        have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1) := by positivity
        have hprod : (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) = 1 := by
          nlinarith [hsq_m, hsq_m1]
        field_simp
        linarith
      rw [hdiff]
      have hle3 : Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1) ≤ 3 * Real.sqrt ((m : ℝ) - 1) := by
        have : Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m : ℝ) - 1) := by
          nlinarith [hsq_m, hsq_m1, hm2, hsm, hsm1]
        linarith
      have hden_pos : 0 < Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) - 1) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) := by positivity
      have hmul_le : Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) - 1) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) ≤
          3 * (Real.sqrt (m : ℝ) * ((m : ℝ) - 1)) := by
        have hsq : Real.sqrt ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1) = (m : ℝ) - 1 := by
          nlinarith [hsq_m1]
        nlinarith [mul_le_mul_of_nonneg_left hle3 (mul_nonneg hsm.le hsm1.le), hsq]
      rw [mul_one_div, div_le_div_iff₀ hden1 hden_pos]
      linarith
    exact hstep1.trans hstep2
  have h2 : ∑ m ∈ Finset.Icc 2 n,
      6 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) ≤ 6 := by
    rw [← Finset.mul_sum]
    have hteles : ∀ k : ℕ, ∑ m ∈ Finset.Icc 2 k,
        (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) ≤ 1 := by
      intro k
      induction k with
      | zero => simp
      | succ r ihr =>
        by_cases hr : r < 1
        · have : r = 0 := by omega
          subst this; simp
        · have hIcc : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          by_cases hr1 : r = 1
          · subst hr1
            simp only [Finset.Icc_eq_empty (by omega : ¬ (2 ≤ 1)), Finset.sum_empty, add_zero,
              add_tsub_cancel_right, Nat.cast_one, Real.sqrt_one, div_one]
            have : 0 ≤ 1 / Real.sqrt ((1 + 1 : ℕ) : ℝ) := by positivity
            linarith
          · have hr2 : 2 ≤ r := by omega
            -- Prove exact telescoping formula by induction on r ≥ 1
            have htel : ∀ t : ℕ, 1 ≤ t → ∑ m ∈ Finset.Icc 2 t,
                (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) =
                1 - 1 / Real.sqrt (t : ℝ) := by
              intro t ht
              induction t, ht using Nat.le_induction with
              | base => simp
              | succ u hu ihu =>
                have hI : Finset.Icc 2 (u + 1) = insert (u + 1) (Finset.Icc 2 u) := by
                  ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hI, Finset.sum_insert (by simp), ihu]
                simp only [add_tsub_cancel_right]
                ring
            rw [htel r (by omega)]
            simp only [add_tsub_cancel_right]
            have : 0 ≤ 1 / Real.sqrt ((r + 1 : ℕ) : ℝ) := by positivity
            linarith
    linarith [hteles n]
  exact h1.trans ((Finset.sum_le_sum hterm).trans h2)

private noncomputable def mertensA (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)

private lemma log_factorial_eq_sum_padicValNat (n : ℕ) :
    Real.log (n ! : ℝ) = ∑ p ∈ Nat.primesLE n, (padicValNat p (n !) : ℝ) * Real.log (p : ℝ) := by
  have hfac0 : n ! ≠ 0 := Nat.factorial_ne_zero n
  have hprod : n ! = ∏ p ∈ (n !).primeFactors, p ^ (n !).factorization p :=
    (Nat.prod_factorization_pow_eq_self hfac0).symm
  have hpf : (n !).primeFactors = Nat.primesLE n := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨(Nat.Prime.dvd_factorial hp).mp hdvd, hp⟩
    · rintro ⟨hle, hp⟩
      exact ⟨hp, (Nat.Prime.dvd_factorial hp).mpr hle, hfac0⟩
  have hcast : (n ! : ℝ) = ∏ p ∈ Nat.primesLE n, ((p : ℝ) ^ (n !).factorization p) := by
    conv_lhs => rw [hprod, hpf]
    push_cast
    rfl
  rw [hcast, Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.mem_primesLE] at hp
    rw [Real.log_pow]
    have : Fact p.Prime := ⟨hp.2⟩
    rw [Nat.factorization_def _ hp.2]
  · intro p hp
    rw [Nat.mem_primesLE] at hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.2.ne_zero)

private lemma mertensA_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 7 ≤ mertensA n ∧ mertensA n ≤ Real.log (n : ℝ) + 2 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlogf := log_factorial_eq_sum_padicValNat n
  constructor
  · have hup : Real.log (n ! : ℝ) ≤ (n : ℝ) * mertensA n +
        (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [hlogf, mertensA, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Nat.mem_primesLE] at hp
      have : Fact p.Prime := ⟨hp.2⟩
      have hv_lt : (p - 1) * padicValNat p (n !) < n :=
        sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega)
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
        linarith
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
      have hv_le : (padicValNat p (n !) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
        rw [le_div_iff₀ hp1]
        have hcast : (((p - 1 : ℕ) : ℝ) * (padicValNat p (n !) : ℝ)) ≤ (n : ℝ) := by
          exact_mod_cast hv_lt.le
        rw [Nat.cast_sub hp.2.one_le, Nat.cast_one] at hcast
        linarith
      have hdecomp : (n : ℝ) / ((p : ℝ) - 1) =
          (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp; ring
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
      have hmul := mul_le_mul_of_nonneg_right hv_le hlogp
      rw [hdecomp] at hmul
      have hrhs : ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) =
          (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
          (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
      linarith
    have htail := sum_log_div_mul_pred_le n
    have hge := log_factorial_ge hn
    have hmul_tail : (n : ℝ) * ∑ p ∈ Nat.primesLE n,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 6 * (n : ℝ) := by nlinarith
    nlinarith
  · have hlo : (n : ℝ) * mertensA n - Chebyshev.theta n ≤ Real.log (n ! : ℝ) := by
      rw [hlogf, mertensA, Chebyshev.theta_eq_sum_primesLE_log n, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Nat.mem_primesLE] at hp
      have : Fact p.Prime := ⟨hp.2⟩
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
      have hdiv_le : n / p ≤ padicValNat p (n !) := by
        rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log p n))]
        have h1mem : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) := by
          rw [Finset.mem_Ico]
          exact ⟨le_rfl, Nat.succ_le_succ (Nat.log_pos hp.2.one_lt hp.1)⟩
        simpa using Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
      have hdiv_real : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
        have hlt : n < p * (n / p + 1) := Nat.lt_mul_div_succ n hp.2.pos
        have hcast : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hp0]
        linarith
      have hv_ge : (n : ℝ) / (p : ℝ) - 1 ≤ (padicValNat p (n !) : ℝ) :=
        hdiv_real.trans (Nat.cast_le.mpr hdiv_le)
      have hmul := mul_le_mul_of_nonneg_right hv_ge hlogp
      have hlhs : (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
          ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      linarith
    have hle := log_factorial_le hn
    have hth : Chebyshev.theta n ≤ Real.log 4 * n := Chebyshev.theta_le_log4_mul_x (by positivity)
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    nlinarith

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h := Real.log_lt_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at h

private lemma log_log_step {n : ℕ} (hn : 3 ≤ n) :
    Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ)) ≤
      (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) +
        (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    exact one_lt_log_three.trans_le (Real.log_le_log (by norm_num) h3)
  have hlogn1_gt1 : 1 < Real.log ((n : ℝ) + 1) :=
    hlogn_gt1.trans (Real.log_lt_log hn0 (by linarith))
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogn1_pos : 0 < Real.log ((n : ℝ) + 1) := by linarith
  have h1 : Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ)) ≤
      (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
    rw [← Real.log_div hlogn1_pos.ne' hlogn_pos.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hlogn1_pos hlogn_pos)
    have heq : Real.log ((n : ℝ) + 1) / Real.log (n : ℝ) - 1 =
        (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      field_simp
    linarith
  have hdiff : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div hn1.ne' hn0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hn1 hn0)
    have heq : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp; ring
    linarith
  have hdiff_nn : 0 ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log hn0 (by linarith))
  have hgap : (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log (n : ℝ) -
      (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) ≤
      1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    have hident : (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log (n : ℝ) -
        (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) =
        (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ^ 2 /
          (Real.log (n : ℝ) * Real.log ((n : ℝ) + 1)) := by
      field_simp
    rw [hident]
    have hnum : (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hdiff_nn hdiff 2
    have hden : (1 : ℝ) ≤ Real.log (n : ℝ) * Real.log ((n : ℝ) + 1) := by nlinarith
    have hle1 : (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ^ 2 /
        (Real.log (n : ℝ) * Real.log ((n : ℝ) + 1)) ≤ (1 / (n : ℝ)) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hm1cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    rw [hm1cast]
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hle2 : (1 / (n : ℝ)) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
      have hr : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
        field_simp; ring
      rw [hr, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hle1.trans hle2
  linarith

private lemma mertensA_sub_pred (n : ℕ) (hn : 1 ≤ n) :
    mertensA n - mertensA (n - 1) = if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0 := by
  unfold mertensA
  have hsub : Nat.primesLE (n - 1) ⊆ Nat.primesLE n := by
    intro p hp; rw [Nat.mem_primesLE] at hp ⊢; exact ⟨by omega, hp.2⟩
  by_cases hp : n.Prime
  · have hEq : Nat.primesLE n = insert n (Nat.primesLE (n - 1)) := by
      ext p; simp only [Nat.mem_primesLE, Finset.mem_insert]
      constructor
      · rintro ⟨hle, hpr⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hpr⟩
      · rintro (rfl | ⟨hle, hpr⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, hpr⟩
    have hnotmem : n ∉ Nat.primesLE (n - 1) := by
      rw [Nat.mem_primesLE]; omega
    rw [hEq, Finset.sum_insert hnotmem, ite_eq_left hp]
    ring
  · have hEq : Nat.primesLE n = Nat.primesLE (n - 1) := by
      ext p; simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hle, hpr⟩
        refine ⟨?_, hpr⟩
        have hne : p ≠ n := fun h => hp (h ▸ hpr)
        omega
      · rintro ⟨hle, hpr⟩; exact ⟨by omega, hpr⟩
    rw [hEq, ite_eq_right hp, sub_self]

private lemma sum_by_parts_Ioc (f g : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    ∑ n ∈ Finset.Ioc a b, (f n - f (n - 1)) * g n =
      f b * g b - f a * g (a + 1) +
        ∑ n ∈ Finset.Ico (a + 1) b, f n * (g n - g (n + 1)) := by
  have h1 : ∀ k : ℕ, a < k →
      ∑ n ∈ Finset.Ioc a k, (f n - f (n - 1)) * g n =
        f k * g k - f a * g (a + 1) +
          ∑ n ∈ Finset.Ico (a + 1) k, f n * (g n - g (n + 1)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hIoc : Finset.Ioc a (a + 1) = {a + 1} := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [hIoc, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty]
      simp only [add_tsub_cancel_right]
      ring
    | succ r hr ihr =>
      have hIoc : Finset.Ioc a (r + 1) = insert (r + 1) (Finset.Ioc a r) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIco : Finset.Ico (a + 1) (r + 1) = insert r (Finset.Ico (a + 1) r) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ihr, hIco, Finset.sum_insert (by simp)]
      simp only [add_tsub_cancel_right]
      ring
  exact h1 b hab

private lemma mertens_inv_prime_sum_lower {a b : ℕ} (ha : 3 ≤ a) (hab : a < b) :
    Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a : ℝ) + 1)) - 15 ≤
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hsum_eq : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ n ∈ Finset.Ioc a b, (mertensA n - mertensA (n - 1)) * (1 / Real.log (n : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    rw [mertensA_sub_pred n (by omega)]
    by_cases hp : n.Prime
    · rw [ite_eq_left hp, ite_eq_left hp]
      have hlog0 : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      field_simp
    · simp [hp]
  rw [hsum_eq, sum_by_parts_Ioc mertensA (fun n => 1 / Real.log (n : ℝ)) hab]
  have hloga1_gt1 : 1 < Real.log ((a : ℝ) + 1) := by
    have : (3 : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast (show 3 ≤ a + 1 by omega)
    exact one_lt_log_three.trans_le (Real.log_le_log (by norm_num) this)
  have hlogb_gt1 : 1 < Real.log (b : ℝ) := by
    have : (3 : ℝ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
    exact one_lt_log_three.trans_le (Real.log_le_log (by norm_num) this)
  have hAb := (mertensA_bounds (show 1 ≤ b by omega)).1
  have hAa := (mertensA_bounds (show 1 ≤ a by omega)).2
  have hb_term : 1 - 7 / Real.log (b : ℝ) ≤ mertensA b * (1 / Real.log (b : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right hAb (by positivity : 0 ≤ 1 / Real.log (b : ℝ))
    have hlogb_ne : Real.log (b : ℝ) ≠ 0 := by linarith
    have heq : (Real.log (b : ℝ) - 7) * (1 / Real.log (b : ℝ)) = 1 - 7 / Real.log (b : ℝ) := by
      field_simp
    linarith
  have ha_term : mertensA a * (1 / Real.log (((a + 1 : ℕ) : ℝ))) ≤
      1 + 2 / Real.log ((a : ℝ) + 1) := by
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have h1 : mertensA a ≤ Real.log ((a : ℝ) + 1) + 2 := by
      linarith [Real.log_le_log ha0 (by linarith : (a : ℝ) ≤ (a : ℝ) + 1)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / Real.log ((a : ℝ) + 1))
    have hlog_ne : Real.log ((a : ℝ) + 1) ≠ 0 := by linarith
    have heq : (Real.log ((a : ℝ) + 1) + 2) * (1 / Real.log ((a : ℝ) + 1)) =
        1 + 2 / Real.log ((a : ℝ) + 1) := by field_simp
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hmid : ∑ n ∈ Finset.Ico (a + 1) b,
      (Real.log (n : ℝ) - 7) * (1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ))) ≤
      ∑ n ∈ Finset.Ico (a + 1) b,
        mertensA n * (1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ))) := by
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    have hAn := (mertensA_bounds (show 1 ≤ n by omega)).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlogn1 : Real.log (n : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ)) :=
      Real.log_le_log hn0 (by exact_mod_cast (show n ≤ n + 1 by omega))
    have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ)) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hlogn hlogn1)
    exact mul_le_mul_of_nonneg_right hAn hdiff_nn
  have hsplit : ∑ n ∈ Finset.Ico (a + 1) b,
      (Real.log (n : ℝ) - 7) * (1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ))) =
      ∑ n ∈ Finset.Ico (a + 1) b,
        (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) -
      7 * (1 / Real.log ((a : ℝ) + 1) - 1 / Real.log (b : ℝ)) := by
    have hterm_eq : ∀ n ∈ Finset.Ico (a + 1) b,
        (Real.log (n : ℝ) - 7) * (1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ))) =
        (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) -
        7 * (1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ))) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hlogn : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
      have hlogn1 : Real.log ((n : ℝ) + 1) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))).ne'
      rw [Nat.cast_add, Nat.cast_one]
      field_simp
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htel : ∀ k : ℕ, a + 1 ≤ k →
        ∑ n ∈ Finset.Ico (a + 1) k,
          (1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ))) =
        1 / Real.log ((a : ℝ) + 1) - 1 / Real.log (k : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp [Nat.cast_add, Nat.cast_one]
      | succ r hr ihr =>
        have hI : Finset.Ico (a + 1) (r + 1) = insert r (Finset.Ico (a + 1) r) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ihr]
        ring
    rw [htel b (by omega)]
  have hloglog_sum :
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a : ℝ) + 1)) -
        (1 / (a : ℝ) - 1 / ((b - 1 : ℕ) : ℝ)) ≤
      ∑ n ∈ Finset.Ico (a + 1) b,
        (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) := by
    have hstep : ∑ n ∈ Finset.Ico (a + 1) b,
        (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) ≤
      ∑ n ∈ Finset.Ico (a + 1) b,
        ((Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) +
          (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ))) := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_Ico] at hn
      exact log_log_step (by omega)
    rw [Finset.sum_add_distrib] at hstep
    have htel1 : ∀ k : ℕ, a + 1 ≤ k →
        ∑ n ∈ Finset.Ico (a + 1) k,
          (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) =
        Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((a : ℝ) + 1)) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp [Nat.cast_add, Nat.cast_one]
      | succ r hr ihr =>
        have hI : Finset.Ico (a + 1) (r + 1) = insert r (Finset.Ico (a + 1) r) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ihr, Nat.cast_add, Nat.cast_one]
        ring
    have htel2 : ∀ k : ℕ, a + 1 ≤ k →
        ∑ n ∈ Finset.Ico (a + 1) k, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
        1 / (a : ℝ) - 1 / ((k - 1 : ℕ) : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ r hr ihr =>
        have hI : Finset.Ico (a + 1) (r + 1) = insert r (Finset.Ico (a + 1) r) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ihr]
        simp only [add_tsub_cancel_right]
        ring
    rw [htel1 b (by omega), htel2 b (by omega)] at hstep
    linarith
  have h1a : 1 / (a : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ a by omega)
  have h1b1 : 0 ≤ 1 / ((b - 1 : ℕ) : ℝ) := by positivity
  have hinv_a1 : 1 / Real.log ((a : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hinv_b : 0 ≤ 1 / Real.log (b : ℝ) := by positivity
  have h7b : 7 / Real.log (b : ℝ) = 7 * (1 / Real.log (b : ℝ)) := by ring
  have h2a : 2 / Real.log ((a : ℝ) + 1) = 2 * (1 / Real.log ((a : ℝ) + 1)) := by ring
  linarith

/- ### Section 3: Elementary Selberg sieve Brun–Titchmarsh bound -/

private lemma totient_ratio_eq_prod {m : ℕ} (hm : 1 ≤ m) :
    ∏ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) - 1) = (m : ℝ) / (Nat.totient m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hphi0 : (Nat.totient m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  have hnat := Nat.totient_mul_prod_primeFactors m
  have hreal : (Nat.totient m : ℝ) * ∏ p ∈ m.primeFactors, (p : ℝ) =
      (m : ℝ) * ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
    have h1 : ((Nat.totient m * ∏ p ∈ m.primeFactors, p : ℕ) : ℝ) =
        ((m * ∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at h1
    have h2 : ∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ) =
        ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    rw [h2] at h1
    exact h1
  have hden0 : ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  rw [Finset.prod_div_distrib, div_eq_div_iff hden0 hphi0]
  linarith

private lemma geom_sum_inv_prime_le {p : ℕ} (hp : p.Prime) (z : ℕ) :
    ∑ e ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr : (1 : ℝ) / (p : ℝ) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq (by linarith)] at h
    linarith
  rw [geom_sum_eq hr]
  have h1r : (1 : ℝ) - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
  have hnum : 1 - ((1 : ℝ) / (p : ℝ)) ^ (z + 1) ≤ 1 := by
    have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (z + 1) := by positivity
    linarith
  have hrew : (((1 : ℝ) / (p : ℝ)) ^ (z + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
      (1 - ((1 : ℝ) / (p : ℝ)) ^ (z + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hrew, h1r]
  have hpos : 0 < ((p : ℝ) - 1) / (p : ℝ) := div_pos (by linarith) (by linarith)
  calc (1 - ((1 : ℝ) / (p : ℝ)) ^ (z + 1)) / (((p : ℝ) - 1) / (p : ℝ))
      ≤ 1 / (((p : ℝ) - 1) / (p : ℝ)) := div_le_div_of_nonneg_right hnum hpos.le
    _ = (p : ℝ) / ((p : ℝ) - 1) := by field_simp

private lemma smooth_inv_sum_le {m : ℕ} (hm : 1 ≤ m) (z : ℕ) :
    ∑ s ∈ (Finset.Icc 1 z).filter (fun s => s.primeFactors ⊆ m.primeFactors),
      (1 : ℝ) / (s : ℝ) ≤ (m : ℝ) / (Nat.totient m : ℝ) := by
  classical
  let S := (Finset.Icc 1 z).filter (fun s => s.primeFactors ⊆ m.primeFactors)
  let toExp : ℕ → (m.primeFactors → Fin (z + 1)) := fun s p =>
    ⟨min (s.factorization p.1) z, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hval_eq : ∀ s ∈ S, ∀ p : m.primeFactors, (toExp s p : ℕ) = s.factorization p.1 := by
    intro s hs p
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hs
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hle_z : s.factorization p.1 ≤ z := by
      have hpow_le : p.1 ^ s.factorization p.1 ≤ s :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd s p.1)
      have hlt_pow : s.factorization p.1 < 2 ^ s.factorization p.1 := Nat.lt_two_pow_self
      have h2p : 2 ^ s.factorization p.1 ≤ p.1 ^ s.factorization p.1 :=
        Nat.pow_le_pow_left hp.two_le _
      exact (hlt_pow.le.trans (h2p.trans (hpow_le.trans hs.1.2)))
    exact Nat.min_eq_left hle_z
  have hprod_eq : ∀ s ∈ S, (s : ℝ) = ∏ p : m.primeFactors, (p.1 : ℝ) ^ (toExp s p : ℕ) := by
    intro s hs
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hs
    have hs0 : s ≠ 0 := by omega
    have hsub : s.primeFactors ⊆ m.primeFactors := hs.2
    have hnat : s = ∏ p ∈ m.primeFactors, p ^ s.factorization p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hs0]
      rw [Nat.prod_factorization_eq_prod_primeFactors]
      refine Finset.prod_subset hsub fun p hp hpnot => ?_
      have h0 : s.factorization p = 0 := by
        by_contra hne
        exact hpnot (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_factorization_pos hne, hs0⟩)
      simp [h0]
    have hcast : (s : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ s.factorization p) := by
      conv_lhs => rw [hnat]
      push_cast; rfl
    rw [hcast, ← Finset.prod_attach m.primeFactors]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [hval_eq s (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hs.1, hs.2⟩) p]
  have hinj : Set.InjOn toExp S := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 := hprod_eq s₁ hs₁
    have h2 := hprod_eq s₂ hs₂
    rw [heq] at h1
    exact_mod_cast (h1.trans h2.symm)
  have hsum_le : ∑ s ∈ S, (1 : ℝ) / (s : ℝ) ≤
      ∑ f : m.primeFactors → Fin (z + 1), ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p : ℕ) := by
    calc ∑ s ∈ S, (1 : ℝ) / (s : ℝ)
        = ∑ s ∈ S, ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (toExp s p : ℕ) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [hprod_eq s hs, one_div, ← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [one_div, inv_pow]
      _ = ∑ f ∈ S.image toExp, ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p : ℕ) :=
          (Finset.sum_image (f := fun f : m.primeFactors → Fin (z + 1) =>
            ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p : ℕ)) hinj).symm
      _ ≤ ∑ f : m.primeFactors → Fin (z + 1),
            ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p : ℕ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
          intro f _ _; exact Finset.prod_nonneg fun p _ => by positivity
  have hprod_sum :
      ∑ f : m.primeFactors → Fin (z + 1),
        ∏ p : m.primeFactors, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p : ℕ) =
      ∏ p ∈ m.primeFactors, ∑ e ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ e := by
    rw [← Fintype.prod_sum (fun (p : m.primeFactors) (e : Fin (z + 1)) =>
      ((1 : ℝ) / (p.1 : ℝ)) ^ (e : ℕ)), ← Finset.prod_attach m.primeFactors]
    refine Finset.prod_congr rfl fun p _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun e => ((1 : ℝ) / (p.1 : ℝ)) ^ e) (z + 1)
  have hprod_le : ∏ p ∈ m.primeFactors, ∑ e ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤
      ∏ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
    intro p hp
    exact geom_sum_inv_prime_le (Nat.prime_of_mem_primeFactors hp) z
  rw [totient_ratio_eq_prod hm] at hprod_le
  exact hsum_le.trans (hprod_sum ▸ hprod_le)

private def selbergD (b z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d b)

private lemma mem_selbergD {b z d : ℕ} :
    d ∈ selbergD b z ↔ 1 ≤ d ∧ d ≤ z ∧ Squarefree d ∧ Nat.Coprime d b := by
  simp [selbergD, and_assoc]

private lemma one_mem_selbergD {b z : ℕ} (hz : 1 ≤ z) : 1 ∈ selbergD b z := by
  rw [mem_selbergD]
  exact ⟨le_rfl, hz, squarefree_one, Nat.coprime_one_left b⟩

private lemma dvd_mem_selbergD {b z d k : ℕ} (hd : d ∈ selbergD b z) (hkd : k ∣ d) :
    k ∈ selbergD b z := by
  rw [mem_selbergD] at hd ⊢
  have hkpos : 1 ≤ k := Nat.pos_of_dvd_of_pos hkd (by omega)
  exact ⟨hkpos, (Nat.le_of_dvd (by omega) hkd).trans hd.2.1,
    hd.2.2.1.squarefree_of_dvd hkd, hd.2.2.2.coprime_dvd_left hkd⟩

private noncomputable def selbergG (b z : ℕ) : ℝ :=
  ∑ d ∈ selbergD b z, (1 : ℝ) / (Nat.totient d : ℝ)

private lemma selbergG_pos {b z : ℕ} (hz : 1 ≤ z) : 0 < selbergG b z := by
  have h1 : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ selbergG b z :=
    Finset.single_le_sum (f := fun d => (1 : ℝ) / (Nat.totient d : ℝ))
      (fun d _ => by positivity) (one_mem_selbergD hz)
  simp only [Nat.totient_one, Nat.cast_one, div_one] at h1
  linarith

private lemma selbergG_lower {b z : ℕ} (hb : 1 ≤ b) (hz : 1 ≤ z) :
    ((Nat.totient b : ℝ) / (b : ℝ)) * Real.log z ≤ selbergG b z := by
  classical
  let Bset := (Finset.Icc 1 z).filter (fun s => s.primeFactors ⊆ b.primeFactors)
  let Tset := (Finset.Icc 1 z).filter (fun t => Nat.Coprime t b)
  have hH_le : ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) ≤
      (∑ s ∈ Bset, (1 : ℝ) / (s : ℝ)) * (∑ t ∈ Tset, (1 : ℝ) / (t : ℝ)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    let split : ℕ → ℕ × ℕ := fun n =>
      (∏ p ∈ n.primeFactors.filter (fun p => p ∣ b), p ^ n.factorization p,
       ∏ p ∈ n.primeFactors.filter (fun p => ¬ (p ∣ b)), p ^ n.factorization p)
    have hprod_split : ∀ n ∈ Finset.Icc 1 z, (split n).1 * (split n).2 = n := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have h1 := Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ∣ b)
        (fun p => p ^ n.factorization p)
      rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self (by omega)] at h1
      exact h1
    have hmaps : ∀ n ∈ Finset.Icc 1 z, split n ∈ Bset ×ˢ Tset := by
      intro n hn
      have hp := hprod_split n hn
      rw [Finset.mem_Icc] at hn
      have h1pos : 1 ≤ (split n).1 := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, zero_mul] at hp; omega
      have h2pos : 1 ≤ (split n).2 := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hp; omega
      have h1le : (split n).1 ≤ z := (Nat.le_of_dvd (by omega) ⟨(split n).2, hp.symm⟩).trans hn.2
      have h2le : (split n).2 ≤ z := (Nat.le_of_dvd (by omega) ⟨(split n).1, by rw [mul_comm, hp]⟩).trans hn.2
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1pos, h1le⟩, ?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2pos, h2le⟩, ?_⟩⟩
      · intro p hp_mem
        rw [Nat.mem_primeFactors] at hp_mem ⊢
        rcases hp_mem with ⟨hp_prime, hp_dvd, _⟩
        dsimp only [split] at hp_dvd
        have hmem := (Prime.dvd_finsetProd_iff hp_prime.prime _).mp hp_dvd
        rcases hmem with ⟨q, hq, hpdvdq⟩
        rw [Finset.mem_filter] at hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
        have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hqp).mp
          (hp_prime.dvd_of_dvd_pow hpdvdq)
        exact ⟨hp_prime, hpq ▸ hq.2, by omega⟩
      · rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
        have hp2 : p ∣ (split n).2 := hp_dvd.trans (Nat.gcd_dvd_left _ _)
        have hpb : p ∣ b := hp_dvd.trans (Nat.gcd_dvd_right _ _)
        dsimp only [split] at hp2
        obtain ⟨q, hq, hpdvdq⟩ := (Prime.dvd_finsetProd_iff hp_prime.prime _).mp hp2
        rw [Finset.mem_filter] at hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
        have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hqp).mp
          (hp_prime.dvd_of_dvd_pow hpdvdq)
        exact hq.2 (hpq ▸ hpb)
    have hinj : Set.InjOn split (Finset.Icc 1 z) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 := hprod_split n₁ hn₁
      have h2 := hprod_split n₂ hn₂
      rw [heq] at h1
      exact h1.symm.trans h2
    calc ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)
        = ∑ n ∈ Finset.Icc 1 z, ((1 : ℝ) / ((split n).1 : ℝ)) * ((1 : ℝ) / ((split n).2 : ℝ)) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hp := hprod_split n hn
          have hcast : ((split n).1 : ℝ) * ((split n).2 : ℝ) = (n : ℝ) := by exact_mod_cast hp
          rw [← hcast]; ring
      _ = ∑ x ∈ (Finset.Icc 1 z).image split,
            ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) :=
          (Finset.sum_image (f := fun x : ℕ × ℕ => ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ))) hinj).symm
      _ ≤ ∑ x ∈ Bset ×ˢ Tset, ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            fun _ _ _ => by positivity
  have hT_le : ∑ t ∈ Tset, (1 : ℝ) / (t : ℝ) ≤ selbergG b z := by
    let rad : ℕ → ℕ := fun t => ∏ p ∈ t.primeFactors, p
    have hrad_mem : ∀ t ∈ Tset, rad t ∈ selbergD b z := by
      intro t ht
      simp only [Tset, Finset.mem_filter, Finset.mem_Icc] at ht
      rw [mem_selbergD]
      have hrad_dvd : rad t ∣ t := Nat.prod_primeFactors_dvd t
      have hrad_pos : 1 ≤ rad t := Nat.pos_of_dvd_of_pos hrad_dvd (by omega)
      have hrad_sqf : Squarefree (rad t) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        have hpf_eq : (rad t).primeFactors = t.primeFactors := by
          ext q
          rw [Nat.mem_primeFactors]
          constructor
          · rintro ⟨hq, hqdvd, _⟩
            obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqdvd
            have hrp := Nat.prime_of_mem_primeFactors hr
            exact ((Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr) ▸ hr
          · intro hq
            have hqp := Nat.prime_of_mem_primeFactors hq
            exact ⟨hqp, Finset.dvd_prod_of_mem _ hq, by omega⟩
        have hpmem : p ∈ t.primeFactors := by
          rw [← hpf_eq, Nat.mem_primeFactors]
          exact ⟨hp, dvd_of_mul_left_dvd hp2, by omega⟩
        have hsplit : rad t = p * ∏ q ∈ t.primeFactors.erase p, q :=
          (Finset.mul_prod_erase t.primeFactors id hpmem).symm
        rw [hsplit, mul_dvd_mul_iff_left hp.ne_zero] at hp2
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hp2
        rw [Finset.mem_erase] at hq
        have hqp := Nat.prime_of_mem_primeFactors hq.2
        exact hq.1 ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq).symm
      exact ⟨hrad_pos, (Nat.le_of_dvd (by omega) hrad_dvd).trans ht.1.2,
        hrad_sqf, ht.2.coprime_dvd_left hrad_dvd⟩
    rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [mem_selbergD] at hd
    let divd : ℕ → ℕ := fun t => t / d
    let U := (Finset.Icc 1 z).filter (fun u => u.primeFactors ⊆ d.primeFactors)
    have hfib_maps : ∀ t ∈ Tset.filter (fun t => rad t = d), divd t ∈ U := by
      intro t ht
      simp only [Tset, Finset.mem_filter, Finset.mem_Icc] at ht
      have hdt : d ∣ t := ht.2 ▸ Nat.prod_primeFactors_dvd t
      have hu_pos : 1 ≤ t / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdt) (by omega)
      have hu_le : t / d ≤ z := (Nat.div_le_self t d).trans ht.1.1.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu_pos, hu_le⟩, fun p hp_mem => ?_⟩
      rw [Nat.mem_primeFactors] at hp_mem ⊢
      rcases hp_mem with ⟨hp, hpu, _⟩
      have hpt : p ∣ t := hpu.trans (Nat.div_dvd_of_dvd hdt)
      have hpmem : p ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpt, by omega⟩
      refine ⟨hp, ?_, by omega⟩
      rw [← ht.2]
      exact Finset.dvd_prod_of_mem _ hpmem
    have hfib_inj : Set.InjOn divd (Tset.filter (fun t => rad t = d)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, Tset, Finset.mem_filter, Finset.mem_Icc] at ht₁ ht₂
      have h1 : d ∣ t₁ := ht₁.2 ▸ Nat.prod_primeFactors_dvd t₁
      have h2 : d ∣ t₂ := ht₂.2 ▸ Nat.prod_primeFactors_dvd t₂
      have hm1 := Nat.mul_div_cancel' h1
      have hm2 := Nat.mul_div_cancel' h2
      change t₁ / d = t₂ / d at heq
      rw [← hm1, ← hm2, heq]
    have hfib_le : ∑ t ∈ Tset.filter (fun t => rad t = d), (1 : ℝ) / (t : ℝ) ≤
        ((1 : ℝ) / (d : ℝ)) * ∑ u ∈ U, (1 : ℝ) / (u : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ t ∈ Tset.filter (fun t => rad t = d), (1 : ℝ) / (t : ℝ)
          = ∑ t ∈ Tset.filter (fun t => rad t = d), ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (divd t : ℝ)) := by
            refine Finset.sum_congr rfl fun t ht => ?_
            simp only [Tset, Finset.mem_filter, Finset.mem_Icc] at ht
            have hdt : d ∣ t := ht.2 ▸ Nat.prod_primeFactors_dvd t
            have hcast : (d : ℝ) * (divd t : ℝ) = (t : ℝ) := by
              exact_mod_cast Nat.mul_div_cancel' hdt
            rw [← hcast]; ring
        _ = ∑ u ∈ (Tset.filter (fun t => rad t = d)).image divd,
              ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (u : ℝ)) :=
            (Finset.sum_image (f := fun u : ℕ => ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (u : ℝ))) hfib_inj).symm
        _ ≤ ∑ u ∈ U, ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (u : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hfib_maps)
              fun _ _ _ => by positivity
    have hU := smooth_inv_sum_le hd.1 z
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    calc ∑ t ∈ Tset.filter (fun t => rad t = d), (1 : ℝ) / (t : ℝ)
        ≤ ((1 : ℝ) / (d : ℝ)) * ((d : ℝ) / (Nat.totient d : ℝ)) :=
          hfib_le.trans (mul_le_mul_of_nonneg_left hU (by positivity))
      _ = (1 : ℝ) / (Nat.totient d : ℝ) := by field_simp
  have hB_le : ∑ s ∈ Bset, (1 : ℝ) / (s : ℝ) ≤ (b : ℝ) / (Nat.totient b : ℝ) :=
    smooth_inv_sum_le hb z
  have hlog_le : Real.log (z : ℝ) ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := log_le_harmonic hz
  have hmul : (∑ s ∈ Bset, (1 : ℝ) / (s : ℝ)) * (∑ t ∈ Tset, (1 : ℝ) / (t : ℝ)) ≤
      ((b : ℝ) / (Nat.totient b : ℝ)) * selbergG b z :=
    mul_le_mul hB_le hT_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have hcomb : Real.log (z : ℝ) ≤ ((b : ℝ) / (Nat.totient b : ℝ)) * selbergG b z :=
    hlog_le.trans (hH_le.trans hmul)
  have hb0 : (0 : ℝ) < b := by positivity
  have hphi0 : (0 : ℝ) < Nat.totient b := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have h4 := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (Nat.totient b : ℝ) / (b : ℝ))
  have hcancel : ((Nat.totient b : ℝ) / (b : ℝ)) * (((b : ℝ) / (Nat.totient b : ℝ)) * selbergG b z) =
      selbergG b z := by field_simp
  linarith

private lemma squarefree_div_totient_eq_sum_divisors {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) / (Nat.totient d : ℝ) = ∑ t ∈ d.divisors, (1 : ℝ) / (Nat.totient t : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  rw [← totient_ratio_eq_prod (Nat.pos_of_ne_zero hd0)]
  have hprod_add : ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1) =
      ∏ p ∈ d.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hprod_add, Finset.prod_one_add]
  let toDiv : Finset ℕ → ℕ := fun s => ∏ p ∈ s, p
  have hmaps : ∀ s ∈ d.primeFactors.powerset, toDiv s ∈ d.divisors := by
    intro s hs
    rw [Finset.mem_powerset] at hs
    rw [Nat.mem_divisors]
    refine ⟨?_, hd0⟩
    have h1 : ∏ p ∈ s, p ∣ ∏ p ∈ d.primeFactors, p := Finset.prod_dvd_prod_of_subset s d.primeFactors id hs
    exact h1.trans (Nat.prod_primeFactors_dvd d)
  have hsurj : ∀ t ∈ d.divisors, ∃ s ∈ d.primeFactors.powerset, toDiv s = t := by
    intro t ht
    rw [Nat.mem_divisors] at ht
    have ht_sqf : Squarefree t := hd.squarefree_of_dvd ht.1
    refine ⟨t.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono ht.1 hd0), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree ht_sqf
  have hinj : Set.InjOn toDiv d.primeFactors.powerset := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hs₁ hs₂
    have hpf : ∀ s ⊆ d.primeFactors, (∏ p ∈ s, p).primeFactors = s := by
      intro s hs
      ext p
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpdvd, _⟩
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpdvd
        have hqp := Nat.prime_of_mem_primeFactors (hs hq)
        exact ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq) ▸ hq
      · intro hp
        have hpp := Nat.prime_of_mem_primeFactors (hs hp)
        refine ⟨hpp, Finset.dvd_prod_of_mem _ hp, Finset.prod_ne_zero_iff.mpr fun q hq =>
          (Nat.prime_of_mem_primeFactors (hs hq)).ne_zero⟩
    have h1 := hpf s₁ hs₁
    have h2 := hpf s₂ hs₂
    change ∏ p ∈ s₁, p = ∏ p ∈ s₂, p at heq
    rw [← h1, ← h2, heq]
  have himg : d.primeFactors.powerset.image toDiv = d.divisors := by
    ext t
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact hmaps s hs
    · intro ht; exact hsurj t ht
  rw [← himg, Finset.sum_image (f := fun t => (1 : ℝ) / (Nat.totient t : ℝ)) hinj]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_powerset] at hs
  have htot : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (Nat.totient (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
    intro s hs_p
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have ha_p : a.Prime := hs_p a (Finset.mem_insert_self _ _)
      have hs'_p : ∀ p ∈ s, p.Prime := fun p hp => hs_p p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        rw [Nat.Prime.coprime_iff_not_dvd ha_p]
        intro hdvd
        obtain ⟨q, hq, haq⟩ := (Prime.dvd_finsetProd_iff ha_p.prime _).mp hdvd
        have hqp := hs'_p q hq
        exact ha (((Nat.prime_dvd_prime_iff_eq ha_p hqp).mp haq) ▸ hq)
      rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime ha_p, Nat.cast_mul,
        Nat.cast_sub ha_p.one_le, Nat.cast_one, ih hs'_p, Finset.prod_insert ha]
  rw [htot s (fun p hp => Nat.prime_of_mem_primeFactors (hs hp)), one_div,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p _ => by rw [one_div]

private noncomputable def selbergLam (b z d : ℕ) : ℝ :=
  if d ∈ selbergD b z then
    (((μ d : ℤ) : ℝ) * (d : ℝ)) / ((Nat.totient d : ℝ) * selbergG b z) *
      ∑ m ∈ (selbergD b z).filter (fun m => m ≤ z / d ∧ Nat.Coprime m d),
        (1 : ℝ) / (Nat.totient m : ℝ)
  else 0

private lemma selbergLam_one {b z : ℕ} (hz : 1 ≤ z) : selbergLam b z 1 = 1 := by
  unfold selbergLam
  rw [ite_eq_left (one_mem_selbergD hz)]
  have hfilt : (selbergD b z).filter (fun m => m ≤ z / 1 ∧ Nat.Coprime m 1) = selbergD b z := by
    ext m
    simp only [Finset.mem_filter, Nat.div_one, Nat.coprime_one_right_eq_true, and_true,
      and_iff_left_iff_imp]
    intro hm; exact (mem_selbergD.mp hm).2.1
  rw [hfilt]
  have hG := (selbergG_pos (b := b) hz).ne'
  rw [show (∑ m ∈ selbergD b z, (1 : ℝ) / (Nat.totient m : ℝ)) = selbergG b z from rfl]
  simp [hG]

private lemma abs_selbergLam_le_one {b z d : ℕ} (hz : 1 ≤ z) : |selbergLam b z d| ≤ 1 := by
  unfold selbergLam
  by_cases hd : d ∈ selbergD b z
  · rw [ite_eq_left hd]
    have hdP := mem_selbergD.mp hd
    have hGpos : 0 < selbergG b z := selbergG_pos hz
    have hphi_pos : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hmu : |((μ d : ℤ) : ℝ)| = 1 := by
      have := ArithmeticFunction.abs_moebius_eq_one_of_squarefree hdP.2.2.1
      exact_mod_cast this
    have hsum_nn : 0 ≤ ∑ m ∈ (selbergD b z).filter (fun m => m ≤ z / d ∧ Nat.Coprime m d),
        (1 : ℝ) / (Nat.totient m : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hdP.1
    rw [abs_mul, abs_div, abs_mul, hmu, one_mul, abs_of_pos hdpos,
      abs_of_pos (by positivity : 0 < (Nat.totient d : ℝ) * selbergG b z), abs_of_nonneg hsum_nn]
    have hprod_le : ((d : ℝ) / (Nat.totient d : ℝ)) *
        ∑ m ∈ (selbergD b z).filter (fun m => m ≤ z / d ∧ Nat.Coprime m d),
          (1 : ℝ) / (Nat.totient m : ℝ) ≤ selbergG b z := by
      let Mset := (selbergD b z).filter (fun m => m ≤ z / d ∧ Nat.Coprime m d)
      rw [squarefree_div_totient_eq_sum_divisors hdP.2.2.1, Finset.sum_mul_sum]
      change ∑ i ∈ d.divisors, ∑ j ∈ Mset,
          ((1 : ℝ) / (Nat.totient i : ℝ)) * ((1 : ℝ) / (Nat.totient j : ℝ)) ≤ selbergG b z
      rw [← Finset.sum_product']
      let toProd : ℕ × ℕ → ℕ := fun x => x.1 * x.2
      have hmaps : ∀ x ∈ d.divisors ×ˢ Mset, toProd x ∈ selbergD b z := by
        intro x hx
        rw [Finset.mem_product, Nat.mem_divisors] at hx
        simp only [Mset, Finset.mem_filter] at hx
        have hmP := mem_selbergD.mp hx.2.1
        have ht_pos : 1 ≤ x.1 := Nat.pos_of_dvd_of_pos hx.1.1 (by omega)
        have ht_le : x.1 ≤ d := Nat.le_of_dvd (by omega) hx.1.1
        have hcop_tm : Nat.Coprime x.1 x.2 := (hx.2.2.2.coprime_dvd_right hx.1.1).symm
        have hsqf_t : Squarefree x.1 := hdP.2.2.1.squarefree_of_dvd hx.1.1
        have hsqf_tm : Squarefree (x.1 * x.2) :=
          (Nat.squarefree_mul hcop_tm).mpr ⟨hsqf_t, hmP.2.2.1⟩
        have hcop_b : Nat.Coprime (x.1 * x.2) b :=
          (hdP.2.2.2.coprime_dvd_left hx.1.1).mul_left hmP.2.2.2
        have hle_z : x.1 * x.2 ≤ z :=
          (Nat.mul_le_mul ht_le hx.2.2.1).trans (Nat.mul_div_le z d)
        exact mem_selbergD.mpr ⟨Nat.mul_pos ht_pos hmP.1, hle_z, hsqf_tm, hcop_b⟩
      have hinj : Set.InjOn toProd ((d.divisors ×ˢ Mset : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hx₁ hx₂
        simp only [Mset, Finset.mem_filter] at hx₁ hx₂
        change x₁.1 * x₁.2 = x₂.1 * x₂.2 at heq
        have hg1 : Nat.gcd (x₁.1 * x₁.2) d = x₁.1 := by
          have h1 := hx₁.2.2.2.gcd_mul_right_cancel_right x₁.1
          rw [Nat.gcd_comm, h1, Nat.gcd_comm, Nat.gcd_eq_left hx₁.1.1]
        have hg2 : Nat.gcd (x₂.1 * x₂.2) d = x₂.1 := by
          have h2 := hx₂.2.2.2.gcd_mul_right_cancel_right x₂.1
          rw [Nat.gcd_comm, h2, Nat.gcd_comm, Nat.gcd_eq_left hx₂.1.1]
        have hfst : x₁.1 = x₂.1 := by rw [← hg1, ← hg2, heq]
        have hx1pos : 0 < x₁.1 := Nat.pos_of_dvd_of_pos hx₁.1.1 (by omega)
        have hsnd : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left hx1pos (hfst ▸ heq)
        exact Prod.ext hfst hsnd
      calc ∑ x ∈ d.divisors ×ˢ Mset,
              ((1 : ℝ) / (Nat.totient x.1 : ℝ)) * ((1 : ℝ) / (Nat.totient x.2 : ℝ))
          = ∑ x ∈ d.divisors ×ˢ Mset, (1 : ℝ) / (Nat.totient (toProd x) : ℝ) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.mem_product, Nat.mem_divisors] at hx
            simp only [Mset, Finset.mem_filter] at hx
            have hcop_tm : Nat.Coprime x.1 x.2 := (hx.2.2.2.coprime_dvd_right hx.1.1).symm
            rw [Nat.totient_mul hcop_tm, Nat.cast_mul]; ring
        _ = ∑ y ∈ (d.divisors ×ˢ Mset).image toProd, (1 : ℝ) / (Nat.totient y : ℝ) :=
            (Finset.sum_image (f := fun y => (1 : ℝ) / (Nat.totient y : ℝ)) hinj).symm
        _ ≤ selbergG b z :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              fun _ _ _ => by positivity
    have hrew : (d : ℝ) / ((Nat.totient d : ℝ) * selbergG b z) *
        ∑ m ∈ (selbergD b z).filter (fun m => m ≤ z / d ∧ Nat.Coprime m d),
          (1 : ℝ) / (Nat.totient m : ℝ) =
        (((d : ℝ) / (Nat.totient d : ℝ)) *
        ∑ m ∈ (selbergD b z).filter (fun m => m ≤ z / d ∧ Nat.Coprime m d),
          (1 : ℝ) / (Nat.totient m : ℝ)) / selbergG b z := by ring
    rw [hrew, div_le_one hGpos]
    exact hprod_le
  · rw [ite_eq_right hd, abs_zero]; norm_num

private lemma selbergLam_div_sum {b z k : ℕ} (hz : 1 ≤ z) (hk : k ∈ selbergD b z) :
    ∑ d ∈ (selbergD b z).filter (fun d => k ∣ d), selbergLam b z d / (d : ℝ) =
      ((μ k : ℤ) : ℝ) / ((Nat.totient k : ℝ) * selbergG b z) := by
  classical
  have hkP := mem_selbergD.mp hk
  let Kset := (selbergD b z).filter (fun m => m ≤ z / k ∧ Nat.Coprime m k)
  -- Reindex d = k * m over m ∈ Kset
  have hbij : ∑ d ∈ (selbergD b z).filter (fun d => k ∣ d), selbergLam b z d / (d : ℝ) =
      ∑ m ∈ Kset, selbergLam b z (k * m) / ((k * m : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun d _ => d / k) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd
      have hdP := mem_selbergD.mp hd.1
      have hm_dvd : d / k ∣ d := Nat.div_dvd_of_dvd hd.2
      have hm_mem : d / k ∈ selbergD b z := dvd_mem_selbergD hd.1 hm_dvd
      have hcop : Nat.Coprime (d / k) k := by
        have hkm : k * (d / k) = d := Nat.mul_div_cancel' hd.2
        have hsqf : Squarefree (k * (d / k)) := by rw [hkm]; exact hdP.2.2.1
        exact ((Nat.squarefree_mul_iff.mp hsqf).1).symm
      exact Finset.mem_filter.mpr ⟨hm_mem, Nat.div_le_div_right hdP.2.1, hcop⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_filter] at hd₁ hd₂
      have h1 := Nat.mul_div_cancel' hd₁.2
      have h2 := Nat.mul_div_cancel' hd₂.2
      rw [← h1, ← h2, heq]
    · intro m hm
      simp only [Kset, Finset.mem_filter] at hm
      have hmP := mem_selbergD.mp hm.1
      have hkm_mem : k * m ∈ selbergD b z := by
        rw [mem_selbergD]
        exact ⟨Nat.mul_pos hkP.1 hmP.1,
          (Nat.mul_le_mul_left k hm.2.1).trans (Nat.mul_div_le z k),
          (Nat.squarefree_mul hm.2.2.symm).mpr ⟨hkP.2.2.1, hmP.2.2.1⟩,
          hkP.2.2.2.mul_left hmP.2.2.2⟩
      exact ⟨k * m, Finset.mem_filter.mpr ⟨hkm_mem, dvd_mul_right k m⟩,
        Nat.mul_div_cancel_left m (by omega)⟩
    · intro d hd
      rw [Finset.mem_filter] at hd
      rw [Nat.mul_div_cancel' hd.2]
  rw [hbij]
  have hexpand : ∀ m ∈ Kset,
      selbergLam b z (k * m) / ((k * m : ℕ) : ℝ) =
      (((μ k : ℤ) : ℝ) / ((Nat.totient k : ℝ) * selbergG b z)) *
        ∑ n ∈ (selbergD b z).filter (fun n => n ≤ z / (k * m) ∧ Nat.Coprime n (k * m)),
          ((μ m : ℤ) : ℝ) / (Nat.totient (m * n) : ℝ) := by
    intro m hm
    simp only [Kset, Finset.mem_filter] at hm
    have hmP := mem_selbergD.mp hm.1
    have hkm_mem : k * m ∈ selbergD b z := by
      rw [mem_selbergD]
      exact ⟨Nat.mul_pos hkP.1 hmP.1,
        (Nat.mul_le_mul_left k hm.2.1).trans (Nat.mul_div_le z k),
        (Nat.squarefree_mul hm.2.2.symm).mpr ⟨hkP.2.2.1, hmP.2.2.1⟩,
        hkP.2.2.2.mul_left hmP.2.2.2⟩
    unfold selbergLam
    rw [ite_eq_left hkm_mem, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hm.2.2.symm,
      Nat.totient_mul hm.2.2.symm]
    have hkm0 : ((k * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hkP.1 hmP.1).ne'
    have hphik0 : (Nat.totient k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hkP.1).ne'
    have hphim0 : (Nat.totient m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hmP.1).ne'
    have hG0 : selbergG b z ≠ 0 := (selbergG_pos hz).ne'
    have hleft :
        (((μ k * μ m : ℤ) : ℝ) * ((k * m : ℕ) : ℝ)) /
          (((Nat.totient k * Nat.totient m : ℕ) : ℝ) * selbergG b z) / ((k * m : ℕ) : ℝ) =
        (((μ k : ℤ) : ℝ) / ((Nat.totient k : ℝ) * selbergG b z)) *
          (((μ m : ℤ) : ℝ) / (Nat.totient m : ℝ)) := by
      rw [Int.cast_mul, Nat.cast_mul (Nat.totient k) (Nat.totient m)]
      field_simp
    rw [mul_div_right_comm, hleft, mul_assoc, Finset.mul_sum]
    refine congr_arg _ (Finset.sum_congr rfl fun n hn => ?_)
    rw [Finset.mem_filter] at hn
    have hcop_mn : Nat.Coprime m n := (hn.2.2.coprime_dvd_right (dvd_mul_left m k)).symm
    rw [Nat.totient_mul hcop_mn, Nat.cast_mul]
    ring
  rw [Finset.sum_congr rfl hexpand, ← Finset.mul_sum]
  -- Group double sum by t = m * n ∈ Kset
  have hinner : ∑ m ∈ Kset,
      ∑ n ∈ (selbergD b z).filter (fun n => n ≤ z / (k * m) ∧ Nat.Coprime n (k * m)),
        ((μ m : ℤ) : ℝ) / (Nat.totient (m * n) : ℝ) = 1 := by
    let fT : ℕ → Finset ℕ := fun m =>
      (selbergD b z).filter (fun n => n ≤ z / (k * m) ∧ Nat.Coprime n (k * m))
    let P := Kset.sigma fT
    have hsig : ∑ m ∈ Kset,
        ∑ n ∈ fT m,
          ((μ m : ℤ) : ℝ) / (Nat.totient (m * n) : ℝ) =
        ∑ x ∈ P, ((μ x.1 : ℤ) : ℝ) / (Nat.totient (x.1 * x.2) : ℝ) :=
      (Finset.sum_sigma Kset fT (fun x => ((μ x.1 : ℤ) : ℝ) / (Nat.totient (x.1 * x.2) : ℝ))).symm
    change ∑ m ∈ Kset, ∑ n ∈ fT m, ((μ m : ℤ) : ℝ) / (Nat.totient (m * n) : ℝ) = 1
    rw [hsig]
    have hmaps : ∀ x ∈ P, x.1 * x.2 ∈ Kset := by
      intro x hx
      simp only [P, fT, Kset, Finset.mem_sigma, Finset.mem_filter] at hx ⊢
      have hmP := mem_selbergD.mp hx.1.1
      have hnP := mem_selbergD.mp hx.2.1
      have hcop_mn : Nat.Coprime x.1 x.2 := (hx.2.2.2.coprime_dvd_right (dvd_mul_left x.1 k)).symm
      have hcop_nk : Nat.Coprime x.2 k := hx.2.2.2.coprime_dvd_right (dvd_mul_right k x.1)
      have hle : x.1 * x.2 ≤ z / k := by
        rw [Nat.le_div_iff_mul_le hkP.1]
        have h1 : x.1 * x.2 * k = (k * x.1) * x.2 := by ring
        rw [h1]
        exact (Nat.mul_le_mul_left (k * x.1) hx.2.2.1).trans (Nat.mul_div_le z (k * x.1))
      have hmemD : x.1 * x.2 ∈ selbergD b z := by
        rw [mem_selbergD]
        exact ⟨Nat.mul_pos hmP.1 hnP.1, hle.trans (Nat.div_le_self z k),
          (Nat.squarefree_mul hcop_mn).mpr ⟨hmP.2.2.1, hnP.2.2.1⟩,
          hmP.2.2.2.mul_left hnP.2.2.2⟩
      exact ⟨hmemD, hle, hx.1.2.2.mul_left hcop_nk⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ t ∈ Kset,
        ∑ x ∈ P.filter (fun x => x.1 * x.2 = t), ((μ x.1 : ℤ) : ℝ) / (Nat.totient (x.1 * x.2) : ℝ) =
        if t = 1 then 1 else 0 := by
      intro t ht
      simp only [Kset, Finset.mem_filter] at ht
      have htP := mem_selbergD.mp ht.1
      have hrew : ∑ x ∈ P.filter (fun x => x.1 * x.2 = t),
          ((μ x.1 : ℤ) : ℝ) / (Nat.totient (x.1 * x.2) : ℝ) =
          (∑ m ∈ t.divisors, ((μ m : ℤ) : ℝ)) / (Nat.totient t : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx
          exact Nat.mem_divisors.mpr ⟨⟨x.2, hx.2.symm⟩, by omega⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_filter] at hx₁ hx₂
          have h1 : x₁.1 * x₁.2 = t := hx₁.2
          have h2 : x₂.1 * x₂.2 = t := hx₂.2
          have hm1_pos : 0 < x₁.1 := by
            simp only [P, fT, Kset, Finset.mem_sigma, Finset.mem_filter] at hx₁
            exact (mem_selbergD.mp hx₁.1.1.1).1
          have hsnd : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left hm1_pos (by rw [h1, ← h2, heq])
          exact Sigma.ext heq (heq_of_eq hsnd)
        · intro m hm
          rw [Nat.mem_divisors] at hm
          have hm_mem : m ∈ selbergD b z := dvd_mem_selbergD ht.1 hm.1
          have hn_dvd : t / m ∣ t := Nat.div_dvd_of_dvd hm.1
          have hn_mem : t / m ∈ selbergD b z := dvd_mem_selbergD ht.1 hn_dvd
          have hmt : m * (t / m) = t := Nat.mul_div_cancel' hm.1
          have hsqf_mt : Squarefree (m * (t / m)) := by rw [hmt]; exact htP.2.2.1
          have hcop_mn : Nat.Coprime m (t / m) := (Nat.squarefree_mul_iff.mp hsqf_mt).1
          have hcop_mk : Nat.Coprime m k := ht.2.2.coprime_dvd_left hm.1
          have hcop_nk : Nat.Coprime (t / m) k := ht.2.2.coprime_dvd_left hn_dvd
          have hm_le : m ≤ z / k := (Nat.le_of_dvd (by omega) hm.1).trans ht.2.1
          have hn_le : t / m ≤ z / (k * m) := by
            rw [Nat.le_div_iff_mul_le (Nat.mul_pos hkP.1 (mem_selbergD.mp hm_mem).1)]
            have : t / m * (k * m) = k * t := by rw [mul_comm (t / m), mul_assoc, hmt]
            rw [this]
            exact (Nat.mul_le_mul_left k ht.2.1).trans (Nat.mul_div_le z k)
          refine ⟨⟨m, t / m⟩, Finset.mem_filter.mpr ⟨?_, hmt⟩, rfl⟩
          simp only [P, fT, Kset, Finset.mem_sigma, Finset.mem_filter]
          exact ⟨⟨hm_mem, hm_le, hcop_mk⟩, ⟨hn_mem, hn_le, hcop_nk.mul_right hcop_mn.symm⟩⟩
        · intro x hx
          rw [Finset.mem_filter] at hx
          rw [hx.2]
      rw [hrew]
      have hmob : ∑ m ∈ t.divisors, (μ m : ℤ) = if t = 1 then 1 else 0 := by
        have h := ArithmeticFunction.moebius_mul_coe_zeta
        have happly := congr_arg (fun f : ArithmeticFunction ℤ => f t) h
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
          ArithmeticFunction.one_apply] at happly
        rw [Nat.sum_divisorsAntidiagonal (f := fun d e => μ d * if e = 0 then 0 else 1)] at happly
        have hsimp : ∑ d ∈ t.divisors, μ d * (if t / d = 0 then (0 : ℤ) else 1) =
            ∑ d ∈ t.divisors, μ d := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [Nat.mem_divisors] at hd
          have hne0 : t / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hd.1)
            (Nat.pos_of_dvd_of_pos hd.1 (by omega))).ne'
          simp [hne0]
        rw [hsimp] at happly
        exact happly
      have hmobR : ∑ m ∈ t.divisors, ((μ m : ℤ) : ℝ) = if t = 1 then 1 else 0 := by
        rw [← Int.cast_sum, hmob]
        split_ifs <;> simp
      rw [hmobR]
      by_cases ht1 : t = 1
      · simp [ht1]
      · simp [ht1]
    rw [Finset.sum_congr rfl hfib]
    have h1K : 1 ∈ Kset := by
      simp only [Kset, Finset.mem_filter]
      exact ⟨one_mem_selbergD hz, Nat.div_pos hkP.2.1 hkP.1, Nat.coprime_one_left k⟩
    simp [h1K]
  rw [hinner, mul_one]

private lemma selberg_quad_form {b z : ℕ} (hz : 1 ≤ z) :
    ∑ d₁ ∈ selbergD b z, ∑ d₂ ∈ selbergD b z,
      selbergLam b z d₁ * selbergLam b z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
    1 / selbergG b z := by
  have h1 : ∀ d₁ ∈ selbergD b z, ∀ d₂ ∈ selbergD b z,
      selbergLam b z d₁ * selbergLam b z d₂ / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ k ∈ selbergD b z, if k ∣ d₁ ∧ k ∣ d₂ then
        (Nat.totient k : ℝ) * (selbergLam b z d₁ / (d₁ : ℝ)) * (selbergLam b z d₂ / (d₂ : ℝ))
      else 0 := by
    intro d₁ hd₁ d₂ hd₂
    have h1P := mem_selbergD.mp hd₁
    have h2P := mem_selbergD.mp hd₂
    have hgl : Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
    have hglR : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
      exact_mod_cast hgl
    have hlcm0 : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega))
    have hd10 : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd20 : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfilt : (selbergD b z).filter (fun k => k ∣ d₁ ∧ k ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
      ext k
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left (by omega)⟩
      · rintro ⟨⟨h1, h2⟩, _⟩
        exact ⟨dvd_mem_selbergD hd₁ h1, h1, h2⟩
    rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, ← Finset.sum_mul]
    have htot : ∑ k ∈ (Nat.gcd d₁ d₂).divisors, (Nat.totient k : ℝ) = (Nat.gcd d₁ d₂ : ℝ) := by
      exact_mod_cast Nat.sum_totient (Nat.gcd d₁ d₂)
    rw [htot]
    have hinv : (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) = 1 / (Nat.lcm d₁ d₂ : ℝ) := by
      rw [div_eq_div_iff (mul_ne_zero hd10 hd20) hlcm0, one_mul, hglR]
    calc selbergLam b z d₁ * selbergLam b z d₂ / (Nat.lcm d₁ d₂ : ℝ)
        = selbergLam b z d₁ * selbergLam b z d₂ * (1 / (Nat.lcm d₁ d₂ : ℝ)) := by ring
      _ = selbergLam b z d₁ * selbergLam b z d₂ * ((Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ))) := by
          rw [hinv]
      _ = (Nat.gcd d₁ d₂ : ℝ) * (selbergLam b z d₁ / (d₁ : ℝ)) * (selbergLam b z d₂ / (d₂ : ℝ)) := by
          ring
  calc ∑ d₁ ∈ selbergD b z, ∑ d₂ ∈ selbergD b z,
        selbergLam b z d₁ * selbergLam b z d₂ / (Nat.lcm d₁ d₂ : ℝ)
      = ∑ d₁ ∈ selbergD b z, ∑ d₂ ∈ selbergD b z, ∑ k ∈ selbergD b z,
          if k ∣ d₁ ∧ k ∣ d₂ then
            (Nat.totient k : ℝ) * (selbergLam b z d₁ / (d₁ : ℝ)) * (selbergLam b z d₂ / (d₂ : ℝ))
          else 0 := by
        refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => h1 d₁ hd₁ d₂ hd₂
    _ = ∑ k ∈ selbergD b z, (Nat.totient k : ℝ) *
          (∑ d ∈ (selbergD b z).filter (fun d => k ∣ d), selbergLam b z d / (d : ℝ)) ^ 2 := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext d₂
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h1 : k ∣ d₁ <;> by_cases h2 : k ∣ d₂ <;> (simp [h1, h2]; try ring)
    _ = ∑ k ∈ selbergD b z, (Nat.totient k : ℝ) *
          (((μ k : ℤ) : ℝ) / ((Nat.totient k : ℝ) * selbergG b z)) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk => by rw [selbergLam_div_sum hz hk]
    _ = (∑ k ∈ selbergD b z, (1 : ℝ) / (Nat.totient k : ℝ)) / (selbergG b z) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkP := mem_selbergD.mp hk
        have hmu2 : ((μ k : ℤ) : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hkP.2.2.1
        have hphi0 : (Nat.totient k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hkP.1).ne'
        have hG0 : selbergG b z ≠ 0 := (selbergG_pos hz).ne'
        rw [div_pow, hmu2, mul_pow]
        field_simp
    _ = 1 / selbergG b z := by
        change selbergG b z / (selbergG b z) ^ 2 = 1 / selbergG b z
        have hG0 : selbergG b z ≠ 0 := (selbergG_pos hz).ne'
        field_simp

private lemma count_mod_eq_approx (X M c : ℕ) (hM : 1 ≤ M) :
    |(((Finset.Icc 1 X).filter (fun n => n ≡ c [MOD M])).card : ℝ) - (X : ℝ) / (M : ℝ)| ≤ 1 := by
  let r := c % M
  have hrlt : r < M := Nat.mod_lt c (by omega)
  have hfilt : (Finset.Icc 1 X).filter (fun n => n ≡ c [MOD M]) =
      (Finset.Icc 1 X).filter (fun n => n % M = r) := rfl
  rw [hfilt]
  -- Count elements of Icc 1 X with n % M = r
  have hcard : ∃ q : ℕ, ((Finset.Icc 1 X).filter (fun n => n % M = r)).card = q ∧
      X / M ≤ q ∧ q ≤ X / M + 1 := by
    by_cases hr0 : r = 0
    · refine ⟨X / M, ?_, le_rfl, Nat.le_succ _⟩
      have heq : (Finset.Icc 1 X).filter (fun n => n % M = 0) =
          (Finset.Icc 1 (X / M)).image (fun k => k * M) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨h1, h2⟩, hmod⟩
          have hdvd : M ∣ n := Nat.dvd_of_mod_eq_zero hmod
          refine ⟨n / M, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega),
            Nat.div_le_div_right h2⟩, Nat.div_mul_cancel hdvd⟩
        · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
          exact ⟨⟨Nat.mul_pos hk1 (by omega), (Nat.mul_le_mul_right M hk2).trans
            (Nat.div_mul_le_self X M)⟩, Nat.mul_mod_left k M⟩
      rw [hr0, heq, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_right (by omega) hab)]
      simp
    · have hrpos : 1 ≤ r := by omega
      by_cases hXr : r ≤ X % M
      · refine ⟨X / M + 1, ?_, Nat.le_succ _, le_rfl⟩
        have heq : (Finset.Icc 1 X).filter (fun n => n % M = r) =
            (Finset.range (X / M + 1)).image (fun k => k * M + r) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨⟨h1, h2⟩, hmod⟩
            refine ⟨n / M, ?_, by rw [← hmod, mul_comm, Nat.div_add_mod]⟩
            have hle : n / M ≤ X / M := Nat.div_le_div_right h2
            omega
          · rintro ⟨k, hk, rfl⟩
            have hdiv_le : k * M + r ≤ X := by
              have hk' : k ≤ X / M := by omega
              have h1 : k * M ≤ (X / M) * M := Nat.mul_le_mul_right M hk'
              have h2 := Nat.div_add_mod X M
              rw [mul_comm] at h2
              omega
            refine ⟨⟨by omega, hdiv_le⟩, ?_⟩
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
        rw [heq, Finset.card_image_of_injective _ (fun a b hab => by
          have : a * M = b * M := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega) this), Finset.card_range]
      · refine ⟨X / M, ?_, le_rfl, Nat.le_succ _⟩
        have heq : (Finset.Icc 1 X).filter (fun n => n % M = r) =
            (Finset.range (X / M)).image (fun k => k * M + r) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨⟨h1, h2⟩, hmod⟩
            refine ⟨n / M, ?_, by rw [← hmod, mul_comm, Nat.div_add_mod]⟩
            have hle : n / M ≤ X / M := Nat.div_le_div_right h2
            by_contra hlt
            have hEq : n / M = X / M := by omega
            have h1 := Nat.div_add_mod n M
            have h2' := Nat.div_add_mod X M
            rw [hEq, hmod] at h1
            omega
          · rintro ⟨k, hk, rfl⟩
            have hdiv_le : k * M + r ≤ X := by
              have hk' : k + 1 ≤ X / M := by omega
              have h1 : (k + 1) * M ≤ (X / M) * M := Nat.mul_le_mul_right M hk'
              have h2 := Nat.div_mul_le_self X M
              have h3 : k * M + M = (k + 1) * M := by ring
              omega
            refine ⟨⟨by omega, hdiv_le⟩, ?_⟩
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
        rw [heq, Finset.card_image_of_injective _ (fun a b hab => by
          have : a * M = b * M := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega) this), Finset.card_range]
  rcases hcard with ⟨q, hq, hq_ge, hq_le⟩
  rw [hq]
  have hMpos : (0 : ℝ) < M := by positivity
  have hdiv_le : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    exact_mod_cast Nat.div_mul_le_self X M
  have hdiv_gt : (X : ℝ) / (M : ℝ) < ((X / M : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hMpos]
    have hlt : X < (X / M + 1) * M := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ X (by omega)
    exact_mod_cast hlt
  have hq_geR : ((X / M : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq_ge
  have hq_leR : (q : ℝ) ≤ ((X / M : ℕ) : ℝ) + 1 := by exact_mod_cast hq_le
  rw [abs_le]
  constructor <;> linarith

private lemma count_mod_dvd_approx {X b d r : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hcop : Nat.Coprime d b) :
    |(((Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b] ∧ d ∣ n)).card : ℝ) -
      (X : ℝ) / ((b : ℝ) * (d : ℝ))| ≤ 1 := by
  let c := (Nat.chineseRemainder hcop.symm r 0).1
  have hc1 : c ≡ r [MOD b] := (Nat.chineseRemainder hcop.symm r 0).2.1
  have hc2 : c ≡ 0 [MOD d] := (Nat.chineseRemainder hcop.symm r 0).2.2
  have hfilt : (Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b] ∧ d ∣ n) =
      (Finset.Icc 1 X).filter (fun n => n ≡ c [MOD (b * d)]) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hn, hnb, hnd⟩
      refine ⟨hn, ?_⟩
      have h0 : n ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hnd
      exact Nat.chineseRemainder_modEq_unique hcop.symm hnb h0
    · rintro ⟨hn, hnc⟩
      refine ⟨hn, ?_, ?_⟩
      · exact (hnc.of_dvd (dvd_mul_right b d)).trans hc1
      · exact Nat.modEq_zero_iff_dvd.mp ((hnc.of_dvd (dvd_mul_left d b)).trans hc2)
  rw [hfilt]
  have h := count_mod_eq_approx X (b * d) c (Nat.mul_pos hb hd)
  push_cast at h
  exact h

private lemma brun_titchmarsh_sieve {X b r z : ℕ} (hb : 1 ≤ b) (hz1 : 1 ≤ z) :
    (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p ≡ r [MOD b])).card : ℝ) ≤
      (z : ℝ) + (X : ℝ) / ((b : ℝ) * selbergG b z) + (z : ℝ) ^ 2 := by
  have hpi_le : (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p ≡ r [MOD b])).card : ℝ) ≤
      (z : ℝ) + ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b]),
        (∑ d ∈ selbergD b z, if d ∣ n then selbergLam b z d else 0) ^ 2 := by
    let P_all := (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p ≡ r [MOD b])
    let P_sm := P_all.filter (fun p => p ≤ z)
    let P_lg := P_all.filter (fun p => ¬ (p ≤ z))
    have hcard_split : P_all.card = P_sm.card + P_lg.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hsm_le : P_sm.card ≤ z := by
      have hsub : P_sm ⊆ Finset.Icc 1 z := by
        intro p hp
        simp only [P_sm, P_all, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1.1.1, hp.2⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hlg_le : (P_lg.card : ℝ) ≤
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b]),
          (∑ d ∈ selbergD b z, if d ∣ n then selbergLam b z d else 0) ^ 2 := by
      have hsub : P_lg ⊆ (Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b]) := by
        intro p hp
        simp only [P_lg, P_all, Finset.mem_filter] at hp ⊢
        exact ⟨hp.1.1, hp.1.2.2⟩
      have hval : ∀ p ∈ P_lg,
          (∑ d ∈ selbergD b z, if d ∣ p then selbergLam b z d else 0) ^ 2 = 1 := by
        intro p hp
        simp only [P_lg, P_all, Finset.mem_filter] at hp
        have honly1 : ∀ d ∈ selbergD b z,
            (if d ∣ p then selbergLam b z d else 0) = if d = 1 then selbergLam b z 1 else 0 := by
          intro d hd
          have hdP := mem_selbergD.mp hd
          by_cases hd1 : d = 1
          · simp [hd1]
          · have hndvd : ¬ (d ∣ p) := by
              intro hdvd
              rcases (Nat.dvd_prime hp.1.2.1).mp hdvd with h | h
              · exact hd1 h
              · subst h; exact hp.2 hdP.2.1
            simp [hd1, hndvd]
        rw [Finset.sum_congr rfl honly1, Finset.sum_ite_eq' _ 1, ite_eq_left (one_mem_selbergD hz1),
          selbergLam_one hz1, one_pow]
      calc (P_lg.card : ℝ) = ∑ _p ∈ P_lg, (1 : ℝ) := by simp
        _ = ∑ p ∈ P_lg, (∑ d ∈ selbergD b z, if d ∣ p then selbergLam b z d else 0) ^ 2 :=
            Finset.sum_congr rfl fun p hp => (hval p hp).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hcardR : (P_all.card : ℝ) = (P_sm.card : ℝ) + (P_lg.card : ℝ) := by
      exact_mod_cast hcard_split
    have hsmR : (P_sm.card : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hsm_le
    linarith
  have hexp : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b]),
      (∑ d ∈ selbergD b z, if d ∣ n then selbergLam b z d else 0) ^ 2 =
      ∑ d₁ ∈ selbergD b z, ∑ d₂ ∈ selbergD b z,
        selbergLam b z d₁ * selbergLam b z d₂ *
          (((Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
    have hinner : ∀ n, (∑ d ∈ selbergD b z, if d ∣ n then selbergLam b z d else 0) ^ 2 =
        ∑ d₁ ∈ selbergD b z, ∑ d₂ ∈ selbergD b z,
          if Nat.lcm d₁ d₂ ∣ n then selbergLam b z d₁ * selbergLam b z d₂ else 0 := by
      intro n
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases h1 : d₁ ∣ n <;> by_cases h2 : d₂ ∣ n <;> simp [h1, h2, Nat.lcm_dvd_iff]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hfeq : ((Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b])).filter (fun n => Nat.lcm d₁ d₂ ∣ n) =
        (Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b] ∧ Nat.lcm d₁ d₂ ∣ n) := by
      ext n
      simp only [Finset.mem_filter, and_assoc]
    rw [hfeq]
  have hsieve : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b]),
      (∑ d ∈ selbergD b z, if d ∣ n then selbergLam b z d else 0) ^ 2 ≤
      (X : ℝ) / ((b : ℝ) * selbergG b z) + (z : ℝ) ^ 2 := by
    rw [hexp]
    have hdiff : ∑ d₁ ∈ selbergD b z, ∑ d₂ ∈ selbergD b z,
        selbergLam b z d₁ * selbergLam b z d₂ *
          (((Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
        (X : ℝ) / (b : ℝ) * (∑ d₁ ∈ selbergD b z, ∑ d₂ ∈ selbergD b z,
          selbergLam b z d₁ * selbergLam b z d₂ / (Nat.lcm d₁ d₂ : ℝ)) ≤ (z : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ d₁ ∈ selbergD b z,
          ∑ d₂ ∈ selbergD b z,
            selbergLam b z d₁ * selbergLam b z d₂ *
              (((Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
          ∑ d₂ ∈ selbergD b z,
            (X : ℝ) / (b : ℝ) * (selbergLam b z d₁ * selbergLam b z d₂ / (Nat.lcm d₁ d₂ : ℝ)) ≤
          (z : ℝ) := by
        intro d₁ hd₁
        rw [← Finset.sum_sub_distrib]
        have hd1P := mem_selbergD.mp hd₁
        have hsub : ∑ d₂ ∈ selbergD b z,
            (selbergLam b z d₁ * selbergLam b z d₂ *
              (((Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
            (X : ℝ) / (b : ℝ) * (selbergLam b z d₁ * selbergLam b z d₂ / (Nat.lcm d₁ d₂ : ℝ))) ≤
            ∑ _d₂ ∈ selbergD b z, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d₂ hd₂ => ?_
          have hd2P := mem_selbergD.mp hd₂
          have hlcm_pos : 1 ≤ Nat.lcm d₁ d₂ :=
            Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
          have hcop_lcm : Nat.Coprime (Nat.lcm d₁ d₂) b := by
            have hdvd : Nat.lcm d₁ d₂ ∣ d₁ * d₂ := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
            exact (hd1P.2.2.2.mul_left hd2P.2.2.2).coprime_dvd_left hdvd
          have happrox := count_mod_dvd_approx (X := X) (r := r) hb hlcm_pos hcop_lcm
          have hrew : selbergLam b z d₁ * selbergLam b z d₂ *
              (((Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
            (X : ℝ) / (b : ℝ) * (selbergLam b z d₁ * selbergLam b z d₂ / (Nat.lcm d₁ d₂ : ℝ)) =
            selbergLam b z d₁ * selbergLam b z d₂ *
              ((((Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
                (X : ℝ) / ((b : ℝ) * (Nat.lcm d₁ d₂ : ℝ))) := by ring
          rw [hrew]
          have habs1 := abs_selbergLam_le_one (b := b) (d := d₁) hz1
          have habs2 := abs_selbergLam_le_one (b := b) (d := d₂) hz1
          have hle_abs := le_abs_self (selbergLam b z d₁ * selbergLam b z d₂ *
              ((((Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
                (X : ℝ) / ((b : ℝ) * (Nat.lcm d₁ d₂ : ℝ))))
          rw [abs_mul, abs_mul] at hle_abs
          have hprod_le1 : |selbergLam b z d₁| * |selbergLam b z d₂| ≤ 1 := by
            calc |selbergLam b z d₁| * |selbergLam b z d₂|
                ≤ 1 * 1 := mul_le_mul habs1 habs2 (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have hstep : |selbergLam b z d₁| * |selbergLam b z d₂| *
              |(((Finset.Icc 1 X).filter (fun n => n ≡ r [MOD b] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) -
                (X : ℝ) / ((b : ℝ) * (Nat.lcm d₁ d₂ : ℝ))| ≤ 1 := by
            calc _ ≤ 1 * 1 := mul_le_mul hprod_le1 happrox (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          exact hle_abs.trans hstep
        have hcardD : ((selbergD b z).card : ℝ) ≤ (z : ℝ) := by
          have : (selbergD b z).card ≤ (Finset.Icc 1 z).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          simpa using (Nat.cast_le (α := ℝ)).mpr this
        calc _ ≤ ∑ _d₂ ∈ selbergD b z, (1 : ℝ) := hsub
          _ = ((selbergD b z).card : ℝ) := by simp
          _ ≤ (z : ℝ) := hcardD
      have hsumD := Finset.sum_le_sum hterm
      have hcardD : ((selbergD b z).card : ℝ) ≤ (z : ℝ) := by
        have : (selbergD b z).card ≤ (Finset.Icc 1 z).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        simpa using (Nat.cast_le (α := ℝ)).mpr this
      have hsumz : ∑ _d₁ ∈ selbergD b z, (z : ℝ) ≤ (z : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, sq]
        exact mul_le_mul_of_nonneg_right hcardD (by positivity)
      exact hsumD.trans hsumz
    rw [selberg_quad_form hz1] at hdiff
    have hrew : (X : ℝ) / (b : ℝ) * (1 / selbergG b z) = (X : ℝ) / ((b : ℝ) * selbergG b z) := by
      ring
    linarith
  linarith

private lemma brun_titchmarsh {X b r : ℕ} (hb : 1 ≤ b) (hXb : 10000 * b ≤ X) :
    (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p ≡ r [MOD b])).card : ℝ) ≤
      5 * (X : ℝ) / ((Nat.totient b : ℝ) * Real.log ((X : ℝ) / (b : ℝ))) := by
  have hb0 : (0 : ℝ) < b := by positivity
  have hu_ge : (10000 : ℝ) ≤ (X : ℝ) / (b : ℝ) := by
    rw [le_div_iff₀ hb0]; exact_mod_cast hXb
  let u : ℝ := (X : ℝ) / (b : ℝ)
  let z : ℕ := ⌊u ^ ((1 : ℝ) / 3)⌋₊
  have hu3_ge : (21 : ℝ) ≤ u ^ ((1 : ℝ) / 3) := by
    have h1 : (21 : ℝ) ^ (3 : ℕ) ≤ u := by
      have : (21 : ℝ) ^ (3 : ℕ) = 9261 := by norm_num
      linarith
    have h2 : ((21 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤ u ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_natCast (21 : ℝ) 3, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have hz21 : 21 ≤ z := Nat.le_floor hu3_ge
  have hz1 : 1 ≤ z := by omega
  have hz_le : (z : ℝ) ≤ u ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hz_gt : u ^ ((1 : ℝ) / 3) - 1 < (z : ℝ) := by
    have := Nat.lt_floor_add_one (u ^ ((1 : ℝ) / 3))
    linarith
  have hsieve_all := brun_titchmarsh_sieve (X := X) (b := b) (r := r) (z := z) hb hz1
  -- Numeric combination: X/(b*G) + z^2 + z ≤ 5 * X / (φ(b) * log(X/b))
  have hlog_u_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have hphi_pos : (0 : ℝ) < Nat.totient b := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hphi_le : (Nat.totient b : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (Nat.totient_le b)
  have hlogz_ge : (1 / 4 : ℝ) * Real.log u ≤ Real.log (z : ℝ) := by
    have hz_half : (1 / 2 : ℝ) * u ^ ((1 : ℝ) / 3) ≤ (z : ℝ) := by linarith
    have h1 := Real.log_le_log (by positivity) hz_half
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith)] at h1
    have hloghalf : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [hloghalf] at h1
    have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have hlogu_ge : (9 : ℝ) ≤ Real.log u := by
      have hexp9 : Real.exp 9 ≤ 10000 := by
        have he : Real.exp 1 < 2.719 := by linarith [Real.exp_one_lt_d9]
        have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h9]
        have hp : (Real.exp 1) ^ 9 ≤ (2.719 : ℝ) ^ 9 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 9
        norm_num at hp
        linarith
      have h2 := Real.log_le_log (Real.exp_pos 9) (hexp9.trans hu_ge)
      rwa [Real.log_exp] at h2
    linarith
  have hmain : (X : ℝ) / ((b : ℝ) * selbergG b z) ≤ 4 * (X : ℝ) / ((Nat.totient b : ℝ) * Real.log u) := by
    have hG := selbergG_lower (b := b) hb hz1
    have hG4 : ((Nat.totient b : ℝ) / (b : ℝ)) * ((1 / 4 : ℝ) * Real.log u) ≤ selbergG b z :=
      (mul_le_mul_of_nonneg_left hlogz_ge (by positivity)).trans hG
    have hdenom : (Nat.totient b : ℝ) * Real.log u / 4 ≤ (b : ℝ) * selbergG b z := by
      have hmul := mul_le_mul_of_nonneg_left hG4 hb0.le
      have heq : (b : ℝ) * (((Nat.totient b : ℝ) / (b : ℝ)) * ((1 / 4 : ℝ) * Real.log u)) =
          (Nat.totient b : ℝ) * Real.log u / 4 := by field_simp
      linarith
    have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ X) (by positivity) hdenom
    have heq : (X : ℝ) / ((Nat.totient b : ℝ) * Real.log u / 4) =
        4 * (X : ℝ) / ((Nat.totient b : ℝ) * Real.log u) := by ring
    linarith
  have herr : (z : ℝ) ^ 2 + (z : ℝ) ≤ (X : ℝ) / ((Nat.totient b : ℝ) * Real.log u) := by
    have hz2 : (z : ℝ) ^ 2 + (z : ℝ) ≤ 2 * u ^ ((2 : ℝ) / 3) := by
      have hsq : (z : ℝ) ^ 2 ≤ (u ^ ((1 : ℝ) / 3)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hz_le 2
      have hr2 : (u ^ ((1 : ℝ) / 3)) ^ 2 = u ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      have h1 : (z : ℝ) ≤ (z : ℝ) ^ 2 := by
        nlinarith [show (1 : ℝ) ≤ z by exact_mod_cast hz1]
      linarith
    have hlogu_le : 2 * Real.log u ≤ u ^ ((1 : ℝ) / 3) := by
      have h6 : Real.log (u ^ ((1 : ℝ) / 6)) ≤ u ^ ((1 : ℝ) / 6) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)
      rw [Real.log_rpow (by linarith)] at h6
      -- Need 12 * u^(1/6) ≤ u^(1/3), i.e. 12 ≤ u^(1/6), false for u=10000 (10000^(1/6)=4.64).
      -- Use log u = 9 * log(u^(1/9)) ≤ 9 * (u^(1/9) - 1)? At u=10000: u^(1/9)=2.78, 9*1.78=16.0, 2*16=32 > 21.5.
      -- Better: log(u/10000) + log 10000! Wait: u^(1/3) / log u is increasing for u ≥ e^3 = 20.1!
      -- At u ≥ 10000: log(u / 10000) = 3 * log((u/10000)^(1/3)) ≤ 3 * ((u/10000)^(1/3) - 1)!
      have hdiv_ge1 : (1 : ℝ) ≤ u / 10000 := by linarith
      have hlog_div : Real.log (u / 10000) ≤ 3 * ((u / 10000) ^ ((1 : ℝ) / 3) - 1) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < u / 10000) ((1 : ℝ) / 3))
        rw [Real.log_rpow (by linarith)] at h
        linarith
      rw [Real.log_div (by linarith) (by norm_num)] at hlog_div
      have hlog10000 : Real.log 10000 ≤ 9.3 := by
        have he : (10000 : ℝ) ≤ Real.exp 9.3 := by
          have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h9 : (2.718 : ℝ) ^ 9 ≤ Real.exp 9 := by
            have := pow_le_pow_left₀ (by norm_num) h1.le 9
            rwa [← Real.exp_nat_mul, mul_one] at this
          have h03 : (1.3 : ℝ) ≤ Real.exp 0.3 := by
            have := Real.add_one_le_exp (0.3 : ℝ)
            linarith
          have h93 : Real.exp 9.3 = Real.exp 9 * Real.exp 0.3 := by
            rw [← Real.exp_add]; norm_num
          rw [h93]
          have h2718 : (8090 : ℝ) ≤ (2.718 : ℝ) ^ 9 := by norm_num
          nlinarith
        have h2 := Real.log_le_log (by norm_num) he
        rwa [Real.log_exp] at h2
      have hsplit_rpow : (u / 10000) ^ ((1 : ℝ) / 3) = u ^ ((1 : ℝ) / 3) / (10000 : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.div_rpow (by linarith) (by norm_num) _
      have h10000_rpow : (21 : ℝ) ≤ (10000 : ℝ) ^ ((1 : ℝ) / 3) := by
        have h1 : (21 : ℝ) ^ (3 : ℕ) ≤ 10000 := by norm_num
        have h2 : ((21 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤ (10000 : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
        rw [← Real.rpow_natCast (21 : ℝ) 3, ← Real.rpow_mul (by positivity)] at h2
        norm_num at h2
        exact h2
      have hfrac : (u / 10000) ^ ((1 : ℝ) / 3) ≤ u ^ ((1 : ℝ) / 3) / 21 := by
        rw [hsplit_rpow]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h10000_rpow
      -- log u ≤ 9.3 + 3*(u^(1/3)/21 - 1) = 6.3 + u^(1/3)/7 => 2*log u ≤ 12.6 + (2/7)*u^(1/3) ≤ u^(1/3) for u^(1/3) ≥ 21!
      linarith
    have hmul_u : 2 * u ^ ((2 : ℝ) / 3) * Real.log u ≤ u := by
      have h1 : 2 * u ^ ((2 : ℝ) / 3) * Real.log u = u ^ ((2 : ℝ) / 3) * (2 * Real.log u) := by ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hlogu_le (by positivity : 0 ≤ u ^ ((2 : ℝ) / 3))
      have h3 : u ^ ((2 : ℝ) / 3) * u ^ ((1 : ℝ) / 3) = u := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      linarith
    have h2 : 2 * u ^ ((2 : ℝ) / 3) ≤ u / Real.log u := by
      rw [le_div_iff₀ hlog_u_pos]; exact hmul_u
    have h3 : u / Real.log u = (X : ℝ) / ((b : ℝ) * Real.log u) := by
      simp only [u]; ring
    have h4 : (X : ℝ) / ((b : ℝ) * Real.log u) ≤ (X : ℝ) / ((Nat.totient b : ℝ) * Real.log u) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hphi_le hlog_u_pos.le)
    linarith
  change (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ p ≡ r [MOD b])).card : ℝ) ≤
      5 * (X : ℝ) / ((Nat.totient b : ℝ) * Real.log u)
  have hadd : 4 * (X : ℝ) / ((Nat.totient b : ℝ) * Real.log u) +
      (X : ℝ) / ((Nat.totient b : ℝ) * Real.log u) =
      5 * (X : ℝ) / ((Nat.totient b : ℝ) * Real.log u) := by ring
  linarith

/- ### Section 4: Large-deviation counting & disproof of `hall_conjecture` -/

private noncomputable def leastConsecProd (n : ℕ) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ n ∣ ∏ i ∈ Finset.range 2, (m + i) }

private lemma leastConsecProd_mem {n : ℕ} (hn : 1 ≤ n) :
    0 < leastConsecProd n ∧ n ∣ leastConsecProd n * (leastConsecProd n + 1) := by
  have hne : { m : ℕ | 0 < m ∧ n ∣ ∏ i ∈ Finset.range 2, (m + i) }.Nonempty := by
    refine ⟨n, hn, ?_⟩
    simp [Finset.prod_range_succ]
  have hmem := Nat.sInf_mem hne
  simpa [leastConsecProd, Finset.prod_range_succ] using hmem

private lemma powersetCard_inv_prod_rec (Q : Finset ℕ) (_hQpos : ∀ p ∈ Q, 1 ≤ p) (y : ℕ)
    (hQy : ∀ p ∈ Q, y ≤ p) (hy : 1 ≤ y) :
    ∀ j : ℕ,
      (((j + 1 : ℕ) : ℝ)) * ∑ s ∈ Q.powersetCard (j + 1), (1 : ℝ) / (∏ p ∈ s, (p : ℝ)) ≥
      ((∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) - (j : ℝ) / (y : ℝ)) *
        ∑ s ∈ Q.powersetCard j, (1 : ℝ) / (∏ p ∈ s, (p : ℝ)) := by
  classical
  intro j
  have hdouble :
      (((j + 1 : ℕ) : ℝ)) * ∑ t ∈ Q.powersetCard (j + 1), (1 : ℝ) / (∏ p ∈ t, (p : ℝ)) =
      ∑ s ∈ Q.powersetCard j, ((1 : ℝ) / (∏ p ∈ s, (p : ℝ))) *
        ∑ p ∈ Q \ s, (1 : ℝ) / (p : ℝ) := by
    -- LHS = ∑ t ∈ Q.powersetCard (j+1), ∑ p ∈ t, 1 / ∏ q ∈ t, q
    have hlhs : (((j + 1 : ℕ) : ℝ)) * ∑ t ∈ Q.powersetCard (j + 1), (1 : ℝ) / (∏ p ∈ t, (p : ℝ)) =
        ∑ x ∈ (Q.powersetCard (j + 1)).sigma (fun t => t), (1 : ℝ) / (∏ q ∈ x.1, (q : ℝ)) := by
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_powersetCard] at ht
      dsimp only
      rw [Finset.sum_const, ht.2, nsmul_eq_mul]
    have hrhs : ∑ s ∈ Q.powersetCard j, ((1 : ℝ) / (∏ p ∈ s, (p : ℝ))) *
        ∑ p ∈ Q \ s, (1 : ℝ) / (p : ℝ) =
        ∑ x ∈ (Q.powersetCard j).sigma (fun s => Q \ s),
          ((1 : ℝ) / (∏ q ∈ x.1, (q : ℝ))) * ((1 : ℝ) / (x.2 : ℝ)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_powersetCard] at hx
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
      refine ⟨⟨(Finset.erase_subset _ _).trans hx.1.1, ?_⟩, hx.1.1 hx.2, Finset.notMem_erase _ _⟩
      rw [Finset.card_erase_of_mem hx.2, hx.1.2]; simp
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_sigma] at hx₁ hx₂
      have hp : x₁.2 = x₂.2 := congr_arg Sigma.snd heq
      have hs : x₁.1.erase x₁.2 = x₂.1.erase x₂.2 := by
        have := congr_arg Sigma.fst heq; exact this
      have ht : x₁.1 = x₂.1 := by
        rw [← Finset.insert_erase hx₁.2, ← Finset.insert_erase hx₂.2, hs, hp]
      exact Sigma.ext ht (heq_of_eq hp)
    · intro y' hy'
      rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hy'
      refine ⟨⟨insert y'.2 y'.1, y'.2⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_powersetCard]
        exact ⟨⟨Finset.insert_subset hy'.2.1 hy'.1.1, by rw [Finset.card_insert_of_notMem hy'.2.2, hy'.1.2]⟩,
          Finset.mem_insert_self _ _⟩
      · simp [Finset.erase_insert hy'.2.2]
    · intro x hx
      rw [Finset.mem_sigma] at hx
      have hprod : ∏ q ∈ x.1, (q : ℝ) = (x.2 : ℝ) * ∏ q ∈ x.1.erase x.2, (q : ℝ) :=
        (Finset.mul_prod_erase x.1 (fun q => (q : ℝ)) hx.2).symm
      rw [hprod]
      ring
  rw [hdouble, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [Finset.mem_powersetCard] at hs
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs_le : ∑ p ∈ s, (1 : ℝ) / (p : ℝ) ≤ (j : ℝ) / (y : ℝ) := by
    calc ∑ p ∈ s, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ s, (1 : ℝ) / (y : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (hQy p (hs.1 hp)))
      _ = (j : ℝ) / (y : ℝ) := by rw [Finset.sum_const, hs.2, nsmul_eq_mul]; ring
  have hsplit : ∑ p ∈ Q \ s, (1 : ℝ) / (p : ℝ) + ∑ p ∈ s, (1 : ℝ) / (p : ℝ) =
      ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) := Finset.sum_sdiff hs.1
  linarith

private lemma powersetCard_inv_prod_lower (Q : Finset ℕ) (hQpos : ∀ p ∈ Q, 1 ≤ p) (y : ℕ)
    (hQy : ∀ p ∈ Q, y ≤ p) (hy : 1 ≤ y) (m : ℕ)
    (hpos : 0 ≤ (∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) - (m : ℝ) / (y : ℝ)) :
    ((∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) - (m : ℝ) / (y : ℝ)) ^ m / (m ! : ℝ) ≤
      ∑ s ∈ Q.powersetCard m, (1 : ℝ) / (∏ p ∈ s, (p : ℝ)) := by
  let L' := ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)
  have hrec : ∀ j ≤ m, (L' - (m : ℝ) / (y : ℝ)) ^ j ≤
      (j ! : ℝ) * ∑ s ∈ Q.powersetCard j, (1 : ℝ) / (∏ p ∈ s, (p : ℝ)) := by
    intro j hj
    induction j with
    | zero => simp
    | succ r ihr =>
      have hr : r ≤ m := by omega
      have h1 := ihr hr
      have hstep := powersetCard_inv_prod_rec Q hQpos y hQy hy r
      have hmon : L' - (m : ℝ) / (y : ℝ) ≤ L' - (r : ℝ) / (y : ℝ) := by
        have hrm : (r : ℝ) ≤ m := Nat.cast_le.mpr hr
        have := div_le_div_of_nonneg_right hrm (by positivity : (0 : ℝ) ≤ y)
        linarith
      have hsum_nn : 0 ≤ ∑ s ∈ Q.powersetCard r, (1 : ℝ) / (∏ p ∈ s, (p : ℝ)) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hstep' : (L' - (m : ℝ) / (y : ℝ)) *
          ∑ s ∈ Q.powersetCard r, (1 : ℝ) / (∏ p ∈ s, (p : ℝ)) ≤
          ((r + 1 : ℕ) : ℝ) * ∑ s ∈ Q.powersetCard (r + 1), (1 : ℝ) / (∏ p ∈ s, (p : ℝ)) :=
        (mul_le_mul_of_nonneg_right hmon hsum_nn).trans hstep
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
      calc (L' - (m : ℝ) / (y : ℝ)) * (L' - (m : ℝ) / (y : ℝ)) ^ r
          ≤ (L' - (m : ℝ) / (y : ℝ)) *
              ((r ! : ℝ) * ∑ s ∈ Q.powersetCard r, (1 : ℝ) / (∏ p ∈ s, (p : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hpos
        _ = (r ! : ℝ) * ((L' - (m : ℝ) / (y : ℝ)) *
              ∑ s ∈ Q.powersetCard r, (1 : ℝ) / (∏ p ∈ s, (p : ℝ))) := by ring
        _ ≤ (r ! : ℝ) * (((r + 1 : ℕ) : ℝ) *
              ∑ s ∈ Q.powersetCard (r + 1), (1 : ℝ) / (∏ p ∈ s, (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep' (by positivity)
        _ = ((r + 1 : ℕ) : ℝ) * (r ! : ℝ) *
              ∑ s ∈ Q.powersetCard (r + 1), (1 : ℝ) / (∏ p ∈ s, (p : ℝ)) := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [mul_comm]
  exact hrec m le_rfl

private lemma totient_ratio_smooth_le {b y m : ℕ} (hb : 1 ≤ b) (hy : 2 * m ≤ y) (hy1 : 2 ≤ y)
    (hcard : b.primeFactors.card ≤ m) (hmin : ∀ p ∈ b.primeFactors, y < p) :
    (b : ℝ) / (Nat.totient b : ℝ) ≤ 2 := by
  rw [← totient_ratio_eq_prod hb]
  have hprod : ∏ p ∈ b.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤
      ∏ _p ∈ b.primeFactors, (1 + 1 / (y : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
    have hpy : y ≤ p - 1 := by have := hmin p hp; omega
    have hy0 : (0 : ℝ) < y := by positivity
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      linarith
    have hpyR : (y : ℝ) ≤ (p : ℝ) - 1 := by
      have : (y : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hpy
      rwa [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one] at this
    have heq : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by field_simp; ring
    rw [heq]
    linarith [one_div_le_one_div_of_le hy0 hpyR]
  rw [Finset.prod_const] at hprod
  have h1y : 1 + 1 / (y : ℝ) ≤ Real.exp (1 / (y : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (y : ℝ))]
  have hpow : (1 + 1 / (y : ℝ)) ^ b.primeFactors.card ≤
      Real.exp ((b.primeFactors.card : ℝ) / (y : ℝ)) := by
    calc (1 + 1 / (y : ℝ)) ^ b.primeFactors.card
        ≤ (Real.exp (1 / (y : ℝ))) ^ b.primeFactors.card :=
          pow_le_pow_left₀ (by positivity) h1y _
      _ = Real.exp ((b.primeFactors.card : ℝ) * (1 / (y : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((b.primeFactors.card : ℝ) / (y : ℝ)) := by ring_nf
  have hexp_half : Real.exp ((b.primeFactors.card : ℝ) / (y : ℝ)) ≤ Real.exp (1 / 2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : b.primeFactors.card * 2 ≤ 1 * y := by omega
    exact_mod_cast this
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  exact hprod.trans (hpow.trans (hexp_half.trans h2))

private lemma bad_count_caseA {X_nat M : ℕ} {x : ℝ} (hXpos : 1 ≤ X_nat)
    (_hX_le : (X_nat : ℝ) ≤ x) (_hxX : x / 2 ≤ (X_nat : ℝ)) (hlogx_pos : 0 < Real.log x)
    (s : Finset ℕ) (hs_prime : ∀ p ∈ s, p.Prime)
    (y m : ℕ) (hy : 2 * m ≤ y) (hy1 : 2 ≤ y) (hcard_s : s.card = m)
    (hmin_s : ∀ p ∈ s, y < p)
    (hP_bound : ∀ d, d ∣ (∏ q ∈ s, q) →
      10000 * d ≤ X_nat / (∏ q ∈ s, q) ∧
      (1 / 4 : ℝ) * Real.log x ≤ Real.log (((X_nat / (∏ q ∈ s, q) : ℕ) : ℝ) / (d : ℝ)))
    (a' b : ℕ) (hab : a' * b = ∏ q ∈ s, q) (hb1 : 1 ≤ b) :
    (((Finset.Ioc (X_nat / (4 * ∏ q ∈ s, q)) (X_nat / (∏ q ∈ s, q))).filter
        (fun p => p.Prime ∧ ∃ m' ∈ Finset.Icc 1 M, a' * p ∣ m' ∧ b ∣ m' + 1)).card : ℝ) ≤
      160 * (M : ℝ) / (((∏ q ∈ s, q : ℕ) : ℝ) * Real.log x) := by
  classical
  set P := ∏ q ∈ s, q
  have hPpos : 1 ≤ P := Finset.prod_pos fun q hq => (hs_prime q hq).pos
  have hb_dvd : b ∣ P := ⟨a', by rw [mul_comm, hab]⟩
  have hPbound := hP_bound b hb_dvd
  have hXP_pos : 1 ≤ X_nat / P := by
    have := hPbound.1
    omega
  have hb_pf : b.primeFactors ⊆ s := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    have hqP : q ∣ P := hq.2.1.trans hb_dvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.1.prime _).mp hqP
    exact ((Nat.prime_dvd_prime_iff_eq hq.1 (hs_prime r hr)).mp hqr) ▸ hr
  have hratio : (b : ℝ) / (Nat.totient b : ℝ) ≤ 2 :=
    totient_ratio_smooth_le hb1 hy hy1
      ((Finset.card_le_card hb_pf).trans hcard_s.le)
      (fun q hq => hmin_s q (hb_pf hq))
  let Umax := 4 * b * M / X_nat
  let bad := (Finset.Ioc (X_nat / (4 * P)) (X_nat / P)).filter
    (fun p => p.Prime ∧ ∃ m' ∈ Finset.Icc 1 M, a' * p ∣ m' ∧ b ∣ m' + 1)
  have : NeZero b := ⟨by omega⟩
  let resOf : ℕ → ℕ := fun u => (-((a' * u : ZMod b)⁻¹)).val
  have hsub : bad ⊆ (Finset.Icc 1 Umax).biUnion (fun u =>
      (Finset.Icc 1 (X_nat / P)).filter (fun p => p.Prime ∧ p ≡ resOf u [MOD b])) := by
    intro p hp
    simp only [bad, Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨hp_gt, hp_le⟩, hp_prime, m', hm', hdvd1, hdvd2⟩
    rw [Finset.mem_Icc] at hm'
    rcases hdvd1 with ⟨u, hu⟩
    have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hu; omega
    have h4n_gt : X_nat < 4 * (P * p) := by
      have hdiv_lt : X_nat < (4 * P) * (X_nat / (4 * P) + 1) :=
        Nat.lt_mul_div_succ X_nat (by positivity)
      have hle : X_nat / (4 * P) + 1 ≤ p := hp_gt
      have hmul : (4 * P) * (X_nat / (4 * P) + 1) ≤ (4 * P) * p := Nat.mul_le_mul_left _ hle
      have : (4 * P) * p = 4 * (P * p) := by ring
      omega
    have hbm_eq : b * m' = (P * p) * u := by
      calc b * m' = b * (a' * p * u) := by rw [hu]
        _ = (a' * b) * p * u := by ring
        _ = (P * p) * u := by rw [hab]
    have hu_le : u ≤ Umax := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h1 : u * X_nat ≤ 4 * (P * p) * u := by
        have := Nat.mul_le_mul_right u h4n_gt.le
        linarith
      have h2 : 4 * (P * p) * u = 4 * (b * m') := by rw [mul_assoc 4 (P * p) u, ← hbm_eq]
      have h3 : 4 * (b * m') ≤ 4 * b * M := by
        have := Nat.mul_le_mul_left (4 * b) hm'.2
        linarith
      omega
    have hcop : Nat.Coprime (a' * u) b := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
      have hq1 : q ∣ a' * u := hq_dvd.trans (Nat.gcd_dvd_left _ _)
      have hqb : q ∣ b := hq_dvd.trans (Nat.gcd_dvd_right _ _)
      have hqm : q ∣ m' := by
        rw [hu]
        have : a' * p * u = (a' * u) * p := by ring
        rw [this]
        exact hq1.mul_right p
      have hqm1 : q ∣ m' + 1 := hqb.trans hdvd2
      have hq_one : q ∣ 1 := (Nat.dvd_add_right hqm).mp hqm1
      exact hq_prime.not_dvd_one hq_one
    have hmod : p ≡ resOf u [MOD b] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp only [resOf, ZMod.natCast_zmod_val]
      have h0 : ((m' + 1 : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
      have hprod : ((a' * u : ℕ) : ZMod b) * (p : ZMod b) = -1 := by
        have hmcast : (m' : ZMod b) = ((a' * u : ℕ) : ZMod b) * (p : ZMod b) := by
          have : m' = (a' * u) * p := by rw [hu]; ring
          conv_lhs => rw [this]
          push_cast; rfl
        rw [Nat.cast_add, Nat.cast_one, hmcast] at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hunit : IsUnit ((a' * u : ℕ) : ZMod b) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
      have hinv := congr_arg (fun z : ZMod b => ((a' * u : ℕ) : ZMod b)⁻¹ * z) hprod
      rw [← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul, mul_neg, mul_one] at hinv
      simpa [Nat.cast_mul] using hinv
    rw [Finset.mem_biUnion]
    exact ⟨u, Finset.mem_Icc.mpr ⟨hu_pos, hu_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp_le⟩, hp_prime, hmod⟩⟩
  have hcard_le : (bad.card : ℝ) ≤
      ∑ u ∈ Finset.Icc 1 Umax,
        (((Finset.Icc 1 (X_nat / P)).filter (fun p => p.Prime ∧ p ≡ resOf u [MOD b])).card : ℝ) := by
    have hnat : bad.card ≤ ∑ u ∈ Finset.Icc 1 Umax,
        ((Finset.Icc 1 (X_nat / P)).filter (fun p => p.Prime ∧ p ≡ resOf u [MOD b])).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hbt_each : ∀ u ∈ Finset.Icc 1 Umax,
      (((Finset.Icc 1 (X_nat / P)).filter (fun p => p.Prime ∧ p ≡ resOf u [MOD b])).card : ℝ) ≤
        20 * (X_nat : ℝ) / ((P : ℝ) * (Nat.totient b : ℝ) * Real.log x) := by
    intro u _
    have hbt := brun_titchmarsh (X := X_nat / P) (b := b) (r := resOf u) hb1 hPbound.1
    have hXP_le : ((X_nat / P : ℕ) : ℝ) ≤ (X_nat : ℝ) / (P : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X_nat P
    have hphi_pos : (0 : ℝ) < Nat.totient b := by exact_mod_cast Nat.totient_pos.mpr hb1
    have hden_le : (Nat.totient b : ℝ) * ((1 / 4 : ℝ) * Real.log x) ≤
        (Nat.totient b : ℝ) * Real.log (((X_nat / P : ℕ) : ℝ) / (b : ℝ)) :=
      mul_le_mul_of_nonneg_left hPbound.2 hphi_pos.le
    calc (((Finset.Icc 1 (X_nat / P)).filter (fun p => p.Prime ∧ p ≡ resOf u [MOD b])).card : ℝ)
        ≤ 5 * ((X_nat / P : ℕ) : ℝ) /
            ((Nat.totient b : ℝ) * Real.log (((X_nat / P : ℕ) : ℝ) / (b : ℝ))) := hbt
      _ ≤ 5 * ((X_nat : ℝ) / (P : ℝ)) /
            ((Nat.totient b : ℝ) * ((1 / 4 : ℝ) * Real.log x)) := by
          refine div_le_div₀ (by positivity) (by nlinarith) (by positivity) hden_le
      _ = 20 * (X_nat : ℝ) / ((P : ℝ) * (Nat.totient b : ℝ) * Real.log x) := by ring
  have hsum_le : (bad.card : ℝ) ≤
      (Umax : ℝ) * (20 * (X_nat : ℝ) / ((P : ℝ) * (Nat.totient b : ℝ) * Real.log x)) := by
    have h1 := hcard_le.trans (Finset.sum_le_sum hbt_each)
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hUmax_le : (Umax : ℝ) ≤ 4 * (b : ℝ) * (M : ℝ) / (X_nat : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have : Umax * X_nat ≤ 4 * b * M := Nat.div_mul_le_self (4 * b * M) X_nat
    exact_mod_cast this
  have hXposR : (0 : ℝ) < X_nat := by positivity
  have hPposR : (0 : ℝ) < P := by positivity
  have hphi_pos : (0 : ℝ) < Nat.totient b := by exact_mod_cast Nat.totient_pos.mpr hb1
  calc (bad.card : ℝ)
      ≤ (4 * (b : ℝ) * (M : ℝ) / (X_nat : ℝ)) *
          (20 * (X_nat : ℝ) / ((P : ℝ) * (Nat.totient b : ℝ) * Real.log x)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_right hUmax_le (by positivity))
    _ = 80 * ((b : ℝ) / (Nat.totient b : ℝ)) * ((M : ℝ) / ((P : ℝ) * Real.log x)) := by
        field_simp; ring
    _ ≤ 80 * 2 * ((M : ℝ) / ((P : ℝ) * Real.log x)) := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio (show (0 : ℝ) ≤ 80 by norm_num))
          (by positivity : 0 ≤ (M : ℝ) / ((P : ℝ) * Real.log x))
        linarith
    _ = 160 * (M : ℝ) / ((P : ℝ) * Real.log x) := by ring

private lemma bad_count_caseB {X_nat M : ℕ} {x : ℝ} (hXpos : 1 ≤ X_nat) (hM1 : 1 ≤ M)
    (hlogx_pos : 0 < Real.log x)
    (s : Finset ℕ) (hs_prime : ∀ p ∈ s, p.Prime)
    (y m : ℕ) (hy : 2 * m ≤ y) (hy1 : 2 ≤ y) (hcard_s : s.card = m)
    (hmin_s : ∀ p ∈ s, y < p)
    (hP_bound : ∀ d, d ∣ (∏ q ∈ s, q) →
      10000 * d ≤ X_nat / (∏ q ∈ s, q) ∧
      (1 / 4 : ℝ) * Real.log x ≤ Real.log (((X_nat / (∏ q ∈ s, q) : ℕ) : ℝ) / (d : ℝ)))
    (a b' : ℕ) (hab : a * b' = ∏ q ∈ s, q) (ha1 : 1 ≤ a) :
    (((Finset.Ioc (X_nat / (4 * ∏ q ∈ s, q)) (X_nat / (∏ q ∈ s, q))).filter
        (fun p => p.Prime ∧ ∃ m' ∈ Finset.Icc 1 M, a ∣ m' ∧ b' * p ∣ m' + 1)).card : ℝ) ≤
      320 * (M : ℝ) / (((∏ q ∈ s, q : ℕ) : ℝ) * Real.log x) := by
  classical
  set P := ∏ q ∈ s, q
  have hPpos : 1 ≤ P := Finset.prod_pos fun q hq => (hs_prime q hq).pos
  have ha_dvd : a ∣ P := ⟨b', hab.symm⟩
  have hPbound := hP_bound a ha_dvd
  have ha_pf : a.primeFactors ⊆ s := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    have hqP : q ∣ P := hq.2.1.trans ha_dvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.1.prime _).mp hqP
    exact ((Nat.prime_dvd_prime_iff_eq hq.1 (hs_prime r hr)).mp hqr) ▸ hr
  have hratio : (a : ℝ) / (Nat.totient a : ℝ) ≤ 2 :=
    totient_ratio_smooth_le ha1 hy hy1
      ((Finset.card_le_card ha_pf).trans hcard_s.le)
      (fun q hq => hmin_s q (ha_pf hq))
  let Umax := 8 * a * M / X_nat
  let bad := (Finset.Ioc (X_nat / (4 * P)) (X_nat / P)).filter
    (fun p => p.Prime ∧ ∃ m' ∈ Finset.Icc 1 M, a ∣ m' ∧ b' * p ∣ m' + 1)
  have : NeZero a := ⟨by omega⟩
  let resOf : ℕ → ℕ := fun u => ((b' * u : ZMod a)⁻¹).val
  have hsub : bad ⊆ (Finset.Icc 1 Umax).biUnion (fun u =>
      (Finset.Icc 1 (X_nat / P)).filter (fun p => p.Prime ∧ p ≡ resOf u [MOD a])) := by
    intro p hp
    simp only [bad, Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨hp_gt, hp_le⟩, hp_prime, m', hm', hdvd1, hdvd2⟩
    rw [Finset.mem_Icc] at hm'
    rcases hdvd2 with ⟨u, hu⟩
    have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hu; omega
    have h4n_gt : X_nat < 4 * (P * p) := by
      have hdiv_lt : X_nat < (4 * P) * (X_nat / (4 * P) + 1) :=
        Nat.lt_mul_div_succ X_nat (by positivity)
      have hmul : (4 * P) * (X_nat / (4 * P) + 1) ≤ (4 * P) * p := Nat.mul_le_mul_left _ hp_gt
      have : (4 * P) * p = 4 * (P * p) := by ring
      omega
    have ham_eq : a * (m' + 1) = (P * p) * u := by
      calc a * (m' + 1) = a * (b' * p * u) := by rw [hu]
        _ = (a * b') * p * u := by ring
        _ = (P * p) * u := by rw [hab]
    have hu_le : u ≤ Umax := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h1 : u * X_nat ≤ 4 * (P * p) * u := by
        have := Nat.mul_le_mul_right u h4n_gt.le
        linarith
      have h2 : 4 * (P * p) * u = 4 * (a * (m' + 1)) := by rw [mul_assoc 4 (P * p) u, ← ham_eq]
      have h3 : m' + 1 ≤ 2 * M := by omega
      have h4 : 4 * (a * (m' + 1)) ≤ 8 * a * M := by
        have := Nat.mul_le_mul_left (4 * a) h3
        linarith
      omega
    have hcop : Nat.Coprime (b' * u) a := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
      have hq1 : q ∣ b' * u := hq_dvd.trans (Nat.gcd_dvd_left _ _)
      have hqa : q ∣ a := hq_dvd.trans (Nat.gcd_dvd_right _ _)
      have hqm1 : q ∣ m' + 1 := by
        rw [hu]
        have : b' * p * u = (b' * u) * p := by ring
        rw [this]
        exact hq1.mul_right p
      have hqm : q ∣ m' := hqa.trans hdvd1
      have hq_one : q ∣ 1 := (Nat.dvd_add_right hqm).mp hqm1
      exact hq_prime.not_dvd_one hq_one
    have hmod : p ≡ resOf u [MOD a] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp only [resOf, ZMod.natCast_zmod_val]
      have h0 : (m' : ZMod a) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd1
      have hprod : ((b' * u : ℕ) : ZMod a) * (p : ZMod a) = 1 := by
        have hm1cast : ((m' + 1 : ℕ) : ZMod a) = ((b' * u : ℕ) : ZMod a) * (p : ZMod a) := by
          have : m' + 1 = (b' * u) * p := by rw [hu]; ring
          conv_lhs => rw [this]
          push_cast; rfl
        rw [Nat.cast_add, Nat.cast_one, h0, zero_add] at hm1cast
        exact hm1cast.symm
      have hunit : IsUnit ((b' * u : ℕ) : ZMod a) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
      have hinv := congr_arg (fun z : ZMod a => ((b' * u : ℕ) : ZMod a)⁻¹ * z) hprod
      rw [← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul, mul_one] at hinv
      simpa [Nat.cast_mul] using hinv
    rw [Finset.mem_biUnion]
    exact ⟨u, Finset.mem_Icc.mpr ⟨hu_pos, hu_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp_le⟩, hp_prime, hmod⟩⟩
  have hcard_le : (bad.card : ℝ) ≤
      ∑ u ∈ Finset.Icc 1 Umax,
        (((Finset.Icc 1 (X_nat / P)).filter (fun p => p.Prime ∧ p ≡ resOf u [MOD a])).card : ℝ) := by
    have hnat : bad.card ≤ ∑ u ∈ Finset.Icc 1 Umax,
        ((Finset.Icc 1 (X_nat / P)).filter (fun p => p.Prime ∧ p ≡ resOf u [MOD a])).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hbt_each : ∀ u ∈ Finset.Icc 1 Umax,
      (((Finset.Icc 1 (X_nat / P)).filter (fun p => p.Prime ∧ p ≡ resOf u [MOD a])).card : ℝ) ≤
        20 * (X_nat : ℝ) / ((P : ℝ) * (Nat.totient a : ℝ) * Real.log x) := by
    intro u _
    have hbt := brun_titchmarsh (X := X_nat / P) (b := a) (r := resOf u) ha1 hPbound.1
    have hXP_le : ((X_nat / P : ℕ) : ℝ) ≤ (X_nat : ℝ) / (P : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X_nat P
    have hphi_pos : (0 : ℝ) < Nat.totient a := by exact_mod_cast Nat.totient_pos.mpr ha1
    have hden_le : (Nat.totient a : ℝ) * ((1 / 4 : ℝ) * Real.log x) ≤
        (Nat.totient a : ℝ) * Real.log (((X_nat / P : ℕ) : ℝ) / (a : ℝ)) :=
      mul_le_mul_of_nonneg_left hPbound.2 hphi_pos.le
    calc (((Finset.Icc 1 (X_nat / P)).filter (fun p => p.Prime ∧ p ≡ resOf u [MOD a])).card : ℝ)
        ≤ 5 * ((X_nat / P : ℕ) : ℝ) /
            ((Nat.totient a : ℝ) * Real.log (((X_nat / P : ℕ) : ℝ) / (a : ℝ))) := hbt
      _ ≤ 5 * ((X_nat : ℝ) / (P : ℝ)) /
            ((Nat.totient a : ℝ) * ((1 / 4 : ℝ) * Real.log x)) := by
          refine div_le_div₀ (by positivity) (by nlinarith) (by positivity) hden_le
      _ = 20 * (X_nat : ℝ) / ((P : ℝ) * (Nat.totient a : ℝ) * Real.log x) := by ring
  have hsum_le : (bad.card : ℝ) ≤
      (Umax : ℝ) * (20 * (X_nat : ℝ) / ((P : ℝ) * (Nat.totient a : ℝ) * Real.log x)) := by
    have h1 := hcard_le.trans (Finset.sum_le_sum hbt_each)
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hUmax_le : (Umax : ℝ) ≤ 8 * (a : ℝ) * (M : ℝ) / (X_nat : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have : Umax * X_nat ≤ 8 * a * M := Nat.div_mul_le_self (8 * a * M) X_nat
    exact_mod_cast this
  have hXposR : (0 : ℝ) < X_nat := by positivity
  have hPposR : (0 : ℝ) < P := by positivity
  have hphi_pos : (0 : ℝ) < Nat.totient a := by exact_mod_cast Nat.totient_pos.mpr ha1
  calc (bad.card : ℝ)
      ≤ (8 * (a : ℝ) * (M : ℝ) / (X_nat : ℝ)) *
          (20 * (X_nat : ℝ) / ((P : ℝ) * (Nat.totient a : ℝ) * Real.log x)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_right hUmax_le (by positivity))
    _ = 160 * ((a : ℝ) / (Nat.totient a : ℝ)) * ((M : ℝ) / ((P : ℝ) * Real.log x)) := by
        field_simp; ring
    _ ≤ 160 * 2 * ((M : ℝ) / ((P : ℝ) * Real.log x)) := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio (show (0 : ℝ) ≤ 160 by norm_num))
          (by positivity : 0 ≤ (M : ℝ) / ((P : ℝ) * Real.log x))
        linarith
    _ = 320 * (M : ℝ) / ((P : ℝ) * Real.log x) := by ring

private noncomputable def ldL (x : ℝ) : ℝ := Real.log (Real.log x)
private noncomputable def ldX (x : ℝ) : ℕ := ⌊x⌋₊
private noncomputable def ldm (x : ℝ) : ℕ := ⌊ldL x / 2⌋₊
private noncomputable def ldk (x : ℝ) : ℕ := ldm x + 1
private noncomputable def ldy (x : ℝ) : ℕ := ⌊(Real.log x) ^ 2⌋₊
private noncomputable def ldz (x : ℝ) : ℕ := ⌊x ^ ((1 : ℝ) / (3 * (ldk x : ℝ)))⌋₊
private noncomputable def ldM (x : ℝ) : ℕ := ⌊x / (2400 * (2 : ℝ) ^ ldk x)⌋₊
private noncomputable def ldQ (x : ℝ) : Finset ℕ := (Finset.Ioc (ldy x) (ldz x)).filter Nat.Prime
private noncomputable def ldP (x : ℝ) : Finset (Finset ℕ) := (ldQ x).powersetCard (ldm x)
private noncomputable def ldW (x : ℝ) : ℝ := ∑ s ∈ ldP x, (1 : ℝ) / (∏ p ∈ s, (p : ℝ))
private noncomputable def ldFiber (x : ℝ) (s : Finset ℕ) : Finset ℕ :=
  ((Finset.Ioc (ldX x / (4 * ∏ q ∈ s, q)) (ldX x / (∏ q ∈ s, q))).filter Nat.Prime).image
    (fun p => (∏ q ∈ s, q) * p)
private noncomputable def ldS (x : ℝ) : Finset ℕ := (ldP x).biUnion (ldFiber x)

private lemma ld_basic {x : ℝ} (hx : Real.exp (Real.exp 1000) ≤ x) :
    0 < x ∧ 0 < Real.log x ∧ (1000 : ℝ) ≤ ldL x ∧ Real.exp (ldL x) = Real.log x ∧
    (10 ^ 20 : ℝ) ≤ Real.log x ∧ (10 ^ 20 : ℝ) ≤ x ∧
    1 ≤ ldX x ∧ ((ldX x : ℝ) ≤ x) ∧ (x - 1 < (ldX x : ℝ)) ∧ (x / 2 ≤ (ldX x : ℝ)) := by
  have hlogx_ge : Real.exp 1000 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h
  have hlogx_pos : 0 < Real.log x := (Real.exp_pos 1000).trans_le hlogx_ge
  have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
  have hL_ge : (1000 : ℝ) ≤ ldL x := by
    have h := Real.log_le_log (Real.exp_pos 1000) hlogx_ge
    rwa [Real.log_exp] at h
  have hexpL : Real.exp (ldL x) = Real.log x := Real.exp_log hlogx_pos
  have hlogx_big : (10 ^ 20 : ℝ) ≤ Real.log x := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2 : ℝ) ^ (1000 : ℕ) ≤ Real.exp 1000 := by
      have := pow_le_pow_left₀ (by norm_num) h2.le 1000
      rwa [← Real.exp_nat_mul, mul_one] at this
    have h10_67 : (10 : ℝ) ^ (20 : ℕ) ≤ (2 : ℝ) ^ (67 : ℕ) := by norm_num
    have h67_1000 : (2 : ℝ) ^ (67 : ℕ) ≤ (2 : ℝ) ^ (1000 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (h10_67.trans (h67_1000.trans hpow)).trans hlogx_ge
  have hx_big : (10 ^ 20 : ℝ) ≤ x :=
    hlogx_big.trans (by linarith [Real.log_le_sub_one_of_pos hx_pos])
  have hx_ge2 : (2 : ℝ) ≤ x := by linarith [show (2 : ℝ) ≤ (10 ^ 20 : ℝ) by norm_num]
  have hX_le : (ldX x : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hX_gt : x - 1 < (ldX x : ℝ) := by unfold ldX; linarith [Nat.lt_floor_add_one x]
  have hX_ge_half : x / 2 ≤ (ldX x : ℝ) := by linarith
  have hX_ge1 : 1 ≤ ldX x := Nat.le_floor (by push_cast; linarith)
  exact ⟨hx_pos, hlogx_pos, hL_ge, hexpL, hlogx_big, hx_big, hX_ge1, hX_le, hX_gt, hX_ge_half⟩

private lemma ld_param_bounds_M {x : ℝ} (hx : Real.exp (Real.exp 1000) ≤ x) :
    1 ≤ ldM x ∧ ((ldM x : ℝ) ≤ x / (2400 * (2 : ℝ) ^ ldk x)) ∧
    (x / (4800 * (2 : ℝ) ^ ldk x) ≤ (ldM x : ℝ)) := by
  obtain ⟨hx_pos, hlogx_pos, hL_ge, hexpL, hlogx_big, _, _, _, _, _⟩ := ld_basic hx
  have hm_le : (ldm x : ℝ) ≤ ldL x / 2 := Nat.floor_le (by linarith)
  have hk_le : (ldk x : ℝ) ≤ ldL x / 2 + 1 := by
    simp only [ldk, Nat.cast_add, Nat.cast_one]; linarith
  have hM_le : (ldM x : ℝ) ≤ x / (2400 * (2 : ℝ) ^ ldk x) := Nat.floor_le (by positivity)
  have h2k_le : (2 : ℝ) ^ ldk x ≤ Real.log x := by
    have h1 : (2 : ℝ) ^ ldk x = Real.exp ((ldk x : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
    rw [h1, ← hexpL]
    refine Real.exp_le_exp.mpr ?_
    have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hmul := mul_le_mul hk_le hlog2.le hlog2_nn (by linarith)
    linarith only [hmul, hL_ge]
  have hx_div_M : (10 ^ 10 : ℝ) ≤ x / (2400 * (2 : ℝ) ^ ldk x) := by
    rw [le_div_iff₀ (by positivity)]
    have hexp_x : (Real.log x) ^ 2 / 2 ≤ x := by
      have h := Real.pow_div_factorial_le_exp (Real.log x) hlogx_pos.le 2
      rw [Real.exp_log hx_pos] at h
      norm_num [Nat.factorial] at h
      exact h
    have h4800 : 4800 * (10 : ℝ) ^ 10 ≤ Real.log x := by
      linarith only [hlogx_big, show 4800 * (10 : ℝ) ^ 10 ≤ (10 ^ 20 : ℝ) by norm_num]
    have hstep1 : (10 ^ 10 : ℝ) * (2400 * (2 : ℝ) ^ ldk x) ≤ (10 ^ 10 : ℝ) * (2400 * Real.log x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2k_le (by norm_num)) (by positivity)
    have hstep2 : (10 ^ 10 : ℝ) * (2400 * Real.log x) ≤ (Real.log x) ^ 2 / 2 := by
      have hmul := mul_le_mul_of_nonneg_right h4800 hlogx_pos.le
      have heq1 : 4800 * (10 : ℝ) ^ 10 * Real.log x = 2 * ((10 ^ 10 : ℝ) * (2400 * Real.log x)) := by ring
      have heq2 : Real.log x * Real.log x = (Real.log x) ^ 2 := by ring
      linarith only [hmul, heq1, heq2]
    linarith only [hstep1, hstep2, hexp_x]
  have hM_gt : x / (2400 * (2 : ℝ) ^ ldk x) - 1 < (ldM x : ℝ) := by
    unfold ldM; linarith only [Nat.lt_floor_add_one (x / (2400 * (2 : ℝ) ^ ldk x))]
  have hM_ge_half : x / (4800 * (2 : ℝ) ^ ldk x) ≤ (ldM x : ℝ) := by
    have hbig : (2 : ℝ) ≤ x / (2400 * (2 : ℝ) ^ ldk x) := by
      linarith only [hx_div_M, show (2 : ℝ) ≤ (10 ^ 10 : ℝ) by norm_num]
    have heq : x / (4800 * (2 : ℝ) ^ ldk x) = (x / (2400 * (2 : ℝ) ^ ldk x)) / 2 := by ring
    linarith only [hbig, heq, hM_gt]
  have hM1 : 1 ≤ ldM x := Nat.le_floor (by
    push_cast; linarith only [hx_div_M, show (1 : ℝ) ≤ (10 ^ 10 : ℝ) by norm_num])
  exact ⟨hM1, hM_le, hM_ge_half⟩

private lemma ld_param_bounds {x : ℝ} (hx : Real.exp (Real.exp 1000) ≤ x) :
    500 ≤ ldm x ∧ ((ldm x : ℝ) ≤ ldL x / 2) ∧ (ldL x / 2 - 1 < (ldm x : ℝ)) ∧
    2 * ldm x ≤ ldy x ∧ 3 ≤ ldy x ∧ ldy x < ldz x ∧
    (1000 : ℝ) ≤ Real.log x / (3 * (ldk x : ℝ)) ∧
    x ^ ((1 : ℝ) / (3 * (ldk x : ℝ))) / 2 ≤ (ldz x : ℝ) ∧
    1 ≤ ldM x ∧ ((ldM x : ℝ) ≤ x / (2400 * (2 : ℝ) ^ ldk x)) ∧
    (x / (4800 * (2 : ℝ) ^ ldk x) ≤ (ldM x : ℝ)) := by
  obtain ⟨hx_pos, hlogx_pos, hL_ge, hexpL, hlogx_big, hx_big, _, _, _, _⟩ := ld_basic hx
  obtain ⟨hM1, hM_le, hM_ge_half⟩ := ld_param_bounds_M hx
  have hm_ge : 500 ≤ ldm x := Nat.le_floor (by push_cast; linarith)
  have hm_le : (ldm x : ℝ) ≤ ldL x / 2 := Nat.floor_le (by linarith)
  have hm_gt : ldL x / 2 - 1 < (ldm x : ℝ) := by unfold ldm; linarith [Nat.lt_floor_add_one (ldL x / 2)]
  have hk_le : (ldk x : ℝ) ≤ ldL x / 2 + 1 := by
    simp only [ldk, Nat.cast_add, Nat.cast_one]; linarith
  have hk_pos : 1 ≤ ldk x := by simp only [ldk]; omega
  have hy_le : (ldy x : ℝ) ≤ (Real.log x) ^ 2 := Nat.floor_le (by positivity)
  have hy_gt : (Real.log x) ^ 2 - 1 < (ldy x : ℝ) := by
    unfold ldy; linarith [Nat.lt_floor_add_one ((Real.log x) ^ 2)]
  have hL_le_logx : ldL x ≤ Real.log x := by unfold ldL; linarith [Real.log_le_sub_one_of_pos hlogx_pos]
  have hlogx_ge10 : (10 : ℝ) ≤ Real.log x := by linarith [show (10 : ℝ) ≤ 10 ^ 20 by norm_num]
  have hy_ge_2m : 2 * ldm x ≤ ldy x := by
    have h1 : (2 * ldm x : ℝ) ≤ (Real.log x) ^ 2 - 1 := by nlinarith
    have h2 : ((2 * ldm x : ℕ) : ℝ) ≤ (ldy x : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hy_ge3 : 3 ≤ ldy x := by omega
  have hz_gt : x ^ ((1 : ℝ) / (3 * (ldk x : ℝ))) - 1 < (ldz x : ℝ) := by
    unfold ldz; linarith [Nat.lt_floor_add_one (x ^ ((1 : ℝ) / (3 * (ldk x : ℝ))))]
  have h3k_le : 3 * (ldk x : ℝ) ≤ 2 * ldL x := by linarith
  have hpow3 : (ldL x) ^ 3 / 6 ≤ Real.log x := by
    have h := Real.pow_div_factorial_le_exp (ldL x) (by linarith) 3
    norm_num [Nat.factorial] at h
    rwa [hexpL] at h
  have hlogx_div_3k : (1000 : ℝ) ≤ Real.log x / (3 * (ldk x : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hL2 : (1000 : ℝ) ^ 2 ≤ (ldL x) ^ 2 := by nlinarith only [hL_ge]
    have h2000 : 2000 * ldL x ≤ (ldL x) ^ 3 / 6 := by nlinarith only [hL_ge, hL2]
    have hmul : 1000 * (3 * (ldk x : ℝ)) ≤ 1000 * (2 * ldL x) := by linarith only [h3k_le]
    linarith only [hmul, h2000, hpow3]
  have hxk_rpow : x ^ ((1 : ℝ) / (3 * (ldk x : ℝ))) = Real.exp (Real.log x / (3 * (ldk x : ℝ))) := by
    rw [Real.rpow_def_of_pos hx_pos]; ring_nf
  have hxk_ge_100 : (100 : ℝ) ≤ x ^ ((1 : ℝ) / (3 * (ldk x : ℝ))) := by
    rw [hxk_rpow]
    linarith only [hlogx_div_3k, Real.add_one_le_exp (Real.log x / (3 * (ldk x : ℝ)))]
  have hz_ge_half : x ^ ((1 : ℝ) / (3 * (ldk x : ℝ))) / 2 ≤ (ldz x : ℝ) := by
    linarith only [hz_gt, hxk_ge_100]
  have hy_lt_z : ldy x < ldz x := by
    have h4L : 4 * ldL x + 2 ≤ Real.log x / (3 * (ldk x : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hL2 : (1000 : ℝ) ^ 2 ≤ (ldL x) ^ 2 := by nlinarith only [hL_ge]
      have hL3 : (4 * ldL x + 2) * (2 * ldL x) ≤ (ldL x) ^ 3 / 6 := by nlinarith only [hL_ge, hL2]
      have hmul : (4 * ldL x + 2) * (3 * (ldk x : ℝ)) ≤ (4 * ldL x + 2) * (2 * ldL x) :=
        mul_le_mul_of_nonneg_left h3k_le (by linarith only [hL_ge])
      linarith only [hmul, hL3, hpow3]
    have hexp4 : Real.exp (4 * ldL x + 2) ≤ x ^ ((1 : ℝ) / (3 * (ldk x : ℝ))) := by
      rw [hxk_rpow]; exact Real.exp_le_exp.mpr h4L
    have h3sq : 3 * (Real.log x) ^ 2 ≤ Real.exp (4 * ldL x + 2) := by
      have hrew : Real.exp (4 * ldL x + 2) = (Real.exp (ldL x)) ^ 4 * Real.exp 2 := by
        rw [Real.exp_add, show (4 : ℝ) * ldL x = (4 : ℕ) * ldL x by norm_num, Real.exp_nat_mul]
      rw [hrew, hexpL]
      have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
      have hsq_ge1 : (1 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogx_ge10]
      have h4_ge : (Real.log x) ^ 2 ≤ (Real.log x) ^ 4 := by
        have hmul := mul_le_mul_of_nonneg_left hsq_ge1 (sq_nonneg (Real.log x))
        have h4 : (Real.log x) ^ 2 * (Real.log x) ^ 2 = (Real.log x) ^ 4 := by ring
        linarith only [hmul, h4]
      have hmul2 := mul_le_mul h4_ge he2 (by norm_num) (by positivity)
      linarith only [hmul2]
    have hsq_pos : (1 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogx_ge10]
    have h1 : (ldy x : ℝ) < (ldz x : ℝ) := by
      have h2 := h3sq.trans hexp4
      linarith only [hy_le, h2, hz_ge_half, hsq_pos]
    exact_mod_cast h1
  exact ⟨hm_ge, hm_le, hm_gt, hy_ge_2m, hy_ge3, hy_lt_z, hlogx_div_3k, hz_ge_half,
    hM1, hM_le, hM_ge_half⟩

private lemma ld_P_props {x : ℝ} (hx : Real.exp (Real.exp 1000) ≤ x) :
    ∀ s ∈ ldP x,
      2 * 10 ^ 8 ≤ ldX x / (∏ q ∈ s, q) ∧
      ldz x < ldX x / (4 * ∏ q ∈ s, q) ∧
      ((4 / 5 : ℝ) * (x / ((∏ q ∈ s, q : ℕ) : ℝ)) ≤ ((ldX x / (∏ q ∈ s, q) : ℕ) : ℝ)) ∧
      (∀ d, d ∣ (∏ q ∈ s, q) →
        10000 * d ≤ ldX x / (∏ q ∈ s, q) ∧
        (1 / 4 : ℝ) * Real.log x ≤ Real.log (((ldX x / (∏ q ∈ s, q) : ℕ) : ℝ) / (d : ℝ))) := by
  obtain ⟨hx_pos, hlogx_pos, _, _, hlogx_big, hx_big, _, _, hX_gt, hX_ge_half⟩ := ld_basic hx
  have hx_ge1 : (1 : ℝ) ≤ x := by linarith [show (1 : ℝ) ≤ (10 ^ 20 : ℝ) by norm_num]
  have hk_pos : 1 ≤ ldk x := by simp only [ldk]; omega
  have hz_le : (ldz x : ℝ) ≤ x ^ ((1 : ℝ) / (3 * (ldk x : ℝ))) := Nat.floor_le (by positivity)
  have hx_third_big : (10 ^ 12 : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
    have h1 : ((10 ^ 12 : ℝ) ^ (3 : ℕ)) ≤ x := by
      have hpow4 := Real.pow_div_factorial_le_exp (Real.log x) hlogx_pos.le 4
      rw [Real.exp_log hx_pos] at hpow4
      norm_num [Nat.factorial] at hpow4
      have h10 : (10 : ℝ) ^ 36 ≤ (10 : ℝ) ^ 80 / 24 := by norm_num
      have h80 : (10 : ℝ) ^ 80 ≤ (Real.log x) ^ 4 := by
        have := pow_le_pow_left₀ (by positivity) hlogx_big 4
        linarith [show ((10 ^ 20 : ℝ) ^ 4) = (10 : ℝ) ^ 80 by norm_num]
      linarith [show ((10 ^ 12 : ℝ) ^ (3 : ℕ)) = (10 : ℝ) ^ 36 by norm_num]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    linarith [show (10 ^ 12 : ℝ) = 1000000000000 by norm_num]
  have hx_twelfth_big : (10 ^ 3 : ℝ) ≤ x ^ ((1 : ℝ) / 12) := by
    have h1 : (10 ^ 3 : ℝ) ^ (4 : ℕ) ≤ x ^ ((1 : ℝ) / 3) := by
      linarith [show (10 ^ 3 : ℝ) ^ (4 : ℕ) = (10 ^ 12 : ℝ) by norm_num]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hx_pos.le] at h2
    norm_num at h2
    linarith [show (10 ^ 3 : ℝ) = 1000 by norm_num]
  intro s hs
  set P := ∏ q ∈ s, q
  have hPpos : 1 ≤ P := Finset.prod_pos fun q hq =>
    (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hs).1 hq)).2.pos
  have hPle : (P : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
    have hs' := Finset.mem_powersetCard.mp hs
    have h1 : (P : ℝ) ≤ (ldz x : ℝ) ^ ldm x := by
      have hnat : P ≤ ldz x ^ ldm x := by
        calc P ≤ ∏ _p ∈ s, ldz x := Finset.prod_le_prod fun p hp =>
              (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hs'.1 hp)).1).2
          _ = ldz x ^ s.card := Finset.prod_const _
          _ = ldz x ^ ldm x := by rw [hs'.2]
      exact_mod_cast hnat
    have h2 : (ldz x : ℝ) ^ ldm x ≤ (x ^ ((1 : ℝ) / (3 * (ldk x : ℝ)))) ^ ldm x :=
      pow_le_pow_left₀ (by positivity) hz_le _
    have h3 : (x ^ ((1 : ℝ) / (3 * (ldk x : ℝ)))) ^ ldm x = x ^ ((ldm x : ℝ) / (3 * (ldk x : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; ring_nf
    have h4 : x ^ ((ldm x : ℝ) / (3 * (ldk x : ℝ))) ≤ x ^ ((1 : ℝ) / 3) := by
      refine Real.rpow_le_rpow_of_exponent_le hx_ge1 ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (ldm x : ℝ) ≤ (ldk x : ℝ) := by simp [ldk]
      linarith
    exact h1.trans (h2.trans (h3 ▸ h4))
  have hx_23 : x ^ ((2 : ℝ) / 3) ≤ x / (P : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hPle (by positivity : 0 ≤ x ^ ((2 : ℝ) / 3))
    have hadd : x ^ ((2 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) = x := by
      rw [← Real.rpow_add hx_pos]; norm_num
    linarith
  have hx_23_big : (10 ^ 24 : ℝ) ≤ x ^ ((2 : ℝ) / 3) := by
    have hsq : (x ^ ((1 : ℝ) / 3)) ^ 2 = x ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hp := pow_le_pow_left₀ (by positivity) hx_third_big 2
    linarith [show ((10 ^ 12 : ℝ) ^ 2) = (10 ^ 24 : ℝ) by norm_num]
  have hXP_gt : (ldX x : ℝ) / (P : ℝ) - 1 < ((ldX x / P : ℕ) : ℝ) := by
    have hlt : ldX x < P * (ldX x / P + 1) := Nat.lt_mul_div_succ (ldX x) hPpos
    have hcast : (ldX x : ℝ) < (P : ℝ) * (((ldX x / P : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    linarith
  have hXP_ge_45 : (4 / 5 : ℝ) * (x / (P : ℝ)) ≤ ((ldX x / P : ℕ) : ℝ) := by
    have h1 : (x - 1) / (P : ℝ) ≤ (ldX x : ℝ) / (P : ℝ) :=
      div_le_div_of_nonneg_right hX_gt.le (by positivity)
    have h2 : (1 : ℝ) / (P : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hPpos
    have h3 : (x - 1) / (P : ℝ) = x / (P : ℝ) - 1 / (P : ℝ) := by ring
    have hbig : (10 : ℝ) ≤ x / (P : ℝ) := by linarith [show (10 : ℝ) ≤ (10 ^ 24 : ℝ) by norm_num]
    linarith
  have hXP_2e8 : 2 * 10 ^ 8 ≤ ldX x / P := by
    have hR : (2 * 10 ^ 8 : ℝ) ≤ ((ldX x / P : ℕ) : ℝ) := by
      linarith [show (2 * 10 ^ 8 : ℝ) ≤ (4 / 5 : ℝ) * (10 ^ 24 : ℝ) by norm_num]
    exact_mod_cast hR
  have hz_lt : ldz x < ldX x / (4 * P) := by
    have hR : (ldz x : ℝ) < ((ldX x / (4 * P) : ℕ) : ℝ) := by
      have hlt : ldX x < (4 * P) * (ldX x / (4 * P) + 1) := Nat.lt_mul_div_succ (ldX x) (by positivity)
      have hcast : (ldX x : ℝ) < 4 * (P : ℝ) * (((ldX x / (4 * P) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hlt
      have hdiv : (ldX x : ℝ) / (4 * (P : ℝ)) - 1 < ((ldX x / (4 * P) : ℕ) : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
        linarith
      have h1 : x ^ ((2 : ℝ) / 3) / 8 ≤ (ldX x : ℝ) / (4 * (P : ℝ)) := by
        have hrew : (ldX x : ℝ) / (4 * (P : ℝ)) = ((ldX x : ℝ) / (P : ℝ)) / 4 := by ring
        have h2 : (x / 2) / (P : ℝ) ≤ (ldX x : ℝ) / (P : ℝ) :=
          div_le_div_of_nonneg_right hX_ge_half (by positivity)
        have hrew2 : (x / 2) / (P : ℝ) = (x / (P : ℝ)) / 2 := by ring
        linarith
      have hz_le_third : (ldz x : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
        refine hz_le.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 ?_)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ ldk x := by exact_mod_cast hk_pos
        linarith
      have hgap : x ^ ((1 : ℝ) / 3) + 2 < x ^ ((2 : ℝ) / 3) / 8 := by
        have hsq : (x ^ ((1 : ℝ) / 3)) ^ 2 = x ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
        have h16 : (16 : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
          linarith [show (16 : ℝ) ≤ (10 ^ 12 : ℝ) by norm_num]
        nlinarith
      linarith
    exact_mod_cast hR
  refine ⟨hXP_2e8, hz_lt, hXP_ge_45, fun d hd => ?_⟩
  have hd_le : (d : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hPpos hd)
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hPpos
  have hXP_div_d : x ^ ((1 : ℝ) / 4) ≤ ((ldX x / P : ℕ) : ℝ) / (d : ℝ) := by
    have h1 : (4 / 5 : ℝ) * (x ^ ((2 : ℝ) / 3) / x ^ ((1 : ℝ) / 3)) ≤
        ((ldX x / P : ℕ) : ℝ) / (d : ℝ) := by
      have hnum : (4 / 5 : ℝ) * x ^ ((2 : ℝ) / 3) ≤ ((ldX x / P : ℕ) : ℝ) := by linarith
      have hden : (d : ℝ) ≤ x ^ ((1 : ℝ) / 3) := hd_le.trans hPle
      have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
      linarith [show (4 / 5 : ℝ) * x ^ ((2 : ℝ) / 3) / x ^ ((1 : ℝ) / 3) =
          (4 / 5 : ℝ) * (x ^ ((2 : ℝ) / 3) / x ^ ((1 : ℝ) / 3)) by ring]
    have hsub : x ^ ((2 : ℝ) / 3) / x ^ ((1 : ℝ) / 3) = x ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_sub hx_pos]; norm_num
    rw [hsub] at h1
    have hsplit : x ^ ((1 : ℝ) / 3) = x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 12) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [hsplit] at h1
    have h10 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 12) := by
      linarith [show (2 : ℝ) ≤ (10 ^ 3 : ℝ) by norm_num]
    nlinarith [Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 4)]
  have h10000 : 10000 * d ≤ ldX x / P := by
    have hR : (10000 : ℝ) * (d : ℝ) ≤ ((ldX x / P : ℕ) : ℝ) := by
      have h1 : (10000 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
        have hpow : (x ^ ((1 : ℝ) / 12)) ^ 3 = x ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
        have hp := pow_le_pow_left₀ (by positivity) hx_twelfth_big 3
        norm_num at hp
        linarith
      have h2 := h1.trans hXP_div_d
      rwa [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hR
  have hlog_ge : (1 / 4 : ℝ) * Real.log x ≤ Real.log (((ldX x / P : ℕ) : ℝ) / (d : ℝ)) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hXP_div_d
    rwa [Real.log_rpow hx_pos] at h
  exact ⟨h10000, hlog_ge⟩

private lemma ld_S_sub_and_card {x : ℝ} (hx : Real.exp (Real.exp 1000) ≤ x) :
    ldS x ⊆ Finset.Icc 1 (ldX x) ∧ (x / (5 * Real.log x)) * ldW x ≤ ((ldS x).card : ℝ) := by
  classical
  obtain ⟨_, hlogx_pos, _, _, _, _, _, hX_le, _, _⟩ := ld_basic hx
  have hP_props := ld_P_props hx
  have hS_sub : ldS x ⊆ Finset.Icc 1 (ldX x) := by
    intro n hn
    simp only [ldS, ldFiber, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at hn
    rcases hn with ⟨s, hs, p, ⟨⟨_, hp_le⟩, hp_prime⟩, rfl⟩
    have hPpos : 1 ≤ ∏ q ∈ s, q := Finset.prod_pos fun q hq =>
      (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hs).1 hq)).2.pos
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hPpos hp_prime.pos,
      (Nat.mul_le_mul_left _ hp_le).trans (Nat.mul_div_le (ldX x) _)⟩
  have hdisj : Set.PairwiseDisjoint (ldP x : Set (Finset ℕ)) (ldFiber x) := by
    intro s₁ hs₁ s₂ hs₂ hne
    change Disjoint (ldFiber x s₁) (ldFiber x s₂)
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [ldFiber, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at hn₁ hn₂
    rcases hn₁ with ⟨p₁, ⟨⟨hp1_gt, _⟩, hp1_prime⟩, rfl⟩
    rcases hn₂ with ⟨p₂, ⟨⟨hp2_gt, _⟩, hp2_prime⟩, hEq⟩
    have hp1_gtz : ldz x < p₁ := (hP_props s₁ hs₁).2.1.trans hp1_gt
    have hp2_gtz : ldz x < p₂ := (hP_props s₂ hs₂).2.1.trans hp2_gt
    have hpf_eq : ∀ (s : Finset ℕ) (hs : s ∈ ldP x) (p : ℕ) (hp : p.Prime),
        ldz x < p → ((∏ q ∈ s, q) * p).primeFactors = insert p s := by
      intro s hs p hp _
      ext q
      rw [Nat.mem_primeFactors, Finset.mem_insert]
      have hs_p : ∀ r ∈ s, r.Prime := fun r hr =>
        (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hs).1 hr)).2
      have hPpos : ∏ r ∈ s, r ≠ 0 :=
        (Finset.prod_pos fun r hr => (hs_p r hr).pos).ne'
      constructor
      · rintro ⟨hq, hqdvd, _⟩
        rcases (hq.dvd_mul).mp hqdvd with h1 | h2
        · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h1
          exact Or.inr (((Nat.prime_dvd_prime_iff_eq hq (hs_p r hr)).mp hqr) ▸ hr)
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp h2)
      · rintro (rfl | hqs)
        · exact ⟨hp, dvd_mul_left _ _, mul_ne_zero hPpos hp.ne_zero⟩
        · exact ⟨hs_p q hqs, (Finset.dvd_prod_of_mem _ hqs).trans (dvd_mul_right _ _),
            mul_ne_zero hPpos hp.ne_zero⟩
    have hpf1 := hpf_eq s₁ hs₁ p₁ hp1_prime hp1_gtz
    have hpf2 := hpf_eq s₂ hs₂ p₂ hp2_prime hp2_gtz
    have hset : insert p₁ s₁ = insert p₂ s₂ := by rw [← hpf1, ← hpf2, hEq]
    have hp1_mem : p₁ ∈ insert p₂ s₂ := hset ▸ Finset.mem_insert_self p₁ s₁
    have hp12 : p₁ = p₂ := by
      rcases Finset.mem_insert.mp hp1_mem with h | h
      · exact h
      · have hle : p₁ ≤ ldz x := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hs₂).1 h)).1).2
        omega
    subst hp12
    have hnot1 : p₁ ∉ s₁ := fun h => by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hs₁).1 h)).1).2
      omega
    have hnot2 : p₁ ∉ s₂ := fun h => by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hs₂).1 h)).1).2
      omega
    have hs_eq : s₁ = s₂ := by
      have := congr_arg (fun t => t.erase p₁) hset
      simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
    exact hne hs_eq
  have hS_card : (x / (5 * Real.log x)) * ldW x ≤ ((ldS x).card : ℝ) := by
    unfold ldS ldW
    rw [Finset.card_biUnion hdisj, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    set P := ∏ q ∈ s, q
    have hPpos : 1 ≤ P := Finset.prod_pos fun q hq =>
      (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hs).1 hq)).2.pos
    have hprops := hP_props s hs
    have hinj : Function.Injective (fun p => P * p) := fun a b hab =>
      Nat.eq_of_mul_eq_mul_left hPpos hab
    have hfib_card : (ldFiber x s).card =
        ((Finset.Ioc (ldX x / (4 * P)) (ldX x / P)).filter Nat.Prime).card :=
      Finset.card_image_of_injective _ hinj
    rw [hfib_card]
    have hdiv_eq : ldX x / (4 * P) = (ldX x / P) / 4 := by
      rw [Nat.div_div_eq_div_mul, mul_comm]
    rw [hdiv_eq]
    have hXP_ge : 2 * 10 ^ 8 ≤ ldX x / P := hprops.1
    have hblk := prime_block_lower hXP_ge
    have hlogXP_le : Real.log ((ldX x / P : ℕ) : ℝ) ≤ Real.log x := by
      refine Real.log_le_log (by exact_mod_cast (show 0 < ldX x / P by omega)) ?_
      exact ((Nat.cast_le (α := ℝ)).mpr (Nat.div_le_self (ldX x) P)).trans hX_le
    have hlogXP_pos : 0 < Real.log ((ldX x / P : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < ldX x / P by omega))
    have hstep1 : ((ldX x / P : ℕ) : ℝ) / (4 * Real.log x) ≤
        ((ldX x / P : ℕ) : ℝ) / (4 * Real.log ((ldX x / P : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hstep2 : (x / (5 * Real.log x)) * ((1 : ℝ) / (∏ q ∈ s, (q : ℝ))) ≤
        ((ldX x / P : ℕ) : ℝ) / (4 * Real.log x) := by
      have hPcast : ∏ q ∈ s, (q : ℝ) = (P : ℝ) := by simp [P]
      rw [hPcast]
      have h45 := hprops.2.2.1
      have hrew : (x / (5 * Real.log x)) * ((1 : ℝ) / (P : ℝ)) =
          ((4 / 5 : ℝ) * (x / (P : ℝ))) / (4 * Real.log x) := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right h45 (by positivity)
    exact hstep2.trans (hstep1.trans hblk)
  exact ⟨hS_sub, hS_card⟩

private lemma ld_Sbad_card_upper {x : ℝ} (hx : Real.exp (Real.exp 1000) ≤ x) :
    (((ldS x).filter (fun n => leastConsecProd n ≤ ldM x)).card : ℝ) ≤
      (x / (10 * Real.log x)) * ldW x := by
  classical
  obtain ⟨_, hlogx_pos, _, _, _, _, hX_ge1, hX_le, _, hX_ge_half⟩ := ld_basic hx
  obtain ⟨_, _, _, hy_ge_2m, hy_ge3, _, _, _, hM1, hM_le, _⟩ := ld_param_bounds hx
  have hP_props := ld_P_props hx
  let Sbad := (ldS x).filter (fun n => leastConsecProd n ≤ ldM x)
  have hSbad_biUnion : Sbad ⊆ (ldP x).biUnion (fun s => (ldFiber x s).filter (fun n => leastConsecProd n ≤ ldM x)) := by
    intro n hn
    simp only [Sbad, ldS, Finset.mem_filter, Finset.mem_biUnion] at hn ⊢
    rcases hn with ⟨⟨s, hs, hnf⟩, hle⟩
    exact ⟨s, hs, hnf, hle⟩
  have hcard_sum : (Sbad.card : ℝ) ≤
      ∑ s ∈ ldP x, (((ldFiber x s).filter (fun n => leastConsecProd n ≤ ldM x)).card : ℝ) := by
    have hnat : Sbad.card ≤ ∑ s ∈ ldP x, ((ldFiber x s).filter (fun n => leastConsecProd n ≤ ldM x)).card :=
      (Finset.card_le_card hSbad_biUnion).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hfiber_bad : ∀ s ∈ ldP x,
      (((ldFiber x s).filter (fun n => leastConsecProd n ≤ ldM x)).card : ℝ) ≤
        480 * ((2 : ℝ) ^ ldm x) * ((ldM x : ℝ) / (((∏ q ∈ s, q : ℕ) : ℝ) * Real.log x)) := by
    intro s hs
    set P := ∏ q ∈ s, q
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq =>
      (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hs).1 hq)).2
    have hPpos : 1 ≤ P := Finset.prod_pos fun q hq => (hs_prime q hq).pos
    have hmin_s : ∀ q ∈ s, ldy x < q := fun q hq =>
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hs).1 hq)).1).1
    have hcard_s : s.card = ldm x := (Finset.mem_powersetCard.mp hs).2
    have hPbound := (hP_props s hs).2.2.2
    let badP := (Finset.Ioc (ldX x / (4 * P)) (ldX x / P)).filter
      (fun p => p.Prime ∧ leastConsecProd (P * p) ≤ ldM x)
    have hfib_card : ((ldFiber x s).filter (fun n => leastConsecProd n ≤ ldM x)).card ≤ badP.card := by
      have hsub : (ldFiber x s).filter (fun n => leastConsecProd n ≤ ldM x) ⊆ badP.image (fun p => P * p) := by
        intro n hn
        simp only [ldFiber, Finset.mem_filter, Finset.mem_image, Finset.mem_Ioc] at hn
        rcases hn with ⟨⟨p, ⟨hpI, hp_prime⟩, rfl⟩, hle⟩
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hpI, hp_prime, hle⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hbadP_cover : badP ⊆ s.powerset.biUnion (fun s₁ =>
        let a' := ∏ q ∈ s₁, q
        let b' := ∏ q ∈ s \ s₁, q
        ((Finset.Ioc (ldX x / (4 * P)) (ldX x / P)).filter
          (fun p => p.Prime ∧ ∃ m' ∈ Finset.Icc 1 (ldM x), a' * p ∣ m' ∧ b' ∣ m' + 1)) ∪
        ((Finset.Ioc (ldX x / (4 * P)) (ldX x / P)).filter
          (fun p => p.Prime ∧ ∃ m' ∈ Finset.Icc 1 (ldM x), a' ∣ m' ∧ b' * p ∣ m' + 1))) := by
      intro p hp
      simp only [badP, Finset.mem_filter] at hp
      rcases hp with ⟨hpI, hp_prime, htle⟩
      have hPp_pos : 1 ≤ P * p := Nat.mul_pos hPpos hp_prime.pos
      obtain ⟨hm'_pos, hPp_dvd⟩ := leastConsecProd_mem hPp_pos
      set m' := leastConsecProd (P * p)
      have hm'_mem : m' ∈ Finset.Icc 1 (ldM x) := Finset.mem_Icc.mpr ⟨hm'_pos, htle⟩
      let s₁ := s.filter (fun q => q ∣ m')
      have hs₁_sub : s₁ ⊆ s := Finset.filter_subset _ _
      have hprod_dvd : ∀ (t : Finset ℕ), t ⊆ s → ∀ N : ℕ, (∀ q ∈ t, q ∣ N) → (∏ q ∈ t, q) ∣ N := by
        intro t ht N hN
        induction t using Finset.induction with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha]
          have ha_sub : a ∈ s := ht (Finset.mem_insert_self a t)
          have ht_sub : t ⊆ s := fun q hq => ht (Finset.mem_insert_of_mem hq)
          have hcop : Nat.Coprime a (∏ q ∈ t, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes (hs_prime a ha_sub) (hs_prime q (ht_sub hq))).mpr
                (fun heq => ha (heq ▸ hq))
          exact hcop.mul_dvd_of_dvd_of_dvd (hN a (Finset.mem_insert_self a t))
            (ih ht_sub (fun q hq => hN q (Finset.mem_insert_of_mem hq)))
      have hs₁_dvd : (∏ q ∈ s₁, q) ∣ m' :=
        hprod_dvd s₁ hs₁_sub m' (fun q hq => (Finset.mem_filter.mp hq).2)
      have hs₂_dvd : (∏ q ∈ s \ s₁, q) ∣ m' + 1 := by
        refine hprod_dvd (s \ s₁) Finset.sdiff_subset (m' + 1) ?_
        intro q hq
        rw [Finset.mem_sdiff] at hq
        have hq_prime := hs_prime q hq.1
        have hq_not_m : ¬ (q ∣ m') := fun h => hq.2 (Finset.mem_filter.mpr ⟨hq.1, h⟩)
        have hq_dvd_prod : q ∣ m' * (m' + 1) :=
          ((Finset.dvd_prod_of_mem _ hq.1).trans (dvd_mul_right P p)).trans hPp_dvd
        exact (hq_prime.dvd_mul.mp hq_dvd_prod).resolve_left hq_not_m
      have hp_dvd_prod : p ∣ m' * (m' + 1) := (dvd_mul_left p P).trans hPp_dvd
      have hp_not_s : p ∉ s := fun h => by
        have hp_gt : ldz x < p := (hP_props s hs).2.1.trans (Finset.mem_Ioc.mp hpI).1
        have hp_le : p ≤ ldz x := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hs).1 h)).1).2
        omega
      have hp_cop_s : ∀ t ⊆ s, Nat.Coprime (∏ q ∈ t, q) p := by
        intro t ht
        refine Nat.Coprime.prod_left fun q hq => ?_
        have hne : q ≠ p := fun h => hp_not_s (h ▸ ht hq)
        exact (Nat.coprime_primes (hs_prime q (ht hq)) hp_prime).mpr hne
      rw [Finset.mem_biUnion]
      refine ⟨s₁, Finset.mem_powerset.mpr hs₁_sub, ?_⟩
      rw [Finset.mem_union]
      rcases hp_prime.dvd_mul.mp hp_dvd_prod with hpm | hpm1
      · left
        refine Finset.mem_filter.mpr ⟨hpI, hp_prime, m', hm'_mem, ?_, hs₂_dvd⟩
        exact (hp_cop_s s₁ hs₁_sub).mul_dvd_of_dvd_of_dvd hs₁_dvd hpm
      · right
        refine Finset.mem_filter.mpr ⟨hpI, hp_prime, m', hm'_mem, hs₁_dvd, ?_⟩
        exact (hp_cop_s (s \ s₁) Finset.sdiff_subset).mul_dvd_of_dvd_of_dvd hs₂_dvd hpm1
    have hbadP_le : (badP.card : ℝ) ≤
        ∑ _s₁ ∈ s.powerset,
          (160 * (ldM x : ℝ) / ((P : ℝ) * Real.log x) + 320 * (ldM x : ℝ) / ((P : ℝ) * Real.log x)) := by
      have hnat : badP.card ≤ ∑ s₁ ∈ s.powerset,
          (((Finset.Ioc (ldX x / (4 * P)) (ldX x / P)).filter
              (fun p => p.Prime ∧ ∃ m' ∈ Finset.Icc 1 (ldM x), (∏ q ∈ s₁, q) * p ∣ m' ∧ (∏ q ∈ s \ s₁, q) ∣ m' + 1)).card +
           ((Finset.Ioc (ldX x / (4 * P)) (ldX x / P)).filter
              (fun p => p.Prime ∧ ∃ m' ∈ Finset.Icc 1 (ldM x), (∏ q ∈ s₁, q) ∣ m' ∧ (∏ q ∈ s \ s₁, q) * p ∣ m' + 1)).card) := by
        calc badP.card
            ≤ _ := (Finset.card_le_card hbadP_cover).trans Finset.card_biUnion_le
          _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _
      have hreal : (badP.card : ℝ) ≤ ∑ s₁ ∈ s.powerset,
          ((((Finset.Ioc (ldX x / (4 * P)) (ldX x / P)).filter
              (fun p => p.Prime ∧ ∃ m' ∈ Finset.Icc 1 (ldM x), (∏ q ∈ s₁, q) * p ∣ m' ∧ (∏ q ∈ s \ s₁, q) ∣ m' + 1)).card : ℝ) +
           (((Finset.Ioc (ldX x / (4 * P)) (ldX x / P)).filter
              (fun p => p.Prime ∧ ∃ m' ∈ Finset.Icc 1 (ldM x), (∏ q ∈ s₁, q) ∣ m' ∧ (∏ q ∈ s \ s₁, q) * p ∣ m' + 1)).card : ℝ)) := by
        exact_mod_cast hnat
      refine hreal.trans (Finset.sum_le_sum fun s₁ hs₁ => ?_)
      rw [Finset.mem_powerset] at hs₁
      have hsplit : (∏ q ∈ s₁, q) * (∏ q ∈ s \ s₁, q) = P := by
        rw [mul_comm]; exact Finset.prod_sdiff hs₁
      have ha1 : 1 ≤ ∏ q ∈ s₁, q := Finset.prod_pos fun q hq => (hs_prime q (hs₁ hq)).pos
      have hb1 : 1 ≤ ∏ q ∈ s \ s₁, q := Finset.prod_pos fun q hq => (hs_prime q (Finset.sdiff_subset hq)).pos
      have hA := bad_count_caseA (M := ldM x) hX_ge1 hX_le hX_ge_half hlogx_pos s hs_prime (ldy x) (ldm x) hy_ge_2m (by omega)
        hcard_s hmin_s hPbound (∏ q ∈ s₁, q) (∏ q ∈ s \ s₁, q) hsplit hb1
      have hB := bad_count_caseB hX_ge1 hM1 hlogx_pos s hs_prime (ldy x) (ldm x) hy_ge_2m (by omega)
        hcard_s hmin_s hPbound (∏ q ∈ s₁, q) (∏ q ∈ s \ s₁, q) hsplit ha1
      linarith
    have hpow_card : (s.powerset.card : ℝ) = (2 : ℝ) ^ ldm x := by
      rw [Finset.card_powerset, hcard_s]; norm_cast
    have hsum_eval : ∑ _s₁ ∈ s.powerset,
        (160 * (ldM x : ℝ) / ((P : ℝ) * Real.log x) + 320 * (ldM x : ℝ) / ((P : ℝ) * Real.log x)) =
        480 * ((2 : ℝ) ^ ldm x) * ((ldM x : ℝ) / ((P : ℝ) * Real.log x)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hpow_card]; ring
    exact (Nat.cast_le.mpr hfib_card).trans (hsum_eval ▸ hbadP_le)
  have hsum_all := hcard_sum.trans (Finset.sum_le_sum hfiber_bad)
  rw [← Finset.mul_sum] at hsum_all
  have hW_rew : ∑ s ∈ ldP x, (ldM x : ℝ) / (((∏ q ∈ s, q : ℕ) : ℝ) * Real.log x) =
      ((ldM x : ℝ) / Real.log x) * ldW x := by
    unfold ldW
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hcast : ((∏ q ∈ s, q : ℕ) : ℝ) = ∏ q ∈ s, (q : ℝ) := by push_cast; rfl
    rw [hcast]; ring
  rw [hW_rew] at hsum_all
  have h2k : (2 : ℝ) ^ ldk x = 2 * (2 : ℝ) ^ ldm x := by simp [ldk, pow_succ']
  have hcoeff : 480 * (2 : ℝ) ^ ldm x * ((ldM x : ℝ) / Real.log x) ≤ x / (10 * Real.log x) := by
    have h1 : 480 * (2 : ℝ) ^ ldm x * (ldM x : ℝ) ≤ 480 * (2 : ℝ) ^ ldm x * (x / (2400 * (2 : ℝ) ^ ldk x)) :=
      mul_le_mul_of_nonneg_left hM_le (by positivity)
    rw [h2k] at h1
    have h2 : 480 * (2 : ℝ) ^ ldm x * (x / (2400 * (2 * (2 : ℝ) ^ ldm x))) = x / 10 := by
      field_simp; ring
    have h3 : 480 * (2 : ℝ) ^ ldm x * (ldM x : ℝ) ≤ x / 10 := by linarith
    have h4 := div_le_div_of_nonneg_right h3 hlogx_pos.le
    linarith [show 480 * (2 : ℝ) ^ ldm x * ((ldM x : ℝ) / Real.log x) =
        (480 * (2 : ℝ) ^ ldm x * (ldM x : ℝ)) / Real.log x by ring,
      show (x / 10) / Real.log x = x / (10 * Real.log x) by ring]
  have hW_nn : 0 ≤ ldW x := Finset.sum_nonneg fun _ _ => by positivity
  calc (Sbad.card : ℝ)
      ≤ 480 * (2 : ℝ) ^ ldm x * (((ldM x : ℝ) / Real.log x) * ldW x) := hsum_all
    _ = (480 * (2 : ℝ) ^ ldm x * ((ldM x : ℝ) / Real.log x)) * ldW x := by ring
    _ ≤ (x / (10 * Real.log x)) * ldW x := mul_le_mul_of_nonneg_right hcoeff hW_nn

private lemma ld_W_lower {x : ℝ} (hx : Real.exp (Real.exp 1000) ≤ x) :
    48000 * (2 : ℝ) ^ ldk x * (Real.log x) ^ ((1 : ℝ) / 3) ≤ ldW x := by
  obtain ⟨hx_pos, hlogx_pos, hL_ge, _, hlogx_big, _, _, _, _, _⟩ := ld_basic hx
  obtain ⟨hm_ge, hm_le, hm_gt, hy_ge_2m, hy_ge3, hy_lt_z, hlogx_div_3k, hz_ge_half, _, _, _⟩ :=
    ld_param_bounds hx
  have hk_le : (ldk x : ℝ) ≤ ldL x / 2 + 1 := by
    simp only [ldk, Nat.cast_add, Nat.cast_one]; linarith
  have hk_pos : 1 ≤ ldk x := by simp only [ldk]; omega
  have hy_le : (ldy x : ℝ) ≤ (Real.log x) ^ 2 := Nat.floor_le (by positivity)
  have hxk_rpow : x ^ ((1 : ℝ) / (3 * (ldk x : ℝ))) = Real.exp (Real.log x / (3 * (ldk x : ℝ))) := by
    rw [Real.rpow_def_of_pos hx_pos]; ring_nf
  set L' : ℝ := ∑ p ∈ ldQ x, (1 : ℝ) / (p : ℝ)
  have hL'_ge : (0.91 : ℝ) * ldL x ≤ L' := by
    have hmert := mertens_inv_prime_sum_lower hy_ge3 hy_lt_z
    have hlogz_ge : Real.log x / (4 * (ldk x : ℝ)) ≤ Real.log (ldz x : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hz_ge_half
      rw [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' (by norm_num),
        hxk_rpow, Real.log_exp] at h1
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hgap : Real.log x / (3 * (ldk x : ℝ)) - Real.log x / (4 * (ldk x : ℝ)) =
          (Real.log x / (3 * (ldk x : ℝ))) / 4 := by ring
      linarith
    have hloglogz_ge : ldL x - Real.log (4 * (ldk x : ℝ)) ≤ Real.log (Real.log (ldz x : ℝ)) := by
      have h := Real.log_le_log (by positivity) hlogz_ge
      rw [Real.log_div hlogx_pos.ne' (by positivity)] at h
      exact h
    have hlogy1_le : Real.log ((ldy x : ℝ) + 1) ≤ 3 * ldL x := by
      have hlogx_ge2 : (2 : ℝ) ≤ Real.log x := by linarith [show (2 : ℝ) ≤ (10 ^ 20 : ℝ) by norm_num]
      have hy1_le : (ldy x : ℝ) + 1 ≤ 2 * (Real.log x) ^ 2 := by nlinarith
      have h1 := Real.log_le_log (by positivity) hy1_le
      rw [Real.log_mul (by norm_num) (pow_pos hlogx_pos 2).ne', Real.log_pow] at h1
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      push_cast at h1
      change Real.log ((ldy x : ℝ) + 1) ≤ Real.log 2 + 2 * ldL x at h1
      linarith
    have hloglogy1_le : Real.log (Real.log ((ldy x : ℝ) + 1)) ≤ Real.log (3 * ldL x) := by
      refine Real.log_le_log ?_ hlogy1_le
      exact Real.log_pos (by exact_mod_cast (show 1 < ldy x + 1 by omega))
    have h4k_le : 4 * (ldk x : ℝ) ≤ 3 * ldL x := by linarith
    have hlog4k_le : Real.log (4 * (ldk x : ℝ)) ≤ Real.log (3 * ldL x) :=
      Real.log_le_log (by positivity) h4k_le
    have hlog3L_le : Real.log (3 * ldL x) ≤ (3 / 100 : ℝ) * ldL x + 5 := by
      have h1 : Real.log (3 * ldL x / 100) ≤ 3 * ldL x / 100 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at h1
      have hlog100 : Real.log 100 ≤ 5 := by
        have he : (100 : ℝ) ≤ Real.exp 5 := by
          have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hp := pow_le_pow_left₀ (by norm_num) h27 5
          rw [← Real.exp_nat_mul, mul_one] at hp
          norm_num at hp
          linarith
        have h2 := Real.log_le_log (by norm_num) he
        rwa [Real.log_exp] at h2
      linarith
    change Real.log (Real.log (ldz x : ℝ)) - Real.log (Real.log ((ldy x : ℝ) + 1)) - 15 ≤ L' at hmert
    linarith
  have hm_div_y_le : (ldm x : ℝ) / (ldy x : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (show ldm x ≤ ldy x by omega)
  have hbase_ge : (0.90 : ℝ) * ldL x ≤ L' - (ldm x : ℝ) / (ldy x : ℝ) := by linarith
  have hW_pow : ((0.90 : ℝ) * ldL x) ^ ldm x / ((ldm x) ! : ℝ) ≤ ldW x := by
    have h1 := powersetCard_inv_prod_lower (ldQ x)
      (fun p hp => (Finset.mem_filter.mp hp).2.one_le) (ldy x)
      (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le)
      (by omega) (ldm x) (by linarith)
    have h2 : ((0.90 : ℝ) * ldL x) ^ ldm x ≤ (L' - (ldm x : ℝ) / (ldy x : ℝ)) ^ ldm x :=
      pow_le_pow_left₀ (by positivity) hbase_ge (ldm x)
    exact (div_le_div_of_nonneg_right h2 (by positivity)).trans h1
  have hfac := factorial_le_exp_mul (ldm x) (by omega)
  have hW_ge1 : ((0.90 : ℝ) * ldL x) ^ ldm x /
      (Real.exp 1 * (ldm x : ℝ) * ((ldm x : ℝ) / Real.exp 1) ^ ldm x) ≤ ldW x :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac).trans hW_pow
  have hrew : ((0.90 : ℝ) * ldL x) ^ ldm x /
      (Real.exp 1 * (ldm x : ℝ) * ((ldm x : ℝ) / Real.exp 1) ^ ldm x) =
      (((0.90 : ℝ) * ldL x * Real.exp 1) / (ldm x : ℝ)) ^ ldm x / (Real.exp 1 * (ldm x : ℝ)) := by
    rw [div_pow, div_pow]
    have he0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hm0 : (ldm x : ℝ) ≠ 0 := by positivity
    field_simp
    simp only [mul_pow]
  rw [hrew] at hW_ge1
  have hbase2 : 2 * Real.exp (4 / 5) ≤ (0.90 : ℝ) * ldL x * Real.exp 1 / (ldm x : ℝ) := by
    have hLm : (2 : ℝ) ≤ ldL x / (ldm x : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have he45 : Real.exp (4 / 5) ≤ 0.90 * Real.exp 1 := by
      have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he1_ub : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have hpow5 : (Real.exp (4 / 5)) ^ 5 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hexp4_lt : Real.exp 4 < (2.4 : ℝ) ^ 5 := by
        have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        have hp := pow_lt_pow_left₀ he1_ub (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
        norm_num at hp ⊢
        linarith
      have hle24 : Real.exp (4 / 5) ≤ 2.4 := by
        by_contra hgt
        push Not at hgt
        have hp := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 2.4) (by norm_num : 5 ≠ 0)
        linarith
      linarith
    have h1 : (0.90 : ℝ) * ldL x * Real.exp 1 / (ldm x : ℝ) = (0.90 * Real.exp 1) * (ldL x / (ldm x : ℝ)) := by ring
    rw [h1]
    nlinarith [Real.exp_pos (4 / 5)]
  have hpow_ge : (2 : ℝ) ^ ldm x * Real.exp ((4 / 5 : ℝ) * (ldm x : ℝ)) ≤
      (((0.90 : ℝ) * ldL x * Real.exp 1) / (ldm x : ℝ)) ^ ldm x := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase2 (ldm x)
    rw [mul_pow, ← Real.exp_nat_mul] at h1
    have hcomm : (ldm x : ℝ) * (4 / 5 : ℝ) = (4 / 5 : ℝ) * (ldm x : ℝ) := by ring
    rwa [hcomm] at h1
  have h2k : (2 : ℝ) ^ ldk x = 2 * (2 : ℝ) ^ ldm x := by simp [ldk, pow_succ']
  have hlogx_third : (Real.log x) ^ ((1 : ℝ) / 3) = Real.exp (ldL x / 3) := by
    unfold ldL; rw [Real.rpow_def_of_pos hlogx_pos]; ring_nf
  rw [h2k, hlogx_third]
  have hdiff_ge : ldL x / 20 ≤ (4 / 5 : ℝ) * (ldm x : ℝ) - ldL x / 3 := by linarith
  have hexp_dom : 96000 * Real.exp 1 * (ldm x : ℝ) ≤ Real.exp (ldL x / 20) := by
    have hpow7 := Real.pow_div_factorial_le_exp (ldL x / 20) (by linarith) 7
    have hfac7 : ((7 ! : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hfac7] at hpow7
    have hu : (50 : ℝ) ≤ ldL x / 20 := by linarith
    have hu6 : (50 : ℝ) ^ 6 ≤ (ldL x / 20) ^ 6 := pow_le_pow_left₀ (by norm_num) hu 6
    have hpow_split : (ldL x / 20) ^ 7 = (ldL x / 20) * (ldL x / 20) ^ 6 := by ring
    rw [hpow_split] at hpow7
    have h96 : 96000 * Real.exp 1 * (ldm x : ℝ) ≤ 150000 * ldL x := by
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h1 : Real.exp 1 * (ldm x : ℝ) ≤ 3 * (ldL x / 2) :=
        mul_le_mul he3.le hm_le (by positivity) (by norm_num)
      linarith
    have h50 : 150000 * ldL x ≤ (ldL x / 20) * (50 : ℝ) ^ 6 / 5040 := by
      have hnum : (150000 : ℝ) ≤ (50 : ℝ) ^ 6 / (20 * 5040) := by norm_num
      have hrew2 : (ldL x / 20) * (50 : ℝ) ^ 6 / 5040 = ldL x * ((50 : ℝ) ^ 6 / (20 * 5040)) := by ring
      have h1 := mul_le_mul_of_nonneg_left hnum (by linarith : (0 : ℝ) ≤ ldL x)
      linarith
    have hstep : (ldL x / 20) * (50 : ℝ) ^ 6 / 5040 ≤ (ldL x / 20) * (ldL x / 20) ^ 6 / 5040 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu6 (by positivity)) (by norm_num)
    linarith
  have hexp_mul : 96000 * Real.exp 1 * (ldm x : ℝ) * Real.exp (ldL x / 3) ≤
      Real.exp ((4 / 5 : ℝ) * (ldm x : ℝ)) := by
    have h1 := hexp_dom.trans (Real.exp_le_exp.mpr hdiff_ge)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (ldL x / 3)).le
    rwa [← Real.exp_add, sub_add_cancel] at h2
  have hfinal : 48000 * (2 * (2 : ℝ) ^ ldm x) * Real.exp (ldL x / 3) ≤
      ((2 : ℝ) ^ ldm x * Real.exp ((4 / 5 : ℝ) * (ldm x : ℝ))) / (Real.exp 1 * (ldm x : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hexp_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ldm x)
    linarith
  exact hfinal.trans ((div_le_div_of_nonneg_right hpow_ge (by positivity)).trans hW_ge1)

private lemma sum_leastConsecProd_lower {x : ℝ} (hx : Real.exp (Real.exp 1000) ≤ x) :
    x ^ 2 / (Real.log x) ^ ((2 : ℝ) / 3) ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (leastConsecProd n : ℝ) := by
  classical
  obtain ⟨hx_pos, hlogx_pos, _, _, _, _, _, _, _, _⟩ := ld_basic hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hM_ge_half⟩ := ld_param_bounds hx
  obtain ⟨hS_sub, hS_card⟩ := ld_S_sub_and_card hx
  have hSbad_le := ld_Sbad_card_upper hx
  have hW_target := ld_W_lower hx
  let Sbad := (ldS x).filter (fun n => leastConsecProd n ≤ ldM x)
  let Sgood := (ldS x).filter (fun n => ¬ (leastConsecProd n ≤ ldM x))
  have hSgood_card : (x / (10 * Real.log x)) * ldW x ≤ (Sgood.card : ℝ) := by
    have hsplit : Sbad.card + Sgood.card = (ldS x).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1
      ext n
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hsplitR : (Sbad.card : ℝ) + (Sgood.card : ℝ) = ((ldS x).card : ℝ) := by exact_mod_cast hsplit
    change (Sbad.card : ℝ) ≤ (x / (10 * Real.log x)) * ldW x at hSbad_le
    have hhalf : (x / (5 * Real.log x)) * ldW x = 2 * ((x / (10 * Real.log x)) * ldW x) := by ring
    linarith
  have hsum_ge_good : (x ^ 2 / (48000 * (2 : ℝ) ^ ldk x * Real.log x)) * ldW x ≤
      ∑ n ∈ Finset.Icc 1 (ldX x), (leastConsecProd n : ℝ) := by
    have hsub : Sgood ⊆ Finset.Icc 1 (ldX x) := (Finset.filter_subset _ _).trans hS_sub
    have h1 : (Sgood.card : ℝ) * (ldM x : ℝ) ≤ ∑ n ∈ Sgood, (leastConsecProd n : ℝ) := by
      calc (Sgood.card : ℝ) * (ldM x : ℝ)
          = ∑ _n ∈ Sgood, (ldM x : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Sgood, (leastConsecProd n : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [Finset.mem_filter] at hn
            exact_mod_cast (show ldM x ≤ leastConsecProd n by omega)
    have h2 : ∑ n ∈ Sgood, (leastConsecProd n : ℝ) ≤ ∑ n ∈ Finset.Icc 1 (ldX x), (leastConsecProd n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hW_nn : 0 ≤ ldW x := Finset.sum_nonneg fun _ _ => by positivity
    have h3 : (x / (10 * Real.log x)) * ldW x * (x / (4800 * (2 : ℝ) ^ ldk x)) ≤
        (Sgood.card : ℝ) * (ldM x : ℝ) :=
      mul_le_mul hSgood_card hM_ge_half (by positivity) (by positivity)
    have hrew : (x / (10 * Real.log x)) * ldW x * (x / (4800 * (2 : ℝ) ^ ldk x)) =
        (x ^ 2 / (48000 * (2 : ℝ) ^ ldk x * Real.log x)) * ldW x := by ring
    linarith
  have hcomb : x ^ 2 / (Real.log x) ^ ((2 : ℝ) / 3) ≤
      (x ^ 2 / (48000 * (2 : ℝ) ^ ldk x * Real.log x)) * ldW x := by
    have hmul := mul_le_mul_of_nonneg_left hW_target
      (by positivity : 0 ≤ x ^ 2 / (48000 * (2 : ℝ) ^ ldk x * Real.log x))
    have hrew : (x ^ 2 / (48000 * (2 : ℝ) ^ ldk x * Real.log x)) *
        (48000 * (2 : ℝ) ^ ldk x * (Real.log x) ^ ((1 : ℝ) / 3)) =
        x ^ 2 / (Real.log x) ^ ((2 : ℝ) / 3) := by
      have h23 : (Real.log x) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hlogx_pos _).ne'
      have h2k0 : (2 : ℝ) ^ ldk x ≠ 0 := by positivity
      have hstep : (Real.log x) ^ ((1 : ℝ) / 3) / Real.log x =
          1 / (Real.log x) ^ ((2 : ℝ) / 3) := by
        rw [div_eq_div_iff hlogx_pos.ne' h23, one_mul, ← Real.rpow_add hlogx_pos]
        norm_num
      calc (x ^ 2 / (48000 * (2 : ℝ) ^ ldk x * Real.log x)) *
            (48000 * (2 : ℝ) ^ ldk x * (Real.log x) ^ ((1 : ℝ) / 3))
          = x ^ 2 * ((Real.log x) ^ ((1 : ℝ) / 3) / Real.log x) := by field_simp
        _ = x ^ 2 * (1 / (Real.log x) ^ ((2 : ℝ) / 3)) := by rw [hstep]
        _ = x ^ 2 / (Real.log x) ^ ((2 : ℝ) / 3) := by ring
    linarith
  exact hcomb.trans hsum_ge_good

/-- Main theorem: Erdős–Hall's conjecture is false at `c = 2 / 3 < Real.log 2`. -/
theorem not_hall_conjecture :
    ¬ ∀ c < Real.log 2,
      (fun x ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((sInf { m : ℕ | 0 < m ∧ n ∣ ∏ i ∈ Finset.range 2, (m + i) } : ℕ) : ℝ)) =o[Filter.atTop]
      (fun x ↦ x ^ 2 / (Real.log x) ^ c) := by
  intro hall
  have hc : (2 : ℝ) / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlo := hall ((2 : ℝ) / 3) hc
  have hev := hlo.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨B, hB⟩
  set x := max B (Real.exp (Real.exp 1000))
  have hxB : B ≤ x := le_max_left _ _
  have hxE : Real.exp (Real.exp 1000) ≤ x := le_max_right _ _
  have hupper := hB x hxB
  have hlower := sum_leastConsecProd_lower hxE
  have hlogx_pos : 0 < Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hxE
    rw [Real.log_exp] at h
    exact (Real.exp_pos 1000).trans_le h
  have hx_pos : 0 < x := (Real.exp_pos _).trans_le hxE
  have hrhs_pos : 0 < x ^ 2 / (Real.log x) ^ ((2 : ℝ) / 3) := by positivity
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (leastConsecProd n : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  change ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (leastConsecProd n : ℝ)‖ ≤
    (1 / 2) * ‖x ^ 2 / (Real.log x) ^ ((2 : ℝ) / 3)‖ at hupper
  rw [Real.norm_of_nonneg hsum_nn, Real.norm_of_nonneg hrhs_pos.le] at hupper
  linarith

end Erdos394HallDisproof
