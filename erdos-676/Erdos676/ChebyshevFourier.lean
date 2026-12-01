/-
Copyright 2026 The Formal Conjectures Authors and Mira Leung.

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
# Chebyshev, Mertens, and Fourier Estimates for Erdős Problem 676

Parts 0 and 1 of the disproof of Erdős Problem 676: elementary Chebyshev/Mertens
estimates and Fourier analysis for large-prime avoidance (Section 2 of Howe–Huffman–Kohlmeyer–Kruer).
-/

@[expose] public section

namespace Erdos676.Helpers

open Finset Filter Real

/- ### Part 0: Elementary Chebyshev and Mertens estimates -/

/-- Bounds `n log n - n ≤ log (n!) ≤ n log n` for every positive integer `n`. -/
lemma log_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) ∧
      Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  constructor
  · have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
      have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
      exact (Finset.single_le_sum (fun k _ => by positivity) hmem).trans hsum
    have hmul : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (n.factorial : ℝ) :=
      (div_le_iff₀ hfac_pos).mp hterm
    have hlog := Real.log_le_log (by positivity) hmul
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp] at hlog
    linarith
  · have hpow : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    have hlog := Real.log_le_log hfac_pos (by exact_mod_cast hpow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n)
    rwa [Real.log_pow] at hlog

/-- For `m ≥ 2`, `log m / (m * (m - 1)) ≤ 8 * (1 / √(m - 1) - 1 / √m)`. -/
lemma log_div_mul_pred_le {m : ℕ} (hm : 2 ≤ m) :
    Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      8 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hs0 : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  have hs1 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  have hsle : Real.sqrt ((m : ℝ) - 1) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hlog : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    have h1 : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hs1
    rw [Real.log_sqrt hm0.le] at h1
    linarith
  have hdiff : 1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ) =
      1 / (Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) *
        (Real.sqrt ((m : ℝ) - 1) + Real.sqrt (m : ℝ))) := by
    have hsq : Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1) =
        1 / (Real.sqrt ((m : ℝ) - 1) + Real.sqrt (m : ℝ)) := by
      have hne : Real.sqrt ((m : ℝ) - 1) + Real.sqrt (m : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff hne]
      nlinarith [Real.sq_sqrt hm0.le, Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) - 1 by linarith)]
    have hne1 : Real.sqrt ((m : ℝ) - 1) ≠ 0 := hs0.ne'
    have hne2 : Real.sqrt (m : ℝ) ≠ 0 := hs1.ne'
    rw [div_sub_div _ _ hne1 hne2, one_mul, mul_one, hsq]
    have hne3 : Real.sqrt ((m : ℝ) - 1) + Real.sqrt (m : ℝ) ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3]
  rw [hdiff]
  have hden1 : Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) *
      (Real.sqrt ((m : ℝ) - 1) + Real.sqrt (m : ℝ)) ≤ 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by
    have h1 : Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      calc Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ)
          ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := by gcongr
        _ = (m : ℝ) := Real.mul_self_sqrt hm0.le
    have h2 : Real.sqrt ((m : ℝ) - 1) + Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by linarith
    nlinarith [mul_pos hs0 hs1]
  have hstep1 : 8 * (1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ))) ≤
      8 * (1 / (Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) *
        (Real.sqrt ((m : ℝ) - 1) + Real.sqrt (m : ℝ)))) := by
    gcongr
  have hstep2 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      4 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
    have hm_half : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hden_pos : 0 < (m : ℝ) * ((m : ℝ) - 1) := by positivity
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hmul_sq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm0.le
    have h1 : Real.log (m : ℝ) * Real.sqrt (m : ℝ) ≤ 2 * (m : ℝ) := by nlinarith
    have h2 : (m : ℝ) * Real.log (m : ℝ) * Real.sqrt (m : ℝ) ≤ 2 * (m : ℝ) * (m : ℝ) := by
      nlinarith
    nlinarith
  have hstep3 : 4 / ((m : ℝ) * Real.sqrt (m : ℝ)) =
      8 * (1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ))) := by
    field_simp
    ring
  linarith

/-- The convergent prime-power tail sum `∑_{p ≤ n} log p / (p * (p - 1))` is at most `8`. -/
lemma sum_primesLE_log_div_mul_pred_le (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : Nat.primesLE n ⊆ Finset.Icc 2 n := by
    intro p hp
    simp only [Nat.primesLE, Nat.mem_primesBelow, Nat.lt_succ_iff] at hp
    exact Finset.mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩
  calc ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro m hm _
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
        exact div_nonneg hlog0 (by nlinarith)
    _ ≤ ∑ m ∈ Finset.Icc 2 n,
          8 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        exact log_div_mul_pred_le (Finset.mem_Icc.mp hm).1
    _ ≤ 8 := by
        rw [← Finset.mul_sum]
        have htel : ∀ k : ℕ,
            ∑ m ∈ Finset.Icc 2 k,
              (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) ≤ 1 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            cases k with
            | zero => simp
            | succ k =>
              have hmem : k + 2 ∉ Finset.Icc 2 (k + 1) := by simp
              have hIcc : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hval : ∀ j : ℕ,
                  ∑ m ∈ Finset.Icc 2 (j + 1),
                    (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) =
                  1 - 1 / Real.sqrt ((j + 1 : ℕ) : ℝ) := by
                intro j
                induction j with
                | zero => simp
                | succ j ihj =>
                  have hI : Finset.Icc 2 (j + 2) = insert (j + 2) (Finset.Icc 2 (j + 1)) := by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hI, Finset.sum_insert (by simp), ihj]
                  have hcast : ((j + 2 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
                  rw [hcast]
                  ring
              rw [hval (k + 1)]
              have : 0 ≤ 1 / Real.sqrt ((k + 2 : ℕ) : ℝ) := by positivity
              linarith
        have := htel n
        linarith

/-- Mertens' first theorem (integer form):
`|∑_{p ≤ n} (log p) / p - log n| ≤ 10` for all `n ≥ 1`. -/
lemma mertens_first_nat {n : ℕ} (hn : 1 ≤ n) :
    |∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) - Real.log (n : ℝ)| ≤ 10 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Express log(n!) via prime factorization and Legendre's formula
  have hfac_eq : Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((padicValNat p n.factorial : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have hprod := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
    have hcast : (n.factorial : ℝ) =
        ∏ p ∈ n.factorial.primeFactors, ((p : ℝ) ^ (n.factorial.factorization p)) := by
      have h1 : (n.factorial : ℝ) =
          ((∏ p ∈ n.factorial.primeFactors, p ^ (n.factorial.factorization p) : ℕ) : ℝ) := by
        exact_mod_cast hprod.symm
      simpa [Nat.cast_prod, Nat.cast_pow] using h1
    rw [hcast, Real.log_prod]
    · simp_rw [Real.log_pow]
      have hsub : n.factorial.primeFactors ⊆ Nat.primesLE n := by
        intro p hp
        rw [Nat.mem_primeFactors] at hp
        simp only [Nat.primesLE, Nat.mem_primesBelow, Nat.lt_succ_iff]
        exact ⟨hp.1.dvd_factorial.mp hp.2.1, hp.1⟩
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hp).2
        rw [Nat.factorization_def _ hp_prime]
      · intro p hp hnot
        have hzero : n.factorial.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
        simp [hzero]
    · intro p hp
      have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
  -- Bound each p-adic valuation between n/p and n/p + n/(p*(p-1))
  have hval_bounds : ∀ p ∈ Nat.primesLE n,
      ((n / p : ℕ) : ℝ) ≤ (padicValNat p n.factorial : ℝ) ∧
        (padicValNat p n.factorial : ℝ) ≤
          ((n / p : ℕ) : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hp).2
    have : Fact p.Prime := ⟨hp_prime⟩
    have hleg := padicValNat_factorial (p := p) (n := n) (b := Nat.log p n + 1) (Nat.lt_succ_self _)
    rw [hleg]
    have hsplit : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i =
        n / p + ∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), n / p ^ i := by
      cases hlog : Nat.log p n with
      | zero =>
        have hlt : n < p := by
          by_contra hge
          push Not at hge
          have h1 : 1 ≤ Nat.log p n := by
            rw [Nat.le_log_iff_pow_le hp_prime.one_lt (by omega)]
            simpa using hge
          omega
        simp [Nat.div_eq_of_lt hlt]
      | succ k =>
        have hI : Finset.Ico 1 (k + 2) = insert 1 (Finset.Ico 2 (k + 2)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), pow_one]
    rw [hsplit, Nat.cast_add]
    constructor
    · linarith [Nat.cast_nonneg (α := ℝ) (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), n / p ^ i)]
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have htail : ((∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), n / p ^ i : ℕ) : ℝ) ≤
          (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [Nat.cast_sum]
        calc ∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)
            ≤ ∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), (n : ℝ) * (1 / (p : ℝ)) ^ i := by
              apply Finset.sum_le_sum; intro i _
              rw [one_div, inv_pow, ← div_eq_mul_inv]
              exact_mod_cast Nat.cast_div_le (m := n) (n := p ^ i)
          _ ≤ (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
              rw [← Finset.mul_sum]
              have hgeom : ∀ m : ℕ,
                  ∑ i ∈ Finset.Ico 2 (m + 2), (1 / (p : ℝ)) ^ i ≤
                    1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                intro m
                have hr : (1 / (p : ℝ)) < 1 := by
                  rw [div_lt_one (by linarith)]; linarith
                have hshift : ∑ i ∈ Finset.Ico 2 (m + 2), (1 / (p : ℝ)) ^ i =
                    (1 / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range m, (1 / (p : ℝ)) ^ j := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_bij (fun i _ => i - 2)
                  · intro i hi
                    simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range]; omega
                  · intro i₁ hi₁ i₂ hi₂ h
                    simp only [Finset.mem_Ico] at hi₁ hi₂; omega
                  · intro j hj
                    refine ⟨j + 2, ?_, by omega⟩
                    simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
                  · intro i hi
                    simp only [Finset.mem_Ico] at hi
                    rw [← pow_add, show 2 + (i - 2) = i by omega]
                rw [hshift, geom_sum_eq hr.ne]
                have hp_ne : (p : ℝ) ≠ 0 := by linarith
                have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
                have hpos_den : 0 < ((p : ℝ) - 1) / (p : ℝ) := div_pos hp1_pos (by linarith)
                have hden : (1 / (p : ℝ)) - 1 = -(((p : ℝ) - 1) / (p : ℝ)) := by
                  field_simp [hp_ne]; ring
                have hrew : ((1 / (p : ℝ)) ^ m - 1) / ((1 / (p : ℝ)) - 1) =
                    (1 - (1 / (p : ℝ)) ^ m) / (((p : ℝ) - 1) / (p : ℝ)) := by
                  rw [hden, div_neg, ← neg_div]
                  congr 1; ring
                rw [hrew]
                have hpow_nn : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ m := by positivity
                calc (1 / (p : ℝ)) ^ 2 * ((1 - (1 / (p : ℝ)) ^ m) / (((p : ℝ) - 1) / (p : ℝ)))
                    ≤ (1 / (p : ℝ)) ^ 2 * (1 / (((p : ℝ) - 1) / (p : ℝ))) := by
                      gcongr; linarith
                  _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                      field_simp [hp_ne, hp1_pos.ne']
              rcases le_or_gt (Nat.log p n + 1) 2 with hle | hgt
              · have : Finset.Ico 2 (Nat.log p n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
                rw [this, Finset.sum_empty, mul_zero]
                exact div_nonneg hn_pos.le (by nlinarith)
              · have hge : Nat.log p n + 1 = (Nat.log p n - 1) + 2 := by omega
                rw [hge]
                have := hgeom (Nat.log p n - 1)
                calc (n : ℝ) * ∑ i ∈ Finset.Ico 2 ((Nat.log p n - 1) + 2), (1 / (p : ℝ)) ^ i
                    ≤ (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by gcongr
                  _ = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
      linarith
  -- Compare ∑ (n / p) * log p with n * ∑ (log p / p)
  have hfloor_diff :
      (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) -
        Chebyshev.theta (n : ℝ) ≤
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) ∧
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum]
    constructor
    · rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro p hp
      have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      have hdiv : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
        have hlt : n < (n / p + 1) * p := by
          have := Nat.mod_lt n hp_prime.pos
          have := Nat.div_add_mod n p
          nlinarith
        have hlt' : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
        linarith
      nlinarith [show (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
        ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) by ring]
    · apply Finset.sum_le_sum; intro p hp
      have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hp).2
      have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      have hle : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
      nlinarith [show (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) =
        ((n : ℝ) / (p : ℝ)) * Real.log (p : ℝ) by ring]
  -- Combine everything
  have hlog_fac := log_factorial_bounds hn
  have htheta : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
    Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 := Real.add_one_le_exp (1 : ℝ)
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq ⊢
      linarith
    have := Real.log_le_log (by norm_num) h4
    rwa [Real.log_exp] at this
  have htail_sum := sum_primesLE_log_div_mul_pred_le n
  -- Lower bound on ∑ (log p / p)
  have hsum_upper : Real.log (n.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) + 8 * (n : ℝ) := by
    rw [hfac_eq]
    calc ∑ p ∈ Nat.primesLE n, ((padicValNat p n.factorial : ℕ) : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ Nat.primesLE n,
            (((n / p : ℕ) : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) := by
          apply Finset.sum_le_sum; intro p hp
          have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hp).2
          have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
          exact mul_le_mul_of_nonneg_right (hval_bounds p hp).2 hlog0
      _ = ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) +
            (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) + 8 * (n : ℝ) := by
          nlinarith
  have hsum_lower :
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    rw [hfac_eq]
    apply Finset.sum_le_sum; intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hp).2
    have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    exact mul_le_mul_of_nonneg_right (hval_bounds p hp).1 hlog0
  -- Deduce |S - log n| ≤ 10
  rw [abs_le]
  constructor
  · have h1 : (n : ℝ) * Real.log (n : ℝ) - 9 * (n : ℝ) ≤
        (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) := by
      linarith [hlog_fac.1, hsum_upper, hfloor_diff.2]
    nlinarith
  · have h2 : (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) ≤
        (n : ℝ) * Real.log (n : ℝ) + 2 * (n : ℝ) := by
      nlinarith [hlog_fac.2, hsum_lower, hfloor_diff.1, htheta, hlog4]
    nlinarith

/-- Mertens' first theorem (real form):
`|∑_{p ≤ x} (log p) / p - log x| ≤ 11` for all `x ≥ 1`. -/
lemma mertens_first {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ) - Real.log x| ≤ 11 := by
  have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_cast)
  have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by positivity
  have hnat := mertens_first_nat hfl
  have hlog_diff : 0 ≤ Real.log x - Real.log (⌊x⌋₊ : ℝ) ∧
      Real.log x - Real.log (⌊x⌋₊ : ℝ) ≤ 1 := by
    constructor
    · linarith [Real.log_le_log hfl_pos (Nat.floor_le (by linarith))]
    · rw [← Real.log_div (by linarith) hfl_pos.ne']
      have hdiv : x / (⌊x⌋₊ : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hfl_pos]
        have hlt := Nat.lt_floor_add_one x
        have h1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfl
        linarith
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have := Real.log_le_log (by positivity) (hdiv.trans h2e)
      rwa [Real.log_exp] at this
  rw [abs_le] at hnat ⊢
  constructor <;> linarith

/-- Mertens' second theorem in difference form: for `2 ≤ a ≤ b`,
`|∑_{a < p ≤ b} 1 / p - log (log b / log a)| ≤ 33 / log a`. -/
lemma mertens_second_diff {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p => ⌊a⌋₊ < p), (1 : ℝ) / (p : ℝ) -
      Real.log (Real.log b / Real.log a)| ≤ 33 / Real.log a := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hloga_pos : 0 < Real.log a := Real.log_pos (by linarith)
  have hlogb_pos : 0 < Real.log b := Real.log_pos (by linarith)
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  let f : ℝ → ℝ := fun t => (Real.log t)⁻¹
  have hS_eq : ∀ t : ℝ, 1 ≤ t →
      ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
        ∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log (p : ℝ) / (p : ℝ) := by
    intro t _
    simp only [c, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and,
      Nat.primesLE, Nat.mem_primesBelow, Nat.lt_succ_iff]
  have hf_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt f (-(1 / (t * (Real.log t) ^ 2))) t := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hlt0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 : HasDerivAt (fun x : ℝ => (Real.log x)⁻¹) (-(t⁻¹) / (Real.log t) ^ 2) t :=
      (Real.hasDerivAt_log ht0).inv hlt0
    have hval : -(t⁻¹) / (Real.log t) ^ 2 = -(1 / (t * (Real.log t) ^ 2)) := by
      field_simp [ht0, hlt0]
    rwa [hval] at h1
  have hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t := fun t ht =>
    (hf_deriv t ht).differentiableAt
  have hderiv_eq : Set.EqOn (fun t : ℝ => -(1 / (t * (Real.log t) ^ 2))) (deriv f) (Set.Icc a b) :=
    fun t ht => (hf_deriv t ht).deriv.symm
  have hpos_cont : ContinuousOn (fun t : ℝ => 1 / (t * (Real.log t) ^ 2)) (Set.Icc a b) := by
    refine continuousOn_const.div ?_ ?_
    · exact continuousOn_id.mul ((Real.continuousOn_log.mono (fun t ht => by
        have : 2 ≤ t := le_trans ha ht.1; exact ne_of_gt (by linarith))).pow 2)
    · intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      exact mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos ht1).ne')
  have hf_cont : ContinuousOn (fun t : ℝ => -(1 / (t * (Real.log t) ^ 2))) (Set.Icc a b) :=
    hpos_cont.neg
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc a b) :=
    (hf_cont.integrableOn_Icc).congr_fun hderiv_eq measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c ha_pos.le hab hf_diff hf_int
  have hlhs : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (k : ℝ) * c k =
      ∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p => ⌊a⌋₊ < p), (1 : ℝ) / (p : ℝ) := by
    simp only [c, mul_ite, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ ?_
    · ext k
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.primesLE, Nat.mem_primesBelow,
        Nat.lt_succ_iff]
      tauto
    · intro k hk
      have hk_prime : k.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hk).1).2
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk_prime.one_lt
      have hlk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos hk1).ne'
      simp only [f]
      field_simp [hlk]
  rw [hlhs, hS_eq b (by linarith), hS_eq a (by linarith)] at habel
  rw [← intervalIntegral.integral_of_le hab] at habel
  have hmain_int : ∫ t in a..b, (1 / (t * Real.log t)) =
      Real.log (Real.log b / Real.log a) := by
    have hderiv_ll : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x => Real.log (Real.log x)) (1 / (t * Real.log t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht1 : 1 < t := by linarith [ht.1]
      have ht0 : t ≠ 0 := by linarith
      have hlt0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      have h1 := Real.hasDerivAt_log ht0
      have h2 := Real.hasDerivAt_log hlt0
      have hc := h2.comp t h1
      have hval : (Real.log t)⁻¹ * t⁻¹ = 1 / (t * Real.log t) := by
        field_simp [ht0, hlt0]
      rwa [hval] at hc
    have hint_ll : IntervalIntegrable (fun t => 1 / (t * Real.log t)) MeasureTheory.volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      refine (continuousOn_const.div ?_ ?_).integrableOn_Icc
      · exact continuousOn_id.mul (Real.continuousOn_log.mono (fun t ht => by
          have : 2 ≤ t := le_trans ha ht.1; exact ne_of_gt (by linarith)))
      · intro t ht
        have ht1 : 1 < t := by linarith [ht.1]
        exact mul_ne_zero (by linarith) (Real.log_pos ht1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ll hint_ll,
      Real.log_div hlogb_pos.ne' hloga_pos.ne']
  have herr_int : ∫ t in a..b, (1 / (t * (Real.log t) ^ 2)) =
      1 / Real.log a - 1 / Real.log b := by
    have hderiv_inv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (-f) (1 / (t * (Real.log t) ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have hneg := (hf_deriv t ht).neg
      simpa only [neg_neg] using hneg
    have hint_inv : IntervalIntegrable (fun t => 1 / (t * (Real.log t) ^ 2))
        MeasureTheory.volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact hpos_cont.integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv hint_inv]
    simp only [Pi.neg_apply, f, one_div]
    ring
  have hint_S : IntervalIntegrable (fun t => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
      MeasureTheory.volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact integrableOn_mul_sum_Icc c ha_pos.le hf_int
  have hint_log : IntervalIntegrable (fun t => -(1 / (t * Real.log t)))
      MeasureTheory.volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine (continuousOn_const.div ?_ ?_).neg.integrableOn_Icc
    · exact continuousOn_id.mul (Real.continuousOn_log.mono (fun t ht => by
        have : 2 ≤ t := le_trans ha ht.1; exact ne_of_gt (by linarith)))
    · intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      exact mul_ne_zero (by linarith) (Real.log_pos ht1).ne'
  have hint_err : IntervalIntegrable (fun t => 11 * (1 / (t * (Real.log t) ^ 2)))
      MeasureTheory.volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hpos_cont.integrableOn_Icc.const_mul 11
  have hint_bound :
      |-(∫ t in a..b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
        Real.log (Real.log b / Real.log a)| ≤ 11 / Real.log a := by
    rw [← hmain_int]
    have heq : -(∫ t in a..b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
        ∫ t in a..b, 1 / (t * Real.log t) =
        -(∫ t in a..b, (deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k -
          (-(1 / (t * Real.log t))))) := by
      rw [intervalIntegral.integral_sub hint_S hint_log, intervalIntegral.integral_neg]
      ring
    rw [heq, abs_neg]
    have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume) hab
      (f := fun t => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k - (-(1 / (t * Real.log t))))
    calc |∫ t in a..b, (deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k - (-(1 / (t * Real.log t))))|
        ≤ ∫ t in a..b, |deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k - (-(1 / (t * Real.log t)))| :=
          hnorm
      _ ≤ ∫ t in a..b, 11 * (1 / (t * (Real.log t) ^ 2)) := by
          apply intervalIntegral.integral_mono_on hab
          · exact (hint_S.sub hint_log).abs
          · exact hint_err
          · intro t ht
            have ht1 : 1 ≤ t := by linarith [ht.1]
            have ht_pos : 0 < t := by linarith
            have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
            rw [← hderiv_eq ht, hS_eq t ht1]
            have hrewrite : -(1 / (t * (Real.log t) ^ 2)) *
                  (∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log (p : ℝ) / (p : ℝ)) -
                  (-(1 / (t * Real.log t))) =
                -(1 / (t * (Real.log t) ^ 2)) *
                  (∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log (p : ℝ) / (p : ℝ) - Real.log t) := by
              field_simp [ht_pos.ne', hlt_pos.ne']; ring
            rw [hrewrite, abs_mul, abs_neg, abs_of_pos (by positivity)]
            have hm := mertens_first ht1
            nlinarith [show (0 : ℝ) < 1 / (t * (Real.log t) ^ 2) by positivity]
      _ = 11 * (1 / Real.log a - 1 / Real.log b) := by
          rw [intervalIntegral.integral_const_mul, herr_int]
      _ ≤ 11 / Real.log a := by
          have : 0 < 1 / Real.log b := by positivity
          linarith [show 11 * (1 / Real.log a) = 11 / Real.log a by ring]
  have hba : |f b * (∑ p ∈ Nat.primesLE ⌊b⌋₊, Real.log (p : ℝ) / (p : ℝ)) -
      f a * (∑ p ∈ Nat.primesLE ⌊a⌋₊, Real.log (p : ℝ) / (p : ℝ))| ≤ 22 / Real.log a := by
    have hmb := mertens_first (show 1 ≤ b by linarith)
    have hma := mertens_first (show 1 ≤ a by linarith)
    have hle_log : Real.log a ≤ Real.log b := Real.log_le_log ha_pos hab
    have hsplit : f b * (∑ p ∈ Nat.primesLE ⌊b⌋₊, Real.log (p : ℝ) / (p : ℝ)) -
        f a * (∑ p ∈ Nat.primesLE ⌊a⌋₊, Real.log (p : ℝ) / (p : ℝ)) =
        (Real.log b)⁻¹ * (∑ p ∈ Nat.primesLE ⌊b⌋₊, Real.log (p : ℝ) / (p : ℝ) - Real.log b) -
        (Real.log a)⁻¹ * (∑ p ∈ Nat.primesLE ⌊a⌋₊, Real.log (p : ℝ) / (p : ℝ) - Real.log a) := by
      simp only [f]
      field_simp [hlogb_pos.ne', hloga_pos.ne']
      ring
    rw [hsplit]
    calc |(Real.log b)⁻¹ * (∑ p ∈ Nat.primesLE ⌊b⌋₊, Real.log (p : ℝ) / (p : ℝ) - Real.log b) -
          (Real.log a)⁻¹ * (∑ p ∈ Nat.primesLE ⌊a⌋₊, Real.log (p : ℝ) / (p : ℝ) - Real.log a)|
        ≤ |(Real.log b)⁻¹ * (∑ p ∈ Nat.primesLE ⌊b⌋₊, Real.log (p : ℝ) / (p : ℝ) - Real.log b)| +
          |(Real.log a)⁻¹ * (∑ p ∈ Nat.primesLE ⌊a⌋₊, Real.log (p : ℝ) / (p : ℝ) - Real.log a)| :=
          abs_sub _ _
      _ ≤ (Real.log b)⁻¹ * 11 + (Real.log a)⁻¹ * 11 := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hlogb_pos),
            abs_of_pos (inv_pos.mpr hloga_pos)]
          gcongr
      _ ≤ (Real.log a)⁻¹ * 11 + (Real.log a)⁻¹ * 11 := by
          gcongr
      _ = 22 / Real.log a := by rw [div_eq_mul_inv]; ring
  rw [habel]
  set A := f b * (∑ p ∈ Nat.primesLE ⌊b⌋₊, Real.log (p : ℝ) / (p : ℝ)) -
    f a * (∑ p ∈ Nat.primesLE ⌊a⌋₊, Real.log (p : ℝ) / (p : ℝ))
  set B := ∫ t in a..b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
  have htri : |A - B - Real.log (Real.log b / Real.log a)| ≤
      |A| + |-B - Real.log (Real.log b / Real.log a)| := by
    have : A - B - Real.log (Real.log b / Real.log a) =
        A + (-B - Real.log (Real.log b / Real.log a)) := by ring
    rw [this]
    exact abs_add_le _ _
  have hsum33 : 22 / Real.log a + 11 / Real.log a = 33 / Real.log a := by ring
  linarith [htri, hba, hint_bound, hsum33]

/-- Upper bound on `∑_{p ≤ x} (log p)^2 / p`. -/
lemma sum_primesLE_log_sq_div_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤
      Real.log x * (Real.log x + 11) := by
  have h1 := (abs_le.mp (mertens_first hx)).2
  calc ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (p : ℝ)) ^ 2 / (p : ℝ)
      ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log x * (Real.log (p : ℝ) / (p : ℝ)) := by
        apply Finset.sum_le_sum; intro p hp
        simp only [Nat.primesLE, Nat.mem_primesBelow, Nat.lt_succ_iff] at hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
        have hp_le : (p : ℝ) ≤ x := (Nat.cast_le.mpr hp.1).trans (Nat.floor_le (by linarith))
        have hlp_le : Real.log (p : ℝ) ≤ Real.log x := Real.log_le_log hp_pos hp_le
        have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
        rw [sq, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hlp_le (div_nonneg hlp_nn hp_pos.le)
    _ = Real.log x * ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ Real.log x * (Real.log x + 11) := by
        have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
        nlinarith

/-- Upper bound on `∑_{p ≤ x} p` using Chebyshev's bound on `π(x)`. -/
lemma sum_primesLE_self_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) ≤
      x * (Real.log 4 * x / Real.log (Real.sqrt x) + Real.sqrt x) := by
  have hpi := Chebyshev.pi_le_log4_mul_div (show (1 : ℝ) < x by linarith)
  have hcard : ((Nat.primesLE ⌊x⌋₊).card : ℝ) = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
  calc ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)
      ≤ ∑ _p ∈ Nat.primesLE ⌊x⌋₊, x := by
        apply Finset.sum_le_sum; intro p hp
        simp only [Nat.primesLE, Nat.mem_primesBelow, Nat.lt_succ_iff] at hp
        exact (Nat.cast_le.mpr hp.1).trans (Nat.floor_le (by linarith))
    _ = ((Nat.primesLE ⌊x⌋₊).card : ℝ) * x := by simp
    _ ≤ (Real.log 4 * x / Real.log (Real.sqrt x) + Real.sqrt x) * x := by
        rw [hcard]; exact mul_le_mul_of_nonneg_right hpi (by linarith)
    _ = x * (Real.log 4 * x / Real.log (Real.sqrt x) + Real.sqrt x) := mul_comm _ _

/-- Product bound `∏_{a < p ≤ b} p / (p - 1) ≤ (log b / log a) * exp (35 / log a)`
for `2 ≤ a ≤ b`. -/
lemma prod_Ioc_primes_div_pred_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∏ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p => ⌊a⌋₊ < p), ((p : ℝ) / ((p : ℝ) - 1)) ≤
      (Real.log b / Real.log a) * Real.exp (35 / Real.log a) := by
  have ha_pos : 0 < a := by linarith
  have hloga_pos : 0 < Real.log a := Real.log_pos (by linarith)
  have hlogb_pos : 0 < Real.log b := Real.log_pos (by linarith)
  set S := (Nat.primesLE ⌊b⌋₊).filter (fun p => ⌊a⌋₊ < p)
  have hterm : ∀ p ∈ S,
      Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hp_pos hp1_pos)
    have hrew : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp [show (p : ℝ) ≠ 0 by linarith, hp1_pos.ne']; ring
    linarith
  have htail : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 / Real.log a := by
    have hsub : S ⊆ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
      intro p hp
      simp only [S, Finset.mem_filter, Nat.primesLE, Nat.mem_primesBelow, Nat.lt_succ_iff] at hp
      exact Finset.mem_Ioc.mpr ⟨hp.2, hp.1.1⟩
    have htel : ∀ m n : ℕ, 2 ≤ m →
        ∑ k ∈ Finset.Ioc m n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / (m : ℝ) := by
      intro m n hm
      induction n with
      | zero =>
        rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
      | succ n ih =>
        by_cases hmn : n + 1 ≤ m
        · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
        · push Not at hmn
          have hI : Finset.Ioc m (n + 1) = insert (n + 1) (Finset.Ioc m n) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hval : ∀ j : ℕ, m ≤ j →
              ∑ k ∈ Finset.Ioc m j, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
                1 / (m : ℝ) - 1 / (j : ℝ) := by
            intro j hmj
            induction j with
            | zero => omega
            | succ j ihj =>
              by_cases hmj' : m ≤ j
              · have hI' : Finset.Ioc m (j + 1) = insert (j + 1) (Finset.Ioc m j) := by
                  ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
                rw [hI', Finset.sum_insert (by simp), ihj hmj']
                have hj1 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
                have hj2 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                have hcast : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
                rw [hcast]
                have hcast' : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
                rw [hcast']
                field_simp [hj1, show (j : ℝ) + 1 ≠ 0 by positivity]
                ring
              · have heq : j + 1 = m := by omega
                rw [heq, Finset.Ioc_self, Finset.sum_empty, sub_self]
          rw [hval (n + 1) (by omega)]
          have : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
          linarith
    have hfl2 : 2 ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast ha)
    calc ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro k hk _
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
            have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast (show 2 ≤ k by omega)
          exact div_nonneg zero_le_one (by nlinarith)
      _ ≤ 1 / (⌊a⌋₊ : ℝ) := htel ⌊a⌋₊ ⌊b⌋₊ hfl2
      _ ≤ 2 / Real.log a := by
          have ha_fl : a / 2 ≤ (⌊a⌋₊ : ℝ) := by
            have hlt := Nat.lt_floor_add_one a
            have h2 : (2 : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast hfl2
            linarith
          have hlog_le : Real.log a ≤ a := by linarith [Real.log_le_sub_one_of_pos ha_pos]
          rw [div_le_div_iff₀ (by positivity) hloga_pos]
          linarith
  have hm2 := (abs_le.mp (mertens_second_diff ha hab)).2
  have hlog_prod : Real.log (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) ≤
      Real.log (Real.log b / Real.log a) + 35 / Real.log a := by
    rw [Real.log_prod]
    · calc ∑ p ∈ S, Real.log ((p : ℝ) / ((p : ℝ) - 1))
          ≤ ∑ p ∈ S, (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
            Finset.sum_le_sum hterm
        _ = ∑ p ∈ S, (1 : ℝ) / (p : ℝ) + ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 1)) :=
            Finset.sum_add_distrib
        _ ≤ (Real.log (Real.log b / Real.log a) + 33 / Real.log a) + 2 / Real.log a := by
            linarith
        _ = Real.log (Real.log b / Real.log a) + 35 / Real.log a := by ring
    · intro p hp
      have hp_prime : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      exact (div_pos (by linarith) (by linarith)).ne'
  have hprod_pos : 0 < ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
    apply Finset.prod_pos; intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    exact div_pos (by linarith) (by linarith)
  have hexp := Real.exp_le_exp.mpr hlog_prod
  rw [Real.exp_log hprod_pos, Real.exp_add, Real.exp_log (div_pos hlogb_pos hloga_pos)] at hexp
  exact hexp

/-- Lower bound on `V(z) = ∏_{p ≤ z} (1 - 1 / p)` for `z ≥ 2`. -/
lemma prod_primesLE_one_sub_ge {z : ℝ} (hz : 2 ≤ z) :
    Real.exp (-100) / Real.log z ≤ ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) := by
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsplit : Nat.primesLE ⌊z⌋₊ =
      insert 2 ((Nat.primesLE ⌊z⌋₊).filter (fun p => ⌊(2 : ℝ)⌋₊ < p)) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_filter, Nat.primesLE, Nat.mem_primesBelow,
      Nat.lt_succ_iff, Nat.floor_ofNat]
    constructor
    · intro ⟨hple, hpr⟩
      have h2le : 2 ≤ p := hpr.two_le
      by_cases hp2 : p = 2
      · left; exact hp2
      · right; exact ⟨⟨hple, hpr⟩, by omega⟩
    · rintro (rfl | ⟨⟨hple, hpr⟩, _⟩)
      · exact ⟨Nat.le_floor (by exact_mod_cast hz), Nat.prime_two⟩
      · exact ⟨hple, hpr⟩
  have hnotmem : 2 ∉ (Nat.primesLE ⌊z⌋₊).filter (fun p => ⌊(2 : ℝ)⌋₊ < p) := by simp
  have hprod_inv :
      ∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => ⌊(2 : ℝ)⌋₊ < p), ((p : ℝ) / ((p : ℝ) - 1)) ≤
        (Real.log z / Real.log 2) * Real.exp (35 / Real.log 2) :=
    prod_Ioc_primes_div_pred_le le_rfl hz
  have hinv_eq :
      (∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => ⌊(2 : ℝ)⌋₊ < p), (1 - 1 / (p : ℝ)))⁻¹ =
        ∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => ⌊(2 : ℝ)⌋₊ < p), ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl; intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  have hpos_sub : 0 < ∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => ⌊(2 : ℝ)⌋₊ < p),
      (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_pos; intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hrec : ((Real.log z / Real.log 2) * Real.exp (35 / Real.log 2))⁻¹ ≤
      ∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => ⌊(2 : ℝ)⌋₊ < p), (1 - 1 / (p : ℝ)) := by
    rw [← inv_inv (∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (fun p => ⌊(2 : ℝ)⌋₊ < p), (1 - 1 / (p : ℝ))),
      hinv_eq]
    exact inv_anti₀ (by rw [← hinv_eq]; exact inv_pos.mpr hpos_sub) hprod_inv
  rw [hsplit, Finset.prod_insert hnotmem]
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 : (2 : ℝ) ≥ Real.exp (1 / 2) := by
      have hsq : Real.exp (1 / 2) ^ 2 ≤ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
        have := Real.exp_one_lt_d9
        linarith
      nlinarith [Real.exp_pos (1 / 2)]
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have h35 : 35 / Real.log 2 ≤ 70 := by
    rw [div_le_iff₀ hlog2_pos]; linarith
  have hexp_bound : 2 * (1 / Real.log 2) * Real.exp (35 / Real.log 2) ≤ Real.exp 100 := by
    have h1 : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2_pos]; linarith
    have h2 : Real.exp (35 / Real.log 2) ≤ Real.exp 70 := Real.exp_le_exp.mpr h35
    have h3 : (4 : ℝ) ≤ Real.exp 30 := by
      have := Real.add_one_le_exp (30 : ℝ)
      linarith
    calc 2 * (1 / Real.log 2) * Real.exp (35 / Real.log 2)
        ≤ 4 * Real.exp 70 := by nlinarith [Real.exp_pos (35 / Real.log 2)]
      _ ≤ Real.exp 30 * Real.exp 70 := by nlinarith [Real.exp_pos 70]
      _ = Real.exp 100 := by rw [← Real.exp_add]; norm_num
  have hmain : Real.exp (-100) / Real.log z ≤
      (1 / 2) * ((Real.log z / Real.log 2) * Real.exp (35 / Real.log 2))⁻¹ := by
    rw [Real.exp_neg]
    have hden_pos : 0 < (Real.log z / Real.log 2) * Real.exp (35 / Real.log 2) := by positivity
    rw [div_eq_mul_inv, mul_inv, inv_div]
    have hrew : (1 / 2 : ℝ) * (Real.log 2 / Real.log z * (Real.exp (35 / Real.log 2))⁻¹) =
        (2 * (1 / Real.log 2) * Real.exp (35 / Real.log 2))⁻¹ * (Real.log z)⁻¹ := by
      field_simp [hlogz_pos.ne', hlog2_pos.ne', (Real.exp_pos _).ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (by positivity) hexp_bound) (inv_nonneg.mpr hlogz_pos.le)
  have hhalf : (1 : ℝ) - 1 / (2 : ℕ) = 1 / 2 := by norm_num
  rw [hhalf]
  nlinarith

/-- Primorial square upper bound: `(∏_{p ≤ y} p)^2 ≤ exp (4 * y)` for `y ≥ 0`. -/
lemma primorial_sq_le_exp {y : ℝ} (hy : 0 ≤ y) :
    ((primorial ⌊y⌋₊ : ℕ) : ℝ) ^ 2 ≤ Real.exp (4 * y) := by
  have hpos : (0 : ℝ) < (primorial ⌊y⌋₊ : ℝ) := by exact_mod_cast primorial_pos ⌊y⌋₊
  have htheta := Chebyshev.theta_le_log4_mul_x hy
  rw [Chebyshev.theta_eq_log_primorial] at htheta
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 := Real.add_one_le_exp (1 : ℝ)
      have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq ⊢; linarith
    have := Real.log_le_log (by norm_num) h4
    rwa [Real.log_exp] at this
  have hlog_sq : Real.log (((primorial ⌊y⌋₊ : ℕ) : ℝ) ^ 2) ≤ 4 * y := by
    rw [Real.log_pow]
    push_cast
    nlinarith
  have hexp := Real.exp_le_exp.mpr hlog_sq
  rwa [Real.exp_log (pow_pos hpos 2)] at hexp

/- ### Part 1: Fourier analysis and avoiding large primes (Section 2) -/

noncomputable section

/-- Indicator `A_p(n)` of the forbidden residue class `n mod p^2 < p` on `ℤ`. -/
def Ap (p : ℕ) (n : ℤ) : ℝ :=
  if n % ((p : ℤ) ^ 2) < (p : ℤ) then 1 else 0

/-- Additive character `e(t) = exp (2 π i t)`. -/
def eC (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

/-- Distance to the nearest integer `‖t‖_{ℝ/ℤ} = |t - round t|`. -/
def distToInt (t : ℝ) : ℝ :=
  |t - (round t : ℝ)|

lemma distToInt_nonneg (t : ℝ) : 0 ≤ distToInt t := abs_nonneg _

lemma distToInt_le_abs_sub_int (t : ℝ) (k : ℤ) : distToInt t ≤ |t - (k : ℝ)| := by
  simp only [distToInt]
  by_cases h : k = round t
  · rw [h]
  · have h1 : (1 : ℝ) ≤ |(round t : ℝ) - (k : ℝ)| := by
      have hne : round t - k ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have habs : (1 : ℤ) ≤ |round t - k| := Int.one_le_abs hne
      have : ((1 : ℤ) : ℝ) ≤ (|round t - k| : ℝ) := by exact_mod_cast habs
      simpa [Int.cast_abs] using this
    have h2 : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
    have htri : |(round t : ℝ) - (k : ℝ)| ≤ |t - (round t : ℝ)| + |t - (k : ℝ)| := by
      have heq : (round t : ℝ) - (k : ℝ) = (-(t - (round t : ℝ))) + (t - (k : ℝ)) := by ring
      rw [heq]
      calc |-(t - (round t : ℝ)) + (t - (k : ℝ))|
          ≤ |-(t - (round t : ℝ))| + |t - (k : ℝ)| := abs_add_le _ _
        _ = |t - (round t : ℝ)| + |t - (k : ℝ)| := by rw [abs_neg]
    linarith

lemma distToInt_neg (t : ℝ) : distToInt (-t) = distToInt t := by
  apply le_antisymm
  · calc distToInt (-t) ≤ |-t - (-(round t) : ℤ)| := distToInt_le_abs_sub_int (-t) (-round t)
      _ = |t - (round t : ℝ)| := by push_cast; rw [← abs_neg]; congr 1; ring
  · calc distToInt t ≤ |t - (-(round (-t)) : ℤ)| := distToInt_le_abs_sub_int t (-round (-t))
      _ = |-t - (round (-t) : ℝ)| := by push_cast; rw [← abs_neg]; congr 1; ring

lemma eC_add (s t : ℝ) : eC (s + t) = eC s * eC t := by
  simp only [eC, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma eC_neg (t : ℝ) : eC (-t) = starRingEnd ℂ (eC t) := by
  simp only [eC, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  simp only [eC]
  have : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(k : ℝ) = ↑k * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma eC_nat_mul (k : ℕ) (t : ℝ) : eC ((k : ℝ) * t) = (eC t) ^ k := by
  induction k with
  | zero => simpa using eC_int 0
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, eC_add, ih, pow_succ]

lemma norm_eC (t : ℝ) : ‖eC t‖ = 1 := by
  simp only [eC]
  have : (2 : ℂ) * ↑Real.pi * Complex.I * ↑t = ↑(2 * Real.pi * t) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- Lower bound `4 * distToInt t ≤ ‖eC t - 1‖`. -/
lemma four_mul_distToInt_le_norm_eC_sub_one (t : ℝ) :
    4 * distToInt t ≤ ‖eC t - 1‖ := by
  set u := t - (round t : ℝ)
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round t
  have heq : eC t = eC u := by
    have ht : t = u + (round t : ℝ) := by ring
    rw [ht, eC_add, eC_int, mul_one]
  rw [heq]
  have hnorm : ‖eC u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
    have hfac : eC u - 1 = eC (u / 2) * (eC (u / 2) - eC (-(u / 2))) := by
      rw [mul_sub, ← eC_add, ← eC_add]
      have h1 : u / 2 + u / 2 = u := by ring
      have h2 : u / 2 + -(u / 2) = 0 := by ring
      rw [h1, h2]
      have h0 : eC 0 = 1 := by simpa using eC_int 0
      rw [h0]
    have hsin : eC (u / 2) - eC (-(u / 2)) = 2 * Complex.I * ↑(Real.sin (Real.pi * u)) := by
      simp only [eC]
      have h1 : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(u / 2) = ↑(Real.pi * u) * Complex.I := by
        push_cast; ring
      have h2 : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-(u / 2)) = -(↑(Real.pi * u) * Complex.I) := by
        push_cast; ring
      rw [h1, h2, Complex.ofReal_sin, Complex.sin]
      have hI : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
      field_simp [hI]
      rw [Complex.I_sq]
      ring
    rw [hfac, norm_mul, norm_eC, one_mul, hsin, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs_sin : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith)
        (by nlinarith [abs_of_nonneg hu0]))]
    · have hneg_eq : Real.sin (Real.pi * (-u)) = -Real.sin (Real.pi * u) := by
        rw [mul_neg, Real.sin_neg]
      have hnn : 0 ≤ Real.sin (Real.pi * (-u)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith [abs_of_nonpos hu0])
      rw [abs_of_nonpos hu0, ← abs_neg, ← hneg_eq, abs_of_nonneg hnn]
  rw [habs_sin]
  have hj := Real.mul_le_sin (x := Real.pi * |u|) (by positivity) (by nlinarith)
  have hval : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp [hpi.ne']
  rw [hval] at hj
  simp only [distToInt, u]
  linarith

/-- Geometric series bound for exponential sums `∑_{k < m} e(k t)`. -/
lemma norm_sum_eC_range_le {m : ℕ} (_hm : 1 ≤ m) (t : ℝ) :
    ‖∑ k ∈ Finset.range m, eC ((k : ℝ) * t)‖ ≤ (m : ℝ) ∧
      (0 < distToInt t → ‖∑ k ∈ Finset.range m, eC ((k : ℝ) * t)‖ ≤ 1 / (2 * distToInt t)) := by
  constructor
  · calc ‖∑ k ∈ Finset.range m, eC ((k : ℝ) * t)‖
        ≤ ∑ k ∈ Finset.range m, ‖eC ((k : ℝ) * t)‖ := norm_sum_le _ _
      _ = (m : ℝ) := by simp [norm_eC]
  · intro hpos
    simp_rw [eC_nat_mul]
    have h4 := four_mul_distToInt_le_norm_eC_sub_one t
    have hne : eC t ≠ 1 := by
      intro heq
      rw [heq, sub_self, norm_zero] at h4
      linarith
    rw [geom_sum_eq hne, norm_div]
    have hnum : ‖(eC t) ^ m - 1‖ ≤ 2 := by
      calc ‖(eC t) ^ m - 1‖ ≤ ‖(eC t) ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, norm_eC, one_pow, norm_one]; norm_num
    calc ‖(eC t) ^ m - 1‖ / ‖eC t - 1‖
        ≤ 2 / (4 * distToInt t) := by
          gcongr
      _ = 1 / (2 * distToInt t) := by ring

/-- Unified bound `‖∑_{k < m} e(k t)‖ ≤ 2 m / (1 + 2 m * distToInt t)`. -/
lemma norm_sum_eC_range_unified {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ‖∑ k ∈ Finset.range m, eC ((k : ℝ) * t)‖ ≤ 2 * (m : ℝ) / (1 + 2 * (m : ℝ) * distToInt t) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hd0 : 0 ≤ distToInt t := distToInt_nonneg t
  have hden : 0 < 1 + 2 * (m : ℝ) * distToInt t := by positivity
  have ⟨h1, h2⟩ := norm_sum_eC_range_le hm t
  rcases le_or_gt (2 * (m : ℝ) * distToInt t) 1 with hle | hgt
  · rw [le_div_iff₀ hden]; nlinarith
  · have hdpos : 0 < distToInt t := by nlinarith
    have hb := h2 hdpos
    calc ‖∑ k ∈ Finset.range m, eC ((k : ℝ) * t)‖
        ≤ 1 / (2 * distToInt t) := hb
      _ ≤ 2 * (m : ℝ) / (1 + 2 * (m : ℝ) * distToInt t) := by
          rw [div_le_div_iff₀ (by positivity) hden]; nlinarith

/-- Discrete Fourier expansion of `A_p(n)` modulo `p^2`. -/
def ApHat (p k : ℕ) : ℂ :=
  ((1 : ℂ) / ((p : ℂ) ^ 2)) * ∑ r ∈ Finset.range p, eC (-((k * r : ℕ) : ℝ) / ((p : ℝ) ^ 2))

lemma ApHat_zero {p : ℕ} (hp : 1 ≤ p) : ApHat p 0 = (1 : ℂ) / (p : ℂ) := by
  simp only [ApHat, zero_mul, Nat.cast_zero, neg_zero, zero_div]
  have h0 : eC 0 = 1 := by simpa using eC_int 0
  simp only [h0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  field_simp [hp0]

lemma norm_ApHat_le {p : ℕ} (hp : 1 ≤ p) (k : ℕ) : ‖ApHat p k‖ ≤ 1 / (p : ℝ) := by
  simp only [ApHat, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ r ∈ Finset.range p, eC (-((k * r : ℕ) : ℝ) / ((p : ℝ) ^ 2))‖ ≤ (p : ℝ) := by
    calc _ ≤ ∑ r ∈ Finset.range p, ‖eC (-((k * r : ℕ) : ℝ) / ((p : ℝ) ^ 2))‖ := norm_sum_le _ _
      _ = (p : ℝ) := by simp [norm_eC]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  calc 1 / (p : ℝ) ^ 2 * ‖∑ r ∈ Finset.range p, eC (-((k * r : ℕ) : ℝ) / ((p : ℝ) ^ 2))‖
      ≤ 1 / (p : ℝ) ^ 2 * (p : ℝ) := by gcongr
    _ = 1 / (p : ℝ) := by field_simp [hp_pos.ne']

/-- Fourier identity: `(Ap p n : ℂ) = ∑ k ∈ range (p^2), ApHat p k * eC (k * n / p^2)`. -/
lemma Ap_fourier {p : ℕ} (hp : 2 ≤ p) (n : ℤ) :
    (Ap p n : ℂ) =
      ∑ k ∈ Finset.range (p ^ 2), ApHat p k * eC ((k : ℝ) * (n : ℝ) / ((p : ℝ) ^ 2)) := by
  have hp2_pos : 0 < p ^ 2 := by positivity
  have hp2_ne : ((p : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hp2_pos.ne'
  simp only [ApHat, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.range p,
      ∑ k ∈ Finset.range (p ^ 2),
        eC (-((k * r : ℕ) : ℝ) / ((p : ℝ) ^ 2)) * eC ((k : ℝ) * (n : ℝ) / ((p : ℝ) ^ 2)) =
      if n % ((p : ℤ) ^ 2) = (r : ℤ) then ((p : ℂ) ^ 2) else 0 := by
    intro r hr
    have hr_lt : r < p := Finset.mem_range.mp hr
    have hr_lt2 : (r : ℤ) < (p : ℤ) ^ 2 := by
      have : r < p ^ 2 := lt_of_lt_of_le hr_lt (by nlinarith)
      exact_mod_cast this
    have hpow : ∀ k : ℕ,
        eC (-((k * r : ℕ) : ℝ) / ((p : ℝ) ^ 2)) * eC ((k : ℝ) * (n : ℝ) / ((p : ℝ) ^ 2)) =
          (eC (((n - (r : ℤ) : ℤ) : ℝ) / ((p : ℝ) ^ 2))) ^ k := by
      intro k
      rw [← eC_add]
      have harg : -((k * r : ℕ) : ℝ) / ((p : ℝ) ^ 2) + (k : ℝ) * (n : ℝ) / ((p : ℝ) ^ 2) =
          (k : ℝ) * (((n - (r : ℤ) : ℤ) : ℝ) / ((p : ℝ) ^ 2)) := by
        push_cast; ring
      rw [harg]
      exact eC_nat_mul k _
    simp_rw [hpow]
    set t := ((n - (r : ℤ) : ℤ) : ℝ) / ((p : ℝ) ^ 2)
    by_cases hmod : n % ((p : ℤ) ^ 2) = (r : ℤ)
    · rw [if_pos hmod]
      have hdvd : ((p : ℤ) ^ 2) ∣ (n - (r : ℤ)) := by
        have h1 : (n - (r : ℤ)) % ((p : ℤ) ^ 2) = 0 := by
          rw [Int.sub_emod, hmod, Int.emod_eq_of_lt (Nat.cast_nonneg r) hr_lt2, sub_self,
            Int.zero_emod]
        exact Int.dvd_of_emod_eq_zero h1
      rcases hdvd with ⟨q, hq⟩
      have ht_int : t = (q : ℝ) := by
        simp only [t, hq]
        push_cast
        field_simp [show (p : ℝ) ≠ 0 by positivity]
      rw [ht_int, eC_int]
      simp
    · rw [if_neg hmod]
      have hne1 : eC t ≠ 1 := by
        intro heq
        have h4 := four_mul_distToInt_le_norm_eC_sub_one t
        rw [heq, sub_self, norm_zero] at h4
        have hd0 : distToInt t = 0 := le_antisymm (by linarith) (distToInt_nonneg t)
        have hteq : t = (round t : ℝ) := by
          simp only [distToInt, abs_eq_zero, sub_eq_zero] at hd0
          exact hd0
        have hmul : ((n - (r : ℤ) : ℤ) : ℝ) = ((round t : ℤ) : ℝ) * ((p : ℝ) ^ 2) := by
          simp only [t] at hteq
          field_simp [show (p : ℝ) ≠ 0 by positivity] at hteq
          linarith
        have hmulZ : n - (r : ℤ) = round t * ((p : ℤ) ^ 2) := by exact_mod_cast hmul
        have hmod' : n % ((p : ℤ) ^ 2) = (r : ℤ) := by
          have : n = (r : ℤ) + ((p : ℤ) ^ 2) * round t := by linarith
          rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg r) hr_lt2]
        exact hmod hmod'
      rw [geom_sum_eq hne1]
      have hpow_one : (eC t) ^ (p ^ 2) = 1 := by
        rw [← eC_nat_mul]
        have harg : ((p ^ 2 : ℕ) : ℝ) * t = ((n - (r : ℤ) : ℤ) : ℝ) := by
          simp only [t]; push_cast; field_simp [show (p : ℝ) ≠ 0 by positivity]
        rw [harg, eC_int]
      rw [hpow_one, sub_self, zero_div]
  rw [Finset.sum_congr rfl hinner]
  simp only [Ap]
  split_ifs with hlt
  · have hnn : 0 ≤ n % ((p : ℤ) ^ 2) := Int.emod_nonneg n (by positivity)
    set r0 : ℕ := (n % ((p : ℤ) ^ 2)).toNat
    have hr0_eq : (r0 : ℤ) = n % ((p : ℤ) ^ 2) := Int.toNat_of_nonneg hnn
    have hr0_mem : r0 ∈ Finset.range p := by
      rw [Finset.mem_range]
      have : (r0 : ℤ) < (p : ℤ) := hr0_eq ▸ hlt
      exact_mod_cast this
    rw [Finset.sum_eq_single r0]
    · rw [if_pos hr0_eq.symm]
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      simp only [Complex.ofReal_one]
      field_simp [hp_ne]
    · intro r _ hne
      rw [if_neg]
      intro heq
      apply hne
      have : (r : ℤ) = (r0 : ℤ) := heq.symm.trans hr0_eq.symm
      exact_mod_cast this
    · intro hnot; exact absurd hr0_mem hnot
  · have hzero : ∑ r ∈ Finset.range p,
        (if n % ((p : ℤ) ^ 2) = (r : ℤ) then ((p : ℂ) ^ 2) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro r hr
      rw [if_neg]
      intro heq
      have hr_lt : (r : ℤ) < (p : ℤ) := by exact_mod_cast Finset.mem_range.mp hr
      exact hlt (heq ▸ hr_lt)
    rw [hzero, mul_zero]
    simp

/-- Separated-frequencies sampling inequality (large sieve / Hilbert-type bound):
if `{θ r | r ∈ S}` are `δ`-separated in `ℝ/ℤ` and `M ≥ 1`, then
`∑ n ∈ Icc (-M) M, ‖∑ r ∈ S, u r * e(n θ r)‖^2 ≤ (4 M + 1 / (M δ^2)) ∑ r ∈ S, ‖u r‖^2`. -/
lemma separated_frequencies_l2 {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (θ : ι → ℝ) (u : ι → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → δ ≤ distToInt (θ r - θ s))
    {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      ‖∑ r ∈ S, u r * eC ((n : ℝ) * θ r)‖ ^ 2 ≤
      (4 * (M : ℝ) + 1 / ((M : ℝ) * δ ^ 2)) * ∑ r ∈ S, ‖u r‖ ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  -- Step 1: Fejér kernel majorant on [-M, M]
  have hmajor : (M : ℝ) *
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖∑ r ∈ S, u r * eC ((n : ℝ) * θ r)‖ ^ 2 ≤
      ∑ k ∈ Finset.range (2 * M), ∑ l ∈ Finset.range (2 * M),
        ‖∑ r ∈ S, u r * eC ((((k : ℤ) - (l : ℤ)) : ℝ) * θ r)‖ ^ 2 := by
    let F : ℤ → ℝ := fun n => ‖∑ r ∈ S, u r * eC ((n : ℝ) * θ r)‖ ^ 2
    have hF_nn : ∀ n : ℤ, 0 ≤ F n := fun _ => sq_nonneg _
    -- Group pairs (k, l) in range(2M)^2 by difference n = k - l
    have hfib : ∑ k ∈ Finset.range (2 * M), ∑ l ∈ Finset.range (2 * M), F ((k : ℤ) - (l : ℤ)) =
        ∑ n ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M : ℤ),
          (((Finset.range (2 * M) ×ˢ Finset.range (2 * M)).filter
            (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n)).card : ℝ) * F n := by
      rw [← Finset.sum_product']
      have hmaps : ∀ p ∈ Finset.range (2 * M) ×ˢ Finset.range (2 * M),
          (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M : ℤ) := by
        intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_Icc]
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
        Finset.sum_const, nsmul_eq_mul]
    have hrew_rhs :
        ∑ k ∈ Finset.range (2 * M), ∑ l ∈ Finset.range (2 * M),
          ‖∑ r ∈ S, u r * eC ((((k : ℤ) - (l : ℤ)) : ℝ) * θ r)‖ ^ 2 =
        ∑ k ∈ Finset.range (2 * M), ∑ l ∈ Finset.range (2 * M), F ((k : ℤ) - (l : ℤ)) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp [F]
    rw [hrew_rhs, hfib, Finset.mul_sum]
    have hsub : Finset.Icc (-(M : ℤ)) (M : ℤ) ⊆ Finset.Icc (-(2 * M : ℤ)) (2 * M : ℤ) := by
      intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    calc ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (M : ℝ) * F n
        ≤ ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (((Finset.range (2 * M) ×ˢ Finset.range (2 * M)).filter
              (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n)).card : ℝ) * F n := by
          apply Finset.sum_le_sum; intro n hn
          apply mul_le_mul_of_nonneg_right _ (hF_nn n)
          simp only [Finset.mem_Icc] at hn
          -- Produce M distinct pairs (k, l) with k - l = n
          have hcard_ge : M ≤ ((Finset.range (2 * M) ×ˢ Finset.range (2 * M)).filter
              (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n)).card := by
            rcases le_total 0 n with hn0 | hn0
            · let f : ℕ → ℕ × ℕ := fun l => (l + n.toNat, l)
              have hinj : Set.InjOn f (Finset.range M) := fun l₁ _ l₂ _ h =>
                (Prod.mk.inj h).2
              have himg : Finset.image f (Finset.range M) ⊆
                  (Finset.range (2 * M) ×ˢ Finset.range (2 * M)).filter
                    (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n) := by
                intro p hp
                rcases Finset.mem_image.mp hp with ⟨l, hl, rfl⟩
                rw [Finset.mem_range] at hl
                simp only [f, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
                have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
                have hnt_le : n.toNat ≤ M := by omega
                exact ⟨⟨by omega, by omega⟩, by omega⟩
              calc M = (Finset.range M).card := (Finset.card_range M).symm
                _ = (Finset.image f (Finset.range M)).card := (Finset.card_image_of_injOn hinj).symm
                _ ≤ _ := Finset.card_le_card himg
            · let f : ℕ → ℕ × ℕ := fun k => (k, k + (-n).toNat)
              have hinj : Set.InjOn f (Finset.range M) := fun k₁ _ k₂ _ h =>
                (Prod.mk.inj h).1
              have himg : Finset.image f (Finset.range M) ⊆
                  (Finset.range (2 * M) ×ˢ Finset.range (2 * M)).filter
                    (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n) := by
                intro p hp
                rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
                rw [Finset.mem_range] at hk
                simp only [f, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
                have hn_eq : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
                have hnt_le : (-n).toNat ≤ M := by omega
                exact ⟨⟨by omega, by omega⟩, by omega⟩
              calc M = (Finset.range M).card := (Finset.card_range M).symm
                _ = (Finset.image f (Finset.range M)).card := (Finset.card_image_of_injOn hinj).symm
                _ ≤ _ := Finset.card_le_card himg
          exact_mod_cast hcard_ge
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => mul_nonneg (by positivity) (hF_nn _))
  -- Step 2: Expand the Fejér double sum into a quadratic form in u
  have hexpand :
      ∑ k ∈ Finset.range (2 * M), ∑ l ∈ Finset.range (2 * M),
        ‖∑ r ∈ S, u r * eC ((((k : ℤ) - (l : ℤ)) : ℝ) * θ r)‖ ^ 2 ≤
      ∑ r ∈ S, ∑ s ∈ S,
        ‖u r‖ * ‖u s‖ * ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2 := by
    have hcomplex :
        ((∑ k ∈ Finset.range (2 * M), ∑ l ∈ Finset.range (2 * M),
          ‖∑ r ∈ S, u r * eC ((((k : ℤ) - (l : ℤ)) : ℝ) * θ r)‖ ^ 2 : ℝ) : ℂ) =
        ∑ r ∈ S, ∑ s ∈ S,
          u r * starRingEnd ℂ (u s) *
            ((‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum]
      have hsq : ∀ (k l : ℕ),
          ((‖∑ r ∈ S, u r * eC ((((k : ℤ) - (l : ℤ)) : ℝ) * θ r)‖ ^ 2 : ℝ) : ℂ) =
          ∑ r ∈ S, ∑ s ∈ S,
            u r * starRingEnd ℂ (u s) *
              (eC ((k : ℝ) * (θ r - θ s)) * starRingEnd ℂ (eC ((l : ℝ) * (θ r - θ s)))) := by
        intro k l
        have hnsq := Complex.mul_conj (∑ r ∈ S, u r * eC ((((k : ℤ) - (l : ℤ)) : ℝ) * θ r))
        rw [Complex.normSq_eq_norm_sq] at hnsq
        rw [← hnsq, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul, ← eC_neg, ← eC_neg]
        have h1 : eC ((((k : ℤ) - (l : ℤ)) : ℝ) * θ r) * eC (-((((k : ℤ) - (l : ℤ)) : ℝ) * θ s)) =
            eC ((k : ℝ) * (θ r - θ s)) * eC (-((l : ℝ) * (θ r - θ s))) := by
          rw [← eC_add, ← eC_add]
          congr 1; push_cast; ring
        calc u r * eC ((((k : ℤ) - (l : ℤ)) : ℝ) * θ r) *
              (starRingEnd ℂ (u s) * eC (-((((k : ℤ) - (l : ℤ)) : ℝ) * θ s)))
            = u r * starRingEnd ℂ (u s) *
                (eC ((((k : ℤ) - (l : ℤ)) : ℝ) * θ r) *
                  eC (-((((k : ℤ) - (l : ℤ)) : ℝ) * θ s))) := by ring
          _ = u r * starRingEnd ℂ (u s) *
                (eC ((k : ℝ) * (θ r - θ s)) * eC (-((l : ℝ) * (θ r - θ s)))) := by rw [h1]
      trans ∑ k ∈ Finset.range (2 * M), ∑ l ∈ Finset.range (2 * M),
          ∑ r ∈ S, ∑ s ∈ S,
            u r * starRingEnd ℂ (u s) *
              (eC ((k : ℝ) * (θ r - θ s)) * starRingEnd ℂ (eC ((l : ℝ) * (θ r - θ s))))
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hsq k l
      trans ∑ k ∈ Finset.range (2 * M), ∑ r ∈ S, ∑ l ∈ Finset.range (2 * M),
          ∑ s ∈ S, u r * starRingEnd ℂ (u s) *
            (eC ((k : ℝ) * (θ r - θ s)) * starRingEnd ℂ (eC ((l : ℝ) * (θ r - θ s))))
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      trans ∑ k ∈ Finset.range (2 * M), ∑ s ∈ S, ∑ l ∈ Finset.range (2 * M),
          u r * starRingEnd ℂ (u s) *
            (eC ((k : ℝ) * (θ r - θ s)) * starRingEnd ℂ (eC ((l : ℝ) * (θ r - θ s))))
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hfactor :
          ∑ k ∈ Finset.range (2 * M), ∑ l ∈ Finset.range (2 * M),
            u r * starRingEnd ℂ (u s) *
              (eC ((k : ℝ) * (θ r - θ s)) * starRingEnd ℂ (eC ((l : ℝ) * (θ r - θ s)))) =
          u r * starRingEnd ℂ (u s) *
            ((∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))) *
              starRingEnd ℂ (∑ l ∈ Finset.range (2 * M), eC ((l : ℝ) * (θ r - θ s)))) := by
        calc _ = ∑ k ∈ Finset.range (2 * M),
              u r * starRingEnd ℂ (u s) * eC ((k : ℝ) * (θ r - θ s)) *
                ∑ l ∈ Finset.range (2 * M), starRingEnd ℂ (eC ((l : ℝ) * (θ r - θ s))) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
          _ = (∑ k ∈ Finset.range (2 * M),
                u r * starRingEnd ℂ (u s) * eC ((k : ℝ) * (θ r - θ s))) *
              ∑ l ∈ Finset.range (2 * M), starRingEnd ℂ (eC ((l : ℝ) * (θ r - θ s))) := by
                rw [Finset.sum_mul]
          _ = u r * starRingEnd ℂ (u s) *
              ((∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))) *
                starRingEnd ℂ (∑ l ∈ Finset.range (2 * M), eC ((l : ℝ) * (θ r - θ s)))) := by
                rw [← Finset.mul_sum, map_sum, mul_assoc]
      rw [hfactor, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnn : 0 ≤ ∑ k ∈ Finset.range (2 * M), ∑ l ∈ Finset.range (2 * M),
        ‖∑ r ∈ S, u r * eC ((((k : ℤ) - (l : ℤ)) : ℝ) * θ r)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc _ = ‖((∑ k ∈ Finset.range (2 * M), ∑ l ∈ Finset.range (2 * M),
                ‖∑ r ∈ S, u r * eC ((((k : ℤ) - (l : ℤ)) : ℝ) * θ r)‖ ^ 2 : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ = ‖∑ r ∈ S, ∑ s ∈ S,
            u r * starRingEnd ℂ (u s) *
              ((‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2 : ℝ) : ℂ)‖ := by
              rw [hcomplex]
      _ ≤ ∑ r ∈ S, ∑ s ∈ S,
            ‖u r * starRingEnd ℂ (u s) *
              ((‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2 : ℝ) : ℂ)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ = _ := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  -- Step 3: Row-sum bound using δ-separation
  have hrow : ∀ r ∈ S,
      ∑ s ∈ S, ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2 ≤
        4 * (M : ℝ) ^ 2 + 1 / δ ^ 2 := by
    intro r hr
    rw [← Finset.add_sum_erase _ _ hr]
    have hdiag : ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ r))‖ ^ 2 ≤
        4 * (M : ℝ) ^ 2 := by
      have h1 := (norm_sum_eC_range_le (m := 2 * M) (by omega) (θ r - θ r)).1
      have h1' : ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ r))‖ ≤ 2 * (M : ℝ) := by
        simpa using h1
      nlinarith [norm_nonneg (∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ r)))]
    -- Bucket S.erase r by j = ⌊distToInt (θ s - θ r) / δ⌋₊ ≥ 1
    set T := S.erase r
    let bkt : ι → ℕ := fun s => ⌊distToInt (θ s - θ r) / δ⌋₊
    set N := Finset.sup T bkt + 1
    have hmaps : ∀ s ∈ T, bkt s ∈ Finset.Icc 1 N := by
      intro s hs
      have hsS : s ∈ S := Finset.mem_of_mem_erase hs
      have hne : r ≠ s := (Finset.ne_of_mem_erase hs).symm
      have hd : δ ≤ distToInt (θ s - θ r) := by
        have := hsep r hr s hsS hne
        rwa [← distToInt_neg, neg_sub] at this
      have hge1 : 1 ≤ bkt s := Nat.le_floor (by rw [Nat.cast_one, one_le_div hδ]; exact hd)
      have hleN : bkt s ≤ N := le_trans (Finset.le_sup hs) (Nat.le_succ _)
      exact Finset.mem_Icc.mpr ⟨hge1, hleN⟩
    have hcard_bkt : ∀ j ∈ Finset.Icc 1 N, (T.filter (fun s => bkt s = j)).card ≤ 2 := by
      intro j _
      let ufn : ι → ℝ := fun s => (θ s - θ r) - (round (θ s - θ r) : ℝ)
      set F := T.filter (fun s => bkt s = j)
      have hsub_union : F ⊆ F.filter (fun s => 0 ≤ ufn s) ∪ F.filter (fun s => ufn s < 0) := by
        intro s hs
        rw [Finset.mem_union]
        rcases le_or_gt 0 (ufn s) with h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨hs, h⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hs, h⟩)
      have hcard_pos : (F.filter (fun s => 0 ≤ ufn s)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro s₁ hs₁ s₂ hs₂
        by_contra hne
        simp only [F, Finset.mem_filter] at hs₁ hs₂
        have hs₁S : s₁ ∈ S := Finset.mem_of_mem_erase hs₁.1.1
        have hs₂S : s₂ ∈ S := Finset.mem_of_mem_erase hs₂.1.1
        have hdist := hsep s₁ hs₁S s₂ hs₂S hne
        have hu₁_ge : (j : ℝ) * δ ≤ ufn s₁ := by
          have : (j : ℝ) ≤ distToInt (θ s₁ - θ r) / δ := by
            rw [← hs₁.1.2]; exact Nat.floor_le (div_nonneg (distToInt_nonneg _) hδ.le)
          have h1 : (j : ℝ) * δ ≤ distToInt (θ s₁ - θ r) := (le_div_iff₀ hδ).mp this
          simpa [distToInt, ufn, abs_of_nonneg hs₁.2] using h1
        have hu₁_lt : ufn s₁ < ((j : ℝ) + 1) * δ := by
          have : distToInt (θ s₁ - θ r) / δ < (j : ℝ) + 1 := by
            rw [← hs₁.1.2]; exact Nat.lt_floor_add_one _
          have h1 : distToInt (θ s₁ - θ r) < ((j : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp this
          simpa [distToInt, ufn, abs_of_nonneg hs₁.2] using h1
        have hu₂_ge : (j : ℝ) * δ ≤ ufn s₂ := by
          have : (j : ℝ) ≤ distToInt (θ s₂ - θ r) / δ := by
            rw [← hs₂.1.2]; exact Nat.floor_le (div_nonneg (distToInt_nonneg _) hδ.le)
          have h1 : (j : ℝ) * δ ≤ distToInt (θ s₂ - θ r) := (le_div_iff₀ hδ).mp this
          simpa [distToInt, ufn, abs_of_nonneg hs₂.2] using h1
        have hu₂_lt : ufn s₂ < ((j : ℝ) + 1) * δ := by
          have : distToInt (θ s₂ - θ r) / δ < (j : ℝ) + 1 := by
            rw [← hs₂.1.2]; exact Nat.lt_floor_add_one _
          have h1 : distToInt (θ s₂ - θ r) < ((j : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp this
          simpa [distToInt, ufn, abs_of_nonneg hs₂.2] using h1
        have hdiff_lt : |ufn s₁ - ufn s₂| < δ := by
          rw [abs_lt]; constructor <;> linarith
        have hle_diff : distToInt (θ s₁ - θ s₂) ≤ |ufn s₁ - ufn s₂| := by
          have := distToInt_le_abs_sub_int (θ s₁ - θ s₂)
            (round (θ s₁ - θ r) - round (θ s₂ - θ r))
          have hrew : θ s₁ - θ s₂ - ((round (θ s₁ - θ r) - round (θ s₂ - θ r) : ℤ) : ℝ) =
              ufn s₁ - ufn s₂ := by simp only [ufn]; push_cast; ring
          rwa [hrew] at this
        linarith
      have hcard_neg : (F.filter (fun s => ufn s < 0)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro s₁ hs₁ s₂ hs₂
        by_contra hne
        simp only [F, Finset.mem_filter] at hs₁ hs₂
        have hs₁S : s₁ ∈ S := Finset.mem_of_mem_erase hs₁.1.1
        have hs₂S : s₂ ∈ S := Finset.mem_of_mem_erase hs₂.1.1
        have hdist := hsep s₁ hs₁S s₂ hs₂S hne
        have hu₁_ge : (j : ℝ) * δ ≤ -ufn s₁ := by
          have : (j : ℝ) ≤ distToInt (θ s₁ - θ r) / δ := by
            rw [← hs₁.1.2]; exact Nat.floor_le (div_nonneg (distToInt_nonneg _) hδ.le)
          have h1 : (j : ℝ) * δ ≤ distToInt (θ s₁ - θ r) := (le_div_iff₀ hδ).mp this
          simpa [distToInt, ufn, abs_of_neg hs₁.2] using h1
        have hu₁_lt : -ufn s₁ < ((j : ℝ) + 1) * δ := by
          have : distToInt (θ s₁ - θ r) / δ < (j : ℝ) + 1 := by
            rw [← hs₁.1.2]; exact Nat.lt_floor_add_one _
          have h1 : distToInt (θ s₁ - θ r) < ((j : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp this
          simpa [distToInt, ufn, abs_of_neg hs₁.2] using h1
        have hu₂_ge : (j : ℝ) * δ ≤ -ufn s₂ := by
          have : (j : ℝ) ≤ distToInt (θ s₂ - θ r) / δ := by
            rw [← hs₂.1.2]; exact Nat.floor_le (div_nonneg (distToInt_nonneg _) hδ.le)
          have h1 : (j : ℝ) * δ ≤ distToInt (θ s₂ - θ r) := (le_div_iff₀ hδ).mp this
          simpa [distToInt, ufn, abs_of_neg hs₂.2] using h1
        have hu₂_lt : -ufn s₂ < ((j : ℝ) + 1) * δ := by
          have : distToInt (θ s₂ - θ r) / δ < (j : ℝ) + 1 := by
            rw [← hs₂.1.2]; exact Nat.lt_floor_add_one _
          have h1 : distToInt (θ s₂ - θ r) < ((j : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp this
          simpa [distToInt, ufn, abs_of_neg hs₂.2] using h1
        have hdiff_lt : |ufn s₁ - ufn s₂| < δ := by
          rw [abs_lt]; constructor <;> linarith
        have hle_diff : distToInt (θ s₁ - θ s₂) ≤ |ufn s₁ - ufn s₂| := by
          have := distToInt_le_abs_sub_int (θ s₁ - θ s₂)
            (round (θ s₁ - θ r) - round (θ s₂ - θ r))
          have hrew : θ s₁ - θ s₂ - ((round (θ s₁ - θ r) - round (θ s₂ - θ r) : ℤ) : ℝ) =
              ufn s₁ - ufn s₂ := by simp only [ufn]; push_cast; ring
          rwa [hrew] at this
        linarith
      calc F.card ≤ (F.filter (fun s => 0 ≤ ufn s) ∪ F.filter (fun s => ufn s < 0)).card :=
            Finset.card_le_card hsub_union
        _ ≤ (F.filter (fun s => 0 ≤ ufn s)).card + (F.filter (fun s => ufn s < 0)).card :=
            Finset.card_union_le _ _
        _ ≤ 2 := by omega
    have hoff : ∑ s ∈ T, ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2 ≤
        1 / δ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      calc ∑ j ∈ Finset.Icc 1 N, ∑ s ∈ T.filter (fun s => bkt s = j),
              ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2
          ≤ ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) * (1 / (4 * ((j : ℝ) * δ) ^ 2)) := by
            apply Finset.sum_le_sum; intro j hj
            have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
            calc ∑ s ∈ T.filter (fun s => bkt s = j),
                    ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2
                ≤ ∑ _s ∈ T.filter (fun s => bkt s = j), (1 / (4 * ((j : ℝ) * δ) ^ 2)) := by
                  apply Finset.sum_le_sum; intro s hs
                  have hbj : bkt s = j := (Finset.mem_filter.mp hs).2
                  have hd_ge : (j : ℝ) * δ ≤ distToInt (θ r - θ s) := by
                    have h1 : (j : ℝ) ≤ distToInt (θ s - θ r) / δ := by
                      rw [← hbj]; exact Nat.floor_le (div_nonneg (distToInt_nonneg _) hδ.le)
                    have h2 := (le_div_iff₀ hδ).mp h1
                    rwa [← distToInt_neg, neg_sub] at h2
                  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
                  have hd_pos : 0 < distToInt (θ r - θ s) :=
                    lt_of_lt_of_le (mul_pos hj_pos hδ) hd_ge
                  have hb := (norm_sum_eC_range_le (m := 2 * M) (by omega) (θ r - θ s)).2 hd_pos
                  have hb2 : ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ≤
                      1 / (2 * ((j : ℝ) * δ)) := by
                    calc _ ≤ 1 / (2 * distToInt (θ r - θ s)) := hb
                      _ ≤ 1 / (2 * ((j : ℝ) * δ)) := by gcongr
                  have hsq_le : (1 / (2 * ((j : ℝ) * δ))) ^ 2 = 1 / (4 * ((j : ℝ) * δ) ^ 2) := by
                    ring
                  rw [← hsq_le]
                  exact pow_le_pow_left₀ (norm_nonneg _) hb2 2
              _ = ((T.filter (fun s => bkt s = j)).card : ℝ) * (1 / (4 * ((j : ℝ) * δ) ^ 2)) := by
                  simp
              _ ≤ 2 * (1 / (4 * ((j : ℝ) * δ) ^ 2)) := by
                  gcongr; exact_mod_cast hcard_bkt j hj
        _ = (1 / (2 * δ ^ 2)) * ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / ((j : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ (1 / (2 * δ ^ 2)) * 2 := by
            have hinvsq : ∀ K : ℕ, ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 2 := by
              intro K
              cases K with
              | zero => simp
              | succ K =>
                have hI : Finset.Icc 1 (K + 1) = insert 1 (Finset.Icc 2 (K + 1)) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hI, Finset.sum_insert (by simp)]
                have htail : ∀ m : ℕ,
                    ∑ j ∈ Finset.Icc 2 (m + 1), (1 : ℝ) / ((j : ℝ) ^ 2) ≤
                      1 - 1 / ((m + 1 : ℕ) : ℝ) := by
                  intro m
                  induction m with
                  | zero => simp
                  | succ m ihm =>
                    have hI' : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hI', Finset.sum_insert (by simp)]
                    have hstep : (1 : ℝ) / (((m + 2 : ℕ) : ℝ) ^ 2) ≤
                        1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) := by
                      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
                      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
                      have hdiff : 1 / ((m + 1 : ℕ) : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) =
                          1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
                        have hsub : ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
                        rw [div_sub_div _ _ hm1.ne' hm2.ne', one_mul, mul_one, hsub]
                      rw [hdiff]
                      gcongr
                      rw [sq]
                      have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
                      nlinarith
                    linarith
                have hK := htail K
                have hpos : (0 : ℝ) ≤ 1 / ((K + 1 : ℕ) : ℝ) := by positivity
                have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
                rw [h1]
                linarith
            gcongr; exact hinvsq N
        _ = 1 / δ ^ 2 := by ring
    linarith
  -- Step 4: AM-GM `‖u r‖ * ‖u s‖ ≤ (‖u r‖^2 + ‖u s‖^2) / 2` and symmetry
  have hsym : ∑ r ∈ S, ∑ s ∈ S,
        ‖u r‖ * ‖u s‖ * ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2 ≤
      (4 * (M : ℝ) ^ 2 + 1 / δ ^ 2) * ∑ r ∈ S, ‖u r‖ ^ 2 := by
    have hker_sym : ∀ r s : ι,
        ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ s - θ r))‖ =
          ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ := by
      intro r s
      have hconj : ∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ s - θ r)) =
          starRingEnd ℂ (∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← eC_neg]; congr 1; ring
      rw [hconj, RCLike.norm_conj]
    calc ∑ r ∈ S, ∑ s ∈ S,
            ‖u r‖ * ‖u s‖ * ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2
        ≤ ∑ r ∈ S, ∑ s ∈ S,
            ((‖u r‖ ^ 2 + ‖u s‖ ^ 2) / 2) *
              ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2 := by
          apply Finset.sum_le_sum; intro r _; apply Finset.sum_le_sum; intro s _
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          nlinarith [sq_nonneg (‖u r‖ - ‖u s‖)]
      _ = ∑ r ∈ S, ‖u r‖ ^ 2 *
            (∑ s ∈ S, ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2) := by
          simp_rw [add_div, add_mul, Finset.sum_add_distrib]
          have hfirst :
              ∑ r ∈ S, ∑ s ∈ S,
                (‖u r‖ ^ 2 / 2) * ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2 =
              (1 / 2) * ∑ r ∈ S, ‖u r‖ ^ 2 *
                (∑ s ∈ S, ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
            rw [← Finset.mul_sum]; ring
          have hsecond :
              ∑ r ∈ S, ∑ s ∈ S,
                (‖u s‖ ^ 2 / 2) * ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2 =
              (1 / 2) * ∑ r ∈ S, ‖u r‖ ^ 2 *
                (∑ s ∈ S, ‖∑ k ∈ Finset.range (2 * M), eC ((k : ℝ) * (θ r - θ s))‖ ^ 2) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp_rw [hker_sym, ← Finset.mul_sum]; ring
          rw [hfirst, hsecond]; ring
      _ ≤ ∑ r ∈ S, ‖u r‖ ^ 2 * (4 * (M : ℝ) ^ 2 + 1 / δ ^ 2) := by
          apply Finset.sum_le_sum; intro r hr
          exact mul_le_mul_of_nonneg_left (hrow r hr) (sq_nonneg _)
      _ = (4 * (M : ℝ) ^ 2 + 1 / δ ^ 2) * ∑ r ∈ S, ‖u r‖ ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
  -- Divide by M
  have hcomb : (M : ℝ) *
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖∑ r ∈ S, u r * eC ((n : ℝ) * θ r)‖ ^ 2 ≤
      (4 * (M : ℝ) ^ 2 + 1 / δ ^ 2) * ∑ r ∈ S, ‖u r‖ ^ 2 :=
    hmajor.trans (hexpand.trans hsym)
  have hdiv : (4 * (M : ℝ) ^ 2 + 1 / δ ^ 2) / (M : ℝ) =
      4 * (M : ℝ) + 1 / ((M : ℝ) * δ ^ 2) := by
    field_simp [hM_pos.ne', hδ.ne']
  rw [← hdiv, div_mul_eq_mul_div, le_div_iff₀ hM_pos]
  linarith

/-- Residue-class counting in an integer half-open interval `[a, a + L)`:
every residue `r < M` occurs either `L / M` or `L / M + 1` times. -/
lemma card_Ico_mod_eq_bounds (a : ℤ) (L M r : ℕ) (hM : 1 ≤ M) (hr : r < M) :
    L / M ≤ ((Finset.Ico a (a + (L : ℤ))).filter (fun n => n % (M : ℤ) = (r : ℤ))).card ∧
      ((Finset.Ico a (a + (L : ℤ))).filter (fun n => n % (M : ℤ) = (r : ℤ))).card ≤
        L / M + 1 := by
  have hM_pos : (0 : ℤ) < (M : ℤ) := by positivity
  -- Exact count on a single block [b, b + M) is 1
  have hblock : ∀ b : ℤ,
      ((Finset.Ico b (b + (M : ℤ))).filter (fun n => n % (M : ℤ) = (r : ℤ))).card = 1 := by
    intro b
    set s : ℤ := ((r : ℤ) - b) % (M : ℤ)
    have hs_nn : 0 ≤ s := Int.emod_nonneg _ hM_pos.ne'
    have hs_lt : s < (M : ℤ) := Int.emod_lt_of_pos _ hM_pos
    have hmem : b + s ∈ (Finset.Ico b (b + (M : ℤ))).filter (fun n => n % (M : ℤ) = (r : ℤ)) := by
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have h1 : (b + s) % (M : ℤ) = (b + ((r : ℤ) - b)) % (M : ℤ) := by
        simp only [s, Int.add_emod, Int.emod_emod]
      rw [h1, show b + ((r : ℤ) - b) = (r : ℤ) by ring]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg r) (by exact_mod_cast hr)
    rw [Finset.card_eq_one]
    refine ⟨b + s, Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun n hn => ?_⟩⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    have hdiv : ((M : ℤ)) ∣ (n - (b + s)) := by
      apply Int.dvd_of_emod_eq_zero
      rw [Int.sub_emod, hn.2, (Finset.mem_filter.mp hmem).2, sub_self, Int.zero_emod]
    rcases hdiv with ⟨q, hq⟩
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hlt | rfl | hgt
      · nlinarith
      · rfl
      · nlinarith
    subst hq0; omega
  -- Induction on q = L / M
  have hgen : ∀ (q rem : ℕ), rem < M →
      q ≤ ((Finset.Ico a (a + ((q * M + rem : ℕ) : ℤ))).filter
        (fun n => n % (M : ℤ) = (r : ℤ))).card ∧
      ((Finset.Ico a (a + ((q * M + rem : ℕ) : ℤ))).filter
        (fun n => n % (M : ℤ) = (r : ℤ))).card ≤ q + 1 := by
    intro q
    induction q with
    | zero =>
      intro rem hrem
      simp only [zero_mul, zero_add, Nat.zero_le, true_and]
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter, Finset.mem_Ico] at hx hy
      have hdvd : (M : ℤ) ∣ (x - y) := by
        apply Int.dvd_of_emod_eq_zero
        rw [Int.sub_emod, hx.2, hy.2, sub_self, Int.zero_emod]
      rcases hdvd with ⟨k, hk⟩
      have hk0 : k = 0 := by
        rcases lt_trichotomy k 0 with hlt | rfl | hgt
        · nlinarith
        · rfl
        · nlinarith
      subst hk0; omega
    | succ q ih =>
      intro rem hrem
      have hsplit : Finset.Ico a (a + (((q + 1) * M + rem : ℕ) : ℤ)) =
          Finset.Ico a (a + ((q * M + rem : ℕ) : ℤ)) ∪
            Finset.Ico (a + ((q * M + rem : ℕ) : ℤ))
              (a + ((q * M + rem : ℕ) : ℤ) + (M : ℤ)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]
        have hstep : (((q + 1) * M + rem : ℕ) : ℤ) = ((q * M + rem : ℕ) : ℤ) + (M : ℤ) := by
          push_cast; ring
        rw [hstep]; omega
      have hdisj : Disjoint
          ((Finset.Ico a (a + ((q * M + rem : ℕ) : ℤ))).filter (fun n => n % (M : ℤ) = (r : ℤ)))
          ((Finset.Ico (a + ((q * M + rem : ℕ) : ℤ))
            (a + ((q * M + rem : ℕ) : ℤ) + (M : ℤ))).filter
              (fun n => n % (M : ℤ) = (r : ℤ))) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        rw [Finset.mem_filter, Finset.mem_Ico] at hx hy
        omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, hblock]
      have ⟨h1, h2⟩ := ih rem hrem
      omega
  have hdivmod : L / M * M + L % M = L := by
    have := Nat.div_add_mod L M
    linarith
  have h := hgen (L / M) (L % M) (Nat.mod_lt L (by omega))
  rwa [hdivmod] at h

/-- Upper bound on the count of integers in `(X, 2X]` with `Ap p n = 1`. -/
lemma card_Ioc_Ap_le (X p : ℕ) (hp : 2 ≤ p) :
    (((Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))).filter (fun n => Ap p n = 1)).card : ℝ) ≤
      (X : ℝ) / (p : ℝ) + (p : ℝ) := by
  have hIeq : Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ)) =
      Finset.Ico ((X : ℤ) + 1) (((X : ℤ) + 1) + (X : ℤ)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIeq]
  have hsub : (Finset.Ico ((X : ℤ) + 1) (((X : ℤ) + 1) + (X : ℤ))).filter (fun n => Ap p n = 1) ⊆
      (Finset.range p).biUnion (fun r =>
        (Finset.Ico ((X : ℤ) + 1) (((X : ℤ) + 1) + (X : ℤ))).filter
          (fun n => n % ((p : ℤ) ^ 2) = (r : ℤ))) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    have hlt : n % ((p : ℤ) ^ 2) < (p : ℤ) := by
      simp only [Ap] at hn
      split_ifs at hn with h
      · exact h
      · norm_num at hn
    have hnn : 0 ≤ n % ((p : ℤ) ^ 2) := Int.emod_nonneg _ (by positivity)
    rw [Finset.mem_biUnion]
    refine ⟨(n % ((p : ℤ) ^ 2)).toNat, Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨hn.1, ?_⟩⟩
    · have : ((n % ((p : ℤ) ^ 2)).toNat : ℤ) < (p : ℤ) := by rwa [Int.toNat_of_nonneg hnn]
      exact_mod_cast this
    · exact (Int.toNat_of_nonneg hnn).symm
  have hcard : ((Finset.Ico ((X : ℤ) + 1) (((X : ℤ) + 1) + (X : ℤ))).filter
      (fun n => Ap p n = 1)).card ≤ p * (X / p ^ 2 + 1) := by
    calc _ ≤ ((Finset.range p).biUnion (fun r =>
              (Finset.Ico ((X : ℤ) + 1) (((X : ℤ) + 1) + (X : ℤ))).filter
                (fun n => n % ((p : ℤ) ^ 2) = (r : ℤ)))).card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ Finset.range p,
            ((Finset.Ico ((X : ℤ) + 1) (((X : ℤ) + 1) + (X : ℤ))).filter
              (fun n => n % ((p : ℤ) ^ 2) = (r : ℤ))).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.range p, (X / p ^ 2 + 1) := by
            apply Finset.sum_le_sum; intro r hr
            have hr_lt : r < p ^ 2 := lt_of_lt_of_le (Finset.mem_range.mp hr) (by nlinarith)
            simpa using
              (card_Ico_mod_eq_bounds ((X : ℤ) + 1) X (p ^ 2) r
                (Nat.one_le_pow 2 p (by omega)) hr_lt).2
      _ = p * (X / p ^ 2 + 1) := by simp
  have hreal : (((Finset.Ico ((X : ℤ) + 1) (((X : ℤ) + 1) + (X : ℤ))).filter
      (fun n => Ap p n = 1)).card : ℝ) ≤ (p : ℝ) * (((X / p ^ 2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast hcard
  have hdiv : ((X / p ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((p : ℝ) ^ 2) := by
    exact_mod_cast Nat.cast_div_le (m := X) (n := p ^ 2)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  calc _ ≤ (p : ℝ) * ((X : ℝ) / ((p : ℝ) ^ 2) + 1) := by nlinarith
    _ = (X : ℝ) / (p : ℝ) + (p : ℝ) := by field_simp [hp_pos.ne']

/-- Symmetric `K`-fold discrete shift index on `(Fin K → Fin m) × (Fin K → Fin m)`. -/
abbrev ShiftIdx (K m : ℕ) := (Fin K → Fin m) × (Fin K → Fin m)

def shiftVal {K m : ℕ} (ω : ShiftIdx K m) : ℤ :=
  ∑ i : Fin K, ((ω.1 i : ℤ) - (ω.2 i : ℤ))

lemma abs_shiftVal_le {K m : ℕ} (ω : ShiftIdx K m) :
    |shiftVal ω| ≤ ((K * m : ℕ) : ℤ) := by
  calc |∑ i : Fin K, ((ω.1 i : ℤ) - (ω.2 i : ℤ))|
      ≤ ∑ i : Fin K, |(ω.1 i : ℤ) - (ω.2 i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin K, (m : ℤ) := by
        apply Finset.sum_le_sum; intro i _
        have h1 : (ω.1 i : ℤ) < (m : ℤ) := by exact_mod_cast (ω.1 i).isLt
        have h2 : (ω.2 i : ℤ) < (m : ℤ) := by exact_mod_cast (ω.2 i).isLt
        rw [abs_le]; constructor <;> omega
    _ = ((K * m : ℕ) : ℤ) := by simp

/-- Fourier transform of the uniform average over `ShiftIdx K m`. -/
lemma sum_eC_shiftVal (K m : ℕ) (t : ℝ) :
    ∑ ω : ShiftIdx K m, eC ((shiftVal ω : ℝ) * t) =
      (((‖∑ k ∈ Finset.range m, eC ((k : ℝ) * t)‖ ^ 2) ^ K : ℝ) : ℂ) := by
  have hsplit : ∀ ω : ShiftIdx K m,
      eC ((shiftVal ω : ℝ) * t) =
        (∏ i : Fin K, eC (((ω.1 i : ℕ) : ℝ) * t)) *
          (∏ i : Fin K, starRingEnd ℂ (eC (((ω.2 i : ℕ) : ℝ) * t))) := by
    intro ω
    have hprod1 : ∀ f : Fin K → ℝ, eC (∑ i : Fin K, f i) = ∏ i : Fin K, eC (f i) := by
      intro f
      induction (Finset.univ : Finset (Fin K)) using Finset.cons_induction with
      | empty => simpa using eC_int 0
      | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, eC_add, ih]
    have h1 : (shiftVal ω : ℝ) * t =
        (∑ i : Fin K, ((ω.1 i : ℕ) : ℝ) * t) + (∑ i : Fin K, -(((ω.2 i : ℕ) : ℝ) * t)) := by
      simp only [shiftVal, Int.cast_sum, Int.cast_sub, Int.cast_natCast, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, eC_add, hprod1, hprod1]
    congr 1
    refine Finset.prod_congr rfl fun i _ => eC_neg _
  simp_rw [hsplit]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hfin : ∀ (g : Fin m → ℂ),
      (∑ a : Fin K → Fin m, ∏ i : Fin K, g (a i)) = (∑ x : Fin m, g x) ^ K := by
    intro g
    rw [← Fintype.prod_sum (fun (_ : Fin K) (x : Fin m) => g x)]
    simp
  rw [hfin (fun x => eC (((x : ℕ) : ℝ) * t)),
    hfin (fun x => starRingEnd ℂ (eC (((x : ℕ) : ℝ) * t))), ← mul_pow, ← map_sum]
  have hrange : ∑ x : Fin m, eC (((x : ℕ) : ℝ) * t) =
      ∑ k ∈ Finset.range m, eC ((k : ℝ) * t) :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ => eC ((k : ℝ) * t)) m
  rw [hrange, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- Elementary reciprocal-square tail bound: for `2 ≤ M ≤ N`,
`∑ k ∈ Icc M N, 1 / k^2 ≤ 1 / (M - 1)`. -/
lemma sum_Icc_inv_sq_le {M N : ℕ} (hM : 2 ≤ M) :
    ∑ k ∈ Finset.Icc M N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((M : ℝ) - 1) := by
  have htel : ∀ n : ℕ, M - 1 ≤ n →
      ∑ k ∈ Finset.Icc M n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
        1 / ((M : ℝ) - 1) - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ihn =>
      by_cases hmn : M ≤ n + 1
      · have hI : Finset.Icc M (n + 1) = insert (n + 1) (Finset.Icc M n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ihn (by omega)]
        have hn1 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hn2 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn1, hn2]; ring
      · have hlt : n + 1 < M := by omega
        have heq : n + 1 = M - 1 := by omega
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, heq]
        have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast, sub_self]
  by_cases hMN : M - 1 ≤ N
  · calc ∑ k ∈ Finset.Icc M N, (1 : ℝ) / ((k : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.Icc M N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          apply Finset.sum_le_sum; intro k hk
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
            have := (Finset.mem_Icc.mp hk).1; exact_mod_cast (show 2 ≤ k by omega)
          gcongr
          · nlinarith
          · rw [sq]; nlinarith
      _ = 1 / ((M : ℝ) - 1) - 1 / (N : ℝ) := htel N hMN
      _ ≤ 1 / ((M : ℝ) - 1) := by
          have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact div_nonneg zero_le_one (by linarith)

/-- Boundary error for Lemma 2.1: enlarging the indicator `U` by shift `H` adds at most
`12 * X^(1 + η - c)` points. -/
lemma separated_blocks_bdry {X H : ℕ} {c η : ℝ} {Q : Finset ℕ}
    (hX16 : 16 ≤ X) (hc : c ≤ 1 / 2) (hηc : η < c) (hη_pos : 0 < η)
    (hH_le : (H : ℝ) ≤ (X : ℝ) ^ η)
    (hXc1 : 4 ≤ (X : ℝ) ^ c) (hXc2 : 2 * (X : ℝ) ^ η < (X : ℝ) ^ c)
    (hQ : ∀ q ∈ Q, q.Prime ∧ (X : ℝ) ^ c ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Real.sqrt (X : ℝ)) :
    let I := Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))
    let J := Finset.Icc ((X : ℤ) - (H : ℤ)) (2 * (X : ℤ) + (H : ℤ))
    let U : ℤ → ℝ := fun n => if n ∈ I ∧ ∀ q ∈ Q, Ap q n = 0 then 1 else 0
    let U_plus : ℤ → ℝ := fun n =>
      if ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), U (n + h) = 1 then 1 else 0
    ∑ n ∈ J, (U_plus n - U n) ≤ 12 * (X : ℝ) ^ (1 + η - c) := by
  intro I J U U_plus
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hdiff_le : ∀ n ∈ J, U_plus n - U n ≤
      if n ∉ I ∨ ∃ q ∈ Q, Ap q n = 1 ∧ ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          Ap q (n + h) = 0 then (1 : ℝ) else 0 := by
    intro n _
    by_cases hUn : U n = 1
    · have hUp1 : U_plus n = 1 := by
        simp only [U_plus]; rw [if_pos ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simpa⟩]
      rw [hUp1, hUn, sub_self]; split_ifs <;> norm_num
    · have hUn0 : U n = 0 := by
        simp only [U] at hUn ⊢; split_ifs at hUn ⊢ with h
        · exact absurd rfl hUn
        · rfl
      rw [hUn0, sub_zero]
      by_cases hUp1 : U_plus n = 1
      · rw [hUp1]
        have hex : ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), U (n + h) = 1 := by
          simp only [U_plus] at hUp1; split_ifs at hUp1 with h; exact h; norm_num at hUp1
        rcases hex with ⟨h, hh, hUh⟩
        have hUh' : n + h ∈ I ∧ ∀ q ∈ Q, Ap q (n + h) = 0 := by
          simp only [U] at hUh; split_ifs at hUh with h'; exact h'; norm_num at hUh
        have hcond : n ∉ I ∨ ∃ q ∈ Q, Ap q n = 1 ∧
            ∃ h' ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), Ap q (n + h') = 0 := by
          by_cases hnI : n ∈ I
          · right
            have hnotall : ¬ ∀ q ∈ Q, Ap q n = 0 := by
              intro hall
              apply hUn; dsimp only [U]; exact if_pos ⟨hnI, hall⟩
            push Not at hnotall
            rcases hnotall with ⟨q, hqQ, hqne⟩
            have hq1 : Ap q n = 1 := by
              simp only [Ap] at hqne ⊢; split_ifs at hqne ⊢; rfl; exact absurd rfl hqne
            exact ⟨q, hqQ, hq1, h, hh, hUh'.2 q hqQ⟩
          · exact Or.inl hnI
        rw [if_pos hcond]
      · have hUp0 : U_plus n = 0 := by
          simp only [U_plus] at hUp1 ⊢; split_ifs at hUp1 ⊢ with h
          · exact absurd rfl hUp1
          · rfl
        rw [hUp0]; split_ifs <;> norm_num
  have hIeq : I = Finset.Ico ((X : ℤ) + 1) (((X : ℤ) + 1) + (X : ℤ)) := by
    ext n; simp only [I, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hcard_out : ((J.filter (fun n => n ∉ I)).card : ℝ) ≤ 2 * (H : ℝ) + 1 := by
    have hsub : J.filter (fun n => n ∉ I) ⊆
        Finset.Icc ((X : ℤ) - (H : ℤ)) (X : ℤ) ∪
          Finset.Icc (2 * (X : ℤ) + 1) (2 * (X : ℤ) + (H : ℤ)) := by
      intro n hn
      simp only [Finset.mem_filter, J, I, Finset.mem_Icc, Finset.mem_union] at hn ⊢
      omega
    have hc : (J.filter (fun n => n ∉ I)).card ≤ 2 * H + 1 := by
      calc _ ≤ (Finset.Icc ((X : ℤ) - (H : ℤ)) (X : ℤ) ∪
                Finset.Icc (2 * (X : ℤ) + 1) (2 * (X : ℤ) + (H : ℤ))).card :=
              Finset.card_le_card hsub
        _ ≤ (Finset.Icc ((X : ℤ) - (H : ℤ)) (X : ℤ)).card +
              (Finset.Icc (2 * (X : ℤ) + 1) (2 * (X : ℤ) + (H : ℤ))).card :=
              Finset.card_union_le _ _
        _ ≤ (H + 1) + H := by simp only [Int.card_Icc]; omega
        _ = 2 * H + 1 := by omega
    exact_mod_cast hc
  have hcard_q : ∀ q ∈ Q,
      ((I.filter (fun n => Ap q n = 1 ∧ ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        Ap q (n + h) = 0)).card : ℝ) ≤
      2 * (H : ℝ) * ((X : ℝ) / ((q : ℝ) ^ 2) + 1) := by
    intro q hqQ
    have ⟨hqpr, hqc, _⟩ := hQ q hqQ
    have hHq : H < q := by
      have : (H : ℝ) < (q : ℝ) := by linarith
      exact_mod_cast this
    have hq_posZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqpr.pos
    have hq2_pos : 0 < (q : ℤ) ^ 2 := by positivity
    let badR : Finset ℕ := Finset.range H ∪ Finset.Ico (q - H) q
    have hbadR_card : badR.card ≤ 2 * H := by
      calc badR.card ≤ (Finset.range H).card + (Finset.Ico (q - H) q).card :=
            Finset.card_union_le _ _
        _ = H + (q - (q - H)) := by simp
        _ = 2 * H := by omega
    have hsub_q : I.filter (fun n => Ap q n = 1 ∧
          ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), Ap q (n + h) = 0) ⊆
        badR.biUnion (fun r => I.filter (fun n => n % ((q : ℤ) ^ 2) = (r : ℤ))) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rcases hn with ⟨hnI, hAq1, h, hh, hAq0⟩
      have hr_lt : n % ((q : ℤ) ^ 2) < (q : ℤ) := by
        simp only [Ap] at hAq1; split_ifs at hAq1 with hlt; exact hlt; norm_num at hAq1
      have hnh_ge : (q : ℤ) ≤ (n + h) % ((q : ℤ) ^ 2) := by
        simp only [Ap] at hAq0; split_ifs at hAq0 with hlt; norm_num at hAq0; omega
      have hr_nn : 0 ≤ n % ((q : ℤ) ^ 2) := Int.emod_nonneg _ hq2_pos.ne'
      have hh_b := Finset.mem_Icc.mp hh
      have hbd : n % ((q : ℤ) ^ 2) < (H : ℤ) ∨ (q : ℤ) - (H : ℤ) ≤ n % ((q : ℤ) ^ 2) := by
        by_contra hnot; push Not at hnot
        have hsum_nn : 0 ≤ n % ((q : ℤ) ^ 2) + h := by omega
        have hsum_lt : n % ((q : ℤ) ^ 2) + h < (q : ℤ) := by omega
        have hq_le_q2 : (q : ℤ) ≤ (q : ℤ) ^ 2 := by
          have : q ≤ q ^ 2 := by nlinarith [hqpr.two_le]
          exact_mod_cast this
        have hsum_lt2 : n % ((q : ℤ) ^ 2) + h < (q : ℤ) ^ 2 := by omega
        have hmod_eq : (n + h) % ((q : ℤ) ^ 2) = n % ((q : ℤ) ^ 2) + h := by
          have h1 : (n + h) % ((q : ℤ) ^ 2) = (n % ((q : ℤ) ^ 2) + h) % ((q : ℤ) ^ 2) := by
            rw [Int.add_emod]
            conv_rhs => rw [Int.add_emod, Int.emod_emod]
          rw [h1, Int.emod_eq_of_lt hsum_nn hsum_lt2]
        omega
      rw [Finset.mem_biUnion]
      set r0 := (n % ((q : ℤ) ^ 2)).toNat
      have hr0_eq : (r0 : ℤ) = n % ((q : ℤ) ^ 2) := Int.toNat_of_nonneg hr_nn
      refine ⟨r0, ?_, Finset.mem_filter.mpr ⟨hnI, hr0_eq.symm⟩⟩
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      rcases hbd with hltH | hgeQH
      · left; omega
      · right; omega
    have hcard_nat : (I.filter (fun n => Ap q n = 1 ∧
          ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), Ap q (n + h) = 0)).card ≤
        2 * H * (X / q ^ 2 + 1) := by
      calc _ ≤ (badR.biUnion (fun r => I.filter (fun n => n % ((q : ℤ) ^ 2) = (r : ℤ)))).card :=
            Finset.card_le_card hsub_q
        _ ≤ ∑ r ∈ badR, (I.filter (fun n => n % ((q : ℤ) ^ 2) = (r : ℤ))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ badR, (X / q ^ 2 + 1) := by
            apply Finset.sum_le_sum; intro r hr
            have hr_lt : r < q := by
              simp only [badR, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hr
              omega
            have hr_lt2 : r < q ^ 2 := lt_of_lt_of_le hr_lt (by nlinarith [hqpr.two_le])
            rw [hIeq]
            simpa using (card_Ico_mod_eq_bounds ((X : ℤ) + 1) X (q ^ 2) r
              (Nat.one_le_pow 2 q hqpr.pos) hr_lt2).2
        _ = badR.card * (X / q ^ 2 + 1) := by simp
        _ ≤ 2 * H * (X / q ^ 2 + 1) := Nat.mul_le_mul_right _ hbadR_card
    have hreal : ((I.filter (fun n => Ap q n = 1 ∧
          ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), Ap q (n + h) = 0)).card : ℝ) ≤
        2 * (H : ℝ) * (((X / q ^ 2 : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_nat
    have hdiv : ((X / q ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((q : ℝ) ^ 2) := by
      exact_mod_cast Nat.cast_div_le (m := X) (n := q ^ 2)
    nlinarith
  have hsum_q : ∑ q ∈ Q, ((X : ℝ) / ((q : ℝ) ^ 2) + 1) ≤ 4 * (X : ℝ) ^ (1 - c) := by
    have hsubQ : Q ⊆ Finset.Icc ⌈(X : ℝ) ^ c⌉₊ ⌊2 * Real.sqrt (X : ℝ)⌋₊ := by
      intro q hq
      have ⟨_, hqc, hq2⟩ := hQ q hq
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hqc, Nat.le_floor hq2⟩
    have hM2 : 2 ≤ ⌈(X : ℝ) ^ c⌉₊ := by
      have : (2 : ℝ) ≤ (X : ℝ) ^ c := by linarith
      have : (2 : ℝ) ≤ (⌈(X : ℝ) ^ c⌉₊ : ℝ) := this.trans (Nat.le_ceil _)
      exact_mod_cast this
    have hinv : ∑ q ∈ Q, (X : ℝ) / ((q : ℝ) ^ 2) ≤ 2 * (X : ℝ) ^ (1 - c) := by
      calc ∑ q ∈ Q, (X : ℝ) / ((q : ℝ) ^ 2)
          = (X : ℝ) * ∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (X : ℝ) * ∑ k ∈ Finset.Icc ⌈(X : ℝ) ^ c⌉₊ ⌊2 * Real.sqrt (X : ℝ)⌋₊,
              (1 : ℝ) / ((k : ℝ) ^ 2) := by
            gcongr
        _ ≤ (X : ℝ) * (1 / ((⌈(X : ℝ) ^ c⌉₊ : ℝ) - 1)) := by
            gcongr; exact sum_Icc_inv_sq_le hM2
        _ ≤ (X : ℝ) * (2 / (X : ℝ) ^ c) := by
            refine mul_le_mul_of_nonneg_left ?_ hXpos.le
            have hge : (X : ℝ) ^ c / 2 ≤ (⌈(X : ℝ) ^ c⌉₊ : ℝ) - 1 := by
              have h1 : (X : ℝ) ^ c ≤ (⌈(X : ℝ) ^ c⌉₊ : ℝ) := Nat.le_ceil _
              linarith
            rw [div_le_div_iff₀ (by linarith) (Real.rpow_pos_of_pos hXpos c)]
            linarith
        _ = 2 * (X : ℝ) ^ (1 - c) := by
            rw [Real.rpow_sub hXpos, Real.rpow_one]; ring
    have hcnt : (Q.card : ℝ) ≤ 2 * (X : ℝ) ^ (1 - c) := by
      have hsub2 : Q ⊆ Finset.Icc 1 ⌊2 * Real.sqrt (X : ℝ)⌋₊ := by
        intro q hq; have ⟨hpr, _, hq2⟩ := hQ q hq
        exact Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor hq2⟩
      have hc1 : (Q.card : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
        have h1 : Q.card ≤ ⌊2 * Real.sqrt (X : ℝ)⌋₊ := by
          calc Q.card ≤ (Finset.Icc 1 ⌊2 * Real.sqrt (X : ℝ)⌋₊).card := Finset.card_le_card hsub2
            _ = ⌊2 * Real.sqrt (X : ℝ)⌋₊ := by simp
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
      have hsqrt : Real.sqrt (X : ℝ) ≤ (X : ℝ) ^ (1 - c) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hsplit_sum : ∑ n ∈ J, (U_plus n - U n) ≤
      ((J.filter (fun n => n ∉ I)).card : ℝ) +
        ∑ q ∈ Q, ((I.filter (fun n => Ap q n = 1 ∧
          ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), Ap q (n + h) = 0)).card : ℝ) := by
    have hsub_tot : J.filter (fun n => n ∉ I ∨ ∃ q ∈ Q, Ap q n = 1 ∧
          ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), Ap q (n + h) = 0) ⊆
        J.filter (fun n => n ∉ I) ∪
          Q.biUnion (fun q => I.filter (fun n => Ap q n = 1 ∧
            ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), Ap q (n + h) = 0)) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
      rcases hn.2 with hout | ⟨q, hq, h1, h2⟩
      · exact Or.inl ⟨hn.1, hout⟩
      · by_cases hnI : n ∈ I
        · exact Or.inr ⟨q, hq, Finset.mem_filter.mpr ⟨hnI, h1, h2⟩⟩
        · exact Or.inl ⟨hn.1, hnI⟩
    calc ∑ n ∈ J, (U_plus n - U n)
        ≤ ∑ n ∈ J, if n ∉ I ∨ ∃ q ∈ Q, Ap q n = 1 ∧
            ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), Ap q (n + h) = 0 then (1 : ℝ) else 0 :=
          Finset.sum_le_sum hdiff_le
      _ = ((J.filter (fun n => n ∉ I ∨ ∃ q ∈ Q, Ap q n = 1 ∧
            ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), Ap q (n + h) = 0)).card : ℝ) := by
          rw [Finset.sum_boole]
      _ ≤ ((J.filter (fun n => n ∉ I)).card : ℝ) +
            ∑ q ∈ Q, ((I.filter (fun n => Ap q n = 1 ∧
              ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), Ap q (n + h) = 0)).card : ℝ) := by
          norm_cast
          calc _ ≤ (J.filter (fun n => n ∉ I) ∪
                  Q.biUnion (fun q => I.filter (fun n => Ap q n = 1 ∧
                    ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), Ap q (n + h) = 0))).card :=
                Finset.card_le_card hsub_tot
            _ ≤ (J.filter (fun n => n ∉ I)).card +
                  (Q.biUnion (fun q => I.filter (fun n => Ap q n = 1 ∧
                    ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), Ap q (n + h) = 0))).card :=
                Finset.card_union_le _ _
            _ ≤ _ := Nat.add_le_add_left Finset.card_biUnion_le _
  have hpow_add : (X : ℝ) ^ η * (X : ℝ) ^ (1 - c) = (X : ℝ) ^ (1 + η - c) := by
    rw [← Real.rpow_add hXpos]; congr 1; ring
  have h1_le : (1 : ℝ) ≤ (X : ℝ) ^ (1 - c) := Real.one_le_rpow hX1 (by linarith)
  have hH_le_pow : (H : ℝ) ≤ (X : ℝ) ^ (1 + η - c) := by
    calc (H : ℝ) ≤ (X : ℝ) ^ η := hH_le
      _ = (X : ℝ) ^ η * 1 := (mul_one _).symm
      _ ≤ (X : ℝ) ^ η * (X : ℝ) ^ (1 - c) := by gcongr
      _ = (X : ℝ) ^ (1 + η - c) := hpow_add
  calc ∑ n ∈ J, (U_plus n - U n)
      ≤ (2 * (H : ℝ) + 1) + ∑ q ∈ Q, (2 * (H : ℝ) * ((X : ℝ) / ((q : ℝ) ^ 2) + 1)) := by
        linarith [hsplit_sum, hcard_out, Finset.sum_le_sum hcard_q]
    _ = 2 * (H : ℝ) + 1 + 2 * (H : ℝ) * ∑ q ∈ Q, ((X : ℝ) / ((q : ℝ) ^ 2) + 1) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * (H : ℝ) + 1 + 2 * (H : ℝ) * (4 * (X : ℝ) ^ (1 - c)) := by gcongr
    _ ≤ 2 * (X : ℝ) ^ (1 + η - c) + (X : ℝ) ^ (1 + η - c) +
          8 * ((X : ℝ) ^ η * (X : ℝ) ^ (1 - c)) := by
        have h1' : (1 : ℝ) ≤ (X : ℝ) ^ (1 + η - c) := Real.one_le_rpow hX1 (by linarith)
        nlinarith [hH_le, hH_le_pow, Real.rpow_pos_of_pos hXpos (1 - c)]
    _ ≤ 12 * (X : ℝ) ^ (1 + η - c) := by rw [hpow_add]; linarith

/-- For `|u| < 1/2` and any integer `z`, `distToInt (u + z) = |u|`. -/
lemma distToInt_add_int_of_abs_lt_half {u : ℝ} (z : ℤ) (hu : |u| < 1 / 2) :
    distToInt (u + (z : ℝ)) = |u| := by
  have hr : round (u + (z : ℝ)) = z := by
    rw [round_eq, Int.floor_eq_iff]
    have h := abs_lt.mp hu
    constructor <;> linarith
  rw [distToInt, hr, add_sub_cancel_right]

/-- Separation of distinct near-zero frequencies `k/p^2` in Lemma 2.1. -/
lemma near_freq_sep {X p1 k1 p2 k2 : ℕ} {b D : ℝ}
    (hX1 : (1 : ℝ) ≤ (X : ℝ)) (hb : b ≤ 1 / 4)
    (hpr1 : p1.Prime) (hpr2 : p2.Prime)
    (hp1_le : (p1 : ℝ) ≤ (X : ℝ) ^ b) (hp2_le : (p2 : ℝ) ≤ (X : ℝ) ^ b)
    (hD1 : (p1 : ℝ) * D ≤ 1 / 4)
    (hk1_ne : k1 ≠ 0) (hk1_lt : k1 < p1 ^ 2)
    (hk2_lt : k2 < p2 ^ 2)
    (hd1 : distToInt ((k1 : ℝ) / ((p1 : ℝ) ^ 2)) ≤ D)
    (hd2 : distToInt ((k2 : ℝ) / ((p2 : ℝ) ^ 2)) ≤ D)
    (hne : (⟨p1, k1⟩ : Σ _ : ℕ, ℕ) ≠ ⟨p2, k2⟩) :
    1 / (X : ℝ) ≤ distToInt ((k1 : ℝ) / ((p1 : ℝ) ^ 2) - (k2 : ℝ) / ((p2 : ℝ) ^ 2)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hpr1.pos
  have hp2_pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hpr2.pos
  obtain ⟨r1, hr1_def⟩ : ∃ r : ℤ, r = round ((k1 : ℝ) / ((p1 : ℝ) ^ 2)) := ⟨_, rfl⟩
  obtain ⟨r2, hr2_def⟩ : ∃ r : ℤ, r = round ((k2 : ℝ) / ((p2 : ℝ) ^ 2)) := ⟨_, rfl⟩
  obtain ⟨j1, hj1_def⟩ : ∃ j : ℤ, j = (k1 : ℤ) - r1 * ((p1 : ℤ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨j2, hj2_def⟩ : ∃ j : ℤ, j = (k2 : ℤ) - r2 * ((p2 : ℤ) ^ 2) := ⟨_, rfl⟩
  have hj1_eq : (k1 : ℝ) / ((p1 : ℝ) ^ 2) - (r1 : ℝ) = (j1 : ℝ) / ((p1 : ℝ) ^ 2) := by
    rw [hj1_def]; push_cast; field_simp [hp1_pos.ne']
  have hj2_eq : (k2 : ℝ) / ((p2 : ℝ) ^ 2) - (r2 : ℝ) = (j2 : ℝ) / ((p2 : ℝ) ^ 2) := by
    rw [hj2_def]; push_cast; field_simp [hp2_pos.ne']
  have hj1_ne : j1 ≠ 0 := by
    intro h0
    have hdiv : ((p1 : ℤ) ^ 2) ∣ (k1 : ℤ) := ⟨r1, by linarith⟩
    have hdivN : p1 ^ 2 ∣ k1 := by exact_mod_cast hdiv
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk1_ne) hdivN
    omega
  have hd1' : |(k1 : ℝ) / ((p1 : ℝ) ^ 2) - (r1 : ℝ)| ≤ D := by rw [hr1_def]; exact hd1
  have hd2' : |(k2 : ℝ) / ((p2 : ℝ) ^ 2) - (r2 : ℝ)| ≤ D := by rw [hr2_def]; exact hd2
  have hj1_lt : |j1| < (p1 : ℤ) := by
    have habs : |(j1 : ℝ)| / ((p1 : ℝ) ^ 2) ≤ D := by
      have h1 : |(j1 : ℝ) / ((p1 : ℝ) ^ 2)| ≤ D := by rw [← hj1_eq]; exact hd1'
      rwa [abs_div, abs_of_pos (show (0 : ℝ) < (p1 : ℝ) ^ 2 by positivity)] at h1
    have hle : |(j1 : ℝ)| ≤ (p1 : ℝ) ^ 2 * D := (div_le_iff₀' (by positivity)).mp habs
    have hltR : |(j1 : ℝ)| < (p1 : ℝ) := by
      nlinarith [show (p1 : ℝ) ^ 2 * D = (p1 : ℝ) * ((p1 : ℝ) * D) by ring]
    exact_mod_cast (show ((|j1| : ℤ) : ℝ) < (p1 : ℝ) by simpa [Int.cast_abs] using hltR)
  have hdiff_small : |(j1 : ℝ) / ((p1 : ℝ) ^ 2) - (j2 : ℝ) / ((p2 : ℝ) ^ 2)| ≤ 1 / 4 := by
    have hD_le18 : D ≤ 1 / 8 := by
      have hp1_2 : (2 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hpr1.two_le
      nlinarith
    calc |(j1 : ℝ) / ((p1 : ℝ) ^ 2) - (j2 : ℝ) / ((p2 : ℝ) ^ 2)|
        ≤ |(j1 : ℝ) / ((p1 : ℝ) ^ 2)| + |(j2 : ℝ) / ((p2 : ℝ) ^ 2)| := abs_sub _ _
      _ ≤ D + D := by rw [← hj1_eq, ← hj2_eq]; exact add_le_add hd1' hd2'
      _ ≤ 1 / 4 := by linarith
  have hdist_eq : distToInt ((k1 : ℝ) / ((p1 : ℝ) ^ 2) - (k2 : ℝ) / ((p2 : ℝ) ^ 2)) =
      |(j1 : ℝ) / ((p1 : ℝ) ^ 2) - (j2 : ℝ) / ((p2 : ℝ) ^ 2)| := by
    have hshift : (k1 : ℝ) / ((p1 : ℝ) ^ 2) - (k2 : ℝ) / ((p2 : ℝ) ^ 2) =
        ((j1 : ℝ) / ((p1 : ℝ) ^ 2) - (j2 : ℝ) / ((p2 : ℝ) ^ 2)) + ((r1 - r2 : ℤ) : ℝ) := by
      push_cast; linarith [hj1_eq, hj2_eq]
    rw [hshift]
    exact distToInt_add_int_of_abs_lt_half (r1 - r2) (by linarith [hdiff_small])
  rw [hdist_eq]
  have hnum_ne : j1 * ((p2 : ℤ) ^ 2) - j2 * ((p1 : ℤ) ^ 2) ≠ 0 := by
    intro h0
    have heq : j1 * ((p2 : ℤ) ^ 2) = j2 * ((p1 : ℤ) ^ 2) := sub_eq_zero.mp h0
    by_cases hp_eq : p1 = p2
    · subst hp_eq
      have hp1Z : ((p1 : ℤ) ^ 2) ≠ 0 := by
        have : (0 : ℤ) < (p1 : ℤ) := by exact_mod_cast hpr1.pos
        positivity
      have hj_eq : j1 = j2 := mul_right_cancel₀ hp1Z heq
      have hk_mod : ((k1 : ℤ) - (k2 : ℤ)) = (r1 - r2) * ((p1 : ℤ) ^ 2) := by
        rw [sub_mul]; linarith
      have hr_eq : r1 = r2 := by
        have hlt1 : (k1 : ℤ) < (p1 : ℤ) ^ 2 := by exact_mod_cast hk1_lt
        have hlt2 : (k2 : ℤ) < (p1 : ℤ) ^ 2 := by exact_mod_cast hk2_lt
        have hp2_nn : (0 : ℤ) ≤ (p1 : ℤ) ^ 2 := sq_nonneg _
        rcases lt_trichotomy r1 r2 with hlt | heqr | hgt
        · have h1 : r1 - r2 ≤ -1 := by omega
          have h2 := mul_le_mul_of_nonneg_right h1 hp2_nn
          omega
        · exact heqr
        · have h1 : 1 ≤ r1 - r2 := by omega
          have h2 := mul_le_mul_of_nonneg_right h1 hp2_nn
          omega
      have hk_eq : k1 = k2 := by
        have : (k1 : ℤ) = (k2 : ℤ) := by rw [hr_eq] at hk_mod; linarith
        exact_mod_cast this
      exact hne (Sigma.ext rfl (heq_of_eq hk_eq))
    · have hp1_dvd : (p1 : ℤ) ∣ j1 * ((p2 : ℤ) ^ 2) := by
        rw [heq]; exact ⟨j2 * (p1 : ℤ), by ring⟩
      have hprime1 : Prime (p1 : ℤ) := Nat.prime_iff_prime_int.mp hpr1
      rcases hprime1.dvd_or_dvd hp1_dvd with hdvd_j1 | hdvd_p2
      · rcases hdvd_j1 with ⟨c, hc⟩
        have hc0 : 1 ≤ |c| := Int.one_le_abs (fun h => by simp [h] at hc; exact hj1_ne hc)
        have hp1_posZ : (0 : ℤ) < (p1 : ℤ) := by exact_mod_cast hpr1.pos
        have hle : (p1 : ℤ) ≤ |j1| := by
          rw [hc, abs_mul, abs_of_pos hp1_posZ]
          nlinarith
        linarith
      · have hdvd_p2' : (p1 : ℤ) ∣ (p2 : ℤ) := hprime1.dvd_of_dvd_pow hdvd_p2
        have hdvdN : p1 ∣ p2 := by exact_mod_cast hdvd_p2'
        exact hp_eq ((hpr2.eq_one_or_self_of_dvd p1 hdvdN).resolve_left hpr1.ne_one)
  have hnum_ge : (1 : ℝ) ≤ |(j1 : ℝ) * ((p2 : ℝ) ^ 2) - (j2 : ℝ) * ((p1 : ℝ) ^ 2)| := by
    have h1 : (1 : ℤ) ≤ |j1 * ((p2 : ℤ) ^ 2) - j2 * ((p1 : ℤ) ^ 2)| := Int.one_le_abs hnum_ne
    have h2 : ((1 : ℤ) : ℝ) ≤ (|j1 * ((p2 : ℤ) ^ 2) - j2 * ((p1 : ℤ) ^ 2)| : ℝ) := by
      exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  have hden_le : (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 ≤ (X : ℝ) := by
    calc (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2
        ≤ ((X : ℝ) ^ b) ^ 2 * ((X : ℝ) ^ b) ^ 2 := by gcongr
      _ = (X : ℝ) ^ (4 * b) := by
          simp only [← Real.rpow_natCast ((X : ℝ) ^ b), ← Real.rpow_mul hXpos.le,
            ← Real.rpow_add hXpos]
          congr 1; push_cast; ring
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = (X : ℝ) := Real.rpow_one _
  have hrew : (j1 : ℝ) / ((p1 : ℝ) ^ 2) - (j2 : ℝ) / ((p2 : ℝ) ^ 2) =
      ((j1 : ℝ) * ((p2 : ℝ) ^ 2) - (j2 : ℝ) * ((p1 : ℝ) ^ 2)) /
        ((p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2) := by
    field_simp [hp1_pos.ne', hp2_pos.ne']
  rw [hrew, abs_div, abs_of_pos (show (0 : ℝ) < (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 by positivity)]
  calc 1 / (X : ℝ) ≤ 1 / ((p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2) := by gcongr
    _ ≤ |(j1 : ℝ) * ((p2 : ℝ) ^ 2) - (j2 : ℝ) * ((p1 : ℝ) ^ 2)| /
          ((p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2) := by gcongr

/-- Centered Fourier `L^2` bound for Lemma 2.1. -/
lemma separated_blocks_centered {X K m : ℕ} {b ε η : ℝ} {P : Finset ℕ}
    (U_plus : ℤ → ℝ)
    (hX16 : 16 ≤ X) (hK_pos : 1 ≤ K) (hm_ge : 4 ≤ m)
    (hb : b ≤ 1 / 4) (hη_sub : η - b - ε = ε)
    (hK_exp : 2 * b + 1 ≤ 2 * (K : ℝ) * ε)
    (hXD : (X : ℝ) ^ (b + ε - η) ≤ 1 / 8)
    (hH_le_X : K * m ≤ X) (hH_ge : (X : ℝ) ^ η / 2 ≤ ((K * m : ℕ) : ℝ))
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ (X : ℝ) ^ b)
    (hUp_nn : ∀ n : ℤ, 0 ≤ U_plus n) (hUp_le1 : ∀ n : ℤ, U_plus n ≤ 1) :
    let H := K * m
    let J := Finset.Icc ((X : ℤ) - (H : ℤ)) (2 * (X : ℤ) + (H : ℤ))
    let G_H : ℤ → ℝ := fun n =>
      ((m : ℝ) ^ (2 * K))⁻¹ * ∑ ω : ShiftIdx K m, ∑ p ∈ P, Ap p (n + shiftVal ω)
    let lam : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
    ∑ n ∈ J, U_plus n * (G_H n - lam) ≤
      20 * (X : ℝ) ^ (1 - ε / 2) + 4 * ((2 * (K : ℝ)) ^ (2 * K)) := by
  intro H J G_H lam
  classical
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by
    have : 0 < H := Nat.mul_pos hK_pos (by omega)
    exact_mod_cast this
  set D : ℝ := (X : ℝ) ^ ε / (H : ℝ)
  have hD_pos : 0 < D := div_pos (Real.rpow_pos_of_pos hXpos ε) hH_pos
  have hD_le : D ≤ 2 * (X : ℝ) ^ (ε - η) := by
    have hrew : (X : ℝ) ^ (ε - η) = (X : ℝ) ^ ε / (X : ℝ) ^ η := Real.rpow_sub hXpos ε η
    rw [hrew, div_le_iff₀ hH_pos]
    have hpos_eps : 0 < (X : ℝ) ^ ε := Real.rpow_pos_of_pos hXpos ε
    have hpos_eta : 0 < (X : ℝ) ^ η := Real.rpow_pos_of_pos hXpos η
    have hmul : 2 * ((X : ℝ) ^ ε / (X : ℝ) ^ η) * (H : ℝ) =
        (X : ℝ) ^ ε * (2 * (H : ℝ) / (X : ℝ) ^ η) := by ring
    rw [hmul]
    have hge1 : 1 ≤ 2 * (H : ℝ) / (X : ℝ) ^ η := by
      rw [one_le_div hpos_eta]; linarith
    nlinarith
  let kerHat : ℝ → ℝ := fun t =>
    (‖∑ k ∈ Finset.range m, eC ((k : ℝ) * t)‖ / (m : ℝ)) ^ (2 * K)
  have hkerHat_0 : kerHat 0 = 1 := by
    simp only [kerHat, mul_zero]
    have h0 : eC 0 = 1 := by simpa using eC_int 0
    simp only [h0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Complex.norm_natCast, div_self hm_pos.ne', one_pow]
  have hkerHat_le1 : ∀ t : ℝ, kerHat t ≤ 1 := by
    intro t
    have h1 := (norm_sum_eC_range_le (m := m) (by omega) t).1
    have h2 : ‖∑ k ∈ Finset.range m, eC ((k : ℝ) * t)‖ / (m : ℝ) ≤ 1 :=
      (div_le_one hm_pos).mpr h1
    exact pow_le_one₀ (div_nonneg (norm_nonneg _) hm_pos.le) h2
  have hkerHat_nn : ∀ t : ℝ, 0 ≤ kerHat t := fun _ =>
    pow_nonneg (div_nonneg (norm_nonneg _) hm_pos.le) _
  have hGH_fourier : ∀ n : ℤ,
      ((G_H n - lam : ℝ) : ℂ) =
        ∑ p ∈ P, ∑ k ∈ (Finset.range (p ^ 2)).erase 0,
          ApHat p k * (kerHat ((k : ℝ) / ((p : ℝ) ^ 2)) : ℂ) *
            eC ((k : ℝ) * (n : ℝ) / ((p : ℝ) ^ 2)) := by
    intro n
    have hGH_c : ((G_H n : ℝ) : ℂ) =
        ∑ p ∈ P, ∑ k ∈ Finset.range (p ^ 2),
          ApHat p k * (kerHat ((k : ℝ) / ((p : ℝ) ^ 2)) : ℂ) *
            eC ((k : ℝ) * (n : ℝ) / ((p : ℝ) ^ 2)) := by
      simp only [G_H, Complex.ofReal_mul, Complex.ofReal_sum]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp2 : 2 ≤ p := (hP p hp).1.two_le
      have hterm : ∀ ω : ShiftIdx K m,
          (Ap p (n + shiftVal ω) : ℂ) =
            ∑ k ∈ Finset.range (p ^ 2),
              (ApHat p k * eC ((k : ℝ) * (n : ℝ) / ((p : ℝ) ^ 2))) *
                eC ((shiftVal ω : ℝ) * ((k : ℝ) / ((p : ℝ) ^ 2))) := by
        intro ω
        rw [Ap_fourier hp2]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, ← eC_add]
        congr 2; push_cast; ring
      simp_rw [hterm]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, sum_eC_shiftVal]
      simp only [kerHat]
      push_cast
      have hpow_eq : ((‖∑ j ∈ Finset.range m,
          eC ((j : ℝ) * ((k : ℝ) / ((p : ℝ) ^ 2)))‖ : ℂ) ^ 2) ^ K *
          (((m : ℂ) ^ (2 * K))⁻¹) =
          (‖∑ j ∈ Finset.range m,
            eC ((j : ℝ) * ((k : ℝ) / ((p : ℝ) ^ 2)))‖ / (m : ℂ)) ^ (2 * K) := by
        rw [← pow_mul]
        conv_rhs => rw [div_pow, div_eq_mul_inv]
      calc ((m : ℂ) ^ (2 * K))⁻¹ *
            (ApHat p k * eC ((k : ℝ) * (n : ℝ) / ((p : ℝ) ^ 2)) *
              (‖∑ j ∈ Finset.range m, eC ((j : ℝ) * ((k : ℝ) / ((p : ℝ) ^ 2)))‖ ^ 2) ^ K)
          = ApHat p k *
              (((‖∑ j ∈ Finset.range m, eC ((j : ℝ) * ((k : ℝ) / ((p : ℝ) ^ 2)))‖ : ℂ) ^ 2) ^ K *
                ((m : ℂ) ^ (2 * K))⁻¹) *
              eC ((k : ℝ) * (n : ℝ) / ((p : ℝ) ^ 2)) := by ring
        _ = _ := by rw [hpow_eq]
    rw [Complex.ofReal_sub, hGH_c]
    simp only [lam, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (hP p hp).1.one_le
    have h0mem : 0 ∈ Finset.range (p ^ 2) := Finset.mem_range.mpr (by positivity)
    rw [← Finset.add_sum_erase _ _ h0mem]
    have h0term : ApHat p 0 * (kerHat ((0 : ℕ) / ((p : ℝ) ^ 2)) : ℂ) *
        eC ((0 : ℕ) * (n : ℝ) / ((p : ℝ) ^ 2)) = (1 : ℂ) / (p : ℂ) := by
      simp only [Nat.cast_zero, zero_mul, zero_div, hkerHat_0, Complex.ofReal_one, mul_one,
        ApHat_zero hp1]
      have h0 : eC 0 = 1 := by simpa using eC_int 0
      rw [h0, mul_one]
    rw [h0term, add_sub_cancel_left]
  let nearSet : Finset (Σ _ : ℕ, ℕ) :=
    P.sigma (fun p => ((Finset.range (p ^ 2)).erase 0).filter
      (fun k : ℕ => distToInt ((k : ℝ) / ((p : ℝ) ^ 2)) ≤ D))
  let nearFn : ℤ → ℂ := fun n =>
    ∑ x ∈ nearSet,
      (ApHat x.1 x.2 * (kerHat ((x.2 : ℝ) / ((x.1 : ℝ) ^ 2)) : ℂ)) *
        eC ((n : ℝ) * ((x.2 : ℝ) / ((x.1 : ℝ) ^ 2)))
  let farFn : ℤ → ℂ := fun n =>
    ∑ p ∈ P, ∑ k ∈ ((Finset.range (p ^ 2)).erase 0).filter
      (fun k : ℕ => D < distToInt ((k : ℝ) / ((p : ℝ) ^ 2))),
      ApHat p k * (kerHat ((k : ℝ) / ((p : ℝ) ^ 2)) : ℂ) *
        eC ((k : ℝ) * (n : ℝ) / ((p : ℝ) ^ 2))
  have hsplit_GH : ∀ n : ℤ, ((G_H n - lam : ℝ) : ℂ) = nearFn n + farFn n := by
    intro n
    rw [hGH_fourier n]
    have hnear_eq : nearFn n =
        ∑ p ∈ P, ∑ k ∈ ((Finset.range (p ^ 2)).erase 0).filter
          (fun k : ℕ => distToInt ((k : ℝ) / ((p : ℝ) ^ 2)) ≤ D),
          ApHat p k * (kerHat ((k : ℝ) / ((p : ℝ) ^ 2)) : ℂ) *
            eC ((k : ℝ) * (n : ℝ) / ((p : ℝ) ^ 2)) := by
      simp only [nearFn, nearSet, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
      congr 2; ring
    rw [hnear_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := Finset.sum_filter_add_sum_filter_not ((Finset.range (p ^ 2)).erase 0)
      (fun k : ℕ => distToInt ((k : ℝ) / ((p : ℝ) ^ 2)) ≤ D)
      (fun k : ℕ => ApHat p k * (kerHat ((k : ℝ) / ((p : ℝ) ^ 2)) : ℂ) *
        eC ((k : ℝ) * (n : ℝ) / ((p : ℝ) ^ 2)))
    simpa only [not_le] using this.symm
  have hfar_bound : ∀ n : ℤ, ‖farFn n‖ ≤ ((2 * (K : ℝ)) ^ (2 * K)) / (X : ℝ) := by
    intro n
    have hker_far : ∀ t : ℝ, D < distToInt t →
        kerHat t ≤ ((2 * (K : ℝ)) / (X : ℝ) ^ ε) ^ (2 * K) := by
      intro t ht
      have ht_pos : 0 < distToInt t := lt_trans hD_pos ht
      have h1 := (norm_sum_eC_range_le (m := m) (by omega) t).2 ht_pos
      have h2 : ‖∑ k ∈ Finset.range m, eC ((k : ℝ) * t)‖ / (m : ℝ) ≤
          (2 * (K : ℝ)) / (X : ℝ) ^ ε := by
        have hmD : (m : ℝ) * D = (X : ℝ) ^ ε / (K : ℝ) := by
          simp only [D, H, Nat.cast_mul]
          field_simp [hm_pos.ne', show (K : ℝ) ≠ 0 by positivity]
        calc ‖∑ k ∈ Finset.range m, eC ((k : ℝ) * t)‖ / (m : ℝ)
            ≤ (1 / (2 * distToInt t)) / (m : ℝ) := by gcongr
          _ ≤ (1 / (2 * D)) / (m : ℝ) := by gcongr
          _ = 1 / (2 * ((m : ℝ) * D)) := by ring
          _ = (K : ℝ) / (2 * (X : ℝ) ^ ε) := by
            rw [hmD]; field_simp [show (K : ℝ) ≠ 0 by positivity]
          _ ≤ (2 * (K : ℝ)) / (X : ℝ) ^ ε := by
              gcongr
              · linarith
              · linarith [Real.rpow_pos_of_pos hXpos ε]
      exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hm_pos.le) h2 (2 * K)
    calc ‖farFn n‖
        ≤ ∑ p ∈ P, ∑ k ∈ ((Finset.range (p ^ 2)).erase 0).filter
            (fun k : ℕ => D < distToInt ((k : ℝ) / ((p : ℝ) ^ 2))),
            ‖ApHat p k * (kerHat ((k : ℝ) / ((p : ℝ) ^ 2)) : ℂ) *
              eC ((k : ℝ) * (n : ℝ) / ((p : ℝ) ^ 2))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ p ∈ P, (p : ℝ) * ((2 * (K : ℝ)) / (X : ℝ) ^ ε) ^ (2 * K) := by
          apply Finset.sum_le_sum; intro p hp
          have hp1 : 1 ≤ p := (hP p hp).1.one_le
          have hcard_le : (((Finset.range (p ^ 2)).erase 0).filter
              (fun k : ℕ => D < distToInt ((k : ℝ) / ((p : ℝ) ^ 2)))).card ≤ p ^ 2 := by
            calc _ ≤ ((Finset.range (p ^ 2)).erase 0).card := Finset.card_filter_le _ _
              _ ≤ (Finset.range (p ^ 2)).card := Finset.card_erase_le
              _ = p ^ 2 := Finset.card_range _
          calc _ ≤ ∑ _k ∈ ((Finset.range (p ^ 2)).erase 0).filter
                  (fun k : ℕ => D < distToInt ((k : ℝ) / ((p : ℝ) ^ 2))),
                  (1 / (p : ℝ)) * ((2 * (K : ℝ)) / (X : ℝ) ^ ε) ^ (2 * K) := by
                apply Finset.sum_le_sum; intro k hk
                rw [norm_mul, norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (hkerHat_nn _)]
                exact mul_le_mul (norm_ApHat_le hp1 k)
                  (hker_far _ (Finset.mem_filter.mp hk).2) (hkerHat_nn _) (by positivity)
            _ ≤ ((p ^ 2 : ℕ) : ℝ) * ((1 / (p : ℝ)) * ((2 * (K : ℝ)) / (X : ℝ) ^ ε) ^ (2 * K)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                gcongr
            _ = (p : ℝ) * ((2 * (K : ℝ)) / (X : ℝ) ^ ε) ^ (2 * K) := by
                push_cast; field_simp [show (p : ℝ) ≠ 0 by positivity]
      _ ≤ (X : ℝ) ^ (2 * b) * ((2 * (K : ℝ)) / (X : ℝ) ^ ε) ^ (2 * K) := by
          rw [← Finset.sum_mul]
          have hPcard : (P.card : ℝ) ≤ (X : ℝ) ^ b := by
            have hsub : P ⊆ Finset.Icc 1 ⌊(X : ℝ) ^ b⌋₊ := by
              intro p hp; exact Finset.mem_Icc.mpr ⟨(hP p hp).1.one_le, Nat.le_floor (hP p hp).2⟩
            have hc : P.card ≤ ⌊(X : ℝ) ^ b⌋₊ := by
              calc P.card ≤ (Finset.Icc 1 ⌊(X : ℝ) ^ b⌋₊).card := Finset.card_le_card hsub
                _ = ⌊(X : ℝ) ^ b⌋₊ := by simp
            exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
          have hsumP : ∑ p ∈ P, (p : ℝ) ≤ (X : ℝ) ^ (2 * b) := by
            calc ∑ p ∈ P, (p : ℝ) ≤ ∑ _p ∈ P, (X : ℝ) ^ b :=
                  Finset.sum_le_sum fun p hp => (hP p hp).2
              _ = (P.card : ℝ) * (X : ℝ) ^ b := by simp
              _ ≤ (X : ℝ) ^ b * (X : ℝ) ^ b := by gcongr
              _ = (X : ℝ) ^ (2 * b) := by rw [← Real.rpow_add hXpos]; congr 1; ring
          gcongr
      _ ≤ ((2 * (K : ℝ)) ^ (2 * K)) / (X : ℝ) := by
          rw [div_pow, ← Real.rpow_natCast ((X : ℝ) ^ ε), ← Real.rpow_mul hXpos.le]
          have h1 : (X : ℝ) ^ (2 * b) * ((2 * (K : ℝ)) ^ (2 * K) / (X : ℝ) ^ (ε * (2 * K : ℕ))) =
              (2 * (K : ℝ)) ^ (2 * K) * (X : ℝ) ^ (2 * b - ε * (2 * K : ℕ)) := by
            rw [Real.rpow_sub hXpos]; ring
          rw [h1, div_eq_mul_inv, ← Real.rpow_neg_one]
          gcongr
          push_cast; linarith
  have hnear_sep : ∀ x ∈ nearSet, ∀ y ∈ nearSet, x ≠ y →
      1 / (X : ℝ) ≤ distToInt ((x.2 : ℝ) / ((x.1 : ℝ) ^ 2) - (y.2 : ℝ) / ((y.1 : ℝ) ^ 2)) := by
    rintro ⟨p1, k1⟩ hx ⟨p2, k2⟩ hy hxy
    simp only [nearSet, Finset.mem_sigma, Finset.mem_filter,
      Finset.mem_erase, Finset.mem_range] at hx hy
    rcases hx with ⟨hp1, ⟨hk1_ne, hk1_lt⟩, hd1⟩
    rcases hy with ⟨hp2, ⟨hk2_ne, hk2_lt⟩, hd2⟩
    have hD_small : ∀ p ∈ P, (p : ℝ) * D ≤ 1 / 4 := by
      intro p hp
      have hp_le := (hP p hp).2
      calc (p : ℝ) * D ≤ (X : ℝ) ^ b * (2 * (X : ℝ) ^ (ε - η)) := by gcongr
        _ = 2 * (X : ℝ) ^ (b + ε - η) := by
            rw [mul_left_comm, ← Real.rpow_add hXpos]; congr 2; ring
        _ ≤ 1 / 4 := by linarith
    exact near_freq_sep hX1 hb (hP p1 hp1).1 (hP p2 hp2).1 (hP p1 hp1).2 (hP p2 hp2).2
      (hD_small p1 hp1) hk1_ne hk1_lt hk2_lt hd1 hd2 hxy
  have hnear_mass : ∑ x ∈ nearSet,
        ‖ApHat x.1 x.2 * (kerHat ((x.2 : ℝ) / ((x.1 : ℝ) ^ 2)) : ℂ)‖ ^ 2 ≤
      4 * (X : ℝ) ^ (-ε) := by
    rw [show ∑ x ∈ nearSet, ‖ApHat x.1 x.2 * (kerHat ((x.2 : ℝ) / ((x.1 : ℝ) ^ 2)) : ℂ)‖ ^ 2 =
        ∑ p ∈ P, ∑ k ∈ ((Finset.range (p ^ 2)).erase 0).filter
          (fun k : ℕ => distToInt ((k : ℝ) / ((p : ℝ) ^ 2)) ≤ D),
          ‖ApHat p k * (kerHat ((k : ℝ) / ((p : ℝ) ^ 2)) : ℂ)‖ ^ 2 by
      simp only [nearSet, Finset.sum_sigma]]
    have hcard_near : ∀ p ∈ P,
        ((((Finset.range (p ^ 2)).erase 0).filter
          (fun k : ℕ => distToInt ((k : ℝ) / ((p : ℝ) ^ 2)) ≤ D)).card : ℝ) ≤
        2 * (p : ℝ) ^ 2 * D := by
      intro p hp
      have hpr := (hP p hp).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      set F := ((Finset.range (p ^ 2)).erase 0).filter
        (fun k : ℕ => distToInt ((k : ℝ) / ((p : ℝ) ^ 2)) ≤ D)
      have hsub : F ⊆ Finset.Icc 1 ⌊(p : ℝ) ^ 2 * D⌋₊ ∪
          Finset.Icc (p ^ 2 - ⌊(p : ℝ) ^ 2 * D⌋₊) (p ^ 2 - 1) := by
        intro k hk
        simp only [F, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hk
        rcases hk with ⟨⟨hk0, hklt⟩, hd⟩
        have hk_posN : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hk_pos : (0 : ℝ) < (k : ℝ) / ((p : ℝ) ^ 2) := by positivity
        have hk_lt1 : (k : ℝ) / ((p : ℝ) ^ 2) < 1 := by
          rw [div_lt_one (by positivity)]; exact_mod_cast hklt
        have hr_01 : round ((k : ℝ) / ((p : ℝ) ^ 2)) = 0 ∨ round ((k : ℝ) / ((p : ℝ) ^ 2)) = 1 := by
          have habs := abs_sub_round ((k : ℝ) / ((p : ℝ) ^ 2))
          rw [abs_le] at habs
          have h1 : (-1 : ℝ) < (round ((k : ℝ) / ((p : ℝ) ^ 2)) : ℝ) := by linarith
          have h2 : (round ((k : ℝ) / ((p : ℝ) ^ 2)) : ℝ) < 2 := by linarith
          have h1Z : (-1 : ℤ) < round ((k : ℝ) / ((p : ℝ) ^ 2)) := by exact_mod_cast h1
          have h2Z : round ((k : ℝ) / ((p : ℝ) ^ 2)) < 2 := by exact_mod_cast h2
          omega
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
        rcases hr_01 with hr0 | hr1
        · left
          simp only [distToInt, hr0, Int.cast_zero, sub_zero, abs_of_pos hk_pos] at hd
          have hk_le : (k : ℝ) ≤ (p : ℝ) ^ 2 * D := (div_le_iff₀' (by positivity)).mp hd
          exact ⟨by omega, Nat.le_floor hk_le⟩
        · right
          simp only [distToInt, hr1, Int.cast_one] at hd
          have hneg : (k : ℝ) / ((p : ℝ) ^ 2) - 1 < 0 := by linarith
          rw [abs_of_neg hneg] at hd
          have h1 : ((p ^ 2 - k : ℕ) : ℝ) ≤ (p : ℝ) ^ 2 * D := by
            rw [Nat.cast_sub hklt.le, Nat.cast_pow]
            have hsub_le_D : 1 - (k : ℝ) / ((p : ℝ) ^ 2) ≤ D := by linarith
            have hmul := mul_le_mul_of_nonneg_left hsub_le_D
              (show (0 : ℝ) ≤ (p : ℝ) ^ 2 by positivity)
            have hrew : (p : ℝ) ^ 2 * (1 - (k : ℝ) / ((p : ℝ) ^ 2)) = (p : ℝ) ^ 2 - (k : ℝ) := by
              field_simp [hp_pos.ne']
            linarith
          have hsub_le : p ^ 2 - k ≤ ⌊(p : ℝ) ^ 2 * D⌋₊ := Nat.le_floor h1
          exact ⟨by omega, by omega⟩
      have hcard_nat : F.card ≤ 2 * ⌊(p : ℝ) ^ 2 * D⌋₊ := by
        have hp2_1 : 1 ≤ p ^ 2 := by nlinarith [hpr.two_le]
        calc F.card ≤ (Finset.Icc 1 ⌊(p : ℝ) ^ 2 * D⌋₊ ∪
                Finset.Icc (p ^ 2 - ⌊(p : ℝ) ^ 2 * D⌋₊) (p ^ 2 - 1)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 ⌊(p : ℝ) ^ 2 * D⌋₊).card +
                (Finset.Icc (p ^ 2 - ⌊(p : ℝ) ^ 2 * D⌋₊) (p ^ 2 - 1)).card :=
              Finset.card_union_le _ _
          _ ≤ ⌊(p : ℝ) ^ 2 * D⌋₊ + ⌊(p : ℝ) ^ 2 * D⌋₊ := by
              simp only [Nat.card_Icc]; omega
          _ = 2 * ⌊(p : ℝ) ^ 2 * D⌋₊ := by omega
      have hfl : (⌊(p : ℝ) ^ 2 * D⌋₊ : ℝ) ≤ (p : ℝ) ^ 2 * D := Nat.floor_le (by positivity)
      have hcR : (F.card : ℝ) ≤ 2 * (⌊(p : ℝ) ^ 2 * D⌋₊ : ℝ) := by exact_mod_cast hcard_nat
      linarith
    have hPcard : (P.card : ℝ) ≤ (X : ℝ) ^ b := by
      have hsub : P ⊆ Finset.Icc 1 ⌊(X : ℝ) ^ b⌋₊ := by
        intro p hp; exact Finset.mem_Icc.mpr ⟨(hP p hp).1.one_le, Nat.le_floor (hP p hp).2⟩
      have hc : P.card ≤ ⌊(X : ℝ) ^ b⌋₊ := by
        calc P.card ≤ (Finset.Icc 1 ⌊(X : ℝ) ^ b⌋₊).card := Finset.card_le_card hsub
          _ = ⌊(X : ℝ) ^ b⌋₊ := by simp
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
    calc ∑ p ∈ P, ∑ k ∈ ((Finset.range (p ^ 2)).erase 0).filter
            (fun k : ℕ => distToInt ((k : ℝ) / ((p : ℝ) ^ 2)) ≤ D),
            ‖ApHat p k * (kerHat ((k : ℝ) / ((p : ℝ) ^ 2)) : ℂ)‖ ^ 2
        ≤ ∑ p ∈ P, (2 * (p : ℝ) ^ 2 * D) * (1 / (p : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum; intro p hp
          have hp1 : 1 ≤ p := (hP p hp).1.one_le
          calc _ ≤ ∑ _k ∈ ((Finset.range (p ^ 2)).erase 0).filter
                  (fun k : ℕ => distToInt ((k : ℝ) / ((p : ℝ) ^ 2)) ≤ D),
                  (1 / (p : ℝ)) ^ 2 := by
                apply Finset.sum_le_sum; intro k _
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hkerHat_nn _)]
                have h1 : ‖ApHat p k‖ * kerHat ((k : ℝ) / ((p : ℝ) ^ 2)) ≤ 1 / (p : ℝ) := by
                  calc _ ≤ (1 / (p : ℝ)) * 1 :=
                        mul_le_mul (norm_ApHat_le hp1 k) (hkerHat_le1 _)
                          (hkerHat_nn _) (by positivity)
                    _ = 1 / (p : ℝ) := mul_one _
                exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (hkerHat_nn _)) h1 2
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * (p : ℝ) ^ 2 * D) * (1 / (p : ℝ)) ^ 2 := by
                gcongr; exact hcard_near p hp
      _ = ∑ _p ∈ P, (2 * D) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
          field_simp [hp0]
      _ = (P.card : ℝ) * (2 * D) := by simp
      _ ≤ (X : ℝ) ^ b * (2 * (2 * (X : ℝ) ^ (ε - η))) := by gcongr
      _ = 4 * (X : ℝ) ^ (-ε) := by
          have : (X : ℝ) ^ b * (2 * (2 * (X : ℝ) ^ (ε - η))) =
              4 * ((X : ℝ) ^ b * (X : ℝ) ^ (ε - η)) := by ring
          rw [this, ← Real.rpow_add hXpos]
          congr 2; linarith
  have hnear_l2 : ∑ n ∈ J, ‖nearFn n‖ ^ 2 ≤ 52 * (X : ℝ) ^ (1 - ε) := by
    have hJsub : J ⊆ Finset.Icc (-(3 * X : ℕ) : ℤ) ((3 * X : ℕ) : ℤ) := by
      intro n hn
      simp only [J, Finset.mem_Icc] at hn ⊢
      push_cast; omega
    have hsep := separated_frequencies_l2 nearSet
      (fun x => (x.2 : ℝ) / ((x.1 : ℝ) ^ 2))
      (fun x => ApHat x.1 x.2 * (kerHat ((x.2 : ℝ) / ((x.1 : ℝ) ^ 2)) : ℂ))
      (show 0 < 1 / (X : ℝ) by positivity) hnear_sep (M := 3 * X) (by omega)
    have hcoeff : 4 * ((3 * X : ℕ) : ℝ) + 1 / (((3 * X : ℕ) : ℝ) * (1 / (X : ℝ)) ^ 2) ≤
        13 * (X : ℝ) := by
      push_cast
      have h1 : 1 / ((3 * (X : ℝ)) * (1 / (X : ℝ)) ^ 2) = (X : ℝ) / 3 := by
        field_simp [hXpos.ne']
      rw [h1]; linarith
    calc ∑ n ∈ J, ‖nearFn n‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc (-(3 * X : ℕ) : ℤ) ((3 * X : ℕ) : ℤ), ‖nearFn n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hJsub (fun _ _ _ => sq_nonneg _)
      _ ≤ (4 * ((3 * X : ℕ) : ℝ) + 1 / (((3 * X : ℕ) : ℝ) * (1 / (X : ℝ)) ^ 2)) *
            ∑ x ∈ nearSet, ‖ApHat x.1 x.2 * (kerHat ((x.2 : ℝ) / ((x.1 : ℝ) ^ 2)) : ℂ)‖ ^ 2 := hsep
      _ ≤ (13 * (X : ℝ)) * (4 * (X : ℝ) ^ (-ε)) :=
          mul_le_mul hcoeff hnear_mass (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 52 * (X : ℝ) ^ (1 - ε) := by
          have : (13 * (X : ℝ)) * (4 * (X : ℝ) ^ (-ε)) =
              52 * ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-ε)) := by
            rw [Real.rpow_one]; ring
          rw [this, ← Real.rpow_add hXpos, sub_eq_add_neg]
  have hJcard : (J.card : ℝ) ≤ 4 * (X : ℝ) := by
    have h1 : J.card ≤ 4 * X := by
      simp only [J, Int.card_Icc]; omega
    exact_mod_cast h1
  have hpt : ∀ n ∈ J, U_plus n * (G_H n - lam) ≤
      ‖nearFn n‖ + ((2 * (K : ℝ)) ^ (2 * K)) / (X : ℝ) := by
    intro n _
    have hnorm : |G_H n - lam| ≤ ‖nearFn n‖ + ‖farFn n‖ := by
      have h1 : |G_H n - lam| = ‖((G_H n - lam : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [h1, hsplit_GH n]
      exact norm_add_le _ _
    have hle1 : U_plus n * (G_H n - lam) ≤ |G_H n - lam| := by
      calc U_plus n * (G_H n - lam) ≤ U_plus n * |G_H n - lam| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (hUp_nn n)
        _ ≤ 1 * |G_H n - lam| := mul_le_mul_of_nonneg_right (hUp_le1 n) (abs_nonneg _)
        _ = |G_H n - lam| := one_mul _
    linarith [hfar_bound n]
  have hcs : ∑ n ∈ J, ‖nearFn n‖ ≤ 20 * (X : ℝ) ^ (1 - ε / 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun n => ‖nearFn n‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hsq
    have hprod : (J.card : ℝ) * ∑ n ∈ J, ‖nearFn n‖ ^ 2 ≤
        (20 * (X : ℝ) ^ (1 - ε / 2)) ^ 2 := by
      calc (J.card : ℝ) * ∑ n ∈ J, ‖nearFn n‖ ^ 2
          ≤ (4 * (X : ℝ)) * (52 * (X : ℝ) ^ (1 - ε)) :=
            mul_le_mul hJcard hnear_l2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = 208 * (X : ℝ) ^ (2 - ε) := by
            have : (4 * (X : ℝ)) * (52 * (X : ℝ) ^ (1 - ε)) =
                208 * ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (1 - ε)) := by
              rw [Real.rpow_one]; ring
            rw [this, ← Real.rpow_add hXpos]; congr 2; ring
        _ ≤ 400 * (X : ℝ) ^ (2 - ε) := by
            nlinarith [Real.rpow_pos_of_pos hXpos (2 - ε)]
        _ = (20 * (X : ℝ) ^ (1 - ε / 2)) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 - ε / 2)),
              ← Real.rpow_mul hXpos.le]
            congr 1; · norm_num
            · congr 1; push_cast; ring
    have hnn : 0 ≤ ∑ n ∈ J, ‖nearFn n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hnn2 : 0 ≤ 20 * (X : ℝ) ^ (1 - ε / 2) := by positivity
    nlinarith [hsq.trans hprod]
  calc ∑ n ∈ J, U_plus n * (G_H n - lam)
      ≤ ∑ n ∈ J, (‖nearFn n‖ + ((2 * (K : ℝ)) ^ (2 * K)) / (X : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = (∑ n ∈ J, ‖nearFn n‖) + (J.card : ℝ) * (((2 * (K : ℝ)) ^ (2 * K)) / (X : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 20 * (X : ℝ) ^ (1 - ε / 2) + (4 * (X : ℝ)) * (((2 * (K : ℝ)) ^ (2 * K)) / (X : ℝ)) := by
        gcongr
    _ = 20 * (X : ℝ) ^ (1 - ε / 2) + 4 * ((2 * (K : ℝ)) ^ (2 * K)) := by
        field_simp [hXpos.ne']

/-- Lemma 2.1 (Separated prime blocks, upper correlation bound). -/
lemma separated_prime_blocks {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1 / 4) (hbc : b < c) (hc : c ≤ 1 / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (P Q : Finset ℕ),
        (∀ p ∈ P, p.Prime ∧ (X : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) ^ b) →
        (∀ q ∈ Q, q.Prime ∧ (X : ℝ) ^ c ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Real.sqrt (X : ℝ)) →
        let I := Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))
        let U : ℤ → ℝ := fun n => if n ∈ I ∧ ∀ q ∈ Q, Ap q n = 0 then 1 else 0
        let G : ℤ → ℝ := fun n => ∑ p ∈ P, Ap p n
        let lam : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
        ∑ n ∈ I, G n * U n ≤ lam * (∑ n ∈ I, U n) + C * (X : ℝ) ^ (1 - δ) := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  set η : ℝ := (b + c) / 2
  set ε : ℝ := (η - b) / 2
  have hη_gt_b : b < η := by dsimp [η]; linarith
  have hη_lt_c : η < c := by dsimp [η]; linarith
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hη_sub : η - b - ε = ε := by dsimp [ε]; ring
  set K : ℕ := Nat.ceil ((2 * b + 1) / (2 * ε)) + 1
  have hK_pos : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK_exp : 2 * b + 1 ≤ 2 * (K : ℝ) * ε := by
    have h1 : (2 * b + 1) / (2 * ε) ≤ (Nat.ceil ((2 * b + 1) / (2 * ε)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (2 * b + 1) ≤ (Nat.ceil ((2 * b + 1) / (2 * ε)) : ℝ) * (2 * ε) :=
      (div_le_iff₀ (by positivity)).mp h1
    have hK_cast : (K : ℝ) = (Nat.ceil ((2 * b + 1) / (2 * ε)) : ℝ) + 1 := by
      simp [K]
    nlinarith
  set δ : ℝ := min (ε / 2) (c - η)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
  set C_lam : ℝ := Real.log (2 * b / a) + 50
  have hC_lam_pos : 0 < C_lam := by
    have : 1 ≤ 2 * b / a := by rw [one_le_div ha]; linarith
    have : 0 ≤ Real.log (2 * b / a) := Real.log_nonneg this
    linarith
  set C_far : ℝ := 4 * ((2 * (K : ℝ)) ^ (2 * K))
  set C_tot : ℝ := 12 * C_lam + 20 + C_far + 1
  refine ⟨δ, hδ_pos, C_tot, by positivity, ?_⟩
  have hev_a : ∀ᶠ X : ℕ in atTop, 4 ≤ (X : ℝ) ^ a := by
    have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ a) atTop atTop :=
      (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
    exact (tendsto_atTop.mp ht) 4
  have hev_m : ∀ᶠ X : ℕ in atTop, 4 * (K : ℝ) ≤ (X : ℝ) ^ η := by
    have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ η) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    exact (tendsto_atTop.mp ht) (4 * (K : ℝ))
  have hev_D : ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ (b + ε - η) ≤ 1 / 8 := by
    have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (b + ε - η)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(η - b - ε))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      exact (h1.comp tendsto_natCast_atTop_atTop).congr fun X => by dsimp; congr 1; ring
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (1 / 8) (by norm_num)
    exact eventually_atTop.mpr ⟨N, fun X hX => by
      have h := hN X hX
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)] at h
      linarith⟩
  have hev_c : ∀ᶠ X : ℕ in atTop, 4 ≤ (X : ℝ) ^ c ∧ 2 * (X : ℝ) ^ η < (X : ℝ) ^ c := by
    have ht1 : Tendsto (fun X : ℕ => (X : ℝ) ^ c) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    have ht2 : Tendsto (fun X : ℕ => (X : ℝ) ^ (c - η)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_atTop.mp ht1) 4, (tendsto_atTop.mp ht2) 3,
      eventually_ge_atTop 2] with X h1 h2 hX2
    refine ⟨h1, ?_⟩
    have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
    have hmul : (X : ℝ) ^ c = (X : ℝ) ^ η * (X : ℝ) ^ (c - η) := by
      rw [← Real.rpow_add hXpos]; congr 1; ring
    rw [hmul]
    have hpos : 0 < (X : ℝ) ^ η := Real.rpow_pos_of_pos hXpos _
    nlinarith
  have hev_X : ∀ᶠ X : ℕ in atTop, 16 ≤ X ∧ (X : ℝ) ^ η ≤ (X : ℝ) / 4 ∧
      (X : ℝ) ^ (1 - δ) ≥ 1 := by
    have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 - η)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 16, (tendsto_atTop.mp ht) 4] with X h16 h4
    have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    refine ⟨h16, ?_, ?_⟩
    · have hmul : (X : ℝ) = (X : ℝ) ^ η * (X : ℝ) ^ (1 - η) := by
        conv_lhs => rw [← Real.rpow_one (X : ℝ)]
        rw [← Real.rpow_add hXpos]; congr 1; ring
      have hpos : 0 < (X : ℝ) ^ η := Real.rpow_pos_of_pos hXpos _
      nlinarith
    · exact Real.one_le_rpow hX1 (by
        have : δ ≤ c - η := min_le_right _ _
        linarith)
  filter_upwards [hev_a, hev_m, hev_D, hev_c, hev_X] with X hXa hXm hXD hXc hX16
  obtain ⟨hX16_le, hXη_le, hXδ_ge⟩ := hX16
  intro P Q hP hQ I U G lam
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  set m : ℕ := ⌊(X : ℝ) ^ η / (K : ℝ)⌋₊
  have hm_ge : 4 ≤ m := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, le_div_iff₀ (by positivity)]
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set H : ℕ := K * m
  have hH_le : (H : ℝ) ≤ (X : ℝ) ^ η := by
    have h1 : (m : ℝ) ≤ (X : ℝ) ^ η / (K : ℝ) := Nat.floor_le (by positivity)
    have h2 : (K : ℝ) * (m : ℝ) ≤ (X : ℝ) ^ η := (le_div_iff₀' (by positivity)).mp h1
    simpa [H, Nat.cast_mul] using h2
  have hH_ge : (X : ℝ) ^ η / 2 ≤ (H : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ η / (K : ℝ))
    have h1 : (X : ℝ) ^ η / (K : ℝ) - 1 < (m : ℝ) := by linarith
    have h2 : (X : ℝ) ^ η - (K : ℝ) < (K : ℝ) * (m : ℝ) := by
      have := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < (K : ℝ) by positivity)
      have hrew : (K : ℝ) * ((X : ℝ) ^ η / (K : ℝ) - 1) = (X : ℝ) ^ η - (K : ℝ) := by
        field_simp [show (K : ℝ) ≠ 0 by positivity]
      linarith
    have hK_le : (K : ℝ) ≤ (X : ℝ) ^ η / 2 := by linarith
    have : (H : ℝ) = (K : ℝ) * (m : ℝ) := by simp [H]
    linarith
  have hH_le_X : H ≤ X := by
    have : (H : ℝ) ≤ (X : ℝ) := by linarith
    exact_mod_cast this
  set J : Finset ℤ := Finset.Icc ((X : ℤ) - (H : ℤ)) (2 * (X : ℤ) + (H : ℤ))
  let wNorm : ℝ := ((m : ℝ) ^ (2 * K))⁻¹
  let G_H : ℤ → ℝ := fun n => wNorm * ∑ ω : ShiftIdx K m, G (n + shiftVal ω)
  let U_plus : ℤ → ℝ := fun n =>
    if ∃ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), U (n + h) = 1 then 1 else 0
  have hG_nn : ∀ n : ℤ, 0 ≤ G n := fun n =>
    Finset.sum_nonneg fun p _ => by simp only [Ap]; split_ifs <;> norm_num
  have hUp_nn : ∀ n : ℤ, 0 ≤ U_plus n := fun n => by simp only [U_plus]; split_ifs <;> norm_num
  have hUp_le1 : ∀ n : ℤ, U_plus n ≤ 1 := fun n => by simp only [U_plus]; split_ifs <;> norm_num
  have hshift_cmp : ∑ n ∈ I, G n * U n ≤ ∑ n ∈ J, U_plus n * G_H n := by
    have hcard_ω : (Fintype.card (ShiftIdx K m) : ℝ) = (m : ℝ) ^ (2 * K) := by
      simp [ShiftIdx, Fintype.card_prod, Fintype.card_fin, ← pow_add, two_mul]
    have hper_ω : ∀ ω : ShiftIdx K m,
        ∑ n ∈ I, G n * U n ≤ ∑ n ∈ J, U_plus n * G (n + shiftVal ω) := by
      intro ω
      have hsh_le : |shiftVal ω| ≤ (H : ℤ) := abs_shiftVal_le ω
      have hsh_bounds : -(H : ℤ) ≤ shiftVal ω ∧ shiftVal ω ≤ (H : ℤ) := abs_le.mp hsh_le
      calc ∑ n ∈ I, G n * U n
          ≤ ∑ n ∈ I, G n * U_plus (n - shiftVal ω) := by
            apply Finset.sum_le_sum; intro n _
            apply mul_le_mul_of_nonneg_left _ (hG_nn n)
            simp only [U, U_plus]
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; apply h2
              refine ⟨shiftVal ω, Finset.mem_Icc.mpr hsh_bounds, ?_⟩
              rw [sub_add_cancel, if_pos h1]
            · norm_num
            · exact le_rfl
        _ = ∑ n' ∈ I.image (fun n => n - shiftVal ω), U_plus n' * G (n' + shiftVal ω) := by
            rw [Finset.sum_image (fun x _ y _ h => by omega)]
            refine Finset.sum_congr rfl fun n _ => by rw [sub_add_cancel, mul_comm]
        _ ≤ ∑ n' ∈ J, U_plus n' * G (n' + shiftVal ω) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro n' hn'
              rcases Finset.mem_image.mp hn' with ⟨n, hn, rfl⟩
              simp only [I, J, Finset.mem_Icc] at hn ⊢
              omega
            · intro n' _ _; exact mul_nonneg (hUp_nn n') (hG_nn _)
    have hsum_ω := Finset.sum_le_sum (s := (Finset.univ : Finset (ShiftIdx K m)))
      (fun ω _ => hper_ω ω)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_ω] at hsum_ω
    have hswap : ∑ ω : ShiftIdx K m, ∑ n ∈ J, U_plus n * G (n + shiftVal ω) =
        ((m : ℝ) ^ (2 * K)) * ∑ n ∈ J, U_plus n * G_H n := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [G_H, wNorm]
      rw [← Finset.mul_sum]
      have hm2k : (m : ℝ) ^ (2 * K) ≠ 0 := (pow_pos hm_pos _).ne'
      field_simp [hm2k]
    rw [hswap] at hsum_ω
    exact le_of_mul_le_mul_left hsum_ω (pow_pos hm_pos _)
  have hlam_le : lam ≤ C_lam := by
    have hsubP : P ⊆ (Nat.primesLE ⌊(X : ℝ) ^ b⌋₊).filter (fun p => ⌊(X : ℝ) ^ a / 2⌋₊ < p) := by
      intro p hp
      have ⟨hpr, hpa, hpb⟩ := hP p hp
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [Nat.primesLE, Nat.mem_primesBelow, Nat.lt_succ_iff]
        exact ⟨Nat.le_floor hpb, hpr⟩
      · have hlt : (X : ℝ) ^ a / 2 < (p : ℝ) := by linarith
        have hfl : (⌊(X : ℝ) ^ a / 2⌋₊ : ℝ) ≤ (X : ℝ) ^ a / 2 := Nat.floor_le (by positivity)
        have : (⌊(X : ℝ) ^ a / 2⌋₊ : ℝ) < (p : ℝ) := lt_of_le_of_lt hfl hlt
        exact_mod_cast this
    have ha2 : 2 ≤ (X : ℝ) ^ a / 2 := by linarith
    have hab2 : (X : ℝ) ^ a / 2 ≤ (X : ℝ) ^ b := by
      have : (X : ℝ) ^ a ≤ (X : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le hX1 hab
      linarith
    have hm2 := (abs_le.mp (mertens_second_diff ha2 hab2)).2
    have hlog2_gt : (33 : ℝ) / 50 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hloga_ge : Real.log ((X : ℝ) ^ a) / 2 ≤ Real.log ((X : ℝ) ^ a / 2) := by
      rw [Real.log_div (Real.rpow_pos_of_pos hXpos a).ne' (by norm_num)]
      have h1 : Real.log 4 ≤ Real.log ((X : ℝ) ^ a) := Real.log_le_log (by norm_num) hXa
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]; norm_num
      linarith
    have hlog_ratio : Real.log ((X : ℝ) ^ b) / Real.log ((X : ℝ) ^ a / 2) ≤ 2 * b / a := by
      have hpos_d : 0 < Real.log ((X : ℝ) ^ a / 2) := Real.log_pos (by linarith)
      rw [div_le_iff₀ hpos_d, Real.log_rpow hXpos]
      have h1 : (2 * b / a) * (Real.log ((X : ℝ) ^ a) / 2) = b * Real.log (X : ℝ) := by
        rw [Real.log_rpow hXpos]; field_simp [ha.ne']
      have h2 : 0 ≤ 2 * b / a := by positivity
      calc b * Real.log (X : ℝ) = (2 * b / a) * (Real.log ((X : ℝ) ^ a) / 2) := h1.symm
        _ ≤ (2 * b / a) * Real.log ((X : ℝ) ^ a / 2) :=
          mul_le_mul_of_nonneg_left hloga_ge h2
    have hlog_bound : Real.log (Real.log ((X : ℝ) ^ b) / Real.log ((X : ℝ) ^ a / 2)) ≤
        Real.log (2 * b / a) :=
      Real.log_le_log (div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))) hlog_ratio
    have h33 : 33 / Real.log ((X : ℝ) ^ a / 2) ≤ 50 := by
      have hge : Real.log 2 ≤ Real.log ((X : ℝ) ^ a / 2) := Real.log_le_log (by norm_num) ha2
      rw [div_le_iff₀ (Real.log_pos (by linarith))]
      linarith
    calc lam ≤ ∑ p ∈ (Nat.primesLE ⌊(X : ℝ) ^ b⌋₊).filter (fun p => ⌊(X : ℝ) ^ a / 2⌋₊ < p),
            (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubP (fun _ _ _ => by positivity)
      _ ≤ Real.log (Real.log ((X : ℝ) ^ b) / Real.log ((X : ℝ) ^ a / 2)) +
            33 / Real.log ((X : ℝ) ^ a / 2) := by linarith
      _ ≤ C_lam := by dsimp [C_lam]; linarith
  have hbdry : ∑ n ∈ J, (U_plus n - U n) ≤ 12 * (X : ℝ) ^ (1 + η - c) :=
    separated_blocks_bdry hX16_le hc hη_lt_c (by linarith) hH_le hXc.1 hXc.2 hQ
  have hcent : ∑ n ∈ J, U_plus n * (G_H n - lam) ≤
      20 * (X : ℝ) ^ (1 - ε / 2) + C_far :=
    separated_blocks_centered U_plus hX16_le hK_pos hm_ge hb hη_sub hK_exp hXD
      hH_le_X hH_ge (fun p hp => ⟨(hP p hp).1, (hP p hp).2.2⟩) hUp_nn hUp_le1
  have hUI_eq : ∑ n ∈ J, U n = ∑ n ∈ I, U n := by
    have hIsubJ : I ⊆ J := by
      intro n hn; simp only [I, J, Finset.mem_Icc] at hn ⊢; omega
    rw [← Finset.sum_subset hIsubJ]
    intro n _ hnotI
    dsimp only [U]
    exact if_neg (fun h => hnotI h.1)
  have hdecomp : ∑ n ∈ J, U_plus n * G_H n =
      lam * (∑ n ∈ I, U n) + lam * (∑ n ∈ J, (U_plus n - U n)) +
        ∑ n ∈ J, U_plus n * (G_H n - lam) := by
    rw [← hUI_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hbdry_nn : 0 ≤ ∑ n ∈ J, (U_plus n - U n) := by
    apply Finset.sum_nonneg; intro n _
    have : U n ≤ U_plus n := by
      simp only [U, U_plus]; split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [if_pos h1]⟩
      · norm_num
      · exact le_rfl
    linarith
  have hpow1 : (X : ℝ) ^ (1 + η - c) ≤ (X : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by have : δ ≤ c - η := min_le_right _ _; linarith)
  have hpow2 : (X : ℝ) ^ (1 - ε / 2) ≤ (X : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by have : δ ≤ ε / 2 := min_le_left _ _; linarith)
  have hCfar_le : C_far ≤ C_far * (X : ℝ) ^ (1 - δ) := by
    calc C_far = C_far * 1 := (mul_one _).symm
      _ ≤ C_far * (X : ℝ) ^ (1 - δ) := mul_le_mul_of_nonneg_left hXδ_ge (by positivity)
  have hlam_bdry : lam * (∑ n ∈ J, (U_plus n - U n)) ≤ 12 * C_lam * (X : ℝ) ^ (1 - δ) := by
    calc lam * (∑ n ∈ J, (U_plus n - U n))
        ≤ C_lam * (12 * (X : ℝ) ^ (1 + η - c)) :=
          mul_le_mul hlam_le hbdry hbdry_nn hC_lam_pos.le
      _ ≤ C_lam * (12 * (X : ℝ) ^ (1 - δ)) := by gcongr
      _ = 12 * C_lam * (X : ℝ) ^ (1 - δ) := by ring
  calc ∑ n ∈ I, G n * U n
      ≤ ∑ n ∈ J, U_plus n * G_H n := hshift_cmp
    _ = lam * (∑ n ∈ I, U n) + lam * (∑ n ∈ J, (U_plus n - U n)) +
          ∑ n ∈ J, U_plus n * (G_H n - lam) := hdecomp
    _ ≤ lam * (∑ n ∈ I, U n) + 12 * C_lam * (X : ℝ) ^ (1 - δ) +
          (20 * (X : ℝ) ^ (1 - δ) + C_far * (X : ℝ) ^ (1 - δ)) := by
        linarith [hlam_bdry, hcent, hpow2, hCfar_le]
    _ ≤ lam * (∑ n ∈ I, U n) + C_tot * (X : ℝ) ^ (1 - δ) := by
        have hpos_d : 0 ≤ (X : ℝ) ^ (1 - δ) := by positivity
        dsimp [C_tot]; linarith

/-- Mertens bound for primes in `(X^u, X^v]`. -/
lemma sum_primes_rpow_inv_le {u v ε : ℝ} (hu : 0 < u) (huv : u < v) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      ∑ p ∈ (Nat.primesLE ⌊(X : ℝ) ^ v⌋₊).filter (fun p : ℕ => (X : ℝ) ^ u < (p : ℝ)),
        (1 : ℝ) / (p : ℝ) ≤ Real.log (v / u) + ε := by
  have ht1 : Tendsto (fun X : ℕ => (X : ℝ) ^ u) atTop atTop :=
    (tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop
  have ht2 : Tendsto (fun X : ℕ => Real.log ((X : ℝ) ^ u)) atTop atTop :=
    Real.tendsto_log_atTop.comp ht1
  filter_upwards [(tendsto_atTop.mp ht1) 2, (tendsto_atTop.mp ht2) (33 / ε),
    eventually_ge_atTop 2] with X hX2 hlog hXge2
  classical
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hle : (X : ℝ) ^ u ≤ (X : ℝ) ^ v := Real.rpow_le_rpow_of_exponent_le hX1 huv.le
  have hsub : (Nat.primesLE ⌊(X : ℝ) ^ v⌋₊).filter (fun p : ℕ => (X : ℝ) ^ u < (p : ℝ)) ⊆
      (Nat.primesLE ⌊(X : ℝ) ^ v⌋₊).filter (fun p : ℕ => ⌊(X : ℝ) ^ u⌋₊ < p) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have hfl : (⌊(X : ℝ) ^ u⌋₊ : ℝ) ≤ (X : ℝ) ^ u := Nat.floor_le (by positivity)
    exact_mod_cast (lt_of_le_of_lt hfl hp.2)
  have hm := (abs_le.mp (mertens_second_diff hX2 hle)).2
  have hratio : Real.log ((X : ℝ) ^ v) / Real.log ((X : ℝ) ^ u) = v / u := by
    rw [Real.log_rpow hXpos, Real.log_rpow hXpos]
    have hlogX : Real.log (X : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < X by omega))).ne'
    field_simp [hlogX, hu.ne']
  have h33 : 33 / Real.log ((X : ℝ) ^ u) ≤ ε := by
    have hpos : 0 < Real.log ((X : ℝ) ^ u) := Real.log_pos (by linarith)
    rw [div_le_iff₀ hpos]
    have := (div_le_iff₀ hε).mp hlog
    linarith
  calc ∑ p ∈ (Nat.primesLE ⌊(X : ℝ) ^ v⌋₊).filter (fun p : ℕ => (X : ℝ) ^ u < (p : ℝ)),
          (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (Nat.primesLE ⌊(X : ℝ) ^ v⌋₊).filter (fun p : ℕ => ⌊(X : ℝ) ^ u⌋₊ < p),
          (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ Real.log (Real.log ((X : ℝ) ^ v) / Real.log ((X : ℝ) ^ u)) +
          33 / Real.log ((X : ℝ) ^ u) := by linarith
    _ = Real.log (v / u) + 33 / Real.log ((X : ℝ) ^ u) := by rw [hratio]
    _ ≤ Real.log (v / u) + ε := by linarith

lemma Ap_nonneg (q : ℕ) (n : ℤ) : 0 ≤ Ap q n := by
  unfold Ap; split_ifs <;> norm_num

lemma Ap_le_one (q : ℕ) (n : ℤ) : Ap q n ≤ 1 := by
  unfold Ap; split_ifs <;> norm_num

lemma Ap_eq_one_of_ne_zero {q : ℕ} {n : ℤ} (h : Ap q n ≠ 0) : Ap q n = 1 := by
  unfold Ap at h ⊢; split_ifs at h ⊢; rfl; exact absurd rfl h

lemma sum_Ioc_Ap_le (X p : ℕ) (hp : 2 ≤ p) :
    ∑ n ∈ Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ)), Ap p n ≤ (X : ℝ) / (p : ℝ) + (p : ℝ) := by
  classical
  have hsum : ∑ n ∈ Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ)), Ap p n =
      (((Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))).filter (fun n => Ap p n = 1)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    unfold Ap; by_cases h : n % (p : ℤ) ^ 2 < (p : ℤ) <;> simp [h]
  rw [hsum]
  exact card_Ioc_Ap_le X p hp

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

/-- The sum of primes `p ≤ 2 √X` is `o(X)`. -/
lemma sum_primes_two_sqrt_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      ∑ p ∈ Nat.primesLE ⌊2 * Real.sqrt (X : ℝ)⌋₊, (p : ℝ) ≤ ε * (X : ℝ) := by
  have ht_x : Tendsto (fun X : ℕ => 2 * Real.sqrt (X : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ht_sx : Tendsto (fun X : ℕ => Real.sqrt (2 * Real.sqrt (X : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ht_x
  have ht_log : Tendsto (fun X : ℕ => Real.log (Real.sqrt (2 * Real.sqrt (X : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_sx
  have ht_rpow : Tendsto (fun X : ℕ => (X : ℝ) ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.mp ht_x) 2, (tendsto_atTop.mp ht_sx) 2,
    (tendsto_atTop.mp ht_log) (8 * Real.log 4 / ε),
    Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht_rpow) (ε / 8) (by positivity)),
    eventually_ge_atTop 4] with X hx2 hsx2 hlog hrpow hX4
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlog_pos : 0 < Real.log (Real.sqrt (2 * Real.sqrt (X : ℝ))) := Real.log_pos (by linarith)
  have hsq : (2 * Real.sqrt (X : ℝ)) ^ 2 = 4 * (X : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hXpos.le]; norm_num
  have h1 : 4 * Real.log 4 / Real.log (Real.sqrt (2 * Real.sqrt (X : ℝ))) ≤ ε / 2 := by
    rw [div_le_iff₀ hlog_pos]
    have := (div_le_iff₀ hε).mp hlog
    linarith
  have h2 : (2 * Real.sqrt (X : ℝ)) * Real.sqrt (2 * Real.sqrt (X : ℝ)) ≤ (ε / 2) * (X : ℝ) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hrpow
    have hpow : (2 * Real.sqrt (X : ℝ)) * Real.sqrt (2 * Real.sqrt (X : ℝ)) =
        (2 : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) := by
      have hxnn : (0 : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by positivity
      have h1' : (2 * Real.sqrt (X : ℝ)) * Real.sqrt (2 * Real.sqrt (X : ℝ)) =
          (2 * Real.sqrt (X : ℝ)) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow (2 * Real.sqrt (X : ℝ)), ← Real.rpow_one_add' hxnn (by norm_num)]
        norm_num
      rw [h1', Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hXpos.le]
      norm_num
    have h2le : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
      calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have hX34 : (X : ℝ) ^ (3 / 4 : ℝ) = (X : ℝ) ^ (-(1 / 4 : ℝ)) * (X : ℝ) := by
      have : (3 / 4 : ℝ) = -(1 / 4 : ℝ) + 1 := by norm_num
      rw [this, Real.rpow_add hXpos, Real.rpow_one]
    rw [hpow, hX34]
    have hnn : 0 ≤ (X : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hXpos.le _
    have hmul1 : (X : ℝ) ^ (-(1 / 4 : ℝ)) * (X : ℝ) ≤ (ε / 8) * (X : ℝ) :=
      mul_le_mul_of_nonneg_right hrpow.le hXpos.le
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    calc (2 : ℝ) ^ (3 / 2 : ℝ) * ((X : ℝ) ^ (-(1 / 4 : ℝ)) * (X : ℝ))
        ≤ 4 * ((ε / 8) * (X : ℝ)) :=
          mul_le_mul h2le hmul1 (mul_nonneg hnn hXpos.le) (by norm_num)
      _ = (ε / 2) * (X : ℝ) := by ring
  have hbound := sum_primesLE_self_le hx2
  have hterm1 : (2 * Real.sqrt (X : ℝ)) *
      (Real.log 4 * (2 * Real.sqrt (X : ℝ)) / Real.log (Real.sqrt (2 * Real.sqrt (X : ℝ)))) ≤
      (ε / 2) * (X : ℝ) := by
    have hrew : (2 * Real.sqrt (X : ℝ)) *
        (Real.log 4 * (2 * Real.sqrt (X : ℝ)) / Real.log (Real.sqrt (2 * Real.sqrt (X : ℝ)))) =
        (4 * Real.log 4 / Real.log (Real.sqrt (2 * Real.sqrt (X : ℝ)))) * (X : ℝ) := by
      have : (2 * Real.sqrt (X : ℝ)) * (2 * Real.sqrt (X : ℝ)) = 4 * (X : ℝ) := by
        rw [← sq, hsq]
      field_simp [hlog_pos.ne']
      linarith
    rw [hrew]
    exact mul_le_mul_of_nonneg_right h1 hXpos.le
  rw [mul_add] at hbound
  linarith

/-- Top block `(X^(1/4), 2√X]` leaves at least `(7 / 25) * X` survivors in `(X, 2X]`. -/
lemma top_block_avoidance :
    ∀ᶠ X : ℕ in atTop,
      let I := Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))
      let Qtop := (Nat.primesLE ⌊2 * Real.sqrt (X : ℝ)⌋₊).filter
        (fun p : ℕ => (X : ℝ) ^ (1 / 4 : ℝ) < (p : ℝ))
      (7 / 25 : ℝ) * (X : ℝ) ≤ ∑ n ∈ I, if ∀ q ∈ Qtop, Ap q n = 0 then (1 : ℝ) else 0 := by
  have ht_q : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have ht_logq : Tendsto (fun X : ℕ => Real.log ((X : ℝ) ^ (1 / 4 : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_q
  filter_upwards [(tendsto_atTop.mp ht_q) 2, (tendsto_atTop.mp ht_logq) 3300,
    sum_primes_two_sqrt_le (show (0 : ℝ) < 1 / 100 by norm_num),
    eventually_ge_atTop 100] with X hq2 hlogq hsum_p hX100
  classical
  intro I Qtop
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hle : (X : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
    have h1 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    linarith [Real.sqrt_nonneg (X : ℝ)]
  have hm := (abs_le.mp (mertens_second_diff hq2 hle)).2
  have hsub : Qtop ⊆ (Nat.primesLE ⌊2 * Real.sqrt (X : ℝ)⌋₊).filter
      (fun p : ℕ => ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ < p) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have hfl : (⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
      Nat.floor_le (by positivity)
    exact_mod_cast (lt_of_le_of_lt hfl hp.2)
  have hpos_d : 0 < Real.log ((X : ℝ) ^ (1 / 4 : ℝ)) := Real.log_pos (by linarith)
  have hpos_n : 0 < Real.log (2 * Real.sqrt (X : ℝ)) := Real.log_pos (by linarith)
  have hlog_ratio :
      Real.log (2 * Real.sqrt (X : ℝ)) / Real.log ((X : ℝ) ^ (1 / 4 : ℝ)) ≤
        2 * (1 + 1 / 200) := by
    rw [div_le_iff₀ hpos_d]
    have hnum : Real.log (2 * Real.sqrt (X : ℝ)) = Real.log 2 + (1 / 2) * Real.log (X : ℝ) := by
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hXpos).ne', Real.sqrt_eq_rpow,
        Real.log_rpow hXpos]
    have hden : Real.log ((X : ℝ) ^ (1 / 4 : ℝ)) = (1 / 4) * Real.log (X : ℝ) :=
      Real.log_rpow hXpos _
    rw [hnum, hden]
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlogX : 1000 ≤ Real.log (X : ℝ) := by linarith
    linarith
  have hlog_ub : Real.log (2 * (1 + 1 / 200 : ℝ)) ≤ 7 / 10 := by
    rw [Real.log_mul (by norm_num) (by norm_num)]
    have h1 := Real.log_two_lt_d9
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 200 by norm_num)
    linarith
  have hsum_inv : ∑ p ∈ Qtop, (1 : ℝ) / (p : ℝ) ≤ 71 / 100 := by
    have h33 : 33 / Real.log ((X : ℝ) ^ (1 / 4 : ℝ)) ≤ 1 / 100 := by
      rw [div_le_iff₀ hpos_d]; linarith
    calc ∑ p ∈ Qtop, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Nat.primesLE ⌊2 * Real.sqrt (X : ℝ)⌋₊).filter
            (fun p : ℕ => ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ < p), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ Real.log (Real.log (2 * Real.sqrt (X : ℝ)) / Real.log ((X : ℝ) ^ (1 / 4 : ℝ))) +
            33 / Real.log ((X : ℝ) ^ (1 / 4 : ℝ)) := by linarith
      _ ≤ Real.log (2 * (1 + 1 / 200 : ℝ)) + 1 / 100 := by
            have := Real.log_le_log (div_pos hpos_n hpos_d) hlog_ratio
            linarith
      _ ≤ 71 / 100 := by linarith
  have hpt : ∀ n ∈ I,
      (1 : ℝ) - ∑ q ∈ Qtop, Ap q n ≤ if ∀ q ∈ Qtop, Ap q n = 0 then (1 : ℝ) else 0 := by
    intro n _
    split_ifs with hall
    · have h0 : ∑ q ∈ Qtop, Ap q n = 0 := Finset.sum_eq_zero (fun q hq => hall q hq)
      linarith
    · push Not at hall
      rcases hall with ⟨q0, hq0, hne⟩
      have hq1 : Ap q0 n = 1 := Ap_eq_one_of_ne_zero hne
      have hge1 : 1 ≤ ∑ q ∈ Qtop, Ap q n := by
        calc (1 : ℝ) = Ap q0 n := hq1.symm
          _ ≤ ∑ q ∈ Qtop, Ap q n := Finset.single_le_sum (fun q _ => Ap_nonneg q n) hq0
      linarith
  have hsum_Ap : ∑ n ∈ I, ∑ q ∈ Qtop, Ap q n ≤ (18 / 25 : ℝ) * (X : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ q ∈ Qtop, ∑ n ∈ I, Ap q n
        ≤ ∑ q ∈ Qtop, ((X : ℝ) / (q : ℝ) + (q : ℝ)) := by
          apply Finset.sum_le_sum; intro q hq
          have hqpr : q.Prime :=
            (Nat.mem_primesBelow.mp (show q ∈ Nat.primesBelow _ from (Finset.mem_filter.mp hq).1)).2
          exact sum_Ioc_Ap_le X q hqpr.two_le
      _ = (X : ℝ) * (∑ q ∈ Qtop, (1 : ℝ) / (q : ℝ)) + ∑ q ∈ Qtop, (q : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ (X : ℝ) * (71 / 100) + ∑ p ∈ Nat.primesLE ⌊2 * Real.sqrt (X : ℝ)⌋₊, (p : ℝ) := by
          have hsubQ : Qtop ⊆ Nat.primesLE ⌊2 * Real.sqrt (X : ℝ)⌋₊ := Finset.filter_subset _ _
          have h1 := mul_le_mul_of_nonneg_left hsum_inv hXpos.le
          have h2 : ∑ q ∈ Qtop, (q : ℝ) ≤
              ∑ p ∈ Nat.primesLE ⌊2 * Real.sqrt (X : ℝ)⌋₊, (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubQ (fun _ _ _ => Nat.cast_nonneg _)
          linarith
      _ ≤ (X : ℝ) * (71 / 100) + (1 / 100) * (X : ℝ) := by linarith
      _ = (18 / 25 : ℝ) * (X : ℝ) := by ring
  have hIcard : (I.card : ℝ) = (X : ℝ) := by
    have : I.card = X := by simp only [I, Int.card_Icc]; omega
    exact_mod_cast this
  calc (7 / 25 : ℝ) * (X : ℝ) = (I.card : ℝ) - (18 / 25 : ℝ) * (X : ℝ) := by rw [hIcard]; ring
    _ ≤ ∑ n ∈ I, ((1 : ℝ) - ∑ q ∈ Qtop, Ap q n) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        linarith
    _ ≤ ∑ n ∈ I, if ∀ q ∈ Qtop, Ap q n = 0 then (1 : ℝ) else 0 := Finset.sum_le_sum hpt

/-- Single dyadic stage step for Proposition 2.2: adding primes in `(X^(c/2), X^((1-τ)c)]`
preserves at least a `7 / 25` fraction of existing survivors from primes `> X^c`. -/
lemma large_prime_stage_step {c τ ρ : ℝ}
    (hc_pos : 0 < c) (hc4 : c ≤ 1 / 4) (hτ_pos : 0 < τ) (hτ_lt : τ < 1 / 2) (hρ_pos : 0 < ρ)
    (Qprev : ℕ → Finset ℕ)
    (hQprev_mem : ∀ X : ℕ, 2 ≤ X → ∀ q ∈ Qprev X,
      q.Prime ∧ (X : ℝ) ^ c ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Real.sqrt (X : ℝ))
    (hprev : ∀ᶠ X : ℕ in atTop,
      let I := Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))
      ρ * (X : ℝ) ≤ ∑ n ∈ I, if ∀ q ∈ Qprev X, Ap q n = 0 then (1 : ℝ) else 0) :
    ∀ᶠ X : ℕ in atTop,
      let I := Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))
      let Pblk := (Nat.primesLE ⌊(X : ℝ) ^ ((1 - τ) * c)⌋₊).filter
        (fun p : ℕ => (X : ℝ) ^ (c / 2) < (p : ℝ))
      (7 / 25 : ℝ) * ρ * (X : ℝ) ≤
        ∑ n ∈ I, if ∀ q ∈ Pblk ∪ Qprev X, Ap q n = 0 then (1 : ℝ) else 0 := by
  have ha_pos : 0 < c / 2 := by linarith
  have hab : c / 2 < (1 - τ) * c := by nlinarith
  have hb4 : (1 - τ) * c ≤ 1 / 4 := by nlinarith
  have hbc : (1 - τ) * c < c := by nlinarith
  have hc2 : c ≤ 1 / 2 := by linarith
  obtain ⟨δ, hδ_pos, C, hC_pos, hsep⟩ := separated_prime_blocks ha_pos hab.le hb4 hbc hc2
  have hlam_ev : ∀ᶠ X : ℕ in atTop,
      ∑ p ∈ (Nat.primesLE ⌊(X : ℝ) ^ ((1 - τ) * c)⌋₊).filter
        (fun p : ℕ => (X : ℝ) ^ (c / 2) < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤ 7 / 10 := by
    filter_upwards [sum_primes_rpow_inv_le ha_pos hab
      (show (0 : ℝ) < 1 / 200 by norm_num)] with X hX
    have hratio : ((1 - τ) * c) / (c / 2) ≤ 2 := by
      rw [div_le_iff₀ ha_pos]; nlinarith
    have hlog_le : Real.log (((1 - τ) * c) / (c / 2)) ≤ Real.log 2 :=
      Real.log_le_log (div_pos (by nlinarith) ha_pos) hratio
    linarith [Real.log_two_lt_d9]
  have herr_ev : ∀ᶠ X : ℕ in atTop,
      C * (X : ℝ) ^ (1 - δ) ≤ (1 / 50 : ℝ) * ρ * (X : ℝ) := by
    have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (-δ)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
    filter_upwards [
      Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp ht) ((1 / 50 : ℝ) * ρ / C)
        (by positivity)),
      eventually_ge_atTop 1] with X hX hX1
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hX
    have hCmul : C * (X : ℝ) ^ (-δ) ≤ (1 / 50 : ℝ) * ρ := by
      have := (le_div_iff₀' hC_pos).mp hX.le
      linarith
    have hpow : (X : ℝ) ^ (1 - δ) = (X : ℝ) ^ (-δ) * (X : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hXpos, Real.rpow_one, mul_comm]
    rw [hpow]
    nlinarith
  filter_upwards [hprev, hsep, hlam_ev, herr_ev, eventually_ge_atTop 2] with
      X hprevX hsepX hlamX herrX hX2
  classical
  intro I Pblk
  have hP_hyp : ∀ p ∈ Pblk,
      p.Prime ∧ (X : ℝ) ^ (c / 2) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) ^ ((1 - τ) * c) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hmem := Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp.1)
    refine ⟨hmem.2, hp.2.le, ?_⟩
    exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hmem.1)).trans (Nat.floor_le (by positivity))
  have hcorr := hsepX Pblk (Qprev X) hP_hyp (hQprev_mem X hX2)
  dsimp only at hcorr
  let U1 : ℤ → ℝ := fun n => if n ∈ I ∧ ∀ q ∈ Qprev X, Ap q n = 0 then 1 else 0
  let U0 : ℤ → ℝ := fun n => if ∀ q ∈ Pblk ∪ Qprev X, Ap q n = 0 then 1 else 0
  have hpt : ∀ n ∈ I, U1 n - (∑ p ∈ Pblk, Ap p n) * U1 n ≤ U0 n := by
    intro n hnI
    dsimp only [U1, U0]
    by_cases hQ1 : ∀ q ∈ Qprev X, Ap q n = 0
    · rw [if_pos ⟨hnI, hQ1⟩, mul_one]
      split_ifs with hall
      · have hnn : 0 ≤ ∑ p ∈ Pblk, Ap p n := Finset.sum_nonneg fun p _ => Ap_nonneg p n
        linarith
      · push Not at hall
        rcases hall with ⟨q0, hq0, hne⟩
        have hq0P : q0 ∈ Pblk :=
          (Finset.mem_union.mp hq0).resolve_right (fun h => hne (hQ1 q0 h))
        have hge1 : 1 ≤ ∑ p ∈ Pblk, Ap p n := by
          calc (1 : ℝ) = Ap q0 n := (Ap_eq_one_of_ne_zero hne).symm
            _ ≤ ∑ p ∈ Pblk, Ap p n := Finset.single_le_sum (fun p _ => Ap_nonneg p n) hq0P
        linarith
    · rw [if_neg (fun h => hQ1 h.2), mul_zero, sub_zero]
      split_ifs <;> norm_num
  have hU1_eq : ∑ n ∈ I, U1 n =
      ∑ n ∈ I, if ∀ q ∈ Qprev X, Ap q n = 0 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun n hnI => ?_
    simp only [U1, hnI, true_and]
  have hU1_ge : ρ * (X : ℝ) ≤ ∑ n ∈ I, U1 n := by rw [hU1_eq]; exact hprevX
  have hU1_nn : 0 ≤ ∑ n ∈ I, U1 n :=
    Finset.sum_nonneg fun _ _ => by dsimp only [U1]; split_ifs <;> norm_num
  have hU1_mul : (3 / 10 : ℝ) * (∑ n ∈ I, U1 n) ≤
      (1 - ∑ p ∈ Pblk, (1 : ℝ) / (p : ℝ)) * (∑ n ∈ I, U1 n) :=
    mul_le_mul_of_nonneg_right (by linarith) hU1_nn
  have hsub_sum : (1 - ∑ p ∈ Pblk, (1 : ℝ) / (p : ℝ)) * (∑ n ∈ I, U1 n) -
      C * (X : ℝ) ^ (1 - δ) ≤ ∑ n ∈ I, (U1 n - (∑ p ∈ Pblk, Ap p n) * U1 n) := by
    rw [Finset.sum_sub_distrib]
    have hrew : (1 - ∑ p ∈ Pblk, (1 : ℝ) / (p : ℝ)) * (∑ n ∈ I, U1 n) =
        ∑ n ∈ I, U1 n - (∑ p ∈ Pblk, (1 : ℝ) / (p : ℝ)) * (∑ n ∈ I, U1 n) := by ring
    linarith
  calc (7 / 25 : ℝ) * ρ * (X : ℝ)
      = (3 / 10 : ℝ) * (ρ * (X : ℝ)) - (1 / 50 : ℝ) * ρ * (X : ℝ) := by ring
    _ ≤ (3 / 10 : ℝ) * (∑ n ∈ I, U1 n) - C * (X : ℝ) ^ (1 - δ) := by linarith
    _ ≤ (1 - ∑ p ∈ Pblk, (1 : ℝ) / (p : ℝ)) * (∑ n ∈ I, U1 n) -
          C * (X : ℝ) ^ (1 - δ) := by linarith
    _ ≤ ∑ n ∈ I, (U1 n - (∑ p ∈ Pblk, Ap p n) * U1 n) := hsub_sum
    _ ≤ ∑ n ∈ I, U0 n := Finset.sum_le_sum hpt

/-- Subtracting a finset of extra primes from an avoidance set loses at most
`∑_{n ∈ I} ∑_{p ∈ T} Ap p n`. -/
lemma avoidance_sub_extra (I : Finset ℤ) (Q0 Qall T : Finset ℕ) (hsub : Qall ⊆ Q0 ∪ T) :
    (∑ n ∈ I, if ∀ q ∈ Q0, Ap q n = 0 then (1 : ℝ) else 0) -
      (∑ n ∈ I, ∑ p ∈ T, Ap p n) ≤
    ∑ n ∈ I, if ∀ q ∈ Qall, Ap q n = 0 then (1 : ℝ) else 0 := by
  classical
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro n _
  have hnn : 0 ≤ ∑ p ∈ T, Ap p n := Finset.sum_nonneg fun p _ => Ap_nonneg p n
  split_ifs with h0 hall
  · linarith
  · push Not at hall
    rcases hall with ⟨q0, hq0, hne⟩
    have hq0T : q0 ∈ T := (Finset.mem_union.mp (hsub hq0)).resolve_left (fun h => hne (h0 q0 h))
    have hge1 : 1 ≤ ∑ p ∈ T, Ap p n := by
      calc (1 : ℝ) = Ap q0 n := (Ap_eq_one_of_ne_zero hne).symm
        _ ≤ ∑ p ∈ T, Ap p n := Finset.single_le_sum (fun p _ => Ap_nonneg p n) hq0T
    linarith
  · linarith
  · linarith

/-- Proposition 2.2 (Large-prime avoidance): for every integer `L ≥ 2` and `α = 2^(-L)`,
at least `(7 / 25)^L * X` integers in `(X, 2X]` avoid `Ap p n = 1` for all `p ∈ (X^α, 2√X]`. -/
lemma large_prime_avoidance (L : ℕ) (hL : 2 ≤ L) :
    ∀ᶠ X : ℕ in atTop,
      let I := Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))
      let α : ℝ := ((2 : ℝ)⁻¹) ^ L
      let Qall := (Nat.primesLE ⌊2 * Real.sqrt (X : ℝ)⌋₊).filter
        (fun p : ℕ => (X : ℝ) ^ α < (p : ℝ))
      ((7 / 25 : ℝ) ^ L) * (X : ℝ) ≤
        ∑ n ∈ I, if ∀ q ∈ Qall, Ap q n = 0 then (1 : ℝ) else 0 := by
  set K : ℕ := L - 2
  let c : ℕ → ℝ := fun j => (1 / 4 : ℝ) * ((2 : ℝ)⁻¹) ^ j
  have hc_pos : ∀ j, 0 < c j := fun j => by dsimp [c]; positivity
  have hc_0 : c 0 = 1 / 4 := by simp [c]
  have hc_step : ∀ j, c (j + 1) = c j / 2 := fun j => by
    dsimp [c]; rw [pow_succ]; ring
  have hc_le4 : ∀ j, c j ≤ 1 / 4 := fun j => by
    dsimp [c]
    have : ((2 : ℝ)⁻¹) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hc_K : c K = ((2 : ℝ)⁻¹) ^ L := by
    have hL_eq : L = K + 2 := by omega
    rw [hL_eq, pow_add]
    dsimp [c]; norm_num; ring
  have hc_anti : ∀ {i j : ℕ}, i ≤ j → c j ≤ c i := fun hij => by
    dsimp [c]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) (by norm_num)
  set cK : ℝ := (7 / 25 : ℝ) ^ (K + 1)
  have hcK_pos : 0 < cK := by positivity
  set τ : ℝ := min (1 / 4 : ℝ) (cK / (16 * ((K : ℝ) + 1)))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ_le4 : τ ≤ 1 / 4 := min_le_left _ _
  have hτ_leK : τ ≤ cK / (16 * ((K : ℝ) + 1)) := min_le_right _ _
  let Ptop : ℕ → Finset ℕ := fun X =>
    (Nat.primesLE ⌊2 * Real.sqrt (X : ℝ)⌋₊).filter (fun p : ℕ => (X : ℝ) ^ (1 / 4 : ℝ) < (p : ℝ))
  let Pblk : ℕ → ℕ → Finset ℕ := fun j X =>
    (Nat.primesLE ⌊(X : ℝ) ^ ((1 - τ) * c j)⌋₊).filter
      (fun p : ℕ => (X : ℝ) ^ (c (j + 1)) < (p : ℝ))
  let Tgap : ℕ → ℕ → Finset ℕ := fun j X =>
    (Nat.primesLE ⌊(X : ℝ) ^ (c j)⌋₊).filter
      (fun p : ℕ => (X : ℝ) ^ ((1 - τ) * c j) < (p : ℝ))
  let Qstage : ℕ → ℕ → Finset ℕ := fun m X =>
    Ptop X ∪ (Finset.range m).biUnion (fun j => Pblk j X)
  have hQstage_mem : ∀ m X : ℕ, 2 ≤ X → ∀ q ∈ Qstage m X,
      q.Prime ∧ (X : ℝ) ^ (c m) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
    intro m X hX2 q hq
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    rw [Finset.mem_union] at hq
    rcases hq with htop | hbi
    · rw [Finset.mem_filter] at htop
      have hmem := Nat.mem_primesBelow.mp (show q ∈ Nat.primesBelow _ from htop.1)
      refine ⟨hmem.2, ?_, ?_⟩
      · have h1 : (X : ℝ) ^ (c m) ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (hc_le4 m)
        linarith [htop.2]
      · exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hmem.1)).trans (Nat.floor_le (by positivity))
    · rw [Finset.mem_biUnion] at hbi
      rcases hbi with ⟨j, hj, hpj⟩
      have hjm : j < m := Finset.mem_range.mp hj
      rw [Finset.mem_filter] at hpj
      have hmem := Nat.mem_primesBelow.mp (show q ∈ Nat.primesBelow _ from hpj.1)
      refine ⟨hmem.2, ?_, ?_⟩
      · have h1 : (X : ℝ) ^ (c m) ≤ (X : ℝ) ^ (c (j + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (hc_anti (by omega))
        linarith [hpj.2]
      · have h1 : (q : ℝ) ≤ (X : ℝ) ^ ((1 - τ) * c j) :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hmem.1)).trans (Nat.floor_le (by positivity))
        have h2 : (X : ℝ) ^ ((1 - τ) * c j) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith [hc_le4 j])
        rw [← Real.sqrt_eq_rpow] at h2
        linarith [Real.sqrt_nonneg (X : ℝ)]
  have hstage : ∀ m : ℕ,
      ∀ᶠ X : ℕ in atTop,
        let I := Finset.Icc ((X : ℤ) + 1) (2 * (X : ℤ))
        (7 / 25 : ℝ) ^ (m + 1) * (X : ℝ) ≤
          ∑ n ∈ I, if ∀ q ∈ Qstage m X, Ap q n = 0 then (1 : ℝ) else 0 := by
    intro m
    induction m with
    | zero =>
      filter_upwards [top_block_avoidance] with X hX
      have hQ0 : Qstage 0 X = Ptop X := by simp [Qstage]
      simp only [hQ0, zero_add, pow_one]
      exact hX
    | succ m ih =>
      have hstep := large_prime_stage_step (hc_pos m) (hc_le4 m) hτ_pos (by linarith)
        (by positivity : (0 : ℝ) < (7 / 25 : ℝ) ^ (m + 1)) (Qstage m) (hQstage_mem m) ih
      filter_upwards [hstep] with X hX
      have hQsucc : Qstage (m + 1) X = Pblk m X ∪ Qstage m X := by
        ext q; simp only [Qstage, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro (htop | ⟨j, hjm, hpj⟩)
          · exact Or.inr (Or.inl htop)
          · by_cases hjm' : j = m
            · subst hjm'; exact Or.inl hpj
            · exact Or.inr (Or.inr ⟨j, by omega, hpj⟩)
        · rintro (hpm | htop | ⟨j, hjm, hpj⟩)
          · exact Or.inr ⟨m, Nat.lt_succ_self m, hpm⟩
          · exact Or.inl htop
          · exact Or.inr ⟨j, by omega, hpj⟩
      dsimp only at hX ⊢
      rw [hQsucc]
      have hPeq : (Nat.primesLE ⌊(X : ℝ) ^ ((1 - τ) * c m)⌋₊).filter
          (fun p : ℕ => (X : ℝ) ^ (c m / 2) < (p : ℝ)) = Pblk m X := by
        dsimp only [Pblk]; rw [hc_step m]
      rw [hPeq] at hX
      have hpow : (7 / 25 : ℝ) ^ (m + 1 + 1) = (7 / 25 : ℝ) * (7 / 25 : ℝ) ^ (m + 1) := by
        rw [pow_succ']
      rw [hpow]; exact hX
  have hT_ev : ∀ᶠ X : ℕ in atTop,
      ∑ p ∈ (Finset.range K).biUnion (fun j => Tgap j X), (1 : ℝ) / (p : ℝ) ≤ cK / 4 := by
    have hper_j : ∀ j ∈ Finset.range K, ∀ᶠ X : ℕ in atTop,
        ∑ p ∈ Tgap j X, (1 : ℝ) / (p : ℝ) ≤ cK / (4 * ((K : ℝ) + 1)) := by
      intro j _
      have hu : 0 < (1 - τ) * c j := mul_pos (by linarith) (hc_pos j)
      have huv : (1 - τ) * c j < c j := by nlinarith [hc_pos j]
      have hε : 0 < cK / (8 * ((K : ℝ) + 1)) := by positivity
      filter_upwards [sum_primes_rpow_inv_le hu huv hε] with X hX
      have hlog_le : Real.log (c j / ((1 - τ) * c j)) ≤ cK / (8 * ((K : ℝ) + 1)) := by
        have h1 : Real.log (c j / ((1 - τ) * c j)) ≤ c j / ((1 - τ) * c j) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (hc_pos j) hu)
        have hrew : c j / ((1 - τ) * c j) - 1 = τ / (1 - τ) := by
          field_simp [(hc_pos j).ne', show (1 - τ) ≠ 0 by linarith]; ring
        have h2 : τ / (1 - τ) ≤ 2 * τ := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have h3 : 2 * τ ≤ cK / (8 * ((K : ℝ) + 1)) := by
          have h4 : 2 * (cK / (16 * ((K : ℝ) + 1))) = cK / (8 * ((K : ℝ) + 1)) := by
            field_simp [show (K : ℝ) + 1 ≠ 0 by positivity]; ring
          linarith
        linarith
      dsimp only [Tgap]
      have hsum_add : cK / (8 * ((K : ℝ) + 1)) + cK / (8 * ((K : ℝ) + 1)) =
          cK / (4 * ((K : ℝ) + 1)) := by
        field_simp [show (K : ℝ) + 1 ≠ 0 by positivity]; ring
      linarith
    have hall := (Filter.eventually_all_finset (Finset.range K)).mpr hper_j
    filter_upwards [hall] with X hX
    calc ∑ p ∈ (Finset.range K).biUnion (fun j => Tgap j X), (1 : ℝ) / (p : ℝ)
        ≤ ∑ j ∈ Finset.range K, ∑ p ∈ Tgap j X, (1 : ℝ) / (p : ℝ) :=
          sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
      _ ≤ ∑ _j ∈ Finset.range K, (cK / (4 * ((K : ℝ) + 1))) := Finset.sum_le_sum hX
      _ = (K : ℝ) * (cK / (4 * ((K : ℝ) + 1))) := by simp
      _ ≤ ((K : ℝ) + 1) * (cK / (4 * ((K : ℝ) + 1))) := by gcongr; linarith
      _ = cK / 4 := by field_simp [show (K : ℝ) + 1 ≠ 0 by positivity]
  filter_upwards [hstage K, hT_ev,
    sum_primes_two_sqrt_le (show (0 : ℝ) < cK / 4 by positivity),
    eventually_ge_atTop 2] with X hst hT hsumP hX2
  classical
  intro I α Qall
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  let Tall := (Finset.range K).biUnion (fun j => Tgap j X)
  have hQsub : Qall ⊆ Qstage K X ∪ Tall := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hmem := Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hp.1)
    rw [Finset.mem_union]
    by_cases htop : (X : ℝ) ^ (1 / 4 : ℝ) < (p : ℝ)
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.1, htop⟩))
    · push Not at htop
      have hex : ∃ j < K, (X : ℝ) ^ (c (j + 1)) < (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) ^ (c j) := by
        have hind : ∀ m : ℕ, (X : ℝ) ^ (c m) < (p : ℝ) →
            ∃ j < m, (X : ℝ) ^ (c (j + 1)) < (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) ^ (c j) := by
          intro m
          induction m with
          | zero =>
            intro hgt; exfalso; rw [hc_0] at hgt; linarith
          | succ m ihm =>
            intro hgt
            by_cases hle : (p : ℝ) ≤ (X : ℝ) ^ (c m)
            · exact ⟨m, Nat.lt_succ_self m, hgt, hle⟩
            · push Not at hle
              obtain ⟨j, hj, h1, h2⟩ := ihm hle
              exact ⟨j, by omega, h1, h2⟩
        exact hind K (by rw [hc_K]; exact hp.2)
      rcases hex with ⟨j, hjK, hlo, hhi⟩
      by_cases hgap : (X : ℝ) ^ ((1 - τ) * c j) < (p : ℝ)
      · right
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_range.mpr hjK, Finset.mem_filter.mpr ⟨?_, hgap⟩⟩
        exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_iff.mpr (Nat.le_floor hhi), hmem.2⟩
      · push Not at hgap
        left
        rw [Finset.mem_union]; right; rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_range.mpr hjK, Finset.mem_filter.mpr ⟨?_, hlo⟩⟩
        exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_iff.mpr (Nat.le_floor hgap), hmem.2⟩
  have hTall_sub : Tall ⊆ Nat.primesLE ⌊2 * Real.sqrt (X : ℝ)⌋₊ := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨j, _, hpj⟩
    have hmem := Nat.mem_primesBelow.mp
      (show p ∈ Nat.primesBelow _ from (Finset.mem_filter.mp hpj).1)
    have hle1 : (p : ℝ) ≤ (X : ℝ) ^ (c j) :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hmem.1)).trans (Nat.floor_le (by positivity))
    have hle2 : (X : ℝ) ^ (c j) ≤ 2 * Real.sqrt (X : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hX1 (show c j ≤ 1 / 2 by linarith [hc_le4 j])
      rw [← Real.sqrt_eq_rpow] at this
      linarith [Real.sqrt_nonneg (X : ℝ)]
    exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_iff.mpr (Nat.le_floor (hle1.trans hle2)), hmem.2⟩
  have hT_sum : ∑ n ∈ I, ∑ p ∈ Tall, Ap p n ≤ (cK / 2) * (X : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ p ∈ Tall, ∑ n ∈ I, Ap p n
        ≤ ∑ p ∈ Tall, ((X : ℝ) / (p : ℝ) + (p : ℝ)) := by
          apply Finset.sum_le_sum; intro p hp
          have hpr : p.Prime :=
            (Nat.mem_primesBelow.mp (show p ∈ Nat.primesBelow _ from hTall_sub hp)).2
          exact sum_Ioc_Ap_le X p hpr.two_le
      _ = (X : ℝ) * (∑ p ∈ Tall, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ Tall, (p : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (X : ℝ) * (cK / 4) + (cK / 4) * (X : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hT hXpos.le
          have h2 := (Finset.sum_le_sum_of_subset_of_nonneg hTall_sub
            (fun _ _ _ => by positivity)).trans hsumP
          linarith
      _ = (cK / 2) * (X : ℝ) := by ring
  have hcK_ge : (7 / 25 : ℝ) ^ L ≤ cK / 2 := by
    have hL_eq : L = (K + 1) + 1 := by omega
    rw [hL_eq, pow_succ]
    dsimp [cK]; nlinarith
  have hfinal := avoidance_sub_extra I (Qstage K X) Qall Tall hQsub
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := hXpos.le
  calc (7 / 25 : ℝ) ^ L * (X : ℝ)
      ≤ (cK / 2) * (X : ℝ) := mul_le_mul_of_nonneg_right hcK_ge hXnn
    _ = cK * (X : ℝ) - (cK / 2) * (X : ℝ) := by ring
    _ ≤ (∑ n ∈ I, if ∀ q ∈ Qstage K X, Ap q n = 0 then (1 : ℝ) else 0) -
          (∑ n ∈ I, ∑ p ∈ Tall, Ap p n) := by linarith
    _ ≤ ∑ n ∈ I, if ∀ q ∈ Qall, Ap q n = 0 then (1 : ℝ) else 0 := hfinal


end

end Erdos676.Helpers
