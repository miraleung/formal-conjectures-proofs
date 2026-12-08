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
public import Erdos32LogBound.Defs

@[expose] public section

/-!
# Disproof of `Erdos32.erdos_32.variants.log_bound`

Formalizes Artyom Radomskii's elementary disproof showing that no additive complement `A ⊆ ℕ`
to the primes can satisfy `|A ∩ [1, N]| = O(log N)`:
- Section 1: Elementary Mertens estimates (first, second, and third theorems + `∑ 1/(p log p)`).
- Section 2: Squarefree divisor sums and CRT periodic averages.
- Section 3: Sieve parameters, exceptional primes, divisor sums, and coefficients (Lemmas 3.2–3.4).
- Section 4: Local character moments, finite-average comparison, and Gram estimate (Lemmas 3.5–3.7).
- Section 5: Diagonal bounds, uncovered-coordinate bound, and Large Shift Lemma (Lemmas 3.8, 3.9, 3.1).
- Section 6: Empty-gap pigeonhole, good residue selection, primorial bounds, and final contradiction.
-/

namespace Ws86


section Sec1

open scoped Nat Classical
open Filter Finset Real MeasureTheory

/-- Helper: prime numbers in `(0, n]`. -/
def primesIcc (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter Nat.Prime

/-- Helper: prime numbers in `(a, b]`. -/
def primesIoc (a b : ℕ) : Finset ℕ := (Finset.Ioc a b).filter Nat.Prime

lemma mem_primesIcc {n p : ℕ} : p ∈ primesIcc n ↔ p.Prime ∧ p ≤ n := by
  simp only [primesIcc, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨hp, h2⟩, fun ⟨hp, h2⟩ => ⟨⟨hp.one_le, h2⟩, hp⟩⟩

lemma mem_primesIoc {a b p : ℕ} : p ∈ primesIoc a b ↔ p.Prime ∧ a < p ∧ p ≤ b := by
  simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc]
  tauto

lemma log_factorial_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n ! : ℝ) := by
  have h1 : (n : ℝ) ^ n / (n ! : ℝ) ≤ Real.exp n :=
    Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
  have hpos1 : (0 : ℝ) < (n : ℝ) ^ n / (n ! : ℝ) := by positivity
  have h2 := Real.log_le_log hpos1 h1
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h2
  linarith

lemma log_factorial_le (n : ℕ) :
    Real.log (n ! : ℝ) ≤ (n : ℝ) * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hle : (n ! : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    have h2 := Real.log_le_log (by positivity) hle
    rwa [Real.log_pow] at h2

lemma primeFactors_factorial (n : ℕ) : (n !).primeFactors = primesIcc n := by
  ext p
  simp only [Nat.mem_primeFactors, mem_primesIcc, ne_eq, Nat.factorial_ne_zero, not_false_eq_true,
    and_true]
  exact ⟨fun ⟨hp, hdvd⟩ => ⟨hp, (hp.dvd_factorial).mp hdvd⟩,
    fun ⟨hp, hle⟩ => ⟨hp, (hp.dvd_factorial).mpr hle⟩⟩

lemma log_factorial_eq_sum_padicValNat (n : ℕ) :
    Real.log (n ! : ℝ) = ∑ p ∈ primesIcc n, (padicValNat p (n !) : ℝ) * Real.log p := by
  have hprod : (n ! : ℝ) = ∏ p ∈ (n !).primeFactors, ((p : ℝ) ^ ((n !).factorization p)) := by
    have h := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
    rw [Finsupp.prod] at h
    have h' : (n ! : ℝ) = ((∏ p ∈ (n !).factorization.support, p ^ (n !).factorization p : ℕ) : ℝ) := by
      exact_mod_cast h.symm
    rw [h', Nat.cast_prod]
    refine Finset.prod_congr (by simp [Nat.support_factorization]) fun p _ => ?_
    simp
  rw [hprod, Real.log_prod]
  · rw [primeFactors_factorial]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Real.log_pow, Nat.factorization_def _ (mem_primesIcc.mp hp).1]
  · intro p hp
    have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hppos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    exact (pow_pos hppos _).ne'

lemma padicValNat_factorial_lower {p n : ℕ} (hp : p.Prime) :
    (n : ℝ) / p - 1 ≤ (padicValNat p (n !) : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_factorial (b := Nat.log p n + 2) (by omega)]
  have h1mem : 1 ∈ Finset.Ico 1 (Nat.log p n + 2) := by simp
  have hge : n / p ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n + 2), n / p ^ i := by
    simpa only [pow_one] using
      Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
  have hgeR : ((n / p : ℕ) : ℝ) ≤ (∑ i ∈ Finset.Ico 1 (Nat.log p n + 2), n / p ^ i : ℕ) := by
    exact_mod_cast hge
  have hdiv : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [sub_le_iff_le_add, div_le_iff₀ hppos]
    have hmod : n < (n / p + 1) * p := by
      have := Nat.div_add_mod n p
      have := Nat.mod_lt n hp.pos
      nlinarith
    exact_mod_cast hmod.le
  linarith

lemma padicValNat_factorial_upper {p n : ℕ} (hp : p.Prime) :
    (padicValNat p (n !) : ℝ) ≤ (n : ℝ) / p + (n : ℝ) / ((p : ℝ) * (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  set b := Nat.log p n + 2
  rw [padicValNat_factorial (b := b) (by omega)]
  push_cast
  have hsplit : Finset.Ico 1 b = insert 1 (Finset.Ico 2 b) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_one]
  have hfirst : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p := Nat.cast_div_le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hrest : ∑ i ∈ Finset.Ico 2 b, ((n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) * (p - 1)) := by
    calc ∑ i ∈ Finset.Ico 2 b, ((n / p ^ i : ℕ) : ℝ)
      _ ≤ ∑ i ∈ Finset.Ico 2 b, (n : ℝ) / (p : ℝ) ^ i := by
          refine Finset.sum_le_sum fun i _ => ?_
          simpa only [Nat.cast_pow] using (Nat.cast_div_le (m := n) (n := p ^ i) (α := ℝ))
      _ = (n : ℝ) * ∑ i ∈ Finset.Ico 2 b, ((p : ℝ)⁻¹) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, inv_pow]
      _ ≤ (n : ℝ) * ((p : ℝ) * (p - 1))⁻¹ := by
          gcongr
          set r : ℝ := (p : ℝ)⁻¹
          have hr0 : 0 ≤ r := by positivity
          have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          have hsub : Finset.Ico 2 b = (Finset.range (b - 2)).map (addRightEmbedding 2) := by
            ext i
            simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addRightEmbedding_apply]
            exact ⟨fun ⟨h1, h2⟩ => ⟨i - 2, by omega, by omega⟩, fun ⟨j, hj, hji⟩ => by omega⟩
          rw [hsub, Finset.sum_map]
          simp only [addRightEmbedding_apply, pow_add, ← Finset.sum_mul]
          rw [geom_sum_eq hr1.ne]
          have hden : 0 < 1 - r := sub_pos.mpr hr1
          have hgeom : (r ^ (b - 2) - 1) / (r - 1) ≤ 1 / (1 - r) := by
            rw [show (r ^ (b - 2) - 1) / (r - 1) = (1 - r ^ (b - 2)) / (1 - r) by
              rw [← neg_sub 1 (r ^ (b - 2)), ← neg_sub 1 r, neg_div_neg_eq]]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (b - 2)]) hden.le
          calc (r ^ (b - 2) - 1) / (r - 1) * r ^ 2
            _ ≤ (1 / (1 - r)) * r ^ 2 := by gcongr
            _ = ((p : ℝ) * (p - 1))⁻¹ := by
                have hp0 : (p : ℝ) ≠ 0 := by linarith
                have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
                dsimp only [r]
                field_simp
      _ = (n : ℝ) / ((p : ℝ) * (p - 1)) := by rw [div_eq_mul_inv]
  linarith

lemma sum_log_div_mul_sub_one_le (n : ℕ) :
    ∑ p ∈ primesIcc n, Real.log p / ((p : ℝ) * (p - 1)) ≤ 4 := by
  calc ∑ p ∈ primesIcc n, Real.log p / ((p : ℝ) * (p - 1))
    _ ≤ ∑ m ∈ Finset.Icc 2 n, Real.log m / ((m : ℝ) * (m - 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          rw [mem_primesIcc] at hp
          exact Finset.mem_Icc.mpr ⟨hp.1.two_le, hp.2⟩
        · intro m hm _
          have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          have hlog : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
          have hden : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
          exact div_nonneg hlog hden
    _ ≤ ∑ m ∈ Finset.Icc 2 n, 4 * ((Real.sqrt ((m : ℝ) - 1))⁻¹ - (Real.sqrt m)⁻¹) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
        have hs1 : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
        have hlog : Real.log m ≤ 2 * (Real.sqrt m - 1) := by
          have hsq : (m : ℝ) = (Real.sqrt m) ^ 2 := (Real.sq_sqrt (by linarith)).symm
          calc Real.log m = Real.log ((Real.sqrt m) ^ 2) := by rw [← hsq]
            _ = 2 * Real.log (Real.sqrt m) := by rw [Real.log_pow]; norm_num
            _ ≤ 2 * (Real.sqrt m - 1) := by gcongr; exact Real.log_le_sub_one_of_pos hs
        have hfac : (m : ℝ) - 1 = (Real.sqrt m - 1) * (Real.sqrt m + 1) := by
          have hsq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (by linarith)
          nlinarith
        have hsm1 : 0 < Real.sqrt m - 1 := by
          have : 1 < Real.sqrt m := by
            rw [Real.lt_sqrt (by norm_num)]; linarith
          linarith
        have hstep1 : Real.log m / ((m : ℝ) * (m - 1)) ≤ 2 / ((m : ℝ) * Real.sqrt m) := by
          rw [hfac]
          calc Real.log m / ((m : ℝ) * ((Real.sqrt m - 1) * (Real.sqrt m + 1)))
            _ ≤ (2 * (Real.sqrt m - 1)) / ((m : ℝ) * ((Real.sqrt m - 1) * (Real.sqrt m + 1))) := by
                gcongr
            _ = 2 / ((m : ℝ) * (Real.sqrt m + 1)) := by
                have : Real.sqrt m - 1 ≠ 0 := hsm1.ne'
                field_simp
            _ ≤ 2 / ((m : ℝ) * Real.sqrt m) := by gcongr; linarith
        have hstep2 : 2 / ((m : ℝ) * Real.sqrt m) ≤
            4 * ((Real.sqrt ((m : ℝ) - 1))⁻¹ - (Real.sqrt m)⁻¹) := by
          have hdiff : (Real.sqrt ((m : ℝ) - 1))⁻¹ - (Real.sqrt m)⁻¹ =
              1 / (Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1))) := by
            have hsq1 : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (by linarith)
            have hsq2 : (Real.sqrt ((m : ℝ) - 1)) ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt (by linarith)
            have hpos_sum : Real.sqrt m + Real.sqrt ((m : ℝ) - 1) ≠ 0 := by positivity
            field_simp
            nlinarith
          rw [hdiff]
          have hle_s : Real.sqrt ((m : ℝ) - 1) ≤ Real.sqrt m := Real.sqrt_le_sqrt (by linarith)
          have hden_le : Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1)) ≤
              2 * ((m : ℝ) * Real.sqrt m) := by
            have hsq1 : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt (by linarith)
            have hprod1 : Real.sqrt ((m : ℝ) - 1) * Real.sqrt m ≤ m := by
              calc Real.sqrt ((m : ℝ) - 1) * Real.sqrt m
                _ ≤ Real.sqrt m * Real.sqrt m := by gcongr
                _ = m := hsq1
            have hsum1 : Real.sqrt m + Real.sqrt ((m : ℝ) - 1) ≤ 2 * Real.sqrt m := by linarith
            calc Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1))
              _ ≤ (m : ℝ) * (2 * Real.sqrt m) :=
                  mul_le_mul hprod1 hsum1 (by positivity) (by positivity)
              _ = 2 * ((m : ℝ) * Real.sqrt m) := by ring
          have hdiv : 1 / (2 * ((m : ℝ) * Real.sqrt m)) ≤
              1 / (Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1))) :=
            one_div_le_one_div_of_le (by positivity) hden_le
          have heq4 : 2 / ((m : ℝ) * Real.sqrt m) = 4 * (1 / (2 * ((m : ℝ) * Real.sqrt m))) := by
            ring
          linarith
        exact hstep1.trans hstep2
    _ ≤ 4 := by
        rw [← Finset.mul_sum]
        rcases lt_or_ge n 2 with hn | hn
        · have : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
          rw [this, Finset.sum_empty]; norm_num
        · have htel : ∑ m ∈ Finset.Icc 2 n, ((Real.sqrt ((m : ℝ) - 1))⁻¹ - (Real.sqrt m)⁻¹) =
              (Real.sqrt 1)⁻¹ - (Real.sqrt n)⁻¹ := by
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ k hk ih =>
              rw [Finset.sum_Icc_succ_top (by omega), ih]
              push_cast
              rw [add_sub_cancel_right]
              ring
          rw [htel, Real.sqrt_one, inv_one]
          have : 0 ≤ (Real.sqrt n)⁻¹ := by positivity
          linarith

/-- Mertens' First Theorem (elementary form with explicit constants). -/
theorem mertens_first_bounds {x : ℝ} (hx : 2 ≤ x) :
    Real.log x - 6 ≤ ∑ p ∈ primesIcc ⌊x⌋₊, Real.log p / p ∧
    ∑ p ∈ primesIcc ⌊x⌋₊, Real.log p / p ≤ Real.log x + Real.log 4 := by
  set n := ⌊x⌋₊
  have hn2 : 2 ≤ n := Nat.le_floor hx
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfac := log_factorial_eq_sum_padicValNat n
  constructor
  · have hge := log_factorial_ge (by omega : 1 ≤ n)
    have hup : Real.log (n ! : ℝ) ≤
        (n : ℝ) * ∑ p ∈ primesIcc n, Real.log p / p +
        (n : ℝ) * ∑ p ∈ primesIcc n, Real.log p / ((p : ℝ) * (p - 1)) := by
      rw [hfac, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (mem_primesIcc.mp hp).1
      have hpu := padicValNat_factorial_upper (n := n) hpr
      have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      have h1 := mul_le_mul_of_nonneg_right hpu hlogp
      calc (padicValNat p n ! : ℝ) * Real.log p
        _ ≤ ((n : ℝ) / p + (n : ℝ) / ((p : ℝ) * (p - 1))) * Real.log p := h1
        _ = (n : ℝ) * (Real.log p / p) + (n : ℝ) * (Real.log p / ((p : ℝ) * (p - 1))) := by ring
    have h4 := sum_log_div_mul_sub_one_le n
    have hcomb : (n : ℝ) * Real.log n - n ≤
        (n : ℝ) * (∑ p ∈ primesIcc n, Real.log p / p) + (n : ℝ) * 4 := by
      nlinarith
    have hdiv : Real.log n - 5 ≤ ∑ p ∈ primesIcc n, Real.log p / p := by
      nlinarith
    have hx_le : x ≤ 2 * (n : ℝ) := by
      have : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hlog_diff : Real.log x - 1 ≤ Real.log n := by
      have h1 := Real.log_le_log (by linarith) hx_le
      rw [Real.log_mul (by norm_num) hn_pos.ne'] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      linarith
    linarith
  · have hle := log_factorial_le n
    have hlo : (n : ℝ) * ∑ p ∈ primesIcc n, Real.log p / p - Chebyshev.theta n ≤
        Real.log (n ! : ℝ) := by
      rw [hfac, Finset.mul_sum]
      have hth : Chebyshev.theta n = ∑ p ∈ primesIcc n, Real.log p := by
        rw [Chebyshev.theta_eq_sum_Icc]
        simp only [Nat.floor_natCast, primesIcc]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨hp.one_le, h2⟩, hp⟩,
          fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨Nat.zero_le _, h2⟩, hp⟩⟩
      rw [hth, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (mem_primesIcc.mp hp).1
      have hpl := padicValNat_factorial_lower (n := n) hpr
      have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      have h1 := mul_le_mul_of_nonneg_right hpl hlogp
      calc (n : ℝ) * (Real.log p / p) - Real.log p
        _ = ((n : ℝ) / p - 1) * Real.log p := by ring
        _ ≤ (padicValNat p n ! : ℝ) * Real.log p := h1
    have hth_ub : Chebyshev.theta n ≤ Real.log 4 * n := Chebyshev.theta_le_log4_mul_x (by positivity)
    have hdiv : ∑ p ∈ primesIcc n, Real.log p / p ≤ Real.log n + Real.log 4 := by
      nlinarith
    have hlog_mono : Real.log n ≤ Real.log x :=
      Real.log_le_log hn_pos (Nat.floor_le (by linarith))
    linarith

lemma log_log_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, (t * Real.log t)⁻¹ = Real.log (Real.log b) - Real.log (Real.log a) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u => Real.log (Real.log u)) (t * Real.log t)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have h1 := (Real.hasDerivAt_log ht0).log hlog0
    convert h1 using 1
    field_simp
  have hint : IntervalIntegrable (fun t => (t * Real.log t)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hmul0 : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlog0
    fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

lemma inv_mul_log_sq_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, (t * Real.log t ^ 2)⁻¹ = (Real.log a)⁻¹ - (Real.log b)⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u => -(Real.log u)⁻¹) (t * Real.log t ^ 2)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have h1 := ((Real.hasDerivAt_log ht0).fun_inv hlog0).fun_neg
    refine h1.congr_deriv ?_
    rw [neg_div, neg_neg, div_eq_mul_inv, mul_inv, mul_comm]
  have hint : IntervalIntegrable (fun t => (t * Real.log t ^ 2)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hmul0 : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
    fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  linarith

lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-1 / 2) := by
    have := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at h1
    have := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at this
    linarith
  calc (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2

lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have h1 : (5 : ℝ) / 6 ≤ Real.exp (-1 / 6) := by
    have := Real.add_one_le_exp (-1 / 6 : ℝ)
    linarith
  have h2 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
    calc (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6)) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
      _ = Real.exp (6 * (-1 / 6)) := (Real.exp_nat_mul _ 6).symm
      _ = Real.exp (-1) := by congr 1; ring
  have h3 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
    have : (1 : ℝ) / 3 ≤ (5 / 6 : ℝ) ^ 6 := by norm_num
    linarith
  have h4 : Real.exp 1 ≤ 3 := by
    rw [Real.exp_neg] at h3
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have := mul_le_mul_of_nonneg_left h3 hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at this
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) h4

/-- Mertens' Second Theorem: `|∑_{p ≤ x} 1/p - log (log x)| ≤ 20` for `x ≥ 3`. -/
theorem mertens_second_bounds {x : ℝ} (hx : 3 ≤ x) :
    |∑ p ∈ primesIcc ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ 20 := by
  let c : ℕ → ℝ := fun n => if n.Prime then Real.log n / n else 0
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by simp [c]
  have hsum_c : ∀ u : ℝ, ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k =
      ∑ p ∈ primesIcc ⌊u⌋₊, Real.log p / p := by
    intro u
    simp only [c, primesIcc, Finset.sum_filter]
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) ?_).symm
    intro k hk hnot
    have hk0 : k = 0 := by
      simp only [Finset.mem_Icc] at hk hnot; omega
    simp [hk0]
  have hsum_lhs : ∑ p ∈ primesIcc ⌊x⌋₊, (1 : ℝ) / p =
      ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log k)⁻¹ * c k := by
    simp only [c, primesIcc, Finset.sum_filter]
    have hsub : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (if k.Prime then (1 : ℝ) / k else 0) =
        ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (if k.Prime then (1 : ℝ) / k else 0) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) ?_
      intro k hk hnot
      have hk0 : k = 0 := by simp only [Finset.mem_Icc] at hk hnot; omega
      simp [hk0]
    rw [hsub]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hp
    · have hlog : Real.log k ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      field_simp
    · simp
  have habel := sum_mul_eq_sub_integral_mul₁ c (f := fun t => (Real.log t)⁻¹) hc0 hc1 x
    (fun t ht => by
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      fun_prop)
    (by
      refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousWithinAt.congr ?_
        (fun _ _ => deriv_inv_log_apply) deriv_inv_log_apply
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog0 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop))
  rw [← hsum_lhs, hsum_c x, ← intervalIntegral.integral_of_le (by linarith : (2 : ℝ) ≤ x)] at habel
  have hderiv_eq : ∫ t in (2 : ℝ)..x, deriv (fun t => (Real.log t)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      - ∫ t in (2 : ℝ)..x, (t * Real.log t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [deriv_inv_log_apply]
    ring
  rw [hderiv_eq, sub_neg_eq_add] at habel
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := half_le_log_two
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlog3_ge : (1 : ℝ) ≤ Real.log 3 := one_le_log_three
  have hlogx_ge : 1 ≤ Real.log x := hlog3_ge.trans (Real.log_le_log (by norm_num) hx)
  have hA_err : ∀ t : ℝ, 2 ≤ t → |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k - Real.log t| ≤ 6 := by
    intro t ht
    rw [hsum_c t]
    have ⟨hlo, hhi⟩ := mertens_first_bounds ht
    have hlog4 : Real.log 4 ≤ 6 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    rw [abs_le]; constructor <;> linarith
  have hbd_err : |(Real.log x)⁻¹ * ∑ p ∈ primesIcc ⌊x⌋₊, Real.log p / p - 1| ≤ 6 := by
    have h1 := hA_err x (by linarith)
    rw [hsum_c x] at h1
    have hrew : (Real.log x)⁻¹ * ∑ p ∈ primesIcc ⌊x⌋₊, Real.log p / p - 1 =
        (Real.log x)⁻¹ * (∑ p ∈ primesIcc ⌊x⌋₊, Real.log p / p - Real.log x) := by
      have : Real.log x ≠ 0 := by linarith
      field_simp
    rw [hrew, abs_mul, abs_inv, abs_of_pos (by linarith : 0 < Real.log x)]
    calc (Real.log x)⁻¹ * |∑ p ∈ primesIcc ⌊x⌋₊, Real.log p / p - Real.log x|
      _ ≤ 1 * 6 := by gcongr; exact inv_le_one_of_one_le₀ hlogx_ge
      _ = 6 := one_mul 6
  have hint_g : IntervalIntegrable (fun t => (t * Real.log t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    refine integrableOn_mul_sum_Icc c (by norm_num) ?_
    refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hmul0 : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
    fun_prop
  have hint_main : IntervalIntegrable (fun t => (t * Real.log t)⁻¹) volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hmul0 : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlog0
    fun_prop
  have hint_err : IntervalIntegrable (fun t => 6 * (t * Real.log t ^ 2)⁻¹) volume 2 x := by
    refine (ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_).const_mul 6
    rw [Set.uIcc_of_le (by linarith)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hmul0 : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
    fun_prop
  set Ival := ∫ t in (2 : ℝ)..x, (t * Real.log t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
  have hint_diff : |Ival - (Real.log (Real.log x) - Real.log (Real.log 2))| ≤ 12 := by
    dsimp only [Ival]
    rw [← log_log_integral le_rfl (by linarith : (2 : ℝ) ≤ x),
        ← intervalIntegral.integral_sub hint_g hint_main]
    calc |∫ t in (2 : ℝ)..x, ((t * Real.log t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k - (t * Real.log t)⁻¹)|
      _ ≤ ∫ t in (2 : ℝ)..x, |(t * Real.log t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k - (t * Real.log t)⁻¹| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ t in (2 : ℝ)..x, 6 * (t * Real.log t ^ 2)⁻¹ := by
          refine intervalIntegral.integral_mono_on (by linarith) (hint_g.sub hint_main).abs hint_err ?_
          intro t ht
          have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          have hrew : (t * Real.log t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k - (t * Real.log t)⁻¹ =
              (t * Real.log t ^ 2)⁻¹ * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k - Real.log t) := by
            have ht0 : t ≠ 0 := by linarith [ht.1]
            have hlog0 : Real.log t ≠ 0 := hlogt.ne'
            field_simp
          have htpos : 0 < t := by linarith [ht.1]
          rw [hrew, abs_mul, abs_of_pos (by positivity)]
          have h1 := hA_err t ht.1
          nlinarith [show (0 : ℝ) < (t * Real.log t ^ 2)⁻¹ by positivity]
      _ = 6 * ((Real.log 2)⁻¹ - (Real.log x)⁻¹) := by
          rw [intervalIntegral.integral_const_mul, inv_mul_log_sq_integral le_rfl (by linarith)]
      _ ≤ 12 := by
          have hinv2 : (Real.log 2)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          have hinvx : 0 ≤ (Real.log x)⁻¹ := by positivity
          linarith
  have hloglog2 : |Real.log (Real.log 2)| ≤ 1 := by
    rw [abs_le]
    have h1 : Real.log (Real.log 2) ≤ 0 := Real.log_nonpos (by linarith) hlog2_le
    have h2 : -1 ≤ Real.log (Real.log 2) := by
      have : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log 2) :=
        Real.log_le_log (by norm_num) hlog2_ge
      rw [one_div, Real.log_inv] at this
      linarith
    exact ⟨h2, by linarith⟩
  rw [habel]
  change |((Real.log x)⁻¹ * ∑ p ∈ primesIcc ⌊x⌋₊, Real.log p / p + Ival) - Real.log (Real.log x)| ≤ 20
  have htri : ((Real.log x)⁻¹ * ∑ p ∈ primesIcc ⌊x⌋₊, Real.log p / p + Ival) - Real.log (Real.log x) =
      (((Real.log x)⁻¹ * ∑ p ∈ primesIcc ⌊x⌋₊, Real.log p / p - 1) +
      (Ival - (Real.log (Real.log x) - Real.log (Real.log 2)))) +
      (1 - Real.log (Real.log 2)) := by ring
  rw [htri]
  have habs1 := abs_add_le
    (((Real.log x)⁻¹ * ∑ p ∈ primesIcc ⌊x⌋₊, Real.log p / p - 1) +
      (Ival - (Real.log (Real.log x) - Real.log (Real.log 2))))
    (1 - Real.log (Real.log 2))
  have habs2 := abs_add_le
    ((Real.log x)⁻¹ * ∑ p ∈ primesIcc ⌊x⌋₊, Real.log p / p - 1)
    (Ival - (Real.log (Real.log x) - Real.log (Real.log 2)))
  have habs3 : |1 - Real.log (Real.log 2)| ≤ 1 + |Real.log (Real.log 2)| := by
    simpa using abs_sub (1 : ℝ) (Real.log (Real.log 2))
  linarith

lemma sum_inv_mul_sub_one_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 n, (1 : ℝ) / ((m : ℝ) * (m - 1)) ≤ 1 := by
  have heq : ∀ m ∈ Finset.Icc 2 n, (1 : ℝ) / ((m : ℝ) * (m - 1)) = ((m : ℝ) - 1)⁻¹ - (m : ℝ)⁻¹ := by
    intro m hm
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have h1 : (m : ℝ) ≠ 0 := by linarith
    have h2 : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [Finset.sum_congr rfl heq]
  clear heq
  rcases lt_or_ge n 2 with hn | hn
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · have htel : ∑ m ∈ Finset.Icc 2 n, (((m : ℝ) - 1)⁻¹ - (m : ℝ)⁻¹) = 1 - (n : ℝ)⁻¹ := by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast; ring
    rw [htel]
    have : 0 ≤ (n : ℝ)⁻¹ := by positivity
    linarith

/-- Mertens' Third Theorem (weak product form): `exp (-20) * log x ≤ ∏_{p ≤ x} (1 - 1/p)⁻¹ ≤ exp 22 * log x`. -/
theorem mertens_third_bounds {x : ℝ} (hx : 3 ≤ x) :
    Real.exp (-20) * Real.log x ≤ ∏ p ∈ primesIcc ⌊x⌋₊, (1 - (1 : ℝ) / p)⁻¹ ∧
    ∏ p ∈ primesIcc ⌊x⌋₊, (1 - (1 : ℝ) / p)⁻¹ ≤ Real.exp 22 * Real.log x := by
  have hpos_fac : ∀ p ∈ primesIcc ⌊x⌋₊, 0 < (1 - (1 : ℝ) / p)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesIcc.mp hp).1.two_le
    have h1 : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact inv_pos.mpr (by linarith)
  have hlog_prod : Real.log (∏ p ∈ primesIcc ⌊x⌋₊, (1 - (1 : ℝ) / p)⁻¹) =
      ∑ p ∈ primesIcc ⌊x⌋₊, -Real.log (1 - (1 : ℝ) / p) := by
    rw [Real.log_prod (fun p hp => (hpos_fac p hp).ne')]
    refine Finset.sum_congr rfl fun p _ => Real.log_inv _
  have hsum_bounds : ∑ p ∈ primesIcc ⌊x⌋₊, (1 : ℝ) / p ≤
      ∑ p ∈ primesIcc ⌊x⌋₊, -Real.log (1 - (1 : ℝ) / p) ∧
      ∑ p ∈ primesIcc ⌊x⌋₊, -Real.log (1 - (1 : ℝ) / p) ≤
      ∑ p ∈ primesIcc ⌊x⌋₊, (1 : ℝ) / p + 1 := by
    constructor
    · refine Finset.sum_le_sum fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesIcc.mp hp).1.two_le
      have h1 : 0 < 1 - (1 : ℝ) / p := by
        have : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      have := Real.log_le_sub_one_of_pos h1
      linarith
    · calc ∑ p ∈ primesIcc ⌊x⌋₊, -Real.log (1 - (1 : ℝ) / p)
        _ ≤ ∑ p ∈ primesIcc ⌊x⌋₊, ((1 : ℝ) / p + (1 : ℝ) / ((p : ℝ) * (p - 1))) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesIcc.mp hp).1.two_le
            have h1 : 0 < (1 - (1 : ℝ) / p)⁻¹ := hpos_fac p hp
            have h2 := Real.log_le_sub_one_of_pos h1
            rw [Real.log_inv] at h2
            have h3 : (1 - (1 : ℝ) / p)⁻¹ - 1 = (1 : ℝ) / p + (1 : ℝ) / ((p : ℝ) * (p - 1)) := by
              have hp0 : (p : ℝ) ≠ 0 := by linarith
              have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
              field_simp; ring
            linarith
        _ = ∑ p ∈ primesIcc ⌊x⌋₊, (1 : ℝ) / p +
            ∑ p ∈ primesIcc ⌊x⌋₊, (1 : ℝ) / ((p : ℝ) * (p - 1)) := Finset.sum_add_distrib
        _ ≤ ∑ p ∈ primesIcc ⌊x⌋₊, (1 : ℝ) / p + 1 := by
            gcongr
            calc ∑ p ∈ primesIcc ⌊x⌋₊, (1 : ℝ) / ((p : ℝ) * (p - 1))
              _ ≤ ∑ m ∈ Finset.Icc 2 ⌊x⌋₊, (1 : ℝ) / ((m : ℝ) * (m - 1)) := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
                  · intro p hp
                    rw [mem_primesIcc] at hp
                    exact Finset.mem_Icc.mpr ⟨hp.1.two_le, hp.2⟩
                  · intro m hm _
                    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
                    exact div_nonneg zero_le_one (by nlinarith)
              _ ≤ 1 := sum_inv_mul_sub_one_le _
  have hm2 := mertens_second_bounds hx
  rw [abs_le] at hm2
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hprod_pos : 0 < ∏ p ∈ primesIcc ⌊x⌋₊, (1 - (1 : ℝ) / p)⁻¹ := Finset.prod_pos hpos_fac
  constructor
  · rw [← Real.exp_log hprod_pos, hlog_prod, ← Real.exp_log hlogx_pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_log hprod_pos, hlog_prod, ← Real.exp_log hlogx_pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Partial-summation tail bound: `∑_{z < p ≤ y} 1 / (p * log p) ≤ 6 / log z`. -/
theorem sum_inv_prime_mul_log_le {z y : ℝ} (hz : 2 ≤ z) (hzy : z ≤ y) :
    ∑ p ∈ primesIoc ⌊z⌋₊ ⌊y⌋₊, (1 : ℝ) / (p * Real.log p) ≤ 6 / Real.log z := by
  let c : ℕ → ℝ := fun n => if n.Prime ∧ ⌊z⌋₊ < n then Real.log n / n else 0
  have hHz_zero : ∑ k ∈ Finset.Icc 0 ⌊z⌋₊, c k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkle : k ≤ ⌊z⌋₊ := (Finset.mem_Icc.mp hk).2
    simp [c, not_lt.mpr hkle]
  have hHz_le : ∀ t : ℝ, 2 ≤ t → ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k ≤ 3 * Real.log t := by
    intro t ht
    calc ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
      _ ≤ ∑ p ∈ primesIcc ⌊t⌋₊, Real.log p / p := by
          simp only [c, primesIcc, Finset.sum_filter]
          have hsub : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime ∧ ⌊z⌋₊ < k then Real.log k / k else 0) =
              ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (if k.Prime ∧ ⌊z⌋₊ < k then Real.log k / k else 0) := by
            refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) ?_).symm
            intro k hk hnot
            have hk0 : k = 0 := by simp only [Finset.mem_Icc] at hk hnot; omega
            simp [hk0]
          rw [hsub]
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd h1.1 h2
          · exact div_nonneg (Real.log_natCast_nonneg k) (Nat.cast_nonneg k)
          · exact le_rfl
      _ ≤ Real.log t + Real.log 4 := (mertens_first_bounds ht).2
      _ ≤ 3 * Real.log t := by
          have : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          have : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
          linarith
  have hsum_lhs : ∑ p ∈ primesIoc ⌊z⌋₊ ⌊y⌋₊, (1 : ℝ) / (p * Real.log p) =
      ∑ k ∈ Finset.Ioc ⌊z⌋₊ ⌊y⌋₊, (Real.log k ^ 2)⁻¹ * c k := by
    simp only [c, primesIoc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkz : ⌊z⌋₊ < k := (Finset.mem_Ioc.mp hk).1
    by_cases h1 : k.Prime
    · simp only [h1, hkz, and_self, ↓reduceIte]
      have hlog : Real.log k ≠ 0 := (Real.log_pos (by exact_mod_cast h1.one_lt)).ne'
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast h1.ne_zero
      field_simp
    · simp [h1]
  have hderiv_inv_log_sq : ∀ t : ℝ, 2 ≤ t →
      HasDerivAt (fun u => (Real.log u ^ 2)⁻¹) (-2 * (t * Real.log t ^ 3)⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hsq : HasDerivAt (fun u => Real.log u ^ 2) (2 * Real.log t * t⁻¹) t := by
      simpa [pow_one] using (Real.hasDerivAt_log ht0).fun_pow 2
    have h1 := hsq.fun_inv (pow_ne_zero 2 hlog0)
    refine h1.congr_deriv ?_
    field_simp
  have habel := sum_mul_eq_sub_sub_integral_mul c (f := fun t => (Real.log t ^ 2)⁻¹)
    (by linarith : (0 : ℝ) ≤ z) hzy
    (fun t ht => (hderiv_inv_log_sq t (by linarith [ht.1])).differentiableAt)
    (by
      have hd : ∀ t ∈ Set.Icc z y, deriv (fun u => (Real.log u ^ 2)⁻¹) t = -2 * (t * Real.log t ^ 3)⁻¹ :=
        fun t ht => (hderiv_inv_log_sq t (by linarith [ht.1])).deriv
      refine ContinuousOn.integrableOn_Icc (ContinuousOn.congr (f := fun t => -2 * (t * Real.log t ^ 3)⁻¹) ?_ hd)
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hmul0 : t * Real.log t ^ 3 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 3 hlog0)
      exact ContinuousAt.continuousWithinAt (by fun_prop))
  rw [← hsum_lhs, hHz_zero, mul_zero, sub_zero, ← intervalIntegral.integral_of_le hzy] at habel
  have hderiv_eq : ∫ t in z..y, deriv (fun u => (Real.log u ^ 2)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      - ∫ t in z..y, 2 * (t * Real.log t ^ 3)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hzy] at ht
    rw [(hderiv_inv_log_sq t (by linarith [ht.1])).deriv]
    ring
  rw [hderiv_eq, sub_neg_eq_add] at habel
  have hint1 : IntervalIntegrable (fun t => 2 * (t * Real.log t ^ 3)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) volume z y := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hzy]
    refine integrableOn_mul_sum_Icc c (by linarith) ?_
    refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hmul0 : t * Real.log t ^ 3 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 3 hlog0)
    fun_prop
  have hint2 : IntervalIntegrable (fun t => 6 * (t * Real.log t ^ 2)⁻¹) volume z y := by
    refine (ContinuousOn.intervalIntegrable fun t ht => ContinuousAt.continuousWithinAt ?_).const_mul 6
    rw [Set.uIcc_of_le hzy] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hmul0 : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
    fun_prop
  rw [habel]
  have h1 : (Real.log y ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, c k ≤ 3 * (Real.log y)⁻¹ := by
    have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
    calc (Real.log y ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, c k
      _ ≤ (Real.log y ^ 2)⁻¹ * (3 * Real.log y) := by gcongr; exact hHz_le y (by linarith)
      _ = 3 * (Real.log y)⁻¹ := by field_simp
  have h2 : ∫ t in z..y, 2 * (t * Real.log t ^ 3)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k ≤
      6 * ((Real.log z)⁻¹ - (Real.log y)⁻¹) := by
    calc ∫ t in z..y, 2 * (t * Real.log t ^ 3)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
      _ ≤ ∫ t in z..y, 6 * (t * Real.log t ^ 2)⁻¹ := by
          refine intervalIntegral.integral_mono_on hzy hint1 hint2 fun t ht => ?_
          have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          have hpos_coeff : 0 ≤ 2 * (t * Real.log t ^ 3)⁻¹ := by
            have htpos : 0 < t := by linarith [ht.1]
            positivity
          calc 2 * (t * Real.log t ^ 3)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
            _ ≤ 2 * (t * Real.log t ^ 3)⁻¹ * (3 * Real.log t) :=
                mul_le_mul_of_nonneg_left (hHz_le t (by linarith [ht.1])) hpos_coeff
            _ = 6 * (t * Real.log t ^ 2)⁻¹ := by
                have ht0 : t ≠ 0 := by linarith [ht.1]
                have hlog0 : Real.log t ≠ 0 := hlogt.ne'
                field_simp
                ring
      _ = 6 * ((Real.log z)⁻¹ - (Real.log y)⁻¹) := by
          rw [intervalIntegral.integral_const_mul, inv_mul_log_sq_integral hz hzy]
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  rw [div_eq_mul_inv]
  linarith [inv_pos.mpr hlogy_pos]

end Sec1


section Sec2

open scoped Nat Classical
open Finset Real

/-- Product of a finite set of primes is positive. -/
lemma prod_primes_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 < ∏ p ∈ S, p :=
  Finset.prod_pos fun p hp => (hS p hp).pos

/-- Coprimality of a prime `p ∉ S` with `∏ q ∈ S, q`. -/
lemma coprime_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ S) : Nat.Coprime p (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hqS ih =>
    have hq : q.Prime := hS q (mem_insert_self q S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    have hpq : p ≠ q := fun h => hpS (h ▸ mem_insert_self q S)
    have hpS' : p ∉ S := fun h => hpS (mem_insert_of_mem h)
    rw [Finset.prod_insert hqS]
    exact ((hp.coprime_iff_not_dvd).mpr fun hdvd =>
      hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd)).mul_right (ih hS' hpS')

/-- Prime factors of a product of distinct primes. -/
lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hp : p.Prime := hS p (mem_insert_self p S)
    rw [Finset.prod_insert hpS, Nat.primeFactors_mul hp.ne_zero (prod_primes_pos hS').ne',
        hp.primeFactors, ih hS']
    ext q; simp

/-- A product of distinct primes is squarefree. -/
lemma prod_primes_squarefree {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hp : p.Prime := hS p (mem_insert_self p S)
    rw [Finset.prod_insert hpS]
    exact (Nat.squarefree_mul (coprime_prod_primes hS' hp hpS)).mpr ⟨hp.squarefree, ih hS'⟩

/-- Product of a subset of primes uniquely determines the subset. -/
lemma prod_primes_inj {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p) (S.powerset : Set (Finset ℕ)) := by
  intro A hA B hB hEq
  have hAS : A ⊆ S := Finset.mem_powerset.mp hA
  have hBS : B ⊆ S := Finset.mem_powerset.mp hB
  have hAp : ∀ p ∈ A, p.Prime := fun p hp => hS p (hAS hp)
  have hBp : ∀ p ∈ B, p.Prime := fun p hp => hS p (hBS hp)
  have := congrArg Nat.primeFactors hEq
  rwa [primeFactors_prod_primes hAp, primeFactors_prod_primes hBp] at this

/-- Every divisor of a product of distinct primes `∏ p ∈ S, p` is the product of its prime factors. -/
lemma divisors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).divisors = S.powerset.image (fun A => ∏ p ∈ A, p) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨hdvd, hne⟩
    have hd0 : d ≠ 0 := fun h => hne (by simpa [h] using hdvd)
    have hsq : Squarefree d := (prod_primes_squarefree hS).squarefree_of_dvd hdvd
    refine ⟨d.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
    rw [← primeFactors_prod_primes hS]
    exact Nat.primeFactors_mono hdvd hne
  · rintro ⟨A, hAS, rfl⟩
    refine ⟨Finset.prod_dvd_prod_of_subset A S id hAS, (prod_primes_pos hS).ne'⟩

/-- Sum over divisors of `∏ p ∈ S, p` equals sum over subsets `A ⊆ S`. -/
lemma sum_divisors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (g : ℕ → ℝ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, g d = ∑ A ∈ S.powerset, g (∏ p ∈ A, p) := by
  rw [divisors_prod_primes hS, Finset.sum_image (prod_primes_inj hS)]

/-- Multiplicative function evaluated on a product of distinct primes. -/
lemma mult_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {f : ℕ → ℝ}
    (hf1 : f 1 = 1) (hfmul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b) :
    f (∏ p ∈ S, p) = ∏ p ∈ S, f p := by
  induction S using Finset.induction_on with
  | empty => simpa using hf1
  | insert p S hpS ih =>
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hp : p.Prime := hS p (mem_insert_self p S)
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
        hfmul p _ (coprime_prod_primes hS' hp hpS), ih hS']

/-- Euler product identity for a multiplicative function over divisors of `∏ p ∈ S, p`. -/
lemma sum_divisors_mult_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {f : ℕ → ℝ}
    (hf1 : f 1 = 1) (hfmul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, f d = ∏ p ∈ S, (1 + f p) := by
  rw [sum_divisors_prod_primes hS, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAp : ∀ p ∈ A, p.Prime := fun p hp => hS p (Finset.mem_powerset.mp hA hp)
  exact mult_prod_primes hAp hf1 hfmul

/-- `∑_{d ∣ ∏_{p∈S} p} 1 / φ(d) = ∏_{p∈S} (1 - 1/p)⁻¹`. -/
lemma sum_divisors_inv_totient {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, (1 : ℝ) / d.totient =
      ∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ := by
  have h := sum_divisors_mult_prod_primes hS (f := fun d => (1 : ℝ) / d.totient)
    (by simp)
    (fun a b hab => by
      rw [Nat.totient_mul hab, Nat.cast_mul, one_div_mul_one_div])
  rw [h]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := hS p hp
  rw [Nat.totient_prime hpr]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [Nat.cast_sub hpr.one_le, Nat.cast_one]
  field_simp
  ring

/-- `∑_{d ∣ ∏_{p∈S} p} d^γ / φ(d) = ∏_{p∈S} (1 + p^γ / (p - 1))`. -/
lemma sum_divisors_rpow_div_totient {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (γ : ℝ) :
    ∑ d ∈ (∏ p ∈ S, p).divisors, (d : ℝ) ^ γ / d.totient =
      ∏ p ∈ S, (1 + (p : ℝ) ^ γ / ((p : ℝ) - 1)) := by
  have h := sum_divisors_mult_prod_primes hS (f := fun d => (d : ℝ) ^ γ / d.totient)
    (by simp)
    (fun a b hab => by
      rw [Nat.totient_mul hab, Nat.cast_mul, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
      ring)
  rw [h]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := hS p hp
  rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_le, Nat.cast_one]

/-- For `p ∈ S`, `∑_{d ∣ N, p ∣ d} 1 / φ(d) = (1/p) * ∑_{d ∣ N} 1 / φ(d)`. -/
lemma sum_divisors_dvd_prime_inv_totient {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hpS : p ∈ S) :
    ∑ d ∈ (∏ q ∈ S, q).divisors.filter (p ∣ ·), (1 : ℝ) / d.totient =
      (1 / (p : ℝ)) * ∑ d ∈ (∏ q ∈ S, q).divisors, (1 : ℝ) / d.totient := by
  set S' := S.erase p
  have hS' : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_of_mem_erase hq)
  have hp : p.Prime := hS p hpS
  have hpS' : p ∉ S' := Finset.notMem_erase p S
  have hN : ∏ q ∈ S, q = p * ∏ q ∈ S', q := (Finset.mul_prod_erase S id hpS).symm
  have hcop : Nat.Coprime p (∏ q ∈ S', q) := coprime_prod_primes hS' hp hpS'
  have hfilt : (∏ q ∈ S, q).divisors.filter (p ∣ ·) =
      (∏ q ∈ S', q).divisors.image (p * ·) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨hdvd, hne⟩, ⟨e, rfl⟩⟩
      refine ⟨e, ⟨?_, (prod_primes_pos hS').ne'⟩, rfl⟩
      rw [hN] at hdvd
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
    · rintro ⟨e, ⟨hedvd, _⟩, rfl⟩
      refine ⟨⟨?_, (prod_primes_pos hS).ne'⟩, dvd_mul_right p e⟩
      rw [hN]
      exact mul_dvd_mul_left p hedvd
  rw [hfilt, Finset.sum_image (fun a _ b _ hab => (mul_right_inj' hp.ne_zero).mp hab)]
  have hsum_img : ∑ e ∈ (∏ q ∈ S', q).divisors, (1 : ℝ) / (p * e).totient =
      (1 / ((p : ℝ) - 1)) * ∑ e ∈ (∏ q ∈ S', q).divisors, (1 : ℝ) / e.totient := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hecop : Nat.Coprime p e := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
    rw [Nat.totient_mul hecop, Nat.totient_prime hp, Nat.cast_mul,
        Nat.cast_sub hp.one_le, Nat.cast_one, one_div, one_div, one_div, ← mul_inv]
  rw [hsum_img, sum_divisors_inv_totient hS', sum_divisors_inv_totient hS]
  rw [← Finset.mul_prod_erase S (fun q => (1 - (1 : ℝ) / q)⁻¹) hpS]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hfac : (1 / ((p : ℝ) - 1)) = (1 / (p : ℝ)) * (1 - (1 : ℝ) / p)⁻¹ := by
    field_simp
  rw [hfac, mul_assoc]

/-- Logarithmic moment: `∑_{d ∣ N} log d / φ(d) = (∑_{d ∣ N} 1 / φ(d)) * ∑_{q ∈ S} log q / q`. -/
lemma sum_divisors_log_div_totient {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    ∑ d ∈ (∏ q ∈ S, q).divisors, Real.log d / d.totient =
      (∑ d ∈ (∏ q ∈ S, q).divisors, (1 : ℝ) / d.totient) *
        ∑ q ∈ S, Real.log q / q := by
  have hlog : ∀ d ∈ (∏ q ∈ S, q).divisors,
      Real.log d = ∑ q ∈ S, if q ∣ d then Real.log q else 0 := by
    intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hsq : Squarefree d := (prod_primes_squarefree hS).squarefree_of_dvd hdvd
    have hd0 : d ≠ 0 := (Nat.mem_divisors.mp hd).2 |> fun hne => fun h0 => hne (by simpa [h0] using hdvd)
    have hprod : (d : ℝ) = ∏ q ∈ d.primeFactors, (q : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    rw [hprod, Real.log_prod (fun q hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_filter, ne_eq, hd0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hq, hqd⟩
      have hqS : q ∈ (∏ r ∈ S, r).primeFactors := Nat.primeFactors_mono hdvd (prod_primes_pos hS).ne'
        (Nat.mem_primeFactors.mpr ⟨hq, hqd, hd0⟩)
      rw [primeFactors_prod_primes hS] at hqS
      exact ⟨hqS, hqd⟩
    · rintro ⟨hqS, hqd⟩
      exact ⟨hS q hqS, hqd⟩
  calc ∑ d ∈ (∏ q ∈ S, q).divisors, Real.log d / d.totient
    _ = ∑ d ∈ (∏ q ∈ S, q).divisors, ∑ q ∈ S, (if q ∣ d then Real.log q / d.totient else 0) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [hlog d hd, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp [div_eq_mul_inv]
    _ = ∑ q ∈ S, ∑ d ∈ (∏ r ∈ S, r).divisors, (if q ∣ d then Real.log q / d.totient else 0) :=
        Finset.sum_comm
    _ = ∑ q ∈ S, Real.log q * ∑ d ∈ (∏ r ∈ S, r).divisors.filter (q ∣ ·), (1 : ℝ) / d.totient := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
    _ = ∑ q ∈ S, Real.log q * ((1 / (q : ℝ)) * ∑ d ∈ (∏ r ∈ S, r).divisors, (1 : ℝ) / d.totient) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [sum_divisors_dvd_prime_inv_totient hS hq]
    _ = (∑ d ∈ (∏ q ∈ S, q).divisors, (1 : ℝ) / d.totient) * ∑ q ∈ S, Real.log q / q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring

/-- Partitioning divisors `d > 1` of `∏ q ∈ S, q` by their largest prime factor `p ∈ S`. -/
lemma sum_divisors_gt_one_split_maxPrime {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (g : ℕ → ℝ) :
    ∑ d ∈ (∏ q ∈ S, q).divisors.filter (1 < ·), g d =
      ∑ p ∈ S, ∑ e ∈ (∏ q ∈ S.filter (· < p), q).divisors, g (p * e) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun d hd =>
    let p := d.primeFactors.max' (by
      have hd1 : 1 < d := (Finset.mem_filter.mp hd).2
      exact Nat.nonempty_primeFactors.mpr hd1)
    ⟨p, d / p⟩) ?_ ?_ ?_ ?_
  · intro d hd
    have hdm := Finset.mem_filter.mp hd
    have hd1 : 1 < d := hdm.2
    have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hd1
    set p := d.primeFactors.max' hne
    have hp_mem : p ∈ d.primeFactors := Finset.max'_mem _ hne
    have hpdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hNpos : 0 < ∏ q ∈ S, q := prod_primes_pos hS
    have hdvdN : d ∣ ∏ q ∈ S, q := Nat.dvd_of_mem_divisors hdm.1
    have hpS : p ∈ S := by
      have : p ∈ (∏ q ∈ S, q).primeFactors := Nat.primeFactors_mono hdvdN hNpos.ne' hp_mem
      rwa [primeFactors_prod_primes hS] at this
    simp only [Finset.mem_sigma, Nat.mem_divisors]
    refine ⟨hpS, ?_, (prod_primes_pos (fun q hq => hS q (Finset.mem_filter.mp hq).1)).ne'⟩
    have hsqd : Squarefree d := (prod_primes_squarefree hS).squarefree_of_dvd hdvdN
    have hsqe : Squarefree (d / p) := hsqd.squarefree_of_dvd (Nat.div_dvd_of_dvd hpdvd)
    have hsub : (d / p).primeFactors ⊆ S.filter (· < p) := by
      intro q hq
      have hq_mem := Nat.mem_primeFactors.mp hq
      have hq_d : q ∈ d.primeFactors :=
        Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpdvd) (by omega) hq
      have hqS : q ∈ S := by
        have := Nat.primeFactors_mono hdvdN hNpos.ne' hq_d
        rwa [primeFactors_prod_primes hS] at this
      have hq_le : q ≤ p := Finset.le_max' _ q hq_d
      have hq_ne : q ≠ p := by
        rintro rfl
        have hmul : p * (d / p) = d := Nat.mul_div_cancel' hpdvd
        have hpp : p * p ∣ d := by
          rw [← hmul]
          exact mul_dvd_mul_left p hq_mem.2.1
        exact hp_prime.ne_one (Nat.isUnit_iff.mp (hsqd p hpp))
      exact Finset.mem_filter.mpr ⟨hqS, lt_of_le_of_ne hq_le hq_ne⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsqe]
    exact Finset.prod_dvd_prod_of_subset _ _ id hsub
  · intro d₁ hd₁ d₂ hd₂ hEq
    have h1 := Finset.mem_filter.mp hd₁
    have h2 := Finset.mem_filter.mp hd₂
    set p₁ := d₁.primeFactors.max' (Nat.nonempty_primeFactors.mpr h1.2)
    set p₂ := d₂.primeFactors.max' (Nat.nonempty_primeFactors.mpr h2.2)
    have hp1 : p₁ = p₂ := congrArg Sigma.fst hEq
    have hq : d₁ / p₁ = d₂ / p₂ := by
      have := eq_of_heq (Sigma.mk.inj hEq).2
      exact this
    have hdvd1 : p₁ ∣ d₁ := Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ _)
    have hdvd2 : p₂ ∣ d₂ := Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ _)
    calc d₁ = p₁ * (d₁ / p₁) := (Nat.mul_div_cancel' hdvd1).symm
      _ = p₂ * (d₂ / p₂) := by rw [hq, hp1]
      _ = d₂ := Nat.mul_div_cancel' hdvd2
  · intro ⟨p, e⟩ hpe
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hpe
    rcases hpe with ⟨hpS, hedvd, _⟩
    have hp : p.Prime := hS p hpS
    have hSlt : ∀ q ∈ S.filter (· < p), q.Prime := fun q hq => hS q (Finset.mem_filter.mp hq).1
    have he0 : e ≠ 0 := fun h0 => (prod_primes_pos hSlt).ne' (by simpa [h0] using hedvd)
    have hp_not_lt : p ∉ S.filter (· < p) := by simp
    have hcop_lt : Nat.Coprime p (∏ q ∈ S.filter (· < p), q) := coprime_prod_primes hSlt hp hp_not_lt
    have hpe_cop : Nat.Coprime p e := hcop_lt.coprime_dvd_right hedvd
    have hpe_dvd : p * e ∣ ∏ q ∈ S, q := by
      have hsub : insert p (S.filter (· < p)) ⊆ S := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hpS
        · exact (Finset.mem_filter.mp hq').1
      have hprod_eq : ∏ q ∈ insert p (S.filter (· < p)), q = p * ∏ q ∈ S.filter (· < p), q :=
        Finset.prod_insert hp_not_lt
      exact (mul_dvd_mul_left p hedvd).trans (hprod_eq ▸ Finset.prod_dvd_prod_of_subset _ _ id hsub)
    have hpe_gt1 : 1 < p * e := by
      have he1 : 1 ≤ e := Nat.pos_of_ne_zero he0
      nlinarith [hp.two_le]
    refine ⟨p * e, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpe_dvd, (prod_primes_pos hS).ne'⟩, hpe_gt1⟩, ?_⟩
    have hmax : (p * e).primeFactors.max' (Nat.nonempty_primeFactors.mpr hpe_gt1) = p := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun q hq => ?_
        rw [Nat.primeFactors_mul hp.ne_zero he0, hp.primeFactors] at hq
        rcases Finset.mem_union.mp hq with hqp | hqe
        · exact (Finset.mem_singleton.mp hqp).le
        · have : q ∈ (∏ r ∈ S.filter (· < p), r).primeFactors :=
            Nat.primeFactors_mono hedvd (prod_primes_pos hSlt).ne' hqe
          rw [primeFactors_prod_primes hSlt] at this
          exact (Finset.mem_filter.mp this).2.le
      · refine Finset.le_max' _ p ?_
        exact Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p e, by positivity⟩
    refine Sigma.ext hmax ?_
    simp [hmax, Nat.mul_div_cancel_left _ hp.pos]
  · intro d hd
    have hdm := Finset.mem_filter.mp hd
    set p := d.primeFactors.max' (Nat.nonempty_primeFactors.mpr hdm.2)
    have hpdvd : p ∣ d := Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ _)
    simp only [Nat.mul_div_cancel' hpdvd]

/-- Complete periodic average modulo `M`: `E_avg M F = (1 / M) * ∑_{t=0}^{M-1} F t`. -/
noncomputable def E_avg (M : ℕ) (F : ℤ → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ t ∈ Finset.range M, F t

/-- Periodic function `F` agrees on congruent integers. -/
lemma periodic_congr {q : ℕ} {F : ℤ → ℝ} (hper : ∀ t : ℤ, F (t + q) = F t)
    {a b : ℤ} (hmod : a ≡ b [ZMOD q]) : F a = F b := by
  have hdvd : (q : ℤ) ∣ a - b := hmod.symm.dvd
  rcases hdvd with ⟨k, hk⟩
  have ha : a = b + k * q := by linarith
  rw [ha]
  clear hk ha hmod
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have : b + (↑n + 1) * (q : ℤ) = (b + ↑n * q) + q := by ring
    rw [this, hper, ih]
  | pred n ih =>
    have hprev : F (b + (-↑n - 1) * q + q) = F (b + (-↑n - 1) * q) := hper _
    have hrew : b + (-↑n - 1) * q + q = b + (-↑n) * q := by ring
    rw [hrew] at hprev
    rw [← hprev, ih]

/-- Average over `range M` equals average over `ZMod M`. -/
lemma sum_range_eq_sum_zmod {M : ℕ} [NeZero M] (F : ℤ → ℝ) :
    ∑ t ∈ Finset.range M, F t = ∑ x : ZMod M, F x.val := by
  refine Finset.sum_bij (fun t ht => (t : ZMod M)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have h1 := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at h1
    exact h1
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
  · intro t ht
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp ht)]

/-- For a `q`-periodic function `F` and `q ∣ M` (`M > 0`), `E_avg M F = E_avg q F`. -/
lemma E_avg_eq_of_dvd {M q : ℕ} (hM : 0 < M) (hqM : q ∣ M)
    {F : ℤ → ℝ} (hper : ∀ t : ℤ, F (t + q) = F t) :
    E_avg M F = E_avg q F := by
  rcases hqM with ⟨k, rfl⟩
  have hq : 0 < q := Nat.pos_of_mul_pos_right hM
  have hk : 0 < k := Nat.pos_of_mul_pos_left hM
  unfold E_avg
  have hsum : ∑ t ∈ Finset.range (q * k), F t = (k : ℝ) * ∑ r ∈ Finset.range q, F r := by
    have hbij : Finset.range (q * k) =
        (Finset.range k ×ˢ Finset.range q).image (fun p => p.2 + p.1 * q) := by
      ext t
      simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product]
      constructor
      · intro ht
        refine ⟨(t / q, t % q), ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt t hq⟩, ?_⟩
        have := Nat.div_add_mod t q
        linarith
      · rintro ⟨⟨a, r⟩, ⟨ha, hr⟩, rfl⟩
        have : (a + 1) * q ≤ k * q := Nat.mul_le_mul_right q ha
        nlinarith
    rw [hbij, Finset.sum_image]
    · rw [Finset.sum_product]
      have hinner : ∀ a ∈ Finset.range k, ∑ r ∈ Finset.range q, F ↑(r + a * q) = ∑ r ∈ Finset.range q, F r := by
        intro a _
        refine Finset.sum_congr rfl fun r _ => ?_
        apply periodic_congr hper
        rw [Int.modEq_iff_dvd]
        exact ⟨-(a : ℤ), by push_cast; ring⟩
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · rintro ⟨a₁, r₁⟩ h1 ⟨a₂, r₂⟩ h2 hEq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      have hmod : (r₁ + a₁ * q) % q = (r₂ + a₂ * q) % q := congrArg (· % q) hEq
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt h1.2, Nat.mod_eq_of_lt h2.2] at hmod
      have ha : a₁ = a₂ := by nlinarith
      exact Prod.ext ha hmod
  rw [hsum, Nat.cast_mul]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

/-- CRT independence: average of a product of `p`-periodic functions over `∏ p ∈ S, p` factors. -/
theorem E_avg_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℤ → ℝ) (hper : ∀ p ∈ S, ∀ t : ℤ, f p (t + p) = f p t) :
    E_avg (∏ p ∈ S, p) (fun t => ∏ p ∈ S, f p t) = ∏ p ∈ S, E_avg p (f p) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [E_avg]
  | insert p S hpS ih =>
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hper' : ∀ q ∈ S, ∀ t : ℤ, f q (t + q) = f q t :=
      fun q hq => hper q (mem_insert_of_mem hq)
    have hper_p : ∀ t : ℤ, f p (t + p) = f p t := hper p (mem_insert_self p S)
    set M := ∏ q ∈ S, q
    have hMpos : 0 < M := prod_primes_pos hS'
    have hcop : Nat.Coprime p M := coprime_prod_primes hS' hp hpS
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero M := ⟨hMpos.ne'⟩
    have : NeZero (p * M) := ⟨mul_ne_zero hp.ne_zero hMpos.ne'⟩
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
    simp_rw [Finset.prod_insert hpS]
    have hper_M : ∀ t : ℤ, (∏ q ∈ S, f q t) = (∏ q ∈ S, f q (t + M)) := by
      intro t
      refine Finset.prod_congr rfl fun q hq => ?_
      apply (periodic_congr (hper' q hq) ?_).symm
      rw [Int.modEq_iff_dvd]
      have hqM : q ∣ M := Finset.dvd_prod_of_mem id hq
      rcases hqM with ⟨c, hc⟩
      exact ⟨-(c : ℤ), by push_cast [hc]; ring⟩
    have hsum_split : ∑ t ∈ Finset.range (p * M), f p t * ∏ q ∈ S, f q t =
        (∑ a ∈ Finset.range p, f p a) * ∑ b ∈ Finset.range M, ∏ q ∈ S, f q b := by
      rw [sum_range_eq_sum_zmod (fun t : ℤ => f p t * ∏ q ∈ S, f q t),
          sum_range_eq_sum_zmod (f p),
          sum_range_eq_sum_zmod (fun t : ℤ => ∏ q ∈ S, f q t)]
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      let e := ZMod.chineseRemainder hcop
      refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
      have hex : e x = ((x.val : ZMod p), (x.val : ZMod M)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        exact map_natCast e x.val
      have h1 : f p (x.val : ℤ) = f p ((e x).1.val : ℤ) := by
        apply periodic_congr hper_p
        have hz : ((x.val : ℤ) : ZMod p) = (((e x).1.val : ℤ) : ZMod p) := by
          simp only [Int.cast_natCast, ZMod.natCast_zmod_val, hex]
        have hdvd : (p : ℤ) ∣ ((x.val : ℤ) - ((e x).1.val : ℤ)) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by rw [Int.cast_sub, sub_eq_zero]; exact hz)
        exact Int.modEq_iff_dvd.mpr (by rcases hdvd with ⟨c, hc⟩; exact ⟨-c, by linarith⟩)
      have h2 : (∏ q ∈ S, f q (x.val : ℤ)) = ∏ q ∈ S, f q ((e x).2.val : ℤ) := by
        refine Finset.prod_congr rfl fun q hq => ?_
        apply periodic_congr (hper' q hq)
        have hqM : q ∣ M := Finset.dvd_prod_of_mem id hq
        have hz : ((x.val : ℤ) : ZMod M) = (((e x).2.val : ℤ) : ZMod M) := by
          simp only [Int.cast_natCast, ZMod.natCast_zmod_val, hex]
        have hdvdM : (M : ℤ) ∣ ((x.val : ℤ) - ((e x).2.val : ℤ)) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (by rw [Int.cast_sub, sub_eq_zero]; exact hz)
        exact Int.modEq_iff_dvd.mpr ((Int.ofNat_dvd.mpr hqM).trans (by
          rcases hdvdM with ⟨c, hc⟩; exact ⟨-c, by linarith⟩))
      rw [h1, h2]
      rfl
    rw [← ih hS' hper']
    unfold E_avg
    rw [hsum_split, Nat.cast_mul]
    ring

/-- Counting integers in `1..T` congruent to `a mod q` differs from `T/q` by at most `1`. -/
lemma card_Icc_modEq_sub_div_le_one {T q : ℕ} (hq : 0 < q) (a : ℤ) :
    |(((Finset.Icc 1 T).filter (fun t : ℕ => (t : ℤ) ≡ a [ZMOD q])).card : ℝ) - (T : ℝ) / q| ≤ 1 := by
  set k := T / q
  set rem := T % q
  have hT : T = k * q + rem := (Nat.div_add_mod' T q).symm
  have hrem : rem < q := Nat.mod_lt T hq
  -- Each block `(j*q, (j+1)*q]` has exactly 1 element ≡ a [ZMOD q]
  have hblock : ∀ m : ℕ, ((Finset.Ioc m (m + q)).filter (fun t : ℕ => (t : ℤ) ≡ a [ZMOD q])).card = 1 := by
    intro m
    let r : ℕ := ((a - (m + 1 : ℕ) : ℤ) % (q : ℤ)).toNat
    have hr_lt : r < q := by
      have hpos : (0 : ℤ) < q := by exact_mod_cast hq
      have h0 : 0 ≤ (a - (m + 1 : ℕ) : ℤ) % q := Int.emod_nonneg _ hpos.ne'
      have hlt : (a - (m + 1 : ℕ) : ℤ) % q < q := Int.emod_lt_of_pos _ hpos
      omega
    have hmem : m + 1 + r ∈ (Finset.Ioc m (m + q)).filter (fun t : ℕ => (t : ℤ) ≡ a [ZMOD q]) := by
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hpos : (0 : ℤ) < q := by exact_mod_cast hq
      have h0 : 0 ≤ (a - (m + 1 : ℕ) : ℤ) % q := Int.emod_nonneg _ hpos.ne'
      have hr_eq : (r : ℤ) = (a - (m + 1 : ℕ) : ℤ) % q := Int.toNat_of_nonneg h0
      rw [Int.modEq_iff_dvd]
      have hdiv := Int.emod_add_mul_ediv (a - (m + 1 : ℕ) : ℤ) q
      exact ⟨(a - (m + 1 : ℕ) : ℤ) / q, by push_cast [hr_eq] at hdiv ⊢; linarith⟩
    rw [Finset.card_eq_one]
    refine ⟨m + 1 + r, Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun t ht => ?_⟩⟩
    have ht1 := Finset.mem_filter.mp ht
    have hm1 := Finset.mem_filter.mp hmem
    have hI1 := Finset.mem_Ioc.mp ht1.1
    have hI2 := Finset.mem_Ioc.mp hm1.1
    have hcong : (t : ℤ) ≡ (m + 1 + r : ℕ) [ZMOD q] := ht1.2.trans hm1.2.symm
    have hdvd : (q : ℤ) ∣ ((t : ℤ) - (m + 1 + r : ℕ)) := hcong.symm.dvd
    rcases hdvd with ⟨c, hc⟩
    have hlt1 : - (q : ℤ) < (t : ℤ) - (m + 1 + r : ℕ) := by omega
    have hlt2 : (t : ℤ) - (m + 1 + r : ℕ) < q := by omega
    have hc0 : c = 0 := by nlinarith
    rw [hc0, mul_zero] at hc
    omega
  -- Count on `Icc 1 (k * q)` equals `k`
  have hfull : ∀ j : ℕ, ((Finset.Icc 1 (j * q)).filter (fun t : ℕ => (t : ℤ) ≡ a [ZMOD q])).card = j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hsplit : Finset.Icc 1 ((j + 1) * q) = Finset.Icc 1 (j * q) ∪ Finset.Ioc (j * q) (j * q + q) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        have : (j + 1) * q = j * q + q := by ring
        omega
      have hdisj : Disjoint (Finset.Icc 1 (j * q)) (Finset.Ioc (j * q) (j * q + q)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at ht1 ht2
        omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          ih, hblock]
  -- Split `Icc 1 T = Icc 1 (k*q) ∪ Ioc (k*q) T`
  have hsplitT : Finset.Icc 1 T = Finset.Icc 1 (k * q) ∪ Finset.Ioc (k * q) T := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisjT : Disjoint (Finset.Icc 1 (k * q)) (Finset.Ioc (k * q) T) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at ht1 ht2; omega
  have hcard_eq : ((Finset.Icc 1 T).filter (fun t : ℕ => (t : ℤ) ≡ a [ZMOD q])).card =
      k + ((Finset.Ioc (k * q) T).filter (fun t : ℕ => (t : ℤ) ≡ a [ZMOD q])).card := by
    rw [hsplitT, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisjT.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        hfull k]
  have hrem_le : ((Finset.Ioc (k * q) T).filter (fun t : ℕ => (t : ℤ) ≡ a [ZMOD q])).card ≤ 1 := by
    calc ((Finset.Ioc (k * q) T).filter (fun t : ℕ => (t : ℤ) ≡ a [ZMOD q])).card
      _ ≤ ((Finset.Ioc (k * q) (k * q + q)).filter (fun t : ℕ => (t : ℤ) ≡ a [ZMOD q])).card := by
          refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
          intro t ht
          simp only [Finset.mem_Ioc] at ht ⊢; omega
      _ = 1 := hblock (k * q)
  have hTdiv : (T : ℝ) / q = (k : ℝ) + (rem : ℝ) / q := by
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [hT, Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_right₀ _ hq0]
  have hrem0 : (0 : ℝ) ≤ (rem : ℝ) / q := by positivity
  have hrem1 : (rem : ℝ) / q ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hq : (0 : ℝ) < q)]
    exact_mod_cast hrem.le
  rw [hcard_eq, Nat.cast_add, hTdiv, abs_le]
  have hrc : (((Finset.Ioc (k * q) T).filter (fun t : ℕ => (t : ℤ) ≡ a [ZMOD q])).card : ℝ) ≤ 1 := by
    exact_mod_cast hrem_le
  have hrc0 : (0 : ℝ) ≤ ((Finset.Ioc (k * q) T).filter (fun t : ℕ => (t : ℤ) ≡ a [ZMOD q])).card :=
    Nat.cast_nonneg _
  constructor <;> linarith

end Sec2


section Sec3

open scoped Nat Classical
open Finset Real Filter

/-- Parameter `z(x) = x^6`. -/
def zParam (x : ℕ) : ℕ := x ^ 6

/-- Parameter `y(x) = ⌊exp(x / (log x)^5)⌋₊`. -/
noncomputable def yParam (x : ℕ) : ℕ := ⌊Real.exp ((x : ℝ) / (Real.log x) ^ 5)⌋₊

/-- Parameter `D(x) = ⌊exp(x / 4)⌋₊`. -/
noncomputable def DParam (x : ℕ) : ℕ := ⌊Real.exp ((x : ℝ) / 4)⌋₊

/-- Parameter `T(x) = ⌊exp(x)⌋₊`. -/
noncomputable def TParam (x : ℕ) : ℕ := ⌊Real.exp (x : ℝ)⌋₊

/-- Parameter `β(x) = (log y(x))⁻¹`. -/
noncomputable def βParam (x : ℕ) : ℝ := (Real.log (yParam x : ℝ))⁻¹

/-- Parameter `u(x) = β(x) * log D(x)`. -/
noncomputable def uParam (x : ℕ) : ℝ := βParam x * Real.log (DParam x : ℝ)

/-- Prime set `S₀(x) = {p prime : z(x) < p ≤ y(x)}`. -/
noncomputable def S0 (x : ℕ) : Finset ℕ := primesIoc (zParam x) (yParam x)

/-- Product `P₀(x) = ∏_{p ∈ S₀(x)} p`. -/
noncomputable def P0 (x : ℕ) : ℕ := ∏ p ∈ S0 x, p

/-- Shift-difference product `Δ(s) = ∏_{i} ∏_{j ≠ i} |s_i - s_j|` (permutation-invariant). -/
def Delta {k : ℕ} (s : Fin k → ℤ) : ℕ :=
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (· ≠ i), (s i - s j).natAbs

/-- Surviving prime set `S*(x, s) = {p ∈ S₀(x) : p ∤ Δ(s)}`. -/
noncomputable def Sstar (x : ℕ) {k : ℕ} (s : Fin k → ℤ) : Finset ℕ :=
  (S0 x).filter (fun p => ¬ p ∣ Delta s)

/-- Surviving product `P*(x, s) = ∏_{p ∈ S*(x, s)} p`. -/
noncomputable def Pstar (x : ℕ) {k : ℕ} (s : Fin k → ℤ) : ℕ :=
  ∏ p ∈ Sstar x s, p

/-- Divisor sum `U₀(x) = ∑_{d ∣ P₀(x)} 1 / φ(d)`. -/
noncomputable def U0 (x : ℕ) : ℝ :=
  ∑ d ∈ (P0 x).divisors, (1 : ℝ) / d.totient

/-- Divisor sum `U*(x, s) = ∑_{d ∣ P*(x, s)} 1 / φ(d)`. -/
noncomputable def Ustar (x : ℕ) {k : ℕ} (s : Fin k → ℤ) : ℝ :=
  ∑ d ∈ (Pstar x s).divisors, (1 : ℝ) / d.totient

/-- Weighted divisor sum `U_γ(x, s, γ) = ∑_{d ∣ P*(x, s)} d^γ / φ(d)`. -/
noncomputable def Ugamma (x : ℕ) {k : ℕ} (s : Fin k → ℤ) (γ : ℝ) : ℝ :=
  ∑ d ∈ (Pstar x s).divisors, (d : ℝ) ^ γ / d.totient

/-- Normalization `B₀(x) = ∑_{d ∣ P₀(x), d > 1} 1 / (φ(d) log d)`. -/
noncomputable def B0 (x : ℕ) : ℝ :=
  ∑ d ∈ (P0 x).divisors.filter (1 < ·), (1 : ℝ) / (d.totient * Real.log d)

/-- Normalization `B*(x, s) = ∑_{d ∣ P*(x, s), d > 1} 1 / (φ(d) log d)`. -/
noncomputable def Bstar (x : ℕ) {k : ℕ} (s : Fin k → ℤ) : ℝ :=
  ∑ d ∈ (Pstar x s).divisors.filter (1 < ·), (1 : ℝ) / (d.totient * Real.log d)

/-- Sieve coefficient `a(1) = 1`, `a(d) = -1 / (B* log d)` for `d > 1`. -/
noncomputable def aCoeff (x : ℕ) {k : ℕ} (s : Fin k → ℤ) (d : ℕ) : ℝ :=
  if d = 1 then 1 else -(1 : ℝ) / (Bstar x s * Real.log d)

/-- Diagonal norm `A(x, s) = ∑_{d ∣ P*(x, s)} a(d)^2 / φ(d)`. -/
noncomputable def Aval (x : ℕ) {k : ℕ} (s : Fin k → ℤ) : ℝ :=
  ∑ d ∈ (Pstar x s).divisors, (aCoeff x s d) ^ 2 / d.totient

/-- Tilted diagonal norm `A_γ(x, s, γ) = ∑_{d ∣ P*(x, s)} a(d)^2 d^γ / φ(d)`. -/
noncomputable def Agamma (x : ℕ) {k : ℕ} (s : Fin k → ℤ) (γ : ℝ) : ℝ :=
  ∑ d ∈ (Pstar x s).divisors, (aCoeff x s d) ^ 2 * (d : ℝ) ^ γ / d.totient

/-- Absolute lower and upper constants for `B*`. -/
noncomputable def bLo : ℝ := Real.exp (-42) / 192
noncomputable def bHi : ℝ := 2 * Real.exp 42

/-- Absolute constant `C_a` for `∑_{d ∣ P*, d > 1} |a(d)| d^γ / φ(d)`. -/
noncomputable def CaConst : ℝ := (2 * Real.exp (4 * Real.exp 2 + 44)) / bLo

/-- Absolute constant `C₁` for `A_γ ≤ A + C₁ * γ`. -/
noncomputable def C1Const : ℝ := CaConst / bLo

/-- Absolute constant `C_div` for `∑_{d ∣ P*, q ∣ d} |a(d)| / φ(d) ≤ C_div / q`. -/
noncomputable def CdivConst : ℝ := (2 * (1 + 2 * Real.exp 42)) / bLo

lemma bLo_pos : 0 < bLo := by unfold bLo; positivity
lemma bHi_pos : 0 < bHi := by unfold bHi; positivity
lemma CaConst_pos : 0 < CaConst := by unfold CaConst; have := bLo_pos; positivity
lemma C1Const_pos : 0 < C1Const := by unfold C1Const; have := CaConst_pos; have := bLo_pos; positivity
lemma CdivConst_pos : 0 < CdivConst := by unfold CdivConst; have := bLo_pos; positivity

lemma S0_prime {x p : ℕ} (hp : p ∈ S0 x) : p.Prime :=
  (mem_primesIoc.mp hp).1

lemma Sstar_subset_S0 {x k : ℕ} {s : Fin k → ℤ} : Sstar x s ⊆ S0 x :=
  Finset.filter_subset _ _

lemma Sstar_prime {x k : ℕ} {s : Fin k → ℤ} {p : ℕ} (hp : p ∈ Sstar x s) : p.Prime :=
  S0_prime (Sstar_subset_S0 hp)

lemma Pstar_dvd_P0 {x k : ℕ} {s : Fin k → ℤ} : Pstar x s ∣ P0 x :=
  Finset.prod_dvd_prod_of_subset _ _ id Sstar_subset_S0

lemma P0_pos (x : ℕ) : 0 < P0 x := prod_primes_pos (fun _ hp => S0_prime hp)
lemma Pstar_pos (x : ℕ) {k : ℕ} (s : Fin k → ℤ) : 0 < Pstar x s :=
  prod_primes_pos (fun _ hp => Sstar_prime hp)

/-- Permutation invariance of `Delta`, `Sstar`, `Pstar`, `Bstar`, `aCoeff`, `Aval`, `Agamma`. -/
lemma Delta_comp_equiv {k : ℕ} (s : Fin k → ℤ) (σ : Equiv.Perm (Fin k)) :
    Delta (s ∘ σ) = Delta s := by
  unfold Delta
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  refine Finset.prod_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact fun h => hj (σ.injective h)
  · intro j₁ _ j₂ _ h; exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => hj (by rw [← h, σ.apply_symm_apply])
  · intro j _; rfl

lemma Sstar_comp_equiv (x : ℕ) {k : ℕ} (s : Fin k → ℤ) (σ : Equiv.Perm (Fin k)) :
    Sstar x (s ∘ σ) = Sstar x s := by
  simp [Sstar, Delta_comp_equiv]

lemma Pstar_comp_equiv (x : ℕ) {k : ℕ} (s : Fin k → ℤ) (σ : Equiv.Perm (Fin k)) :
    Pstar x (s ∘ σ) = Pstar x s := by
  simp [Pstar, Sstar_comp_equiv]

lemma Bstar_comp_equiv (x : ℕ) {k : ℕ} (s : Fin k → ℤ) (σ : Equiv.Perm (Fin k)) :
    Bstar x (s ∘ σ) = Bstar x s := by
  simp [Bstar, Pstar_comp_equiv]

lemma aCoeff_comp_equiv (x : ℕ) {k : ℕ} (s : Fin k → ℤ) (σ : Equiv.Perm (Fin k)) :
    aCoeff x (s ∘ σ) = aCoeff x s := by
  ext d; simp [aCoeff, Bstar_comp_equiv]

/-- Elementary inequality `exp v - 1 ≤ v * exp v` for all `v : ℝ`. -/
lemma exp_sub_one_le_mul_exp (v : ℝ) : Real.exp v - 1 ≤ v * Real.exp v := by
  have h1 : 1 - v ≤ Real.exp (-v) := by
    have := Real.add_one_le_exp (-v); linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos v).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

/-- Union bound for finite sums of nonnegative terms. -/
lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq α] (s : Finset β) (t : β → Finset α)
    (f : α → ℝ) (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ b ∈ s, ∑ x ∈ t b, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hbs]
    have hnn_u : ∀ x ∈ t b ∪ s.biUnion t, 0 ≤ f x := fun x hx =>
      hf x (by rwa [Finset.biUnion_insert])
    have h1 : ∑ x ∈ t b ∪ s.biUnion t, f x ≤
        (∑ x ∈ t b, f x) + ∑ x ∈ s.biUnion t, f x := by
      have hsub := Finset.sum_union_inter (s₁ := t b) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t b ∩ s.biUnion t, f x :=
        Finset.sum_nonneg fun x hx => hnn_u x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
      linarith
    have h2 : ∑ x ∈ s.biUnion t, f x ≤ ∑ c ∈ s, ∑ x ∈ t c, f x :=
      ih fun x hx => hnn_u x (Finset.mem_union_right _ hx)
    linarith

/-- Clean direct proof that `(log t)^m / t^r → 0` for `r > 0`. -/
lemma tendsto_log_pow_div_rpow (m : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => (Real.log t) ^ m / t ^ r) atTop (nhds 0) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [pow_zero]
    refine (tendsto_rpow_neg_atTop hr).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht.le, one_div]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have h1 := (isLittleO_log_rpow_atTop (div_pos hr hm_pos)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun t : ℝ => (Real.log t / t ^ (r / (m : ℝ))) ^ m) atTop (nhds (0 ^ m)) :=
      h1.pow m
    rw [zero_pow hm] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [div_pow, ← Real.rpow_natCast (t ^ (r / (m : ℝ))) m, ← Real.rpow_mul ht.le,
        div_mul_cancel₀ _ hm_pos.ne']

/-- Asymptotic properties of `zParam`, `yParam`, `DParam`, `TParam`, `βParam`, `uParam`. -/
lemma params_eventually_good :
    ∀ᶠ x : ℕ in atTop,
      2 ≤ x ∧
      3 ≤ zParam x ∧
      x < zParam x ∧
      zParam x ≤ yParam x ∧
      4 ≤ yParam x ∧
      (1 / 2 : ℝ) * ((x : ℝ) / (Real.log x) ^ 5) ≤ Real.log (yParam x : ℝ) ∧
      Real.log (yParam x : ℝ) ≤ (x : ℝ) / (Real.log x) ^ 5 ∧
      (x : ℝ) / 5 ≤ Real.log (DParam x : ℝ) ∧
      Real.log (DParam x : ℝ) ≤ (x : ℝ) / 4 ∧
      (1 / 2 : ℝ) * Real.exp (x : ℝ) ≤ (TParam x : ℝ) ∧
      1 ≤ DParam x ∧
      1 ≤ TParam x ∧
      (Real.log x) ^ 5 / 5 ≤ uParam x ∧
      (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ ∑ p ∈ S0 x, (1 : ℝ) / p ∧
      ∑ p ∈ S0 x, (1 : ℝ) / p ≤ 6 * Real.log (x : ℝ) ∧
      Real.exp 42 / (x : ℝ) ^ 2 ≤ Real.exp (-42) / 192 ∧
      1 ≤ bLo * (6 * Real.log (x : ℝ)) := by
  have hlog_div : Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ 6 / (x : ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.rpow_one] using
      (tendsto_log_pow_div_rpow 6 (r := 1) one_pos).comp tendsto_natCast_atTop_atTop
  have hlog_div5 : Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ 5 / (x : ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.rpow_one] using
      (tendsto_log_pow_div_rpow 5 (r := 1) one_pos).comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) atTop (nhds 0) := by
    have h := (tendsto_log_pow_div_rpow 1 (r := 1) one_pos).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def, pow_one, Real.rpow_one] using h
  have hlog_inf : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinvx2 : Tendsto (fun x : ℕ => Real.exp 42 / (x : ℝ) ^ 2) atTop (nhds 0) := by
    have : Tendsto (fun x : ℕ => (x : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop this
  have h1 := (hlog_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
  have h2 := (hlog_div5.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
  have h3 := (hloglog.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
  have h4 := hlog_inf.eventually_ge_atTop (max 200 (1 / bLo))
  have h5 := hinvx2.eventually (gt_mem_nhds (div_pos (Real.exp_pos (-42)) (by norm_num : (0 : ℝ) < 192)))
  have h6 := eventually_ge_atTop (1000 : ℕ)
  filter_upwards [h1, h2, h3, h4, h5, h6] with x hx1 hx2 hx3 hx4 hx5 hx6
  have hx_real : (1000 : ℝ) ≤ x := by exact_mod_cast hx6
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlogx_ge : (200 : ℝ) ≤ Real.log x := le_trans (le_max_left _ _) hx4
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx_bLo : 1 / bLo ≤ Real.log x := le_trans (le_max_right _ _) hx4
  have hE_ge : 100 * Real.log x ≤ (x : ℝ) / (Real.log x) ^ 5 := by
    have hpow_pos : 0 < (Real.log (x : ℝ)) ^ 5 := pow_pos hlogx_pos 5
    have hmul : (Real.log (x : ℝ)) ^ 6 < (x : ℝ) / 100 := by
      have := (div_lt_iff₀ hx_pos).mp hx1
      linarith
    rw [le_div_iff₀ hpow_pos]
    have hpow6 : 100 * Real.log x * (Real.log x) ^ 5 = 100 * (Real.log x) ^ 6 := by ring
    linarith
  have hE_ge_100 : (100 : ℝ) ≤ (x : ℝ) / (Real.log x) ^ 5 := by linarith
  have hexpE_ge : Real.exp 100 ≤ Real.exp ((x : ℝ) / (Real.log x) ^ 5) :=
    Real.exp_le_exp.mpr hE_ge_100
  have hexpE_ge2 : (10 : ℝ) ≤ Real.exp ((x : ℝ) / (Real.log x) ^ 5) := by
    have h10 : (10 : ℝ) ≤ Real.exp 100 := by
      have := Real.add_one_le_exp (100 : ℝ); linarith
    linarith
  have hy_upper : (yParam x : ℝ) ≤ Real.exp ((x : ℝ) / (Real.log x) ^ 5) :=
    Nat.floor_le (Real.exp_pos _).le
  have hy_lower_raw : Real.exp ((x : ℝ) / (Real.log x) ^ 5) - 1 < (yParam x : ℝ) :=
    Nat.sub_one_lt_floor _
  have hy_lower : (1 / 2 : ℝ) * Real.exp ((x : ℝ) / (Real.log x) ^ 5) ≤ (yParam x : ℝ) := by
    linarith
  have hy_pos : (0 : ℝ) < (yParam x : ℝ) := by linarith
  have hlogy_upper : Real.log (yParam x : ℝ) ≤ (x : ℝ) / (Real.log x) ^ 5 := by
    calc Real.log (yParam x : ℝ)
      _ ≤ Real.log (Real.exp ((x : ℝ) / (Real.log x) ^ 5)) := Real.log_le_log hy_pos hy_upper
      _ = (x : ℝ) / (Real.log x) ^ 5 := Real.log_exp _
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlogy_lower : (1 / 2 : ℝ) * ((x : ℝ) / (Real.log x) ^ 5) ≤ Real.log (yParam x : ℝ) := by
    have h := Real.log_le_log (by positivity) hy_lower
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at h
    linarith
  have hz_le_y : zParam x ≤ yParam x := by
    have hz_real : (zParam x : ℝ) = (x : ℝ) ^ 6 := by simp [zParam]
    have hlogz : Real.log (zParam x : ℝ) = 6 * Real.log x := by
      rw [hz_real, Real.log_pow]; ring
    have hlt : Real.log (zParam x : ℝ) ≤ Real.log (yParam x : ℝ) := by linarith
    have hzpos : (0 : ℝ) < (zParam x : ℝ) := by rw [hz_real]; positivity
    exact_mod_cast (Real.log_le_log_iff hzpos hy_pos).mp hlt
  have hy_ge4 : 4 ≤ yParam x := by
    have : (4 : ℝ) ≤ (yParam x : ℝ) := by linarith
    exact_mod_cast this
  have hD_upper : (DParam x : ℝ) ≤ Real.exp ((x : ℝ) / 4) := Nat.floor_le (Real.exp_pos _).le
  have hD_lower_raw : Real.exp ((x : ℝ) / 4) - 1 < (DParam x : ℝ) := Nat.sub_one_lt_floor _
  have hexpD_ge : (10 : ℝ) ≤ Real.exp ((x : ℝ) / 4) := by
    have := Real.add_one_le_exp ((x : ℝ) / 4); linarith
  have hD_lower : (1 / 2 : ℝ) * Real.exp ((x : ℝ) / 4) ≤ (DParam x : ℝ) := by linarith
  have hD_pos : (0 : ℝ) < (DParam x : ℝ) := by linarith
  have hlogD_upper : Real.log (DParam x : ℝ) ≤ (x : ℝ) / 4 := by
    calc Real.log (DParam x : ℝ)
      _ ≤ Real.log (Real.exp ((x : ℝ) / 4)) := Real.log_le_log hD_pos hD_upper
      _ = (x : ℝ) / 4 := Real.log_exp _
  have hlogD_lower : (x : ℝ) / 5 ≤ Real.log (DParam x : ℝ) := by
    have h := Real.log_le_log (by positivity) hD_lower
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at h
    linarith
  have hT_lower : (1 / 2 : ℝ) * Real.exp (x : ℝ) ≤ (TParam x : ℝ) := by
    have hraw : Real.exp (x : ℝ) - 1 < (TParam x : ℝ) := Nat.sub_one_lt_floor _
    have hexp : (10 : ℝ) ≤ Real.exp (x : ℝ) := by
      have := Real.add_one_le_exp (x : ℝ); linarith
    linarith
  have hu_ge : (Real.log x) ^ 5 / 5 ≤ uParam x := by
    unfold uParam βParam
    have hlogy_pos : 0 < Real.log (yParam x : ℝ) := by linarith
    rw [inv_mul_eq_div, le_div_iff₀ hlogy_pos]
    calc (Real.log x) ^ 5 / 5 * Real.log (yParam x : ℝ)
      _ ≤ (Real.log x) ^ 5 / 5 * ((x : ℝ) / (Real.log x) ^ 5) :=
          mul_le_mul_of_nonneg_left hlogy_upper (by positivity)
      _ = (x : ℝ) / 5 := by field_simp
      _ ≤ Real.log (DParam x : ℝ) := hlogD_lower
  -- Mertens 2nd bounds on `∑_{p ∈ S0 x} 1/p`
  have hz3 : (3 : ℝ) ≤ (zParam x : ℝ) := by
    have : 3 ≤ zParam x := by
      unfold zParam
      exact le_trans (by norm_num : 3 ≤ 1000 ^ 6) (Nat.pow_le_pow_left hx6 6)
    exact_mod_cast this
  have hy3 : (3 : ℝ) ≤ (yParam x : ℝ) := by exact_mod_cast (show 3 ≤ yParam x by omega)
  have hS0_split : ∑ p ∈ S0 x, (1 : ℝ) / p =
      (∑ p ∈ primesIcc (yParam x), (1 : ℝ) / p) - ∑ p ∈ primesIcc (zParam x), (1 : ℝ) / p := by
    have hdisj : Disjoint (primesIcc (zParam x)) (S0 x) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [mem_primesIcc] at hp1
      rw [S0, mem_primesIoc] at hp2
      omega
    have hunion : primesIcc (zParam x) ∪ S0 x = primesIcc (yParam x) := by
      ext p
      simp only [Finset.mem_union, mem_primesIcc, S0, mem_primesIoc]
      constructor
      · rintro (⟨hp, hle⟩ | ⟨hp, _, hle⟩)
        · exact ⟨hp, hle.trans hz_le_y⟩
        · exact ⟨hp, hle⟩
      · rintro ⟨hp, hle⟩
        by_cases h : p ≤ zParam x
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, by omega, hle⟩
    have := Finset.sum_union hdisj (f := fun p : ℕ => (1 : ℝ) / p)
    rw [hunion] at this
    linarith
  have hm_y := abs_le.mp (mertens_second_bounds hy3)
  have hm_z := abs_le.mp (mertens_second_bounds hz3)
  rw [Nat.floor_natCast] at hm_y hm_z
  have hlogz_eq : Real.log (zParam x : ℝ) = 6 * Real.log x := by
    simp only [zParam, Nat.cast_pow, Real.log_pow]; ring
  have hloglogz : Real.log (Real.log (zParam x : ℝ)) = Real.log 6 + Real.log (Real.log x) := by
    rw [hlogz_eq, Real.log_mul (by norm_num) hlogx_pos.ne']
  have hlog6 : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
  have hloglogy_upper : Real.log (Real.log (yParam x : ℝ)) ≤ Real.log x := by
    have hlogy_pos : 0 < Real.log (yParam x : ℝ) := by linarith
    calc Real.log (Real.log (yParam x : ℝ))
      _ ≤ Real.log ((x : ℝ) / (Real.log x) ^ 5) := Real.log_le_log hlogy_pos hlogy_upper
      _ = Real.log x - 5 * Real.log (Real.log x) := by
          rw [Real.log_div hx_pos.ne' (pow_ne_zero 5 hlogx_pos.ne'), Real.log_pow]
          push_cast; ring
      _ ≤ Real.log x := by
          have : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
          linarith
  have hloglogy_lower : Real.log x - 5 * Real.log (Real.log x) - 1 ≤ Real.log (Real.log (yParam x : ℝ)) := by
    have h := Real.log_le_log (by positivity) hlogy_lower
    rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv,
        Real.log_div hx_pos.ne' (pow_ne_zero 5 hlogx_pos.ne'), Real.log_pow] at h
    push_cast at h
    linarith
  have hloglogx_small : Real.log (Real.log x) ≤ (1 / 100 : ℝ) * Real.log x := by
    have := (div_lt_iff₀ hlogx_pos).mp hx3
    linarith
  have hsum_lower : (1 / 2 : ℝ) * Real.log x ≤ ∑ p ∈ S0 x, (1 : ℝ) / p := by
    rw [hS0_split]
    linarith
  have hsum_upper : ∑ p ∈ S0 x, (1 : ℝ) / p ≤ 6 * Real.log x := by
    rw [hS0_split]
    have hllz0 : 0 ≤ Real.log (Real.log (zParam x : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hz3_nat : 3 ≤ zParam x := by
    unfold zParam
    exact le_trans (by norm_num : 3 ≤ 1000 ^ 6) (Nat.pow_le_pow_left hx6 6)
  have hx_lt_z : x < zParam x := by
    unfold zParam
    simpa only [pow_one] using Nat.pow_lt_pow_right (by omega : 1 < x) (by omega : 1 < 6)
  refine ⟨by omega, hz3_nat, hx_lt_z, hz_le_y, hy_ge4,
    hlogy_lower, hlogy_upper, hlogD_lower, hlogD_upper, hT_lower,
    by exact_mod_cast (show (1 : ℝ) ≤ DParam x by linarith),
    by exact_mod_cast (show (1 : ℝ) ≤ TParam x by
      have : (2 : ℝ) ≤ Real.exp (x : ℝ) := by have := Real.add_one_le_exp (x : ℝ); linarith
      linarith),
    hu_ge, hsum_lower, hsum_upper, hx5.le, ?_⟩
  have h1 : 1 ≤ bLo * Real.log x := by
    have := mul_le_mul_of_nonneg_left hlogx_bLo bLo_pos.le
    rwa [mul_one_div_cancel bLo_pos.ne'] at this
  nlinarith [bLo_pos]

/- ### Lemma 3.2: Exceptional Primes -/

/-- For `p ∈ S*(x, s)` and `i ≠ j`, `s i ≢ s j [ZMOD p]`. -/
lemma Sstar_not_dvd_sub {x k : ℕ} {s : Fin k → ℤ} {p : ℕ} (hp : p ∈ Sstar x s)
    {i j : Fin k} (hij : i ≠ j) : ¬ ((p : ℤ) ∣ s i - s j) := by
  intro hdvd
  have hnat : p ∣ (s i - s j).natAbs := Int.natCast_dvd.mp hdvd
  have hmem : j ∈ Finset.univ.filter (· ≠ i) := by
    simp [hij.symm]
  have h1 : (s i - s j).natAbs ∣ ∏ l ∈ Finset.univ.filter (· ≠ i), (s i - s l).natAbs :=
    Finset.dvd_prod_of_mem _ hmem
  have h2 : (∏ l ∈ Finset.univ.filter (· ≠ i), (s i - s l).natAbs) ∣ Delta s :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  exact (Finset.mem_filter.mp hp).2 (hnat.trans (h1.trans h2))

/-- Lemma 3.2: `∑_{p ∈ S₀ \ S*} 1 / p ≤ 1 / (x^3 log x)`. -/
lemma exceptional_primes_sum_le {x k : ℕ} (hx : 2 ≤ x) (hk : k ≤ x)
    {s : Fin k → ℤ} (hs_inj : Function.Injective s)
    (hs_bd : ∀ i, |(s i : ℝ)| ≤ Real.exp (3 * (x : ℝ))) :
    ∑ p ∈ (S0 x).filter (fun p => p ∣ Delta s), (1 : ℝ) / p ≤
      1 / ((x : ℝ) ^ 3 * Real.log (x : ℝ)) := by
  set E := (S0 x).filter (fun p => p ∣ Delta s)
  have hE_prime : ∀ p ∈ E, p.Prime := fun p hp => S0_prime (Finset.mem_filter.mp hp).1
  have hDelta_pos : 0 < Delta s := by
    unfold Delta
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_filter.mp hj).2
    exact Int.natAbs_pos.mpr (sub_ne_zero.mpr fun h => hne (hs_inj h).symm)
  have hDelta_le : (Delta s : ℝ) ≤ (2 * Real.exp (3 * (x : ℝ))) ^ (k * k) := by
    have hstep : ∀ i : Fin k,
        (∏ j ∈ Finset.univ.filter (· ≠ i), ((s i - s j).natAbs : ℝ)) ≤
          (2 * Real.exp (3 * (x : ℝ))) ^ k := by
      intro i
      calc ∏ j ∈ Finset.univ.filter (· ≠ i), ((s i - s j).natAbs : ℝ)
        _ ≤ ∏ _j ∈ Finset.univ.filter (· ≠ i), (2 * Real.exp (3 * (x : ℝ))) := by
            refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => ?_
            have habs : ((s i - s j).natAbs : ℝ) = |(s i : ℝ) - (s j : ℝ)| := by
              rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
            rw [habs]
            calc |(s i : ℝ) - (s j : ℝ)|
              _ ≤ |(s i : ℝ)| + |(s j : ℝ)| := abs_sub _ _
              _ ≤ Real.exp (3 * x) + Real.exp (3 * x) := add_le_add (hs_bd i) (hs_bd j)
              _ = 2 * Real.exp (3 * x) := by ring
        _ = (2 * Real.exp (3 * (x : ℝ))) ^ (Finset.univ.filter (· ≠ i)).card := Finset.prod_const _
        _ ≤ (2 * Real.exp (3 * (x : ℝ))) ^ k := by
            refine pow_le_pow_right₀ ?_ ?_
            · have : (1 : ℝ) ≤ Real.exp (3 * (x : ℝ)) := Real.one_le_exp (by positivity)
              linarith
            · calc (Finset.univ.filter (· ≠ i)).card
                _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.filter_subset _ _)
                _ = k := by simp
    unfold Delta
    push_cast
    calc ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (· ≠ i), ((s i - s j).natAbs : ℝ)
      _ ≤ ∏ _i : Fin k, (2 * Real.exp (3 * (x : ℝ))) ^ k :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) fun i _ => hstep i
      _ = ((2 * Real.exp (3 * (x : ℝ))) ^ k) ^ k := by simp
      _ = (2 * Real.exp (3 * (x : ℝ))) ^ (k * k) := by rw [← pow_mul]
  have hprodE_dvd : (∏ p ∈ E, p) ∣ Delta s := by
    have hsub : E ⊆ (Delta s).primeFactors := by
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨hE_prime p hp, (Finset.mem_filter.mp hp).2, hDelta_pos.ne'⟩
    have h1 := Finset.prod_dvd_prod_of_subset E (Delta s).primeFactors id hsub
    exact h1.trans (Nat.prod_primeFactors_dvd (Delta s))
  have hprodE_le : (∏ p ∈ E, (p : ℝ)) ≤ (Delta s : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hDelta_pos hprodE_dvd
  have hz_pow_le : (zParam x : ℝ) ^ E.card ≤ (Delta s : ℝ) := by
    calc (zParam x : ℝ) ^ E.card
      _ = ∏ _p ∈ E, (zParam x : ℝ) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ E, (p : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
          have hgt := (mem_primesIoc.mp (Finset.mem_filter.mp hp).1).2.1
          exact_mod_cast hgt.le
      _ ≤ (Delta s : ℝ) := hprodE_le
  have hx_real : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hz_pos : (0 : ℝ) < (zParam x : ℝ) := by unfold zParam; positivity
  have hlog_card : (E.card : ℝ) * (6 * Real.log (x : ℝ)) ≤ 4 * (x : ℝ) ^ 3 := by
    have hlog := Real.log_le_log (pow_pos hz_pos E.card) (hz_pow_le.trans hDelta_le)
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlogz : Real.log (zParam x : ℝ) = 6 * Real.log (x : ℝ) := by
      simp only [zParam, Nat.cast_pow, Real.log_pow]; ring
    rw [hlogz] at hlog
    have hlog_rhs : Real.log (2 * Real.exp (3 * (x : ℝ))) ≤ 4 * (x : ℝ) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      linarith
    have hk_real : (k : ℝ) ≤ x := by exact_mod_cast hk
    have hkk : ((k * k : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 := by
      push_cast; nlinarith
    calc (E.card : ℝ) * (6 * Real.log (x : ℝ))
      _ ≤ ((k * k : ℕ) : ℝ) * Real.log (2 * Real.exp (3 * (x : ℝ))) := hlog
      _ ≤ (x : ℝ) ^ 2 * (4 * (x : ℝ)) :=
          mul_le_mul hkk hlog_rhs (Real.log_nonneg (by
            have : (1 : ℝ) ≤ Real.exp (3 * (x : ℝ)) := Real.one_le_exp (by positivity)
            linarith)) (by positivity)
      _ = 4 * (x : ℝ) ^ 3 := by ring
  have hcard_le : (E.card : ℝ) ≤ (x : ℝ) ^ 3 / Real.log (x : ℝ) := by
    rw [le_div_iff₀ hlogx_pos]
    have h6 : 6 * ((E.card : ℝ) * Real.log (x : ℝ)) ≤ 4 * (x : ℝ) ^ 3 := by
      linarith [show (E.card : ℝ) * (6 * Real.log (x : ℝ)) = 6 * ((E.card : ℝ) * Real.log (x : ℝ)) by ring]
    have hx3_nn : 0 ≤ (x : ℝ) ^ 3 := pow_nonneg (by linarith) 3
    linarith
  calc ∑ p ∈ E, (1 : ℝ) / p
    _ ≤ ∑ _p ∈ E, (1 : ℝ) / (zParam x : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hgt := (mem_primesIoc.mp (Finset.mem_filter.mp hp).1).2.1
        exact one_div_le_one_div_of_le hz_pos (by exact_mod_cast hgt.le)
    _ = (E.card : ℝ) / (zParam x : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ((x : ℝ) ^ 3 / Real.log (x : ℝ)) / (x : ℝ) ^ 6 := by
        have hz_eq : (zParam x : ℝ) = (x : ℝ) ^ 6 := by simp [zParam]
        rw [hz_eq]
        exact div_le_div_of_nonneg_right hcard_le (by positivity)
    _ = 1 / ((x : ℝ) ^ 3 * Real.log (x : ℝ)) := by
        have hx0 : (x : ℝ) ≠ 0 := by linarith
        have hl0 : Real.log (x : ℝ) ≠ 0 := hlogx_pos.ne'
        field_simp

/- ### Lemma 3.3: Divisor-Sum Estimates -/

/-- Bounds on `∏_{p ∈ primesIoc a b} (1 - 1/p)⁻¹` from Mertens' 3rd theorem. -/
lemma prod_primesIoc_inv_bounds {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    Real.exp (-42) * (Real.log b / Real.log a) ≤
        ∏ p ∈ primesIoc a b, (1 - (1 : ℝ) / p)⁻¹ ∧
      ∏ p ∈ primesIoc a b, (1 - (1 : ℝ) / p)⁻¹ ≤
        Real.exp 42 * (Real.log b / Real.log a) := by
  have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (3 : ℝ) ≤ b := by exact_mod_cast (ha.trans hab)
  have hma := mertens_third_bounds haR
  have hmb := mertens_third_bounds hbR
  rw [Nat.floor_natCast] at hma hmb
  have hdisj : Disjoint (primesIcc a) (primesIoc a b) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    rw [mem_primesIcc] at hp1; rw [mem_primesIoc] at hp2; omega
  have hunion : primesIcc a ∪ primesIoc a b = primesIcc b := by
    ext p; simp only [Finset.mem_union, mem_primesIcc, mem_primesIoc]
    constructor
    · rintro (⟨hp, hpa⟩ | ⟨hp, _, hpb⟩)
      · exact ⟨hp, hpa.trans hab⟩
      · exact ⟨hp, hpb⟩
    · rintro ⟨hp, hpb⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨hp, hpa⟩
      · exact Or.inr ⟨hp, by omega, hpb⟩
  have hprod_eq : (∏ p ∈ primesIcc a, (1 - (1 : ℝ) / p)⁻¹) *
      (∏ p ∈ primesIoc a b, (1 - (1 : ℝ) / p)⁻¹) =
      ∏ p ∈ primesIcc b, (1 - (1 : ℝ) / p)⁻¹ := by
    rw [← Finset.prod_union hdisj, hunion]
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hpa_pos : 0 < ∏ p ∈ primesIcc a, (1 - (1 : ℝ) / p)⁻¹ :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hloga_pos) hma.1
  have hpb_nn : 0 ≤ ∏ p ∈ primesIcc b, (1 - (1 : ℝ) / p)⁻¹ :=
    le_trans (mul_nonneg (Real.exp_pos _).le hlogb_pos.le) hmb.1
  have hquot : ∏ p ∈ primesIoc a b, (1 - (1 : ℝ) / p)⁻¹ =
      (∏ p ∈ primesIcc b, (1 - (1 : ℝ) / p)⁻¹) / ∏ p ∈ primesIcc a, (1 - (1 : ℝ) / p)⁻¹ := by
    rw [eq_div_iff hpa_pos.ne', mul_comm, hprod_eq]
  rw [hquot]
  constructor
  · calc Real.exp (-42) * (Real.log b / Real.log a)
      _ = (Real.exp (-20) * Real.log b) / (Real.exp 22 * Real.log a) := by
          rw [mul_div_mul_comm, ← Real.exp_sub]; norm_num
      _ ≤ (∏ p ∈ primesIcc b, (1 - (1 : ℝ) / p)⁻¹) / ∏ p ∈ primesIcc a, (1 - (1 : ℝ) / p)⁻¹ :=
          div_le_div₀ hpb_nn hmb.1 hpa_pos hma.2
  · calc (∏ p ∈ primesIcc b, (1 - (1 : ℝ) / p)⁻¹) / ∏ p ∈ primesIcc a, (1 - (1 : ℝ) / p)⁻¹
      _ ≤ (Real.exp 22 * Real.log b) / (Real.exp (-20) * Real.log a) :=
          div_le_div₀ (mul_nonneg (Real.exp_pos _).le hlogb_pos.le) hmb.2
            (mul_pos (Real.exp_pos _) hloga_pos) hma.1
      _ = Real.exp 42 * (Real.log b / Real.log a) := by
          rw [mul_div_mul_comm, ← Real.exp_sub]; norm_num

/-- Bounds on `U_p = ∑_{e ∣ ∏_{q ∈ S0, q < p} q} 1 / φ(e)` for `p ∈ S0 x`. -/
lemma Up_bounds {x p : ℕ} (hz3 : 3 ≤ zParam x) (hp : p ∈ S0 x) :
    (1 / 2 : ℝ) * Real.exp (-42) * (Real.log p / Real.log (zParam x)) ≤
        (∑ e ∈ (∏ q ∈ (S0 x).filter (· < p), q).divisors, (1 : ℝ) / e.totient) ∧
      (∑ e ∈ (∏ q ∈ (S0 x).filter (· < p), q).divisors, (1 : ℝ) / e.totient) ≤
        Real.exp 42 * (Real.log p / Real.log (zParam x)) := by
  have hp_mem := mem_primesIoc.mp hp
  have hp_prime : p.Prime := hp_mem.1
  have hz_lt_p : zParam x < p := hp_mem.2.1
  have hSlt_prime : ∀ q ∈ (S0 x).filter (· < p), q.Prime :=
    fun q hq => S0_prime (Finset.mem_filter.mp hq).1
  rw [sum_divisors_inv_totient hSlt_prime]
  have hset_eq : insert p ((S0 x).filter (· < p)) = primesIoc (zParam x) p := by
    ext q
    simp only [Finset.mem_insert, Finset.mem_filter, S0, mem_primesIoc]
    constructor
    · rintro (rfl | ⟨⟨hq, hzq, _⟩, hqp⟩)
      · exact ⟨hp_prime, hz_lt_p, le_rfl⟩
      · exact ⟨hq, hzq, hqp.le⟩
    · rintro ⟨hq, hzq, hqp⟩
      rcases eq_or_lt_of_le hqp with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hq, hzq, hqp.trans hp_mem.2.2⟩, hlt⟩
  have hp_not_in : p ∉ (S0 x).filter (· < p) := by simp
  have hprod_rel : (1 - (1 : ℝ) / p)⁻¹ *
      (∏ q ∈ (S0 x).filter (· < p), (1 - (1 : ℝ) / q)⁻¹) =
      ∏ q ∈ primesIoc (zParam x) p, (1 - (1 : ℝ) / q)⁻¹ := by
    rw [← hset_eq, Finset.prod_insert hp_not_in]
  have hbd := prod_primesIoc_inv_bounds hz3 hz_lt_p.le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
  have hfac_lo : (1 / 2 : ℝ) ≤ 1 - (1 : ℝ) / p := by
    have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hfac_hi : 1 - (1 : ℝ) / p ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / p := by positivity
    linarith
  have hfac_pos : 0 < 1 - (1 : ℝ) / p := by linarith
  have hprod_eq : ∏ q ∈ (S0 x).filter (· < p), (1 - (1 : ℝ) / q)⁻¹ =
      (1 - (1 : ℝ) / p) * ∏ q ∈ primesIoc (zParam x) p, (1 - (1 : ℝ) / q)⁻¹ := by
    rw [← hprod_rel, ← mul_assoc, mul_inv_cancel₀ hfac_pos.ne', one_mul]
  rw [hprod_eq]
  have hP_nn : 0 ≤ ∏ q ∈ primesIoc (zParam x) p, (1 - (1 : ℝ) / q)⁻¹ := by
    have : 0 < Real.log (zParam x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < zParam x))
    have : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    linarith [hbd.1, mul_nonneg (Real.exp_pos (-42)).le (div_nonneg (le_of_lt ‹0 < Real.log (p : ℝ)›) (le_of_lt ‹0 < Real.log (zParam x : ℝ)›))]
  constructor
  · calc (1 / 2 : ℝ) * Real.exp (-42) * (Real.log p / Real.log (zParam x))
      _ = (1 / 2 : ℝ) * (Real.exp (-42) * (Real.log p / Real.log (zParam x))) := by ring
      _ ≤ (1 - (1 : ℝ) / p) * ∏ q ∈ primesIoc (zParam x) p, (1 - (1 : ℝ) / q)⁻¹ :=
          mul_le_mul hfac_lo hbd.1 (by
            have h1 : 0 < Real.log (zParam x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < zParam x))
            have h2 : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
            positivity) hfac_pos.le
  · calc (1 - (1 : ℝ) / p) * ∏ q ∈ primesIoc (zParam x) p, (1 - (1 : ℝ) / q)⁻¹
      _ ≤ 1 * (Real.exp 42 * (Real.log p / Real.log (zParam x))) :=
          mul_le_mul hfac_hi hbd.2 hP_nn (by norm_num)
      _ = Real.exp 42 * (Real.log p / Real.log (zParam x)) := one_mul _

/-- Lemma 3.3(a): Bounds on `B₀(x)` and `∑_{d ∣ P₀, d > 1} 1 / (φ(d) (log d)^2)`. -/
lemma B0_and_sq_bounds {x : ℕ} (hx : 2 ≤ x) (hz3 : 3 ≤ zParam x) (hzy : zParam x ≤ yParam x)
    (hsum_lo : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ ∑ p ∈ S0 x, (1 : ℝ) / p)
    (hsum_hi : ∑ p ∈ S0 x, (1 : ℝ) / p ≤ 6 * Real.log (x : ℝ)) :
    Real.exp (-42) / 96 ≤ B0 x ∧
    B0 x ≤ bHi ∧
    ∑ d ∈ (P0 x).divisors.filter (1 < ·), (1 : ℝ) / (d.totient * (Real.log d) ^ 2) ≤
      12 * Real.exp 42 / (Real.log (zParam x : ℝ)) ^ 2 := by
  have hS0p : ∀ p ∈ S0 x, p.Prime := fun _ hp => S0_prime hp
  have hlogz_eq : Real.log (zParam x : ℝ) = 6 * Real.log (x : ℝ) := by
    simp only [zParam, Nat.cast_pow, Real.log_pow]; ring
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hlogz_pos : 0 < Real.log (zParam x : ℝ) := by linarith
  -- Split B0 by largest prime factor
  have hB0_split : B0 x = ∑ p ∈ S0 x,
      (1 / ((p : ℝ) - 1)) * ∑ e ∈ (∏ q ∈ (S0 x).filter (· < p), q).divisors,
        (1 : ℝ) / (e.totient * Real.log ((p * e : ℕ) : ℝ)) := by
    unfold B0 P0
    rw [sum_divisors_gt_one_split_maxPrime hS0p]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime := S0_prime hp
    have hSlt : ∀ q ∈ (S0 x).filter (· < p), q.Prime := fun q hq => S0_prime (Finset.mem_filter.mp hq).1
    have hcop_lt : Nat.Coprime p (∏ q ∈ (S0 x).filter (· < p), q) :=
      coprime_prod_primes hSlt hp_prime (by simp)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hecop := hcop_lt.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
    rw [Nat.totient_mul hecop, Nat.totient_prime hp_prime, Nat.cast_mul,
        Nat.cast_sub hp_prime.one_le, Nat.cast_one]
    simp only [one_div, mul_inv]
    ring
  -- Upper bound on B0
  have hB0_hi : B0 x ≤ bHi := by
    rw [hB0_split]
    calc ∑ p ∈ S0 x, (1 / ((p : ℝ) - 1)) * ∑ e ∈ (∏ q ∈ (S0 x).filter (· < p), q).divisors,
          (1 : ℝ) / (e.totient * Real.log ((p * e : ℕ) : ℝ))
      _ ≤ ∑ p ∈ S0 x, (2 / (p : ℝ)) * (Real.exp 42 / Real.log (zParam x : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_prime := S0_prime hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
          have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
          have h1 : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
          have hinner : ∑ e ∈ (∏ q ∈ (S0 x).filter (· < p), q).divisors,
              (1 : ℝ) / (e.totient * Real.log ((p * e : ℕ) : ℝ)) ≤
              Real.exp 42 / Real.log (zParam x : ℝ) := by
            calc ∑ e ∈ (∏ q ∈ (S0 x).filter (· < p), q).divisors,
                  (1 : ℝ) / (e.totient * Real.log ((p * e : ℕ) : ℝ))
              _ ≤ ∑ e ∈ (∏ q ∈ (S0 x).filter (· < p), q).divisors,
                    (1 / Real.log (p : ℝ)) * ((1 : ℝ) / e.totient) := by
                  refine Finset.sum_le_sum fun e he => ?_
                  have he_pos : 0 < e := Nat.pos_of_mem_divisors he
                  have hphi_pos : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he_pos
                  have hpe_ge : (p : ℝ) ≤ ((p * e : ℕ) : ℝ) := by
                    rw [Nat.cast_mul]
                    have : (1 : ℝ) ≤ e := by exact_mod_cast he_pos
                    nlinarith
                  have hlog_ge : Real.log (p : ℝ) ≤ Real.log ((p * e : ℕ) : ℝ) :=
                    Real.log_le_log (by linarith) hpe_ge
                  rw [one_div_mul_one_div]
                  exact one_div_le_one_div_of_le (mul_pos hlogp_pos hphi_pos)
                    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlog_ge hphi_pos.le)
              _ = (1 / Real.log (p : ℝ)) * ∑ e ∈ (∏ q ∈ (S0 x).filter (· < p), q).divisors, (1 : ℝ) / e.totient := by
                  rw [← Finset.mul_sum]
              _ ≤ (1 / Real.log (p : ℝ)) * (Real.exp 42 * (Real.log (p : ℝ) / Real.log (zParam x : ℝ))) :=
                  mul_le_mul_of_nonneg_left (Up_bounds hz3 hp).2 (by positivity)
              _ = Real.exp 42 / Real.log (zParam x : ℝ) := by field_simp
          exact mul_le_mul h1 hinner (Finset.sum_nonneg fun e he => by
            have he_pos : 0 < e := Nat.pos_of_mem_divisors he
            have hpe : (1 : ℝ) ≤ ((p * e : ℕ) : ℝ) := by
              rw [Nat.cast_mul]; have : (1 : ℝ) ≤ e := by exact_mod_cast he_pos
              nlinarith
            have : 0 ≤ Real.log ((p * e : ℕ) : ℝ) := Real.log_nonneg hpe
            positivity) (by positivity)
      _ = (2 * Real.exp 42 / Real.log (zParam x : ℝ)) * ∑ p ∈ S0 x, (1 : ℝ) / p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (2 * Real.exp 42 / Real.log (zParam x : ℝ)) * Real.log (zParam x : ℝ) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = bHi := by unfold bHi; field_simp
  -- Lower bound on B0 via Cauchy-Schwarz
  have hB0_lo : Real.exp (-42) / 96 ≤ B0 x := by
    rw [hB0_split]
    calc Real.exp (-42) / 96
      _ = (Real.exp (-42) / (8 * Real.log (zParam x : ℝ))) * ((1 / 2 : ℝ) * Real.log (x : ℝ)) := by
          rw [hlogz_eq]; field_simp; ring
      _ ≤ (Real.exp (-42) / (8 * Real.log (zParam x : ℝ))) * ∑ p ∈ S0 x, (1 : ℝ) / p :=
          mul_le_mul_of_nonneg_left hsum_lo (by positivity)
      _ = ∑ p ∈ S0 x, (1 / (p : ℝ)) * (Real.exp (-42) / (8 * Real.log (zParam x : ℝ))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ S0 x, (1 / ((p : ℝ) - 1)) * ∑ e ∈ (∏ q ∈ (S0 x).filter (· < p), q).divisors,
            (1 : ℝ) / (e.totient * Real.log ((p * e : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_prime := S0_prime hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
          have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
          have hSlt : ∀ q ∈ (S0 x).filter (· < p), q.Prime := fun q hq => S0_prime (Finset.mem_filter.mp hq).1
          set Dlt := (∏ q ∈ (S0 x).filter (· < p), q).divisors
          set Up := ∑ e ∈ Dlt, (1 : ℝ) / e.totient
          set Ip := ∑ e ∈ Dlt, (1 : ℝ) / (e.totient * Real.log ((p * e : ℕ) : ℝ))
          set Jp := ∑ e ∈ Dlt, Real.log ((p * e : ℕ) : ℝ) / e.totient
          have hUp_lo := (Up_bounds hz3 hp).1
          have hUp_pos : 0 < Up := lt_of_lt_of_le (by positivity) hUp_lo
          -- Cauchy-Schwarz: Up^2 ≤ Ip * Jp
          have hCS : Up ^ 2 ≤ Ip * Jp := by
            have h := Finset.sum_mul_sq_le_sq_mul_sq Dlt
              (fun e => (1 : ℝ) / Real.sqrt (e.totient * Real.log ((p * e : ℕ) : ℝ)))
              (fun e => Real.sqrt (Real.log ((p * e : ℕ) : ℝ) / e.totient))
            have hL : ∑ e ∈ Dlt, ((1 : ℝ) / Real.sqrt (e.totient * Real.log ((p * e : ℕ) : ℝ))) *
                Real.sqrt (Real.log ((p * e : ℕ) : ℝ) / e.totient) = Up := by
              refine Finset.sum_congr rfl fun e he => ?_
              have he_pos : 0 < e := Nat.pos_of_mem_divisors he
              have hphi_pos : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he_pos
              have hlogpe_pos : 0 < Real.log ((p * e : ℕ) : ℝ) := by
                apply Real.log_pos; rw [Nat.cast_mul]
                have : (1 : ℝ) ≤ e := by exact_mod_cast he_pos
                nlinarith
              rw [Real.sqrt_mul hphi_pos.le, Real.sqrt_div hlogpe_pos.le]
              have hsq1 : Real.sqrt (Real.log ((p * e : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogpe_pos).ne'
              have hsq2 : Real.sqrt (e.totient : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hphi_pos).ne'
              field_simp
              exact (Real.sq_sqrt hphi_pos.le).symm
            have hR1 : ∑ e ∈ Dlt, ((1 : ℝ) / Real.sqrt (e.totient * Real.log ((p * e : ℕ) : ℝ))) ^ 2 = Ip := by
              refine Finset.sum_congr rfl fun e he => ?_
              have he_pos : 0 < e := Nat.pos_of_mem_divisors he
              have hphi_pos : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he_pos
              have hlogpe_pos : 0 < Real.log ((p * e : ℕ) : ℝ) := by
                apply Real.log_pos; rw [Nat.cast_mul]
                have : (1 : ℝ) ≤ e := by exact_mod_cast he_pos
                nlinarith
              rw [div_pow, one_pow, Real.sq_sqrt (mul_pos hphi_pos hlogpe_pos).le]
            have hR2 : ∑ e ∈ Dlt, (Real.sqrt (Real.log ((p * e : ℕ) : ℝ) / e.totient)) ^ 2 = Jp := by
              refine Finset.sum_congr rfl fun e he => ?_
              have he_pos : 0 < e := Nat.pos_of_mem_divisors he
              have hphi_pos : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he_pos
              have hlogpe_pos : 0 < Real.log ((p * e : ℕ) : ℝ) := by
                apply Real.log_pos; rw [Nat.cast_mul]
                have : (1 : ℝ) ≤ e := by exact_mod_cast he_pos
                nlinarith
              rw [Real.sq_sqrt (div_nonneg hlogpe_pos.le hphi_pos.le)]
            rw [hL, hR1, hR2] at h
            exact h
          -- Bound Jp ≤ 4 * Up * log p
          have hJp_le : Jp ≤ 4 * Up * Real.log (p : ℝ) := by
            have hsplit_J : Jp = Up * Real.log (p : ℝ) + ∑ e ∈ Dlt, Real.log (e : ℝ) / e.totient := by
              have : Jp = ∑ e ∈ Dlt, (Real.log (p : ℝ) / e.totient + Real.log (e : ℝ) / e.totient) := by
                refine Finset.sum_congr rfl fun e he => ?_
                have he_pos : 0 < e := Nat.pos_of_mem_divisors he
                rw [Nat.cast_mul, Real.log_mul (by linarith) (by exact_mod_cast he_pos.ne'), add_div]
              rw [this, Finset.sum_add_distrib, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun e _ => by ring
            rw [hsplit_J, sum_divisors_log_div_totient hSlt]
            have hsub : (S0 x).filter (· < p) ⊆ primesIcc p := by
              intro q hq
              have hqm := Finset.mem_filter.mp hq
              exact mem_primesIcc.mpr ⟨S0_prime hqm.1, hqm.2.le⟩
            have hlogsum : ∑ q ∈ (S0 x).filter (· < p), Real.log (q : ℝ) / q ≤ 3 * Real.log (p : ℝ) := by
              calc ∑ q ∈ (S0 x).filter (· < p), Real.log (q : ℝ) / q
                _ ≤ ∑ q ∈ primesIcc p, Real.log (q : ℝ) / q :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => by
                      have hqp := (mem_primesIcc.mp hq).1
                      have : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_le
                      exact div_nonneg (Real.log_nonneg this) (Nat.cast_nonneg _)
                _ ≤ Real.log (p : ℝ) + Real.log 4 := by
                    have hm := (mertens_first_bounds hp2).2
                    rw [Nat.floor_natCast] at hm
                    exact hm
                _ ≤ 3 * Real.log (p : ℝ) := by
                    have h4 : Real.log 4 = 2 * Real.log 2 := by
                      have : (4 : ℝ) = 2 ^ 2 := by norm_num
                      rw [this, Real.log_pow]; ring
                    have h2p : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
                    linarith
            nlinarith [hUp_pos]
          have hIp_lo : Real.exp (-42) / (8 * Real.log (zParam x : ℝ)) ≤ Ip := by
            have hIp_nn : 0 ≤ Ip := Finset.sum_nonneg fun e he => by
              have he_pos : 0 < e := Nat.pos_of_mem_divisors he
              have : (1 : ℝ) ≤ ((p * e : ℕ) : ℝ) := by
                rw [Nat.cast_mul]; have : (1 : ℝ) ≤ e := by exact_mod_cast he_pos
                nlinarith
              have := Real.log_nonneg this
              positivity
            have h1 : Up ^ 2 ≤ Ip * (4 * Up * Real.log (p : ℝ)) :=
              hCS.trans (mul_le_mul_of_nonneg_left hJp_le hIp_nn)
            have h2 : Up / (4 * Real.log (p : ℝ)) ≤ Ip := by
              rw [div_le_iff₀ (by positivity)]
              have : Up * Up ≤ Ip * (4 * Real.log (p : ℝ)) * Up := by nlinarith
              exact le_of_mul_le_mul_right this hUp_pos
            calc Real.exp (-42) / (8 * Real.log (zParam x : ℝ))
              _ = ((1 / 2 : ℝ) * Real.exp (-42) * (Real.log (p : ℝ) / Real.log (zParam x : ℝ))) /
                    (4 * Real.log (p : ℝ)) := by field_simp; ring
              _ ≤ Up / (4 * Real.log (p : ℝ)) :=
                  div_le_div_of_nonneg_right hUp_lo (by positivity)
              _ ≤ Ip := h2
          have h1p : (1 : ℝ) / p ≤ 1 / ((p : ℝ) - 1) :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          exact mul_le_mul h1p hIp_lo
            (div_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) hlogz_pos.le))
            (one_div_nonneg.mpr (by linarith))
  -- Upper bound on ∑ 1 / (φ(d) (log d)^2)
  have hsq_hi : ∑ d ∈ (P0 x).divisors.filter (1 < ·), (1 : ℝ) / (d.totient * (Real.log d) ^ 2) ≤
      12 * Real.exp 42 / (Real.log (zParam x : ℝ)) ^ 2 := by
    unfold P0
    rw [sum_divisors_gt_one_split_maxPrime hS0p]
    calc ∑ p ∈ S0 x, ∑ e ∈ (∏ q ∈ (S0 x).filter (· < p), q).divisors,
          (1 : ℝ) / ((p * e).totient * (Real.log ((p * e : ℕ) : ℝ)) ^ 2)
      _ ≤ ∑ p ∈ S0 x, (2 * Real.exp 42 / Real.log (zParam x : ℝ)) * (1 / ((p : ℝ) * Real.log (p : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_prime := S0_prime hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
          have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
          have hSlt : ∀ q ∈ (S0 x).filter (· < p), q.Prime := fun q hq => S0_prime (Finset.mem_filter.mp hq).1
          have hcop_lt : Nat.Coprime p (∏ q ∈ (S0 x).filter (· < p), q) :=
            coprime_prod_primes hSlt hp_prime (by simp)
          calc ∑ e ∈ (∏ q ∈ (S0 x).filter (· < p), q).divisors,
                (1 : ℝ) / ((p * e).totient * (Real.log ((p * e : ℕ) : ℝ)) ^ 2)
            _ ≤ ∑ e ∈ (∏ q ∈ (S0 x).filter (· < p), q).divisors,
                  (2 / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2)) * ((1 : ℝ) / e.totient) := by
                refine Finset.sum_le_sum fun e he => ?_
                have he_pos : 0 < e := Nat.pos_of_mem_divisors he
                have hphi_pos : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he_pos
                have hecop := hcop_lt.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
                rw [Nat.totient_mul hecop, Nat.totient_prime hp_prime, Nat.cast_mul,
                    Nat.cast_sub hp_prime.one_le, Nat.cast_one]
                have hpe_ge : (p : ℝ) ≤ ((p * e : ℕ) : ℝ) := by
                  rw [Nat.cast_mul]; have : (1 : ℝ) ≤ e := by exact_mod_cast he_pos
                  nlinarith
                have hlog_ge : Real.log (p : ℝ) ≤ Real.log ((p * e : ℕ) : ℝ) :=
                  Real.log_le_log (by linarith) hpe_ge
                have hsq_ge : (Real.log (p : ℝ)) ^ 2 ≤ (Real.log ((p * e : ℕ) : ℝ)) ^ 2 :=
                  sq_le_sq' (by linarith) hlog_ge
                have hp1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
                calc (1 : ℝ) / (((p : ℝ) - 1) * e.totient * (Real.log ((p * e : ℕ) : ℝ)) ^ 2)
                  _ ≤ (1 : ℝ) / (((p : ℝ) / 2) * e.totient * (Real.log (p : ℝ)) ^ 2) := by
                      refine one_div_le_one_div_of_le
                        (mul_pos (mul_pos (by linarith) hphi_pos) (pow_pos hlogp_pos 2)) ?_
                      have h1 : ((p : ℝ) / 2) * e.totient ≤ ((p : ℝ) - 1) * e.totient :=
                        mul_le_mul_of_nonneg_right hp1 hphi_pos.le
                      exact mul_le_mul h1 hsq_ge (sq_nonneg _)
                        (mul_nonneg (by linarith) hphi_pos.le)
                  _ = (2 / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2)) * ((1 : ℝ) / e.totient) := by
                      field_simp
            _ = (2 / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2)) *
                  ∑ e ∈ (∏ q ∈ (S0 x).filter (· < p), q).divisors, (1 : ℝ) / e.totient := by
                rw [← Finset.mul_sum]
            _ ≤ (2 / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2)) * (Real.exp 42 * (Real.log (p : ℝ) / Real.log (zParam x : ℝ))) :=
                mul_le_mul_of_nonneg_left (Up_bounds hz3 hp).2
                  (div_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _)))
            _ = (2 * Real.exp 42 / Real.log (zParam x : ℝ)) * (1 / ((p : ℝ) * Real.log (p : ℝ))) := by
                field_simp
      _ = (2 * Real.exp 42 / Real.log (zParam x : ℝ)) * ∑ p ∈ S0 x, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * Real.exp 42 / Real.log (zParam x : ℝ)) * (6 / Real.log (zParam x : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hlogz_pos.le)
          have hm := sum_inv_prime_mul_log_le
            (by exact_mod_cast (by omega : 2 ≤ zParam x) : (2 : ℝ) ≤ zParam x)
            (by exact_mod_cast hzy : (zParam x : ℝ) ≤ yParam x)
          rw [Nat.floor_natCast, Nat.floor_natCast] at hm
          exact hm
      _ = 12 * Real.exp 42 / (Real.log (zParam x : ℝ)) ^ 2 := by ring
  exact ⟨hB0_lo, hB0_hi, hsq_hi⟩

/-- Lemma 3.3(b): `B₀(x) - B*(x, s) ≤ exp 42 / x^2`, hence `bLo ≤ B*(x, s) ≤ bHi`. -/
lemma Bstar_bounds {x k : ℕ} (hx : 3 ≤ x) (hk : k ≤ x) (hz3 : 3 ≤ zParam x) (hzy : zParam x ≤ yParam x)
    (hlogy_hi : Real.log (yParam x : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 5)
    (hsum_lo : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ ∑ p ∈ S0 x, (1 : ℝ) / p)
    (hsum_hi : ∑ p ∈ S0 x, (1 : ℝ) / p ≤ 6 * Real.log (x : ℝ))
    (hexp_small : Real.exp 42 / (x : ℝ) ^ 2 ≤ Real.exp (-42) / 192)
    {s : Fin k → ℤ} (hs_inj : Function.Injective s)
    (hs_bd : ∀ i, |(s i : ℝ)| ≤ Real.exp (3 * (x : ℝ))) :
    bLo ≤ Bstar x s ∧ Bstar x s ≤ bHi := by
  have hx2 : 2 ≤ x := by omega
  have hB0 := B0_and_sq_bounds hx2 hz3 hzy hsum_lo hsum_hi
  have hS0p : ∀ p ∈ S0 x, p.Prime := fun _ hp => S0_prime hp
  have hdiv_sub : (Pstar x s).divisors.filter (1 < ·) ⊆ (P0 x).divisors.filter (1 < ·) := by
    intro d hd
    have hdm := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Nat.divisors_subset_of_dvd (P0_pos x).ne' Pstar_dvd_P0 hdm.1, hdm.2⟩
  have hBstar_le : Bstar x s ≤ B0 x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hdiv_sub fun d hd _ => ?_
    have hd1 : 1 < d := (Finset.mem_filter.mp hd).2
    have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1.le)
    exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hlogd)
  set E := (S0 x).filter (fun p => p ∣ Delta s)
  have hlogz_eq : Real.log (zParam x : ℝ) = 6 * Real.log (x : ℝ) := by
    simp only [zParam, Nat.cast_pow, Real.log_pow]; ring
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hlogz_pos : 0 < Real.log (zParam x : ℝ) := by linarith
  -- Every `d ∣ P0` with `d > 1` and `¬ d ∣ P*` is divisible by some `q ∈ E`
  have hdiff_le : B0 x - Bstar x s ≤ Real.exp 42 / (x : ℝ) ^ 2 := by
    have hdiff_eq : B0 x - Bstar x s =
        ∑ d ∈ ((P0 x).divisors.filter (1 < ·)) \ ((Pstar x s).divisors.filter (1 < ·)),
          (1 : ℝ) / (d.totient * Real.log (d : ℝ)) :=
      (Finset.sum_sdiff_eq_sub hdiv_sub).symm
    rw [hdiff_eq]
    have hcov : ((P0 x).divisors.filter (1 < ·)) \ ((Pstar x s).divisors.filter (1 < ·)) ⊆
        E.biUnion (fun q => (P0 x).divisors.filter (q ∣ ·)) := by
      intro d hd
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hd
      have hdvd0 : d ∣ P0 x := Nat.dvd_of_mem_divisors hd.1.1
      have hd_not_star : ¬ d ∣ Pstar x s := fun h =>
        hd.2 ⟨Nat.mem_divisors.mpr ⟨h, (Pstar_pos x s).ne'⟩, hd.1.2⟩
      have hsq : Squarefree d := (prod_primes_squarefree hS0p).squarefree_of_dvd hdvd0
      have hpf_sub : d.primeFactors ⊆ S0 x := by
        rw [← primeFactors_prod_primes hS0p]
        exact Nat.primeFactors_mono hdvd0 (P0_pos x).ne'
      have hexists : ∃ q ∈ d.primeFactors, q ∉ Sstar x s := by
        by_contra h
        push Not at h
        have hdvd_s : d ∣ Pstar x s := by
          rw [← Nat.prod_primeFactors_of_squarefree hsq]
          exact Finset.prod_dvd_prod_of_subset _ _ id h
        exact hd_not_star hdvd_s
      rcases hexists with ⟨q, hq_pf, hq_not_s⟩
      have hq_S0 : q ∈ S0 x := hpf_sub hq_pf
      have hq_E : q ∈ E := by
        rw [Finset.mem_filter]
        refine ⟨hq_S0, ?_⟩
        by_contra hndvd
        exact hq_not_s (Finset.mem_filter.mpr ⟨hq_S0, hndvd⟩)
      exact Finset.mem_biUnion.mpr ⟨q, hq_E, Finset.mem_filter.mpr ⟨hd.1.1, Nat.dvd_of_mem_primeFactors hq_pf⟩⟩
    have hterm_nn : ∀ d ∈ E.biUnion (fun q => (P0 x).divisors.filter (q ∣ ·)),
        0 ≤ (1 : ℝ) / (d.totient * Real.log (d : ℝ)) := by
      intro d hd
      rcases Finset.mem_biUnion.mp hd with ⟨q, hqE, hdq⟩
      have hq_gt : zParam x < q := (mem_primesIoc.mp (Finset.mem_filter.mp hqE).1).2.1
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hdq).1
      have hqd : q ≤ d := Nat.le_of_dvd hd_pos (Finset.mem_filter.mp hdq).2
      have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
      exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hlog_nn)
    calc ∑ d ∈ ((P0 x).divisors.filter (1 < ·)) \ ((Pstar x s).divisors.filter (1 < ·)),
          (1 : ℝ) / (d.totient * Real.log (d : ℝ))
      _ ≤ ∑ d ∈ E.biUnion (fun q => (P0 x).divisors.filter (q ∣ ·)),
            (1 : ℝ) / (d.totient * Real.log (d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun d hd _ => hterm_nn d hd
      _ ≤ ∑ q ∈ E, ∑ d ∈ (P0 x).divisors.filter (q ∣ ·), (1 : ℝ) / (d.totient * Real.log (d : ℝ)) :=
          sum_biUnion_le_sum E _ _ hterm_nn
      _ ≤ ∑ q ∈ E, (1 / Real.log (zParam x : ℝ)) * ((1 / (q : ℝ)) * U0 x) := by
          refine Finset.sum_le_sum fun q hqE => ?_
          have hqS0 : q ∈ S0 x := (Finset.mem_filter.mp hqE).1
          have hq_gt : zParam x < q := (mem_primesIoc.mp hqS0).2.1
          unfold U0 P0
          rw [← sum_divisors_dvd_prime_inv_totient hS0p hqS0]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun d hd => ?_
          have hdm := Finset.mem_filter.mp hd
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hdm.1
          have hphi_pos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd_pos
          have hqd : q ≤ d := Nat.le_of_dvd hd_pos hdm.2
          have hlog_ge : Real.log (zParam x : ℝ) ≤ Real.log (d : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < zParam x)) (by exact_mod_cast (by omega : zParam x ≤ d))
          rw [one_div_mul_one_div]
          exact one_div_le_one_div_of_le (mul_pos hlogz_pos hphi_pos)
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlog_ge hphi_pos.le)
      _ = (U0 x / Real.log (zParam x : ℝ)) * ∑ q ∈ E, (1 : ℝ) / q := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ ((Real.exp 42 * (Real.log (yParam x : ℝ) / Real.log (zParam x : ℝ))) / Real.log (zParam x : ℝ)) *
            (1 / ((x : ℝ) ^ 3 * Real.log (x : ℝ))) := by
          have hU0_le : U0 x ≤ Real.exp 42 * (Real.log (yParam x : ℝ) / Real.log (zParam x : ℝ)) := by
            unfold U0 P0
            rw [sum_divisors_inv_totient hS0p]
            exact (prod_primesIoc_inv_bounds hz3 hzy).2
          have hE_le := exceptional_primes_sum_le hx2 hk hs_inj hs_bd
          have hlogy_nn : 0 ≤ Real.log (yParam x : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ yParam x))
          refine mul_le_mul (div_le_div_of_nonneg_right hU0_le hlogz_pos.le) hE_le
            (Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
            (div_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hlogy_nn hlogz_pos.le)) hlogz_pos.le)
      _ ≤ Real.exp 42 / (x : ℝ) ^ 2 := by
          have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
          have h1 : Real.log (yParam x : ℝ) / (Real.log (zParam x : ℝ)) ^ 2 ≤ (x : ℝ) * Real.log (x : ℝ) := by
            have hlogx_ge : (1 : ℝ) ≤ Real.log (x : ℝ) := by
              have : Real.log 3 ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hx)
              linarith [one_le_log_three]
            have h1' : Real.log (yParam x : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 5 := hlogy_hi
            have hpow : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 8 := by
              simpa using pow_le_pow_left₀ zero_le_one hlogx_ge 8
            rw [hlogz_eq, div_le_iff₀ (pow_pos (mul_pos (by norm_num) hlogx_pos) 2)]
            calc Real.log (yParam x : ℝ)
              _ ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 5 := h1'
              _ ≤ (x : ℝ) * Real.log (x : ℝ) * (6 * Real.log (x : ℝ)) ^ 2 := by
                  rw [div_le_iff₀ (pow_pos hlogx_pos 5)]
                  have h36 : (1 : ℝ) ≤ 36 * (Real.log (x : ℝ)) ^ 8 := by linarith
                  nlinarith
          calc ((Real.exp 42 * (Real.log (yParam x : ℝ) / Real.log (zParam x : ℝ))) / Real.log (zParam x : ℝ)) *
                (1 / ((x : ℝ) ^ 3 * Real.log (x : ℝ)))
            _ = Real.exp 42 * (Real.log (yParam x : ℝ) / (Real.log (zParam x : ℝ)) ^ 2) /
                  ((x : ℝ) ^ 3 * Real.log (x : ℝ)) := by ring
            _ ≤ Real.exp 42 * ((x : ℝ) * Real.log (x : ℝ)) / ((x : ℝ) ^ 3 * Real.log (x : ℝ)) := by
                refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
                  (mul_nonneg (pow_nonneg hx_pos.le 3) hlogx_pos.le)
            _ = Real.exp 42 / (x : ℝ) ^ 2 := by field_simp
  refine ⟨?_, hBstar_le.trans hB0.2.1⟩
  unfold bLo
  linarith [hB0.1]

/- ### Lemma 3.4: Sieve Coefficient & Tilted-Sum Estimates -/

/-- Exact cancellation: `∑_{d ∣ P*} a(d) / φ(d) = 0`. -/
lemma sum_aCoeff_div_totient_eq_zero {x k : ℕ} {s : Fin k → ℤ} (hBpos : 0 < Bstar x s) :
    ∑ d ∈ (Pstar x s).divisors, aCoeff x s d / d.totient = 0 := by
  have h1mem : (1 : ℕ) ∈ (Pstar x s).divisors := Nat.one_mem_divisors.mpr (Pstar_pos x s).ne'
  rw [← Finset.add_sum_erase _ _ h1mem]
  have herase : (Pstar x s).divisors.erase 1 = (Pstar x s).divisors.filter (1 < ·) := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hd1, hdvd, hne⟩
      have hd0 : d ≠ 0 := fun h => hne (by simpa [h] using hdvd)
      exact ⟨⟨hdvd, hne⟩, by omega⟩
    · rintro ⟨⟨hdvd, hne⟩, hd1⟩
      exact ⟨by omega, hdvd, hne⟩
  rw [herase]
  have h1term : aCoeff x s 1 / (1 : ℕ).totient = 1 := by simp [aCoeff]
  rw [h1term]
  have hrest : ∑ d ∈ (Pstar x s).divisors.filter (1 < ·), aCoeff x s d / d.totient = -1 := by
    have hcongr : ∑ d ∈ (Pstar x s).divisors.filter (1 < ·), aCoeff x s d / d.totient =
        -(1 / Bstar x s) * Bstar x s := by
      rw [show -(1 / Bstar x s) * Bstar x s =
          ∑ d ∈ (Pstar x s).divisors.filter (1 < ·), -(1 / Bstar x s) * ((1 : ℝ) / (d.totient * Real.log (d : ℝ))) from
        by rw [← Finset.mul_sum]; rfl]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 < d := (Finset.mem_filter.mp hd).2
      unfold aCoeff
      rw [ite_eq_right (by omega)]
      ring
    rw [hcongr]
    field_simp [hBpos.ne']
  linarith

/-- Pointwise bound `|a(d)| ≤ 1` for `d ∣ P*`. -/
lemma abs_aCoeff_le_one {x k : ℕ} {s : Fin k → ℤ} {d : ℕ}
    (hd : d ∈ (Pstar x s).divisors)
    (hBlo : bLo ≤ Bstar x s)
    (hbl : 1 ≤ bLo * (6 * Real.log (x : ℝ)))
    (hx : 2 ≤ x) :
    |aCoeff x s d| ≤ 1 := by
  unfold aCoeff
  split_ifs with h1
  · simp
  · have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_gt1 : 1 < d := by omega
    have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hd_gt1
    obtain ⟨p, hp⟩ := hne
    have hpdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpS : p ∈ Sstar x s := by
      have : p ∈ (Pstar x s).primeFactors :=
        Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (Pstar_pos x s).ne' hp
      rwa [Pstar, primeFactors_prod_primes (fun _ h => Sstar_prime h)] at this
    have hp_gt : zParam x < p := (mem_primesIoc.mp (Sstar_subset_S0 hpS)).2.1
    have hd_gt : zParam x < d := lt_of_lt_of_le hp_gt (Nat.le_of_dvd hd_pos hpdvd)
    have hlogd : 6 * Real.log (x : ℝ) ≤ Real.log (d : ℝ) := by
      have hz_eq : Real.log (zParam x : ℝ) = 6 * Real.log (x : ℝ) := by
        simp only [zParam, Nat.cast_pow, Real.log_pow]; ring
      rw [← hz_eq]
      exact Real.log_le_log (by unfold zParam; positivity) (by exact_mod_cast hd_gt.le)
    have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have hdenom : 1 ≤ Bstar x s * Real.log (d : ℝ) := by
      calc (1 : ℝ) ≤ bLo * (6 * Real.log (x : ℝ)) := hbl
        _ ≤ Bstar x s * Real.log (d : ℝ) :=
            mul_le_mul hBlo hlogd (by positivity) (le_trans bLo_pos.le hBlo)
    rw [neg_div, abs_neg, abs_of_pos (div_pos one_pos (by linarith))]
    exact (div_le_one (by linarith)).mpr hdenom

/-- Lower and upper bounds on `A(x, s)`. -/
lemma Aval_bounds {x k : ℕ} {s : Fin k → ℤ}
    (hx : 2 ≤ x) (hz3 : 3 ≤ zParam x) (hzy : zParam x ≤ yParam x)
    (hsum_lo : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ ∑ p ∈ S0 x, (1 : ℝ) / p)
    (hsum_hi : ∑ p ∈ S0 x, (1 : ℝ) / p ≤ 6 * Real.log (x : ℝ))
    (hBlo : bLo ≤ Bstar x s) :
    1 ≤ Aval x s ∧ Aval x s ≤ 1 + (12 * Real.exp 42 / bLo ^ 2) / (Real.log (zParam x : ℝ)) ^ 2 := by
  have h1mem : (1 : ℕ) ∈ (Pstar x s).divisors := Nat.one_mem_divisors.mpr (Pstar_pos x s).ne'
  have hAval_split : Aval x s = 1 + (1 / (Bstar x s) ^ 2) *
      ∑ d ∈ (Pstar x s).divisors.filter (1 < ·), (1 : ℝ) / (d.totient * (Real.log (d : ℝ)) ^ 2) := by
    unfold Aval
    rw [← Finset.add_sum_erase _ _ h1mem]
    have h1 : (aCoeff x s 1) ^ 2 / (1 : ℕ).totient = 1 := by simp [aCoeff]
    rw [h1]
    have herase : (Pstar x s).divisors.erase 1 = (Pstar x s).divisors.filter (1 < ·) := by
      ext d; simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨hd1, hdvd, hne⟩
        have hd0 : d ≠ 0 := fun h => hne (by simpa [h] using hdvd)
        exact ⟨⟨hdvd, hne⟩, by omega⟩
      · rintro ⟨⟨hdvd, hne⟩, hd1⟩; exact ⟨by omega, hdvd, hne⟩
    rw [herase, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 < d := (Finset.mem_filter.mp hd).2
    unfold aCoeff; rw [ite_eq_right (by omega)]; ring
  rw [hAval_split]
  have hnn_term : ∀ d : ℕ, 0 ≤ (1 : ℝ) / (d.totient * (Real.log (d : ℝ)) ^ 2) := fun d =>
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  constructor
  · have hsum_nn : 0 ≤ ∑ d ∈ (Pstar x s).divisors.filter (1 < ·), (1 : ℝ) / (d.totient * (Real.log (d : ℝ)) ^ 2) :=
      Finset.sum_nonneg fun d _ => hnn_term d
    have hB_nn : 0 ≤ 1 / (Bstar x s) ^ 2 := div_nonneg zero_le_one (sq_nonneg _)
    nlinarith
  · have hdiv_sub : (Pstar x s).divisors.filter (1 < ·) ⊆ (P0 x).divisors.filter (1 < ·) := by
      intro d hd
      have hdm := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Nat.divisors_subset_of_dvd (P0_pos x).ne' Pstar_dvd_P0 hdm.1, hdm.2⟩
    have hsq := (B0_and_sq_bounds hx hz3 hzy hsum_lo hsum_hi).2.2
    have hsub_le : ∑ d ∈ (Pstar x s).divisors.filter (1 < ·), (1 : ℝ) / (d.totient * (Real.log (d : ℝ)) ^ 2) ≤
        12 * Real.exp 42 / (Real.log (zParam x : ℝ)) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hdiv_sub fun d _ _ => hnn_term d).trans hsq
    have hBinv : 1 / (Bstar x s) ^ 2 ≤ 1 / bLo ^ 2 :=
      one_div_le_one_div_of_le (pow_pos bLo_pos 2) (sq_le_sq' (by linarith [bLo_pos]) hBlo)
    have hmul : (1 / (Bstar x s) ^ 2) *
        ∑ d ∈ (Pstar x s).divisors.filter (1 < ·), (1 : ℝ) / (d.totient * (Real.log (d : ℝ)) ^ 2) ≤
        (1 / bLo ^ 2) * (12 * Real.exp 42 / (Real.log (zParam x : ℝ)) ^ 2) :=
      mul_le_mul hBinv hsub_le (Finset.sum_nonneg fun d _ => hnn_term d)
        (div_nonneg zero_le_one (sq_nonneg _))
    have hrw : (1 / bLo ^ 2) * (12 * Real.exp 42 / (Real.log (zParam x : ℝ)) ^ 2) =
        (12 * Real.exp 42 / bLo ^ 2) / (Real.log (zParam x : ℝ)) ^ 2 := by ring
    rw [hrw] at hmul
    linarith

/-- Tilt ratio on any subset `S ⊆ S0 x`: `∑_{e ∣ ∏ S} e^γ / φ(e) ≤ exp(4 exp 2) * ∑_{e ∣ ∏ S} 1 / φ(e)`. -/
lemma rpow_tilt_ratio_le {x : ℕ} {S : Finset ℕ} (hS : S ⊆ S0 x) (hy4 : 4 ≤ yParam x)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ_hi : γ ≤ 2 * βParam x) :
    ∑ e ∈ (∏ q ∈ S, q).divisors, (e : ℝ) ^ γ / e.totient ≤
      Real.exp (4 * Real.exp 2) * ∑ e ∈ (∏ q ∈ S, q).divisors, (1 : ℝ) / e.totient := by
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => S0_prime (hS hq)
  rw [sum_divisors_rpow_div_totient hSp, sum_divisors_inv_totient hSp]
  have hprod_factor : ∏ q ∈ S, (1 + (q : ℝ) ^ γ / ((q : ℝ) - 1)) =
      (∏ q ∈ S, (1 + ((q : ℝ) ^ γ - 1) / (q : ℝ))) * ∏ q ∈ S, (1 - (1 : ℝ) / q)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hSp q hq).two_le
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hprod_factor]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun q hq => by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hSp q hq).two_le
    have : (1 : ℝ) / q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
    exact inv_nonneg.mpr (by linarith))
  have hy_pos : (0 : ℝ) < (yParam x : ℝ) := by exact_mod_cast (by omega : 0 < yParam x)
  have hlogy_pos : 0 < Real.log (yParam x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < yParam x))
  calc ∏ q ∈ S, (1 + ((q : ℝ) ^ γ - 1) / (q : ℝ))
    _ ≤ ∏ q ∈ S, Real.exp ((Real.exp 2 * γ) * (Real.log (q : ℝ) / q)) := by
        refine Finset.prod_le_prod₀ (fun q hq => by
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hSp q hq).one_le
          have : (1 : ℝ) ≤ (q : ℝ) ^ γ := Real.one_le_rpow hq1 hγ0
          positivity) fun q hq => ?_
        have hq_mem := mem_primesIoc.mp (hS hq)
        have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq_mem.1.pos
        have hq_le_y : (q : ℝ) ≤ yParam x := by exact_mod_cast hq_mem.2.2
        have hv_le : γ * Real.log (q : ℝ) ≤ 2 := by
          have hlogq : Real.log (q : ℝ) ≤ Real.log (yParam x : ℝ) := Real.log_le_log hq_pos hq_le_y
          have h1 : γ * Real.log (q : ℝ) ≤ (2 * βParam x) * Real.log (yParam x : ℝ) :=
            mul_le_mul hγ_hi hlogq (Real.log_nonneg (by exact_mod_cast hq_mem.1.one_le)) (by unfold βParam; positivity)
          unfold βParam at h1
          rwa [mul_assoc, inv_mul_cancel₀ hlogy_pos.ne', mul_one] at h1
        have hpow_sub : (q : ℝ) ^ γ - 1 ≤ Real.exp 2 * γ * Real.log (q : ℝ) := by
          rw [Real.rpow_def_of_pos hq_pos]
          have h1 := exp_sub_one_le_mul_exp (Real.log (q : ℝ) * γ)
          have h2 : Real.exp (Real.log (q : ℝ) * γ) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
          have hnn : 0 ≤ Real.log (q : ℝ) * γ := mul_nonneg (Real.log_nonneg (by exact_mod_cast hq_mem.1.one_le)) hγ0
          calc Real.exp (Real.log (q : ℝ) * γ) - 1
            _ ≤ Real.log (q : ℝ) * γ * Real.exp (Real.log (q : ℝ) * γ) := h1
            _ ≤ Real.log (q : ℝ) * γ * Real.exp 2 := mul_le_mul_of_nonneg_left h2 hnn
            _ = Real.exp 2 * γ * Real.log (q : ℝ) := by ring
        calc 1 + ((q : ℝ) ^ γ - 1) / (q : ℝ)
          _ ≤ Real.exp (((q : ℝ) ^ γ - 1) / (q : ℝ)) := by linarith [Real.add_one_le_exp (((q : ℝ) ^ γ - 1) / (q : ℝ))]
          _ ≤ Real.exp ((Real.exp 2 * γ) * (Real.log (q : ℝ) / q)) := by
              apply Real.exp_le_exp.mpr
              rw [show (Real.exp 2 * γ) * (Real.log (q : ℝ) / q) = (Real.exp 2 * γ * Real.log (q : ℝ)) / q by ring]
              exact div_le_div_of_nonneg_right hpow_sub hq_pos.le
    _ = Real.exp (∑ q ∈ S, (Real.exp 2 * γ) * (Real.log (q : ℝ) / q)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (4 * Real.exp 2) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        have hsub : S ⊆ primesIcc (yParam x) := fun q hq =>
          let hm := mem_primesIoc.mp (hS hq)
          mem_primesIcc.mpr ⟨hm.1, hm.2.2⟩
        have hsum_le : ∑ q ∈ S, Real.log (q : ℝ) / q ≤ 2 * Real.log (yParam x : ℝ) := by
          calc ∑ q ∈ S, Real.log (q : ℝ) / q
            _ ≤ ∑ q ∈ primesIcc (yParam x), Real.log (q : ℝ) / q :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
                  div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesIcc.mp hq).1.one_le)) (Nat.cast_nonneg _)
            _ ≤ Real.log (yParam x : ℝ) + Real.log 4 := by
                have hm := (mertens_first_bounds (by exact_mod_cast (by omega : 2 ≤ yParam x) : (2 : ℝ) ≤ yParam x)).2
                rw [Nat.floor_natCast] at hm
                exact hm
            _ ≤ 2 * Real.log (yParam x : ℝ) := by
                have : Real.log 4 ≤ Real.log (yParam x : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hy4)
                linarith
        calc (Real.exp 2 * γ) * ∑ q ∈ S, Real.log (q : ℝ) / q
          _ ≤ (Real.exp 2 * (2 * βParam x)) * (2 * Real.log (yParam x : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hγ_hi (Real.exp_pos 2).le) hsum_le
                (Finset.sum_nonneg fun q hq => div_nonneg (Real.log_nonneg (by exact_mod_cast (hSp q hq).one_le)) (Nat.cast_nonneg _))
                (by unfold βParam; positivity)
          _ = 4 * Real.exp 2 := by unfold βParam; field_simp; ring

/-- Tilted coefficient sum: `∑_{d ∣ P*, d > 1} |a(d)| d^γ / φ(d) ≤ CaConst`. -/
lemma sum_abs_aCoeff_rpow_le {x k : ℕ} {s : Fin k → ℤ}
    (hz3 : 3 ≤ zParam x) (hy4 : 4 ≤ yParam x)
    (hsum_hi : ∑ p ∈ S0 x, (1 : ℝ) / p ≤ 6 * Real.log (x : ℝ))
    (hBlo : bLo ≤ Bstar x s)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ_hi : γ ≤ 2 * βParam x) :
    ∑ d ∈ (Pstar x s).divisors.filter (1 < ·), |aCoeff x s d| * (d : ℝ) ^ γ / d.totient ≤ CaConst := by
  have hSsp : ∀ p ∈ Sstar x s, p.Prime := fun _ hp => Sstar_prime hp
  have hBpos : 0 < Bstar x s := lt_of_lt_of_le bLo_pos hBlo
  have hlogz_eq : Real.log (zParam x : ℝ) = 6 * Real.log (x : ℝ) := by
    simp only [zParam, Nat.cast_pow, Real.log_pow]; ring
  have hlogz_pos : 0 < Real.log (zParam x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < zParam x))
  have hlogy_pos : 0 < Real.log (yParam x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < yParam x))
  have hrew : ∑ d ∈ (Pstar x s).divisors.filter (1 < ·), |aCoeff x s d| * (d : ℝ) ^ γ / d.totient =
      (1 / Bstar x s) * ∑ d ∈ (Pstar x s).divisors.filter (1 < ·),
        (d : ℝ) ^ γ / (d.totient * Real.log (d : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 < d := (Finset.mem_filter.mp hd).2
    have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd1)
    unfold aCoeff
    rw [ite_eq_right (by omega), neg_div, abs_neg, abs_of_pos (div_pos one_pos (mul_pos hBpos hlogd_pos))]
    ring
  rw [hrew]
  have hsum_bd : ∑ d ∈ (Pstar x s).divisors.filter (1 < ·),
      (d : ℝ) ^ γ / (d.totient * Real.log (d : ℝ)) ≤ 2 * Real.exp (4 * Real.exp 2 + 44) := by
    unfold Pstar
    rw [sum_divisors_gt_one_split_maxPrime hSsp]
    calc ∑ p ∈ Sstar x s, ∑ e ∈ (∏ q ∈ (Sstar x s).filter (· < p), q).divisors,
          ((p * e : ℕ) : ℝ) ^ γ / ((p * e).totient * Real.log ((p * e : ℕ) : ℝ))
      _ ≤ ∑ p ∈ Sstar x s, (2 * Real.exp (4 * Real.exp 2 + 44) / Real.log (zParam x : ℝ)) * ((1 : ℝ) / p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpS0 : p ∈ S0 x := Sstar_subset_S0 hp
          have hp_mem := mem_primesIoc.mp hpS0
          have hp_prime := hp_mem.1
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
          have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
          have hSlt : ∀ q ∈ (Sstar x s).filter (· < p), q.Prime :=
            fun q hq => Sstar_prime (Finset.mem_filter.mp hq).1
          have hcop_lt : Nat.Coprime p (∏ q ∈ (Sstar x s).filter (· < p), q) :=
            coprime_prod_primes hSlt hp_prime (by simp)
          have hp_rpow : (p : ℝ) ^ γ ≤ Real.exp 2 := by
            rw [Real.rpow_def_of_pos (by linarith)]
            apply Real.exp_le_exp.mpr
            have hlogp_le : Real.log (p : ℝ) ≤ Real.log (yParam x : ℝ) :=
              Real.log_le_log (by linarith) (by exact_mod_cast hp_mem.2.2)
            calc Real.log (p : ℝ) * γ
              _ ≤ Real.log (yParam x : ℝ) * (2 * βParam x) :=
                  mul_le_mul hlogp_le hγ_hi hγ0 hlogy_pos.le
              _ = 2 := by unfold βParam; field_simp
          have h1 : ∑ e ∈ (∏ q ∈ (Sstar x s).filter (· < p), q).divisors,
              ((p * e : ℕ) : ℝ) ^ γ / ((p * e).totient * Real.log ((p * e : ℕ) : ℝ)) ≤
              (2 * Real.exp 2 / ((p : ℝ) * Real.log (p : ℝ))) *
                ∑ e ∈ (∏ q ∈ (Sstar x s).filter (· < p), q).divisors, (e : ℝ) ^ γ / e.totient := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun e he => ?_
            have he_pos : 0 < e := Nat.pos_of_mem_divisors he
            have hphi_pos : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he_pos
            have hecop := hcop_lt.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
            rw [Nat.totient_mul hecop, Nat.totient_prime hp_prime, Nat.cast_mul, Nat.cast_mul,
                Nat.cast_sub hp_prime.one_le, Nat.cast_one,
                Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg e)]
            have hlog_ge : Real.log (p : ℝ) ≤ Real.log ((p : ℝ) * e) := by
              refine Real.log_le_log (by linarith) ?_
              have : (1 : ℝ) ≤ e := by exact_mod_cast he_pos
              nlinarith [hp2]
            have hp1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
            calc (p : ℝ) ^ γ * (e : ℝ) ^ γ / (((p : ℝ) - 1) * e.totient * Real.log ((p : ℝ) * e))
              _ ≤ (Real.exp 2 * (e : ℝ) ^ γ) / (((p : ℝ) / 2) * e.totient * Real.log (p : ℝ)) := by
                  refine div_le_div₀ (mul_nonneg (Real.exp_pos 2).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
                    (mul_le_mul_of_nonneg_right hp_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _))
                    (mul_pos (mul_pos (by linarith) hphi_pos) hlogp_pos) ?_
                  exact mul_le_mul (mul_le_mul_of_nonneg_right hp1 hphi_pos.le) hlog_ge
                    hlogp_pos.le (mul_nonneg (by linarith) hphi_pos.le)
              _ = 2 * Real.exp 2 / ((p : ℝ) * Real.log (p : ℝ)) * ((e : ℝ) ^ γ / e.totient) := by
                  field_simp
          have hsub_lt : (Sstar x s).filter (· < p) ⊆ S0 x := fun q hq =>
            Sstar_subset_S0 (Finset.mem_filter.mp hq).1
          have h2 : ∑ e ∈ (∏ q ∈ (Sstar x s).filter (· < p), q).divisors, (e : ℝ) ^ γ / e.totient ≤
              Real.exp (4 * Real.exp 2) * (Real.exp 42 * (Real.log (p : ℝ) / Real.log (zParam x : ℝ))) := by
            refine (rpow_tilt_ratio_le hsub_lt hy4 hγ0 hγ_hi).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have hsub_div : (∏ q ∈ (Sstar x s).filter (· < p), q).divisors ⊆
                (∏ q ∈ (S0 x).filter (· < p), q).divisors := by
              refine Nat.divisors_subset_of_dvd (prod_primes_pos (fun q hq => S0_prime (Finset.mem_filter.mp hq).1)).ne' ?_
              exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset_filter _ Sstar_subset_S0)
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_div fun _ _ _ =>
              div_nonneg zero_le_one (Nat.cast_nonneg _)).trans (Up_bounds hz3 hpS0).2
          calc ∑ e ∈ (∏ q ∈ (Sstar x s).filter (· < p), q).divisors,
                ((p * e : ℕ) : ℝ) ^ γ / ((p * e).totient * Real.log ((p * e : ℕ) : ℝ))
            _ ≤ (2 * Real.exp 2 / ((p : ℝ) * Real.log (p : ℝ))) *
                  (Real.exp (4 * Real.exp 2) * (Real.exp 42 * (Real.log (p : ℝ) / Real.log (zParam x : ℝ)))) :=
                h1.trans (mul_le_mul_of_nonneg_left h2
                  (div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 2).le) (mul_nonneg (by linarith) hlogp_pos.le)))
            _ = (2 * Real.exp (4 * Real.exp 2 + 44) / Real.log (zParam x : ℝ)) * ((1 : ℝ) / p) := by
                have hexp : Real.exp 2 * Real.exp (4 * Real.exp 2) * Real.exp 42 =
                    Real.exp (4 * Real.exp 2 + 44) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                have hstep : (2 * Real.exp 2 / ((p : ℝ) * Real.log (p : ℝ))) *
                    (Real.exp (4 * Real.exp 2) * (Real.exp 42 * (Real.log (p : ℝ) / Real.log (zParam x : ℝ)))) =
                    (2 * (Real.exp 2 * Real.exp (4 * Real.exp 2) * Real.exp 42) / Real.log (zParam x : ℝ)) *
                      ((1 : ℝ) / p) := by
                  field_simp
                rw [hstep, hexp]
      _ = (2 * Real.exp (4 * Real.exp 2 + 44) / Real.log (zParam x : ℝ)) * ∑ p ∈ Sstar x s, (1 : ℝ) / p := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * Real.exp (4 * Real.exp 2 + 44) / Real.log (zParam x : ℝ)) * Real.log (zParam x : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_
            (div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hlogz_pos.le)
          have : ∑ p ∈ Sstar x s, (1 : ℝ) / p ≤ ∑ p ∈ S0 x, (1 : ℝ) / p :=
            Finset.sum_le_sum_of_subset_of_nonneg Sstar_subset_S0 fun _ _ _ =>
              div_nonneg zero_le_one (Nat.cast_nonneg _)
          linarith
      _ = 2 * Real.exp (4 * Real.exp 2 + 44) := by field_simp
  unfold CaConst
  have hBinv : 1 / Bstar x s ≤ 1 / bLo := one_div_le_one_div_of_le bLo_pos hBlo
  calc (1 / Bstar x s) * ∑ d ∈ (Pstar x s).divisors.filter (1 < ·),
        (d : ℝ) ^ γ / (d.totient * Real.log (d : ℝ))
    _ ≤ (1 / bLo) * (2 * Real.exp (4 * Real.exp 2 + 44)) :=
        mul_le_mul hBinv hsum_bd (Finset.sum_nonneg fun d hd => by
          have hd1 : 1 < d := (Finset.mem_filter.mp hd).2
          exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hd1.le))))
          (div_nonneg zero_le_one bLo_pos.le)
    _ = 2 * Real.exp (4 * Real.exp 2 + 44) / bLo := by ring

/-- Lemma 3.4: `A_γ(x, s, γ) ≤ A(x, s) + C1Const * γ` for `0 ≤ γ ≤ 2 β(x)`. -/
lemma Agamma_le_Aval_add {x k : ℕ} {s : Fin k → ℤ}
    (hz3 : 3 ≤ zParam x) (hy4 : 4 ≤ yParam x)
    (hsum_hi : ∑ p ∈ S0 x, (1 : ℝ) / p ≤ 6 * Real.log (x : ℝ))
    (hBlo : bLo ≤ Bstar x s)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ_hi : γ ≤ 2 * βParam x) :
    Agamma x s γ ≤ Aval x s + C1Const * γ := by
  have hBpos : 0 < Bstar x s := lt_of_lt_of_le bLo_pos hBlo
  have hdiff : Agamma x s γ - Aval x s =
      ∑ d ∈ (Pstar x s).divisors.filter (1 < ·),
        (aCoeff x s d) ^ 2 * ((d : ℝ) ^ γ - 1) / d.totient := by
    unfold Agamma Aval
    rw [← Finset.sum_sub_distrib]
    have h1mem : (1 : ℕ) ∈ (Pstar x s).divisors := Nat.one_mem_divisors.mpr (Pstar_pos x s).ne'
    rw [← Finset.add_sum_erase _ _ h1mem]
    have h1zero : (aCoeff x s 1) ^ 2 * ((1 : ℕ) : ℝ) ^ γ / (1 : ℕ).totient -
        (aCoeff x s 1) ^ 2 / (1 : ℕ).totient = 0 := by simp
    rw [h1zero, zero_add]
    have herase : (Pstar x s).divisors.erase 1 = (Pstar x s).divisors.filter (1 < ·) := by
      ext d; simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨hd1, hdvd, hne⟩
        have hd0 : d ≠ 0 := fun h => hne (by simpa [h] using hdvd)
        exact ⟨⟨hdvd, hne⟩, by omega⟩
      · rintro ⟨⟨hdvd, hne⟩, hd1⟩; exact ⟨by omega, hdvd, hne⟩
    rw [herase]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hbd : Agamma x s γ - Aval x s ≤ C1Const * γ := by
    rw [hdiff]
    calc ∑ d ∈ (Pstar x s).divisors.filter (1 < ·),
          (aCoeff x s d) ^ 2 * ((d : ℝ) ^ γ - 1) / d.totient
      _ ≤ (γ / Bstar x s) * ∑ d ∈ (Pstar x s).divisors.filter (1 < ·),
            |aCoeff x s d| * (d : ℝ) ^ γ / d.totient := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 < d := (Finset.mem_filter.mp hd).2
          have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
          have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd1)
          have hpow : (d : ℝ) ^ γ - 1 ≤ γ * Real.log (d : ℝ) * (d : ℝ) ^ γ := by
            rw [Real.rpow_def_of_pos hd_pos]
            have := exp_sub_one_le_mul_exp (Real.log (d : ℝ) * γ)
            linarith
          have ha_sq : (aCoeff x s d) ^ 2 * Real.log (d : ℝ) = (1 / Bstar x s) * |aCoeff x s d| := by
            unfold aCoeff
            rw [ite_eq_right (by omega), neg_div, abs_neg, abs_of_pos (div_pos one_pos (mul_pos hBpos hlogd_pos))]
            field_simp [hBpos.ne', hlogd_pos.ne']
          have hstep : (aCoeff x s d) ^ 2 * ((d : ℝ) ^ γ - 1) ≤
              (γ / Bstar x s) * (|aCoeff x s d| * (d : ℝ) ^ γ) := by
            calc (aCoeff x s d) ^ 2 * ((d : ℝ) ^ γ - 1)
              _ ≤ (aCoeff x s d) ^ 2 * (γ * Real.log (d : ℝ) * (d : ℝ) ^ γ) :=
                  mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
              _ = γ * ((aCoeff x s d) ^ 2 * Real.log (d : ℝ)) * (d : ℝ) ^ γ := by ring
              _ = γ * ((1 / Bstar x s) * |aCoeff x s d|) * (d : ℝ) ^ γ := by rw [ha_sq]
              _ = (γ / Bstar x s) * (|aCoeff x s d| * (d : ℝ) ^ γ) := by ring
          have hphi_nn : (0 : ℝ) ≤ d.totient := Nat.cast_nonneg _
          calc (aCoeff x s d) ^ 2 * ((d : ℝ) ^ γ - 1) / d.totient
            _ ≤ ((γ / Bstar x s) * (|aCoeff x s d| * (d : ℝ) ^ γ)) / d.totient :=
                div_le_div_of_nonneg_right hstep hphi_nn
            _ = γ / Bstar x s * (|aCoeff x s d| * (d : ℝ) ^ γ / d.totient) := by ring
      _ ≤ (γ / bLo) * CaConst := by
          refine mul_le_mul (div_le_div_of_nonneg_left hγ0 bLo_pos hBlo)
            (sum_abs_aCoeff_rpow_le hz3 hy4 hsum_hi hBlo hγ0 hγ_hi)
            (Finset.sum_nonneg fun d _ =>
              div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _))
            (div_nonneg hγ0 bLo_pos.le)
      _ = C1Const * γ := by unfold C1Const; ring
  linarith

/-- Divisibility bound: for `q ∈ S*`, `∑_{d ∣ P*, q ∣ d} |a(d)| / φ(d) ≤ CdivConst / q`. -/
lemma sum_abs_aCoeff_dvd_prime_le {x k : ℕ} {s : Fin k → ℤ} {q : ℕ}
    (hq : q ∈ Sstar x s) (hz3 : 3 ≤ zParam x)
    (hsum_hi : ∑ p ∈ S0 x, (1 : ℝ) / p ≤ 6 * Real.log (x : ℝ))
    (hBlo : bLo ≤ Bstar x s) :
    ∑ d ∈ (Pstar x s).divisors.filter (q ∣ ·), |aCoeff x s d| / d.totient ≤ CdivConst / q := by
  have hBpos : 0 < Bstar x s := lt_of_lt_of_le bLo_pos hBlo
  have hSsp : ∀ p ∈ Sstar x s, p.Prime := fun _ hp => Sstar_prime hp
  have hq_prime : q.Prime := Sstar_prime hq
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq_prime.two_le
  have hlogz_eq : Real.log (zParam x : ℝ) = 6 * Real.log (x : ℝ) := by
    simp only [zParam, Nat.cast_pow, Real.log_pow]; ring
  have hlogz_pos : 0 < Real.log (zParam x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < zParam x))
  set S' := (Sstar x s).erase q
  have hS'p : ∀ p ∈ S', p.Prime := fun p hp => Sstar_prime (Finset.mem_of_mem_erase hp)
  have hq_not_S' : q ∉ S' := Finset.notMem_erase q _
  have hP_eq : Pstar x s = q * ∏ p ∈ S', p := (Finset.mul_prod_erase (Sstar x s) id hq).symm
  have hcop : Nat.Coprime q (∏ p ∈ S', p) := coprime_prod_primes hS'p hq_prime hq_not_S'
  have hfilt : (Pstar x s).divisors.filter (q ∣ ·) = (∏ p ∈ S', p).divisors.image (q * ·) := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨hdvd, _⟩, ⟨e, rfl⟩⟩
      refine ⟨e, ⟨?_, (prod_primes_pos hS'p).ne'⟩, rfl⟩
      rw [hP_eq] at hdvd; exact (mul_dvd_mul_iff_left hq_prime.ne_zero).mp hdvd
    · rintro ⟨e, ⟨hedvd, _⟩, rfl⟩
      refine ⟨⟨?_, (Pstar_pos x s).ne'⟩, dvd_mul_right q e⟩
      rw [hP_eq]; exact mul_dvd_mul_left q hedvd
  rw [hfilt, Finset.sum_image (fun a _ b _ hab => (mul_right_inj' hq_prime.ne_zero).mp hab)]
  have hrew : ∑ e ∈ (∏ p ∈ S', p).divisors, |aCoeff x s (q * e)| / (q * e).totient =
      (1 / (Bstar x s * ((q : ℝ) - 1))) *
        ∑ e ∈ (∏ p ∈ S', p).divisors, (1 : ℝ) / (e.totient * Real.log ((q * e : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have hqe_gt1 : 1 < q * e := by nlinarith [hq_prime.two_le]
    have hlog_pos : 0 < Real.log ((q * e : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast hqe_gt1)
    have hecop := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
    unfold aCoeff
    rw [ite_eq_right (by omega), neg_div, abs_neg, abs_of_pos (div_pos one_pos (mul_pos hBpos hlog_pos)),
        Nat.totient_mul hecop, Nat.totient_prime hq_prime, Nat.cast_mul (q - 1),
        Nat.cast_sub hq_prime.one_le, Nat.cast_one]
    rw [div_div, div_mul_div_comm, one_mul]
    congr 1; ring
  rw [hrew]
  -- Split off `e = 1` and partition `e > 1` by largest prime factor
  have h1mem : (1 : ℕ) ∈ (∏ p ∈ S', p).divisors := Nat.one_mem_divisors.mpr (prod_primes_pos hS'p).ne'
  have hinner_bd : ∑ e ∈ (∏ p ∈ S', p).divisors, (1 : ℝ) / (e.totient * Real.log ((q * e : ℕ) : ℝ)) ≤
      1 + 2 * Real.exp 42 := by
    rw [← Finset.add_sum_erase _ _ h1mem]
    have h1_le : (1 : ℝ) / ((1 : ℕ).totient * Real.log ((q * 1 : ℕ) : ℝ)) ≤ 1 := by
      simp only [Nat.totient_one, Nat.cast_one, mul_one, one_mul]
      have hq3 : (3 : ℝ) ≤ q := by
        have hqgt : zParam x < q := (mem_primesIoc.mp (Sstar_subset_S0 hq)).2.1
        exact_mod_cast (by omega : 3 ≤ q)
      have hlogq1 : 1 ≤ Real.log (q : ℝ) := by
        linarith [one_le_log_three, Real.log_le_log (by norm_num) hq3]
      exact (div_le_one (by linarith)).mpr hlogq1
    have herase : (∏ p ∈ S', p).divisors.erase 1 = (∏ p ∈ S', p).divisors.filter (1 < ·) := by
      ext e; simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨he1, hedvd, hne⟩
        have he0 : e ≠ 0 := fun h => hne (by simpa [h] using hedvd)
        exact ⟨⟨hedvd, hne⟩, by omega⟩
      · rintro ⟨⟨hedvd, hne⟩, he1⟩; exact ⟨by omega, hedvd, hne⟩
    rw [herase, sum_divisors_gt_one_split_maxPrime hS'p]
    have hrest_le : ∑ p ∈ S', ∑ e ∈ (∏ r ∈ S'.filter (· < p), r).divisors,
        (1 : ℝ) / ((p * e).totient * Real.log ((q * (p * e) : ℕ) : ℝ)) ≤ 2 * Real.exp 42 := by
      calc ∑ p ∈ S', ∑ e ∈ (∏ r ∈ S'.filter (· < p), r).divisors,
            (1 : ℝ) / ((p * e).totient * Real.log ((q * (p * e) : ℕ) : ℝ))
        _ ≤ ∑ p ∈ S', (2 * Real.exp 42 / Real.log (zParam x : ℝ)) * ((1 : ℝ) / p) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpS0 : p ∈ S0 x := Sstar_subset_S0 (Finset.mem_of_mem_erase hp)
            have hp_prime := hS'p p hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
            have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
            have hSlt : ∀ r ∈ S'.filter (· < p), r.Prime := fun r hr => hS'p r (Finset.mem_filter.mp hr).1
            have hcop_lt : Nat.Coprime p (∏ r ∈ S'.filter (· < p), r) :=
              coprime_prod_primes hSlt hp_prime (by simp)
            calc ∑ e ∈ (∏ r ∈ S'.filter (· < p), r).divisors,
                  (1 : ℝ) / ((p * e).totient * Real.log ((q * (p * e) : ℕ) : ℝ))
              _ ≤ (2 / ((p : ℝ) * Real.log (p : ℝ))) *
                    ∑ e ∈ (∏ r ∈ S'.filter (· < p), r).divisors, (1 : ℝ) / e.totient := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun e he => ?_
                  have he_pos : 0 < e := Nat.pos_of_mem_divisors he
                  have hphi_pos : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he_pos
                  have hecop := hcop_lt.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
                  rw [Nat.totient_mul hecop, Nat.totient_prime hp_prime, Nat.cast_mul,
                      Nat.cast_sub hp_prime.one_le, Nat.cast_one]
                  have hge : (p : ℝ) ≤ ((q * (p * e) : ℕ) : ℝ) := by
                    have hqe1 : 1 ≤ q * e := Nat.mul_pos hq_prime.pos he_pos
                    have : p ≤ q * (p * e) := by nlinarith
                    exact_mod_cast this
                  have hlog_ge : Real.log (p : ℝ) ≤ Real.log ((q * (p * e) : ℕ) : ℝ) :=
                    Real.log_le_log (by linarith) hge
                  have hp1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
                  calc (1 : ℝ) / (((p : ℝ) - 1) * e.totient * Real.log ((q * (p * e) : ℕ) : ℝ))
                    _ ≤ (1 : ℝ) / (((p : ℝ) / 2) * e.totient * Real.log (p : ℝ)) := by
                        refine one_div_le_one_div_of_le (mul_pos (mul_pos (by linarith) hphi_pos) hlogp_pos) ?_
                        exact mul_le_mul (mul_le_mul_of_nonneg_right hp1 hphi_pos.le) hlog_ge
                          hlogp_pos.le (mul_nonneg (by linarith) hphi_pos.le)
                    _ = 2 / ((p : ℝ) * Real.log (p : ℝ)) * ((1 : ℝ) / e.totient) := by field_simp
              _ ≤ (2 / ((p : ℝ) * Real.log (p : ℝ))) *
                    (Real.exp 42 * (Real.log (p : ℝ) / Real.log (zParam x : ℝ))) := by
                  refine mul_le_mul_of_nonneg_left ?_
                    (div_nonneg (by norm_num) (mul_nonneg (by linarith) hlogp_pos.le))
                  have hsub : (∏ r ∈ S'.filter (· < p), r).divisors ⊆
                      (∏ r ∈ (S0 x).filter (· < p), r).divisors := by
                    refine Nat.divisors_subset_of_dvd (prod_primes_pos (fun r hr => S0_prime (Finset.mem_filter.mp hr).1)).ne' ?_
                    refine Finset.prod_dvd_prod_of_subset _ _ id ?_
                    intro r hr
                    have hrm := Finset.mem_filter.mp hr
                    exact Finset.mem_filter.mpr ⟨Sstar_subset_S0 (Finset.mem_of_mem_erase hrm.1), hrm.2⟩
                  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                    div_nonneg zero_le_one (Nat.cast_nonneg _)).trans (Up_bounds hz3 hpS0).2
              _ = (2 * Real.exp 42 / Real.log (zParam x : ℝ)) * ((1 : ℝ) / p) := by field_simp
        _ = (2 * Real.exp 42 / Real.log (zParam x : ℝ)) * ∑ p ∈ S', (1 : ℝ) / p := by
            rw [← Finset.mul_sum]
        _ ≤ (2 * Real.exp 42 / Real.log (zParam x : ℝ)) * Real.log (zParam x : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_
              (div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hlogz_pos.le)
            have hsub : S' ⊆ S0 x := fun p hp => Sstar_subset_S0 (Finset.mem_of_mem_erase hp)
            have := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun p : ℕ => (1 : ℝ) / p)
              (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
            linarith
        _ = 2 * Real.exp 42 := by field_simp
    linarith
  have hfac : 1 / (Bstar x s * ((q : ℝ) - 1)) ≤ 2 / (bLo * q) := by
    have hq1 : (q : ℝ) / 2 ≤ (q : ℝ) - 1 := by linarith
    calc 1 / (Bstar x s * ((q : ℝ) - 1))
      _ ≤ 1 / (bLo * ((q : ℝ) / 2)) :=
          one_div_le_one_div_of_le (mul_pos bLo_pos (by linarith))
            (mul_le_mul hBlo hq1 (by linarith) hBpos.le)
      _ = 2 / (bLo * q) := by field_simp
  unfold CdivConst
  calc (1 / (Bstar x s * ((q : ℝ) - 1))) *
        ∑ e ∈ (∏ p ∈ S', p).divisors, (1 : ℝ) / (e.totient * Real.log ((q * e : ℕ) : ℝ))
    _ ≤ (2 / (bLo * q)) * (1 + 2 * Real.exp 42) :=
        mul_le_mul hfac hinner_bd (Finset.sum_nonneg fun e he => by
          have he_pos : 0 < e := Nat.pos_of_mem_divisors he
          have hqe1 : 1 ≤ q * e := Nat.mul_pos hq_prime.pos he_pos
          exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast hqe1))))
          (div_nonneg (by norm_num) (mul_nonneg bLo_pos.le (by linarith)))
    _ = 2 * (1 + 2 * Real.exp 42) / bLo / q := by ring

end Sec3


section Sec4

open scoped Nat Classical
open Finset Real

/-- Linear form `L_i(t) = b + Q * t + s_i`. -/
def Lform (Q : ℕ) (b : ℤ) {k : ℕ} (s : Fin k → ℤ) (i : Fin k) (t : ℤ) : ℤ :=
  b + (Q : ℤ) * t + s i

/-- Local character `ψ_{i,p}(t) = -1` if `p ∣ L_i(t)`, else `1 / (p - 1)`. -/
noncomputable def psiP (Q : ℕ) (b : ℤ) {k : ℕ} (s : Fin k → ℤ) (i : Fin k) (p : ℕ) (t : ℤ) : ℝ :=
  if (p : ℤ) ∣ Lform Q b s i t then -1 else (1 : ℝ) / ((p : ℝ) - 1)

/-- Multiplicative character `ψ_{i,d}(t) = ∏_{p ∈ d.primeFactors} ψ_{i,p}(t)`. -/
noncomputable def psiD (Q : ℕ) (b : ℤ) {k : ℕ} (s : Fin k → ℤ) (i : Fin k) (d : ℕ) (t : ℤ) : ℝ :=
  ∏ p ∈ d.primeFactors, psiP Q b s i p t

/-- Admissible `j`-tuples of pairwise coprime divisors of `P` with product `≤ D`. -/
noncomputable def Dtuples (P D j : ℕ) : Finset (Fin j → ℕ) :=
  (Fintype.piFinset (fun _ : Fin j => P.divisors)).filter fun r =>
    Pairwise (fun i l => Nat.Coprime (r i) (r l)) ∧ (∏ i : Fin j, r i) ≤ D

/-- General sieve form `F(t) = ∑_{r ∈ Dtuples P D j} c(r) ∏_{i : Fin j} ψ_{i, r_i}(t)`. -/
noncomputable def sieveForm (Q : ℕ) (b : ℤ) {k j : ℕ} (hj : j ≤ k) (s : Fin k → ℤ)
    (P D : ℕ) (c : (Fin j → ℕ) → ℝ) (t : ℤ) : ℝ :=
  ∑ r ∈ Dtuples P D j, c r * ∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r i) t

/-- Diagonal quadratic form `I(c) = ∑_{r ∈ Dtuples P D j} c(r)^2 / φ(∏_i r_i)`. -/
noncomputable def diagForm (P D j : ℕ) (c : (Fin j → ℕ) → ℝ) : ℝ :=
  ∑ r ∈ Dtuples P D j, (c r) ^ 2 / (∏ i : Fin j, r i).totient

/- ### Basic properties of `psiP` and `psiD` -/

lemma psiP_periodic (Q : ℕ) (b : ℤ) {k : ℕ} (s : Fin k → ℤ) (i : Fin k) (p : ℕ) (t : ℤ) :
    psiP Q b s i p (t + p) = psiP Q b s i p t := by
  unfold psiP Lform
  have hiff : (p : ℤ) ∣ b + (Q : ℤ) * (t + p) + s i ↔ (p : ℤ) ∣ b + (Q : ℤ) * t + s i := by
    have hrew : b + (Q : ℤ) * (t + p) + s i = (b + (Q : ℤ) * t + s i) + (p : ℤ) * (Q : ℤ) := by ring
    rw [hrew, dvd_add_left (dvd_mul_right (p : ℤ) (Q : ℤ))]
  simp only [hiff]

lemma psiP_expand {Q : ℕ} {b : ℤ} {k : ℕ} {s : Fin k → ℤ} {i : Fin k} {p : ℕ} (hp : p.Prime)
    (t : ℤ) :
    psiP Q b s i p t =
      (1 / ((p : ℝ) - 1)) * (1 - (p : ℝ) * if (p : ℤ) ∣ Lform Q b s i t then 1 else 0) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold psiP
  split_ifs
  · field_simp; ring
  · field_simp; ring

lemma psiD_one (Q : ℕ) (b : ℤ) {k : ℕ} (s : Fin k → ℤ) (i : Fin k) (t : ℤ) :
    psiD Q b s i 1 t = 1 := by
  simp [psiD]

/-- If `d` is squarefree and no prime factor of `d` divides `L_i(t)`, then `ψ_{i,d}(t) = 1 / φ(d)`. -/
lemma psiD_eq_inv_totient_of_not_dvd {Q : ℕ} {b : ℤ} {k : ℕ} {s : Fin k → ℤ} {i : Fin k}
    {d : ℕ} (hsq : Squarefree d) (_hd0 : d ≠ 0) (t : ℤ)
    (hndvd : ∀ p ∈ d.primeFactors, ¬ (p : ℤ) ∣ Lform Q b s i t) :
    psiD Q b s i d t = (1 : ℝ) / d.totient := by
  unfold psiD
  have h1 : ∏ p ∈ d.primeFactors, psiP Q b s i p t =
      ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    unfold psiP
    rw [ite_eq_right (hndvd p hp)]
  rw [h1]
  have hpf_p : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hphi : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have hd_eq : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
    have hm : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, (p.totient : ℝ) := by
      conv_lhs => rw [hd_eq]
      exact mult_prod_primes (f := fun n : ℕ => (n.totient : ℝ)) hpf_p (by simp)
        (fun a b hab => by rw [Nat.totient_mul hab, Nat.cast_mul])
    rw [hm]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.totient_prime (hpf_p p hp), Nat.cast_sub (hpf_p p hp).one_le, Nat.cast_one]
  rw [hphi, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun _ _ => one_div _

/-- Divisor expansion of `ψ_{i,d}(t)` for squarefree `d > 0`. -/
lemma psiD_expand {Q : ℕ} {b : ℤ} {k : ℕ} {s : Fin k → ℤ} {i : Fin k}
    {d : ℕ} (hsq : Squarefree d) (_hd0 : d ≠ 0) (t : ℤ) :
    psiD Q b s i d t =
      (1 / (d.totient : ℝ)) *
        ∑ e ∈ d.divisors, (-1 : ℝ) ^ e.primeFactors.card * (e : ℝ) *
          (if (e : ℤ) ∣ Lform Q b s i t then 1 else 0) := by
  have hpf_p : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hd_eq : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
  have hphi : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have hm : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, (p.totient : ℝ) := by
      conv_lhs => rw [hd_eq]
      exact mult_prod_primes (f := fun n : ℕ => (n.totient : ℝ)) hpf_p (by simp)
        (fun a b hab => by rw [Nat.totient_mul hab, Nat.cast_mul])
    rw [hm]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.totient_prime (hpf_p p hp), Nat.cast_sub (hpf_p p hp).one_le, Nat.cast_one]
  unfold psiD
  have hstep1 : ∏ p ∈ d.primeFactors, psiP Q b s i p t =
      (1 / (d.totient : ℝ)) *
        ∏ p ∈ d.primeFactors, (1 + (-(p : ℝ) * (if (p : ℤ) ∣ Lform Q b s i t then 1 else 0))) := by
    rw [hphi, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [psiP_expand (hpf_p p hp) t, one_div]
    ring
  rw [hstep1]
  congr 1
  -- Apply `sum_divisors_mult_prod_primes`!
  have hmult := sum_divisors_mult_prod_primes hpf_p
    (f := fun e => (-1 : ℝ) ^ e.primeFactors.card * (e : ℝ) *
      (if (e : ℤ) ∣ Lform Q b s i t then 1 else 0))
    (by simp)
    (fun u v huv => by
      by_cases hu0 : u = 0
      · subst hu0; simp
      by_cases hv0 : v = 0
      · subst hv0; simp
      have hdisj : Disjoint u.primeFactors v.primeFactors := by
        rw [Finset.disjoint_left]
        intro p hpu hpv
        have h1 : p ∣ u := Nat.dvd_of_mem_primeFactors hpu
        have h2 : p ∣ v := Nat.dvd_of_mem_primeFactors hpv
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpu
        exact hpr.ne_one (Nat.dvd_one.mp (huv.gcd_eq_one ▸ Nat.dvd_gcd h1 h2))
      rw [Nat.primeFactors_mul hu0 hv0, Finset.card_union_of_disjoint hdisj, pow_add, Nat.cast_mul]
      have hdvd_iff : ((u * v : ℕ) : ℤ) ∣ Lform Q b s i t ↔
          (u : ℤ) ∣ Lform Q b s i t ∧ (v : ℤ) ∣ Lform Q b s i t := by
        rw [Nat.cast_mul]
        constructor
        · intro h
          exact ⟨(dvd_mul_right (u : ℤ) (v : ℤ)).trans h, (dvd_mul_left (v : ℤ) (u : ℤ)).trans h⟩
        · rintro ⟨hu, hv⟩
          have h1 : u ∣ (Lform Q b s i t).natAbs := Int.natCast_dvd.mp hu
          have h2 : v ∣ (Lform Q b s i t).natAbs := Int.natCast_dvd.mp hv
          exact Int.natCast_dvd.mpr (huv.mul_dvd_of_dvd_of_dvd h1 h2)
      simp only [hdvd_iff]
      by_cases hu : (u : ℤ) ∣ Lform Q b s i t <;> by_cases hv : (v : ℤ) ∣ Lform Q b s i t
      · simp [hu, hv]; ring
      · simp [hu, hv]
      · simp [hu, hv]
      · simp [hu, hv])
  rw [← hd_eq] at hmult
  rw [hmult]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := hpf_p p hp
  rw [hpr.primeFactors, Finset.card_singleton, pow_one]
  ring

/- ### Lemma 3.5: Local Character Moments -/

/-- Unique root of `L_i(t) ≡ 0 [ZMOD p]` in `ZMod p` when `p.Prime` and `Coprime Q p`. -/
lemma Lform_dvd_iff_zmod {Q : ℕ} {b : ℤ} {k : ℕ} {s : Fin k → ℤ} {i : Fin k}
    {p : ℕ} (hp : p.Prime) (hQp : Nat.Coprime Q p) (x : ZMod p) :
    (p : ℤ) ∣ Lform Q b s i (x.val : ℤ) ↔
      x = -(((b + s i : ℤ) : ZMod p) * ((ZMod.unitOfCoprime Q hQp)⁻¹ : (ZMod p)ˣ)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold Lform
  push_cast
  rw [ZMod.natCast_zmod_val]
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime Q hQp
  have hu : (u : ZMod p) = (Q : ZMod p) := ZMod.coe_unitOfCoprime Q hQp
  constructor
  · intro h
    have h1 : (u : ZMod p) * x = -((b : ZMod p) + (s i : ZMod p)) := by
      rw [hu]; linear_combination h
    calc x = (u⁻¹ : (ZMod p)ˣ) * ((u : ZMod p) * x) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (u⁻¹ : (ZMod p)ˣ) * -((b : ZMod p) + (s i : ZMod p)) := by rw [h1]
      _ = -(((b : ZMod p) + (s i : ZMod p)) * (u⁻¹ : (ZMod p)ˣ)) := by ring
  · intro h
    rw [h]
    have hmul : (Q : ZMod p) * -(((b : ZMod p) + (s i : ZMod p)) * (u⁻¹ : (ZMod p)ˣ)) =
        -((b : ZMod p) + (s i : ZMod p)) := by
      rw [← hu, mul_neg, mul_comm ((b : ZMod p) + _), ← mul_assoc, Units.mul_inv, one_mul]
    rw [hmul]
    ring

/-- Lemma 3.5(a): `E_avg p (psiP Q b s i p) = 0`. -/
lemma E_avg_psiP {Q : ℕ} {b : ℤ} {k : ℕ} {s : Fin k → ℤ} {i : Fin k}
    {p : ℕ} (hp : p.Prime) (hQp : Nat.Coprime Q p) :
    E_avg p (psiP Q b s i p) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold E_avg
  rw [sum_range_eq_sum_zmod]
  set r : ZMod p := -(((b + s i : ℤ) : ZMod p) * ((ZMod.unitOfCoprime Q hQp)⁻¹ : (ZMod p)ˣ))
  have hsum : ∑ x : ZMod p, psiP Q b s i p (x.val : ℤ) =
      (-1 : ℝ) + ((p : ℝ) - 1) * (1 / ((p : ℝ) - 1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hr : psiP Q b s i p (r.val : ℤ) = -1 := by
      unfold psiP; rw [ite_eq_left ((Lform_dvd_iff_zmod hp hQp r).mpr rfl)]
    rw [hr]
    congr 1
    have hrest : ∀ x ∈ (Finset.univ : Finset (ZMod p)).erase r,
        psiP Q b s i p (x.val : ℤ) = 1 / ((p : ℝ) - 1) := by
      intro x hx
      unfold psiP
      rw [ite_eq_right (by rw [Lform_dvd_iff_zmod hp hQp x]; exact (Finset.mem_erase.mp hx).1)]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [hsum, mul_one_div_cancel hp1, neg_add_cancel, mul_zero]

/-- Lemma 3.5(b): `E_avg p ((psiP Q b s i p)^2) = 1 / (p - 1)`. -/
lemma E_avg_psiP_sq {Q : ℕ} {b : ℤ} {k : ℕ} {s : Fin k → ℤ} {i : Fin k}
    {p : ℕ} (hp : p.Prime) (hQp : Nat.Coprime Q p) :
    E_avg p (fun t => (psiP Q b s i p t) ^ 2) = 1 / ((p : ℝ) - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold E_avg
  rw [sum_range_eq_sum_zmod (F := fun t => (psiP Q b s i p t) ^ 2)]
  set r : ZMod p := -(((b + s i : ℤ) : ZMod p) * ((ZMod.unitOfCoprime Q hQp)⁻¹ : (ZMod p)ˣ))
  have hsum : ∑ x : ZMod p, (psiP Q b s i p (x.val : ℤ)) ^ 2 =
      (1 : ℝ) + ((p : ℝ) - 1) * (1 / ((p : ℝ) - 1)) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hr : (psiP Q b s i p (r.val : ℤ)) ^ 2 = 1 := by
      unfold psiP; rw [ite_eq_left ((Lform_dvd_iff_zmod hp hQp r).mpr rfl)]; norm_num
    rw [hr]
    congr 1
    have hrest : ∀ x ∈ (Finset.univ : Finset (ZMod p)).erase r,
        (psiP Q b s i p (x.val : ℤ)) ^ 2 = (1 / ((p : ℝ) - 1)) ^ 2 := by
      intro x hx
      unfold psiP
      rw [ite_eq_right (by rw [Lform_dvd_iff_zmod hp hQp x]; exact (Finset.mem_erase.mp hx).1)]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [hsum]
  field_simp
  ring

/-- Lemma 3.5(c): For `i ≠ j` with `¬ p ∣ (s i - s j)`, `E_avg p (psiP_i * psiP_j) = -1 / (p - 1)^2`. -/
lemma E_avg_psiP_mul {Q : ℕ} {b : ℤ} {k : ℕ} {s : Fin k → ℤ} {i j : Fin k}
    {p : ℕ} (hp : p.Prime) (hQp : Nat.Coprime Q p) (hndvd : ¬ (p : ℤ) ∣ (s i - s j)) :
    E_avg p (fun t => psiP Q b s i p t * psiP Q b s j p t) = -(1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold E_avg
  rw [sum_range_eq_sum_zmod (F := fun t => psiP Q b s i p t * psiP Q b s j p t)]
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime Q hQp
  set ri : ZMod p := -(((b + s i : ℤ) : ZMod p) * (u⁻¹ : (ZMod p)ˣ))
  set rj : ZMod p := -(((b + s j : ℤ) : ZMod p) * (u⁻¹ : (ZMod p)ˣ))
  have hrirj : ri ≠ rj := by
    intro hEq
    have h1 : (((b + s i : ℤ) : ZMod p)) * (u⁻¹ : (ZMod p)ˣ) =
        (((b + s j : ℤ) : ZMod p)) * (u⁻¹ : (ZMod p)ˣ) := neg_inj.mp hEq
    have h2 : ((b + s i : ℤ) : ZMod p) = ((b + s j : ℤ) : ZMod p) := by
      have hmul := congrArg (· * (u : ZMod p)) h1
      simpa only [mul_assoc, Units.inv_mul, mul_one] using hmul
    have h3 : ((s i - s j : ℤ) : ZMod p) = 0 := by
      push_cast at h2 ⊢; linear_combination h2
    exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h3)
  have hsum : ∑ x : ZMod p, psiP Q b s i p (x.val : ℤ) * psiP Q b s j p (x.val : ℤ) =
      (-1) * (1 / ((p : ℝ) - 1)) + (1 / ((p : ℝ) - 1)) * (-1) +
        ((p : ℝ) - 2) * ((1 / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ri)]
    have hrj_mem : rj ∈ (Finset.univ : Finset (ZMod p)).erase ri :=
      Finset.mem_erase.mpr ⟨hrirj.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hrj_mem, ← add_assoc]
    have hti : psiP Q b s i p (ri.val : ℤ) * psiP Q b s j p (ri.val : ℤ) =
        (-1) * (1 / ((p : ℝ) - 1)) := by
      unfold psiP
      rw [ite_eq_left ((Lform_dvd_iff_zmod hp hQp ri).mpr rfl),
          ite_eq_right (by rw [Lform_dvd_iff_zmod hp hQp ri]; exact hrirj)]
    have htj : psiP Q b s i p (rj.val : ℤ) * psiP Q b s j p (rj.val : ℤ) =
        (1 / ((p : ℝ) - 1)) * (-1) := by
      unfold psiP
      rw [ite_eq_right (by rw [Lform_dvd_iff_zmod hp hQp rj]; exact hrirj.symm),
          ite_eq_left ((Lform_dvd_iff_zmod hp hQp rj).mpr rfl)]
    rw [hti, htj]
    congr 1
    set rem := ((Finset.univ : Finset (ZMod p)).erase ri).erase rj
    have hrest : ∀ x ∈ rem, psiP Q b s i p (x.val : ℤ) * psiP Q b s j p (x.val : ℤ) =
        (1 / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) := by
      intro x hx
      have h1 := Finset.mem_erase.mp hx
      have h2 := Finset.mem_erase.mp h1.2
      unfold psiP
      rw [ite_eq_right (by rw [Lform_dvd_iff_zmod hp hQp x]; exact h2.1),
          ite_eq_right (by rw [Lform_dvd_iff_zmod hp hQp x]; exact h1.1)]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul]
    have hcard : rem.card = p - 2 := by
      rw [Finset.card_erase_of_mem hrj_mem, Finset.card_erase_of_mem (Finset.mem_univ ri),
          Finset.card_univ, ZMod.card]
      omega
    rw [hcard, Nat.cast_sub hp.two_le]
    norm_num
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [hsum]
  field_simp
  ring

/- ### Tuple-to-Assignment Bijection -/

lemma totient_prod_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : Set.Pairwise (s : Set ι) (fun i j => Nat.Coprime (f i) (f j))) :
    (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i).totient := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) := by
      clear ih
      induction s using Finset.induction_on with
      | empty => simp
      | insert b s hbs ihs =>
        rw [Finset.prod_insert hbs]
        have hab : Nat.Coprime (f a) (f b) := hcop (by simp) (by simp) (fun h => has (h ▸ by simp))
        have hsub : Set.Pairwise ((insert a s : Finset ι) : Set ι) (fun i j => Nat.Coprime (f i) (f j)) :=
          hcop.mono (by intro x hx; simp only [Finset.coe_insert, Set.mem_insert_iff] at hx ⊢; tauto)
        exact hab.mul_right (ihs (fun h => has (Finset.mem_insert_of_mem h)) hsub)
    rw [Nat.totient_mul hcop_a, ih (hcop.mono (by intro x hx; exact Finset.mem_insert_of_mem hx))]

lemma dvd_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) {M : ℕ}
    (hdvd : ∀ i ∈ s, f i ∣ M)
    (hcop : Set.Pairwise (s : Set ι) (fun i j => Nat.Coprime (f i) (f j))) :
    (∏ i ∈ s, f i) ∣ M := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) := by
      clear ih hdvd
      induction s using Finset.induction_on with
      | empty => simp
      | insert b s hbs ihs =>
        rw [Finset.prod_insert hbs]
        have hab : Nat.Coprime (f a) (f b) := hcop (by simp) (by simp) (fun h => has (h ▸ by simp))
        have hsub : Set.Pairwise ((insert a s : Finset ι) : Set ι) (fun i j => Nat.Coprime (f i) (f j)) :=
          hcop.mono (by intro x hx; simp only [Finset.coe_insert, Set.mem_insert_iff] at hx ⊢; tauto)
        exact hab.mul_right (ihs (fun h => has (Finset.mem_insert_of_mem h)) hsub)
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (by simp))
      (ih (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
          (hcop.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)))

/-- Bijection between `Dtuples P D j` with product `n` and assignments `n.primeFactors → Fin j`. -/
noncomputable def tupleEquivAssign {P D j n : ℕ} (hP : Squarefree P) (hP0 : P ≠ 0)
    (hn : n ∣ P) (hnD : n ≤ D) :
    {r : Fin j → ℕ // r ∈ Dtuples P D j ∧ (∏ i : Fin j, r i) = n} ≃ (n.primeFactors → Fin j) := by
  have hn0 : n ≠ 0 := fun h => hP0 (by simpa [h] using hn)
  have hnsq : Squarefree n := hP.squarefree_of_dvd hn
  -- Helper: from `f : n.primeFactors → Fin j`, build `r : Fin j → ℕ`
  let ofFun : (n.primeFactors → Fin j) → (Fin j → ℕ) := fun f i =>
    ∏ p ∈ n.primeFactors.attach.filter (fun p => f p = i), p.1
  have hofFun_prod : ∀ f : n.primeFactors → Fin j, ∏ i : Fin j, ofFun f i = n := by
    intro f
    have hpart : (∏ i : Fin j, ∏ p ∈ n.primeFactors.attach.filter (fun p => f p = i), p.1) =
        ∏ p ∈ n.primeFactors.attach, p.1 := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [hpart, Finset.prod_attach n.primeFactors (fun p => p)]
    exact Nat.prod_primeFactors_of_squarefree hnsq
  have hofFun_mem : ∀ f : n.primeFactors → Fin j, ofFun f ∈ Dtuples P D j := by
    intro f
    rw [Dtuples, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Nat.mem_divisors.mpr ⟨?_, hP0⟩, ?_, (hofFun_prod f).symm ▸ hnD⟩
    · have hdvd_n : ofFun f i ∣ n := by
        rw [← hofFun_prod f]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      exact hdvd_n.trans hn
    · intro i l hil
      have hdisj : Disjoint (n.primeFactors.attach.filter (fun p => f p = i))
          (n.primeFactors.attach.filter (fun p => f p = l)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        exact hil (h1.symm.trans h2)
      -- Coprime products of disjoint sets of primes
      have hcop_sets : ∀ (A B : Finset {p // p ∈ n.primeFactors}), Disjoint A B →
          Nat.Coprime (∏ p ∈ A, p.1) (∏ p ∈ B, p.1) := by
        intro A B hAB
        induction A using Finset.induction_on with
        | empty => simp
        | insert a A haA ih =>
          rw [Finset.prod_insert haA]
          have ha_not_B : a ∉ B := Finset.disjoint_left.mp hAB (Finset.mem_insert_self _ _)
          have ha_prime : a.1.Prime := Nat.prime_of_mem_primeFactors a.2
          have hcop_aB : Nat.Coprime a.1 (∏ p ∈ B, p.1) := by
            clear ih hAB haA
            induction B using Finset.induction_on with
            | empty => simp
            | insert b B hbB ihB =>
              rw [Finset.prod_insert hbB]
              have hab : a.1 ≠ b.1 := fun h => ha_not_B (Subtype.ext h ▸ Finset.mem_insert_self _ _)
              have hb_prime : b.1.Prime := Nat.prime_of_mem_primeFactors b.2
              exact ((ha_prime.coprime_iff_not_dvd).mpr fun hdvd =>
                hab ((Nat.prime_dvd_prime_iff_eq ha_prime hb_prime).mp hdvd)).mul_right
                (ihB fun h => ha_not_B (Finset.mem_insert_of_mem h))
          exact hcop_aB.mul_left (ih (Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hAB))
      exact hcop_sets _ _ hdisj
  -- Forward map: from `r` with `r ∈ Dtuples` and `∏ r = n`, find unique index `i` with `p ∣ r i`
  have hexists_idx : ∀ (r : {r : Fin j → ℕ // r ∈ Dtuples P D j ∧ (∏ i : Fin j, r i) = n})
      (p : n.primeFactors), ∃ i : Fin j, p.1 ∣ r.1 i := by
    intro r p
    have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hpdvd : p.1 ∣ ∏ i : Fin j, r.1 i := by
      rw [r.2.2]; exact Nat.dvd_of_mem_primeFactors p.2
    obtain ⟨i, _, hi⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hpdvd
    exact ⟨i, hi⟩
  have huniq_idx : ∀ (r : {r : Fin j → ℕ // r ∈ Dtuples P D j ∧ (∏ i : Fin j, r i) = n})
      (p : n.primeFactors) {i l : Fin j}, p.1 ∣ r.1 i → p.1 ∣ r.1 l → i = l := by
    intro r p i l hi hl
    by_contra hne
    have hcop : Nat.Coprime (r.1 i) (r.1 l) := (Finset.mem_filter.mp r.2.1).2.1 hne
    have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    exact hp_prime.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hi hl))
  let toFun : {r : Fin j → ℕ // r ∈ Dtuples P D j ∧ (∏ i : Fin j, r i) = n} →
      (n.primeFactors → Fin j) := fun r p => Classical.choose (hexists_idx r p)
  refine
    { toFun := toFun
      invFun := fun f => ⟨ofFun f, hofFun_mem f, hofFun_prod f⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro r
    ext i
    have hri_dvd_n : r.1 i ∣ n := by
      have h := Finset.dvd_prod_of_mem r.1 (Finset.mem_univ i)
      exact h.trans (dvd_of_eq r.2.2)
    have hri_sq : Squarefree (r.1 i) := hnsq.squarefree_of_dvd hri_dvd_n
    have hri_0 : r.1 i ≠ 0 := fun h => hn0 (by simpa [h] using hri_dvd_n)
    have hpf_eq : (n.primeFactors.attach.filter (fun p => toFun r p = i)).image Subtype.val =
        (r.1 i).primeFactors := by
      ext q
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨q, hq, hidx, rfl⟩
        have hq_dvd : q ∣ r.1 i := by
          have := Classical.choose_spec (hexists_idx r ⟨q, hq⟩)
          exact hidx ▸ this
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hq_dvd, hri_0⟩
      · intro hq
        have hqn : q ∈ n.primeFactors := Nat.primeFactors_mono hri_dvd_n hn0 hq
        refine ⟨q, hqn, ?_, rfl⟩
        exact huniq_idx r ⟨q, hqn⟩ (Classical.choose_spec (hexists_idx r ⟨q, hqn⟩))
          (Nat.dvd_of_mem_primeFactors hq)
    calc ofFun (toFun r) i
      _ = ∏ q ∈ (n.primeFactors.attach.filter (fun p => toFun r p = i)).image Subtype.val, q := by
          rw [Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
      _ = ∏ q ∈ (r.1 i).primeFactors, q := by rw [hpf_eq]
      _ = r.1 i := Nat.prod_primeFactors_of_squarefree hri_sq
  · intro f
    funext p
    have hspec : p.1 ∣ ofFun f (toFun ⟨ofFun f, hofFun_mem f, hofFun_prod f⟩ p) :=
      Classical.choose_spec (hexists_idx ⟨ofFun f, hofFun_mem f, hofFun_prod f⟩ p)
    have hmem : p.1 ∣ ofFun f (f p) :=
      Finset.dvd_prod_of_mem (fun q : {q // q ∈ n.primeFactors} => q.1)
        (Finset.mem_filter.mpr ⟨Finset.mem_attach _ p, rfl⟩)
    exact huniq_idx ⟨ofFun f, hofFun_mem f, hofFun_prod f⟩ p hspec hmem

lemma tupleEquivAssign_dvd_iff {P D j n : ℕ} (hP : Squarefree P) (hP0 : P ≠ 0)
    (hn : n ∣ P) (hnD : n ≤ D)
    (r : {r : Fin j → ℕ // r ∈ Dtuples P D j ∧ (∏ i : Fin j, r i) = n})
    (p : n.primeFactors) (i : Fin j) :
    p.1 ∣ r.1 i ↔ tupleEquivAssign hP hP0 hn hnD r p = i := by
  have hcop : Pairwise (fun a b => Nat.Coprime (r.1 a) (r.1 b)) := (Finset.mem_filter.mp r.2.1).2.1
  have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
  have hspec : p.1 ∣ r.1 (tupleEquivAssign hP hP0 hn hnD r p) := by
    have h1 := (tupleEquivAssign hP hP0 hn hnD).left_inv r
    have hri := congrFun (congrArg Subtype.val h1) (tupleEquivAssign hP hP0 hn hnD r p)
    rw [← hri]
    dsimp only [tupleEquivAssign]
    exact Finset.dvd_prod_of_mem (f := fun q : {q // q ∈ n.primeFactors} => q.1)
      (Finset.mem_filter.mpr ⟨Finset.mem_attach _ p, rfl⟩)
  constructor
  · intro hpi
    by_contra hne
    have hc := hcop hne
    exact hp_prime.ne_one (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hspec hpi))
  · intro heq
    exact heq ▸ hspec

/- ### Lemma 3.6: Finite Averages Comparison -/

/-- For a pairwise coprime tuple `m` of divisors of `P*`, `(∀ i, m_i ∣ L_i(t)) ↔ t ≡ a [ZMOD ∏ m]`. -/
lemma exists_crt_residue_for_forms {x k j : ℕ} {hj : j ≤ k} {Q : ℕ} {b : ℤ} {s : Fin k → ℤ}
    (hQP : Nat.Coprime Q (Pstar x s))
    (m : Fin j → ℕ) (hm_dvd : ∀ i, m i ∣ Pstar x s)
    (hm_cop : Pairwise (fun i l => Nat.Coprime (m i) (m l))) :
    ∃ a : ℤ, ∀ t : ℤ,
      (∀ i : Fin j, ((m i : ℕ) : ℤ) ∣ Lform Q b s (Fin.castLE hj i) t) ↔
        t ≡ a [ZMOD ((∏ i : Fin j, m i : ℕ) : ℤ)] := by
  have hSsp : ∀ p ∈ Sstar x s, p.Prime := fun _ hp => Sstar_prime hp
  have hPsq : Squarefree (Pstar x s) := prod_primes_squarefree hSsp
  set M := ∏ i : Fin j, m i
  have hM_dvd : M ∣ Pstar x s :=
    dvd_prod_of_pairwise_coprime Finset.univ m (fun i _ => hm_dvd i) (fun i _ l _ h => hm_cop h)
  have hM_pos : 0 < M := Nat.pos_of_dvd_of_pos hM_dvd (Pstar_pos x s)
  have hM_sq : Squarefree M := hPsq.squarefree_of_dvd hM_dvd
  -- First prove for any single prime `p ∣ m i` that `p ∣ L_i(t) ↔ t ≡ a_p [ZMOD p]`
  -- Better: build `a : ZMod M` via CRT over `i : Fin j` (induction on `S : Finset (Fin j)`!)
  have hgeneral : ∀ S : Finset (Fin j),
      ∃ a : ℤ, ∀ t : ℤ,
        (∀ i ∈ S, ((m i : ℕ) : ℤ) ∣ Lform Q b s (Fin.castLE hj i) t) ↔
          t ≡ a [ZMOD ((∏ i ∈ S, m i : ℕ) : ℤ)] := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun t => ?_⟩
      simp [Int.ModEq]
    | insert i S hiS ih =>
      rcases ih with ⟨aS, haS⟩
      -- Also get a single residue `ai` mod `m i`
      have hmi_res : ∃ ai : ℤ, ∀ t : ℤ,
          ((m i : ℕ) : ℤ) ∣ Lform Q b s (Fin.castLE hj i) t ↔ t ≡ ai [ZMOD ((m i : ℕ) : ℤ)] := by
        have hcop_Qi : Nat.Coprime Q (m i) := hQP.coprime_dvd_right (hm_dvd i)
        have hmi_pos : 0 < m i := Nat.pos_of_dvd_of_pos (hm_dvd i) (Pstar_pos x s)
        have : NeZero (m i) := ⟨hmi_pos.ne'⟩
        have hunit : IsUnit ((Q : ZMod (m i))) := (ZMod.isUnit_iff_coprime Q (m i)).mpr hcop_Qi
        obtain ⟨u, hu⟩ := hunit
        let ai_zmod : ZMod (m i) := -(((b + s (Fin.castLE hj i) : ℤ) : ZMod (m i)) * (u⁻¹ : (ZMod (m i))ˣ))
        refine ⟨(ai_zmod.val : ℤ), fun t => ?_⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.ModEq, ← ZMod.intCast_eq_intCast_iff']
        unfold Lform
        push_cast
        rw [ZMod.natCast_zmod_val]
        constructor
        · intro h
          have h1 : (Q : ZMod (m i)) * (t : ZMod (m i)) = -((b : ZMod (m i)) + (s (Fin.castLE hj i) : ZMod (m i))) := by
            linear_combination h
          have h2 : (u : ZMod (m i)) * (t : ZMod (m i)) = -((b : ZMod (m i)) + (s (Fin.castLE hj i) : ZMod (m i))) := by
            rwa [hu]
          calc (t : ZMod (m i)) = (u⁻¹ : (ZMod (m i))ˣ) * ((u : ZMod (m i)) * (t : ZMod (m i))) := by
                rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = (u⁻¹ : (ZMod (m i))ˣ) * -((b : ZMod (m i)) + (s (Fin.castLE hj i) : ZMod (m i))) := by rw [h2]
            _ = ai_zmod := by simp only [ai_zmod, Int.cast_add]; ring
        · intro h
          rw [h]
          have hmul : (Q : ZMod (m i)) * ai_zmod = -((b : ZMod (m i)) + (s (Fin.castLE hj i) : ZMod (m i))) := by
            simp only [ai_zmod, Int.cast_add, ← hu]
            rw [mul_neg, mul_comm ((b : ZMod (m i)) + _), ← mul_assoc, Units.mul_inv, one_mul]
          rw [hmul]; ring
      rcases hmi_res with ⟨ai, hai⟩
      have hcop_iS : Nat.Coprime (m i) (∏ l ∈ S, m l) := by
        clear haS hai aS ai
        induction S using Finset.induction_on with
        | empty => simp
        | insert l S hlS ihS =>
          rw [Finset.prod_insert hlS]
          have hil : i ≠ l := fun h => hiS (h ▸ Finset.mem_insert_self _ _)
          exact (hm_cop hil).mul_right (ihS fun h => hiS (Finset.mem_insert_of_mem h))
      have hmi_pos : 0 < m i := Nat.pos_of_dvd_of_pos (hm_dvd i) (Pstar_pos x s)
      have hMS_pos : 0 < ∏ l ∈ S, m l :=
        Finset.prod_pos fun l _ => Nat.pos_of_dvd_of_pos (hm_dvd l) (Pstar_pos x s)
      have : NeZero (m i) := ⟨hmi_pos.ne'⟩
      have : NeZero (∏ l ∈ S, m l) := ⟨hMS_pos.ne'⟩
      have : NeZero (m i * ∏ l ∈ S, m l) := ⟨mul_ne_zero hmi_pos.ne' hMS_pos.ne'⟩
      let e := ZMod.chineseRemainder hcop_iS
      let a_zmod : ZMod (m i * ∏ l ∈ S, m l) := e.symm ((ai : ZMod (m i)), (aS : ZMod (∏ l ∈ S, m l)))
      refine ⟨(a_zmod.val : ℤ), fun t => ?_⟩
      rw [Finset.prod_insert hiS]
      have hforall : (∀ l ∈ insert i S, ((m l : ℕ) : ℤ) ∣ Lform Q b s (Fin.castLE hj l) t) ↔
          t ≡ ai [ZMOD ((m i : ℕ) : ℤ)] ∧ t ≡ aS [ZMOD ((∏ l ∈ S, m l : ℕ) : ℤ)] := by
        simp only [Finset.mem_insert, forall_eq_or_imp, hai, haS]
      rw [hforall]
      rw [Int.ModEq, Int.ModEq, Int.ModEq,
          ← ZMod.intCast_eq_intCast_iff', ← ZMod.intCast_eq_intCast_iff', ← ZMod.intCast_eq_intCast_iff']
      have he_eq : e (t : ZMod (m i * ∏ l ∈ S, m l)) = ((t : ZMod (m i)), (t : ZMod (∏ l ∈ S, m l))) :=
        map_intCast e t
      have ha_eq : e ((a_zmod.val : ℤ) : ZMod (m i * ∏ l ∈ S, m l)) =
          ((ai : ZMod (m i)), (aS : ZMod (∏ l ∈ S, m l))) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        exact e.apply_symm_apply _
      constructor
      · rintro ⟨h1, h2⟩
        apply e.injective
        rw [he_eq, ha_eq, h1, h2]
      · intro h
        have h' := congrArg e h
        rw [he_eq, ha_eq] at h'
        exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  obtain ⟨a, ha⟩ := hgeneral Finset.univ
  exact ⟨a, fun t => by simpa only [Finset.mem_univ, forall_true_left] using ha t⟩

/-- Single indicator product error bound: `|(1/T) ∑_{t=1}^T 1_e 1_{e'} - E_avg P* (1_e 1_{e'})| ≤ 1 / T`. -/
lemma indicator_prod_avg_error {x k j T : ℕ} {hj : j ≤ k} {Q : ℕ} {b : ℤ} {s : Fin k → ℤ}
    (hT : 1 ≤ T) (hQP : Nat.Coprime Q (Pstar x s))
    (e e' : Fin j → ℕ) (he : ∀ i, e i ∣ Pstar x s) (he' : ∀ i, e' i ∣ Pstar x s) :
    let ind : (Fin j → ℕ) → ℤ → ℝ := fun f t =>
      if ∀ i : Fin j, ((f i : ℕ) : ℤ) ∣ Lform Q b s (Fin.castLE hj i) t then 1 else 0
    |((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ind e t * ind e' t) -
      E_avg (Pstar x s) (fun t => ind e t * ind e' t)| ≤ 1 / (T : ℝ) := by
  intro ind
  let m : Fin j → ℕ := fun i => Nat.lcm (e i) (e' i)
  have hm_dvd : ∀ i, m i ∣ Pstar x s := fun i => Nat.lcm_dvd (he i) (he' i)
  have hind_mul : ∀ t : ℤ, ind e t * ind e' t =
      if ∀ i : Fin j, ((m i : ℕ) : ℤ) ∣ Lform Q b s (Fin.castLE hj i) t then 1 else 0 := by
    intro t
    have hiff : (∀ i : Fin j, ((e i : ℕ) : ℤ) ∣ Lform Q b s (Fin.castLE hj i) t) ∧
        (∀ i : Fin j, ((e' i : ℕ) : ℤ) ∣ Lform Q b s (Fin.castLE hj i) t) ↔
        (∀ i : Fin j, ((m i : ℕ) : ℤ) ∣ Lform Q b s (Fin.castLE hj i) t) := by
      constructor
      · rintro ⟨h1, h2⟩ i
        exact Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp (h1 i)) (Int.natCast_dvd.mp (h2 i)))
      · intro h
        exact ⟨fun i => (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left _ _)).trans (h i),
               fun i => (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right _ _)).trans (h i)⟩
    simp only [ind, ← hiff]
    by_cases h1 : ∀ i : Fin j, ((e i : ℕ) : ℤ) ∣ Lform Q b s (Fin.castLE hj i) t <;>
      by_cases h2 : ∀ i : Fin j, ((e' i : ℕ) : ℤ) ∣ Lform Q b s (Fin.castLE hj i) t <;>
      simp [h1, h2]
  by_cases hcop : Pairwise (fun i l => Nat.Coprime (m i) (m l))
  · obtain ⟨a, ha⟩ := exists_crt_residue_for_forms (hj := hj) (b := b) hQP m hm_dvd hcop
    set M := ∏ i : Fin j, m i
    have hM_dvd : M ∣ Pstar x s :=
      dvd_prod_of_pairwise_coprime Finset.univ m (fun i _ => hm_dvd i) (fun i _ l _ h => hcop h)
    have hM_pos : 0 < M := Nat.pos_of_dvd_of_pos hM_dvd (Pstar_pos x s)
    have hrew_f : ∀ t : ℤ, ind e t * ind e' t = if t ≡ a [ZMOD (M : ℤ)] then 1 else 0 := by
      intro t; rw [hind_mul t]; exact if_congr (ha t) rfl rfl
    have hper : ∀ t : ℤ, (if t + (M : ℤ) ≡ a [ZMOD (M : ℤ)] then (1 : ℝ) else 0) =
        if t ≡ a [ZMOD (M : ℤ)] then 1 else 0 := by
      intro t
      have hiff : t + (M : ℤ) ≡ a [ZMOD (M : ℤ)] ↔ t ≡ a [ZMOD (M : ℤ)] := by
        rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
        have : a - (t + (M : ℤ)) = (a - t) - (M : ℤ) := by ring
        rw [this, dvd_sub_left dvd_rfl]
      simp only [hiff]
    have hE_eq : E_avg (Pstar x s) (fun t => ind e t * ind e' t) = 1 / (M : ℝ) := by
      have h1 : (fun t => ind e t * ind e' t) = (fun t => if t ≡ a [ZMOD (M : ℤ)] then (1 : ℝ) else 0) :=
        funext hrew_f
      rw [h1, E_avg_eq_of_dvd (Pstar_pos x s) hM_dvd hper]
      unfold E_avg
      have : NeZero M := ⟨hM_pos.ne'⟩
      rw [sum_range_eq_sum_zmod (F := fun t => if t ≡ a [ZMOD (M : ℤ)] then (1 : ℝ) else 0)]
      have hsum1 : ∑ x : ZMod M, (if (x.val : ℤ) ≡ a [ZMOD (M : ℤ)] then (1 : ℝ) else 0) = 1 := by
        have hcond : ∀ x : ZMod M, ((x.val : ℤ) ≡ a [ZMOD (M : ℤ)]) ↔ x = (a : ZMod M) := by
          intro x
          rw [Int.ModEq, ← ZMod.intCast_eq_intCast_iff', Int.cast_natCast, ZMod.natCast_zmod_val]
        simp_rw [hcond]
        simp
      rw [hsum1, mul_one]
    have hsum_eq : ∑ t ∈ Finset.Icc 1 T, ind e t * ind e' t =
        (((Finset.Icc 1 T).filter (fun t : ℕ => (t : ℤ) ≡ a [ZMOD (M : ℤ)])).card : ℝ) := by
      simp_rw [hrew_f, Finset.sum_boole]
    rw [hE_eq, hsum_eq]
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hT0 : (T : ℝ) ≠ 0 := hTpos.ne'
    have hdiff : (1 / (T : ℝ)) *
        (((Finset.Icc 1 T).filter (fun t : ℕ => (t : ℤ) ≡ a [ZMOD (M : ℤ)])).card : ℝ) - 1 / (M : ℝ) =
        ((((Finset.Icc 1 T).filter (fun t : ℕ => (t : ℤ) ≡ a [ZMOD (M : ℤ)])).card : ℝ) - (T : ℝ) / M) / T := by
      field_simp
    rw [hdiff, abs_div, abs_of_pos hTpos]
    exact div_le_div_of_nonneg_right (card_Icc_modEq_sub_div_le_one hM_pos a) hTpos.le
  · -- Not pairwise coprime -> identically zero!
    have hzero : ∀ t : ℤ, ind e t * ind e' t = 0 := by
      intro t
      rw [hind_mul t]
      rw [ite_eq_right]
      intro hall
      apply hcop
      intro i l hil
      by_contra hnc
      have hgcd : 1 < Nat.gcd (m i) (m l) := by
        have hne1 : Nat.gcd (m i) (m l) ≠ 1 := hnc
        have hpos : 0 < Nat.gcd (m i) (m l) :=
          Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (hm_dvd i) (Pstar_pos x s))
        omega
      set p := (Nat.gcd (m i) (m l)).minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_mi : p ∣ m i := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hp_ml : p ∣ m l := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hp_P : p ∣ Pstar x s := hp_mi.trans (hm_dvd i)
      have hp_Sstar : p ∈ Sstar x s := by
        have : p ∈ (Pstar x s).primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_P, (Pstar_pos x s).ne'⟩
        rwa [Pstar, primeFactors_prod_primes (fun _ h => Sstar_prime h)] at this
      have hp_Li : (p : ℤ) ∣ Lform Q b s (Fin.castLE hj i) t :=
        (Int.ofNat_dvd.mpr hp_mi).trans (hall i)
      have hp_Ll : (p : ℤ) ∣ Lform Q b s (Fin.castLE hj l) t :=
        (Int.ofNat_dvd.mpr hp_ml).trans (hall l)
      have hp_sub : (p : ℤ) ∣ s (Fin.castLE hj i) - s (Fin.castLE hj l) := by
        have hsub := dvd_sub hp_Li hp_Ll
        have hrew : Lform Q b s (Fin.castLE hj i) t - Lform Q b s (Fin.castLE hj l) t =
            s (Fin.castLE hj i) - s (Fin.castLE hj l) := by unfold Lform; ring
        rwa [hrew] at hsub
      exact Sstar_not_dvd_sub hp_Sstar (fun h => hil (Fin.castLE_injective hj h)) hp_sub
    have h1 : ∑ t ∈ Finset.Icc 1 T, ind e t * ind e' t = 0 :=
      Finset.sum_eq_zero fun t _ => hzero t
    have h2 : E_avg (Pstar x s) (fun t => ind e t * ind e' t) = 0 := by
      unfold E_avg; dsimp only
      have hsum0 : ∑ t ∈ Finset.range (Pstar x s), ind e (t : ℤ) * ind e' (t : ℤ) = 0 :=
        Finset.sum_eq_zero fun t _ => hzero (t : ℤ)
      rw [hsum0, mul_zero]
    rw [h1, h2, mul_zero, sub_zero, abs_zero]
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)

/-- Lemma 3.6: `|(1/T) ∑_{t=1}^T F(t)^2 - E_avg P* (F^2)| ≤ D^3 / T` whenever `|c(r)| ≤ 1`. -/
theorem finite_average_sq_error {x k j D T : ℕ} {hj : j ≤ k} {Q : ℕ} {b : ℤ} {s : Fin k → ℤ}
    {c : (Fin j → ℕ) → ℝ}
    (hx : 2 ≤ x) (hk : k ≤ x) (_hD : 1 ≤ D) (hT : 1 ≤ T)
    (hQP : Nat.Coprime Q (Pstar x s))
    (hc : ∀ r ∈ Dtuples (Pstar x s) D j, |c r| ≤ 1) :
    |((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (sieveForm Q b hj s (Pstar x s) D c t) ^ 2) -
      E_avg (Pstar x s) (fun t => (sieveForm Q b hj s (Pstar x s) D c t) ^ 2)| ≤
      (D : ℝ) ^ 3 / T := by
  have hSsp : ∀ p ∈ Sstar x s, p.Prime := fun _ hp => Sstar_prime hp
  have hPsq : Squarefree (Pstar x s) := prod_primes_squarefree hSsp
  have hPpos : 0 < Pstar x s := Pstar_pos x s
  let ind : (Fin j → ℕ) → ℤ → ℝ := fun e t =>
    if ∀ i : Fin j, ((e i : ℕ) : ℤ) ∣ Lform Q b s (Fin.castLE hj i) t then 1 else 0
  let idxSet : Finset (Σ r : Fin j → ℕ, Fin j → ℕ) :=
    (Dtuples (Pstar x s) D j).sigma (fun r => Fintype.piFinset (fun i : Fin j => (r i).divisors))
  let wt : (Σ _ : Fin j → ℕ, Fin j → ℕ) → ℝ := fun ⟨r, e⟩ =>
    (c r / ((∏ i : Fin j, r i).totient : ℝ)) *
      ∏ i : Fin j, ((-1 : ℝ) ^ (e i).primeFactors.card * (e i : ℝ))
  -- Expand `sieveForm` as `∑ α ∈ idxSet, wt α * ind α.2 t`
  have hF_expand : ∀ t : ℤ, sieveForm Q b hj s (Pstar x s) D c t =
      ∑ α ∈ idxSet, wt α * ind α.2 t := by
    intro t
    unfold sieveForm
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm := Finset.mem_filter.mp hr
    have hr_dvd : ∀ i, r i ∣ Pstar x s := fun i =>
      Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hrm.1 i)
    have hr_pos : ∀ i, 0 < r i := fun i => Nat.pos_of_dvd_of_pos (hr_dvd i) hPpos
    have hprod_psi : ∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r i) t =
        (1 / ((∏ i : Fin j, r i).totient : ℝ)) *
          ∑ e ∈ Fintype.piFinset (fun i : Fin j => (r i).divisors),
            (∏ i : Fin j, ((-1 : ℝ) ^ (e i).primeFactors.card * (e i : ℝ))) * ind e t := by
      have h1 : ∀ i : Fin j, psiD Q b s (Fin.castLE hj i) (r i) t =
          (1 / ((r i).totient : ℝ)) *
            ∑ e ∈ (r i).divisors, (-1 : ℝ) ^ e.primeFactors.card * (e : ℝ) *
              (if (e : ℤ) ∣ Lform Q b s (Fin.castLE hj i) t then 1 else 0) :=
        fun i => psiD_expand (hPsq.squarefree_of_dvd (hr_dvd i)) (hr_pos i).ne' t
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const_one]
      have hphi_eq : ∏ i : Fin j, ((r i).totient : ℝ) = ((∏ i : Fin j, r i).totient : ℝ) := by
        rw [totient_prod_pairwise_coprime Finset.univ r (fun i _ l _ h => hrm.2.1 h), Nat.cast_prod]
      rw [hphi_eq]
      congr 1
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      · rw [Finset.prod_mul_distrib]
      · simp only [ind]
        by_cases hall : ∀ i : Fin j, ((e i : ℕ) : ℤ) ∣ Lform Q b s (Fin.castLE hj i) t
        · rw [ite_eq_left hall]
          exact Finset.prod_eq_one fun i _ => ite_eq_left (hall i)
        · rw [ite_eq_right hall]
          push Not at hall
          rcases hall with ⟨i, hi⟩
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [hprod_psi, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [wt]
    ring
  -- Bound `L1 := ∑ α ∈ idxSet, |wt α| ≤ (D : ℝ) * Real.sqrt (D : ℝ)`
  have hL1_le : ∑ α ∈ idxSet, |wt α| ≤ (D : ℝ) * Real.sqrt (D : ℝ) := by
    rw [Finset.sum_sigma]
    have hstep1 : ∀ r ∈ Dtuples (Pstar x s) D j,
        ∑ e ∈ Fintype.piFinset (fun i : Fin j => (r i).divisors), |wt ⟨r, e⟩| ≤
          (2 : ℝ) ^ (∏ i : Fin j, r i).primeFactors.card := by
      intro r hr
      have hrm := Finset.mem_filter.mp hr
      have hr_dvd : ∀ i, r i ∣ Pstar x s := fun i =>
        Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hrm.1 i)
      have hr_pos : ∀ i, 0 < r i := fun i => Nat.pos_of_dvd_of_pos (hr_dvd i) hPpos
      have hcr : |c r| ≤ 1 := hc r hr
      have hphi_eq : ((∏ i : Fin j, r i).totient : ℝ) = ∏ i : Fin j, ((r i).totient : ℝ) := by
        rw [totient_prod_pairwise_coprime Finset.univ r (fun i _ l _ h => hrm.2.1 h), Nat.cast_prod]
      have hprod_sum : ∑ e ∈ Fintype.piFinset (fun i : Fin j => (r i).divisors),
          (∏ i : Fin j, (e i : ℝ)) / ((∏ i : Fin j, r i).totient : ℝ) =
          ∏ p ∈ (∏ i : Fin j, r i).primeFactors, ((1 + (p : ℝ)) / ((p : ℝ) - 1)) := by
        rw [hphi_eq]
        simp_rw [← Finset.prod_div_distrib]
        rw [← Finset.prod_univ_sum (fun i : Fin j => (r i).divisors)
          (fun i e => (e : ℝ) / ((r i).totient : ℝ))]
        have hper_i : ∀ i : Fin j, ∑ e ∈ (r i).divisors, (e : ℝ) / ((r i).totient : ℝ) =
            ∏ p ∈ (r i).primeFactors, ((1 + (p : ℝ)) / ((p : ℝ) - 1)) := by
          intro i
          have hsqi : Squarefree (r i) := hPsq.squarefree_of_dvd (hr_dvd i)
          have hpfp : ∀ p ∈ (r i).primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
          have hri_eq : r i = ∏ p ∈ (r i).primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsqi).symm
          have hphi_i : ((r i).totient : ℝ) = ∏ p ∈ (r i).primeFactors, ((p : ℝ) - 1) := by
            have hm : ((r i).totient : ℝ) = ∏ p ∈ (r i).primeFactors, (p.totient : ℝ) := by
              conv_lhs => rw [hri_eq]
              exact mult_prod_primes (f := fun n : ℕ => (n.totient : ℝ)) hpfp (by simp)
                (fun a b hab => by rw [Nat.totient_mul hab, Nat.cast_mul])
            rw [hm]
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [Nat.totient_prime (hpfp p hp), Nat.cast_sub (hpfp p hp).one_le, Nat.cast_one]
          have hsum_e : ∑ e ∈ (r i).divisors, (e : ℝ) = ∏ p ∈ (r i).primeFactors, (1 + (p : ℝ)) := by
            conv_lhs => rw [hri_eq]
            exact sum_divisors_mult_prod_primes hpfp (by simp) (fun a b _ => Nat.cast_mul a b)
          rw [← Finset.sum_div, hsum_e, hphi_i, ← Finset.prod_div_distrib]
        simp_rw [hper_i]
        -- Combine disjoint primeFactors over `i : Fin j`
        have hpf_union : (∏ i : Fin j, r i).primeFactors =
            Finset.univ.biUnion (fun i : Fin j => (r i).primeFactors) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_biUnion, Finset.mem_univ, true_and]
          have hprod0 : (∏ i : Fin j, r i) ≠ 0 := (Finset.prod_pos fun i _ => hr_pos i).ne'
          constructor
          · rintro ⟨hp, hdvd, _⟩
            obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
            exact ⟨i, hp, hi, (hr_pos i).ne'⟩
          · rintro ⟨i, hp, hi, _⟩
            exact ⟨hp, hi.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)), hprod0⟩
        have hpf_disj : Set.Pairwise (↑(Finset.univ : Finset (Fin j)))
            (fun i l => Disjoint (r i).primeFactors (r l).primeFactors) := by
          intro i _ l _ hil
          rw [Finset.disjoint_left]
          intro p hpi hpl
          have hpr := Nat.prime_of_mem_primeFactors hpi
          exact hpr.ne_one (Nat.dvd_one.mp ((hrm.2.1 hil).gcd_eq_one ▸
            Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpi) (Nat.dvd_of_mem_primeFactors hpl)))
        rw [hpf_union, Finset.prod_biUnion hpf_disj]
      calc ∑ e ∈ Fintype.piFinset (fun i : Fin j => (r i).divisors), |wt ⟨r, e⟩|
        _ ≤ ∑ e ∈ Fintype.piFinset (fun i : Fin j => (r i).divisors),
              (∏ i : Fin j, (e i : ℝ)) / ((∏ i : Fin j, r i).totient : ℝ) := by
            refine Finset.sum_le_sum fun e _ => ?_
            simp only [wt, abs_mul, abs_div, Finset.abs_prod, abs_pow, abs_neg, abs_one, one_pow,
              one_mul, Nat.abs_cast]
            have h1 : |c r| / ((∏ i : Fin j, r i).totient : ℝ) ≤
                1 / ((∏ i : Fin j, r i).totient : ℝ) :=
              div_le_div_of_nonneg_right hcr (Nat.cast_nonneg _)
            calc |c r| / ((∏ i : Fin j, r i).totient : ℝ) * ∏ i : Fin j, (e i : ℝ)
              _ ≤ 1 / ((∏ i : Fin j, r i).totient : ℝ) * ∏ i : Fin j, (e i : ℝ) :=
                  mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
              _ = (∏ i : Fin j, (e i : ℝ)) / ((∏ i : Fin j, r i).totient : ℝ) := by ring
        _ = ∏ p ∈ (∏ i : Fin j, r i).primeFactors, ((1 + (p : ℝ)) / ((p : ℝ) - 1)) := hprod_sum
        _ ≤ ∏ _p ∈ (∏ i : Fin j, r i).primeFactors, (2 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
            · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
              exact div_nonneg (by linarith) (by linarith)
            · have hprod_dvd : (∏ i : Fin j, r i) ∣ Pstar x s :=
                dvd_prod_of_pairwise_coprime Finset.univ r (fun i _ => hr_dvd i) (fun i _ l _ h => hrm.2.1 h)
              have hpS : p ∈ Sstar x s := by
                have := Nat.primeFactors_mono hprod_dvd hPpos.ne' hp
                rwa [Pstar, primeFactors_prod_primes hSsp] at this
              have hp_gt : zParam x < p := (mem_primesIoc.mp (Sstar_subset_S0 hpS)).2.1
              have hp3 : (3 : ℝ) ≤ p := by
                have h26 : 2 ^ 6 ≤ x ^ 6 := Nat.pow_le_pow_left hx 6
                have : 3 ≤ p := by unfold zParam at hp_gt; omega
                exact_mod_cast this
              rw [div_le_iff₀ (by linarith)]
              linarith
        _ = (2 : ℝ) ^ (∏ i : Fin j, r i).primeFactors.card := Finset.prod_const _
    -- Group `Dtuples` by `n = ∏ i, r i`
    calc ∑ r ∈ Dtuples (Pstar x s) D j,
          ∑ e ∈ Fintype.piFinset (fun i : Fin j => (r i).divisors), |wt ⟨r, e⟩|
      _ ≤ ∑ r ∈ Dtuples (Pstar x s) D j, (2 : ℝ) ^ (∏ i : Fin j, r i).primeFactors.card :=
          Finset.sum_le_sum hstep1
      _ = ∑ n ∈ (Finset.Icc 1 D).filter (· ∣ Pstar x s),
            ∑ r ∈ (Dtuples (Pstar x s) D j).filter (fun r => (∏ i : Fin j, r i) = n),
              (2 : ℝ) ^ n.primeFactors.card := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : Fin j → ℕ => ∏ i : Fin j, r i)
            (t := (Finset.Icc 1 D).filter (· ∣ Pstar x s))]
          · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun r hr => ?_
            rw [(Finset.mem_filter.mp hr).2]
          · intro r hr
            have hrm := Finset.mem_filter.mp hr
            have hr_dvd : ∀ i, r i ∣ Pstar x s := fun i =>
              Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hrm.1 i)
            have hprod_dvd : (∏ i : Fin j, r i) ∣ Pstar x s :=
              dvd_prod_of_pairwise_coprime Finset.univ r (fun i _ => hr_dvd i) (fun i _ l _ h => hrm.2.1 h)
            have hprod_pos : 0 < ∏ i : Fin j, r i := Nat.pos_of_dvd_of_pos hprod_dvd hPpos
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprod_pos, hrm.2.2⟩, hprod_dvd⟩
      _ ≤ ∑ _n ∈ (Finset.Icc 1 D).filter (· ∣ Pstar x s), Real.sqrt (D : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnm := Finset.mem_filter.mp hn
          have hnD : n ≤ D := (Finset.mem_Icc.mp hnm.1).2
          have hcard : ((Dtuples (Pstar x s) D j).filter (fun r => (∏ i : Fin j, r i) = n)).card =
              j ^ n.primeFactors.card := by
            set Sfilt := (Dtuples (Pstar x s) D j).filter (fun r => (∏ i : Fin j, r i) = n)
            let e' : ↥Sfilt ≃ (n.primeFactors → Fin j) :=
              (Equiv.subtypeEquivRight (fun _ => Finset.mem_filter)).trans
                (tupleEquivAssign (D := D) (j := j) hPsq hPpos.ne' hnm.2 hnD)
            rw [← Fintype.card_coe, Fintype.card_congr e', Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
          -- Show `((j : ℝ) * 2) ^ ω(n) ≤ Real.sqrt D`
          have h2j_sq : (2 * j) ^ 2 ≤ zParam x := by
            unfold zParam
            have hjk : j ≤ x := hj.trans hk
            have hx2 : 4 ≤ x ^ 4 := by
              have : 2 ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left hx 4
              omega
            have h1 : (2 * j) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
            have h2 : 4 * x ^ 2 ≤ x ^ 6 := by nlinarith
            exact h1.trans h2
          have hzn : (zParam x) ^ n.primeFactors.card ≤ n := by
            have hnsq : Squarefree n := hPsq.squarefree_of_dvd hnm.2
            calc (zParam x) ^ n.primeFactors.card
              _ = ∏ _p ∈ n.primeFactors, zParam x := (Finset.prod_const _).symm
              _ ≤ ∏ p ∈ n.primeFactors, p := by
                  refine Finset.prod_le_prod fun p hp => ?_
                  have hpS : p ∈ Sstar x s := by
                    have := Nat.primeFactors_mono hnm.2 hPpos.ne' hp
                    rwa [Pstar, primeFactors_prod_primes hSsp] at this
                  exact (mem_primesIoc.mp (Sstar_subset_S0 hpS)).2.1.le
              _ = n := Nat.prod_primeFactors_of_squarefree hnsq
          have hsq_le : (((j : ℝ) * 2) ^ n.primeFactors.card) ^ 2 ≤ (D : ℝ) := by
            have hnat : ((2 * j) ^ n.primeFactors.card) ^ 2 ≤ D := by
              calc ((2 * j) ^ n.primeFactors.card) ^ 2
                _ = ((2 * j) ^ 2) ^ n.primeFactors.card := by
                    rw [← pow_mul, mul_comm n.primeFactors.card 2, pow_mul]
                _ ≤ (zParam x) ^ n.primeFactors.card := Nat.pow_le_pow_left h2j_sq _
                _ ≤ n := hzn
                _ ≤ D := hnD
            have hcast : (((j : ℝ) * 2) ^ n.primeFactors.card) ^ 2 =
                ((((2 * j) ^ n.primeFactors.card) ^ 2 : ℕ) : ℝ) := by
              push_cast; ring
            rw [hcast]
            exact_mod_cast hnat
          exact (Real.le_sqrt (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) _)
            (Nat.cast_nonneg _)).mpr hsq_le
      _ ≤ (D : ℝ) * Real.sqrt (D : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have hcard_le : ((Finset.Icc 1 D).filter (· ∣ Pstar x s)).card ≤ D := by
            calc ((Finset.Icc 1 D).filter (· ∣ Pstar x s)).card
              _ ≤ (Finset.Icc 1 D).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = D := by simp
          exact_mod_cast hcard_le
  -- Now expand `F(t)^2` and apply triangle inequality + `indicator_prod_avg_error`!
  have hsq_expand : ∀ t : ℤ, (sieveForm Q b hj s (Pstar x s) D c t) ^ 2 =
      ∑ α ∈ idxSet, ∑ β ∈ idxSet, wt α * wt β * (ind α.2 t * ind β.2 t) := by
    intro t
    rw [hF_expand t, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have hLHS_rew : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (sieveForm Q b hj s (Pstar x s) D c t) ^ 2 -
      E_avg (Pstar x s) (fun t => (sieveForm Q b hj s (Pstar x s) D c t) ^ 2) =
      ∑ α ∈ idxSet, ∑ β ∈ idxSet, wt α * wt β *
        (((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ind α.2 t * ind β.2 t) -
          E_avg (Pstar x s) (fun t => ind α.2 t * ind β.2 t)) := by
    have h1 : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (sieveForm Q b hj s (Pstar x s) D c t) ^ 2 =
        ∑ α ∈ idxSet, ∑ β ∈ idxSet, wt α * wt β *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ind α.2 t * ind β.2 t) := by
      simp_rw [hsq_expand]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.Icc 1 T)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.mul_sum]; ring
    have h2 : E_avg (Pstar x s) (fun t => (sieveForm Q b hj s (Pstar x s) D c t) ^ 2) =
        ∑ α ∈ idxSet, ∑ β ∈ idxSet, wt α * wt β *
          E_avg (Pstar x s) (fun t => ind α.2 t * ind β.2 t) := by
      unfold E_avg
      simp_rw [hsq_expand]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.range (Pstar x s))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => by ring
  rw [hLHS_rew]
  calc |∑ α ∈ idxSet, ∑ β ∈ idxSet, wt α * wt β *
        (((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ind α.2 t * ind β.2 t) -
          E_avg (Pstar x s) (fun t => ind α.2 t * ind β.2 t))|
    _ ≤ ∑ α ∈ idxSet, ∑ β ∈ idxSet, |wt α| * |wt β| * (1 / (T : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β hβ => ?_)
        rw [abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        have hα_dvd : ∀ i, α.2 i ∣ Pstar x s := by
          intro i
          have h1 := Finset.mem_sigma.mp hα
          have h2 := Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp h1.2 i)
          have h3 := Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h1.1).1 i)
          exact h2.trans h3
        have hβ_dvd : ∀ i, β.2 i ∣ Pstar x s := by
          intro i
          have h1 := Finset.mem_sigma.mp hβ
          have h2 := Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp h1.2 i)
          have h3 := Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h1.1).1 i)
          exact h2.trans h3
        exact indicator_prod_avg_error hT hQP α.2 β.2 hα_dvd hβ_dvd
    _ = (∑ α ∈ idxSet, |wt α|) ^ 2 * (1 / (T : ℝ)) := by
        rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => by rw [Finset.sum_mul]
    _ ≤ ((D : ℝ) * Real.sqrt (D : ℝ)) ^ 2 * (1 / (T : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg zero_le_one (Nat.cast_nonneg _))
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hL1_le 2
    _ = (D : ℝ) ^ 3 / T := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
        ring

/- ### Lemma 3.7: Gram Matrix Second-Moment Estimate -/

/-- Exact CRT evaluation of `E_avg P* (∏_i ψ_{i, r_i} * ψ_{i, r'_i})`. -/
lemma E_avg_psiD_prod_pair {x k j D : ℕ} {hj : j ≤ k} {Q : ℕ} {b : ℤ} {s : Fin k → ℤ}
    (hQP : Nat.Coprime Q (Pstar x s))
    {r r' : Fin j → ℕ} (hr : r ∈ Dtuples (Pstar x s) D j) (hr' : r' ∈ Dtuples (Pstar x s) D j) :
    E_avg (Pstar x s) (fun t =>
      (∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r i) t) *
        (∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r' i) t)) =
      if (∏ i : Fin j, r i) = (∏ i : Fin j, r' i) then
        (1 / ((∏ i : Fin j, r i).totient : ℝ)) *
          ∏ p ∈ (∏ i : Fin j, r i).primeFactors,
            (if ∀ i : Fin j, (p ∣ r i ↔ p ∣ r' i) then (1 : ℝ) else -(1 : ℝ) / ((p : ℝ) - 1))
      else 0 := by
  have hSsp : ∀ p ∈ Sstar x s, p.Prime := fun _ hp => Sstar_prime hp
  have hPpos : 0 < Pstar x s := Pstar_pos x s
  have hrm := Finset.mem_filter.mp hr
  have hr'm := Finset.mem_filter.mp hr'
  have hr_dvd : ∀ i, r i ∣ Pstar x s := fun i =>
    Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hrm.1 i)
  have hr'_dvd : ∀ i, r' i ∣ Pstar x s := fun i =>
    Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hr'm.1 i)
  have hr_pos : ∀ i, 0 < r i := fun i => Nat.pos_of_dvd_of_pos (hr_dvd i) hPpos
  have hr'_pos : ∀ i, 0 < r' i := fun i => Nat.pos_of_dvd_of_pos (hr'_dvd i) hPpos
  set n := ∏ i : Fin j, r i
  set n' := ∏ i : Fin j, r' i
  have hn_dvd : n ∣ Pstar x s :=
    dvd_prod_of_pairwise_coprime Finset.univ r (fun i _ => hr_dvd i) (fun i _ l _ h => hrm.2.1 h)
  have hn'_dvd : n' ∣ Pstar x s :=
    dvd_prod_of_pairwise_coprime Finset.univ r' (fun i _ => hr'_dvd i) (fun i _ l _ h => hr'm.2.1 h)
  have hn_pos : 0 < n := Nat.pos_of_dvd_of_pos hn_dvd hPpos
  have hn'_pos : 0 < n' := Nat.pos_of_dvd_of_pos hn'_dvd hPpos
  -- Rewrite the integrand as a product over `p ∈ Sstar x s` of `p`-periodic local functions
  let g : ℕ → ℤ → ℝ := fun p t =>
    (∏ i : Fin j, if p ∣ r i then psiP Q b s (Fin.castLE hj i) p t else 1) *
      (∏ i : Fin j, if p ∣ r' i then psiP Q b s (Fin.castLE hj i) p t else 1)
  have hintegrand : ∀ t : ℤ,
      (∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r i) t) *
        (∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r' i) t) =
      ∏ p ∈ Sstar x s, g p t := by
    intro t
    have hfactor : ∀ (f : Fin j → ℕ), (∀ i, f i ∣ Pstar x s) →
        ∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (f i) t =
          ∏ p ∈ Sstar x s, ∏ i : Fin j, if p ∣ f i then psiP Q b s (Fin.castLE hj i) p t else 1 := by
      intro f hf
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold psiD
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [Nat.mem_primeFactors, Finset.mem_filter]
      have hfi0 : f i ≠ 0 := (Nat.pos_of_dvd_of_pos (hf i) hPpos).ne'
      constructor
      · rintro ⟨hp, hdvd, _⟩
        have hpS : p ∈ Sstar x s := by
          have := Nat.primeFactors_mono (hf i) hPpos.ne' (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hfi0⟩)
          rwa [Pstar, primeFactors_prod_primes hSsp] at this
        exact ⟨hpS, hdvd⟩
      · rintro ⟨hpS, hdvd⟩
        exact ⟨Sstar_prime hpS, hdvd, hfi0⟩
    rw [hfactor r hr_dvd, hfactor r' hr'_dvd, ← Finset.prod_mul_distrib]
  have hg_per : ∀ p ∈ Sstar x s, ∀ t : ℤ, g p (t + p) = g p t := by
    intro p _ t
    simp only [g]
    congr 1 <;> refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp [psiP_periodic]
  have hE_prod : E_avg (Pstar x s) (fun t =>
      (∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r i) t) *
        (∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r' i) t)) =
      ∏ p ∈ Sstar x s, E_avg p (g p) := by
    simp_rw [hintegrand]
    exact E_avg_prod_primes hSsp g hg_per
  rw [hE_prod]
  -- Evaluate `E_avg p (g p)` for each `p ∈ Sstar x s`
  have hlocal : ∀ p ∈ Sstar x s,
      E_avg p (g p) =
        if p ∣ n ∧ p ∣ n' then
          (1 / ((p : ℝ) - 1)) *
            (if ∀ i : Fin j, (p ∣ r i ↔ p ∣ r' i) then 1 else -(1 : ℝ) / ((p : ℝ) - 1))
        else if ¬ p ∣ n ∧ ¬ p ∣ n' then 1 else 0 := by
    intro p hpS
    have hp : p.Prime := Sstar_prime hpS
    have hQp : Nat.Coprime Q p := hQP.coprime_dvd_right (Finset.dvd_prod_of_mem id hpS)
    have huniq_r : ∀ {i l : Fin j}, p ∣ r i → p ∣ r l → i = l := by
      intro i l hi hl; by_contra hne
      exact hp.ne_one (Nat.dvd_one.mp ((hrm.2.1 hne).gcd_eq_one ▸ Nat.dvd_gcd hi hl))
    have huniq_r' : ∀ {i l : Fin j}, p ∣ r' i → p ∣ r' l → i = l := by
      intro i l hi hl; by_contra hne
      exact hp.ne_one (Nat.dvd_one.mp ((hr'm.2.1 hne).gcd_eq_one ▸ Nat.dvd_gcd hi hl))
    have hprod_single : ∀ (f : Fin j → ℕ), (∀ {i l : Fin j}, p ∣ f i → p ∣ f l → i = l) →
        ∀ i : Fin j, p ∣ f i →
          ∀ t : ℤ, (∏ l : Fin j, if p ∣ f l then psiP Q b s (Fin.castLE hj l) p t else 1) =
            psiP Q b s (Fin.castLE hj i) p t := by
      intro f huniq i hi t
      rw [Finset.prod_eq_single i]
      · exact ite_eq_left hi
      · intro l _ hli; exact ite_eq_right fun hl => hli (huniq hl hi)
      · intro h; exact absurd (Finset.mem_univ i) h
    have hprod_none : ∀ (f : Fin j → ℕ), ¬ p ∣ ∏ l : Fin j, f l →
        ∀ t : ℤ, (∏ l : Fin j, if p ∣ f l then psiP Q b s (Fin.castLE hj l) p t else 1) = 1 := by
      intro f hnd t
      refine Finset.prod_eq_one fun l _ => ite_eq_right fun hl => hnd (hl.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ l)))
    by_cases hpn : p ∣ n <;> by_cases hpn' : p ∣ n'
    · rw [ite_eq_left ⟨hpn, hpn'⟩]
      obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpn
      obtain ⟨l, _, hl⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpn'
      have hg_eq : g p = fun t => psiP Q b s (Fin.castLE hj i) p t * psiP Q b s (Fin.castLE hj l) p t :=
        funext fun t => by simp only [g, hprod_single r huniq_r i hi t, hprod_single r' huniq_r' l hl t]
      rw [hg_eq]
      by_cases hil : i = l
      · subst hil
        have hall : ∀ m : Fin j, p ∣ r m ↔ p ∣ r' m := fun m =>
          ⟨fun hm => (huniq_r hm hi) ▸ hl, fun hm => (huniq_r' hm hl) ▸ hi⟩
        rw [ite_eq_left hall, mul_one]
        have hsq : (fun t => psiP Q b s (Fin.castLE hj i) p t * psiP Q b s (Fin.castLE hj i) p t) =
            (fun t => (psiP Q b s (Fin.castLE hj i) p t) ^ 2) := funext fun t => (sq _).symm
        rw [hsq, E_avg_psiP_sq hp hQp]
      · have hnotall : ¬ ∀ m : Fin j, p ∣ r m ↔ p ∣ r' m := fun hall =>
          hil (huniq_r' ((hall i).mp hi) hl)
        rw [ite_eq_right hnotall]
        have hndvd_sub : ¬ (p : ℤ) ∣ s (Fin.castLE hj i) - s (Fin.castLE hj l) :=
          Sstar_not_dvd_sub hpS (fun h => hil (Fin.castLE_injective hj h))
        rw [E_avg_psiP_mul hp hQp hndvd_sub]
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
    · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
      obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpn
      have hg_eq : g p = psiP Q b s (Fin.castLE hj i) p :=
        funext fun t => by simp only [g, hprod_single r huniq_r i hi t, hprod_none r' hpn' t, mul_one]
      rw [hg_eq, E_avg_psiP hp hQp]
    · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
      obtain ⟨l, _, hl⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpn'
      have hg_eq : g p = psiP Q b s (Fin.castLE hj l) p :=
        funext fun t => by simp only [g, hprod_none r hpn t, hprod_single r' huniq_r' l hl t, one_mul]
      rw [hg_eq, E_avg_psiP hp hQp]
    · rw [ite_eq_right (by tauto), ite_eq_left ⟨hpn, hpn'⟩]
      have hg_eq : g p = fun _ => 1 :=
        funext fun t => by simp only [g, hprod_none r hpn t, hprod_none r' hpn' t, mul_one]
      rw [hg_eq]
      unfold E_avg
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_div_mul_cancel (by exact_mod_cast hp.ne_zero)]
  rw [Finset.prod_congr rfl hlocal]
  by_cases hnn' : n = n'
  · rw [ite_eq_left hnn']
    have hpf_sub : n.primeFactors ⊆ Sstar x s := by
      rw [← primeFactors_prod_primes hSsp]
      exact Nat.primeFactors_mono hn_dvd hPpos.ne'
    have hprod_red : ∏ p ∈ Sstar x s,
        (if p ∣ n ∧ p ∣ n' then
          (1 / ((p : ℝ) - 1)) * (if ∀ i : Fin j, p ∣ r i ↔ p ∣ r' i then 1 else -(1 : ℝ) / ((p : ℝ) - 1))
        else if ¬ p ∣ n ∧ ¬ p ∣ n' then 1 else 0) =
        ∏ p ∈ n.primeFactors,
          ((1 / ((p : ℝ) - 1)) * (if ∀ i : Fin j, p ∣ r i ↔ p ∣ r' i then 1 else -(1 : ℝ) / ((p : ℝ) - 1))) := by
      rw [← Finset.prod_subset hpf_sub]
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
        rw [ite_eq_left ⟨hd, hnn' ▸ hd⟩]
      · intro p hpS hpnot
        have hnd : ¬ p ∣ n := fun h => hpnot (Nat.mem_primeFactors.mpr ⟨Sstar_prime hpS, h, hn_pos.ne'⟩)
        rw [ite_eq_right (by tauto), ite_eq_left ⟨hnd, hnn' ▸ hnd⟩]
    rw [hprod_red, Finset.prod_mul_distrib]
    congr 1
    have hnsq : Squarefree n := (prod_primes_squarefree hSsp).squarefree_of_dvd hn_dvd
    have hpfp : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hphi : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
      have hm : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, (p.totient : ℝ) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hnsq]
        exact mult_prod_primes (f := fun m : ℕ => (m.totient : ℝ)) hpfp (by simp)
          (fun a b hab => by rw [Nat.totient_mul hab, Nat.cast_mul])
      rw [hm]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.totient_prime (hpfp p hp), Nat.cast_sub (hpfp p hp).one_le, Nat.cast_one]
    rw [hphi, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => by simp [one_div]
  · rw [ite_eq_right hnn']
    -- Since `n ≠ n'` and both are squarefree divisors of `Pstar`, some `p ∈ Sstar` divides exactly one
    have hnsq : Squarefree n := (prod_primes_squarefree hSsp).squarefree_of_dvd hn_dvd
    have hn'sq : Squarefree n' := (prod_primes_squarefree hSsp).squarefree_of_dvd hn'_dvd
    have hpf_ne : n.primeFactors ≠ n'.primeFactors := fun h => hnn' (by
      rw [← Nat.prod_primeFactors_of_squarefree hnsq, ← Nat.prod_primeFactors_of_squarefree hn'sq, h])
    have hex : ∃ p ∈ Sstar x s, ¬ (p ∣ n ∧ p ∣ n') ∧ ¬ (¬ p ∣ n ∧ ¬ p ∣ n') := by
      by_contra hall
      push Not at hall
      apply hpf_ne
      ext p
      simp only [Nat.mem_primeFactors, ne_eq, hn_pos.ne', hn'_pos.ne', not_false_eq_true, and_true]
      constructor
      · rintro ⟨hp, hpn⟩
        have hpS : p ∈ Sstar x s := by
          have := Nat.primeFactors_mono hn_dvd hPpos.ne' (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn_pos.ne'⟩)
          rwa [Pstar, primeFactors_prod_primes hSsp] at this
        by_contra h
        have hnpn' : ¬ p ∣ n' := fun h' => h ⟨hp, h'⟩
        have := hall p hpS (by tauto)
        tauto
      · rintro ⟨hp, hpn'⟩
        have hpS : p ∈ Sstar x s := by
          have := Nat.primeFactors_mono hn'_dvd hPpos.ne' (Nat.mem_primeFactors.mpr ⟨hp, hpn', hn'_pos.ne'⟩)
          rwa [Pstar, primeFactors_prod_primes hSsp] at this
        by_contra h
        have hnpn : ¬ p ∣ n := fun h' => h ⟨hp, h'⟩
        have := hall p hpS (by tauto)
        tauto
    rcases hex with ⟨p, hpS, h1, h2⟩
    refine Finset.prod_eq_zero hpS ?_
    rw [ite_eq_right h1, ite_eq_right h2]

/-- Elementary bound: for `0 ≤ u ≤ 1`, `exp u - 1 ≤ 3 * u`. -/
lemma exp_sub_one_le_three_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ 3 * u := by
  have h1mv_pos : 0 < 1 - u / 2 := by linarith
  have hneg : 1 - u / 2 ≤ Real.exp (-(u / 2)) := by
    have := Real.add_one_le_exp (-(u / 2)); linarith
  rw [Real.exp_neg] at hneg
  have hmul1 : (1 - u / 2) * Real.exp (u / 2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (u / 2)).le
    rwa [inv_mul_cancel₀ (Real.exp_pos (u / 2)).ne'] at this
  have hexpv : Real.exp (u / 2) ≤ 1 + u := by
    have h1 : (1 - u / 2) * Real.exp (u / 2) ≤ (1 - u / 2) * (1 + u) := by nlinarith
    exact le_of_mul_le_mul_left h1 h1mv_pos
  have hexpu : Real.exp u ≤ (1 + u) ^ 2 := by
    have hu2v : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hu2v, sq]
    exact mul_le_mul hexpv hexpv (Real.exp_pos (u / 2)).le (by linarith)
  nlinarith

/-- Off-diagonal Gram row-sum bound used inside Lemma 3.7 (`gram_estimate`). -/
lemma gram_off_diag_bound {x k j D : ℕ} {hj : j ≤ k} {Q : ℕ} {b : ℤ} {s : Fin k → ℤ}
    (hz3 : 3 ≤ zParam x) (hD : 1 ≤ D)
    (hQP : Nat.Coprime Q (Pstar x s))
    (hsmall : (k : ℝ) * Real.log (D : ℝ) / (zParam x : ℝ) ≤ 1)
    {r : Fin j → ℕ} (hr : r ∈ Dtuples (Pstar x s) D j) :
    ∑ r' ∈ (Dtuples (Pstar x s) D j).erase r,
      |E_avg (Pstar x s) (fun t =>
        (∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r i) t) *
          (∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r' i) t))| ≤
      (3 * ((k : ℝ) * Real.log (D : ℝ) / (zParam x : ℝ))) / ((∏ i : Fin j, r i).totient : ℝ) := by
  have hSsp : ∀ p ∈ Sstar x s, p.Prime := fun _ hp => Sstar_prime hp
  have hPsq : Squarefree (Pstar x s) := prod_primes_squarefree hSsp
  have hPpos : 0 < Pstar x s := Pstar_pos x s
  set Dt := Dtuples (Pstar x s) D j
  let G : (Fin j → ℕ) → (Fin j → ℕ) → ℝ := fun a a' =>
    E_avg (Pstar x s) (fun t =>
      (∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (a i) t) *
        (∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (a' i) t))
  have hG_diag : G r r = 1 / ((∏ i : Fin j, r i).totient : ℝ) := by
    simp only [G]
    rw [E_avg_psiD_prod_pair hQP hr hr, ite_eq_left rfl]
    have : ∏ p ∈ (∏ i : Fin j, r i).primeFactors,
        (if ∀ i : Fin j, p ∣ r i ↔ p ∣ r i then (1 : ℝ) else -(1 : ℝ) / ((p : ℝ) - 1)) = 1 :=
      Finset.prod_eq_one fun _ _ => by simp
    rw [this, mul_one]
  change ∑ r' ∈ Dt.erase r, |G r r'| ≤ _
  set n := ∏ i : Fin j, r i
  have hrm := Finset.mem_filter.mp hr
  have hr_dvd : ∀ i, r i ∣ Pstar x s := fun i =>
    Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hrm.1 i)
  have hn_dvd : n ∣ Pstar x s :=
    dvd_prod_of_pairwise_coprime Finset.univ r (fun i _ => hr_dvd i) (fun i _ l _ h => hrm.2.1 h)
  have hnD : n ≤ D := hrm.2.2
  have hn_pos : 0 < n := Nat.pos_of_dvd_of_pos hn_dvd hPpos
  have hnsq : Squarefree n := hPsq.squarefree_of_dvd hn_dvd
  have hsum_filt : ∑ r' ∈ Dt.erase r, |G r r'| =
      (∑ r' ∈ Dt.filter (fun r' => (∏ i : Fin j, r' i) = n), |G r r'|) - 1 / (n.totient : ℝ) := by
    have h1 : ∑ r' ∈ Dt.erase r, |G r r'| =
        ∑ r' ∈ (Dt.erase r).filter (fun r' => (∏ i : Fin j, r' i) = n), |G r r'| := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r' hr' => ?_
      have hr'Dt : r' ∈ Dt := Finset.mem_of_mem_erase hr'
      split_ifs with hEq
      · rfl
      · simp only [G]; rw [E_avg_psiD_prod_pair hQP hr hr'Dt, ite_eq_right (Ne.symm hEq), abs_zero]
    rw [h1]
    have hrmem : r ∈ Dt.filter (fun r' => (∏ i : Fin j, r' i) = n) :=
      Finset.mem_filter.mpr ⟨hr, rfl⟩
    have herase_eq : (Dt.erase r).filter (fun r' => (∏ i : Fin j, r' i) = n) =
        (Dt.filter (fun r' => (∏ i : Fin j, r' i) = n)).erase r := by
      ext r'; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [herase_eq]
    have hsplit := Finset.add_sum_erase (Dt.filter (fun r' => (∏ i : Fin j, r' i) = n))
      (fun r' => |G r r'|) hrmem
    have hrr : |G r r| = 1 / (n.totient : ℝ) := by
      rw [hG_diag, abs_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))]
    linarith
  rw [hsum_filt]
  set Sfilt := Dt.filter (fun r' => (∏ i : Fin j, r' i) = n)
  let e := tupleEquivAssign (D := D) (j := j) hPsq hPpos.ne' hn_dvd hnD
  let e' : ↥Sfilt ≃ (n.primeFactors → Fin j) :=
    (Equiv.subtypeEquivRight (fun _ => Finset.mem_filter)).trans e
  let fr : n.primeFactors → Fin j := e ⟨r, hr, rfl⟩
  have hsum_assign : ∑ r' ∈ Sfilt, |G r r'| =
      (1 / (n.totient : ℝ)) * ∏ p : n.primeFactors,
        (∑ a : Fin j, if a = fr p then (1 : ℝ) else 1 / ((p.1 : ℝ) - 1)) := by
    rw [← Finset.sum_coe_sort Sfilt, Fintype.sum_equiv e'
      (fun r' : ↥Sfilt => |G r r'.1|)
      (fun f => (1 / (n.totient : ℝ)) * ∏ p : n.primeFactors,
        (if f p = fr p then (1 : ℝ) else 1 / ((p.1 : ℝ) - 1)))]
    · rw [← Finset.mul_sum, ← Fintype.prod_sum
        (fun (p : n.primeFactors) (a : Fin j) => if a = fr p then (1 : ℝ) else 1 / ((p.1 : ℝ) - 1))]
    · intro r'
      have hr'm := Finset.mem_filter.mp r'.2
      simp only [G]
      rw [E_avg_psiD_prod_pair hQP hr hr'm.1, ite_eq_left hr'm.2.symm, abs_mul,
          abs_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)), Finset.abs_prod]
      congr 1
      rw [← Finset.prod_coe_sort n.primeFactors]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp_prime.two_le
      have hiff : (∀ i : Fin j, p.1 ∣ r i ↔ p.1 ∣ r'.1 i) ↔ e' r' p = fr p := by
        have h1 : ∀ i : Fin j, p.1 ∣ r i ↔ fr p = i := fun i =>
          tupleEquivAssign_dvd_iff hPsq hPpos.ne' hn_dvd hnD ⟨r, hr, rfl⟩ p i
        have h2 : ∀ i : Fin j, p.1 ∣ r'.1 i ↔ e' r' p = i := fun i =>
          tupleEquivAssign_dvd_iff hPsq hPpos.ne' hn_dvd hnD ⟨r'.1, hr'm⟩ p i
        simp_rw [h1, h2]
        constructor
        · intro h; exact (h (fr p)).mp rfl
        · intro h i; rw [h]
      by_cases heq : e' r' p = fr p
      · rw [ite_eq_left (hiff.mpr heq), ite_eq_left heq, abs_one]
      · rw [ite_eq_right (fun h => heq (hiff.mp h)), ite_eq_right heq, neg_div, abs_neg,
            abs_of_pos (div_pos one_pos (by linarith))]
  rw [hsum_assign]
  have hz_pos : (0 : ℝ) < (zParam x : ℝ) := by exact_mod_cast (by omega : 0 < zParam x)
  have hprod_le : ∏ p : n.primeFactors,
      (∑ a : Fin j, if a = fr p then (1 : ℝ) else 1 / ((p.1 : ℝ) - 1)) ≤
      Real.exp ((k : ℝ) * Real.log (D : ℝ) / (zParam x : ℝ)) := by
    have hfactor_le : ∀ p : n.primeFactors,
        (∑ a : Fin j, if a = fr p then (1 : ℝ) else 1 / ((p.1 : ℝ) - 1)) ≤
          Real.exp ((k : ℝ) / (zParam x : ℝ)) := by
      intro p
      have hp_Sstar : p.1 ∈ Sstar x s := by
        have := Nat.primeFactors_mono hn_dvd hPpos.ne' p.2
        rwa [Pstar, primeFactors_prod_primes hSsp] at this
      have hp_gt : zParam x < p.1 := (mem_primesIoc.mp (Sstar_subset_S0 hp_Sstar)).2.1
      have hp1_ge : (zParam x : ℝ) ≤ (p.1 : ℝ) - 1 := by
        have : zParam x + 1 ≤ p.1 := hp_gt
        have : (zParam x : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast this
        linarith
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fr p)), ite_eq_left rfl]
      have herase_sum : ∑ a ∈ Finset.univ.erase (fr p),
          (if a = fr p then (1 : ℝ) else 1 / ((p.1 : ℝ) - 1)) =
          ((Finset.univ.erase (fr p)).card : ℝ) * (1 / ((p.1 : ℝ) - 1)) := by
        rw [Finset.sum_congr rfl fun a ha => ite_eq_right (Finset.ne_of_mem_erase ha)]
        simp
      rw [herase_sum]
      have hcard_le : ((Finset.univ.erase (fr p)).card : ℝ) ≤ (k : ℝ) := by
        have h1 : (Finset.univ.erase (fr p)).card ≤ Fintype.card (Fin j) :=
          Finset.card_le_card (Finset.erase_subset _ _)
        rw [Fintype.card_fin] at h1
        exact_mod_cast h1.trans hj
      have hterm_le : ((Finset.univ.erase (fr p)).card : ℝ) * (1 / ((p.1 : ℝ) - 1)) ≤
          (k : ℝ) / (zParam x : ℝ) := by
        calc ((Finset.univ.erase (fr p)).card : ℝ) * (1 / ((p.1 : ℝ) - 1))
          _ ≤ (k : ℝ) * (1 / (zParam x : ℝ)) :=
              mul_le_mul hcard_le (one_div_le_one_div_of_le hz_pos hp1_ge)
                (div_nonneg zero_le_one (by linarith)) (Nat.cast_nonneg _)
          _ = (k : ℝ) / (zParam x : ℝ) := by ring
      calc 1 + ((Finset.univ.erase (fr p)).card : ℝ) * (1 / ((p.1 : ℝ) - 1))
        _ ≤ (k : ℝ) / (zParam x : ℝ) + 1 := by linarith
        _ ≤ Real.exp ((k : ℝ) / (zParam x : ℝ)) := Real.add_one_le_exp _
    have hfactor_nn : ∀ p : n.primeFactors,
        0 ≤ ∑ a : Fin j, if a = fr p then (1 : ℝ) else 1 / ((p.1 : ℝ) - 1) := by
      intro p
      refine Finset.sum_nonneg fun a _ => ?_
      split_ifs
      · exact zero_le_one
      · have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors p.2).two_le
        exact div_nonneg zero_le_one (by linarith)
    have hprod1 : ∏ p : n.primeFactors,
        (∑ a : Fin j, if a = fr p then (1 : ℝ) else 1 / ((p.1 : ℝ) - 1)) ≤
        Real.exp ((n.primeFactors.card : ℝ) * ((k : ℝ) / (zParam x : ℝ))) := by
      calc ∏ p : n.primeFactors, (∑ a : Fin j, if a = fr p then (1 : ℝ) else 1 / ((p.1 : ℝ) - 1))
        _ ≤ ∏ _p : n.primeFactors, Real.exp ((k : ℝ) / (zParam x : ℝ)) :=
            Finset.prod_le_prod₀ (fun p _ => hfactor_nn p) (fun p _ => hfactor_le p)
        _ = (Real.exp ((k : ℝ) / (zParam x : ℝ))) ^ n.primeFactors.card := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        _ = Real.exp ((n.primeFactors.card : ℝ) * ((k : ℝ) / (zParam x : ℝ))) := by
            rw [← Real.exp_nat_mul]
    have homega_le : (n.primeFactors.card : ℝ) ≤ Real.log (D : ℝ) := by
      have hzpow : (zParam x) ^ n.primeFactors.card ≤ n := by
        calc (zParam x) ^ n.primeFactors.card
          _ = ∏ _p ∈ n.primeFactors, zParam x := by rw [Finset.prod_const]
          _ ≤ ∏ p ∈ n.primeFactors, p := by
              refine Finset.prod_le_prod fun p hp => ?_
              have hpS : p ∈ Sstar x s := by
                have := Nat.primeFactors_mono hn_dvd hPpos.ne' hp
                rwa [Pstar, primeFactors_prod_primes hSsp] at this
              exact (mem_primesIoc.mp (Sstar_subset_S0 hpS)).2.1.le
          _ = n := Nat.prod_primeFactors_of_squarefree hnsq
      have hzpow_D : ((zParam x : ℝ) ^ n.primeFactors.card) ≤ (D : ℝ) := by
        exact_mod_cast hzpow.trans hnD
      have hlog_le : Real.log ((zParam x : ℝ) ^ n.primeFactors.card) ≤ Real.log (D : ℝ) :=
        Real.log_le_log (pow_pos hz_pos _) hzpow_D
      rw [Real.log_pow] at hlog_le
      have hlogz1 : 1 ≤ Real.log (zParam x : ℝ) := by
        have : Real.log 3 ≤ Real.log (zParam x : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hz3)
        linarith [one_le_log_three]
      calc (n.primeFactors.card : ℝ)
        _ = (n.primeFactors.card : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n.primeFactors.card : ℝ) * Real.log (zParam x : ℝ) :=
            mul_le_mul_of_nonneg_left hlogz1 (Nat.cast_nonneg _)
        _ ≤ Real.log (D : ℝ) := hlog_le
    refine hprod1.trans (Real.exp_le_exp.mpr ?_)
    have hk_nn : 0 ≤ (k : ℝ) / (zParam x : ℝ) := div_nonneg (Nat.cast_nonneg _) hz_pos.le
    have : (n.primeFactors.card : ℝ) * ((k : ℝ) / (zParam x : ℝ)) ≤
        Real.log (D : ℝ) * ((k : ℝ) / (zParam x : ℝ)) :=
      mul_le_mul_of_nonneg_right homega_le hk_nn
    linarith [show Real.log (D : ℝ) * ((k : ℝ) / (zParam x : ℝ)) =
      (k : ℝ) * Real.log (D : ℝ) / (zParam x : ℝ) by ring]
  set u := (k : ℝ) * Real.log (D : ℝ) / (zParam x : ℝ)
  have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast hD))) hz_pos.le
  have hexp_sub : Real.exp u - 1 ≤ 3 * u := exp_sub_one_le_three_mul hu_nn hsmall
  have hphi_nn : 0 ≤ 1 / (n.totient : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  calc (1 / (n.totient : ℝ)) *
        (∏ p : n.primeFactors, ∑ a : Fin j, if a = fr p then (1 : ℝ) else 1 / ((p.1 : ℝ) - 1)) -
        1 / (n.totient : ℝ)
    _ = (1 / (n.totient : ℝ)) *
        ((∏ p : n.primeFactors, ∑ a : Fin j, if a = fr p then (1 : ℝ) else 1 / ((p.1 : ℝ) - 1)) - 1) := by ring
    _ ≤ (1 / (n.totient : ℝ)) * (Real.exp u - 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hprod_le]) hphi_nn
    _ ≤ (1 / (n.totient : ℝ)) * (3 * u) :=
        mul_le_mul_of_nonneg_left hexp_sub hphi_nn
    _ = (3 * u) / (n.totient : ℝ) := by ring

/-- Lemma 3.7 (Gram estimate): `|E_avg P* (F^2) - I(c)| ≤ 3 * (k * log D / z) * I(c)`. -/
theorem gram_estimate {x k j D : ℕ} {hj : j ≤ k} {Q : ℕ} {b : ℤ} {s : Fin k → ℤ}
    {c : (Fin j → ℕ) → ℝ}
    (hz3 : 3 ≤ zParam x) (hD : 1 ≤ D)
    (hQP : Nat.Coprime Q (Pstar x s))
    (hsmall : (k : ℝ) * Real.log (D : ℝ) / (zParam x : ℝ) ≤ 1) :
    |E_avg (Pstar x s) (fun t => (sieveForm Q b hj s (Pstar x s) D c t) ^ 2) -
      diagForm (Pstar x s) D j c| ≤
      3 * ((k : ℝ) * Real.log (D : ℝ) / (zParam x : ℝ)) * diagForm (Pstar x s) D j c := by
  set Dt := Dtuples (Pstar x s) D j
  let G : (Fin j → ℕ) → (Fin j → ℕ) → ℝ := fun r r' =>
    E_avg (Pstar x s) (fun t =>
      (∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r i) t) *
        (∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r' i) t))
  have hE_expand : E_avg (Pstar x s) (fun t => (sieveForm Q b hj s (Pstar x s) D c t) ^ 2) =
      ∑ r ∈ Dt, ∑ r' ∈ Dt, c r * c r' * G r r' := by
    unfold E_avg sieveForm
    have h1 : ∀ t : ℤ, (∑ r ∈ Dt, c r * ∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r i) t) ^ 2 =
        ∑ r ∈ Dt, ∑ r' ∈ Dt, c r * c r' *
          ((∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r i) t) *
            (∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r' i) t)) := by
      intro t; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring
    have hsum_t : ∑ t ∈ Finset.range (Pstar x s),
        (∑ r ∈ Dt, c r * ∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r i) (t : ℤ)) ^ 2 =
        ∑ t ∈ Finset.range (Pstar x s), ∑ r ∈ Dt, ∑ r' ∈ Dt, c r * c r' *
          ((∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r i) (t : ℤ)) *
            (∏ i : Fin j, psiD Q b s (Fin.castLE hj i) (r' i) (t : ℤ))) :=
      Finset.sum_congr rfl fun t _ => h1 (t : ℤ)
    dsimp only
    rw [hsum_t]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range (Pstar x s))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    simp only [G, E_avg]
    rw [← Finset.mul_sum]
    ring
  have hG_diag : ∀ r ∈ Dt, G r r = 1 / ((∏ i : Fin j, r i).totient : ℝ) := by
    intro r hr
    simp only [G]
    rw [E_avg_psiD_prod_pair hQP hr hr, ite_eq_left rfl]
    have : ∏ p ∈ (∏ i : Fin j, r i).primeFactors,
        (if ∀ i : Fin j, p ∣ r i ↔ p ∣ r i then (1 : ℝ) else -(1 : ℝ) / ((p : ℝ) - 1)) = 1 :=
      Finset.prod_eq_one fun _ _ => by simp
    rw [this, mul_one]
  have hG_symm : ∀ r r', G r r' = G r' r := by
    intro r r'; simp only [G]; congr 1; ext t; ring
  have hdiff_eq : E_avg (Pstar x s) (fun t => (sieveForm Q b hj s (Pstar x s) D c t) ^ 2) -
      diagForm (Pstar x s) D j c =
      ∑ r ∈ Dt, ∑ r' ∈ Dt.erase r, c r * c r' * G r r' := by
    rw [hE_expand, diagForm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← Finset.add_sum_erase _ _ hr, hG_diag r hr]
    ring
  have hoff_bound : ∀ r ∈ Dt,
      ∑ r' ∈ Dt.erase r, |G r r'| ≤
        (3 * ((k : ℝ) * Real.log (D : ℝ) / (zParam x : ℝ))) / ((∏ i : Fin j, r i).totient : ℝ) :=
    fun _ hr => gram_off_diag_bound hz3 hD hQP hsmall hr
  -- Combine with `|c r * c r'| ≤ (c r^2 + c r'^2) / 2` and symmetry
  rw [hdiff_eq]
  have htri : |∑ r ∈ Dt, ∑ r' ∈ Dt.erase r, c r * c r' * G r r'| ≤
      ∑ r ∈ Dt, ∑ r' ∈ Dt.erase r, ((c r) ^ 2 + (c r') ^ 2) / 2 * |G r r'| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' _ => ?_)
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hsq : 0 ≤ (|c r| - |c r'|) ^ 2 := sq_nonneg _
    have hmul : |c r| * |c r'| ≤ (|c r| ^ 2 + |c r'| ^ 2) / 2 := by
      have hexp : (|c r| - |c r'|) ^ 2 = |c r| ^ 2 - 2 * (|c r| * |c r'|) + |c r'| ^ 2 := by ring
      linarith
    rwa [sq_abs, sq_abs] at hmul
  have hsymm_split : ∑ r ∈ Dt, ∑ r' ∈ Dt.erase r, ((c r) ^ 2 + (c r') ^ 2) / 2 * |G r r'| =
      ∑ r ∈ Dt, (c r) ^ 2 * ∑ r' ∈ Dt.erase r, |G r r'| := by
    have hadd : ∑ r ∈ Dt, ∑ r' ∈ Dt.erase r, ((c r) ^ 2 + (c r') ^ 2) / 2 * |G r r'| =
        (1 / 2 : ℝ) * (∑ r ∈ Dt, ∑ r' ∈ Dt.erase r, (c r) ^ 2 * |G r r'|) +
        (1 / 2 : ℝ) * (∑ r ∈ Dt, ∑ r' ∈ Dt.erase r, (c r') ^ 2 * |G r r'|) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r' _ => by ring
    have hswap : ∑ r ∈ Dt, ∑ r' ∈ Dt.erase r, (c r') ^ 2 * |G r r'| =
        ∑ r ∈ Dt, ∑ r' ∈ Dt.erase r, (c r) ^ 2 * |G r r'| := by
      have h1 : ∀ f : (Fin j → ℕ) → (Fin j → ℕ) → ℝ,
          ∑ r ∈ Dt, ∑ r' ∈ Dt.erase r, f r r' =
          ∑ r ∈ Dt, ∑ r' ∈ Dt, if r' ≠ r then f r r' else 0 := by
        intro f
        refine Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_filter, Finset.filter_ne']
      rw [h1, h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
      by_cases h : r = r'
      · simp [h]
      · rw [ite_eq_left h, ite_eq_left (Ne.symm h), hG_symm r' r]
    rw [hadd, hswap]
    have : (1 / 2 : ℝ) * (∑ r ∈ Dt, ∑ r' ∈ Dt.erase r, (c r) ^ 2 * |G r r'|) +
        (1 / 2 : ℝ) * (∑ r ∈ Dt, ∑ r' ∈ Dt.erase r, (c r) ^ 2 * |G r r'|) =
        ∑ r ∈ Dt, ∑ r' ∈ Dt.erase r, (c r) ^ 2 * |G r r'| := by ring
    rw [this]
    refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  calc |∑ r ∈ Dt, ∑ r' ∈ Dt.erase r, c r * c r' * G r r'|
    _ ≤ ∑ r ∈ Dt, (c r) ^ 2 * ∑ r' ∈ Dt.erase r, |G r r'| := hsymm_split ▸ htri
    _ ≤ ∑ r ∈ Dt, (c r) ^ 2 * ((3 * ((k : ℝ) * Real.log (D : ℝ) / (zParam x : ℝ))) /
          ((∏ i : Fin j, r i).totient : ℝ)) :=
        Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hoff_bound r hr) (sq_nonneg _)
    _ = 3 * ((k : ℝ) * Real.log (D : ℝ) / (zParam x : ℝ)) * diagForm (Pstar x s) D j c := by
        unfold diagForm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring

end Sec4


section Sec5

open Filter Topology
open scoped BigOperators Classical

/- ## Section 5: Lemmas 3.8, 3.9, and Lemma 3.1 (Large Shift Lemma) -/

/-- Effective constant `η > 0` for the upper bound `k ≤ η * x`. -/
noncomputable def ηConst : ℝ := min (1 / 2) (1 / (10 * C1Const))

lemma ηConst_pos : 0 < ηConst := by
  unfold ηConst
  exact lt_min (by norm_num) (div_pos one_pos (mul_pos (by norm_num) C1Const_pos))

lemma ηConst_le_half : ηConst ≤ 1 / 2 := min_le_left _ _

lemma ηConst_le_inv_ten_C1 : ηConst ≤ 1 / (10 * C1Const) := min_le_right _ _

/-- Telescoping bound: `∑_{n ∈ Ioc a b} 1 / n^2 ≤ 1 / a` for `1 ≤ a ≤ b`. -/
lemma sum_Ioc_inv_sq_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  have htele : ∀ d : ℕ,
      ∑ n ∈ Finset.Ioc a (a + d), ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
      1 / (a : ℝ) - 1 / ((a + d : ℕ) : ℝ) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hsub : Finset.Ioc a (a + (d + 1)) = insert (a + d + 1) (Finset.Ioc a (a + d)) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnotmem : a + d + 1 ∉ Finset.Ioc a (a + d) := by simp
      rw [hsub, Finset.sum_insert hnotmem, ih]
      have hpred : a + d + 1 - 1 = a + d := by omega
      rw [hpred]
      have hcast : ((a + (d + 1) : ℕ) : ℝ) = ((a + d + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hle : ∑ n ∈ Finset.Ioc a (a + d), (1 : ℝ) / (n : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Ioc a (a + d), ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_gt : a < n := (Finset.mem_Ioc.mp hn).1
    have hn2 : 2 ≤ n := by omega
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiff : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) =
        1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
      have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hsub1]
      field_simp [hn_pos.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]
      ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (mul_pos hn1_pos hn_pos) ?_
    have hle1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    rw [sq]
    exact mul_le_mul_of_nonneg_right hle1 hn_pos.le
  calc ∑ n ∈ Finset.Ioc a (a + d), (1 : ℝ) / (n : ℝ) ^ 2
    _ ≤ ∑ n ∈ Finset.Ioc a (a + d), ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := hle
    _ = 1 / (a : ℝ) - 1 / ((a + d : ℕ) : ℝ) := htele d
    _ ≤ 1 / (a : ℝ) := by
        have : (0 : ℝ) ≤ 1 / ((a + d : ℕ) : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
        linarith

/-- Sum of `1 / p^2` over `S*(x, s)` is at most `1 / z(x)`. -/
lemma sum_Sstar_inv_sq_le {x k : ℕ} {s : Fin k → ℤ}
    (hz3 : 3 ≤ zParam x) (hzy : zParam x ≤ yParam x) :
    ∑ p ∈ Sstar x s, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (zParam x : ℝ) := by
  have hsub : Sstar x s ⊆ Finset.Ioc (zParam x) (yParam x) := by
    intro p hp
    have h := mem_primesIoc.mp (Sstar_subset_S0 hp)
    exact Finset.mem_Ioc.mpr h.2
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    div_nonneg zero_le_one (sq_nonneg _)).trans (sum_Ioc_inv_sq_le (by omega) hzy)

/-- Tilt-power bound: for `m ≤ k ≤ η * x`, `D^{-2β} * A_{2β}^m ≤ A^m * exp(-u)`. -/
lemma rpow_D_mul_Agamma_pow_le {x k m : ℕ} {s : Fin k → ℤ}
    (hmk : m ≤ k) (hk_eta : (k : ℝ) ≤ ηConst * (x : ℝ))
    (hz3 : 3 ≤ zParam x) (hy4 : 4 ≤ yParam x) (hD1 : 1 ≤ DParam x)
    (hlogD_lo : (x : ℝ) / 5 ≤ Real.log (DParam x : ℝ))
    (hsum_hi : ∑ p ∈ S0 x, (1 : ℝ) / p ≤ 6 * Real.log (x : ℝ))
    (hBlo : bLo ≤ Bstar x s) (hAval1 : 1 ≤ Aval x s) :
    (DParam x : ℝ) ^ (-(2 * βParam x)) * (Agamma x s (2 * βParam x)) ^ m ≤
      (Aval x s) ^ m * Real.exp (-uParam x) := by
  have hDpos : (0 : ℝ) < (DParam x : ℝ) := by exact_mod_cast (by omega : 0 < DParam x)
  have hlogy_pos : 0 < Real.log (yParam x : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < yParam x))
  have hβ_pos : 0 < βParam x := inv_pos.mpr hlogy_pos
  have hAg : Agamma x s (2 * βParam x) ≤ Aval x s + C1Const * (2 * βParam x) :=
    Agamma_le_Aval_add hz3 hy4 hsum_hi hBlo (by linarith) le_rfl
  have hAg_nn : 0 ≤ Agamma x s (2 * βParam x) := by
    unfold Agamma
    refine Finset.sum_nonneg fun d _ =>
      div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _)
  have hAval_pos : 0 < Aval x s := by linarith
  have hAg_exp : Agamma x s (2 * βParam x) ≤ Aval x s * Real.exp (2 * C1Const * βParam x) := by
    have h1 : 1 + 2 * C1Const * βParam x / Aval x s ≤ 1 + 2 * C1Const * βParam x := by
      have hdiv : 2 * C1Const * βParam x / Aval x s ≤ 2 * C1Const * βParam x :=
        div_le_self (mul_nonneg (mul_nonneg (by norm_num) C1Const_pos.le) hβ_pos.le) hAval1
      linarith
    have h2 : 1 + 2 * C1Const * βParam x ≤ Real.exp (2 * C1Const * βParam x) := by
      have := Real.add_one_le_exp (2 * C1Const * βParam x); linarith
    have h3 : Aval x s + C1Const * (2 * βParam x) =
        Aval x s * (1 + 2 * C1Const * βParam x / Aval x s) := by
      field_simp [hAval_pos.ne']
    calc Agamma x s (2 * βParam x)
      _ ≤ Aval x s + C1Const * (2 * βParam x) := hAg
      _ = Aval x s * (1 + 2 * C1Const * βParam x / Aval x s) := h3
      _ ≤ Aval x s * Real.exp (2 * C1Const * βParam x) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hAval_pos.le
  have hpow : (Agamma x s (2 * βParam x)) ^ m ≤
      (Aval x s) ^ m * Real.exp ((m : ℝ) * (2 * C1Const * βParam x)) := by
    calc (Agamma x s (2 * βParam x)) ^ m
      _ ≤ (Aval x s * Real.exp (2 * C1Const * βParam x)) ^ m :=
          pow_le_pow_left₀ hAg_nn hAg_exp m
      _ = (Aval x s) ^ m * (Real.exp (2 * C1Const * βParam x)) ^ m := mul_pow _ _ _
      _ = (Aval x s) ^ m * Real.exp ((m : ℝ) * (2 * C1Const * βParam x)) := by
          rw [← Real.exp_nat_mul]
  have hD_eq : (DParam x : ℝ) ^ (-(2 * βParam x)) = Real.exp (-(2 * uParam x)) := by
    rw [Real.rpow_def_of_pos hDpos]
    unfold uParam
    congr 1; ring
  have hm_bound : (m : ℝ) * (2 * C1Const * βParam x) ≤ uParam x := by
    have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
    have h2C1 : 2 * C1Const * (k : ℝ) ≤ (x : ℝ) / 5 := by
      have h1 : 2 * C1Const * (k : ℝ) ≤ 2 * C1Const * (ηConst * (x : ℝ)) :=
        mul_le_mul_of_nonneg_left hk_eta (mul_nonneg (by norm_num) C1Const_pos.le)
      have h2 : 2 * C1Const * (ηConst * (x : ℝ)) ≤ 2 * C1Const * ((1 / (10 * C1Const)) * (x : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ηConst_le_inv_ten_C1 (Nat.cast_nonneg _))
          (mul_nonneg (by norm_num) C1Const_pos.le)
      have h3 : 2 * C1Const * ((1 / (10 * C1Const)) * (x : ℝ)) = (x : ℝ) / 5 := by
        field_simp [C1Const_pos.ne']
        ring
      linarith
    have hm2C1 : 2 * C1Const * (m : ℝ) ≤ Real.log (DParam x : ℝ) := by
      have h1 : 2 * C1Const * (m : ℝ) ≤ 2 * C1Const * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hm_le_k (mul_nonneg (by norm_num) C1Const_pos.le)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hm2C1 hβ_pos.le
    unfold uParam
    linarith [show (m : ℝ) * (2 * C1Const * βParam x) = 2 * C1Const * (m : ℝ) * βParam x by ring,
              show Real.log (DParam x : ℝ) * βParam x = βParam x * Real.log (DParam x : ℝ) by ring]
  rw [hD_eq]
  calc Real.exp (-(2 * uParam x)) * (Agamma x s (2 * βParam x)) ^ m
    _ ≤ Real.exp (-(2 * uParam x)) * ((Aval x s) ^ m * Real.exp ((m : ℝ) * (2 * C1Const * βParam x))) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = (Aval x s) ^ m * Real.exp (-(2 * uParam x) + (m : ℝ) * (2 * C1Const * βParam x)) := by
        rw [← mul_assoc, mul_comm (Real.exp (-(2 * uParam x))) ((Aval x s) ^ m), mul_assoc, ← Real.exp_add]
    _ ≤ (Aval x s) ^ m * Real.exp (-uParam x) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg hAval_pos.le _)

/-- Number of prime factors of a divisor `v ∣ P*(x, s)` with `v ≤ D` is at most `log D`. -/
lemma primeFactors_card_le_log {x k v D : ℕ} {s : Fin k → ℤ}
    (hz3 : 3 ≤ zParam x) (hv_dvd : v ∣ Pstar x s) (hvD : v ≤ D) :
    (v.primeFactors.card : ℝ) ≤ Real.log (D : ℝ) := by
  have hSsp : ∀ p ∈ Sstar x s, p.Prime := fun _ hp => Sstar_prime hp
  have hPpos : 0 < Pstar x s := Pstar_pos x s
  have hvsq : Squarefree v := (prod_primes_squarefree hSsp).squarefree_of_dvd hv_dvd
  have hz_pos : (0 : ℝ) < (zParam x : ℝ) := by exact_mod_cast (by omega : 0 < zParam x)
  have hzpow : (zParam x) ^ v.primeFactors.card ≤ v := by
    calc (zParam x) ^ v.primeFactors.card
      _ = ∏ _p ∈ v.primeFactors, zParam x := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ v.primeFactors, p := by
          refine Finset.prod_le_prod fun p hp => ?_
          have hpS : p ∈ Sstar x s := by
            have := Nat.primeFactors_mono hv_dvd hPpos.ne' hp
            rwa [Pstar, primeFactors_prod_primes hSsp] at this
          exact (mem_primesIoc.mp (Sstar_subset_S0 hpS)).2.1.le
      _ = v := Nat.prod_primeFactors_of_squarefree hvsq
  have hzpow_D : ((zParam x : ℝ) ^ v.primeFactors.card) ≤ (D : ℝ) := by
    exact_mod_cast hzpow.trans hvD
  have hlog_le : Real.log ((zParam x : ℝ) ^ v.primeFactors.card) ≤ Real.log (D : ℝ) :=
    Real.log_le_log (pow_pos hz_pos _) hzpow_D
  rw [Real.log_pow] at hlog_le
  have hlogz1 : 1 ≤ Real.log (zParam x : ℝ) := by
    have : Real.log 3 ≤ Real.log (zParam x : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hz3)
    linarith [one_le_log_three]
  nlinarith [Nat.cast_nonneg (α := ℝ) v.primeFactors.card]

/- ### Lemma 3.8: Lower Bound on the Diagonal Weight `I(c_R)` -/

/-- Canonical sieve coefficient tuple `c_R(r) = ∏_i a(r_i)`. -/
noncomputable def cR (x : ℕ) {k : ℕ} (s : Fin k → ℤ) (r : Fin k → ℕ) : ℝ :=
  ∏ i : Fin k, aCoeff x s (r i)

lemma abs_cR_le_one {x k : ℕ} {s : Fin k → ℤ} {r : Fin k → ℕ}
    (hr : r ∈ Dtuples (Pstar x s) (DParam x) k)
    (hBlo : bLo ≤ Bstar x s)
    (hbl : 1 ≤ bLo * (6 * Real.log (x : ℝ)))
    (hx : 2 ≤ x) :
    |cR x s r| ≤ 1 := by
  unfold cR
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  have hri : r i ∈ (Pstar x s).divisors := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hr).1 i
  exact abs_aCoeff_le_one hri hBlo hbl hx

/-- Lower bound on `diagForm P* D k (cR x s)` in terms of `A(x, s)^k`. -/
lemma diagForm_cR_lower {x k : ℕ} {s : Fin k → ℤ}
    (hx : 2 ≤ x) (hk_eta : (k : ℝ) ≤ ηConst * (x : ℝ))
    (hz3 : 3 ≤ zParam x) (hzy : zParam x ≤ yParam x) (hy4 : 4 ≤ yParam x) (hD1 : 1 ≤ DParam x)
    (hlogD_lo : (x : ℝ) / 5 ≤ Real.log (DParam x : ℝ))
    (hsum_hi : ∑ p ∈ S0 x, (1 : ℝ) / p ≤ 6 * Real.log (x : ℝ))
    (hBlo : bLo ≤ Bstar x s) (hbl : 1 ≤ bLo * (6 * Real.log (x : ℝ)))
    (hAval1 : 1 ≤ Aval x s) :
    (1 - Real.exp (-uParam x) - (k : ℝ) ^ 2 * CdivConst ^ 2 / (zParam x : ℝ)) * (Aval x s) ^ k ≤
      diagForm (Pstar x s) (DParam x) k (cR x s) := by
  have hSsp : ∀ p ∈ Sstar x s, p.Prime := fun _ hp => Sstar_prime hp
  have hPpos : 0 < Pstar x s := Pstar_pos x s
  have hDpos : (0 : ℝ) < (DParam x : ℝ) := by exact_mod_cast (by omega : 0 < DParam x)
  have hlogy_pos : 0 < Real.log (yParam x : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < yParam x))
  have hβ_pos : 0 < βParam x := inv_pos.mpr hlogy_pos
  set U : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => (Pstar x s).divisors)
  set Dt : Finset (Fin k → ℕ) := Dtuples (Pstar x s) (DParam x) k
  let term : (Fin k → ℕ) → ℝ := fun r => (cR x s r) ^ 2 / ∏ i : Fin k, ((r i).totient : ℝ)
  have hterm_nn : ∀ r, 0 ≤ term r := fun r =>
    div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  -- Total sum over `U` equals `(Aval x s) ^ k`
  have hU_eq : ∑ r ∈ U, term r = (Aval x s) ^ k := by
    have hprod : ∀ r : Fin k → ℕ, term r = ∏ i : Fin k, ((aCoeff x s (r i)) ^ 2 / ((r i).totient : ℝ)) := by
      intro r
      simp only [term, cR, Finset.prod_pow, Finset.prod_div_distrib]
    simp_rw [hprod]
    rw [show ∑ r ∈ U, ∏ i : Fin k, ((aCoeff x s (r i)) ^ 2 / ((r i).totient : ℝ)) =
        ∏ _i : Fin k, ∑ d ∈ (Pstar x s).divisors, ((aCoeff x s d) ^ 2 / (d.totient : ℝ)) from
        (Finset.prod_univ_sum (fun _ => (Pstar x s).divisors)
          (fun _ d => (aCoeff x s d) ^ 2 / (d.totient : ℝ))).symm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  -- On `Dt`, `term r` matches `diagForm`'s summand
  have hDt_eq : diagForm (Pstar x s) (DParam x) k (cR x s) = ∑ r ∈ Dt, term r := by
    unfold diagForm
    refine Finset.sum_congr rfl fun r hr => ?_
    have hcop := (Finset.mem_filter.mp hr).2.1
    have hphi := totient_prod_pairwise_coprime Finset.univ r (fun i _ l _ h => hcop h)
    simp only [term, hphi, Nat.cast_prod]
  have hDt_sub : Dt ⊆ U := Finset.filter_subset _ _
  have hdiff : (Aval x s) ^ k - diagForm (Pstar x s) (DParam x) k (cR x s) =
      ∑ r ∈ U \ Dt, term r := by
    rw [← hU_eq, hDt_eq, Finset.sum_sdiff_eq_sub hDt_sub]
  -- Cover `U \ Dt` by `U_big` (`∏ r > D`) and `U_noncop` (some `i ≠ l` share `p ∈ S*`)
  set U_big := U.filter (fun r => DParam x < ∏ i : Fin k, r i)
  set pairs := (Finset.univ : Finset (Fin k × Fin k)).filter (fun il => il.1 ≠ il.2)
  set U_noncop := pairs.biUnion (fun il => (Sstar x s).biUnion (fun p =>
    U.filter (fun r => p ∣ r il.1 ∧ p ∣ r il.2)))
  have hcov : U \ Dt ⊆ U_big ∪ U_noncop := by
    intro r hr
    rw [Finset.mem_sdiff] at hr
    by_cases hprod : DParam x < ∏ i : Fin k, r i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr.1, hprod⟩)
    · refine Finset.mem_union_right _ ?_
      have hncop : ¬ Pairwise (fun i l => Nat.Coprime (r i) (r l)) := fun hc =>
        hr.2 (Finset.mem_filter.mpr ⟨hr.1, hc, by omega⟩)
      unfold Pairwise at hncop
      push Not at hncop
      rcases hncop with ⟨i, l, hil, hnc⟩
      have hri_dvd : r i ∣ Pstar x s := Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hr.1 i)
      have hri_pos : 0 < r i := Nat.pos_of_dvd_of_pos hri_dvd hPpos
      have hgcd_gt1 : 1 < Nat.gcd (r i) (r l) := by
        have hpos : 0 < Nat.gcd (r i) (r l) := Nat.gcd_pos_of_pos_left _ hri_pos
        have hne1 : Nat.gcd (r i) (r l) ≠ 1 := hnc
        omega
      set p := (Nat.gcd (r i) (r l)).minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_i : p ∣ r i := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hp_l : p ∣ r l := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hp_S : p ∈ Sstar x s := by
        have : p ∈ (Pstar x s).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_prime, hp_i.trans hri_dvd, hPpos.ne'⟩
        rwa [Pstar, primeFactors_prod_primes hSsp] at this
      exact Finset.mem_biUnion.mpr ⟨(i, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil⟩,
        Finset.mem_biUnion.mpr ⟨p, hp_S, Finset.mem_filter.mpr ⟨hr.1, hp_i, hp_l⟩⟩⟩
  -- Bound 1: `∑_{r ∈ U_big} term r ≤ Aval^k * exp(-u)`
  have hbig_le : ∑ r ∈ U_big, term r ≤ (Aval x s) ^ k * Real.exp (-uParam x) := by
    have h1 : ∑ r ∈ U_big, term r ≤
        (DParam x : ℝ) ^ (-(2 * βParam x)) *
          ∑ r ∈ U, ∏ i : Fin k, ((aCoeff x s (r i)) ^ 2 * ((r i : ℝ) ^ (2 * βParam x)) / ((r i).totient : ℝ)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun r hr => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ =>
          mul_nonneg (Real.rpow_nonneg hDpos.le _) (Finset.prod_nonneg fun i _ =>
            div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _)))
      have hr_big : DParam x < ∏ i : Fin k, r i := (Finset.mem_filter.mp hr).2
      have hratio : (1 : ℝ) ≤ ((∏ i : Fin k, r i : ℕ) : ℝ) / (DParam x : ℝ) :=
        (one_le_div hDpos).mpr (by exact_mod_cast hr_big.le)
      have hpow1 : (1 : ℝ) ≤ (((∏ i : Fin k, r i : ℕ) : ℝ) / (DParam x : ℝ)) ^ (2 * βParam x) :=
        Real.one_le_rpow hratio (by linarith)
      have hpow_eq : (((∏ i : Fin k, r i : ℕ) : ℝ) / (DParam x : ℝ)) ^ (2 * βParam x) =
          (DParam x : ℝ) ^ (-(2 * βParam x)) * ∏ i : Fin k, ((r i : ℝ) ^ (2 * βParam x)) := by
        rw [Real.div_rpow (Nat.cast_nonneg _) hDpos.le, div_eq_mul_inv, ← Real.rpow_neg hDpos.le,
            mul_comm, Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
      rw [hpow_eq] at hpow1
      have hrew : (DParam x : ℝ) ^ (-(2 * βParam x)) *
          ∏ i : Fin k, ((aCoeff x s (r i)) ^ 2 * ((r i : ℝ) ^ (2 * βParam x)) / ((r i).totient : ℝ)) =
          term r * ((DParam x : ℝ) ^ (-(2 * βParam x)) * ∏ i : Fin k, ((r i : ℝ) ^ (2 * βParam x))) := by
        simp only [term, cR, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
        ring
      rw [hrew]
      exact le_mul_of_one_le_right (hterm_nn r) hpow1
    have hU_Agamma : ∑ r ∈ U,
        ∏ i : Fin k, ((aCoeff x s (r i)) ^ 2 * ((r i : ℝ) ^ (2 * βParam x)) / ((r i).totient : ℝ)) =
        (Agamma x s (2 * βParam x)) ^ k := by
      rw [show ∑ r ∈ U, ∏ i : Fin k, ((aCoeff x s (r i)) ^ 2 * ((r i : ℝ) ^ (2 * βParam x)) / ((r i).totient : ℝ)) =
          ∏ _i : Fin k, ∑ d ∈ (Pstar x s).divisors, ((aCoeff x s d) ^ 2 * (d : ℝ) ^ (2 * βParam x) / (d.totient : ℝ)) from
          (Finset.prod_univ_sum (fun _ => (Pstar x s).divisors)
            (fun _ d => (aCoeff x s d) ^ 2 * (d : ℝ) ^ (2 * βParam x) / (d.totient : ℝ))).symm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [hU_Agamma] at h1
    exact h1.trans (rpow_D_mul_Agamma_pow_le le_rfl hk_eta hz3 hy4 hD1 hlogD_lo hsum_hi hBlo hAval1)
  -- Bound 2: `∑_{r ∈ U_noncop} term r ≤ (k^2 * CdivConst^2 / z) * Aval^k`
  have hnoncop_le : ∑ r ∈ U_noncop, term r ≤
      ((k : ℝ) ^ 2 * CdivConst ^ 2 / (zParam x : ℝ)) * (Aval x s) ^ k := by
    have hstep1 : ∑ r ∈ U_noncop, term r ≤
        ∑ il ∈ pairs, ∑ p ∈ Sstar x s, ∑ r ∈ U.filter (fun r => p ∣ r il.1 ∧ p ∣ r il.2), term r := by
      refine (sum_biUnion_le_sum pairs _ term (fun _ _ => hterm_nn _)).trans ?_
      refine Finset.sum_le_sum fun il _ => sum_biUnion_le_sum (Sstar x s) _ term (fun _ _ => hterm_nn _)
    have hinner : ∀ il ∈ pairs, ∀ p ∈ Sstar x s,
        ∑ r ∈ U.filter (fun r => p ∣ r il.1 ∧ p ∣ r il.2), term r ≤
          (CdivConst ^ 2 / (p : ℝ) ^ 2) * (Aval x s) ^ k := by
      intro il hil p hpS
      have hil_ne : il.1 ≠ il.2 := (Finset.mem_filter.mp hil).2
      let Scoord : Fin k → Finset ℕ := fun m =>
        if m = il.1 ∨ m = il.2 then (Pstar x s).divisors.filter (p ∣ ·) else (Pstar x s).divisors
      have hfilt_eq : U.filter (fun r => p ∣ r il.1 ∧ p ∣ r il.2) = Fintype.piFinset Scoord := by
        ext r
        simp only [Finset.mem_filter, Fintype.mem_piFinset, U, Scoord]
        constructor
        · rintro ⟨hrU, hp1, hp2⟩ m
          split_ifs with hm
          · rcases hm with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hrU _, hp1⟩
            · exact Finset.mem_filter.mpr ⟨hrU _, hp2⟩
          · exact hrU m
        · intro hrS
          refine ⟨fun m => ?_, ?_, ?_⟩
          · have hm := hrS m
            split_ifs at hm with h
            · exact (Finset.mem_filter.mp hm).1
            · exact hm
          · have h1 := hrS il.1
            rw [ite_eq_left (Or.inl rfl)] at h1
            exact (Finset.mem_filter.mp h1).2
          · have h2 := hrS il.2
            rw [ite_eq_left (Or.inr rfl)] at h2
            exact (Finset.mem_filter.mp h2).2
      rw [hfilt_eq]
      have hprod_eq : ∀ r : Fin k → ℕ, term r = ∏ m : Fin k, ((aCoeff x s (r m)) ^ 2 / ((r m).totient : ℝ)) := by
        intro r; simp only [term, cR, Finset.prod_pow, Finset.prod_div_distrib]
      simp_rw [hprod_eq]
      rw [show ∑ r ∈ Fintype.piFinset Scoord, ∏ m : Fin k, ((aCoeff x s (r m)) ^ 2 / ((r m).totient : ℝ)) =
          ∏ m : Fin k, ∑ d ∈ Scoord m, ((aCoeff x s d) ^ 2 / (d.totient : ℝ)) from
          (Finset.prod_univ_sum Scoord (fun _ d => (aCoeff x s d) ^ 2 / (d.totient : ℝ))).symm]
      have hfactor_p : ∑ d ∈ (Pstar x s).divisors.filter (p ∣ ·), (aCoeff x s d) ^ 2 / (d.totient : ℝ) ≤
          CdivConst / (p : ℝ) := by
        calc ∑ d ∈ (Pstar x s).divisors.filter (p ∣ ·), (aCoeff x s d) ^ 2 / (d.totient : ℝ)
          _ ≤ ∑ d ∈ (Pstar x s).divisors.filter (p ∣ ·), |aCoeff x s d| / (d.totient : ℝ) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd_mem : d ∈ (Pstar x s).divisors := (Finset.mem_filter.mp hd).1
              have ha1 := abs_aCoeff_le_one hd_mem hBlo hbl hx
              refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
              rw [← sq_abs]
              nlinarith [abs_nonneg (aCoeff x s d)]
          _ ≤ CdivConst / (p : ℝ) := sum_abs_aCoeff_dvd_prime_le hpS hz3 hsum_hi hBlo
      -- Split `∏ m : Fin k` at `il.1` and `il.2`
      have hsplit : ∏ m : Fin k, (∑ d ∈ Scoord m, (aCoeff x s d) ^ 2 / (d.totient : ℝ)) =
          (∑ d ∈ (Pstar x s).divisors.filter (p ∣ ·), (aCoeff x s d) ^ 2 / (d.totient : ℝ)) *
          ((∑ d ∈ (Pstar x s).divisors.filter (p ∣ ·), (aCoeff x s d) ^ 2 / (d.totient : ℝ)) *
            ∏ m ∈ (Finset.univ.erase il.1).erase il.2, Aval x s) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ il.1)]
        have hmem2 : il.2 ∈ Finset.univ.erase il.1 := Finset.mem_erase.mpr ⟨hil_ne.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hmem2]
        have h1 : Scoord il.1 = (Pstar x s).divisors.filter (p ∣ ·) := ite_eq_left (Or.inl rfl)
        have h2 : Scoord il.2 = (Pstar x s).divisors.filter (p ∣ ·) := ite_eq_left (Or.inr rfl)
        rw [h1, h2]
        congr 2
        refine Finset.prod_congr rfl fun m hm => ?_
        have hm2 : m ≠ il.2 := (Finset.mem_erase.mp hm).1
        have hm1 : m ≠ il.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        have : Scoord m = (Pstar x s).divisors := ite_eq_right (by tauto)
        rw [this]; rfl
      rw [hsplit]
      have hcard_rem : ((Finset.univ.erase il.1).erase il.2).card ≤ k := by
        have h1 : ((Finset.univ.erase il.1).erase il.2).card ≤ (Finset.univ : Finset (Fin k)).card :=
          Finset.card_le_card ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        simpa using h1
      have hrem_le : ∏ m ∈ (Finset.univ.erase il.1).erase il.2, Aval x s ≤ (Aval x s) ^ k := by
        rw [Finset.prod_const]
        exact pow_le_pow_right₀ hAval1 hcard_rem
      have hf_nn : 0 ≤ ∑ d ∈ (Pstar x s).divisors.filter (p ∣ ·), (aCoeff x s d) ^ 2 / (d.totient : ℝ) :=
        Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      have hCp_nn : 0 ≤ CdivConst / (p : ℝ) := div_nonneg CdivConst_pos.le (Nat.cast_nonneg _)
      have hrem_nn : 0 ≤ ∏ m ∈ (Finset.univ.erase il.1).erase il.2, Aval x s :=
        Finset.prod_nonneg fun _ _ => by linarith
      calc (∑ d ∈ (Pstar x s).divisors.filter (p ∣ ·), (aCoeff x s d) ^ 2 / (d.totient : ℝ)) *
            ((∑ d ∈ (Pstar x s).divisors.filter (p ∣ ·), (aCoeff x s d) ^ 2 / (d.totient : ℝ)) *
              ∏ m ∈ (Finset.univ.erase il.1).erase il.2, Aval x s)
        _ ≤ (CdivConst / (p : ℝ)) * ((CdivConst / (p : ℝ)) * (Aval x s) ^ k) :=
            mul_le_mul hfactor_p (mul_le_mul hfactor_p hrem_le hrem_nn hCp_nn)
              (mul_nonneg hf_nn hrem_nn) hCp_nn
        _ = (CdivConst ^ 2 / (p : ℝ) ^ 2) * (Aval x s) ^ k := by ring
    calc ∑ r ∈ U_noncop, term r
      _ ≤ ∑ il ∈ pairs, ∑ p ∈ Sstar x s, (CdivConst ^ 2 / (p : ℝ) ^ 2) * (Aval x s) ^ k :=
          hstep1.trans (Finset.sum_le_sum fun il hil => Finset.sum_le_sum fun p hp => hinner il hil p hp)
      _ = (pairs.card : ℝ) * (CdivConst ^ 2 * (Aval x s) ^ k * ∑ p ∈ Sstar x s, (1 : ℝ) / (p : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ((k : ℝ) ^ 2) * (CdivConst ^ 2 * (Aval x s) ^ k * (1 / (zParam x : ℝ))) := by
          have hpairs_le : (pairs.card : ℝ) ≤ (k : ℝ) ^ 2 := by
            have h1 : pairs.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
            have : (pairs.card : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast h1
            simpa [sq] using this
          have hS_nn : 0 ≤ ∑ p ∈ Sstar x s, (1 : ℝ) / (p : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (sq_nonneg _)
          have hCA_nn : 0 ≤ CdivConst ^ 2 * (Aval x s) ^ k :=
            mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _)
          exact mul_le_mul hpairs_le
            (mul_le_mul_of_nonneg_left (sum_Sstar_inv_sq_le hz3 hzy) hCA_nn)
            (mul_nonneg hCA_nn hS_nn) (sq_nonneg _)
      _ = ((k : ℝ) ^ 2 * CdivConst ^ 2 / (zParam x : ℝ)) * (Aval x s) ^ k := by ring
  -- Combine!
  have hdiff_le : (Aval x s) ^ k - diagForm (Pstar x s) (DParam x) k (cR x s) ≤
      (Aval x s) ^ k * Real.exp (-uParam x) +
        ((k : ℝ) ^ 2 * CdivConst ^ 2 / (zParam x : ℝ)) * (Aval x s) ^ k := by
    rw [hdiff]
    calc ∑ r ∈ U \ Dt, term r
      _ ≤ ∑ r ∈ U_big ∪ U_noncop, term r :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => hterm_nn _
      _ ≤ (∑ r ∈ U_big, term r) + ∑ r ∈ U_noncop, term r := by
          have hu := Finset.sum_union_inter (s₁ := U_big) (s₂ := U_noncop) (f := term)
          have hi : 0 ≤ ∑ r ∈ U_big ∩ U_noncop, term r := Finset.sum_nonneg fun _ _ => hterm_nn _
          linarith
      _ ≤ (Aval x s) ^ k * Real.exp (-uParam x) +
            ((k : ℝ) ^ 2 * CdivConst ^ 2 / (zParam x : ℝ)) * (Aval x s) ^ k :=
          add_le_add hbig_le hnoncop_le
  linarith

/- ### Lemma 3.9: Upper Bound on Uncovered Forms -/

/-- Tail sum `ε(v) = ∑_{d ∣ P*, d * v ≤ D, gcd(d, v) = 1} a(d) / φ(d)`. -/
noncomputable def epsTail (x : ℕ) {k : ℕ} (s : Fin k → ℤ) (v : ℕ) : ℝ :=
  ∑ d ∈ (Pstar x s).divisors.filter (fun d => d * v ≤ DParam x ∧ Nat.Coprime d v),
    aCoeff x s d / (d.totient : ℝ)

/-- Bounds `0 ≤ ε(v) ≤ 1` and `ε(v) ≤ Ca * (v / D)^β + Cdiv * (log D / z)`. -/
lemma epsTail_bounds {x k v : ℕ} {s : Fin k → ℤ}
    (hz3 : 3 ≤ zParam x) (hy4 : 4 ≤ yParam x)
    (hv_dvd : v ∣ Pstar x s) (hvD : v ≤ DParam x)
    (hsum_hi : ∑ p ∈ S0 x, (1 : ℝ) / p ≤ 6 * Real.log (x : ℝ))
    (hBlo : bLo ≤ Bstar x s) :
    0 ≤ epsTail x s v ∧ epsTail x s v ≤ 1 ∧
      epsTail x s v ≤ CaConst * ((v : ℝ) / (DParam x : ℝ)) ^ (βParam x) +
        CdivConst * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) := by
  have hSsp : ∀ p ∈ Sstar x s, p.Prime := fun _ hp => Sstar_prime hp
  have hPpos : 0 < Pstar x s := Pstar_pos x s
  have hBpos : 0 < Bstar x s := lt_of_lt_of_le bLo_pos hBlo
  have hv_pos : 0 < v := Nat.pos_of_dvd_of_pos hv_dvd hPpos
  have hDpos : (0 : ℝ) < (DParam x : ℝ) := by exact_mod_cast (lt_of_lt_of_le hv_pos hvD)
  have hlogy_pos : 0 < Real.log (yParam x : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < yParam x))
  have hβ_pos : 0 < βParam x := inv_pos.mpr hlogy_pos
  set Fv := (Pstar x s).divisors.filter (fun d => d * v ≤ DParam x ∧ Nat.Coprime d v)
  have h1mem : (1 : ℕ) ∈ Fv := by
    refine Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hPpos.ne', ?_, Nat.coprime_one_left v⟩
    simpa using hvD
  have ha_neg_of_gt1 : ∀ d : ℕ, 1 < d → aCoeff x s d / (d.totient : ℝ) ≤ 0 := by
    intro d hd1
    unfold aCoeff
    rw [ite_eq_right (by omega), neg_div, neg_div]
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd1)
    have hphi_nn : (0 : ℝ) ≤ d.totient := Nat.cast_nonneg _
    have : 0 ≤ 1 / (Bstar x s * Real.log (d : ℝ)) / (d.totient : ℝ) :=
      div_nonneg (div_nonneg zero_le_one (mul_nonneg hBpos.le hlog_pos.le)) hphi_nn
    linarith
  have hneg_eq_abs : ∀ d : ℕ, 1 < d → -(aCoeff x s d / (d.totient : ℝ)) = |aCoeff x s d| / (d.totient : ℝ) := by
    intro d hd1
    unfold aCoeff
    rw [ite_eq_right (by omega), neg_div, neg_div, neg_neg, abs_neg]
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd1)
    rw [abs_of_pos (div_pos one_pos (mul_pos hBpos hlog_pos))]
  -- Complement identity: `epsTail x s v = ∑_{d ∈ div \ Fv} |a(d)| / φ(d)`
  have hFv_sub : Fv ⊆ (Pstar x s).divisors := Finset.filter_subset _ _
  have hcomp_gt1 : ∀ d ∈ (Pstar x s).divisors \ Fv, 1 < d := by
    intro d hd
    rw [Finset.mem_sdiff] at hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd.1
    have hd_ne1 : d ≠ 1 := fun h => hd.2 (h ▸ h1mem)
    omega
  have heps_eq_comp : epsTail x s v =
      ∑ d ∈ (Pstar x s).divisors \ Fv, |aCoeff x s d| / (d.totient : ℝ) := by
    have hsum0 := sum_aCoeff_div_totient_eq_zero hBpos
    have hsplit := Finset.sum_sdiff hFv_sub (f := fun d => aCoeff x s d / (d.totient : ℝ))
    rw [hsum0] at hsplit
    have heps : epsTail x s v = -∑ d ∈ (Pstar x s).divisors \ Fv, aCoeff x s d / (d.totient : ℝ) := by
      unfold epsTail; linarith
    rw [heps, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d hd => hneg_eq_abs d (hcomp_gt1 d hd)
  -- `0 ≤ epsTail`
  have heps_nn : 0 ≤ epsTail x s v := by
    rw [heps_eq_comp]
    exact Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  -- `epsTail ≤ 1`
  have heps_le1 : epsTail x s v ≤ 1 := by
    unfold epsTail
    rw [← Finset.add_sum_erase _ _ h1mem]
    have h1 : aCoeff x s 1 / ((1 : ℕ).totient : ℝ) = 1 := by simp [aCoeff]
    rw [h1]
    have hrest : ∑ d ∈ Fv.erase 1, aCoeff x s d / (d.totient : ℝ) ≤ 0 := by
      refine Finset.sum_nonpos fun d hd => ?_
      have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors (hFv_sub (Finset.mem_erase.mp hd).2)
      exact ha_neg_of_gt1 d (by omega)
    linarith
  -- Upper bound via `E_big ∪ E_cop`
  set E_big := ((Pstar x s).divisors.filter (1 < ·)).filter (fun d => DParam x < d * v)
  set E_cop := v.primeFactors.biUnion (fun q => (Pstar x s).divisors.filter (q ∣ ·))
  have hcov : (Pstar x s).divisors \ Fv ⊆ E_big ∪ E_cop := by
    intro d hd
    have hd1 : 1 < d := hcomp_gt1 d hd
    rw [Finset.mem_sdiff] at hd
    by_cases hdv : DParam x < d * v
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd.1, hd1⟩, hdv⟩)
    · refine Finset.mem_union_right _ ?_
      have hnc : ¬ Nat.Coprime d v := fun hc =>
        hd.2 (Finset.mem_filter.mpr ⟨hd.1, by omega, hc⟩)
      have hgcd_gt1 : 1 < Nat.gcd d v := by
        have hpos : 0 < Nat.gcd d v := Nat.gcd_pos_of_pos_right d hv_pos
        have hne1 : Nat.gcd d v ≠ 1 := hnc
        omega
      set q := (Nat.gcd d v).minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hq_d : q ∣ d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hq_v : q ∣ v := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      exact Finset.mem_biUnion.mpr ⟨q, Nat.mem_primeFactors.mpr ⟨hq_prime, hq_v, hv_pos.ne'⟩,
        Finset.mem_filter.mpr ⟨hd.1, hq_d⟩⟩
  have hbig_le : ∑ d ∈ E_big, |aCoeff x s d| / (d.totient : ℝ) ≤
      CaConst * ((v : ℝ) / (DParam x : ℝ)) ^ (βParam x) := by
    calc ∑ d ∈ E_big, |aCoeff x s d| / (d.totient : ℝ)
      _ ≤ ((v : ℝ) / (DParam x : ℝ)) ^ (βParam x) *
            ∑ d ∈ (Pstar x s).divisors.filter (1 < ·), |aCoeff x s d| * (d : ℝ) ^ (βParam x) / (d.totient : ℝ) := by
          rw [Finset.mul_sum]
          refine (Finset.sum_le_sum fun d hd => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hDpos.le) _)
                (div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _)))
          have hdv : DParam x < d * v := (Finset.mem_filter.mp hd).2
          have hratio : (1 : ℝ) ≤ ((d : ℝ) * (v : ℝ)) / (DParam x : ℝ) :=
            (one_le_div hDpos).mpr (by exact_mod_cast hdv.le)
          have hpow1 : (1 : ℝ) ≤ (((d : ℝ) * (v : ℝ)) / (DParam x : ℝ)) ^ (βParam x) :=
            Real.one_le_rpow hratio hβ_pos.le
          have hpow_eq : (((d : ℝ) * (v : ℝ)) / (DParam x : ℝ)) ^ (βParam x) =
              ((v : ℝ) / (DParam x : ℝ)) ^ (βParam x) * (d : ℝ) ^ (βParam x) := by
            rw [show ((d : ℝ) * (v : ℝ)) / (DParam x : ℝ) = ((v : ℝ) / (DParam x : ℝ)) * (d : ℝ) by ring,
                Real.mul_rpow (div_nonneg (Nat.cast_nonneg _) hDpos.le) (Nat.cast_nonneg _)]
          rw [hpow_eq] at hpow1
          have hrew : ((v : ℝ) / (DParam x : ℝ)) ^ (βParam x) * (|aCoeff x s d| * (d : ℝ) ^ (βParam x) / (d.totient : ℝ)) =
              (|aCoeff x s d| / (d.totient : ℝ)) * (((v : ℝ) / (DParam x : ℝ)) ^ (βParam x) * (d : ℝ) ^ (βParam x)) := by
            ring
          rw [hrew]
          exact le_mul_of_one_le_right (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) hpow1
      _ ≤ ((v : ℝ) / (DParam x : ℝ)) ^ (βParam x) * CaConst :=
          mul_le_mul_of_nonneg_left
            (sum_abs_aCoeff_rpow_le hz3 hy4 hsum_hi hBlo hβ_pos.le (by linarith))
            (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hDpos.le) _)
      _ = CaConst * ((v : ℝ) / (DParam x : ℝ)) ^ (βParam x) := by ring
  have hcop_le : ∑ d ∈ E_cop, |aCoeff x s d| / (d.totient : ℝ) ≤
      CdivConst * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) := by
    have hz_pos : (0 : ℝ) < (zParam x : ℝ) := by exact_mod_cast (by omega : 0 < zParam x)
    calc ∑ d ∈ E_cop, |aCoeff x s d| / (d.totient : ℝ)
      _ ≤ ∑ q ∈ v.primeFactors, ∑ d ∈ (Pstar x s).divisors.filter (q ∣ ·), |aCoeff x s d| / (d.totient : ℝ) :=
          sum_biUnion_le_sum v.primeFactors _ _ (fun _ _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      _ ≤ ∑ q ∈ v.primeFactors, CdivConst / (zParam x : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqS : q ∈ Sstar x s := by
            have := Nat.primeFactors_mono hv_dvd hPpos.ne' hq
            rwa [Pstar, primeFactors_prod_primes hSsp] at this
          have hq_gt : zParam x < q := (mem_primesIoc.mp (Sstar_subset_S0 hqS)).2.1
          exact (sum_abs_aCoeff_dvd_prime_le hqS hz3 hsum_hi hBlo).trans
            (div_le_div_of_nonneg_left CdivConst_pos.le hz_pos (by exact_mod_cast hq_gt.le))
      _ = (v.primeFactors.card : ℝ) * (CdivConst / (zParam x : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.log (DParam x : ℝ) * (CdivConst / (zParam x : ℝ)) :=
          mul_le_mul_of_nonneg_right (primeFactors_card_le_log hz3 hv_dvd hvD)
            (div_nonneg CdivConst_pos.le hz_pos.le)
      _ = CdivConst * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) := by ring
  refine ⟨heps_nn, heps_le1, ?_⟩
  rw [heps_eq_comp]
  calc ∑ d ∈ (Pstar x s).divisors \ Fv, |aCoeff x s d| / (d.totient : ℝ)
    _ ≤ ∑ d ∈ E_big ∪ E_cop, |aCoeff x s d| / (d.totient : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
    _ ≤ (∑ d ∈ E_big, |aCoeff x s d| / (d.totient : ℝ)) +
          ∑ d ∈ E_cop, |aCoeff x s d| / (d.totient : ℝ) := by
        have hu := Finset.sum_union_inter (s₁ := E_big) (s₂ := E_cop)
          (f := fun d => |aCoeff x s d| / (d.totient : ℝ))
        have hi : 0 ≤ ∑ d ∈ E_big ∩ E_cop, |aCoeff x s d| / (d.totient : ℝ) :=
          Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
        linarith
    _ ≤ CaConst * ((v : ℝ) / (DParam x : ℝ)) ^ (βParam x) +
          CdivConst * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) :=
        add_le_add hbig_le hcop_le

/-- Reduced coefficient tuple `cLast` on `Fin m` when form `Fin.last m` is uncovered. -/
noncomputable def cLast (x : ℕ) {m : ℕ} (s : Fin (m + 1) → ℤ) (r' : Fin m → ℕ) : ℝ :=
  epsTail x s (∏ i : Fin m, r' i) * ∏ i : Fin m, aCoeff x s (r' i)

/-- Identity: when `L_{last}(t)` is uncovered by `S*(x, s)`, `R(t) = F_{cLast}(t)`. -/
lemma sieveForm_eq_cLast_of_uncovered {x m Q : ℕ} {b : ℤ} {s : Fin (m + 1) → ℤ} {t : ℤ}
    (huncov : ∀ p ∈ Sstar x s, ¬ ((p : ℤ) ∣ Lform Q b s (Fin.last m) t)) :
    sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) t =
      sieveForm Q b (Nat.le_succ m) s (Pstar x s) (DParam x) (cLast x s) t := by
  have hSsp : ∀ p ∈ Sstar x s, p.Prime := fun _ hp => Sstar_prime hp
  have hPpos : 0 < Pstar x s := Pstar_pos x s
  have hPsq : Squarefree (Pstar x s) := prod_primes_squarefree hSsp
  unfold sieveForm
  -- Express `Dtuples P* D (m + 1)` as a sigma-image over `r' ∈ Dtuples P* D m` and `d` in the tail filter
  set DtM := Dtuples (Pstar x s) (DParam x) m
  set DtM1 := Dtuples (Pstar x s) (DParam x) (m + 1)
  let Ftail : (Fin m → ℕ) → Finset ℕ := fun r' =>
    (Pstar x s).divisors.filter (fun d => d * (∏ i : Fin m, r' i) ≤ DParam x ∧ Nat.Coprime d (∏ i : Fin m, r' i))
  set sig := DtM.sigma Ftail
  let mkTuple : (Σ _ : Fin m → ℕ, ℕ) → (Fin (m + 1) → ℕ) := fun p => Fin.snoc p.1 p.2
  have hmk_inj : Set.InjOn mkTuple (sig : Set (Σ _ : Fin m → ℕ, ℕ)) := by
    intro a _ b _ hab
    have hinit : a.1 = b.1 := by
      ext i
      have := congrFun hab i.castSucc
      simpa only [mkTuple, Fin.snoc_castSucc] using this
    have hlast : a.2 = b.2 := by
      have := congrFun hab (Fin.last m)
      simpa only [mkTuple, Fin.snoc_last] using this
    cases a; cases b
    simp only at hinit hlast
    subst hinit; subst hlast; rfl
  have himage : sig.image mkTuple = DtM1 := by
    ext r
    simp only [Finset.mem_image, Finset.mem_sigma, sig, DtM, DtM1, Dtuples, Ftail,
      Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨r', d⟩, ⟨⟨hr'div, hr'cop, hr'D⟩, hddiv, hdD, hdcop⟩, rfl⟩
      refine ⟨fun i => ?_, ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [mkTuple, Fin.snoc_last] using hddiv
        · simpa only [mkTuple, Fin.snoc_castSucc] using hr'div j
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
          simp only [mkTuple, Fin.snoc_last, Fin.snoc_castSucc]
          exact hdcop.coprime_dvd_right (Finset.dvd_prod_of_mem r' (Finset.mem_univ j'))
        · refine Fin.lastCases (fun _ => ?_) (fun j' hne => ?_) j
          · simp only [mkTuple, Fin.snoc_last, Fin.snoc_castSucc]
            exact (hdcop.coprime_dvd_right (Finset.dvd_prod_of_mem r' (Finset.mem_univ i'))).symm
          · simp only [mkTuple, Fin.snoc_castSucc]
            exact hr'cop (fun h => hne (congrArg Fin.castSucc h))
      · rw [Fin.prod_univ_castSucc]
        simp only [mkTuple, Fin.snoc_castSucc, Fin.snoc_last]
        linarith
    · rintro ⟨hrdiv, hrcop, hrD⟩
      refine ⟨⟨Fin.init r, r (Fin.last m)⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
      · intro i; exact hrdiv i.castSucc
      · intro i j hij; exact hrcop (fun h => hij (Fin.castSucc_injective m h))
      · have hpos_last : 1 ≤ r (Fin.last m) := Nat.pos_of_mem_divisors (hrdiv (Fin.last m))
        have hprod := Fin.prod_univ_castSucc r
        have : (∏ i : Fin m, Fin.init r i) * 1 ≤ (∏ i : Fin m, r i.castSucc) * r (Fin.last m) := by
          refine Nat.mul_le_mul le_rfl hpos_last
        linarith
      · exact hrdiv (Fin.last m)
      · rw [Fin.prod_univ_castSucc] at hrD
        have : r (Fin.last m) * ∏ i : Fin m, Fin.init r i = (∏ i : Fin m, r i.castSucc) * r (Fin.last m) := by
          simp [Fin.init, mul_comm]
        linarith
      · refine Nat.Coprime.prod_right fun i _ => ?_
        exact hrcop (Fin.castSucc_lt_last i).ne'
      · ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [mkTuple]
        · simp [mkTuple, Fin.init]
  rw [← himage, Finset.sum_image hmk_inj, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun r' _ => ?_
  have hterm : ∀ d ∈ Ftail r',
      cR x s (mkTuple ⟨r', d⟩) *
        ∏ i : Fin (m + 1), psiD Q b s (Fin.castLE le_rfl i) (mkTuple ⟨r', d⟩ i) t =
      (aCoeff x s d / (d.totient : ℝ)) *
        ((∏ i : Fin m, aCoeff x s (r' i)) *
          ∏ i : Fin m, psiD Q b s (Fin.castLE (Nat.le_succ m) i) (r' i) t) := by
    intro d hd
    have hd_dvd : d ∣ Pstar x s := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hd_sq : Squarefree d := hPsq.squarefree_of_dvd hd_dvd
    have hd_not_dvd : ∀ p ∈ d.primeFactors, ¬ ((p : ℤ) ∣ Lform Q b s (Fin.last m) t) := by
      intro p hp
      have hpS : p ∈ Sstar x s := by
        have := Nat.primeFactors_mono hd_dvd hPpos.ne' hp
        rwa [Pstar, primeFactors_prod_primes hSsp] at this
      exact huncov p hpS
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hPpos
    have hpsi_last : psiD Q b s (Fin.last m) d t = 1 / (d.totient : ℝ) :=
      psiD_eq_inv_totient_of_not_dvd hd_sq hd_pos.ne' t hd_not_dvd
    unfold cR
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [mkTuple, Fin.snoc_castSucc, Fin.snoc_last, Fin.castLE_rfl, id_eq]
    rw [hpsi_last]
    have hcast : ∀ i : Fin m, Fin.castLE (Nat.le_succ m) i = i.castSucc := fun _ => rfl
    simp_rw [hcast]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  unfold cLast epsTail
  ring

/-- Upper bound on `diagForm P* D m (cLast x s)`. -/
lemma diagForm_cLast_upper {x m : ℕ} {s : Fin (m + 1) → ℤ}
    (hk_eta : ((m + 1 : ℕ) : ℝ) ≤ ηConst * (x : ℝ))
    (hz3 : 3 ≤ zParam x) (hy4 : 4 ≤ yParam x) (hD1 : 1 ≤ DParam x)
    (hlogD_lo : (x : ℝ) / 5 ≤ Real.log (DParam x : ℝ))
    (hsum_hi : ∑ p ∈ S0 x, (1 : ℝ) / p ≤ 6 * Real.log (x : ℝ))
    (hBlo : bLo ≤ Bstar x s) (hAval1 : 1 ≤ Aval x s) :
    diagForm (Pstar x s) (DParam x) m (cLast x s) ≤
      (2 * CaConst ^ 2 * Real.exp (-uParam x) +
        2 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) *
        (Aval x s) ^ (m + 1) := by
  have hPpos : 0 < Pstar x s := Pstar_pos x s
  have hDpos : (0 : ℝ) < (DParam x : ℝ) := by exact_mod_cast (by omega : 0 < DParam x)
  have hlogy_pos : 0 < Real.log (yParam x : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < yParam x))
  have hβ_pos : 0 < βParam x := inv_pos.mpr hlogy_pos
  set U := Fintype.piFinset (fun _ : Fin m => (Pstar x s).divisors)
  set Dt := Dtuples (Pstar x s) (DParam x) m
  have hDt_sub : Dt ⊆ U := Finset.filter_subset _ _
  -- Bound each term of `diagForm` using `(A + B)^2 ≤ 2 A^2 + 2 B^2`
  have hterm_le : ∀ r' ∈ Dt,
      (cLast x s r') ^ 2 / ((∏ i : Fin m, r' i).totient : ℝ) ≤
      (2 * CaConst ^ 2 * (DParam x : ℝ) ^ (-(2 * βParam x))) *
          (∏ i : Fin m, ((aCoeff x s (r' i)) ^ 2 * ((r' i : ℝ) ^ (2 * βParam x)) / ((r' i).totient : ℝ))) +
      (2 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) *
          (∏ i : Fin m, ((aCoeff x s (r' i)) ^ 2 / ((r' i).totient : ℝ))) := by
    intro r' hr'
    have hrm := Finset.mem_filter.mp hr'
    have hr'_dvd : ∀ i, r' i ∣ Pstar x s := fun i =>
      Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hrm.1 i)
    have hv_dvd : (∏ i : Fin m, r' i) ∣ Pstar x s :=
      dvd_prod_of_pairwise_coprime Finset.univ r' (fun i _ => hr'_dvd i) (fun i _ l _ h => hrm.2.1 h)
    have hvD : (∏ i : Fin m, r' i) ≤ DParam x := hrm.2.2
    have hphi : ((∏ i : Fin m, r' i).totient : ℝ) = ∏ i : Fin m, ((r' i).totient : ℝ) := by
      rw [totient_prod_pairwise_coprime Finset.univ r' (fun i _ l _ h => hrm.2.1 h), Nat.cast_prod]
    have heps := epsTail_bounds hz3 hy4 hv_dvd hvD hsum_hi hBlo
    set A := CaConst * (((∏ i : Fin m, r' i : ℕ) : ℝ) / (DParam x : ℝ)) ^ (βParam x)
    set B := CdivConst * (Real.log (DParam x : ℝ) / (zParam x : ℝ))
    have heps_sq : (epsTail x s (∏ i : Fin m, r' i)) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
      have h1 : (epsTail x s (∏ i : Fin m, r' i)) ^ 2 ≤ (A + B) ^ 2 :=
        sq_le_sq' (by linarith [heps.1]) heps.2.2
      have h2 : 0 ≤ (A - B) ^ 2 := sq_nonneg _
      nlinarith
    have hA_sq : A ^ 2 = CaConst ^ 2 * (DParam x : ℝ) ^ (-(2 * βParam x)) *
        ∏ i : Fin m, ((r' i : ℝ) ^ (2 * βParam x)) := by
      simp only [A, mul_pow]
      have hpow2 : ((((∏ i : Fin m, r' i : ℕ) : ℝ) / (DParam x : ℝ)) ^ (βParam x)) ^ 2 =
          (((∏ i : Fin m, r' i : ℕ) : ℝ) / (DParam x : ℝ)) ^ (2 * βParam x) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (Nat.cast_nonneg _) hDpos.le)]
        congr 1; push_cast; ring
      rw [hpow2, Real.div_rpow (Nat.cast_nonneg _) hDpos.le, div_eq_mul_inv,
          ← Real.rpow_neg hDpos.le, Nat.cast_prod,
          Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
      ring
    have hprod_nn : 0 ≤ (∏ i : Fin m, aCoeff x s (r' i)) ^ 2 / ∏ i : Fin m, ((r' i).totient : ℝ) :=
      div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    unfold cLast
    rw [mul_pow, hphi, mul_div_assoc]
    have hstep := mul_le_mul_of_nonneg_right heps_sq hprod_nn
    have hrew1 : (2 * A ^ 2 + 2 * B ^ 2) *
        ((∏ i : Fin m, aCoeff x s (r' i)) ^ 2 / ∏ i : Fin m, ((r' i).totient : ℝ)) =
        (2 * CaConst ^ 2 * (DParam x : ℝ) ^ (-(2 * βParam x))) *
          (∏ i : Fin m, ((aCoeff x s (r' i)) ^ 2 * ((r' i : ℝ) ^ (2 * βParam x)) / ((r' i).totient : ℝ))) +
        (2 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) *
          (∏ i : Fin m, ((aCoeff x s (r' i)) ^ 2 / ((r' i).totient : ℝ))) := by
      rw [hA_sq]
      simp only [B, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
    linarith
  have hsum_Ag : ∑ r' ∈ U,
      ∏ i : Fin m, ((aCoeff x s (r' i)) ^ 2 * ((r' i : ℝ) ^ (2 * βParam x)) / ((r' i).totient : ℝ)) =
      (Agamma x s (2 * βParam x)) ^ m := by
    rw [show ∑ r' ∈ U, ∏ i : Fin m, ((aCoeff x s (r' i)) ^ 2 * ((r' i : ℝ) ^ (2 * βParam x)) / ((r' i).totient : ℝ)) =
        ∏ _i : Fin m, ∑ d ∈ (Pstar x s).divisors, ((aCoeff x s d) ^ 2 * (d : ℝ) ^ (2 * βParam x) / (d.totient : ℝ)) from
        (Finset.prod_univ_sum (fun _ => (Pstar x s).divisors)
          (fun _ d => (aCoeff x s d) ^ 2 * (d : ℝ) ^ (2 * βParam x) / (d.totient : ℝ))).symm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  have hsum_Av : ∑ r' ∈ U, ∏ i : Fin m, ((aCoeff x s (r' i)) ^ 2 / ((r' i).totient : ℝ)) =
      (Aval x s) ^ m := by
    rw [show ∑ r' ∈ U, ∏ i : Fin m, ((aCoeff x s (r' i)) ^ 2 / ((r' i).totient : ℝ)) =
        ∏ _i : Fin m, ∑ d ∈ (Pstar x s).divisors, ((aCoeff x s d) ^ 2 / (d.totient : ℝ)) from
        (Finset.prod_univ_sum (fun _ => (Pstar x s).divisors)
          (fun _ d => (aCoeff x s d) ^ 2 / (d.totient : ℝ))).symm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  have h1 : diagForm (Pstar x s) (DParam x) m (cLast x s) ≤
      (2 * CaConst ^ 2 * (DParam x : ℝ) ^ (-(2 * βParam x))) * (Agamma x s (2 * βParam x)) ^ m +
      (2 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) * (Aval x s) ^ m := by
    unfold diagForm
    calc ∑ r' ∈ Dt, (cLast x s r') ^ 2 / ((∏ i : Fin m, r' i).totient : ℝ)
      _ ≤ ∑ r' ∈ Dt, ((2 * CaConst ^ 2 * (DParam x : ℝ) ^ (-(2 * βParam x))) *
            (∏ i : Fin m, ((aCoeff x s (r' i)) ^ 2 * ((r' i : ℝ) ^ (2 * βParam x)) / ((r' i).totient : ℝ))) +
          (2 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) *
            (∏ i : Fin m, ((aCoeff x s (r' i)) ^ 2 / ((r' i).totient : ℝ)))) :=
          Finset.sum_le_sum hterm_le
      _ = (2 * CaConst ^ 2 * (DParam x : ℝ) ^ (-(2 * βParam x))) *
            (∑ r' ∈ Dt, ∏ i : Fin m, ((aCoeff x s (r' i)) ^ 2 * ((r' i : ℝ) ^ (2 * βParam x)) / ((r' i).totient : ℝ))) +
          (2 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) *
            (∑ r' ∈ Dt, ∏ i : Fin m, ((aCoeff x s (r' i)) ^ 2 / ((r' i).totient : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (2 * CaConst ^ 2 * (DParam x : ℝ) ^ (-(2 * βParam x))) * (Agamma x s (2 * βParam x)) ^ m +
          (2 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) * (Aval x s) ^ m := by
          rw [← hsum_Ag, ← hsum_Av]
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hDt_sub fun _ _ _ => Finset.prod_nonneg fun _ _ =>
                div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.rpow_nonneg hDpos.le _))
          · exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hDt_sub fun _ _ _ => Finset.prod_nonneg fun _ _ =>
                div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
  have h2 := rpow_D_mul_Agamma_pow_le (Nat.le_succ m) hk_eta hz3 hy4 hD1 hlogD_lo hsum_hi hBlo hAval1
  have hAval_pow : (Aval x s) ^ m ≤ (Aval x s) ^ (m + 1) := pow_le_pow_right₀ hAval1 (Nat.le_succ m)
  have hstep1 : (2 * CaConst ^ 2 * (DParam x : ℝ) ^ (-(2 * βParam x))) * (Agamma x s (2 * βParam x)) ^ m ≤
      2 * CaConst ^ 2 * Real.exp (-uParam x) * (Aval x s) ^ (m + 1) := by
    have hmul := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg CaConst))
    have hmul2 : (2 * CaConst ^ 2 * Real.exp (-uParam x)) * (Aval x s) ^ m ≤
        (2 * CaConst ^ 2 * Real.exp (-uParam x)) * (Aval x s) ^ (m + 1) :=
      mul_le_mul_of_nonneg_left hAval_pow
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.exp_pos _).le)
    linarith [show (2 * CaConst ^ 2 * (DParam x : ℝ) ^ (-(2 * βParam x))) * (Agamma x s (2 * βParam x)) ^ m =
      (2 * CaConst ^ 2) * ((DParam x : ℝ) ^ (-(2 * βParam x)) * (Agamma x s (2 * βParam x)) ^ m) by ring,
      show (2 * CaConst ^ 2) * ((Aval x s) ^ m * Real.exp (-uParam x)) =
      (2 * CaConst ^ 2 * Real.exp (-uParam x)) * (Aval x s) ^ m by ring]
  have hstep2 : (2 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) * (Aval x s) ^ m ≤
      (2 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) * (Aval x s) ^ (m + 1) :=
    mul_le_mul_of_nonneg_left hAval_pow (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
  linarith

/-- Permutation invariance of `sieveForm` with `cR`. -/
lemma sieveForm_cR_comp_equiv {x k Q : ℕ} {b : ℤ} (s : Fin k → ℤ) (σ : Equiv.Perm (Fin k)) (t : ℤ) :
    sieveForm Q b le_rfl (s ∘ σ) (Pstar x (s ∘ σ)) (DParam x) (cR x (s ∘ σ)) t =
      sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) t := by
  unfold sieveForm
  rw [Pstar_comp_equiv]
  -- Reindex `r ∈ Dtuples` by `r ↦ r ∘ σ.symm`
  let e : (Fin k → ℕ) ≃ (Fin k → ℕ) :=
    { toFun := fun r => r ∘ σ.symm
      invFun := fun r => r ∘ σ
      left_inv := fun r => by ext i; simp
      right_inv := fun r => by ext i; simp }
  refine Finset.sum_bij (fun r _ => e r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Dtuples, Finset.mem_filter, Fintype.mem_piFinset] at hr ⊢
    refine ⟨fun i => hr.1 (σ.symm i), ?_, ?_⟩
    · intro i j hij
      exact hr.2.1 (fun h => hij (σ.symm.injective h))
    · have hprod : ∏ i : Fin k, r (σ.symm i) = ∏ i : Fin k, r i :=
        Fintype.prod_equiv σ.symm (fun i => r (σ.symm i)) r (fun _ => rfl)
      change (∏ i : Fin k, r (σ.symm i)) ≤ DParam x
      rw [hprod]
      exact hr.2.2
  · intro r1 _ r2 _ h; exact e.injective h
  · intro r' hr'
    refine ⟨e.symm r', ?_, e.apply_symm_apply r'⟩
    rw [Dtuples, Finset.mem_filter, Fintype.mem_piFinset] at hr' ⊢
    refine ⟨fun i => hr'.1 (σ i), ?_, ?_⟩
    · intro i j hij
      exact hr'.2.1 (fun h => hij (σ.injective h))
    · have hprod : ∏ i : Fin k, r' (σ i) = ∏ i : Fin k, r' i :=
        Fintype.prod_equiv σ (fun i => r' (σ i)) r' (fun _ => rfl)
      change (∏ i : Fin k, r' (σ i)) ≤ DParam x
      rw [hprod]
      exact hr'.2.2
  · intro r _
    have hc : cR x (s ∘ σ) r = cR x s (e r) := by
      unfold cR
      rw [aCoeff_comp_equiv]
      exact (Fintype.prod_equiv σ.symm (fun i => aCoeff x s (r (σ.symm i))) (fun i => aCoeff x s (r i))
        (fun _ => rfl)).symm
    have hpsi : ∏ i : Fin k, psiD Q b (s ∘ σ) (Fin.castLE le_rfl i) (r i) t =
        ∏ i : Fin k, psiD Q b s (Fin.castLE le_rfl i) (e r i) t := by
      refine (Fintype.prod_equiv σ.symm
        (fun i => psiD Q b s (Fin.castLE le_rfl i) (e r i) t)
        (fun i => psiD Q b (s ∘ σ) (Fin.castLE le_rfl i) (r i) t) ?_).symm
      intro i
      show psiD Q b s (Fin.castLE le_rfl i) (r (σ.symm i)) t =
        psiD Q b (s ∘ σ) (Fin.castLE le_rfl (σ.symm i)) (r (σ.symm i)) t
      simp only [Fin.castLE_rfl, id_eq, Function.comp_apply, psiD, psiP, Lform,
        Equiv.apply_symm_apply]
      exact Finset.prod_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
    rw [hc, hpsi]

/-- Upper bound on the uncovered contribution for a single coordinate `i : Fin (m + 1)`. -/
lemma uncovered_coord_upper {x m Q : ℕ} {b : ℤ} {s : Fin (m + 1) → ℤ} (i : Fin (m + 1))
    (hx : 2 ≤ x) (hk : m + 1 ≤ x) (hk_eta : ((m + 1 : ℕ) : ℝ) ≤ ηConst * (x : ℝ))
    (hz3 : 3 ≤ zParam x) (hy4 : 4 ≤ yParam x) (hD1 : 1 ≤ DParam x) (hT1 : 1 ≤ TParam x)
    (hlogD_lo : (x : ℝ) / 5 ≤ Real.log (DParam x : ℝ))
    (hsum_hi : ∑ p ∈ S0 x, (1 : ℝ) / p ≤ 6 * Real.log (x : ℝ))
    (hBlo : bLo ≤ Bstar x s) (hbl : 1 ≤ bLo * (6 * Real.log (x : ℝ)))
    (hAval1 : 1 ≤ Aval x s)
    (hQP : Nat.Coprime Q (Pstar x s))
    (hsmall : ((m + 1 : ℕ) : ℝ) * Real.log (DParam x : ℝ) / (zParam x : ℝ) ≤ 1) :
    (1 / (TParam x : ℝ)) * ∑ t ∈ Finset.Icc 1 (TParam x),
        (if ∀ p ∈ Sstar x s, ¬ ((p : ℤ) ∣ Lform Q b s i (t : ℤ))
         then (sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) (t : ℤ)) ^ 2 else 0) ≤
      (8 * CaConst ^ 2 * Real.exp (-uParam x) +
        8 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) *
        (Aval x s) ^ (m + 1) + (DParam x : ℝ) ^ 3 / (TParam x : ℝ) := by
  -- Swap `i` with `Fin.last m`
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i (Fin.last m)
  let s' : Fin (m + 1) → ℤ := s ∘ σ
  have hSstar_eq : Sstar x s' = Sstar x s := Sstar_comp_equiv x s σ
  have hPstar_eq : Pstar x s' = Pstar x s := Pstar_comp_equiv x s σ
  have hBstar_eq : Bstar x s' = Bstar x s := Bstar_comp_equiv x s σ
  have haCoeff_eq : aCoeff x s' = aCoeff x s := aCoeff_comp_equiv x s σ
  have hAval_eq : Aval x s' = Aval x s := by unfold Aval; rw [hPstar_eq, haCoeff_eq]
  have hL_eq : ∀ t : ℤ, Lform Q b s i t = Lform Q b s' (Fin.last m) t := by
    intro t; simp [Lform, s', σ]
  have hR_eq : ∀ t : ℤ,
      sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) t =
      sieveForm Q b le_rfl s' (Pstar x s') (DParam x) (cR x s') t := fun t =>
    (sieveForm_cR_comp_equiv s σ t).symm
  -- Rewrite goal in terms of `s'` and `Fin.last m`, then dominate by `F_{cLast}`
  have hdom : ∀ t : ℕ,
      (if ∀ p ∈ Sstar x s, ¬ ((p : ℤ) ∣ Lform Q b s i (t : ℤ))
       then (sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) (t : ℤ)) ^ 2 else 0) ≤
      (sieveForm Q b (Nat.le_succ m) s' (Pstar x s') (DParam x) (cLast x s') (t : ℤ)) ^ 2 := by
    intro t
    split_ifs with h
    · have h' : ∀ p ∈ Sstar x s', ¬ ((p : ℤ) ∣ Lform Q b s' (Fin.last m) (t : ℤ)) := by
        intro p hp; rw [← hL_eq]; exact h p (hSstar_eq ▸ hp)
      rw [hR_eq, sieveForm_eq_cLast_of_uncovered h']
    · exact sq_nonneg _
  have hT_nn : 0 ≤ 1 / (TParam x : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hstep_dom : (1 / (TParam x : ℝ)) * ∑ t ∈ Finset.Icc 1 (TParam x),
        (if ∀ p ∈ Sstar x s, ¬ ((p : ℤ) ∣ Lform Q b s i (t : ℤ))
         then (sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) (t : ℤ)) ^ 2 else 0) ≤
      (1 / (TParam x : ℝ)) * ∑ t ∈ Finset.Icc 1 (TParam x),
        (sieveForm Q b (Nat.le_succ m) s' (Pstar x s') (DParam x) (cLast x s') (t : ℤ)) ^ 2 :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hdom t) hT_nn
  -- Check `|cLast x s' r'| ≤ 1` for `r' ∈ Dtuples`
  have hcLast_bd : ∀ r' ∈ Dtuples (Pstar x s') (DParam x) m, |cLast x s' r'| ≤ 1 := by
    intro r' hr'
    have hrm := Finset.mem_filter.mp hr'
    have hr'_dvd : ∀ l, r' l ∣ Pstar x s' := fun l =>
      Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hrm.1 l)
    have hv_dvd : (∏ l : Fin m, r' l) ∣ Pstar x s' :=
      dvd_prod_of_pairwise_coprime Finset.univ r' (fun l _ => hr'_dvd l) (fun l _ l' _ h => hrm.2.1 h)
    have heps := epsTail_bounds hz3 hy4 hv_dvd hrm.2.2 hsum_hi (hBstar_eq.symm ▸ hBlo)
    unfold cLast
    rw [abs_mul, abs_of_nonneg heps.1, Finset.abs_prod]
    have hprod_le1 : ∏ l : Fin m, |aCoeff x s' (r' l)| ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ =>
        abs_aCoeff_le_one (Fintype.mem_piFinset.mp hrm.1 l) (hBstar_eq.symm ▸ hBlo) hbl hx
    exact (mul_le_mul_of_nonneg_left hprod_le1 heps.1).trans (by simpa using heps.2.1)
  have hQP' : Nat.Coprime Q (Pstar x s') := hPstar_eq.symm ▸ hQP
  have hfin := abs_le.mp (finite_average_sq_error (hj := Nat.le_succ m) (b := b) (c := cLast x s')
    hx hk hD1 hT1 hQP' hcLast_bd)
  have hgram := abs_le.mp (gram_estimate (hj := Nat.le_succ m) (b := b) (c := cLast x s')
    hz3 hD1 hQP' hsmall)
  have hdiag_nn : 0 ≤ diagForm (Pstar x s') (DParam x) m (cLast x s') := by
    unfold diagForm
    exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hdiag_up := diagForm_cLast_upper (s := s') hk_eta hz3 hy4 hD1 hlogD_lo hsum_hi
    (hBstar_eq.symm ▸ hBlo) (hAval_eq.symm ▸ hAval1)
  rw [hAval_eq] at hdiag_up
  have hE_le : E_avg (Pstar x s') (fun t =>
      (sieveForm Q b (Nat.le_succ m) s' (Pstar x s') (DParam x) (cLast x s') t) ^ 2) ≤
      4 * diagForm (Pstar x s') (DParam x) m (cLast x s') := by
    have h1 : 3 * (((m + 1 : ℕ) : ℝ) * Real.log (DParam x : ℝ) / (zParam x : ℝ)) *
        diagForm (Pstar x s') (DParam x) m (cLast x s') ≤
        3 * diagForm (Pstar x s') (DParam x) m (cLast x s') := by
      have := mul_le_mul_of_nonneg_right hsmall hdiag_nn
      linarith
    linarith [hgram.2]
  have h4diag : 4 * diagForm (Pstar x s') (DParam x) m (cLast x s') ≤
      (8 * CaConst ^ 2 * Real.exp (-uParam x) +
        8 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) *
        (Aval x s) ^ (m + 1) := by
    linarith [hdiag_up]
  linarith [hstep_dom, hfin.2, hE_le, h4diag]

/- ### Lemma 3.1: Large Shift Lemma -/

/-- Helper: lower bound `(1/2) * A^{m+1} ≤ S1` inside Lemma 3.1. -/
lemma large_shift_S1_lower {x m Q : ℕ} {b : ℤ} {s : Fin (m + 1) → ℤ}
    (hx2 : 2 ≤ x) (hk_le_x : m + 1 ≤ x) (hk_eta : ((m + 1 : ℕ) : ℝ) ≤ ηConst * (x : ℝ))
    (hz3 : 3 ≤ zParam x) (hzy : zParam x ≤ yParam x) (hy4 : 4 ≤ yParam x)
    (hD1 : 1 ≤ DParam x) (hT1 : 1 ≤ TParam x)
    (hlogD_lo : (x : ℝ) / 5 ≤ Real.log (DParam x : ℝ))
    (hsum_hi : ∑ p ∈ S0 x, (1 : ℝ) / p ≤ 6 * Real.log (x : ℝ))
    (hBlo : bLo ≤ Bstar x s) (hbl : 1 ≤ bLo * (6 * Real.log (x : ℝ)))
    (hAval1 : 1 ≤ Aval x s) (hQP : Nat.Coprime Q (Pstar x s))
    (he1_x : CdivConst ^ 2 * ((1 : ℝ) / (x : ℝ) ^ 4) ≤ 1 / 16)
    (hexp_u_small : Real.exp (-uParam x) ≤ 1 / 16)
    (hD3T_1 : (DParam x : ℝ) ^ 3 / (TParam x : ℝ) ≤ 1 / 16)
    (hsmall_bound : ((m + 1 : ℕ) : ℝ) * Real.log (DParam x : ℝ) / (zParam x : ℝ) ≤ 1 / 48) :
    (1 / 2 : ℝ) * (Aval x s) ^ (m + 1) ≤
      (1 / (TParam x : ℝ)) * ∑ t ∈ Finset.Icc 1 (TParam x),
        (sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) (t : ℤ)) ^ 2 := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hk_real_le_x : ((m + 1 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hk_le_x
  have hAval_pow1 : 1 ≤ (Aval x s) ^ (m + 1) := one_le_pow₀ hAval1
  have hz_eq : (zParam x : ℝ) = (x : ℝ) ^ 6 := by simp [zParam]
  have hsmall : ((m + 1 : ℕ) : ℝ) * Real.log (DParam x : ℝ) / (zParam x : ℝ) ≤ 1 := by linarith
  have hdiag_lo := diagForm_cR_lower hx2 hk_eta hz3 hzy hy4 hD1 hlogD_lo hsum_hi hBlo hbl hAval1
  have hkcdiv : ((m + 1 : ℕ) : ℝ) ^ 2 * CdivConst ^ 2 / (zParam x : ℝ) ≤ 1 / 16 := by
    rw [hz_eq]
    calc ((m + 1 : ℕ) : ℝ) ^ 2 * CdivConst ^ 2 / (x : ℝ) ^ 6
      _ ≤ (x : ℝ) ^ 2 * CdivConst ^ 2 / (x : ℝ) ^ 6 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk_real_le_x 2) (sq_nonneg _))
            (pow_nonneg hx_pos.le 6)
      _ = CdivConst ^ 2 * (1 / (x : ℝ) ^ 4) := by field_simp [hx_pos.ne']
      _ ≤ 1 / 16 := he1_x
  have hdiag_34 : (3 / 4 : ℝ) * (Aval x s) ^ (m + 1) ≤ diagForm (Pstar x s) (DParam x) (m + 1) (cR x s) := by
    have : (3 / 4 : ℝ) ≤ 1 - Real.exp (-uParam x) - ((m + 1 : ℕ) : ℝ) ^ 2 * CdivConst ^ 2 / (zParam x : ℝ) := by
      linarith
    exact (mul_le_mul_of_nonneg_right this (by linarith)).trans hdiag_lo
  have hgram := abs_le.mp (gram_estimate (hj := le_rfl) (b := b) (c := cR x s) hz3 hD1 hQP hsmall)
  have hfin := abs_le.mp (finite_average_sq_error (hj := le_rfl) (b := b) (c := cR x s) hx2 hk_le_x hD1 hT1 hQP
    (fun r hr => abs_cR_le_one hr hBlo hbl hx2))
  have hdiag_nn : 0 ≤ diagForm (Pstar x s) (DParam x) (m + 1) (cR x s) := by linarith
  have hE_lo : (15 / 16 : ℝ) * diagForm (Pstar x s) (DParam x) (m + 1) (cR x s) ≤
      E_avg (Pstar x s) (fun t => (sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) t) ^ 2) := by
    have h1 : 3 * (((m + 1 : ℕ) : ℝ) * Real.log (DParam x : ℝ) / (zParam x : ℝ)) *
        diagForm (Pstar x s) (DParam x) (m + 1) (cR x s) ≤
        (1 / 16 : ℝ) * diagForm (Pstar x s) (DParam x) (m + 1) (cR x s) := by
      have := mul_le_mul_of_nonneg_right hsmall_bound hdiag_nn
      linarith
    linarith [hgram.1]
  have hS1_step : (15 / 16 : ℝ) * ((3 / 4 : ℝ) * (Aval x s) ^ (m + 1)) - 1 / 16 ≤
      (1 / (TParam x : ℝ)) * ∑ t ∈ Finset.Icc 1 (TParam x),
        (sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) (t : ℤ)) ^ 2 := by
    linarith [hfin.1, hE_lo, hdiag_34, hD3T_1]
  linarith [hAval_pow1]

/-- Helper: fixed-`x` core of Radomskii's Lemma 3.1 (`large_shift_lemma`). -/
lemma large_shift_of_good {x k Q : ℕ} {b : ℤ} {s : Fin k → ℤ}
    (hx3000 : 3000 ≤ x) (hlog10 : (10 : ℝ) ≤ Real.log (x : ℝ))
    (hD3T_x : (2 : ℝ) * (x : ℝ) * Real.exp (-(x : ℝ) / 4) ≤ 1 / 16)
    (he1_x : CdivConst ^ 2 * ((1 : ℝ) / (x : ℝ) ^ 4) ≤ 1 / 16)
    (he2_x : (8 * CdivConst ^ 2 / 16) * ((1 : ℝ) / (x : ℝ) ^ 9) ≤ 1 / 16)
    (he3_x : (8 * CaConst ^ 2 + 1) * ((1 : ℝ) / (x : ℝ)) ≤ 1 / 16)
    (hx2 : 2 ≤ x) (hz3 : 3 ≤ zParam x) (hzy : zParam x ≤ yParam x) (hy4 : 4 ≤ yParam x)
    (hlogy_hi : Real.log (yParam x : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 5)
    (hlogD_lo : (x : ℝ) / 5 ≤ Real.log (DParam x : ℝ))
    (hlogD_hi : Real.log (DParam x : ℝ) ≤ (x : ℝ) / 4)
    (hT_lo : (1 / 2 : ℝ) * Real.exp (x : ℝ) ≤ (TParam x : ℝ))
    (hD1 : 1 ≤ DParam x) (hT1 : 1 ≤ TParam x)
    (hu_lo : (Real.log (x : ℝ)) ^ 5 / 5 ≤ uParam x)
    (hsum_lo : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ ∑ p ∈ S0 x, (1 : ℝ) / p)
    (hsum_hi : ∑ p ∈ S0 x, (1 : ℝ) / p ≤ 6 * Real.log (x : ℝ))
    (hexp_small : Real.exp 42 / (x : ℝ) ^ 2 ≤ Real.exp (-42) / 192)
    (hbl : 1 ≤ bLo * (6 * Real.log (x : ℝ)))
    (hk_eta : (k : ℝ) ≤ ηConst * (x : ℝ))
    (hs_inj : Function.Injective s)
    (hs_bd : ∀ i, |(s i : ℝ)| ≤ Real.exp (3 * (x : ℝ)))
    (hQP : Nat.Coprime Q (Pstar x s)) :
    ∃ t ∈ Finset.Icc 1 (TParam x),
      ∀ i : Fin k, ∃ p ∈ Sstar x s, (p : ℤ) ∣ Lform Q b s i (t : ℤ) := by
  cases k with
  | zero =>
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩, fun i => Fin.elim0 i⟩
  | succ m =>
    have hx3 : 3 ≤ x := by omega
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hk_le_x : m + 1 ≤ x := by
      have : ((m + 1 : ℕ) : ℝ) ≤ (x : ℝ) := by
        have := mul_le_mul_of_nonneg_right ηConst_le_half hx_pos.le
        linarith
      exact_mod_cast this
    have hk_real_le_x : ((m + 1 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hk_le_x
    have hBstar := Bstar_bounds hx3 hk_le_x hz3 hzy hlogy_hi hsum_lo hsum_hi hexp_small hs_inj hs_bd
    have hAval := Aval_bounds hx2 hz3 hzy hsum_lo hsum_hi hBstar.1
    have hAval_pow1 : 1 ≤ (Aval x s) ^ (m + 1) := one_le_pow₀ hAval.1
    have hz_eq : (zParam x : ℝ) = (x : ℝ) ^ 6 := by simp [zParam]
    have hlogD_nn : 0 ≤ Real.log (DParam x : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
    have hsmall_bound : ((m + 1 : ℕ) : ℝ) * Real.log (DParam x : ℝ) / (zParam x : ℝ) ≤ 1 / 48 := by
      rw [hz_eq]
      calc ((m + 1 : ℕ) : ℝ) * Real.log (DParam x : ℝ) / (x : ℝ) ^ 6
        _ ≤ (x : ℝ) * ((x : ℝ) / 4) / (x : ℝ) ^ 6 :=
            div_le_div_of_nonneg_right
              (mul_le_mul hk_real_le_x hlogD_hi hlogD_nn hx_pos.le) (pow_nonneg hx_pos.le 6)
        _ = 1 / (4 * (x : ℝ) ^ 4) := by field_simp [hx_pos.ne']
        _ ≤ 1 / 48 := by
            refine one_div_le_one_div_of_le (by norm_num) ?_
            have : (3000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx3000
            have : (3000 : ℝ) ^ 4 ≤ (x : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) this 4
            linarith
    have hsmall : ((m + 1 : ℕ) : ℝ) * Real.log (DParam x : ℝ) / (zParam x : ℝ) ≤ 1 := by linarith
    have hexp_u_le : Real.exp (-uParam x) ≤ (1 : ℝ) / (x : ℝ) ^ 2 := by
      have hu2 : 2 * Real.log (x : ℝ) ≤ uParam x := by
        have h1 : (10 : ℝ) ^ 4 ≤ (Real.log (x : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hlog10 4
        have h2 : 10 * Real.log (x : ℝ) ≤ (Real.log (x : ℝ)) ^ 5 := by
          have : (Real.log (x : ℝ)) ^ 5 = (Real.log (x : ℝ)) ^ 4 * Real.log (x : ℝ) := by ring
          rw [this]
          calc 10 * Real.log (x : ℝ)
            _ ≤ (10 : ℝ) ^ 4 * Real.log (x : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
            _ ≤ (Real.log (x : ℝ)) ^ 4 * Real.log (x : ℝ) := mul_le_mul_of_nonneg_right h1 (by linarith)
        linarith
      calc Real.exp (-uParam x)
        _ ≤ Real.exp (-(2 * Real.log (x : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (1 : ℝ) / (x : ℝ) ^ 2 := by
            rw [Real.exp_neg, one_div, show 2 * Real.log (x : ℝ) = ((2 : ℕ) : ℝ) * Real.log (x : ℝ) by norm_num,
                Real.exp_nat_mul, Real.exp_log hx_pos]
    have h_k_exp_u : ((m + 1 : ℕ) : ℝ) * Real.exp (-uParam x) ≤ 1 / (x : ℝ) := by
      calc ((m + 1 : ℕ) : ℝ) * Real.exp (-uParam x)
        _ ≤ (x : ℝ) * ((1 : ℝ) / (x : ℝ) ^ 2) :=
            mul_le_mul hk_real_le_x hexp_u_le (Real.exp_pos _).le hx_pos.le
        _ = 1 / (x : ℝ) := by field_simp [hx_pos.ne']
    have hexp_u_small : Real.exp (-uParam x) ≤ 1 / 16 := by
      have hx3000_r : (3000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx3000
      have hx_le_sq : (x : ℝ) ≤ (x : ℝ) ^ 2 := by
        calc (x : ℝ) = (x : ℝ) * 1 := (mul_one _).symm
          _ ≤ (x : ℝ) * (x : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hx_pos.le
          _ = (x : ℝ) ^ 2 := (sq _).symm
      calc Real.exp (-uParam x)
        _ ≤ 1 / (x : ℝ) ^ 2 := hexp_u_le
        _ ≤ 1 / (x : ℝ) := one_div_le_one_div_of_le hx_pos hx_le_sq
        _ ≤ 1 / 3000 := one_div_le_one_div_of_le (by norm_num) hx3000_r
        _ ≤ 1 / 16 := by norm_num
    have hD3T_k : ((m + 1 : ℕ) : ℝ) * ((DParam x : ℝ) ^ 3 / (TParam x : ℝ)) ≤ 1 / 16 := by
      have hD_le : (DParam x : ℝ) ≤ Real.exp ((x : ℝ) / 4) := by
        unfold DParam
        exact Nat.floor_le (Real.exp_pos _).le
      have hD3_le : (DParam x : ℝ) ^ 3 ≤ Real.exp (3 * (x : ℝ) / 4) := by
        calc (DParam x : ℝ) ^ 3
          _ ≤ (Real.exp ((x : ℝ) / 4)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le 3
          _ = Real.exp (((3 : ℕ) : ℝ) * ((x : ℝ) / 4)) := (Real.exp_nat_mul _ 3).symm
          _ = Real.exp (3 * (x : ℝ) / 4) := by congr 1; push_cast; ring
      have hdiv_le : (DParam x : ℝ) ^ 3 / (TParam x : ℝ) ≤ 2 * Real.exp (-(x : ℝ) / 4) := by
        calc (DParam x : ℝ) ^ 3 / (TParam x : ℝ)
          _ ≤ Real.exp (3 * (x : ℝ) / 4) / ((1 / 2 : ℝ) * Real.exp (x : ℝ)) :=
              div_le_div₀ (Real.exp_pos _).le hD3_le
                (mul_pos (by norm_num) (Real.exp_pos _)) hT_lo
          _ = 2 * Real.exp (-(x : ℝ) / 4) := by
              rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg]
              have : Real.exp (3 * (x : ℝ) / 4) * ((1 / 2 : ℝ)⁻¹ * Real.exp (-(x : ℝ))) =
                  2 * (Real.exp (3 * (x : ℝ) / 4) * Real.exp (-(x : ℝ))) := by ring
              rw [this, ← Real.exp_add]
              congr 2; ring
      calc ((m + 1 : ℕ) : ℝ) * ((DParam x : ℝ) ^ 3 / (TParam x : ℝ))
        _ ≤ (x : ℝ) * (2 * Real.exp (-(x : ℝ) / 4)) :=
            mul_le_mul hk_real_le_x hdiv_le
              (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (Nat.cast_nonneg _)) hx_pos.le
        _ = 2 * (x : ℝ) * Real.exp (-(x : ℝ) / 4) := by ring
        _ ≤ 1 / 16 := hD3T_x
    have hD3T_1 : (DParam x : ℝ) ^ 3 / (TParam x : ℝ) ≤ 1 / 16 := by
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos m)
      have hnn : 0 ≤ (DParam x : ℝ) ^ 3 / (TParam x : ℝ) :=
        div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (Nat.cast_nonneg _)
      exact (le_mul_of_one_le_left hnn h1).trans hD3T_k
    set S1 := (1 / (TParam x : ℝ)) * ∑ t ∈ Finset.Icc 1 (TParam x),
      (sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) (t : ℤ)) ^ 2
    have hS1_lo : (1 / 2 : ℝ) * (Aval x s) ^ (m + 1) ≤ S1 :=
      large_shift_S1_lower hx2 hk_le_x hk_eta hz3 hzy hy4 hD1 hT1 hlogD_lo hsum_hi
        hBstar.1 hbl hAval.1 hQP he1_x hexp_u_small hD3T_1 hsmall_bound
    set S2 := ∑ i : Fin (m + 1), (1 / (TParam x : ℝ)) * ∑ t ∈ Finset.Icc 1 (TParam x),
      (if ∀ p ∈ Sstar x s, ¬ ((p : ℤ) ∣ Lform Q b s i (t : ℤ))
       then (sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) (t : ℤ)) ^ 2 else 0)
    have hS2_hi : S2 ≤ (1 / 4 : ℝ) * (Aval x s) ^ (m + 1) := by
      have hsum_bd : S2 ≤ ((m + 1 : ℕ) : ℝ) *
          ((8 * CaConst ^ 2 * Real.exp (-uParam x) +
            8 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) *
            (Aval x s) ^ (m + 1) + (DParam x : ℝ) ^ 3 / (TParam x : ℝ)) := by
        calc S2
          _ ≤ ∑ _i : Fin (m + 1),
                ((8 * CaConst ^ 2 * Real.exp (-uParam x) +
                  8 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) *
                  (Aval x s) ^ (m + 1) + (DParam x : ℝ) ^ 3 / (TParam x : ℝ)) :=
              Finset.sum_le_sum fun i _ => uncovered_coord_upper i hx2 hk_le_x hk_eta hz3 hy4 hD1 hT1
                hlogD_lo hsum_hi hBstar.1 hbl hAval.1 hQP hsmall
          _ = ((m + 1 : ℕ) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hterm1 : ((m + 1 : ℕ) : ℝ) * (8 * CaConst ^ 2 * Real.exp (-uParam x)) ≤ 1 / 16 := by
        calc ((m + 1 : ℕ) : ℝ) * (8 * CaConst ^ 2 * Real.exp (-uParam x))
          _ = 8 * CaConst ^ 2 * (((m + 1 : ℕ) : ℝ) * Real.exp (-uParam x)) := by ring
          _ ≤ 8 * CaConst ^ 2 * (1 / (x : ℝ)) :=
              mul_le_mul_of_nonneg_left h_k_exp_u (mul_nonneg (by norm_num) (sq_nonneg _))
          _ ≤ (8 * CaConst ^ 2 + 1) * (1 / (x : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_nonneg zero_le_one hx_pos.le)
          _ ≤ 1 / 16 := he3_x
      have hterm2 : ((m + 1 : ℕ) : ℝ) * (8 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) ≤ 1 / 16 := by
        rw [hz_eq]
        have hratio_le : Real.log (DParam x : ℝ) / (x : ℝ) ^ 6 ≤ (x : ℝ) / 4 / (x : ℝ) ^ 6 :=
          div_le_div_of_nonneg_right hlogD_hi (pow_nonneg hx_pos.le 6)
        have hsq_le : (Real.log (DParam x : ℝ) / (x : ℝ) ^ 6) ^ 2 ≤ ((x : ℝ) / 4 / (x : ℝ) ^ 6) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hlogD_nn (pow_nonneg hx_pos.le 6)) hratio_le 2
        calc ((m + 1 : ℕ) : ℝ) * (8 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (x : ℝ) ^ 6) ^ 2)
          _ ≤ (x : ℝ) * (8 * CdivConst ^ 2 * ((x : ℝ) / 4 / (x : ℝ) ^ 6) ^ 2) :=
              mul_le_mul hk_real_le_x
                (mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (by norm_num) (sq_nonneg _)))
                (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) hx_pos.le
          _ = (8 * CdivConst ^ 2 / 16) * (1 / (x : ℝ) ^ 9) := by field_simp [hx_pos.ne']; norm_num
          _ ≤ 1 / 16 := he2_x
      have hcoef : ((m + 1 : ℕ) : ℝ) *
          (8 * CaConst ^ 2 * Real.exp (-uParam x) +
            8 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) ≤ 1 / 8 := by
        linarith
      have hprod_le : (((m + 1 : ℕ) : ℝ) *
          (8 * CaConst ^ 2 * Real.exp (-uParam x) +
            8 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2)) *
          (Aval x s) ^ (m + 1) ≤ (1 / 8 : ℝ) * (Aval x s) ^ (m + 1) :=
        mul_le_mul_of_nonneg_right hcoef (by linarith)
      have hrew : ((m + 1 : ℕ) : ℝ) *
          ((8 * CaConst ^ 2 * Real.exp (-uParam x) +
            8 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2) *
            (Aval x s) ^ (m + 1) + (DParam x : ℝ) ^ 3 / (TParam x : ℝ)) =
          (((m + 1 : ℕ) : ℝ) *
            (8 * CaConst ^ 2 * Real.exp (-uParam x) +
              8 * CdivConst ^ 2 * (Real.log (DParam x : ℝ) / (zParam x : ℝ)) ^ 2)) *
            (Aval x s) ^ (m + 1) +
          ((m + 1 : ℕ) : ℝ) * ((DParam x : ℝ) ^ 3 / (TParam x : ℝ)) := by ring
      linarith [hsum_bd, hrew, hprod_le, hD3T_k, hAval_pow1]
    by_contra hno
    push Not at hno
    have hS1_le_S2 : S1 ≤ S2 := by
      have hT_nn : 0 ≤ 1 / (TParam x : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
      have hS2_swap : S2 = (1 / (TParam x : ℝ)) * ∑ t ∈ Finset.Icc 1 (TParam x),
          ∑ i : Fin (m + 1),
            (if ∀ p ∈ Sstar x s, ¬ ((p : ℤ) ∣ Lform Q b s i (t : ℤ))
             then (sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) (t : ℤ)) ^ 2 else 0) := by
        simp only [S2, ← Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
      rw [hS2_swap]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) hT_nn
      obtain ⟨i0, hi0⟩ := hno t ht
      calc (sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) (t : ℤ)) ^ 2
        _ = (if ∀ p ∈ Sstar x s, ¬ ((p : ℤ) ∣ Lform Q b s i0 (t : ℤ))
             then (sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) (t : ℤ)) ^ 2 else 0) :=
            (ite_eq_left hi0).symm
        _ ≤ ∑ i : Fin (m + 1),
              (if ∀ p ∈ Sstar x s, ¬ ((p : ℤ) ∣ Lform Q b s i (t : ℤ))
               then (sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) (t : ℤ)) ^ 2 else 0) :=
            Finset.single_le_sum (f := fun i =>
              if ∀ p ∈ Sstar x s, ¬ ((p : ℤ) ∣ Lform Q b s i (t : ℤ))
              then (sieveForm Q b le_rfl s (Pstar x s) (DParam x) (cR x s) (t : ℤ)) ^ 2 else 0)
              (fun i _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) (Finset.mem_univ i0)
    linarith [hS1_lo, hS2_hi, hAval_pow1]

/-- Radomskii Lemma 3.1: for sufficiently large `x`, any injective `s : Fin k → ℤ` with
`k ≤ η * x`, `|s_i| ≤ exp(3x)`, and `gcd(Q, P*(x, s)) = 1` admits a shift `t ∈ [1, T(x)]`
such that every linear form `b + Q * t + s_i` is divisible by some prime `p ∈ S*(x, s)`. -/
theorem large_shift_lemma :
    ∀ᶠ x : ℕ in atTop,
      ∀ {k Q : ℕ} {b : ℤ} {s : Fin k → ℤ},
        (k : ℝ) ≤ ηConst * (x : ℝ) →
        Function.Injective s →
        (∀ i, |(s i : ℝ)| ≤ Real.exp (3 * (x : ℝ))) →
        Nat.Coprime Q (Pstar x s) →
        ∃ t ∈ Finset.Icc 1 (TParam x),
          ∀ i : Fin k, ∃ p ∈ Sstar x s, (p : ℤ) ∣ Lform Q b s i (t : ℤ) := by
  have hinvx4 : Tendsto (fun x : ℕ => (1 : ℝ) / (x : ℝ) ^ 4) atTop (nhds 0) := by
    have : Tendsto (fun x : ℕ => (x : ℝ) ^ 4) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop this
  have hinvx9 : Tendsto (fun x : ℕ => (1 : ℝ) / (x : ℝ) ^ 9) atTop (nhds 0) := by
    have : Tendsto (fun x : ℕ => (x : ℝ) ^ 9) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 9 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop this
  have hlog_inf : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ge10 : ∀ᶠ x : ℕ in atTop, (10 : ℝ) ≤ Real.log (x : ℝ) :=
    hlog_inf.eventually (eventually_ge_atTop 10)
  have hinvx : Tendsto (fun x : ℕ => (1 : ℝ) / (x : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hD3T : ∀ᶠ x : ℕ in atTop, (2 : ℝ) * (x : ℝ) * Real.exp (-(x : ℝ) / 4) ≤ 1 / 16 := by
    filter_upwards [eventually_ge_atTop 3000] with x hx
    have hx_r : (3000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have h1 : (x : ℝ) / 8 + 1 ≤ Real.exp ((x : ℝ) / 8) := Real.add_one_le_exp _
    have h2 : ((x : ℝ) / 8) ^ 2 ≤ Real.exp ((x : ℝ) / 4) := by
      have : (x : ℝ) / 4 = (x : ℝ) / 8 + (x : ℝ) / 8 := by ring
      rw [this, Real.exp_add, sq]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (Real.exp_pos _).le
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have : 2 * (x : ℝ) ≤ (1 / 16 : ℝ) * ((x : ℝ) / 8) ^ 2 := by nlinarith
    nlinarith
  have he1 : ∀ᶠ x : ℕ in atTop,
      CdivConst ^ 2 * ((1 : ℝ) / (x : ℝ) ^ 4) ≤ 1 / 16 := by
    have ht : Tendsto (fun x : ℕ => CdivConst ^ 2 * ((1 : ℝ) / (x : ℝ) ^ 4)) atTop (nhds 0) := by
      simpa using hinvx4.const_mul (CdivConst ^ 2)
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with x hx
    exact hx.le
  have he2 : ∀ᶠ x : ℕ in atTop,
      (8 * CdivConst ^ 2 / 16) * ((1 : ℝ) / (x : ℝ) ^ 9) ≤ 1 / 16 := by
    have ht : Tendsto (fun x : ℕ => (8 * CdivConst ^ 2 / 16) * ((1 : ℝ) / (x : ℝ) ^ 9)) atTop (nhds 0) := by
      simpa using hinvx9.const_mul (8 * CdivConst ^ 2 / 16)
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with x hx
    exact hx.le
  have he3 : ∀ᶠ x : ℕ in atTop,
      (8 * CaConst ^ 2 + 1) * ((1 : ℝ) / (x : ℝ)) ≤ 1 / 16 := by
    have ht : Tendsto (fun x : ℕ => (8 * CaConst ^ 2 + 1) * ((1 : ℝ) / (x : ℝ))) atTop (nhds 0) := by
      simpa using hinvx.const_mul (8 * CaConst ^ 2 + 1)
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with x hx
    exact hx.le
  filter_upwards [params_eventually_good, eventually_ge_atTop 3000, hlog_ge10, hD3T, he1, he2, he3] with
    x hgood hx3000 hlog10 hD3T_x he1_x he2_x he3_x
  rcases hgood with ⟨hx2, hz3, _hx_lt_z, hzy, hy4, _hlogy_lo, hlogy_hi, hlogD_lo, hlogD_hi,
    hT_lo, hD1, hT1, hu_lo, hsum_lo, hsum_hi, hexp_small, hbl⟩
  intro k Q b s hk_eta hs_inj hs_bd hQP
  exact large_shift_of_good hx3000 hlog10 hD3T_x he1_x he2_x he3_x hx2 hz3 hzy hy4 hlogy_hi
    hlogD_lo hlogD_hi hT_lo hD1 hT1 hu_lo hsum_lo hsum_hi hexp_small hbl hk_eta hs_inj hs_bd hQP

end Sec5


section Sec6

open scoped Nat Classical
open Filter Finset Real

/-- Pigeonhole gap lemma: if `(L, R)` contains at most `n` elements of `A`, then `(L, R)`
contains an `A`-free open subinterval `(u, v)` with `R - L ≤ (n + 1) * (v - u)`. -/
lemma exists_empty_gap (A : Set ℕ) :
    ∀ (n L R : ℕ), L < R → ((Finset.Ioo L R).filter (· ∈ A)).card ≤ n →
      ∃ u v : ℕ, L ≤ u ∧ u < v ∧ v ≤ R ∧
        (∀ a ∈ A, ¬ (u < a ∧ a < v)) ∧ R - L ≤ (n + 1) * (v - u) := by
  intro n
  induction n with
  | zero =>
    intro L R hLR hcard
    have hempty : (Finset.Ioo L R).filter (· ∈ A) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨L, R, le_rfl, hLR, le_rfl, ?_, by simp⟩
    intro a ha ⟨hLa, haR⟩
    have hmem : a ∈ (Finset.Ioo L R).filter (· ∈ A) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hLa, haR⟩, ha⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty a hmem
  | succ n ih =>
    intro L R hLR hcard
    set S := (Finset.Ioo L R).filter (· ∈ A)
    by_cases hne : S.Nonempty
    · set m := S.min' hne
      have hm_mem : m ∈ S := Finset.min'_mem S hne
      have hm_Ioo := Finset.mem_Ioo.mp (Finset.mem_filter.mp hm_mem).1
      have hLm : L < m := hm_Ioo.1
      have hmR : m < R := hm_Ioo.2
      have hleft_empty : ∀ a ∈ A, ¬ (L < a ∧ a < m) := by
        intro a ha ⟨hLa, ham⟩
        have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hLa, ham.trans hmR⟩, ha⟩
        have hma : m ≤ a := Finset.min'_le S a haS
        omega
      have hsub : (Finset.Ioo m R).filter (· ∈ A) ⊆ S.erase m := by
        intro a ha
        have ham := Finset.mem_filter.mp ha
        have haIoo := Finset.mem_Ioo.mp ham.1
        refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, haIoo.2⟩, ham.2⟩⟩
      have hcard_right : ((Finset.Ioo m R).filter (· ∈ A)).card ≤ n := by
        have h1 : ((Finset.Ioo m R).filter (· ∈ A)).card ≤ (S.erase m).card := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hm_mem] at h1
        omega
      obtain ⟨u', v', hmu', hu'v', hv'R, hempty', hgap'⟩ := ih m R hmR hcard_right
      rcases le_or_gt (v' - u') (m - L) with hle | hlt
      · refine ⟨L, m, le_rfl, hLm, hmR.le, hleft_empty, ?_⟩
        have h1 : (n + 1) * (v' - u') ≤ (n + 1) * (m - L) := Nat.mul_le_mul_left (n + 1) hle
        have h2 : R - L = (m - L) + (R - m) := by omega
        have h3 : (n + 1 + 1) * (m - L) = (m - L) + (n + 1) * (m - L) := by ring
        omega
      · refine ⟨u', v', hLm.le.trans hmu', hu'v', hv'R, hempty', ?_⟩
        have h2 : R - L = (m - L) + (R - m) := by omega
        have h3 : (n + 1 + 1) * (v' - u') = (v' - u') + (n + 1) * (v' - u') := by ring
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨L, R, le_rfl, hLR, le_rfl, ?_, ?_⟩
      · intro a ha ⟨hLa, haR⟩
        have hmem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hLa, haR⟩, ha⟩
        rw [hne] at hmem
        exact Finset.notMem_empty a hmem
      · have : 1 * (R - L) ≤ (n + 1 + 1) * (R - L) := Nat.mul_le_mul_right (R - L) (by omega)
        simpa using this

/-- Averaging over residues mod `Q`: there exists `r ∈ [0, Q)` with at most
`|S| * φ(Q) / Q` elements `a ∈ S` such that `Nat.Coprime (r + Q - a % Q) Q`. -/
lemma exists_good_residue {Q : ℕ} (hQ : 0 < Q) (S : Finset ℕ) :
    ∃ r ∈ Finset.range Q,
      (S.filter (fun a : ℕ => Nat.Coprime (r + Q - a % Q) Q)).card * Q ≤
        S.card * Q.totient := by
  have hsum : ∑ r ∈ Finset.range Q, (S.filter (fun a : ℕ => Nat.Coprime (r + Q - a % Q) Q)).card =
      S.card * Q.totient := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ S,
        ∑ r ∈ Finset.range Q, (if Nat.Coprime (r + Q - a % Q) Q then (1 : ℕ) else 0) =
          Q.totient := by
      intro a _
      have haQ : a % Q < Q := Nat.mod_lt a hQ
      rw [Nat.totient_eq_card_coprime Q, Finset.card_filter]
      refine Finset.sum_bij (fun r _ => (r + Q - a % Q) % Q)
        (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hQ)) ?_ ?_ ?_
      · intro r1 hr1 r2 hr2 hEq
        have hr1' : r1 < Q := Finset.mem_range.mp hr1
        have hr2' : r2 < Q := Finset.mem_range.mp hr2
        have hinv : ∀ r < Q, ((r + Q - a % Q) % Q + a % Q) % Q = r := by
          intro r hr
          rw [Nat.mod_add_mod]
          have : r + Q - a % Q + a % Q = r + Q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        rw [← hinv r1 hr1', ← hinv r2 hr2', hEq]
      · intro s hs
        have hs' : s < Q := Finset.mem_range.mp hs
        refine ⟨(s + a % Q) % Q, Finset.mem_range.mpr (Nat.mod_lt _ hQ), ?_⟩
        have h1 : (s + a % Q) % Q + Q - a % Q =
            (if s + a % Q < Q then s + Q else s) := by
          split_ifs with hlt
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · have hsub : (s + a % Q) % Q = s + a % Q - Q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub]; omega
        rw [h1]
        split_ifs
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hs']
        · exact Nat.mod_eq_of_lt hs'
      · intro r _
        have hcop_iff : Nat.Coprime (r + Q - a % Q) Q ↔ Q.Coprime ((r + Q - a % Q) % Q) := by
          rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm (r + Q - a % Q) Q, Nat.gcd_rec, Nat.gcd_comm]
        exact if_congr hcop_iff rfl rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  by_contra hno
  push Not at hno
  have hlt : ∑ _r ∈ Finset.range Q, S.card * Q.totient <
      ∑ r ∈ Finset.range Q, (S.filter (fun a : ℕ => Nat.Coprime (r + Q - a % Q) Q)).card * Q :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hQ.ne') hno
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.sum_mul, hsum] at hlt
  have heq : Q * (S.card * Q.totient) = S.card * Q.totient * Q := by ring
  exact Nat.lt_irrefl _ (heq ▸ hlt)

/-- Elementary bound `Real.log 4 ≤ 3 / 2`. -/
lemma log_four_le_three_halves : Real.log 4 ≤ (3 : ℝ) / 2 := by
  have hexp_half : (13 : ℝ) / 8 ≤ Real.exp ((1 : ℝ) / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h4_le : (4 : ℝ) ≤ Real.exp ((3 : ℝ) / 2) := by
    have hpow : ((13 : ℝ) / 8) ^ 3 ≤ (Real.exp ((1 : ℝ) / 2)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hexp_half 3
    have hexp3 : (Real.exp ((1 : ℝ) / 2)) ^ 3 = Real.exp ((3 : ℝ) / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1; norm_num
    rw [hexp3] at hpow
    linarith [show (4 : ℝ) ≤ ((13 : ℝ) / 8) ^ 3 by norm_num]
  calc Real.log 4
    _ ≤ Real.log (Real.exp ((3 : ℝ) / 2)) := Real.log_le_log (by norm_num) h4_le
    _ = (3 : ℝ) / 2 := Real.log_exp _

/-- Chebyshev bound on the primorial: `∏_{p ≤ x} p ≤ exp((3/2) * x)`. -/
lemma primorial_le_exp (x : ℕ) :
    ((∏ p ∈ primesIcc x, p : ℕ) : ℝ) ≤ Real.exp ((3 / 2 : ℝ) * (x : ℝ)) := by
  have hQ_pos : 0 < ∏ p ∈ primesIcc x, p := prod_primes_pos (fun _ hp => (mem_primesIcc.mp hp).1)
  have hQ_rpos : (0 : ℝ) < ((∏ p ∈ primesIcc x, p : ℕ) : ℝ) := by exact_mod_cast hQ_pos
  have hlog_Q : Real.log ((∏ p ∈ primesIcc x, p : ℕ) : ℝ) = Chebyshev.theta (x : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (mem_primesIcc.mp hp).1.ne_zero)]
    rw [Chebyshev.theta_eq_sum_Icc]
    simp only [Nat.floor_natCast, primesIcc]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨Nat.zero_le _, h2⟩, hp⟩,
      fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨hp.one_le, h2⟩, hp⟩⟩
  have hlog_le : Real.log ((∏ p ∈ primesIcc x, p : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (x : ℝ) := by
    rw [hlog_Q]
    calc Chebyshev.theta (x : ℝ)
      _ ≤ Real.log 4 * (x : ℝ) := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg x)
      _ ≤ (3 / 2 : ℝ) * (x : ℝ) := mul_le_mul_of_nonneg_right log_four_le_three_halves (Nat.cast_nonneg x)
  calc ((∏ p ∈ primesIcc x, p : ℕ) : ℝ)
    _ = Real.exp (Real.log ((∏ p ∈ primesIcc x, p : ℕ) : ℝ)) := (Real.exp_log hQ_rpos).symm
    _ ≤ Real.exp ((3 / 2 : ℝ) * (x : ℝ)) := Real.exp_le_exp.mpr hlog_le

/-- Mertens' third theorem upper bound on `φ(Q) / Q` for the primorial `Q = ∏_{p ≤ x} p`. -/
lemma totient_primorial_div_le {x : ℕ} (hx : 3 ≤ x) :
    (((∏ p ∈ primesIcc x, p).totient : ℝ) / ((∏ p ∈ primesIcc x, p : ℕ) : ℝ)) ≤
      Real.exp 20 / Real.log (x : ℝ) := by
  have hpr : ∀ p ∈ primesIcc x, p.Prime := fun _ hp => (mem_primesIcc.mp hp).1
  have hphi_prod : (((∏ p ∈ primesIcc x, p).totient : ℝ)) =
      ∏ p ∈ primesIcc x, ((p : ℝ) - 1) := by
    have hm : (((∏ p ∈ primesIcc x, p).totient : ℝ)) = ∏ p ∈ primesIcc x, (p.totient : ℝ) :=
      mult_prod_primes (f := fun n : ℕ => (n.totient : ℝ)) hpr (by simp)
        (fun a b hab => by rw [Nat.totient_mul hab, Nat.cast_mul])
    rw [hm]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.totient_prime (hpr p hp), Nat.cast_sub (hpr p hp).one_le, Nat.cast_one]
  have hratio_eq : (((∏ p ∈ primesIcc x, p).totient : ℝ) / ((∏ p ∈ primesIcc x, p : ℕ) : ℝ)) =
      (∏ p ∈ primesIcc x, (1 - (1 : ℝ) / p)⁻¹)⁻¹ := by
    rw [hphi_prod, Nat.cast_prod, ← Finset.prod_div_distrib, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hpr p hp).ne_zero
    rw [inv_inv]
    field_simp [hp0]
  rw [hratio_eq]
  have hx3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hm3 := (mertens_third_bounds hx3).1
  rw [Nat.floor_natCast] at hm3
  have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hlo_pos : 0 < Real.exp (-20) * Real.log (x : ℝ) := mul_pos (Real.exp_pos _) hlog_pos
  calc (∏ p ∈ primesIcc x, (1 - (1 : ℝ) / p)⁻¹)⁻¹
    _ ≤ (Real.exp (-20) * Real.log (x : ℝ))⁻¹ := inv_anti₀ hlo_pos hm3
    _ = Real.exp 20 / Real.log (x : ℝ) := by
        rw [mul_inv, Real.exp_neg, inv_inv, div_eq_mul_inv]

end Sec6

end Ws86


namespace Erdos32

open scoped Nat
open Filter Set Asymptotics Ws86

open scoped Classical in
theorem erdos_32.variants.log_bound_disproof : ¬ (∃ A : Set ℕ,
    IsAdditiveComplementToPrimes A ∧
    (fun N => (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)) =O[atTop]
      fun N => Real.log N) := by
  rintro ⟨A, hcomp, hbigO⟩
  -- Unpack `IsAdditiveComplementToPrimes A`
  rw [IsAdditiveComplementToPrimes, Filter.eventually_atTop] at hcomp
  rcases hcomp with ⟨N0, hN0⟩
  -- Unpack `=O[atTop]`
  rw [Asymptotics.isBigO_iff] at hbigO
  rcases hbigO with ⟨C, hC_ev⟩
  rw [Filter.eventually_atTop] at hC_ev
  rcases hC_ev with ⟨N1, hN1⟩
  set CA : ℝ := max C 1
  have hCA_ge1 : 1 ≤ CA := le_max_right C 1
  have hCA_pos : 0 < CA := by linarith
  have hA_card : ∀ N : ℕ, max N1 1 ≤ N →
      (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) ≤ CA * Real.log (N : ℝ) := by
    intro N hN
    have h1 := hN1 N (le_of_max_le_left hN)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (le_of_max_le_right hN))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hlog_nn)
  -- Choose a single sufficiently large `x` satisfying all needed conditions simultaneously
  have hlog_inf : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_k : ∀ᶠ x : ℕ in atTop,
      (1 + 3 * CA * (x : ℝ)) * (Real.exp 20 / Real.log (x : ℝ)) ≤ ηConst * (x : ℝ) := by
    have hinv_log : Tendsto (fun x : ℕ => (Real.exp 20 * (1 + 3 * CA)) / Real.log (x : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_inf
    filter_upwards [eventually_ge_atTop 3, hinv_log.eventually (gt_mem_nhds ηConst_pos)] with x hx hlt
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have h1 : 1 + 3 * CA * (x : ℝ) ≤ (1 + 3 * CA) * (x : ℝ) := by nlinarith
    calc (1 + 3 * CA * (x : ℝ)) * (Real.exp 20 / Real.log (x : ℝ))
      _ ≤ ((1 + 3 * CA) * (x : ℝ)) * (Real.exp 20 / Real.log (x : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (Real.exp_pos _).le hlog_pos.le)
      _ = (Real.exp 20 * (1 + 3 * CA) / Real.log (x : ℝ)) * (x : ℝ) := by ring
      _ ≤ ηConst * (x : ℝ) := mul_le_mul_of_nonneg_right hlt.le hx_pos.le
  have hev_gap : ∀ᶠ x : ℕ in atTop,
      (1 + 3 * CA * (x : ℝ)) * (Real.exp ((3 / 2 : ℝ) * (x : ℝ)) * (Real.exp (x : ℝ) + 3) +
        Real.exp ((x : ℝ) / 10) + 2) < (1 / 4 : ℝ) * Real.exp (3 * (x : ℝ)) := by
    -- Elementary: `exp(x / 2) ≥ x^2 / 16`, so `40 * (1 + 3 * CA) * x < exp(x / 2)` for large `x`!
    filter_upwards [eventually_ge_atTop (Nat.ceil (640 * (1 + 3 * CA)) + 100)] with x hx
    have hx_r : 640 * (1 + 3 * CA) + 100 ≤ (x : ℝ) := by
      have hceil : 640 * (1 + 3 * CA) ≤ (Nat.ceil (640 * (1 + 3 * CA)) : ℝ) := Nat.le_ceil _
      have hnat : (Nat.ceil (640 * (1 + 3 * CA)) : ℝ) + 100 ≤ (x : ℝ) := by exact_mod_cast hx
      linarith
    have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith
    have hexp_ge3 : (3 : ℝ) ≤ Real.exp (x : ℝ) := by
      have := Real.add_one_le_exp (x : ℝ); linarith
    have hexp_y_le : Real.exp ((x : ℝ) / 10) ≤ Real.exp ((5 / 2 : ℝ) * (x : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2_le : (2 : ℝ) ≤ Real.exp ((5 / 2 : ℝ) * (x : ℝ)) := by
      have := Real.add_one_le_exp ((5 / 2 : ℝ) * (x : ℝ)); linarith
    have hprod_exp : Real.exp ((3 / 2 : ℝ) * (x : ℝ)) * (Real.exp (x : ℝ) + 3) ≤
        2 * Real.exp ((5 / 2 : ℝ) * (x : ℝ)) := by
      calc Real.exp ((3 / 2 : ℝ) * (x : ℝ)) * (Real.exp (x : ℝ) + 3)
        _ ≤ Real.exp ((3 / 2 : ℝ) * (x : ℝ)) * (2 * Real.exp (x : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = 2 * (Real.exp ((3 / 2 : ℝ) * (x : ℝ)) * Real.exp (x : ℝ)) := by ring
        _ = 2 * Real.exp ((5 / 2 : ℝ) * (x : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
    have hinner : Real.exp ((3 / 2 : ℝ) * (x : ℝ)) * (Real.exp (x : ℝ) + 3) +
        Real.exp ((x : ℝ) / 10) + 2 ≤ 4 * Real.exp ((5 / 2 : ℝ) * (x : ℝ)) := by
      linarith
    have hcoeff : 1 + 3 * CA * (x : ℝ) ≤ (1 + 3 * CA) * (x : ℝ) := by nlinarith
    have hexp_half : (x : ℝ) ^ 2 / 16 ≤ Real.exp ((x : ℝ) / 2) := by
      have h1 : (x : ℝ) / 4 ≤ Real.exp ((x : ℝ) / 4) := by
        have := Real.add_one_le_exp ((x : ℝ) / 4); linarith
      have h2 : ((x : ℝ) / 4) ^ 2 ≤ (Real.exp ((x : ℝ) / 4)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) h1 2
      have h3 : (Real.exp ((x : ℝ) / 4)) ^ 2 = Real.exp ((x : ℝ) / 2) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      linarith [show ((x : ℝ) / 4) ^ 2 = (x : ℝ) ^ 2 / 16 by ring]
    have hstrict : 16 * (1 + 3 * CA) * (x : ℝ) < Real.exp ((x : ℝ) / 2) := by
      have h1 : 16 * (1 + 3 * CA) * (x : ℝ) < (x : ℝ) ^ 2 / 16 := by nlinarith
      linarith
    have hsplit : Real.exp (3 * (x : ℝ)) = Real.exp ((5 / 2 : ℝ) * (x : ℝ)) * Real.exp ((x : ℝ) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 + 3 * CA * (x : ℝ)) * (Real.exp ((3 / 2 : ℝ) * (x : ℝ)) * (Real.exp (x : ℝ) + 3) +
          Real.exp ((x : ℝ) / 10) + 2)
      _ ≤ ((1 + 3 * CA) * (x : ℝ)) * (4 * Real.exp ((5 / 2 : ℝ) * (x : ℝ))) :=
          mul_le_mul hcoeff hinner
            (add_nonneg (add_nonneg (mul_nonneg (Real.exp_pos _).le (add_nonneg (Real.exp_pos _).le (by norm_num)))
              (Real.exp_pos _).le) (by norm_num))
            (mul_nonneg (by linarith) hx_pos.le)
      _ = (1 / 4 : ℝ) * (Real.exp ((5 / 2 : ℝ) * (x : ℝ)) * (16 * (1 + 3 * CA) * (x : ℝ))) := by ring
      _ < (1 / 4 : ℝ) * (Real.exp ((5 / 2 : ℝ) * (x : ℝ)) * Real.exp ((x : ℝ) / 2)) := by
          exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hstrict (Real.exp_pos _)) (by norm_num)
      _ = (1 / 4 : ℝ) * Real.exp (3 * (x : ℝ)) := by rw [hsplit]
  have hev_log10 : ∀ᶠ x : ℕ in atTop, (10 : ℝ) ≤ (Real.log (x : ℝ)) ^ 5 := by
    filter_upwards [hlog_inf.eventually (eventually_ge_atTop 2)] with x hx
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 5
    linarith [show (2 : ℝ) ^ 5 = 32 by norm_num]
  have hev_Xbig : ∀ᶠ x : ℕ in atTop,
      (max (2 * N0 + 4) (max N1 4) : ℝ) + 2 ≤ Real.exp (3 * (x : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max (2 * N0 + 4) (max N1 4) + 2)] with x hx
    have hx_r : (max (2 * N0 + 4) (max N1 4) : ℝ) + 2 ≤ (x : ℝ) := by exact_mod_cast hx
    have := Real.add_one_le_exp (3 * (x : ℝ))
    linarith
  have hall : ∀ᶠ x : ℕ in atTop,
      (∀ {k Q : ℕ} {b : ℤ} {s : Fin k → ℤ},
        (k : ℝ) ≤ ηConst * (x : ℝ) →
        Function.Injective s →
        (∀ i, |(s i : ℝ)| ≤ Real.exp (3 * (x : ℝ))) →
        Nat.Coprime Q (Pstar x s) →
        ∃ t ∈ Finset.Icc 1 (TParam x),
          ∀ i : Fin k, ∃ p ∈ Sstar x s, (p : ℤ) ∣ Lform Q b s i (t : ℤ)) ∧
      (x < zParam x ∧ 1 ≤ TParam x) ∧
      3 ≤ x ∧
      (1 + 3 * CA * (x : ℝ)) * (Real.exp 20 / Real.log (x : ℝ)) ≤ ηConst * (x : ℝ) ∧
      (1 + 3 * CA * (x : ℝ)) * (Real.exp ((3 / 2 : ℝ) * (x : ℝ)) * (Real.exp (x : ℝ) + 3) +
        Real.exp ((x : ℝ) / 10) + 2) < (1 / 4 : ℝ) * Real.exp (3 * (x : ℝ)) ∧
      (10 : ℝ) ≤ (Real.log (x : ℝ)) ^ 5 ∧
      (max (2 * N0 + 4) (max N1 4) : ℝ) + 2 ≤ Real.exp (3 * (x : ℝ)) := by
    filter_upwards [large_shift_lemma, params_eventually_good, eventually_ge_atTop 3,
      hev_k, hev_gap, hev_log10, hev_Xbig] with x hls hgood hx3 hk_x hgap_x hlog10_x hXbig_x
    rcases hgood with ⟨_, _, hx_lt_z, _, _, _, _, _, _, _, _, hT1, _, _, _, _, _⟩
    exact ⟨hls, ⟨hx_lt_z, hT1⟩, hx3, hk_x, hgap_x, hlog10_x, hXbig_x⟩
  obtain ⟨x, hls, ⟨hx_lt_z, _hT1⟩, hx3, hk_x, hgap_x, hlog10_x, hXbig_x⟩ := hall.exists
  -- Set `X = ⌊exp(3x)⌋₊` and `Q = ∏_{p ≤ x} p`
  set X : ℕ := ⌊Real.exp (3 * (x : ℝ))⌋₊
  set Q : ℕ := ∏ p ∈ primesIcc x, p
  have hQ_pos : 0 < Q := prod_primes_pos (fun _ hp => (mem_primesIcc.mp hp).1)
  have hX_le_exp : (X : ℝ) ≤ Real.exp (3 * (x : ℝ)) := Nat.floor_le (Real.exp_pos _).le
  have hX_gt_sub : Real.exp (3 * (x : ℝ)) - 1 < (X : ℝ) := Nat.sub_one_lt_floor _
  have hX_ge_max : max (2 * N0 + 4) (max N1 4) ≤ X := by
    have : (max (2 * N0 + 4) (max N1 4) : ℝ) ≤ (X : ℝ) := by linarith
    exact_mod_cast this
  have hX_ge_N1 : max N1 1 ≤ X := by omega
  have hX_ge_4 : 4 ≤ X := by omega
  have hX_div2_ge_N0 : N0 ≤ X / 2 := by omega
  have hX_half_exp : (1 / 2 : ℝ) * Real.exp (3 * (x : ℝ)) ≤ (X : ℝ) := by
    have hexp_ge4 : (4 : ℝ) ≤ Real.exp (3 * (x : ℝ)) := by
      have : (4 : ℝ) ≤ (max (2 * N0 + 4) (max N1 4) : ℝ) := by exact_mod_cast (by omega : 4 ≤ max (2 * N0 + 4) (max N1 4))
      linarith
    linarith
  -- Bound `|A ∩ [1, X]| ≤ 3 * CA * x`
  have hAX1_le : (((Finset.Icc 1 X).filter (· ∈ A)).card : ℝ) ≤ 3 * CA * (x : ℝ) := by
    have h1 := hA_card X hX_ge_N1
    have hlogX : Real.log (X : ℝ) ≤ 3 * (x : ℝ) := by
      calc Real.log (X : ℝ)
        _ ≤ Real.log (Real.exp (3 * (x : ℝ))) := Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) hX_le_exp
        _ = 3 * (x : ℝ) := Real.log_exp _
    calc (((Finset.Icc 1 X).filter (· ∈ A)).card : ℝ)
      _ ≤ CA * Real.log (X : ℝ) := h1
      _ ≤ CA * (3 * (x : ℝ)) := mul_le_mul_of_nonneg_left hlogX hCA_pos.le
      _ = 3 * CA * (x : ℝ) := by ring
  -- Find a large `A`-free open gap `(u, v) ⊆ (X/2, X)`
  set M := ((Finset.Ioo (X / 2) X).filter (· ∈ A)).card
  have hM_le : (M : ℝ) ≤ 3 * CA * (x : ℝ) := by
    have hsub : (Finset.Ioo (X / 2) X).filter (· ∈ A) ⊆ (Finset.Icc 1 X).filter (· ∈ A) := by
      intro a ha
      have ham := Finset.mem_filter.mp ha
      have haIoo := Finset.mem_Ioo.mp ham.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, haIoo.2.le⟩, ham.2⟩
    have hcard : (M : ℝ) ≤ (((Finset.Icc 1 X).filter (· ∈ A)).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans hAX1_le
  obtain ⟨u, v, hu_lo, huv, hv_hi, hgap_empty, hgap_len⟩ :=
    exists_empty_gap A M (X / 2) X (by omega) le_rfl
  -- Show `Q * (TParam x + 3) + yParam x + 1 < v - u`
  have hQ_le : (Q : ℝ) ≤ Real.exp ((3 / 2 : ℝ) * (x : ℝ)) := primorial_le_exp x
  have hT_le : (TParam x : ℝ) ≤ Real.exp (x : ℝ) := Nat.floor_le (Real.exp_pos _).le
  have hy_le : (yParam x : ℝ) ≤ Real.exp ((x : ℝ) / 10) := by
    have h1 : (yParam x : ℝ) ≤ Real.exp ((x : ℝ) / (Real.log (x : ℝ)) ^ 5) :=
      Nat.floor_le (Real.exp_pos _).le
    have h2 : (x : ℝ) / (Real.log (x : ℝ)) ^ 5 ≤ (x : ℝ) / 10 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg x) (by norm_num) hlog10_x
    exact h1.trans (Real.exp_le_exp.mpr h2)
  have hlen_lt_gap : Q * (TParam x + 3) + yParam x + 2 < v - u := by
    have h1 : ((Q * (TParam x + 3) + yParam x + 2 : ℕ) : ℝ) ≤
        Real.exp ((3 / 2 : ℝ) * (x : ℝ)) * (Real.exp (x : ℝ) + 3) + Real.exp ((x : ℝ) / 10) + 2 := by
      push_cast
      have hm : (Q : ℝ) * ((TParam x : ℝ) + 3) ≤ Real.exp ((3 / 2 : ℝ) * (x : ℝ)) * (Real.exp (x : ℝ) + 3) :=
        mul_le_mul hQ_le (by linarith) (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (Real.exp_pos _).le
      linarith
    have h2 : (1 / 4 : ℝ) * Real.exp (3 * (x : ℝ)) ≤ ((X - X / 2 : ℕ) : ℝ) := by
      have hsub : X ≤ 2 * (X - X / 2) := by omega
      have hsub_r : (X : ℝ) ≤ 2 * ((X - X / 2 : ℕ) : ℝ) := by exact_mod_cast hsub
      linarith
    have h3 : ((X - X / 2 : ℕ) : ℝ) ≤ ((M : ℝ) + 1) * ((v - u : ℕ) : ℝ) := by
      exact_mod_cast hgap_len
    have h4 : ((M : ℝ) + 1) * ((Q * (TParam x + 3) + yParam x + 2 : ℕ) : ℝ) <
        ((M : ℝ) + 1) * ((v - u : ℕ) : ℝ) := by
      have hm1 : ((M : ℝ) + 1) * ((Q * (TParam x + 3) + yParam x + 2 : ℕ) : ℝ) ≤
          (1 + 3 * CA * (x : ℝ)) * (Real.exp ((3 / 2 : ℝ) * (x : ℝ)) * (Real.exp (x : ℝ) + 3) +
            Real.exp ((x : ℝ) / 10) + 2) :=
        mul_le_mul (by linarith) h1 (Nat.cast_nonneg _)
          (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hCA_pos.le) (Nat.cast_nonneg _)))
      linarith
    have hlt_r : ((Q * (TParam x + 3) + yParam x + 2 : ℕ) : ℝ) < ((v - u : ℕ) : ℝ) :=
      lt_of_mul_lt_mul_left h4 (add_nonneg (Nat.cast_nonneg _) zero_le_one)
    exact_mod_cast hlt_r
  -- Select a good residue `r ∈ [0, Q)` for `A_X = (Icc 0 X).filter (· ∈ A)`
  set AX := (Finset.Icc 0 X).filter (· ∈ A)
  have hAX_card : (AX.card : ℝ) ≤ 1 + 3 * CA * (x : ℝ) := by
    have hsub : AX ⊆ insert 0 ((Finset.Icc 1 X).filter (· ∈ A)) := by
      intro a ha
      have ham := Finset.mem_filter.mp ha
      have haIcc := Finset.mem_Icc.mp ham.1
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, haIcc.2⟩, ham.2⟩)
    have hcard : AX.card ≤ 1 + ((Finset.Icc 1 X).filter (· ∈ A)).card := by
      have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      omega
    have hcard_r : (AX.card : ℝ) ≤ 1 + (((Finset.Icc 1 X).filter (· ∈ A)).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  obtain ⟨r, hr_lt, hr_good⟩ := exists_good_residue hQ_pos AX
  set Sr := AX.filter (fun a : ℕ => Nat.Coprime (r + Q - a % Q) Q)
  set k := Sr.card
  have hk_eta : (k : ℝ) ≤ ηConst * (x : ℝ) := by
    have hQ_rpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
    have hgood_r : (k : ℝ) * (Q : ℝ) ≤ (AX.card : ℝ) * (Q.totient : ℝ) := by exact_mod_cast hr_good
    have hk_div : (k : ℝ) ≤ (AX.card : ℝ) * ((Q.totient : ℝ) / (Q : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hQ_rpos]
      exact hgood_r
    calc (k : ℝ)
      _ ≤ (AX.card : ℝ) * ((Q.totient : ℝ) / (Q : ℝ)) := hk_div
      _ ≤ (1 + 3 * CA * (x : ℝ)) * (Real.exp 20 / Real.log (x : ℝ)) :=
          mul_le_mul hAX_card (totient_primorial_div_le hx3)
            (div_nonneg (Nat.cast_nonneg _) hQ_rpos.le)
            (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hCA_pos.le) (Nat.cast_nonneg _)))
      _ ≤ ηConst * (x : ℝ) := hk_x
  -- Build shifts `s : Fin k → ℤ` as `-a` for `a ∈ Sr`, and basepoint `bNat ≡ r [MOD Q]`
  let s : Fin k → ℤ := fun i => -((Sr.equivFin.symm i).1 : ℤ)
  have hs_inj : Function.Injective s := by
    intro i j hij
    have h1 : ((Sr.equivFin.symm i).1 : ℤ) = ((Sr.equivFin.symm j).1 : ℤ) := neg_inj.mp hij
    have h2 : (Sr.equivFin.symm i).1 = (Sr.equivFin.symm j).1 := Int.ofNat.inj h1
    exact Sr.equivFin.symm.injective (Subtype.ext h2)
  have hs_bd : ∀ i : Fin k, |(s i : ℝ)| ≤ Real.exp (3 * (x : ℝ)) := by
    intro i
    have hmem : (Sr.equivFin.symm i).1 ∈ AX := (Finset.mem_filter.mp (Sr.equivFin.symm i).2).1
    have hleX : (Sr.equivFin.symm i).1 ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
    have hval : (s i : ℝ) = -(((Sr.equivFin.symm i).1 : ℕ) : ℝ) := by simp [s]
    rw [hval, abs_neg, Nat.abs_cast]
    exact (by exact_mod_cast hleX : (((Sr.equivFin.symm i).1 : ℕ) : ℝ) ≤ (X : ℝ)).trans hX_le_exp
  have hQP : Nat.Coprime Q (Pstar x s) := by
    unfold Pstar
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hq_S0 : q ∈ S0 x := Sstar_subset_S0 hq
    have hq_mem := mem_primesIoc.mp hq_S0
    have hq_not_Icc : q ∉ primesIcc x := by
      intro hmem
      have hqx := (mem_primesIcc.mp hmem).2
      omega
    exact (coprime_prod_primes (fun _ hp => (mem_primesIcc.mp hp).1) hq_mem.1 hq_not_Icc).symm
  set bNat : ℕ := r + Q * ((u + Q + yParam x) / Q + 1)
  have hb_gt : u + Q + yParam x < bNat := by
    have h1 : u + Q + yParam x < Q * ((u + Q + yParam x) / Q + 1) :=
      Nat.lt_mul_div_succ (u + Q + yParam x) hQ_pos
    omega
  have hb_le : bNat ≤ u + 3 * Q + yParam x := by
    have hrQ : r < Q := Finset.mem_range.mp hr_lt
    have hdiv : Q * ((u + Q + yParam x) / Q) ≤ u + Q + yParam x := Nat.mul_div_le _ _
    have hmul : Q * ((u + Q + yParam x) / Q + 1) = Q * ((u + Q + yParam x) / Q) + Q := by ring
    omega
  -- Apply Radomskii's Large Shift Lemma
  obtain ⟨t, ht_Icc, hcover⟩ := hls (b := (bNat : ℤ)) hk_eta hs_inj hs_bd hQP
  have ht_ge1 : 1 ≤ t := (Finset.mem_Icc.mp ht_Icc).1
  have ht_leT : t ≤ TParam x := (Finset.mem_Icc.mp ht_Icc).2
  set n : ℕ := bNat + Q * t
  have hn_gt : u + Q + yParam x < n := by omega
  have hn_lt_v : n < v := by
    have hQt : Q * t ≤ Q * TParam x := Nat.mul_le_mul_left Q ht_leT
    have hsum : bNat + Q * t ≤ u + Q * (TParam x + 3) + yParam x := by
      have : u + 3 * Q + yParam x + Q * TParam x = u + Q * (TParam x + 3) + yParam x := by ring
      omega
    omega
  have hn_ge_N0 : N0 ≤ n := by omega
  -- Decompose `n = p + a` with `p` prime and `a ∈ A`
  obtain ⟨p, hp_prime, a, ha_A, hn_eq⟩ := hN0 n hn_ge_N0
  have ha_le_u : a ≤ u := by
    by_contra hgt
    push Not at hgt
    exact hgap_empty a ha_A ⟨hgt, by omega⟩
  have hp_gt : Q + yParam x < p := by omega
  have ha_AX : a ∈ AX := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ha_A⟩
  -- Case split on whether `a ∈ Sr`
  by_cases ha_Sr : a ∈ Sr
  · -- Covered by a prime `q ∈ Sstar x s`, hence `q ∣ p` with `q ≤ yParam x < p`!
    set i : Fin k := Sr.equivFin ⟨a, ha_Sr⟩
    obtain ⟨q, hq_Sstar, hq_dvd_L⟩ := hcover i
    have hsi : s i = -(a : ℤ) := by
      simp only [s, i, Equiv.symm_apply_apply]
    have hL_eq : Lform Q (bNat : ℤ) s i (t : ℤ) = (p : ℤ) := by
      unfold Lform
      rw [hsi]
      have : (bNat : ℤ) + (Q : ℤ) * (t : ℤ) = (p : ℤ) + (a : ℤ) := by exact_mod_cast hn_eq
      linarith
    rw [hL_eq] at hq_dvd_L
    have hq_dvd_p : q ∣ p := Int.ofNat_dvd.mp hq_dvd_L
    have hq_mem := mem_primesIoc.mp (Sstar_subset_S0 hq_Sstar)
    have hq_prime : q.Prime := hq_mem.1
    have hq_lt_p : q < p := lt_of_le_of_lt hq_mem.2.2 (by omega)
    rcases hp_prime.eq_one_or_self_of_dvd q hq_dvd_p with hq1 | hqp
    · exact hq_prime.ne_one hq1
    · omega
  · -- `¬ Nat.Coprime (r + Q - a % Q) Q`, so `¬ Coprime p Q`, hence `p ∣ Q`, contradicting `Q < p`!
    have hnot_cop_ra : ¬ Nat.Coprime (r + Q - a % Q) Q := by
      intro hcop
      exact ha_Sr (Finset.mem_filter.mpr ⟨ha_AX, hcop⟩)
    have hnot_cop : ¬ Nat.Coprime p Q := by
      intro hcop
      have haQ : a % Q < Q := Nat.mod_lt a hQ_pos
      have hdiv_mod : Q * (a / Q) + a % Q = a := Nat.div_add_mod a Q
      have heq_nat : p + Q * (a / Q + 1) = (r + Q - a % Q) + Q * (((u + Q + yParam x) / Q + 1) + t) := by
        have h1 : bNat + Q * t = r + Q * (((u + Q + yParam x) / Q + 1) + t) := by
          simp only [bNat]; ring
        have h2 : p + (Q * (a / Q) + a % Q) = r + Q * (((u + Q + yParam x) / Q + 1) + t) := by
          rw [hdiv_mod, ← hn_eq]; exact h1
        have h3 : Q * (a / Q + 1) = Q * (a / Q) + Q := by ring
        omega
      have hcop1 : Nat.Coprime (p + Q * (a / Q + 1)) Q := by
        rw [mul_comm Q, Nat.coprime_add_mul_right_left]
        exact hcop
      rw [heq_nat, mul_comm Q, Nat.coprime_add_mul_right_left] at hcop1
      exact hnot_cop_ra hcop1
    have hp_dvd_Q : p ∣ Q := by
      by_contra hndvd
      exact hnot_cop (hp_prime.coprime_iff_not_dvd.mpr hndvd)
    have hp_le_Q : p ≤ Q := Nat.le_of_dvd hQ_pos hp_dvd_Q
    omega

end Erdos32
