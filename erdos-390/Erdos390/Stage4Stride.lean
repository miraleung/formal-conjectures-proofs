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
public import Erdos390.PNT
public import Erdos390.Absorber
public import Erdos390.Stage4Base
public import Erdos390.Stage5

/-!
# Stage 4.2 Micro-Shell Stride Engine, Sequential Realization, and Exact Rounding

This file implements Module 2 of Stage 4.2 for Erdős Problem 390:
1. Micro-shell grid (`L = 20`) with Prime Number Theorem prime-count lower bounds via `Erdos390PNT`.
2. Universal all-scales bit-reversal pairing (`bitRev_general_pairing`) on arbitrary `Fin M` and
   proportional slicing (`proportional_slice`) of `Finsupp` multisets.
3. Master sequential `U₁`-seeded multiplicity induction and pairwise-distinct realization in
   `Finset.Ioc n (2 * n)` via `Erdos390Stage5.pair_chunks_with_primes_in_shell`, with half-shell
   collision hygiene (`splitMicroPrimesHalf_spec`) and `Z`-smooth / `Z`-rough unique factorization.
4. Exact zero-remainder integer rounding on upper shells `s > ⌊0.35 T_0⌋` (covering all primes in
   `(2 * (n / Y), Y]`) with single-prime remainder dropping on lower shells and micro-shell
   cutoff localization (`Z = ⌊n^{6/100}⌋₊` and `Y = ⌊n^{13/20}⌋₊`).
-/

@[expose] public section

open scoped Nat
open Finset Filter Asymptotics Topology Erdos390Stage4Base Erdos390Absorber

namespace Erdos390Stage4Stride

/-! ### Section 1: Micro-Shell Grid (`L = 20`) and Prime Counts via `Erdos390PNT` -/

/-- Micro-shell resolution `L = 20`. -/
def microL : ℕ := 20

/-- Micro-shell index `⌊20 * log₂ x⌋` of `x : ℕ`. -/
def microShell (x : ℕ) : ℕ := Erdos390Stage4Base.logShell 20 x

/-- Target micro-shell sum `T_0(n) = ⌊20 * log₂ n⌋ + 1`. -/
def T0 (n : ℕ) : ℕ := Erdos390Stage4Base.targetShell 20 n

/-- The finite set of all primes `p` in micro-shell `j`, i.e. `2 ^ j ≤ p ^ 20 < 2 ^ (j + 1)`. -/
def microPrimes (j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 ^ (j / 20 + 1))).filter (fun p => p.Prime ∧ microShell p = j)

lemma microShell_eq_iff {x j : ℕ} (hx : 1 ≤ x) :
    microShell x = j ↔ 2 ^ j ≤ x ^ 20 ∧ x ^ 20 < 2 ^ (j + 1) := by
  unfold microShell Erdos390Stage4Base.logShell
  have hpos : x ^ 20 ≠ 0 := by positivity
  exact Nat.log_eq_iff (Or.inr ⟨by decide, hpos⟩)

lemma mem_microPrimes_iff {j p : ℕ} :
    p ∈ microPrimes j ↔ p.Prime ∧ microShell p = j := by
  unfold microPrimes
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · rintro ⟨hp, hsh⟩
    refine ⟨⟨hp.one_lt.le, ?_⟩, hp, hsh⟩
    have hlt : p ^ 20 < 2 ^ (j + 1) := (microShell_eq_iff hp.one_lt.le).mp hsh |>.2
    have hj : j + 1 ≤ 20 * (j / 20 + 1) := by omega
    have hpow : 2 ^ (j + 1) ≤ (2 ^ (j / 20 + 1)) ^ 20 := by
      rw [← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right (by decide) hj
    have hlt2 : p ^ 20 < (2 ^ (j / 20 + 1)) ^ 20 := lt_of_lt_of_le hlt hpow
    exact le_of_lt ((Nat.pow_lt_pow_iff_left (by decide : 20 ≠ 0)).mp hlt2)

lemma microShell_mono {a b : ℕ} (h : a ≤ b) : microShell a ≤ microShell b := by
  unfold microShell Erdos390Stage4Base.logShell
  exact Nat.log_mono_right (Nat.pow_le_pow_left h 20)

lemma microShell_lt_imp_lt {a b : ℕ} (h : microShell a < microShell b) : a < b := by
  by_contra hge
  have := microShell_mono (le_of_not_gt hge)
  omega

lemma microShell_one : microShell 1 = 0 := by
  simp [microShell, Erdos390Stage4Base.logShell]

lemma microShell_mul_bounds {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    microShell a + microShell b ≤ microShell (a * b) ∧
    microShell (a * b) ≤ microShell a + microShell b + 1 := by
  have ha1 := (microShell_eq_iff ha).mp rfl
  have hb1 := (microShell_eq_iff hb).mp rfl
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have hlo : 2 ^ (microShell a + microShell b) ≤ (a * b) ^ 20 := by
    rw [pow_add, mul_pow]
    exact Nat.mul_le_mul ha1.1 hb1.1
  have hhi : (a * b) ^ 20 < 2 ^ (microShell a + microShell b + 2) := by
    rw [mul_pow, show microShell a + microShell b + 2 =
      (microShell a + 1) + (microShell b + 1) by omega, pow_add]
    exact Nat.mul_lt_mul'' ha1.2 hb1.2
  have hab_eq := (microShell_eq_iff hab).mp rfl
  constructor
  · by_contra hlt
    push Not at hlt
    have hle : microShell (a * b) + 1 ≤ microShell a + microShell b := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
    omega
  · by_contra hgt
    push Not at hgt
    have hle : microShell a + microShell b + 2 ≤ microShell (a * b) := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
    omega

theorem prod_mem_Ioc_of_microShell_sum {n r : ℕ} (hr1 : 1 ≤ r) (hr20 : r < 20)
    (x : ℕ → ℕ) (hx : ∀ i ∈ Finset.range r, 1 ≤ x i)
    (hsum : ∑ i ∈ Finset.range r, microShell (x i) = T0 n) :
    ∏ i ∈ Finset.range r, x i ∈ Finset.Ioc n (2 * n) :=
  Erdos390Stage4Base.prod_mem_Ioc_of_logShell_sum hr1 hr20 x hx hsum

lemma microShell_real_bounds {x j : ℕ} (hx : 1 ≤ x) (hsh : microShell x = j) :
    (2 : ℝ) ^ ((j : ℝ) / 20) ≤ (x : ℝ) ∧ (x : ℝ) < (2 : ℝ) ^ (((j : ℝ) + 1) / 20) := by
  have ⟨h1, h2⟩ := (microShell_eq_iff hx).mp hsh
  have h1R : ((2 : ℝ) ^ j) ≤ (x : ℝ) ^ (20 : ℕ) := by exact_mod_cast h1
  have h2R : (x : ℝ) ^ (20 : ℕ) < ((2 : ℝ) ^ (j + 1)) := by exact_mod_cast h2
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  constructor
  · have hpow : ((2 : ℝ) ^ ((j : ℝ) / 20)) ^ (20 : ℕ) = (2 : ℝ) ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    by_contra hlt
    push Not at hlt
    have : (x : ℝ) ^ (20 : ℕ) < ((2 : ℝ) ^ ((j : ℝ) / 20)) ^ (20 : ℕ) :=
      pow_lt_pow_left₀ hlt hx0 (by decide)
    linarith
  · have hpow : ((2 : ℝ) ^ (((j : ℝ) + 1) / 20)) ^ (20 : ℕ) = (2 : ℝ) ^ (j + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hdiv : (((j : ℝ) + 1) / 20) * ((20 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hdiv, Real.rpow_natCast]
    by_contra hge
    push Not at hge
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (((j : ℝ) + 1) / 20) := by positivity
    have : ((2 : ℝ) ^ (((j : ℝ) + 1) / 20)) ^ (20 : ℕ) ≤ (x : ℝ) ^ (20 : ℕ) :=
      pow_le_pow_left₀ hnonneg hge 20
    linarith

private lemma prime_ne_two_rpow_div_twenty {p m : ℕ} (hp : p.Prime) (hm : 40 ≤ m) :
    (p : ℝ) ≠ (2 : ℝ) ^ ((m : ℝ) / 20) := by
  intro heq
  have hpowR : ((p : ℝ) ^ (20 : ℕ)) = (2 : ℝ) ^ m := by
    rw [heq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpowN : p ^ 20 = 2 ^ m := by exact_mod_cast hpowR
  have hdvd : p ∣ 2 ^ m := by
    rw [← hpowN]
    exact dvd_pow_self p (by decide)
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)
  subst hp2
  have hm20 : 20 = m := Nat.pow_right_injective (by decide : 1 < 2) hpowN
  omega

private lemma microPrimes_card_eq_primeCounting_sub {j : ℕ} (hj : 40 ≤ j) :
    (microPrimes j).card =
      Nat.primeCounting ⌊(2 : ℝ) ^ (((j : ℝ) + 1) / 20)⌋₊ -
      Nat.primeCounting ⌊(2 : ℝ) ^ ((j : ℝ) / 20)⌋₊ := by
  set lo := ⌊(2 : ℝ) ^ ((j : ℝ) / 20)⌋₊
  set hi := ⌊(2 : ℝ) ^ (((j : ℝ) + 1) / 20)⌋₊
  have hlo_le_hi : lo ≤ hi := by
    refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    linarith
  have heq_set : microPrimes j = (Finset.Ioc lo hi).filter Nat.Prime := by
    ext p
    rw [mem_microPrimes_iff, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hp, hsh⟩
      have ⟨h1, h2⟩ := microShell_real_bounds hp.one_lt.le hsh
      have hne : (p : ℝ) ≠ (2 : ℝ) ^ ((j : ℝ) / 20) := prime_ne_two_rpow_div_twenty hp hj
      have hlt1 : (2 : ℝ) ^ ((j : ℝ) / 20) < (p : ℝ) := lt_of_le_of_ne h1 hne.symm
      refine ⟨⟨?_, ?_⟩, hp⟩
      · exact (Nat.floor_lt (by positivity)).mpr hlt1
      · exact Nat.le_floor h2.le
    · rintro ⟨⟨h1, h2⟩, hp⟩
      have hgtR : (2 : ℝ) ^ ((j : ℝ) / 20) < (p : ℝ) := (Nat.floor_lt (by positivity)).mp h1
      have h2R : (p : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h2
      have hleR : (p : ℝ) ≤ (2 : ℝ) ^ (((j : ℝ) + 1) / 20) :=
        le_trans h2R (Nat.floor_le (by positivity))
      have hne2 : (p : ℝ) ≠ (2 : ℝ) ^ (((j : ℝ) + 1) / 20) := by
        have h' := prime_ne_two_rpow_div_twenty hp (show 40 ≤ j + 1 by omega)
        simpa [Nat.cast_add, Nat.cast_one] using h'
      have hltR : (p : ℝ) < (2 : ℝ) ^ (((j : ℝ) + 1) / 20) := lt_of_le_of_ne hleR hne2
      refine ⟨hp, (microShell_eq_iff hp.one_lt.le).mpr ⟨?_, ?_⟩⟩
      · have hpow1 : (2 : ℝ) ^ j ≤ (p : ℝ) ^ (20 : ℕ) := by
          have : ((2 : ℝ) ^ ((j : ℝ) / 20)) ^ (20 : ℕ) = (2 : ℝ) ^ j := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          rw [← this]
          exact pow_le_pow_left₀ (by positivity) hgtR.le 20
        exact_mod_cast hpow1
      · have hpow2 : (p : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (j + 1) := by
          have : ((2 : ℝ) ^ (((j : ℝ) + 1) / 20)) ^ (20 : ℕ) = (2 : ℝ) ^ (j + 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have hdiv : (((j : ℝ) + 1) / 20) * ((20 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [hdiv, Real.rpow_natCast]
          rw [← this]
          exact pow_lt_pow_left₀ hltR (Nat.cast_nonneg p) (by decide)
        exact_mod_cast hpow2
  rw [heq_set]
  have hpc : ∀ m : ℕ, Nat.primeCounting m = ((Finset.Icc 0 m).filter Nat.Prime).card := by
    intro m
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
  rw [hpc hi, hpc lo]
  have hdisj : Disjoint ((Finset.Icc 0 lo).filter Nat.Prime) ((Finset.Ioc lo hi).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hunion : ((Finset.Icc 0 lo).filter Nat.Prime) ∪ ((Finset.Ioc lo hi).filter Nat.Prime) =
      (Finset.Icc 0 hi).filter Nat.Prime := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le, true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩)
      · exact ⟨le_trans h1 hlo_le_hi, h2⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x ≤ lo
      · exact Or.inl ⟨hx, h2⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
  have hadd := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hadd
  omega

private lemma two_rpow_inv_twenty_ge : (207 / 200 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 20) := by
  by_contra hlt
  push Not at hlt
  have h1 : ((2 : ℝ) ^ ((1 : ℝ) / 20)) ^ (20 : ℕ) < (207 / 200 : ℝ) ^ (20 : ℕ) :=
    pow_lt_pow_left₀ hlt (by positivity) (by decide)
  have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 20)) ^ (20 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h3 : (207 / 200 : ℝ) ^ (20 : ℕ) < 2 := by norm_num
  linarith

private lemma T0_bounds_real {n : ℕ} (hn : 2 ≤ n) :
    20 * Real.log (n : ℝ) / Real.log 2 ≤ (T0 n : ℝ) ∧
    (T0 n : ℝ) ≤ 20 * Real.log (n : ℝ) / Real.log 2 + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h1 : (2 : ℝ) ^ Nat.log 2 (n ^ 20) ≤ (n : ℝ) ^ (20 : ℕ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ^ 20 ≠ 0 by positivity)
  have h2 : (n : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (Nat.log 2 (n ^ 20) + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n ^ 20)
  have hlog1 : (Nat.log 2 (n ^ 20) : ℝ) * Real.log 2 ≤ 20 * Real.log (n : ℝ) := by
    have := Real.log_le_log (by positivity) h1
    simpa [Real.log_pow] using this
  have hlog2 : 20 * Real.log (n : ℝ) < ((Nat.log 2 (n ^ 20) + 1 : ℕ) : ℝ) * Real.log 2 := by
    have := Real.log_lt_log (by positivity) h2
    simpa [Real.log_pow] using this
  have hT0_cast : (T0 n : ℝ) = (Nat.log 2 (n ^ 20) : ℝ) + 1 := by
    unfold T0 Erdos390Stage4Base.targetShell
    push_cast
    rfl
  constructor
  · rw [div_le_iff₀ hlog2_pos, hT0_cast]
    push_cast at hlog2
    linarith
  · rw [hT0_cast]
    have : (Nat.log 2 (n ^ 20) : ℝ) ≤ 20 * Real.log (n : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr hlog1
    linarith

private lemma eventually_rpow_gt_poly_log {α : ℝ} (hα : 0 < α) (k : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (Real.log (n : ℝ)) ^ k < (n : ℝ) ^ α := by
  have hlim : Tendsto (fun x : ℝ => (Real.log x) ^ k / x ^ α) atTop (𝓝 0) := by
    have hpow_o : ∀ m : ℕ, (fun x : ℝ => (Real.log x) ^ m) =o[atTop]
        (fun x : ℝ => x ^ (((m : ℝ) + 1) * (α / (k + 2 : ℕ)))) := by
      intro m
      induction m with
      | zero =>
        have hpos : (0 : ℝ) < α / (k + 2 : ℕ) := by positivity
        have hcomp := (isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto (tendsto_rpow_atTop hpos)
        refine hcomp.congr' ?_ ?_
        · filter_upwards with x; simp
        · filter_upwards with x; simp
      | succ m ih =>
        have h1 := ih.mul (isLittleO_log_rpow_atTop (show (0 : ℝ) < α / (k + 2 : ℕ) by positivity))
        refine (h1.congr' ?_ ?_)
        · filter_upwards with x; rw [pow_succ]
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          rw [← Real.rpow_add hx]
          congr 1; push_cast; ring
    have hle_exp : ((k : ℝ) + 1) * (α / (k + 2 : ℕ)) < α := by
      have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hk2]
      push_cast
      nlinarith
    have ho2 : (fun x : ℝ => (Real.log x) ^ k) =o[atTop] (fun x : ℝ => x ^ α) := by
      refine (hpow_o k).trans_isBigO ?_
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hx hle_exp.le
    exact ho2.tendsto_div_nhds_zero
  have hlimN : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ k / (n : ℝ) ^ α) atTop (𝓝 0) :=
    hlim.comp tendsto_natCast_atTop_atTop
  have hC_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [eventually_ge_atTop 2,
    hlimN.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (2 * max C 1) by positivity))] with n hn hlt
  have hnp : (0 : ℝ) < (n : ℝ) ^ α := by positivity
  rw [div_lt_iff₀ hnp] at hlt
  have hlog_nn : 0 ≤ (Real.log (n : ℝ)) ^ k := pow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) k
  have h1 : C * (Real.log (n : ℝ)) ^ k ≤ max C 1 * (Real.log (n : ℝ)) ^ k :=
    mul_le_mul_of_nonneg_right (le_max_left C 1) hlog_nn
  have h2 : max C 1 * (Real.log (n : ℝ)) ^ k < max C 1 * (1 / (2 * max C 1) * (n : ℝ) ^ α) :=
    mul_lt_mul_of_pos_left hlt hC_pos
  have h3 : max C 1 * (1 / (2 * max C 1) * (n : ℝ) ^ α) = (1 / 2 : ℝ) * (n : ℝ) ^ α := by
    field_simp [hC_pos.ne']
  linarith

/-- Prime Number Theorem lower bound for all micro-shells `j ∈ [⌊0.004 T_0(n)⌋, ⌊0.65 T_0(n)⌋]`:
eventually every such shell has `|microPrimes j| ≥ (1/50) * 2^(j/20) / log n` and
`|microPrimes j| ≥ (T0 n)^10`, and all primes in it are `≥ 29`. -/
theorem eventually_microPrimes_card_bounds :
    ∀ᶠ n : ℕ in atTop,
      4000 ≤ T0 n ∧
      ∀ j, 4 * T0 n / 1000 ≤ j → j ≤ 65 * T0 n / 100 →
        40 ≤ j ∧
        (∀ p ∈ microPrimes j, 29 ≤ p) ∧
        (1 / 50 : ℝ) * (2 : ℝ) ^ ((j : ℝ) / 20) / Real.log (n : ℝ) ≤ ((microPrimes j).card : ℝ) ∧
        (T0 n) ^ 10 ≤ (microPrimes j).card := by
  have hPNT := Erdos390PNT.primeCounting_real_isEquivalent
  have hPNT_ev : ∀ᶠ x : ℝ in atTop,
      (995 / 1000 : ℝ) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1005 / 1000 : ℝ) * (x / Real.log x) := by
    have hb := hPNT.bound (c := 5 / 1000) (by norm_num)
    filter_upwards [eventually_gt_atTop (2 : ℝ), hb] with x hx hbx
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hdiv_pos : 0 < x / Real.log x := div_pos (by linarith) hlog_pos
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hdiv_pos.le, abs_le] at hbx
    dsimp only [Pi.sub_apply] at hbx
    constructor <;> linarith
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hPNT_ev
  have hX_big : ∀ᶠ n : ℕ in atTop,
      max X0 1000 < (2 : ℝ) ^ (((4 * T0 n / 1000 : ℕ) : ℝ) / 20) := by
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 1000)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 1000)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 10000,
      hlim.eventually (eventually_gt_atTop (2 * max X0 1000))] with n hn hbig
    have hT0 := (T0_bounds_real (show 2 ≤ n by omega)).1
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hdiv_ge : (4 * (T0 n : ℝ) / 1000 - 1) ≤ ((4 * T0 n / 1000 : ℕ) : ℝ) := by
      have h1 : 4 * T0 n < 1000 * (4 * T0 n / 1000 + 1) := by omega
      have h1R : (4 * (T0 n : ℝ)) < 1000 * (((4 * T0 n / 1000 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have hexp_ge : (3 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 - 1 / 20 ≤
        ((4 * T0 n / 1000 : ℕ) : ℝ) / 20 := by
      have hT0_ge : 4 * (20 * Real.log (n : ℝ) / Real.log 2) / 1000 - 1 ≤
          ((4 * T0 n / 1000 : ℕ) : ℝ) := by linarith
      have hT0_div : (4 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 - 1 / 20 ≤
          ((4 * T0 n / 1000 : ℕ) : ℝ) / 20 := by
        have hrew : (4 * (20 * Real.log (n : ℝ) / Real.log 2) / 1000 - 1) / 20 =
            (4 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 - 1 / 20 := by ring
        linarith
      have hln : (0 : ℝ) ≤ (1 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 := by positivity
      have hsub : (4 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 -
          (3 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 =
          (1 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 := by ring
      linarith only [hT0_div, hln, hsub]
    have hpow_ge : (2 : ℝ) ^ ((3 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 - 1 / 20) ≤
        (2 : ℝ) ^ (((4 * T0 n / 1000 : ℕ) : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
    have hpow_eq : (2 : ℝ) ^ ((3 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 - 1 / 20) =
        (n : ℝ) ^ ((3 : ℝ) / 1000) / (2 : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega))]
      congr 1
      field_simp [hlog2_pos.ne']
    have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hdiv_gt : max X0 1000 < (n : ℝ) ^ ((3 : ℝ) / 1000) / (2 : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [lt_div_iff₀ (by positivity)]
      have hmax_nn : 0 ≤ max X0 1000 := le_trans (by norm_num) (le_max_right _ _)
      nlinarith
    linarith
  have hT0_large : ∀ᶠ n : ℕ in atTop, 250000 ≤ T0 n := by
    have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2,
      hlog_inf.eventually (eventually_ge_atTop (250000 * Real.log 2 / 20))] with n hn hbig
    have hT0 := (T0_bounds_real hn).1
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hgeR : (250000 : ℝ) ≤ (T0 n : ℝ) := by
      have : (250000 : ℝ) ≤ 20 * Real.log (n : ℝ) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        linarith
      linarith
    exact_mod_cast hgeR
  have hpoly := eventually_rpow_gt_poly_log (α := 3 / 1000) (by norm_num) 11 (50 * 2 * (40 : ℝ) ^ 10)
  filter_upwards [eventually_ge_atTop 10000, hX_big, hT0_large, hpoly] with n hn hXb hT0big hpol
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  refine ⟨by omega, fun j hj_lo hj_hi => ?_⟩
  have hj1000 : 1000 ≤ j := by omega
  have hj40 : 40 ≤ j := by omega
  set x : ℝ := (2 : ℝ) ^ ((j : ℝ) / 20)
  set y : ℝ := (2 : ℝ) ^ (((j : ℝ) + 1) / 20)
  have hx_ge_lo : (2 : ℝ) ^ (((4 * T0 n / 1000 : ℕ) : ℝ) / 20) ≤ x := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : ((4 * T0 n / 1000 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_lo
    linarith
  have hx_gt_max : max X0 1000 < x := lt_of_lt_of_le hXb hx_ge_lo
  have hx_ge_X0 : X0 ≤ x := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hx_gt_max)
  have hx_gt_1000 : (1000 : ℝ) < x := lt_of_le_of_lt (le_max_right _ _) hx_gt_max
  have hy_eq : y = x * (2 : ℝ) ^ ((1 : ℝ) / 20) := by
    dsimp only [x, y]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hy_ge_x : x ≤ y := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    linarith
  have hy_ge_X0 : X0 ≤ y := le_trans hx_ge_X0 hy_ge_x
  have h29 : ∀ p ∈ microPrimes j, 29 ≤ p := by
    intro p hp
    have ⟨hpr, hsh⟩ := mem_microPrimes_iff.mp hp
    have hpx := (microShell_real_bounds hpr.one_lt.le hsh).1
    have : (29 : ℝ) < (p : ℝ) := by linarith
    exact_mod_cast this.le
  have hpc_x := (hX0 x hx_ge_X0).2
  have hpc_y := (hX0 y hy_ge_X0).1
  have hlogx_eq : Real.log x = ((j : ℝ) / 20) * Real.log 2 := by
    dsimp only [x]
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlogy_eq : Real.log y = (((j : ℝ) + 1) / 20) * Real.log 2 := by
    dsimp only [y]
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlogx_pos : 0 < Real.log x := by rw [hlogx_eq]; positivity
  have hlogy_pos : 0 < Real.log y := by rw [hlogy_eq]; positivity
  have hlogy_le : Real.log y ≤ (1001 / 1000 : ℝ) * Real.log x := by
    rw [hlogx_eq, hlogy_eq]
    have hjR : (1000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1000
    nlinarith only [hjR, hlog2_pos]
  have hcard_eq : (microPrimes j).card = Nat.primeCounting ⌊y⌋₊ - Nat.primeCounting ⌊x⌋₊ :=
    microPrimes_card_eq_primeCounting_sub hj40
  have hpc_le : Nat.primeCounting ⌊x⌋₊ ≤ Nat.primeCounting ⌊y⌋₊ :=
    Nat.monotone_primeCounting (Nat.floor_mono hy_ge_x)
  have hcard_R : ((microPrimes j).card : ℝ) =
      (Nat.primeCounting ⌊y⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    rw [hcard_eq, Nat.cast_sub hpc_le]
  have hcard_ge_logx : (1 / 50 : ℝ) * (x / Real.log x) ≤ ((microPrimes j).card : ℝ) := by
    have hy_ge : (207 / 200 : ℝ) * x ≤ y := by
      rw [hy_eq]
      have h2r := two_rpow_inv_twenty_ge
      have hx0 : (0 : ℝ) ≤ x := by positivity
      nlinarith only [h2r, hx0]
    have hdiv_ge : (207 / 200 : ℝ) * x / ((1001 / 1000 : ℝ) * Real.log x) ≤ y / Real.log y := by
      calc (207 / 200 : ℝ) * x / ((1001 / 1000 : ℝ) * Real.log x)
          ≤ y / ((1001 / 1000 : ℝ) * Real.log x) := div_le_div_of_nonneg_right hy_ge (by positivity)
        _ ≤ y / Real.log y := div_le_div_of_nonneg_left (by positivity) hlogy_pos hlogy_le
    have hrew : (207 / 200 : ℝ) * x / ((1001 / 1000 : ℝ) * Real.log x) =
        (207 * 1000 / (200 * 1001) : ℝ) * (x / Real.log x) := by ring
    have hxd_nn : 0 ≤ x / Real.log x := div_nonneg (by positivity) hlogx_pos.le
    rw [hcard_R]
    linarith
  have hlogx_le_logn : Real.log x ≤ Real.log (n : ℝ) := by
    have hj_lt : j < T0 n := by omega
    have hj_le_log : j ≤ Nat.log 2 (n ^ 20) := by
      unfold T0 Erdos390Stage4Base.targetShell at hj_lt; omega
    have hx20 : x ^ (20 : ℕ) ≤ (n : ℝ) ^ (20 : ℕ) := by
      have h1 : x ^ (20 : ℕ) = (2 : ℝ) ^ j := by
        dsimp only [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [h1]
      have h2 : 2 ^ j ≤ n ^ 20 :=
        le_trans (Nat.pow_le_pow_right (by decide) hj_le_log)
          (Nat.pow_log_le_self 2 (show n ^ 20 ≠ 0 by positivity))
      exact_mod_cast h2
    have hx_le_n : x ≤ (n : ℝ) := by
      by_contra hgt
      push Not at hgt
      have : (n : ℝ) ^ (20 : ℕ) < x ^ (20 : ℕ) :=
        pow_lt_pow_left₀ hgt (Nat.cast_nonneg n) (by decide)
      linarith
    exact Real.log_le_log (by positivity) hx_le_n
  have hcard_ge_logn : (1 / 50 : ℝ) * x / Real.log (n : ℝ) ≤ ((microPrimes j).card : ℝ) := by
    have h1 : x / Real.log (n : ℝ) ≤ x / Real.log x :=
      div_le_div_of_nonneg_left (by positivity) hlogx_pos hlogx_le_logn
    have hrew : (1 / 50 : ℝ) * x / Real.log (n : ℝ) = (1 / 50 : ℝ) * (x / Real.log (n : ℝ)) := by ring
    linarith
  have hT0_pow10 : (T0 n) ^ 10 ≤ (microPrimes j).card := by
    have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have : Real.exp 1 ≤ (n : ℝ) := by
        have he := Real.exp_one_lt_d9
        have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      simpa using Real.log_le_log (Real.exp_pos 1) this
    have hlog2_gt69 : (69 / 100 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hT0_le_40' : (T0 n : ℝ) ≤ 40 * Real.log (n : ℝ) := by
      have h2 := (T0_bounds_real (show 2 ≤ n by omega)).2
      have hdiv : 20 * Real.log (n : ℝ) / Real.log 2 ≤ 30 * Real.log (n : ℝ) := by
        rw [div_le_iff₀ hlog2_pos]
        nlinarith only [hlog2_gt69, hlogn_pos]
      linarith only [h2, hdiv, hlogn_ge1]
    have hT0_10 : ((T0 n : ℝ) ^ (10 : ℕ)) ≤ (40 : ℝ) ^ (10 : ℕ) * (Real.log (n : ℝ)) ^ (10 : ℕ) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hT0_le_40' 10
    have hx_ge_n3 : (n : ℝ) ^ ((3 : ℝ) / 1000) / 2 ≤ x := by
      have hT0_lo := (T0_bounds_real (show 2 ≤ n by omega)).1
      have hdiv_ge : (4 * (T0 n : ℝ) / 1000 - 1) ≤ ((4 * T0 n / 1000 : ℕ) : ℝ) := by
        have h1 : 4 * T0 n < 1000 * (4 * T0 n / 1000 + 1) := by omega
        have h1R : (4 * (T0 n : ℝ)) < 1000 * (((4 * T0 n / 1000 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
        linarith only [h1R]
      have hexp : (3 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 - 1 ≤ (j : ℝ) / 20 := by
        have hjR : ((4 * T0 n / 1000 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_lo
        have hstep1 : 4 * (20 * Real.log (n : ℝ) / Real.log 2) / 1000 - 1 ≤ (j : ℝ) := by
          linarith only [hT0_lo, hdiv_ge, hjR]
        have hrew : (4 * (20 * Real.log (n : ℝ) / Real.log 2) / 1000 - 1) / 20 =
            (4 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 - 1 / 20 := by ring
        have hnn : 0 ≤ (1 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 := by positivity
        have hsub : (4 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 -
            (3 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 =
            (1 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 := by ring
        linarith only [hstep1, hrew, hnn, hsub]
      have hpow : (2 : ℝ) ^ ((3 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 - 1) ≤ x :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      have heq : (2 : ℝ) ^ ((3 / 1000 : ℝ) * Real.log (n : ℝ) / Real.log 2 - 1) =
          (n : ℝ) ^ ((3 : ℝ) / 1000) / 2 := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        congr 1
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega))]
        congr 1
        field_simp [hlog2_pos.ne']
      linarith only [hpow, heq]
    have hcard_ge_T0 : ((T0 n : ℝ) ^ (10 : ℕ)) ≤ ((microPrimes j).card : ℝ) := by
      have h1 : (40 : ℝ) ^ (10 : ℕ) * (Real.log (n : ℝ)) ^ (10 : ℕ) ≤
          (1 / 50 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 1000) / 2) / Real.log (n : ℝ) := by
        rw [le_div_iff₀ hlogn_pos]
        have hpow11 : (Real.log (n : ℝ)) ^ (10 : ℕ) * Real.log (n : ℝ) =
            (Real.log (n : ℝ)) ^ (11 : ℕ) := by ring
        have hpol' : (40 : ℝ) ^ (10 : ℕ) * (Real.log (n : ℝ)) ^ (11 : ℕ) ≤
            (1 / 50 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 1000) / 2) := by
          linarith only [hpol]
        calc (40 : ℝ) ^ (10 : ℕ) * (Real.log (n : ℝ)) ^ (10 : ℕ) * Real.log (n : ℝ)
            = (40 : ℝ) ^ (10 : ℕ) * ((Real.log (n : ℝ)) ^ (10 : ℕ) * Real.log (n : ℝ)) := by ring
          _ = (40 : ℝ) ^ (10 : ℕ) * (Real.log (n : ℝ)) ^ (11 : ℕ) := by rw [hpow11]
          _ ≤ (1 / 50 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 1000) / 2) := hpol'
      have h2 : (1 / 50 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 1000) / 2) / Real.log (n : ℝ) ≤
          (1 / 50 : ℝ) * x / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx_ge_n3 (by norm_num)) hlogn_pos.le
      linarith only [hT0_10, h1, h2, hcard_ge_logn]
    exact_mod_cast hcard_ge_T0
  exact ⟨hj40, h29, hcard_ge_logn, hT0_pow10⟩

/-! ### Section 2: Universal All-Scales Bit-Reversal Pairing and Proportional Slicing -/

private lemma bitRevNat_even_lt {k u : ℕ} (hk : 1 ≤ k) (heven : u % 2 = 0) :
    bitRevNat k u < 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]
  unfold bitRevNat
  rw [heven, zero_mul, zero_add]
  exact bitRevNat_lt m (u / 2)

private lemma card_even_Icc_ge {a b : ℕ} (hab : a ≤ b) :
    b - a + 1 ≤ 2 * ((Finset.Icc a b).filter (fun u => u % 2 = 0)).card + 1 := by
  set E := (Finset.Icc a b).filter (fun u => u % 2 = 0)
  set O := (Finset.Icc a b).filter (fun u => ¬ u % 2 = 0)
  have hpart : E.card + O.card = (Finset.Icc a b).card := by
    exact Finset.card_filter_add_card_filter_not (s := Finset.Icc a b) (p := fun u => u % 2 = 0)
  have hcard_Icc : (Finset.Icc a b).card = b + 1 - a := Nat.card_Icc a b
  have hO_le : O.card ≤ E.card + 1 := by
    have hsub : (O.erase a).image (fun u => u - 1) ⊆ E := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      rw [Finset.mem_erase] at hu
      simp only [O, Finset.mem_filter, Finset.mem_Icc] at hu
      simp only [E, Finset.mem_filter, Finset.mem_Icc]
      omega
    have hinj : Set.InjOn (fun u => u - 1) (O.erase a : Set ℕ) := by
      intro u1 hu1 u2 hu2 heq
      rw [Finset.mem_coe, Finset.mem_erase] at hu1 hu2
      simp only [O, Finset.mem_filter, Finset.mem_Icc] at hu1 hu2
      dsimp only at heq
      omega
    have h1 : (O.erase a).card ≤ E.card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have h2 : O.card ≤ (O.erase a).card + 1 := by
      by_cases ha : a ∈ O
      · have := Finset.card_erase_add_one ha; omega
      · rw [Finset.erase_eq_of_notMem ha]; omega
    omega
  omega

private lemma contiguous_fiber_eq_Ico {M : ℕ} {α : Type*} [DecidableEq α]
    {f : Fin M → α} (hcont : ContiguousFibers f) (x : α)
    (hne : (Finset.univ.filter (fun i : Fin M => f i = x)).Nonempty) :
    ∃ L, L + (Finset.univ.filter (fun i : Fin M => f i = x)).card ≤ M ∧
      ∀ i : Fin M, f i = x ↔ L ≤ i.val ∧ i.val < L + (Finset.univ.filter (fun j : Fin M => f j = x)).card := by
  set S := Finset.univ.filter (fun i : Fin M => f i = x)
  let imin := S.min' hne
  let imax := S.max' hne
  have hmin_mem : imin ∈ S := Finset.min'_mem S hne
  have hmax_mem : imax ∈ S := Finset.max'_mem S hne
  have hS_eq : S = Finset.Icc imin imax := by
    ext i
    rw [Finset.mem_Icc]
    constructor
    · intro hi
      exact ⟨Finset.min'_le S i hi, Finset.le_max' S i hi⟩
    · rintro ⟨h1, h2⟩
      have hmin_eq : f imin = x := (Finset.mem_filter.mp hmin_mem).2
      have hmax_eq : f imax = x := (Finset.mem_filter.mp hmax_mem).2
      have hfi : f i = f imin := (hcont imin i imax h1 h2 (hmin_eq.trans hmax_eq.symm)).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi.trans hmin_eq⟩
  have hcard : S.card = imax.val + 1 - imin.val := by
    rw [hS_eq, Fin.card_Icc]
  have hle_min_max : imin.val ≤ imax.val := Finset.min'_le S imax hmax_mem
  refine ⟨imin.val, by omega, fun i => ?_⟩
  have hi_iff : f i = x ↔ i ∈ S := by simp [S]
  rw [hi_iff, hS_eq, Finset.mem_Icc, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
  have hcard_icc : (Finset.Icc imin imax).card = imax.val + 1 - imin.val := Fin.card_Icc imin imax
  omega

/-- **Universal All-Scales Bit-Reversal Pairing on arbitrary `Fin M`:**
For any `M : ℕ` and any two arrays `A : Fin M → α` and `B : Fin M → β`, there exists a permutation
`π : Equiv.Perm (Fin M)` such that for every `(a, b)` simultaneously,
`#{i | A i = a ∧ B (π i) = b} ≤ 48 * m_A(a) * m_B(b) / M + 4`. -/
theorem bitRev_general_pairing {M : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Fin M → α) (B : Fin M → β) :
    ∃ π : Equiv.Perm (Fin M), ∀ a b,
      (Finset.univ.filter fun i : Fin M => A i = a ∧ B (π i) = b).card ≤
        48 * (Finset.univ.filter fun i : Fin M => A i = a).card *
             (Finset.univ.filter fun j : Fin M => B j = b).card / M + 4 := by
  by_cases hM1 : M ≤ 1
  · refine ⟨Equiv.refl _, fun a b => ?_⟩
    simp only [Equiv.refl_apply]
    have hcard : (Finset.univ.filter fun i : Fin M => A i = a ∧ B i = b).card ≤ M := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin M => A i = a ∧ B i = b)
    calc (Finset.univ.filter fun i : Fin M => A i = a ∧ B i = b).card
        ≤ M := hcard
      _ ≤ 4 := by omega
      _ ≤ 48 * (Finset.univ.filter fun i : Fin M => A i = a).card *
               (Finset.univ.filter fun j : Fin M => B j = b).card / M + 4 := Nat.le_add_left 4 _
  have hM2 : 2 ≤ M := by omega
  obtain ⟨σA, hcontA⟩ := exists_perm_contiguous_fibers A
  obtain ⟨σB, hcontB⟩ := exists_perm_contiguous_fibers B
  let A' : Fin M → α := A ∘ σA
  let B' : Fin M → β := B ∘ σB
  set k := Nat.clog 2 M
  have hk_ge1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have hle : M ≤ 2 ^ k := Nat.le_pow_clog (by decide) M
    rw [hk0', pow_zero] at hle
    omega
  have hM_le_2k : M ≤ 2 ^ k := Nat.le_pow_clog (by decide) M
  have h2km1_lt_M : 2 ^ (k - 1) < M :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (show k - 1 < k by omega)
  -- Rank `x : Fin M` by `bitRevNat k x.val`.
  let f : Fin M → ℕ := fun x => bitRevNat k x.val
  have hf_inj : Function.Injective f := by
    intro x y heq
    apply Fin.ext
    have hx : x.val < 2 ^ k := lt_of_lt_of_le x.isLt hM_le_2k
    have hy : y.val < 2 ^ k := lt_of_lt_of_le y.isLt hM_le_2k
    have h1 := bitRevNat_involutive k x.val hx
    have h2 := bitRevNat_involutive k y.val hy
    dsimp only [f] at heq
    rw [heq] at h1
    omega
  let ρ : Equiv.Perm (Fin M) := Tuple.sort f
  have hρ_mono : Monotone (f ∘ ρ) := Tuple.monotone_sort f
  have hρ_strict : StrictMono (f ∘ ρ) := hρ_mono.strictMono_of_injective (hf_inj.comp ρ.injective)
  -- Define `π := σB ∘ ρ⁻¹ ∘ σA⁻¹` so `A (σA x) = A' x` and `B (π (σA x)) = B' (ρ⁻¹ x)`.
  let π : Equiv.Perm (Fin M) := (σA.symm.trans ρ.symm).trans σB
  refine ⟨π, fun a b => ?_⟩
  have hcardA : (Finset.univ.filter fun i : Fin M => A' i = a).card =
      (Finset.univ.filter fun i : Fin M => A i = a).card := by
    refine Finset.card_bij (fun i _ => σA i) ?_ ?_ ?_
    · intro i hi; simpa [A'] using hi
    · intro i1 _ i2 _ h; exact σA.injective h
    · intro j hj; exact ⟨σA.symm j, by simpa [A'] using hj, by simp⟩
  have hcardB : (Finset.univ.filter fun j : Fin M => B' j = b).card =
      (Finset.univ.filter fun j : Fin M => B j = b).card := by
    refine Finset.card_bij (fun j _ => σB j) ?_ ?_ ?_
    · intro j hj; simpa [B'] using hj
    · intro j1 _ j2 _ h; exact σB.injective h
    · intro j hj; exact ⟨σB.symm j, by simpa [B'] using hj, by simp⟩
  have hcard_pair : (Finset.univ.filter fun i : Fin M => A i = a ∧ B (π i) = b).card =
      (Finset.univ.filter fun x : Fin M => A' x = a ∧ B' (ρ.symm x) = b).card := by
    refine Finset.card_bij (fun i _ => σA.symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨by simpa [A'] using hi.1, ?_⟩
      simpa [B', π] using hi.2
    · intro i1 _ i2 _ h; exact σA.symm.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨σA x, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx.1, by simpa [B', π] using hx.2⟩
  rw [hcard_pair, ← hcardA, ← hcardB]
  set mA := (Finset.univ.filter fun i : Fin M => A' i = a).card
  set mB := (Finset.univ.filter fun j : Fin M => B' j = b).card
  by_cases hm0 : mA = 0 ∨ mB = 0
  · rcases hm0 with hA0 | hB0
    · have hemp : (Finset.univ.filter fun x : Fin M => A' x = a ∧ B' (ρ.symm x) = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ ⟨hxA, _⟩
        have hpos : 0 < mA := Finset.card_pos.mpr ⟨x, by simp [hxA]⟩
        omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · have hemp : (Finset.univ.filter fun x : Fin M => A' x = a ∧ B' (ρ.symm x) = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ ⟨_, hxB⟩
        have hpos : 0 < mB := Finset.card_pos.mpr ⟨ρ.symm x, by simp [hxB]⟩
        omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  push Not at hm0
  have hmA_pos : 0 < mA := Nat.pos_of_ne_zero hm0.1
  have hmB_pos : 0 < mB := Nat.pos_of_ne_zero hm0.2
  obtain ⟨LA, hLA_le, hA_iff⟩ := contiguous_fiber_eq_Ico hcontA a (Finset.card_pos.mp hmA_pos)
  obtain ⟨LB, hLB_le, hB_iff⟩ := contiguous_fiber_eq_Ico hcontB b (Finset.card_pos.mp hmB_pos)
  change LA + mA ≤ M at hLA_le
  change LB + mB ≤ M at hLB_le
  -- Image of `[LB, LB + mB)` under `f ∘ ρ` lies in `[u_min, u_max]` with `u_max - u_min + 1 ≤ 2 * mB + 1`.
  let jMin : Fin M := ⟨LB, by omega⟩
  let jMax : Fin M := ⟨LB + mB - 1, by omega⟩
  set uMin := (f ∘ ρ) jMin
  set uMax := (f ∘ ρ) jMax
  have hu_le : uMin ≤ uMax := hρ_mono (by simp [jMin, jMax]; omega)
  have huMax_lt : uMax < 2 ^ k := bitRevNat_lt k (ρ jMax).val
  -- Every even `u ∈ [uMin, uMax]` has `bitRevNat k u < 2^(k-1) < M`, hence maps into `[LB, LB + mB)`.
  have heven_le_mB : ((Finset.Icc uMin uMax).filter (fun u => u % 2 = 0)).card ≤ mB := by
    have hinj_even : ((Finset.Icc uMin uMax).filter (fun u => u % 2 = 0)).card ≤
        (Finset.Ico LB (LB + mB)).card := by
      refine Finset.card_le_card_of_injOn
        (fun u => if h : bitRevNat k u < M then (ρ.symm ⟨bitRevNat k u, h⟩).val else 0) ?_ ?_
      · intro u hu
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hu
        have hlt_M : bitRevNat k u < M := lt_trans (bitRevNat_even_lt hk_ge1 hu.2) h2km1_lt_M
        simp only [dite_eq_left hlt_M, Finset.mem_coe, Finset.mem_Ico]
        set x0 : Fin M := ⟨bitRevNat k u, hlt_M⟩
        set j0 : Fin M := ρ.symm x0
        have hfj0 : (f ∘ ρ) j0 = u := by
          simp only [Function.comp_apply, j0, Equiv.apply_symm_apply, f, x0]
          exact bitRevNat_involutive k u (lt_of_le_of_lt hu.1.2 huMax_lt)
        have hj_lo : jMin ≤ j0 := by
          by_contra hlt
          have := hρ_strict (lt_of_not_ge hlt)
          omega
        have hj_hi : j0 ≤ jMax := by
          by_contra hlt
          have := hρ_strict (lt_of_not_ge hlt)
          omega
        simp only [Fin.le_iff_val_le_val, jMin, jMax] at hj_lo hj_hi
        omega
      · intro u1 hu1 u2 hu2 heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hu1 hu2
        have hlt1 : bitRevNat k u1 < M := lt_trans (bitRevNat_even_lt hk_ge1 hu1.2) h2km1_lt_M
        have hlt2 : bitRevNat k u2 < M := lt_trans (bitRevNat_even_lt hk_ge1 hu2.2) h2km1_lt_M
        simp only [dite_eq_left hlt1, dite_eq_left hlt2] at heq
        have hj_eq : ρ.symm ⟨bitRevNat k u1, hlt1⟩ = ρ.symm ⟨bitRevNat k u2, hlt2⟩ := Fin.ext heq
        have hx_eq : (⟨bitRevNat k u1, hlt1⟩ : Fin M) = ⟨bitRevNat k u2, hlt2⟩ := ρ.symm.injective hj_eq
        have hbr : bitRevNat k u1 = bitRevNat k u2 := congrArg Fin.val hx_eq
        have h1 := bitRevNat_involutive k u1 (lt_of_le_of_lt hu1.1.2 huMax_lt)
        have h2 := bitRevNat_involutive k u2 (lt_of_le_of_lt hu2.1.2 huMax_lt)
        rw [hbr] at h1
        omega
    simpa [Nat.card_Ico] using hinj_even
  set L := uMax - uMin + 1
  have hL_le_3mB : L ≤ 3 * mB := by
    have := card_even_Icc_ge hu_le
    omega
  have hL_le_2k : L ≤ 2 ^ k := by omega
  have hmA_le_2k : mA ≤ 2 ^ k := by omega
  -- Embed `{x : Fin M | A' x = a ∧ B' (ρ.symm x) = b}` into the `bitRevEquiv k` rectangle.
  have hcard_le_rect :
      (Finset.univ.filter fun x : Fin M => A' x = a ∧ B' (ρ.symm x) = b).card ≤
      (Finset.univ.filter fun y : Fin (2 ^ k) =>
        LA ≤ y.val ∧ y.val < LA + mA ∧
        uMin ≤ (bitRevEquiv k y).val ∧ (bitRevEquiv k y).val < uMin + L).card := by
    refine Finset.card_le_card_of_injOn
      (fun x : Fin M => (⟨x.val, lt_of_lt_of_le x.isLt hM_le_2k⟩ : Fin (2 ^ k))) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hA_x := (hA_iff x).mp hx.1
      have hB_x := (hB_iff (ρ.symm x)).mp hx.2
      change LA ≤ x.val ∧ x.val < LA + mA at hA_x
      change LB ≤ (ρ.symm x).val ∧ (ρ.symm x).val < LB + mB at hB_x
      have hmin_le : jMin ≤ ρ.symm x := by
        simp only [Fin.le_iff_val_le_val, jMin]; omega
      have hmax_ge : ρ.symm x ≤ jMax := by
        simp only [Fin.le_iff_val_le_val, jMax]; omega
      have hu1 : uMin ≤ f x := by
        have := hρ_mono hmin_le
        simpa [uMin, Function.comp_apply] using this
      have hu2 : f x ≤ uMax := by
        have := hρ_mono hmax_ge
        simpa [uMax, Function.comp_apply] using this
      have hbr_val : (bitRevEquiv k ⟨x.val, lt_of_lt_of_le x.isLt hM_le_2k⟩).val = f x := rfl
      rw [hbr_val]
      exact ⟨hA_x.1, hA_x.2, hu1, by omega⟩
    · intro x1 _ x2 _ h
      dsimp only at h
      exact Fin.ext (congrArg (Fin.val : Fin (2 ^ k) → ℕ) h)
  have hrect := bitRev_interval_card k LA mA uMin L hmA_le_2k hL_le_2k
  have hdiv_le : 16 * mA * L / 2 ^ k ≤ 48 * mA * mB / M := by
    have hnum : 16 * mA * L ≤ 48 * mA * mB := by nlinarith
    calc 16 * mA * L / 2 ^ k
        ≤ 48 * mA * mB / 2 ^ k := Nat.div_le_div_right hnum
      _ ≤ 48 * mA * mB / M := Nat.div_le_div_left hM_le_2k (by omega)
  omega

/-- Collapse an indexed array `v : Fin M → ℕ` into its multiplicity `Finsupp`. -/
noncomputable def collapseArray {M : ℕ} (v : Fin M → ℕ) : ℕ →₀ ℕ :=
  ∑ i : Fin M, Finsupp.single (v i) 1

lemma collapseArray_apply {M : ℕ} (v : Fin M → ℕ) (x : ℕ) :
    collapseArray v x = (Finset.univ.filter fun i : Fin M => v i = x).card := by
  unfold collapseArray
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]

lemma collapseArray_sum {M : ℕ} (v : Fin M → ℕ) :
    (collapseArray v).sum (fun _ c => c) = M := by
  classical
  have h1 : ∀ (s : Finset (Fin M)),
      (∑ i ∈ s, Finsupp.single (v i) (1 : ℕ)).sum (fun _ c => c) = s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.sum_add_index' (by simp) (by intros; ring),
        Finsupp.sum_single_index (by simp), ih, Finset.card_insert_of_notMem ha]
      omega
  simpa [collapseArray] using h1 Finset.univ

lemma collapseArray_prod {M : ℕ} (v : Fin M → ℕ) :
    (collapseArray v).prod (fun x c => x ^ c) = ∏ i : Fin M, v i := by
  classical
  have h1 : ∀ (s : Finset (Fin M)),
      (∑ i ∈ s, Finsupp.single (v i) (1 : ℕ)).prod (fun x c => x ^ c) = ∏ i ∈ s, v i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha,
        Finsupp.prod_add_index' (by intro _; exact pow_zero _) (by intro _ _ _; exact pow_add _ _ _),
        Finsupp.prod_single_index (pow_zero _), pow_one, ih, Finset.prod_insert ha]
  simpa [collapseArray] using h1 Finset.univ

/-- Expand any multiplicity `Finsupp` `m : ℕ →₀ ℕ` into an indexed array `v : Fin (m.sum fun _ c => c) → ℕ`
with exact fibers and exact product. -/
theorem exists_expandFinsupp (m : ℕ →₀ ℕ) :
    ∃ v : Fin (m.sum fun _ c => c) → ℕ,
      (∀ x, (Finset.univ.filter fun i => v i = x).card = m x) ∧
      (∏ i, v i = m.prod fun x c => x ^ c) := by
  classical
  set S : Finset (Σ x : ℕ, Fin (m x)) :=
    m.support.sigma (fun x => (Finset.univ : Finset (Fin (m x))))
  have hcard : S.card = m.sum (fun _ c => c) := by
    rw [Finset.card_sigma, Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => by simp
  let e : Fin (m.sum fun _ c => c) ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let v : Fin (m.sum fun _ c => c) → ℕ := fun i => (e i).1.1
  refine ⟨v, ?_, ?_⟩
  · intro x
    have hbij : (Finset.univ.filter fun i => v i = x).card =
        (S.filter fun p => p.1 = x).card := by
      refine Finset.card_bij (fun i _ => (e i).1) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_filter.mpr ⟨(e i).2, hi⟩
      · intro i1 _ i2 _ heq
        exact e.injective (Subtype.ext heq)
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨e.symm ⟨p, hp.1⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, v, Equiv.apply_symm_apply]
        exact hp.2
    rw [hbij]
    by_cases hmx : x ∈ m.support
    · have heq : (S.filter fun p => p.1 = x).card = (Finset.univ : Finset (Fin (m x))).card := by
        refine Finset.card_bij (fun p hp => cast (by rw [(Finset.mem_filter.mp hp).2]) p.2) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p1 hp1 p2 hp2 hcast
          have h1 : p1.1 = x := (Finset.mem_filter.mp hp1).2
          have h2 : p2.1 = x := (Finset.mem_filter.mp hp2).2
          cases p1 with | mk x1 y1 =>
          cases p2 with | mk x2 y2 =>
          dsimp only at h1 h2 hcast
          subst h1; subst h2
          simpa using hcast
        · intro y _
          refine ⟨⟨x, y⟩, ?_, by simp⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_sigma.mpr ⟨hmx, Finset.mem_univ y⟩, rfl⟩
      rw [heq, Finset.card_fin]
    · have hzero : m x = 0 := Finsupp.notMem_support_iff.mp hmx
      rw [hzero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp heq
      have hmem := (Finset.mem_sigma.mp hp).1
      rw [heq] at hmem
      exact hmx hmem
  · have hprod1 : ∏ i, v i = ∏ p ∈ S, p.1 := by
      calc ∏ i, v i = ∏ s : S, s.1.1 := Equiv.prod_comp e (fun s : S => s.1.1)
        _ = ∏ p ∈ S, p.1 := Finset.prod_coe_sort S (fun p => p.1)
    rw [hprod1, Finset.prod_sigma, Finsupp.prod]
    refine Finset.prod_congr rfl fun x _ => by simp

/-- **Proportional Slicing Theorem:** Any multiplicity `Finsupp` `m : ℕ →₀ ℕ` of total mass
`R = m.sum (fun _ c => c)` can be partitioned across a finite index set `ι` with prescribed slice
sizes `M : ι → ℕ` (`∑ k, M k = R`) so that every slice `k` has exact mass `M k`, exact sum
`∑ k, slice k = m`, and per-item multiplicity `slice k x ≤ 48 * M k * m x / R + 4`. -/
theorem proportional_slice {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (m : ℕ →₀ ℕ) (M : ι → ℕ)
    (hsum : ∑ k ∈ I, M k = m.sum fun _ c => c) :
    ∃ slice : ι → (ℕ →₀ ℕ),
      (∑ k ∈ I, slice k = m) ∧
      (∀ k ∈ I, (slice k).sum (fun _ c => c) = M k) ∧
      (∀ k ∈ I, ∀ x, slice k x ≤ 48 * M k * m x / (m.sum fun _ c => c) + 4) := by
  classical
  set R := m.sum fun _ c => c
  obtain ⟨v, hv_fib, _⟩ := exists_expandFinsupp m
  -- Build a label array `L : Fin R → ι` where each `k ∈ I` appears `M k` times.
  set S_lab : Finset (Σ k : ι, Fin (M k)) := I.sigma (fun k => (Finset.univ : Finset (Fin (M k))))
  have hcard_lab : S_lab.card = R := by
    rw [Finset.card_sigma, ← hsum]
    refine Finset.sum_congr rfl fun k _ => by simp
  let e_lab : Fin R ≃ S_lab := (Fintype.equivFinOfCardEq (by simp [hcard_lab])).symm
  let L : Fin R → ι := fun j => (e_lab j).1.1
  have hL_fib : ∀ k ∈ I, (Finset.univ.filter fun j : Fin R => L j = k).card = M k := by
    intro k hk
    have hbij : (Finset.univ.filter fun j : Fin R => L j = k).card =
        (S_lab.filter fun p => p.1 = k).card := by
      refine Finset.card_bij (fun j _ => (e_lab j).1) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_filter.mpr ⟨(e_lab j).2, hj⟩
      · intro j1 _ j2 _ heq; exact e_lab.injective (Subtype.ext heq)
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨e_lab.symm ⟨p, hp.1⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, L, Equiv.apply_symm_apply]
        exact hp.2
    rw [hbij]
    have heq : (S_lab.filter fun p => p.1 = k).card = (Finset.univ : Finset (Fin (M k))).card := by
      refine Finset.card_bij (fun p hp => cast (by rw [(Finset.mem_filter.mp hp).2]) p.2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 hp1 p2 hp2 hcast
        have h1 : p1.1 = k := (Finset.mem_filter.mp hp1).2
        have h2 : p2.1 = k := (Finset.mem_filter.mp hp2).2
        cases p1 with | mk k1 y1 =>
        cases p2 with | mk k2 y2 =>
        dsimp only at h1 h2 hcast
        subst h1; subst h2
        simpa using hcast
      · intro y _
        refine ⟨⟨k, y⟩, ?_, by simp⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_sigma.mpr ⟨hk, Finset.mem_univ y⟩, rfl⟩
    rw [heq, Finset.card_fin]
  have hL_mem : ∀ j : Fin R, L j ∈ I := fun j => (Finset.mem_sigma.mp (e_lab j).2).1
  obtain ⟨π, hπ⟩ := bitRev_general_pairing v L
  let slice : ι → (ℕ →₀ ℕ) := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin R => L (π i) = k), Finsupp.single (v i) 1
  have hslice_apply : ∀ k x,
      slice k x = (Finset.univ.filter fun i : Fin R => v i = x ∧ L (π i) = k).card := by
    intro k x
    dsimp only [slice]
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  refine ⟨slice, ?_, ?_, ?_⟩
  · ext x
    rw [Finsupp.finsetSum_apply]
    simp_rw [hslice_apply]
    rw [← Finset.card_biUnion]
    · have hunion : I.biUnion (fun k => Finset.univ.filter fun i : Fin R => v i = x ∧ L (π i) = k) =
          Finset.univ.filter (fun i : Fin R => v i = x) := by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨L (π i), hL_mem (π i), h, rfl⟩⟩
      rw [hunion, hv_fib x]
    · intro k1 _ k2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  · intro k hk
    have hsum_s : ∀ s : Finset (Fin R),
        (∑ i ∈ s, Finsupp.single (v i) (1 : ℕ)).sum (fun _ c => c) = s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.sum_add_index' (by simp) (by intros; ring),
          Finsupp.sum_single_index (by simp), ih, Finset.card_insert_of_notMem ha]
        omega
    rw [hsum_s]
    have hbij : (Finset.univ.filter fun i : Fin R => L (π i) = k).card =
        (Finset.univ.filter fun j : Fin R => L j = k).card := by
      refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
      · intro i hi; simpa using hi
      · intro i1 _ i2 _ h; exact π.injective h
      · intro j hj; exact ⟨π.symm j, by simpa using hj, by simp⟩
    rw [hbij, hL_fib k hk]
  · intro k hk x
    rw [hslice_apply]
    have hb := hπ x k
    rw [hv_fib x, hL_fib k hk] at hb
    simpa [mul_comm, mul_left_comm, mul_assoc] using hb

/-- Elementary divisor bound: every positive integer `c` has at most `2 ^ Ω(c)` divisors. -/
theorem divisors_card_le_two_pow_omega {c : ℕ} (hc : 0 < c) :
    c.divisors.card ≤ 2 ^ c.primeFactorsList.length := by
  have h1 : c.divisors.card = ∏ p ∈ c.primeFactors, (c.factorization p + 1) :=
    Nat.card_divisors hc.ne'
  have h2 : ∏ p ∈ c.primeFactors, (c.factorization p + 1) ≤
      ∏ p ∈ c.primeFactors, 2 ^ (c.factorization p) := by
    refine Finset.prod_le_prod fun p _ => ?_
    exact Nat.succ_le_of_lt (Nat.lt_two_pow_self)
  have h3 : ∏ p ∈ c.primeFactors, 2 ^ (c.factorization p) =
      2 ^ (∑ p ∈ c.primeFactors, c.factorization p) := by
    rw [Finset.prod_pow_eq_pow_sum]
  have h4 : ∑ p ∈ c.primeFactors, c.factorization p = c.primeFactorsList.length := by
    have hgen : ∀ n : ℕ, 0 < n → ∑ p ∈ n.primeFactors, n.factorization p = n.primeFactorsList.length := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn
        by_cases h1n : n = 1
        · subst h1n; simp
        · obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd h1n
          obtain ⟨m, rfl⟩ := hqdvd
          have hm_pos : 0 < m := Nat.pos_of_mul_pos_left hn
          have hm_lt : m < q * m := lt_mul_of_one_lt_left hm_pos hq.one_lt
          have hfac : (q * m).factorization = q.factorization + m.factorization :=
            Nat.factorization_mul hq.ne_zero hm_pos.ne'
          have hsum_add : ∑ p ∈ (q * m).primeFactors, (q * m).factorization p =
              (∑ p ∈ q.primeFactors, q.factorization p) + (∑ p ∈ m.primeFactors, m.factorization p) := by
            have h1' : ∑ p ∈ (q * m).primeFactors, (q * m).factorization p =
                (q * m).factorization.sum fun _ e => e := rfl
            rw [h1', hfac, Finsupp.sum_add_index' (by simp) (by intros; ring)]
            rfl
          have hq_sum : ∑ p ∈ q.primeFactors, q.factorization p = 1 := by
            rw [hq.primeFactors, Finset.sum_singleton, hq.factorization_self]
          have hlen : (q * m).primeFactorsList.length = m.primeFactorsList.length + 1 := by
            have hperm := Nat.perm_primeFactorsList_mul hq.ne_zero hm_pos.ne'
            rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hq, List.length_singleton]
            omega
          rw [hsum_add, hq_sum, ih m hm_lt hm_pos, hlen]
          omega
    exact hgen c hc
  rw [h1]
  exact h2.trans (by rw [h3, h4])

/-! ### Section 3: Sequential `U₁`-Seeded Multiplicity Induction & Pairwise-Distinct Realization -/

/-- Consecutive target-window membership in `Finset.Ioc n (2 * n)`:
for any `r ≥ 1` positive factors `x : Fin r → ℕ` whose micro-shells sum into the consecutive window
`[T0 n, T0 n + 19 - r]`, their product strictly lies in `(n, 2 * n]`. -/
theorem prod_mem_Ioc_of_microShell_window {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (x : Fin r → ℕ) (hx : ∀ i, 1 ≤ x i)
    (hlo : T0 n ≤ ∑ i, microShell (x i))
    (hhi : (∑ i, microShell (x i)) + r ≤ T0 n + 19) :
    (∏ i, x i) ∈ Finset.Ioc n (2 * n) := by
  rw [Finset.mem_Ioc]
  have hT0_def : T0 n = Nat.log 2 (n ^ 20) + 1 := rfl
  have hn20_lt : n ^ 20 < 2 ^ (T0 n) := by
    rw [hT0_def]
    exact Nat.lt_pow_succ_log_self (by decide) (n ^ 20)
  have h2pow_le : 2 ^ (∑ i, microShell (x i)) ≤ (∏ i, x i) ^ 20 := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
    exact Finset.prod_le_prod fun i _ => ((microShell_eq_iff (hx i)).mp rfl).1
  have hprod_gt : n < ∏ i, x i := by
    have hlt20 : n ^ 20 < (∏ i, x i) ^ 20 :=
      lt_of_lt_of_le (lt_of_lt_of_le hn20_lt (Nat.pow_le_pow_right (by decide) hlo)) h2pow_le
    exact (Nat.pow_lt_pow_iff_left (by decide : 20 ≠ 0)).mp hlt20
  have hprod_lt20 : (∏ i, x i) ^ 20 < 2 ^ ((∑ i, microShell (x i)) + r) := by
    have hsum_succ : (∑ i : Fin r, (microShell (x i) + 1)) = (∑ i, microShell (x i)) + r := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
    rw [← hsum_succ, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    exact Finset.prod_lt_prod_of_nonempty₀ (fun i _ => pow_pos (by have := hx i; omega) 20)
      (fun i _ => ((microShell_eq_iff (hx i)).mp rfl).2) hne
  have h2pow_upper : 2 ^ ((∑ i, microShell (x i)) + r) ≤ (2 * n) ^ 20 := by
    have h1 : 2 ^ ((∑ i, microShell (x i)) + r) ≤ 2 ^ (Nat.log 2 (n ^ 20) + 20) := by
      apply Nat.pow_le_pow_right (by decide)
      omega
    have h2 : 2 ^ (Nat.log 2 (n ^ 20) + 20) ≤ (2 * n) ^ 20 := by
      rw [pow_add, mul_pow, mul_comm (2 ^ 20)]
      exact Nat.mul_le_mul_right (2 ^ 20) (Nat.pow_log_le_self 2 (by positivity : n ^ 20 ≠ 0))
    exact h1.trans h2
  have hprod_le : ∏ i, x i ≤ 2 * n := by
    have hlt20 : (∏ i, x i) ^ 20 < (2 * n) ^ 20 := lt_of_lt_of_le hprod_lt20 h2pow_upper
    exact le_of_lt ((Nat.pow_lt_pow_iff_left (by decide : 20 ≠ 0)).mp hlt20)
  exact ⟨hprod_gt, hprod_le⟩

/-- Two-part wrapper for `prod_mem_Ioc_of_microShell_window`: for seed `u`, intermediate factors
`bs : List ℕ`, and finishing prime `q`, if their micro-shells sum into `[T0 n, T0 n + 19 - (bs.length + 2)]`,
then `(u * bs.prod) * q ∈ Finset.Ioc n (2 * n)`. -/
theorem mul_mem_Ioc_of_microShell_window {n u q : ℕ} (bs : List ℕ)
    (hn : 1 ≤ n) (hu : 1 ≤ u) (hq : 1 ≤ q) (hbs : ∀ b ∈ bs, 1 ≤ b)
    (hlo : T0 n ≤ microShell u + (bs.map microShell).sum + microShell q)
    (hhi : microShell u + (bs.map microShell).sum + microShell q + (bs.length + 2) ≤ T0 n + 19) :
    (u * bs.prod) * q ∈ Finset.Ioc n (2 * n) := by
  let L : List ℕ := u :: (bs ++ [q])
  have hlen : L.length = bs.length + 2 := by simp [L]
  let x : Fin L.length → ℕ := fun i => L[i]
  have hx_pos : ∀ i : Fin L.length, 1 ≤ x i := by
    intro i
    have hmem : x i ∈ L := List.getElem_mem i.isLt
    simp only [L, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | hmem | h2
    · rw [h1]; exact hu
    · exact hbs _ hmem
    · rw [h2]; exact hq
  have hprod_eq : ∏ i : Fin L.length, x i = (u * bs.prod) * q := by
    have h1 : ∏ i : Fin L.length, L[i] = L.prod := by
      rw [← List.prod_ofFn]
      congr 1
      exact List.ofFn_getElem
    rw [h1]
    simp [L, mul_assoc]
  have hsum_eq : ∑ i : Fin L.length, microShell (x i) =
      microShell u + (bs.map microShell).sum + microShell q := by
    have h1 : ∑ i : Fin L.length, microShell L[i] = (L.map microShell).sum := by
      rw [← List.sum_ofFn]
      congr 1
      exact List.ext_getElem (by simp only [List.length_ofFn, List.length_map])
        (fun k hk1 hk2 => by simp only [List.getElem_ofFn, List.getElem_map]; rfl)
    rw [h1]
    simp [L, add_assoc]
  rw [← hprod_eq]
  exact prod_mem_Ioc_of_microShell_window hn (by omega) x hx_pos (by omega) (by omega)

/-- Unique finishing-prime decomposition: if `q₁, q₂` are primes strictly exceeding all prime
factors of `a₁, a₂` respectively, then `a₁ * q₁ = a₂ * q₂` forces `q₁ = q₂` and `a₁ = a₂`. -/
theorem eq_of_mul_prime_gt {a₁ q₁ a₂ q₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (ha₁ : ∀ p, p.Prime → p ∣ a₁ → p < q₁)
    (ha₂ : ∀ p, p.Prime → p ∣ a₂ → p < q₂)
    (heq : a₁ * q₁ = a₂ * q₂) : q₁ = q₂ ∧ a₁ = a₂ := by
  have hle1 : q₁ ≤ q₂ := by
    have hd : q₁ ∣ a₂ * q₂ := heq ▸ dvd_mul_left q₁ a₁
    rcases hq₁.dvd_mul.mp hd with h1 | h2
    · exact le_of_lt (ha₂ q₁ hq₁ h1)
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp h2)
  have hle2 : q₂ ≤ q₁ := by
    have hd : q₂ ∣ a₁ * q₁ := heq.symm ▸ dvd_mul_left q₂ a₂
    rcases hq₂.dvd_mul.mp hd with h1 | h2
    · exact le_of_lt (ha₁ q₂ hq₂ h1)
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hq₂ hq₁).mp h2)
  have hqeq : q₁ = q₂ := le_antisymm hle1 hle2
  subst hqeq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq₁.pos heq⟩

/-- Unique `Z`-smooth / `Z`-rough factorization: if `u₁, u₂` have all prime factors `≤ Z` and
`w₁, w₂` have all prime factors `> Z`, then `u₁ * w₁ = u₂ * w₂` forces `u₁ = u₂` and `w₁ = w₂`. -/
theorem unique_smooth_rough_factorization {Z u₁ w₁ u₂ w₂ : ℕ}
    (hu₁ : 1 ≤ u₁) (hw₁ : 1 ≤ w₁) (hu₂ : 1 ≤ u₂) (hw₂ : 1 ≤ w₂)
    (hsm₁ : ∀ p, p.Prime → p ∣ u₁ → p ≤ Z)
    (hrg₁ : ∀ p, p.Prime → p ∣ w₁ → Z < p)
    (hsm₂ : ∀ p, p.Prime → p ∣ u₂ → p ≤ Z)
    (hrg₂ : ∀ p, p.Prime → p ∣ w₂ → Z < p)
    (heq : u₁ * w₁ = u₂ * w₂) : u₁ = u₂ ∧ w₁ = w₂ := by
  have hu_eq : u₁ = u₂ := by
    apply Nat.eq_of_factorization_eq (by omega) (by omega)
    intro p
    by_cases hp : p.Prime
    · by_cases hpZ : p ≤ Z
      · have hw10 : w₁.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd => by have := hrg₁ p hp hd; omega
        have hw20 : w₂.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd => by have := hrg₂ p hp hd; omega
        have hfac := congrArg (fun m : ℕ => m.factorization p) heq
        rw [Nat.factorization_mul (by omega) (by omega), Nat.factorization_mul (by omega) (by omega),
          Finsupp.add_apply, Finsupp.add_apply, hw10, hw20, add_zero, add_zero] at hfac
        exact hfac
      · have hu10 : u₁.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd => by have := hsm₁ p hp hd; omega
        have hu20 : u₂.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd => by have := hsm₂ p hp hd; omega
        rw [hu10, hu20]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  subst hu_eq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) heq⟩

/-- Bottom half of `microPrimes j` (used for intermediate factors in tie shell `j_i = j_r`). -/
def microPrimesLo (j : ℕ) : Finset ℕ :=
  let S := microPrimes j
  (Finset.univ.filter fun i : Fin S.card => i.val < S.card / 2).image (S.orderEmbOfFin rfl)

/-- Top half of `microPrimes j` (strictly reserved for finishing primes `q_r` in shell `j_r`). -/
def microPrimesHi (j : ℕ) : Finset ℕ :=
  let S := microPrimes j
  (Finset.univ.filter fun i : Fin S.card => S.card / 2 ≤ i.val).image (S.orderEmbOfFin rfl)

/-- Separating cutoff between `microPrimesLo j` (`≤ cutoff`) and `microPrimesHi j` (`> cutoff`). -/
def microPrimesCutoff (j : ℕ) : ℕ :=
  let S := microPrimes j
  if h : 0 < S.card / 2 then S.orderEmbOfFin rfl ⟨S.card / 2 - 1, by omega⟩ else 0

/-- Exact collision-hygiene specification of the half-split `(microPrimesLo j, microPrimesHi j, microPrimesCutoff j)`:
every prime in `microPrimesLo j` and every integer in strictly smaller micro-shells `< j` is
`≤ microPrimesCutoff j`, while every prime in `microPrimesHi j` is `> microPrimesCutoff j`. -/
theorem splitMicroPrimesHalf_spec {j : ℕ} (hcard : 2 ≤ (microPrimes j).card) :
    Disjoint (microPrimesLo j) (microPrimesHi j) ∧
    microPrimesLo j ∪ microPrimesHi j = microPrimes j ∧
    (microPrimesLo j).card = (microPrimes j).card / 2 ∧
    (microPrimesHi j).card = (microPrimes j).card - (microPrimes j).card / 2 ∧
    (∀ p ∈ microPrimesLo j, p ≤ microPrimesCutoff j) ∧
    (∀ q ∈ microPrimesHi j, microPrimesCutoff j < q) ∧
    (∀ x, 1 ≤ x → microShell x < j → x ≤ microPrimesCutoff j) ∧
    (∀ x, 1 ≤ x → microShell x < j → ∀ q, q.Prime → q ∣ x → q ≤ microPrimesCutoff j) := by
  set S := microPrimes j
  set e := S.orderEmbOfFin rfl
  set h := S.card / 2
  have hh_pos : 0 < h := by omega
  have hcut_eq : microPrimesCutoff j = e ⟨h - 1, by omega⟩ := by
    simp only [microPrimesCutoff, dite_eq_left hh_pos, S, e, h]
  have hcut_mem : microPrimesCutoff j ∈ S := by
    rw [hcut_eq]; exact Finset.orderEmbOfFin_mem S rfl _
  have hdisj : Disjoint (microPrimesLo j) (microPrimesHi j) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i1, hi1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨i2, hi2, heq⟩
    have hi_eq := e.injective heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    have hval := congrArg Fin.val hi_eq
    omega
  have hunion : microPrimesLo j ∪ microPrimesHi j = S := by
    ext x
    simp only [Finset.mem_union, microPrimesLo, microPrimesHi, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
      · exact Finset.orderEmbOfFin_mem S rfl i
      · exact Finset.orderEmbOfFin_mem S rfl i
    · intro hx
      have hmem_rng : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hmem_rng with ⟨i, rfl⟩
      by_cases hilt : i.val < h
      · exact Or.inl ⟨i, hilt, rfl⟩
      · have hdef : h = (microPrimes j).card / 2 := rfl
        exact Or.inr ⟨i, by omega, rfl⟩
  have hcard_lo : (microPrimesLo j).card = h := by
    rw [microPrimesLo, Finset.card_image_of_injective _ e.injective]
    have hbij : (Finset.univ.filter fun i : Fin S.card => i.val < h).card = (Finset.range h).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i1 _ i2 _ heq; exact Fin.ext heq
      · intro k hk
        have hklt : k < h := Finset.mem_range.mp hk
        exact ⟨⟨k, by omega⟩, by simp [hklt], rfl⟩
    rw [hbij, Finset.card_range]
  have hcard_hi : (microPrimesHi j).card = S.card - h := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard_lo] at hsum
    omega
  have hlo_le : ∀ p ∈ microPrimesLo j, p ≤ microPrimesCutoff j := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hcut_eq]
    have hdef : h = (microPrimes j).card / 2 := rfl
    exact e.monotone (Fin.le_def.mpr (by dsimp only; omega))
  have hhi_gt : ∀ q ∈ microPrimesHi j, microPrimesCutoff j < q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hcut_eq]
    have hdef : h = (microPrimes j).card / 2 := rfl
    exact e.strictMono (Fin.lt_def.mpr (by dsimp only; omega))
  have hlt_le : ∀ x, 1 ≤ x → microShell x < j → x ≤ microPrimesCutoff j := by
    intro x _ hxsh
    have hcut_sh : microShell (microPrimesCutoff j) = j := (mem_microPrimes_iff.mp hcut_mem).2
    exact le_of_lt (microShell_lt_imp_lt (by omega))
  refine ⟨hdisj, hunion, hcard_lo, hcard_hi, hlo_le, hhi_gt, hlt_le, ?_⟩
  intro x hx hxsh q _ hqdvd
  exact le_trans (Nat.le_of_dvd (by omega) hqdvd) (hlt_le x hx hxsh)

/-- Recursive multiplicative constant for `m`-fold sequential `bitRev_general_pairing`. -/
noncomputable def seqAlpha (m D : ℕ) : ℝ :=
  match m with
  | 0 => 1
  | 1 => 1
  | k + 2 => 48 * (2 : ℝ) ^ ((k + 2) * D) * seqAlpha (k + 1) D

/-- Recursive additive error constant for `m`-fold sequential `bitRev_general_pairing`, independent
of `M, n, t, A`. -/
noncomputable def seqBeta (m D : ℕ) (E0 : ℝ) : ℝ :=
  match m with
  | 0 => 0
  | 1 => E0
  | k + 2 =>
    (2 : ℝ) ^ ((k + 2) * D) *
      (48 * (seqBeta (k + 1) D E0 + E0 + seqBeta (k + 1) D E0 * E0) + 4)

lemma seqAlpha_pos (m D : ℕ) : 0 < seqAlpha m D := by
  induction m with
  | zero => simp [seqAlpha]
  | succ k ih =>
    cases k with
    | zero => simp [seqAlpha]
    | succ k' =>
      simp only [seqAlpha]
      positivity

lemma seqBeta_nonneg (m D : ℕ) {E0 : ℝ} (hE0 : 0 ≤ E0) : 0 ≤ seqBeta m D E0 := by
  induction m with
  | zero => simp [seqBeta]
  | succ k ih =>
    cases k with
    | zero => simpa [seqBeta] using hE0
    | succ k' =>
      simp only [seqBeta]
      positivity

/-- One-step array pairing via `bitRev_general_pairing`: valid for ALL `M ≥ 1` (even `M = 1`!)
with zero `(log n)` blowup in the additive error when `A_X ≤ x_min` and `A_Y ≤ y_min`. -/
theorem pairTwoArrays_bitRev {M D_X D_Y x_min y_min : ℕ} {A_X A_Y E_X E_Y : ℝ}
    (X Y : Fin M → ℕ)
    (hM : 1 ≤ M) (hx_min : 1 ≤ x_min) (hy_min : 1 ≤ y_min)
    (hAX : 0 ≤ A_X) (hAY : 0 ≤ A_Y) (hEX : 0 ≤ E_X) (hEY : 0 ≤ E_Y)
    (hAX_le : A_X ≤ (x_min : ℝ)) (hAY_le : A_Y ≤ (y_min : ℝ))
    (hX_ge : ∀ i, x_min ≤ X i) (hY_ge : ∀ j, y_min ≤ Y j)
    (hX_D : ∀ i, (X i).primeFactorsList.length ≤ D_X)
    (hY_D : ∀ j, (Y j).primeFactorsList.length ≤ D_Y)
    (hX_fib : ∀ x, x_min ≤ x →
      ((Finset.univ.filter fun i : Fin M => X i = x).card : ℝ) ≤ (M : ℝ) * A_X / (x : ℝ) + E_X)
    (hY_fib : ∀ y, y_min ≤ y →
      ((Finset.univ.filter fun j : Fin M => Y j = y).card : ℝ) ≤ (M : ℝ) * A_Y / (y : ℝ) + E_Y) :
    ∃ π : Equiv.Perm (Fin M),
      let Z : Fin M → ℕ := fun i => X i * Y (π i)
      (∀ i, x_min * y_min ≤ Z i) ∧
      (∀ i, (Z i).primeFactorsList.length ≤ D_X + D_Y) ∧
      (∏ i, Z i = (∏ i, X i) * (∏ j, Y j)) ∧
      (∀ z, x_min * y_min ≤ z →
        ((Finset.univ.filter fun i : Fin M => Z i = z).card : ℝ) ≤
          (M : ℝ) * (48 * (2 : ℝ) ^ (D_X + D_Y) * A_X * A_Y) / (z : ℝ) +
          (2 : ℝ) ^ (D_X + D_Y) * (48 * (E_X + E_Y + E_X * E_Y) + 4)) := by
  classical
  obtain ⟨π, hπ⟩ := bitRev_general_pairing X Y
  refine ⟨π, ?_, ?_, ?_, ?_⟩
  · intro i; exact Nat.mul_le_mul (hX_ge i) (hY_ge (π i))
  · intro i
    have hXpos : X i ≠ 0 := by have := hX_ge i; omega
    have hYpos : Y (π i) ≠ 0 := by have := hY_ge (π i); omega
    have hperm := Nat.perm_primeFactorsList_mul hXpos hYpos
    rw [hperm.length_eq, List.length_append]
    exact Nat.add_le_add (hX_D i) (hY_D (π i))
  · simp only [Finset.prod_mul_distrib, Equiv.prod_comp π Y]
  · intro z hz
    by_cases hne : (Finset.univ.filter fun i : Fin M => X i * Y (π i) = z).Nonempty
    · obtain ⟨i0, hi0⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0
      have hz_pos : 0 < z := by have := Nat.mul_pos hx_min hy_min; omega
      have hlen_z : z.primeFactorsList.length ≤ D_X + D_Y := by
        rw [← hi0]
        have hXpos : X i0 ≠ 0 := by have := hX_ge i0; omega
        have hYpos : Y (π i0) ≠ 0 := by have := hY_ge (π i0); omega
        have hperm := Nat.perm_primeFactorsList_mul hXpos hYpos
        rw [hperm.length_eq, List.length_append]
        exact Nat.add_le_add (hX_D i0) (hY_D (π i0))
      have hsub : (Finset.univ.filter fun i : Fin M => X i * Y (π i) = z) ⊆
          z.divisors.biUnion (fun d => Finset.univ.filter fun i : Fin M => X i = d ∧ Y (π i) = z / d) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_biUnion]
        refine ⟨X i, Nat.mem_divisors.mpr ⟨⟨Y (π i), hi.symm⟩, hz_pos.ne'⟩, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hXpos : 0 < X i := lt_of_lt_of_le hx_min (hX_ge i)
        rw [← hi, Nat.mul_div_cancel_left _ hXpos]
      have hcard_le : (Finset.univ.filter fun i : Fin M => X i * Y (π i) = z).card ≤
          ∑ d ∈ z.divisors, (Finset.univ.filter fun i : Fin M => X i = d ∧ Y (π i) = z / d).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hM_ge1R : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
      have hterm : ∀ d ∈ z.divisors,
          ((Finset.univ.filter fun i : Fin M => X i = d ∧ Y (π i) = z / d).card : ℝ) ≤
            (M : ℝ) * (48 * A_X * A_Y) / (z : ℝ) + (48 * (E_X + E_Y + E_X * E_Y) + 4) := by
        intro d hd
        by_cases hge : x_min ≤ d ∧ y_min ≤ z / d
        · have hpi := hπ d (z / d)
          have hpiR : ((Finset.univ.filter fun i : Fin M => X i = d ∧ Y (π i) = z / d).card : ℝ) ≤
              48 * ((Finset.univ.filter fun i : Fin M => X i = d).card : ℝ) *
                ((Finset.univ.filter fun j : Fin M => Y j = z / d).card : ℝ) / (M : ℝ) + 4 := by
            have hcast : ((48 * (Finset.univ.filter fun i : Fin M => X i = d).card *
                (Finset.univ.filter fun j : Fin M => Y j = z / d).card / M + 4 : ℕ) : ℝ) ≤
                48 * ((Finset.univ.filter fun i : Fin M => X i = d).card : ℝ) *
                ((Finset.univ.filter fun j : Fin M => Y j = z / d).card : ℝ) / (M : ℝ) + 4 := by
              push_cast
              have hdiv : ((48 * (Finset.univ.filter fun i : Fin M => X i = d).card *
                  (Finset.univ.filter fun j : Fin M => Y j = z / d).card / M : ℕ) : ℝ) ≤
                  ((48 * (Finset.univ.filter fun i : Fin M => X i = d).card *
                  (Finset.univ.filter fun j : Fin M => Y j = z / d).card : ℕ) : ℝ) / (M : ℝ) :=
                Nat.cast_div_le
              push_cast at hdiv
              linarith
            exact le_trans (by exact_mod_cast hpi) hcast
          have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le hx_min hge.1)
          have hq_posR : (0 : ℝ) < ((z / d : ℕ) : ℝ) := by exact_mod_cast (lt_of_lt_of_le hy_min hge.2)
          have hdz_eq : (d : ℝ) * ((z / d : ℕ) : ℝ) = (z : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
          have hAX_d : A_X / (d : ℝ) ≤ 1 := by
            rw [div_le_one hd_posR]
            exact hAX_le.trans (by exact_mod_cast hge.1)
          have hAY_q : A_Y / ((z / d : ℕ) : ℝ) ≤ 1 := by
            rw [div_le_one hq_posR]
            exact hAY_le.trans (by exact_mod_cast hge.2)
          have hprod : ((Finset.univ.filter fun i : Fin M => X i = d).card : ℝ) *
              ((Finset.univ.filter fun j : Fin M => Y j = z / d).card : ℝ) ≤
              ((M : ℝ) * A_X / (d : ℝ) + E_X) * ((M : ℝ) * A_Y / ((z / d : ℕ) : ℝ) + E_Y) :=
            mul_le_mul (hX_fib d hge.1) (hY_fib (z / d) hge.2) (Nat.cast_nonneg _) (by positivity)
          have hexp : (((M : ℝ) * A_X / (d : ℝ) + E_X) *
              ((M : ℝ) * A_Y / ((z / d : ℕ) : ℝ) + E_Y)) / (M : ℝ) =
              (M : ℝ) * (A_X * A_Y) / (z : ℝ) +
              (A_X / (d : ℝ)) * E_Y + E_X * (A_Y / ((z / d : ℕ) : ℝ)) + E_X * E_Y / (M : ℝ) := by
            rw [← hdz_eq]
            field_simp [hM_posR.ne', hd_posR.ne', hq_posR.ne']
            ring
          have h1 : (A_X / (d : ℝ)) * E_Y ≤ E_Y := by nlinarith only [hAX_d, hEY]
          have h2 : E_X * (A_Y / ((z / d : ℕ) : ℝ)) ≤ E_X := by nlinarith only [hAY_q, hEX]
          have h3 : E_X * E_Y / (M : ℝ) ≤ E_X * E_Y := div_le_self (by positivity) hM_ge1R
          have hdiv_le : ((Finset.univ.filter fun i : Fin M => X i = d).card : ℝ) *
              ((Finset.univ.filter fun j : Fin M => Y j = z / d).card : ℝ) / (M : ℝ) ≤
              (M : ℝ) * (A_X * A_Y) / (z : ℝ) + (E_X + E_Y + E_X * E_Y) := by
            have := div_le_div_of_nonneg_right hprod hM_posR.le
            rw [hexp] at this
            linarith only [this, h1, h2, h3]
          have hrew : 48 * ((Finset.univ.filter fun i : Fin M => X i = d).card : ℝ) *
              ((Finset.univ.filter fun j : Fin M => Y j = z / d).card : ℝ) / (M : ℝ) =
              48 * (((Finset.univ.filter fun i : Fin M => X i = d).card : ℝ) *
              ((Finset.univ.filter fun j : Fin M => Y j = z / d).card : ℝ) / (M : ℝ)) := by ring
          have hrew2 : 48 * ((M : ℝ) * (A_X * A_Y) / (z : ℝ) + (E_X + E_Y + E_X * E_Y)) + 4 =
              (M : ℝ) * (48 * A_X * A_Y) / (z : ℝ) + (48 * (E_X + E_Y + E_X * E_Y) + 4) := by ring
          linarith only [hpiR, hrew, hdiv_le, hrew2]
        · have hemp : (Finset.univ.filter fun i : Fin M => X i = d ∧ Y (π i) = z / d) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro i _ ⟨hXd, hYq⟩
            exact hge ⟨hXd ▸ hX_ge i, hYq ▸ hY_ge (π i)⟩
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          positivity
      have hdiv_card : (z.divisors.card : ℝ) ≤ (2 : ℝ) ^ (D_X + D_Y) := by
        have h1 : z.divisors.card ≤ 2 ^ z.primeFactorsList.length :=
          divisors_card_le_two_pow_omega hz_pos
        have h2 : 2 ^ z.primeFactorsList.length ≤ 2 ^ (D_X + D_Y) :=
          Nat.pow_le_pow_right (by decide) hlen_z
        exact_mod_cast h1.trans h2
      have hsumR : ((Finset.univ.filter fun i : Fin M => X i * Y (π i) = z).card : ℝ) ≤
          (z.divisors.card : ℝ) *
            ((M : ℝ) * (48 * A_X * A_Y) / (z : ℝ) + (48 * (E_X + E_Y + E_X * E_Y) + 4)) := by
        calc ((Finset.univ.filter fun i : Fin M => X i * Y (π i) = z).card : ℝ)
            ≤ ∑ d ∈ z.divisors, ((Finset.univ.filter fun i : Fin M => X i = d ∧ Y (π i) = z / d).card : ℝ) := by
              exact_mod_cast hcard_le
          _ ≤ ∑ _d ∈ z.divisors, ((M : ℝ) * (48 * A_X * A_Y) / (z : ℝ) + (48 * (E_X + E_Y + E_X * E_Y) + 4)) :=
              Finset.sum_le_sum hterm
          _ = (z.divisors.card : ℝ) *
                ((M : ℝ) * (48 * A_X * A_Y) / (z : ℝ) + (48 * (E_X + E_Y + E_X * E_Y) + 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hnn : 0 ≤ (M : ℝ) * (48 * A_X * A_Y) / (z : ℝ) + (48 * (E_X + E_Y + E_X * E_Y) + 4) := by
        positivity
      calc ((Finset.univ.filter fun i : Fin M => X i * Y (π i) = z).card : ℝ)
          ≤ (z.divisors.card : ℝ) *
              ((M : ℝ) * (48 * A_X * A_Y) / (z : ℝ) + (48 * (E_X + E_Y + E_X * E_Y) + 4)) := hsumR
        _ ≤ (2 : ℝ) ^ (D_X + D_Y) *
              ((M : ℝ) * (48 * A_X * A_Y) / (z : ℝ) + (48 * (E_X + E_Y + E_X * E_Y) + 4)) :=
            mul_le_mul_of_nonneg_right hdiv_card hnn
        _ = (M : ℝ) * (48 * (2 : ℝ) ^ (D_X + D_Y) * A_X * A_Y) / (z : ℝ) +
              (2 : ℝ) ^ (D_X + D_Y) * (48 * (E_X + E_Y + E_X * E_Y) + 4) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity

/-- Sequential `m`-array pairing via iterated `pairTwoArrays_bitRev` (`m ≥ 1`, `M ≥ 1`):
pairs `m` arrays `B : Fin m → Fin M → ℕ` into a single array `W : Fin M → ℕ` with exact product,
explicit component factorization `W i = ∏ r, B r (σ r i)`, and pure-constant multiplicity bound
`M * seqAlpha m D * (∏ r, A r) / w + seqBeta m D E0`. -/
theorem pairArraysSeq {m M D : ℕ} {E0 : ℝ}
    (hm : 1 ≤ m) (hM : 1 ≤ M) (hE0 : 0 ≤ E0)
    (xmin : Fin m → ℕ) (A : Fin m → ℝ) (B : Fin m → Fin M → ℕ)
    (hxmin : ∀ r, 1 ≤ xmin r)
    (hA_nn : ∀ r, 0 ≤ A r)
    (hA_small : ∀ r, 48 * (2 : ℝ) ^ (m * D) * A r ≤ (xmin r : ℝ))
    (hB_ge : ∀ r i, xmin r ≤ B r i)
    (hB_D : ∀ r i, (B r i).primeFactorsList.length ≤ D)
    (hB_fib : ∀ r x, xmin r ≤ x →
      ((Finset.univ.filter fun i : Fin M => B r i = x).card : ℝ) ≤ (M : ℝ) * A r / (x : ℝ) + E0) :
    ∃ σ : Fin m → Equiv.Perm (Fin M),
      let W : Fin M → ℕ := fun i => ∏ r : Fin m, B r (σ r i)
      (∀ i, (∏ r, xmin r) ≤ W i) ∧
      (∀ i, (W i).primeFactorsList.length ≤ m * D) ∧
      (∏ i, W i = ∏ r, ∏ i, B r i) ∧
      (seqAlpha m D * ∏ r, A r ≤ ((∏ r, xmin r : ℕ) : ℝ)) ∧
      (∀ w, (∏ r, xmin r) ≤ w →
        ((Finset.univ.filter fun i : Fin M => W i = w).card : ℝ) ≤
          (M : ℝ) * (seqAlpha m D * ∏ r, A r) / (w : ℝ) + seqBeta m D E0) := by
  classical
  -- Prove a stronger statement parameterized by an external bound `D_tot ≥ m * D` so induction holds cleanly.
  suffices hgen : ∀ (k : ℕ) (hk : 1 ≤ k) (D_tot : ℕ) (hD_tot : k * D ≤ D_tot)
      (xmin : Fin k → ℕ) (A : Fin k → ℝ) (B : Fin k → Fin M → ℕ),
      (∀ r, 1 ≤ xmin r) → (∀ r, 0 ≤ A r) →
      (∀ r, 48 * (2 : ℝ) ^ D_tot * A r ≤ (xmin r : ℝ)) →
      (∀ r i, xmin r ≤ B r i) → (∀ r i, (B r i).primeFactorsList.length ≤ D) →
      (∀ r x, xmin r ≤ x →
        ((Finset.univ.filter fun i : Fin M => B r i = x).card : ℝ) ≤ (M : ℝ) * A r / (x : ℝ) + E0) →
      ∃ σ : Fin k → Equiv.Perm (Fin M),
        let W : Fin M → ℕ := fun i => ∏ r : Fin k, B r (σ r i)
        (∀ i, (∏ r, xmin r) ≤ W i) ∧
        (∀ i, (W i).primeFactorsList.length ≤ k * D) ∧
        (∏ i, W i = ∏ r, ∏ i, B r i) ∧
        (seqAlpha k D * ∏ r, A r ≤ ((∏ r, xmin r : ℕ) : ℝ)) ∧
        (∀ w, (∏ r, xmin r) ≤ w →
          ((Finset.univ.filter fun i : Fin M => W i = w).card : ℝ) ≤
            (M : ℝ) * (seqAlpha k D * ∏ r, A r) / (w : ℝ) + seqBeta k D E0) by
    exact hgen m hm (m * D) le_rfl xmin A B hxmin hA_nn hA_small hB_ge hB_D hB_fib
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk D_tot hD_tot xmin A B hxmin hA_nn hA_small hB_ge hB_D hB_fib
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨fun _ => Equiv.refl _, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; simpa using hB_ge 0 i
      · intro i; simpa using hB_D 0 i
      · simp
      · simp only [seqAlpha, one_mul]
        have hA0 : (∏ r : Fin (0 + 1), A r) = A 0 := by
          rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
        have hx0 : (∏ r : Fin (0 + 1), xmin r) = xmin 0 := by
          rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
        rw [hA0, hx0]
        have h1 : (1 : ℝ) ≤ 48 * (2 : ℝ) ^ D_tot := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ D_tot := one_le_pow₀ (by norm_num)
          linarith
        have hle := hA_small 0
        nlinarith [hA_nn 0]
      · intro w hw
        have hA0 : (∏ r : Fin (0 + 1), A r) = A 0 := by
          rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
        have hx0 : (∏ r : Fin (0 + 1), xmin r) = xmin 0 := by
          rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
        have hB0 : ∀ i : Fin M, (∏ r : Fin (0 + 1), B r i) = B 0 i := fun i => by
          rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
        simp only [seqAlpha, seqBeta, one_mul, Equiv.refl_apply, hA0, hx0, hB0] at hw ⊢
        exact hB_fib 0 w hw
    · have hk1 : 1 ≤ k := by omega
      let xmin' : Fin k → ℕ := fun r => xmin r.castSucc
      let A' : Fin k → ℝ := fun r => A r.castSucc
      let B' : Fin k → Fin M → ℕ := fun r => B r.castSucc
      have hD_prev : k * D ≤ D_tot := le_trans (Nat.mul_le_mul_right D (by omega)) hD_tot
      obtain ⟨σ', hW_ge, hW_D, hW_prod, hA_prev_le, hW_fib⟩ :=
        ih hk1 D_tot hD_prev xmin' A' B'
          (fun r => hxmin r.castSucc) (fun r => hA_nn r.castSucc)
          (fun r => hA_small r.castSucc) (fun r i => hB_ge r.castSucc i)
          (fun r i => hB_D r.castSucc i) (fun r x hx => hB_fib r.castSucc x hx)
      let W' : Fin M → ℕ := fun i => ∏ r : Fin k, B' r (σ' r i)
      let Xmin := ∏ r : Fin k, xmin' r
      let Ymin := xmin (Fin.last k)
      have hXmin_pos : 1 ≤ Xmin := Finset.one_le_prod fun r _ => hxmin r.castSucc
      have hYmin_pos : 1 ≤ Ymin := hxmin (Fin.last k)
      have hA_last_le : A (Fin.last k) ≤ (Ymin : ℝ) := by
        have h1 : (1 : ℝ) ≤ 48 * (2 : ℝ) ^ D_tot := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ D_tot := one_le_pow₀ (by norm_num)
          linarith
        have hle := hA_small (Fin.last k)
        nlinarith [hA_nn (Fin.last k)]
      have hAX_nn : 0 ≤ seqAlpha k D * ∏ r : Fin k, A' r :=
        mul_nonneg (seqAlpha_pos k D).le (Finset.prod_nonneg fun r _ => hA_nn r.castSucc)
      obtain ⟨π, hZ_ge, hZ_D, hZ_prod, hZ_fib⟩ :=
        pairTwoArrays_bitRev (D_X := k * D) (D_Y := D) (x_min := Xmin) (y_min := Ymin)
          (A_X := seqAlpha k D * ∏ r : Fin k, A' r) (A_Y := A (Fin.last k))
          (E_X := seqBeta k D E0) (E_Y := E0)
          W' (B (Fin.last k)) hM hXmin_pos hYmin_pos
          hAX_nn (hA_nn (Fin.last k)) (seqBeta_nonneg k D hE0) hE0
          hA_prev_le hA_last_le hW_ge (hB_ge (Fin.last k)) hW_D (hB_D (Fin.last k))
          hW_fib (hB_fib (Fin.last k))
      let σ : Fin (k + 1) → Equiv.Perm (Fin M) :=
        Fin.snoc σ' π
      have hW_eq : ∀ i : Fin M, (∏ r : Fin (k + 1), B r (σ r i)) = W' i * B (Fin.last k) (π i) := by
        intro i
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun r _ => ?_
          simp [σ, B', Fin.snoc_castSucc]
        · simp [σ, Fin.snoc_last]
      have hxmin_prod : (∏ r : Fin (k + 1), xmin r) = Xmin * Ymin :=
        Fin.prod_univ_castSucc xmin
      have hA_prod_eq : (∏ r : Fin (k + 1), A r) = (∏ r : Fin k, A' r) * A (Fin.last k) :=
        Fin.prod_univ_castSucc A
      have hD_eq : k * D + D = (k + 1) * D := by ring
      have hα_eq : seqAlpha (k + 1) D = 48 * (2 : ℝ) ^ ((k + 1) * D) * seqAlpha k D := by
        cases k with
        | zero => omega
        | succ k' => rfl
      have hβ_eq : seqBeta (k + 1) D E0 =
          (2 : ℝ) ^ ((k + 1) * D) * (48 * (seqBeta k D E0 + E0 + seqBeta k D E0 * E0) + 4) := by
        cases k with
        | zero => omega
        | succ k' => rfl
      refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only; rw [hW_eq i, hxmin_prod]; exact hZ_ge i
      · intro i; dsimp only; rw [hW_eq i, ← hD_eq]; exact hZ_D i
      · simp_rw [hW_eq]
        rw [hZ_prod, hW_prod, Fin.prod_univ_castSucc]
      · rw [hα_eq, hA_prod_eq, hxmin_prod, Nat.cast_mul]
        have hpow_le : (2 : ℝ) ^ ((k + 1) * D) ≤ (2 : ℝ) ^ D_tot :=
          pow_le_pow_right₀ (by norm_num) hD_tot
        have hlast_bd : 48 * (2 : ℝ) ^ ((k + 1) * D) * A (Fin.last k) ≤ (Ymin : ℝ) :=
          le_trans (by nlinarith [hpow_le, hA_nn (Fin.last k)]) (hA_small (Fin.last k))
        have hlast_nn : 0 ≤ 48 * (2 : ℝ) ^ ((k + 1) * D) * A (Fin.last k) :=
          mul_nonneg (by positivity) (hA_nn (Fin.last k))
        calc 48 * (2 : ℝ) ^ ((k + 1) * D) * seqAlpha k D * ((∏ r : Fin k, A' r) * A (Fin.last k))
            = (seqAlpha k D * ∏ r : Fin k, A' r) * (48 * (2 : ℝ) ^ ((k + 1) * D) * A (Fin.last k)) := by ring
          _ ≤ (Xmin : ℝ) * (Ymin : ℝ) :=
              mul_le_mul hA_prev_le hlast_bd hlast_nn (Nat.cast_nonneg _)
      · intro w hw
        simp_rw [hW_eq]
        rw [hxmin_prod] at hw
        have hzb := hZ_fib w hw
        rw [hD_eq] at hzb
        have hrew : (M : ℝ) * (48 * (2 : ℝ) ^ ((k + 1) * D) * (seqAlpha k D * ∏ r : Fin k, A' r) *
            A (Fin.last k)) / (w : ℝ) +
            (2 : ℝ) ^ ((k + 1) * D) * (48 * (seqBeta k D E0 + E0 + seqBeta k D E0 * E0) + 4) =
            (M : ℝ) * (seqAlpha (k + 1) D * ∏ r : Fin (k + 1), A r) / (w : ℝ) +
            seqBeta (k + 1) D E0 := by
          rw [hα_eq, hβ_eq, hA_prod_eq]; ring
        rwa [hrew] at hzb

/-- Pairing a `Z`-smooth array `U : Fin M → ℕ` with a `Z`-rough array `W : Fin M → ℕ` via ONE call
to `bitRev_general_pairing`: by `unique_smooth_rough_factorization`, every product `a = u * w` has
a UNIQUE `(u, w)` decomposition — ZERO divisor blowup and ZERO dependence on `Ω(u)`! -/
theorem pairSmoothRough_bitRev {M Z w_min : ℕ} {A_U A_W E_U E_W : ℝ}
    (U W : Fin M → ℕ)
    (hM : 1 ≤ M) (hw_min : 1 ≤ w_min)
    (hAU : 0 ≤ A_U) (hAW : 0 ≤ A_W) (hEU : 0 ≤ E_U) (hEW : 0 ≤ E_W)
    (hAW_le : A_W ≤ (w_min : ℝ))
    (hU_pos : ∀ i, 1 ≤ U i)
    (hU_sm : ∀ i, ∀ p, p.Prime → p ∣ U i → p ≤ Z)
    (hW_ge : ∀ j, w_min ≤ W j)
    (hW_rg : ∀ j, ∀ p, p.Prime → p ∣ W j → Z < p)
    (hU_fib : ∀ u, 1 ≤ u →
      ((Finset.univ.filter fun i : Fin M => U i = u).card : ℝ) ≤ (M : ℝ) * A_U / (u : ℝ) + E_U)
    (hW_fib : ∀ w, w_min ≤ w →
      ((Finset.univ.filter fun j : Fin M => W j = w).card : ℝ) ≤ (M : ℝ) * A_W / (w : ℝ) + E_W) :
    ∃ π : Equiv.Perm (Fin M),
      let A : Fin M → ℕ := fun i => U i * W (π i)
      (∀ i, 1 ≤ A i) ∧
      (∏ i, A i = (∏ i, U i) * (∏ j, W j)) ∧
      (∀ a, 1 ≤ a →
        ((Finset.univ.filter fun i : Fin M => A i = a).card : ℝ) ≤
          (M : ℝ) * (48 * A_U * A_W) / (a : ℝ) + (48 * (E_U + E_W) + 4)) := by
  classical
  obtain ⟨π, hπ⟩ := bitRev_general_pairing U W
  refine ⟨π, ?_, ?_, ?_⟩
  · intro i; exact Nat.mul_pos (hU_pos i) (lt_of_lt_of_le hw_min (hW_ge (π i)))
  · simp only [Finset.prod_mul_distrib, Equiv.prod_comp π W]
  · intro a ha
    by_cases hne : (Finset.univ.filter fun i : Fin M => U i * W (π i) = a).Nonempty
    · obtain ⟨i0, hi0⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0
      set u0 := U i0
      set w0 := W (π i0)
      have hfilt_eq : (Finset.univ.filter fun i : Fin M => U i * W (π i) = a) =
          (Finset.univ.filter fun i : Fin M => U i = u0 ∧ W (π i) = w0) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi
          exact unique_smooth_rough_factorization (hU_pos i) (lt_of_lt_of_le hw_min (hW_ge (π i)))
            (hU_pos i0) (lt_of_lt_of_le hw_min (hW_ge (π i0)))
            (hU_sm i) (hW_rg (π i)) (hU_sm i0) (hW_rg (π i0)) (hi.trans hi0.symm)
        · rintro ⟨h1, h2⟩; rw [h1, h2, hi0]
      rw [hfilt_eq]
      have hpi := hπ u0 w0
      have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hpiR : ((Finset.univ.filter fun i : Fin M => U i = u0 ∧ W (π i) = w0).card : ℝ) ≤
          48 * ((Finset.univ.filter fun i : Fin M => U i = u0).card : ℝ) *
            ((Finset.univ.filter fun j : Fin M => W j = w0).card : ℝ) / (M : ℝ) + 4 := by
        have hcast : ((48 * (Finset.univ.filter fun i : Fin M => U i = u0).card *
            (Finset.univ.filter fun j : Fin M => W j = w0).card / M + 4 : ℕ) : ℝ) ≤
            48 * ((Finset.univ.filter fun i : Fin M => U i = u0).card : ℝ) *
            ((Finset.univ.filter fun j : Fin M => W j = w0).card : ℝ) / (M : ℝ) + 4 := by
          push_cast
          have hdiv : ((48 * (Finset.univ.filter fun i : Fin M => U i = u0).card *
              (Finset.univ.filter fun j : Fin M => W j = w0).card / M : ℕ) : ℝ) ≤
              ((48 * (Finset.univ.filter fun i : Fin M => U i = u0).card *
              (Finset.univ.filter fun j : Fin M => W j = w0).card : ℕ) : ℝ) / (M : ℝ) :=
            Nat.cast_div_le
          push_cast at hdiv
          linarith
        exact le_trans (by exact_mod_cast hpi) hcast
      have hu0_posR : (0 : ℝ) < (u0 : ℝ) := by exact_mod_cast hU_pos i0
      have hw0_ge : w_min ≤ w0 := hW_ge (π i0)
      have hw0_posR : (0 : ℝ) < (w0 : ℝ) := by exact_mod_cast (lt_of_lt_of_le hw_min hw0_ge)
      have huw_eq : (u0 : ℝ) * (w0 : ℝ) = (a : ℝ) := by exact_mod_cast hi0
      have hAW_w : A_W / (w0 : ℝ) ≤ 1 := by
        rw [div_le_one hw0_posR]
        exact hAW_le.trans (by exact_mod_cast hw0_ge)
      have hAW_w_nn : 0 ≤ A_W / (w0 : ℝ) := div_nonneg hAW hw0_posR.le
      set cU : ℝ := ((Finset.univ.filter fun i : Fin M => U i = u0).card : ℝ)
      set cW : ℝ := ((Finset.univ.filter fun j : Fin M => W j = w0).card : ℝ)
      have hcU_nn : 0 ≤ cU := Nat.cast_nonneg _
      have hcU_le_M : cU ≤ (M : ℝ) := by
        dsimp only [cU]
        have hnat : (Finset.univ.filter fun i : Fin M => U i = u0).card ≤ M :=
          (Finset.card_le_univ _).trans (by simp)
        exact_mod_cast hnat
      have hcU_div : cU / (M : ℝ) ≤ 1 := (div_le_one hM_posR).mpr hcU_le_M
      have hstep1 : cU * cW / (M : ℝ) ≤ cU * ((M : ℝ) * A_W / (w0 : ℝ) + E_W) / (M : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hM_posR.le
        exact mul_le_mul_of_nonneg_left (hW_fib w0 hw0_ge) hcU_nn
      have hsplit : cU * ((M : ℝ) * A_W / (w0 : ℝ) + E_W) / (M : ℝ) =
          cU * (A_W / (w0 : ℝ)) + (cU / (M : ℝ)) * E_W := by
        field_simp [hM_posR.ne', hw0_posR.ne']
      have hstep2 : cU * (A_W / (w0 : ℝ)) ≤ ((M : ℝ) * A_U / (u0 : ℝ) + E_U) * (A_W / (w0 : ℝ)) :=
        mul_le_mul_of_nonneg_right (hU_fib u0 (hU_pos i0)) hAW_w_nn
      have hmain_eq : ((M : ℝ) * A_U / (u0 : ℝ) + E_U) * (A_W / (w0 : ℝ)) =
          (M : ℝ) * (A_U * A_W) / (a : ℝ) + E_U * (A_W / (w0 : ℝ)) := by
        rw [← huw_eq]
        field_simp [hu0_posR.ne', hw0_posR.ne']
      have h1 : E_U * (A_W / (w0 : ℝ)) ≤ E_U := by nlinarith only [hAW_w, hEU]
      have h2 : (cU / (M : ℝ)) * E_W ≤ E_W := by nlinarith only [hcU_div, hEW]
      have hdiv_le : cU * cW / (M : ℝ) ≤ (M : ℝ) * (A_U * A_W) / (a : ℝ) + (E_U + E_W) := by
        linarith only [hstep1, hsplit, hstep2, hmain_eq, h1, h2]
      have hrew : 48 * cU * cW / (M : ℝ) = 48 * (cU * cW / (M : ℝ)) := by ring
      have hrew2 : 48 * ((M : ℝ) * (A_U * A_W) / (a : ℝ) + (E_U + E_W)) + 4 =
          (M : ℝ) * (48 * A_U * A_W) / (a : ℝ) + (48 * (E_U + E_W) + 4) := by ring
      linarith only [hpiR, hrew, hdiv_le, hrew2]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity

/-- Tuple specification for Stage 4.2: a seed bucket `uShell`, an ordered list of intermediate
micro-shells `midShells`, and a finishing-prime micro-shell `finShell`. -/
structure TupleSpec where
  uShell : ℕ
  midShells : List ℕ
  finShell : ℕ
deriving DecidableEq

/-- Pure-constant active-tuple-type bound: for any fixed finishing shell `j` and any integer
chunk `a ≥ 1`, the number of tuple specs `τ ∈ Γ` (with `τ.finShell = j` and
`1 ≤ τ.midShells.length ≤ mMax`) that can produce `a = u * b_1 * ... * b_m` (with `u` `Z`-smooth
and `uKey u = τ.uShell`, and each `b_k` `Z`-rough with `Ω(b_k) ≤ D` and `microShell b_k = s_k`)
is bounded by the pure constant `mMax * (2 ^ (mMax * D)) ^ mMax` independent of `n` and `T0`. -/
theorem active_tupleSpecs_card_le {Z D mMax j a : ℕ} (uKey : ℕ → ℕ)
    (Active : Finset TupleSpec)
    (hActive : ∀ τ ∈ Active,
      τ.finShell = j ∧ 1 ≤ τ.midShells.length ∧ τ.midShells.length ≤ mMax ∧
      ∃ u : ℕ, 1 ≤ u ∧ (∀ p, p.Prime → p ∣ u → p ≤ Z) ∧ uKey u = τ.uShell ∧
      ∃ bs : List ℕ, bs.length = τ.midShells.length ∧
        (∀ b ∈ bs, 1 ≤ b ∧ (∀ p, p.Prime → p ∣ b → Z < p) ∧ b.primeFactorsList.length ≤ D) ∧
        bs.map microShell = τ.midShells ∧ a = u * bs.prod) :
    Active.card ≤ mMax * (2 ^ (mMax * D)) ^ mMax := by
  classical
  have hlist_pos : ∀ l : List ℕ, (∀ b ∈ l, 1 ≤ b) → 1 ≤ l.prod := by
    intro l hl
    induction l with
    | nil => simp
    | cons b bs ih =>
      rw [List.prod_cons]
      exact Nat.mul_pos (hl b (by simp)) (ih fun x hx => hl x (by simp [hx]))
  have hlist_rg : ∀ l : List ℕ, (∀ b ∈ l, ∀ p, p.Prime → p ∣ b → Z < p) →
      ∀ p, p.Prime → p ∣ l.prod → Z < p := by
    intro l hl p hp hd
    induction l with
    | nil => simp at hd; exact absurd hd hp.ne_one
    | cons b bs ih =>
      rw [List.prod_cons] at hd
      rcases hp.dvd_mul.mp hd with h1 | h2
      · exact hl b (by simp) p hp h1
      · exact ih (fun x hx => hl x (by simp [hx])) h2
  by_cases hne : Active.Nonempty
  · obtain ⟨τ0, hτ0⟩ := hne
    have hτ0_spec := hActive τ0 hτ0
    obtain ⟨u0, hu0_pos, hu0_sm, _, bs0, hbs0_len, hbs0_prop, _, ha0⟩ := hτ0_spec.2.2.2
    set w0 := bs0.prod
    have hw0_pos : 1 ≤ w0 := hlist_pos bs0 (fun b hb => (hbs0_prop b hb).1)
    have hw0_rg : ∀ p, p.Prime → p ∣ w0 → Z < p := hlist_rg bs0 (fun b hb => (hbs0_prop b hb).2.1)
    have hw0_D : w0.primeFactorsList.length ≤ mMax * D := by
      have hgen : ∀ l : List ℕ, (∀ b ∈ l, 1 ≤ b ∧ b.primeFactorsList.length ≤ D) →
          l.prod.primeFactorsList.length ≤ l.length * D := by
        intro l hl
        induction l with
        | nil => simp
        | cons b bs ih =>
          have hb1 : 1 ≤ b := (hl b (by simp)).1
          have hbs1 : 1 ≤ bs.prod := hlist_pos bs (fun y hy => (hl y (by simp [hy])).1)
          rw [List.prod_cons, List.length_cons]
          have hperm := Nat.perm_primeFactorsList_mul (by omega : b ≠ 0) (by omega : bs.prod ≠ 0)
          rw [hperm.length_eq, List.length_append]
          have h1 := (hl b (by simp)).2
          have h2 := ih (fun x hx => hl x (by simp [hx]))
          have hmul : (bs.length + 1) * D = bs.length * D + D := by ring
          omega
      have h1 := hgen bs0 (fun b hb => ⟨(hbs0_prop b hb).1, (hbs0_prop b hb).2.2⟩)
      have hlen_le : bs0.length ≤ mMax := by rw [hbs0_len]; exact hτ0_spec.2.2.1
      exact h1.trans (Nat.mul_le_mul_right D hlen_le)
    set S_sh : Finset ℕ := w0.divisors.image microShell
    have hS_sh_le : S_sh.card ≤ 2 ^ (mMax * D) := by
      have h1 : S_sh.card ≤ w0.divisors.card := Finset.card_image_le
      have h2 : w0.divisors.card ≤ 2 ^ w0.primeFactorsList.length :=
        divisors_card_le_two_pow_omega hw0_pos
      have h3 : 2 ^ w0.primeFactorsList.length ≤ 2 ^ (mMax * D) :=
        Nat.pow_le_pow_right (by decide) hw0_D
      exact h1.trans (h2.trans h3)
    -- Map every `τ ∈ Active` injectively into `Σ L : Fin mMax, (Fin (L.val + 1) → S_sh)`
    have hτ_mem_S : ∀ τ ∈ Active,
        τ.uShell = uKey u0 ∧ τ.finShell = j ∧
        1 ≤ τ.midShells.length ∧ τ.midShells.length ≤ mMax ∧
        ∀ s ∈ τ.midShells, s ∈ S_sh := by
      intro τ hτ
      have hspec := hActive τ hτ
      obtain ⟨u, hu_pos, hu_sm, hu_key, bs, hbs_len, hbs_prop, hbs_map, ha_eq⟩ := hspec.2.2.2
      have hw_pos : 1 ≤ bs.prod := hlist_pos bs (fun b hb => (hbs_prop b hb).1)
      have hw_rg : ∀ p, p.Prime → p ∣ bs.prod → Z < p := hlist_rg bs (fun b hb => (hbs_prop b hb).2.1)
      have ⟨hu_eq, hw_eq⟩ := unique_smooth_rough_factorization hu_pos hw_pos hu0_pos hw0_pos
        hu_sm hw_rg hu0_sm hw0_rg (ha_eq.symm.trans ha0)
      refine ⟨by rw [← hu_key, hu_eq], hspec.1, hspec.2.1, hspec.2.2.1, ?_⟩
      intro s hs
      rw [← hbs_map] at hs
      rcases List.mem_map.mp hs with ⟨b, hb, rfl⟩
      refine Finset.mem_image.mpr ⟨b, Nat.mem_divisors.mpr ⟨?_, by omega⟩, rfl⟩
      rw [← hw_eq]
      exact List.dvd_prod hb
    let Target := (Finset.univ : Finset (Fin mMax)).sigma fun L =>
      (Finset.univ : Finset (Fin (L.val + 1) → {s // s ∈ S_sh}))
    have hcard_le : Active.card ≤ Target.card := by
      refine Finset.card_le_card_of_injOn
        (fun τ =>
          if h : τ ∈ Active then
            let hspec := hτ_mem_S τ h
            ⟨⟨τ.midShells.length - 1, by have := hspec.2.2.1; have := hspec.2.2.2.1; omega⟩,
             fun idx => ⟨τ.midShells[idx.val]'(by
               have h1 := hspec.2.2.1; have hlt := idx.isLt; dsimp only at hlt; omega),
               hspec.2.2.2.2 _ (List.getElem_mem _)⟩⟩
          else
            ⟨⟨0, by have := hτ0_spec.2.1; have := hτ0_spec.2.2.1; omega⟩,
             fun _ => ⟨microShell w0, Finset.mem_image.mpr ⟨w0, Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, rfl⟩⟩⟩)
        ?_ ?_
      · intro τ _
        simp only [Target, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, and_self]
      · intro τ1 hτ1 τ2 hτ2 heq
        rw [Finset.mem_coe] at hτ1 hτ2
        simp only [dite_eq_left hτ1, dite_eq_left hτ2] at heq
        have h1 := hτ_mem_S τ1 hτ1
        have h2 := hτ_mem_S τ2 hτ2
        have hL_eq : τ1.midShells.length = τ2.midShells.length := by
          have := congrArg (fun p : (L : Fin mMax) × (Fin (L.val + 1) → {s // s ∈ S_sh}) => p.1.val) heq
          dsimp only at this
          omega
        have hmid_eq : τ1.midShells = τ2.midShells := by
          apply List.ext_getElem hL_eq
          intro i hi1 hi2
          have hfn : ∀ (L1 L2 : Fin mMax) (f1 : Fin (L1.val + 1) → {s // s ∈ S_sh})
              (f2 : Fin (L2.val + 1) → {s // s ∈ S_sh}),
              (⟨L1, f1⟩ : Σ L : Fin mMax, Fin (L.val + 1) → {s // s ∈ S_sh}) = ⟨L2, f2⟩ →
              ∀ (j : ℕ) (hj1 : j < L1.val + 1) (hj2 : j < L2.val + 1),
                (f1 ⟨j, hj1⟩).1 = (f2 ⟨j, hj2⟩).1 := by
            intro L1 L2 f1 f2 h
            cases h
            intro j hj1 hj2
            rfl
          have h1l := h1.2.2.1
          have h2l := h2.2.2.1
          have h1m := h1.2.2.2.1
          have h2m := h2.2.2.2.1
          exact hfn ⟨τ1.midShells.length - 1, by omega⟩ ⟨τ2.midShells.length - 1, by omega⟩
            _ _ heq i (by dsimp only; omega) (by dsimp only; omega)
        cases τ1; cases τ2
        dsimp only at h1 h2 hmid_eq
        congr 1
        · exact h1.1.trans h2.1.symm
        · exact h1.2.1.trans h2.2.1.symm
    have hTarget_le : Target.card ≤ mMax * (2 ^ (mMax * D)) ^ mMax := by
      rw [Finset.card_sigma]
      calc ∑ L : Fin mMax, (Finset.univ : Finset (Fin (L.val + 1) → {s // s ∈ S_sh})).card
          = ∑ L : Fin mMax, S_sh.card ^ (L.val + 1) := by
              refine Finset.sum_congr rfl fun L _ => ?_
              rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
        _ ≤ ∑ _L : Fin mMax, (2 ^ (mMax * D)) ^ mMax := by
              refine Finset.sum_le_sum fun L _ => ?_
              have h1 : S_sh.card ^ (L.val + 1) ≤ (2 ^ (mMax * D)) ^ (L.val + 1) :=
                Nat.pow_le_pow_left hS_sh_le _
              have h2 : (2 ^ (mMax * D)) ^ (L.val + 1) ≤ (2 ^ (mMax * D)) ^ mMax :=
                Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by decide)) L.isLt
              exact h1.trans h2
        _ = mMax * (2 ^ (mMax * D)) ^ mMax := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact hcard_le.trans hTarget_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Finishing-shell realization wrapper around `Erdos390Stage5.pair_chunks_with_primes_in_shell`:
pairs `M` `Y₀`-smooth chunks `A` with `M` finishing primes `P` in `microPrimes j` above `Y₀`,
returning a pairwise-distinct `Finset` `T ⊆ Finset.Ioc n (2 * n)` with exact product and unique
finishing-prime certificate (guaranteeing cross-shell disjointness!). -/
theorem realize_finishing_shell {M n j Y₀ : ℕ}
    (A P : Fin M → ℕ)
    (hA_smooth : ∀ i, ∀ q, q.Prime → q ∣ A i → q ≤ Y₀)
    (hP_mem : ∀ k, P k ∈ microPrimes j)
    (hP_gt : ∀ k, Y₀ < P k)
    (hbound : ∀ i k, A i * P k ∈ Finset.Ioc n (2 * n))
    (hmult : ∀ a p,
      (Finset.univ.filter fun i : Fin M => A i = a).card *
        ((Finset.univ.filter fun k : Fin M => P k = p).card + 1) ≤ M) :
    ∃ T : Finset ℕ,
      T.card = M ∧
      T ⊆ Finset.Ioc n (2 * n) ∧
      (∏ b ∈ T, b) = (∏ i, A i) * (∏ k, P k) ∧
      (∀ b ∈ T, ∃ a q, q ∈ microPrimes j ∧ (∀ p, p.Prime → p ∣ a → p < q) ∧ b = a * q) ∧
      (∀ b ∈ T, ∃ i k, b = A i * P k) := by
  have hP_prime : ∀ k, (P k).Prime := fun k => (mem_microPrimes_iff.mp (hP_mem k)).1
  obtain ⟨σ, _, hcard, hsub, hprod⟩ :=
    Erdos390Stage5.pair_chunks_with_primes_in_shell A P hA_smooth hP_prime hP_gt hbound hmult
  refine ⟨Finset.univ.image (fun i => A i * P (σ i)), hcard, hsub, hprod, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
    refine ⟨A i, P (σ i), hP_mem (σ i), ?_, rfl⟩
    intro p hp hpdvd
    exact lt_of_le_of_lt (hA_smooth i p hp hpdvd) (hP_gt (σ i))
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
    exact ⟨i, σ i, rfl⟩

/-- Cross-shell disjointness: if every `b ∈ T₁` has unique largest prime factor in `microPrimes j₁`
and every `b ∈ T₂` has unique largest prime factor in `microPrimes j₂` with `j₁ ≠ j₂`, then
`Disjoint T₁ T₂`. -/
theorem disjoint_finishing_shells {j₁ j₂ : ℕ} {T₁ T₂ : Finset ℕ}
    (hne : j₁ ≠ j₂)
    (h1 : ∀ b ∈ T₁, ∃ a q, q ∈ microPrimes j₁ ∧ (∀ p, p.Prime → p ∣ a → p < q) ∧ b = a * q)
    (h2 : ∀ b ∈ T₂, ∃ a q, q ∈ microPrimes j₂ ∧ (∀ p, p.Prime → p ∣ a → p < q) ∧ b = a * q) :
    Disjoint T₁ T₂ := by
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  obtain ⟨a₁, q₁, hq₁, ha₁, rfl⟩ := h1 b hb1
  obtain ⟨a₂, q₂, hq₂, ha₂, heq⟩ := h2 (a₁ * q₁) hb2
  have ⟨hp1, hsh1⟩ := mem_microPrimes_iff.mp hq₁
  have ⟨hp2, hsh2⟩ := mem_microPrimes_iff.mp hq₂
  have ⟨hqeq, _⟩ := eq_of_mul_prime_gt hp1 hp2 ha₁ ha₂ heq
  subst hqeq
  exact hne (hsh1.symm.trans hsh2)

/-- Monotonicity of `seqBeta m D E0` in `m ≥ 1`. -/
lemma seqBeta_mono {D m1 m2 : ℕ} {E0 : ℝ} (hE0 : 0 ≤ E0) (hm1 : 1 ≤ m1) (hle : m1 ≤ m2) :
    seqBeta m1 D E0 ≤ seqBeta m2 D E0 := by
  induction hle with
  | refl => exact le_rfl
  | @step m h12 ih =>
    have hm_ge1 : 1 ≤ m := le_trans hm1 h12
    have hstep : seqBeta m D E0 ≤ seqBeta (m + 1) D E0 := by
      cases m with
      | zero => omega
      | succ k =>
        simp only [seqBeta]
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((k + 2) * D) := one_le_pow₀ (by norm_num)
        have hnn : 0 ≤ seqBeta (k + 1) D E0 := seqBeta_nonneg (k + 1) D hE0
        have hprod_nn : 0 ≤ seqBeta (k + 1) D E0 * E0 := mul_nonneg hnn hE0
        have hbase : seqBeta (k + 1) D E0 ≤
            48 * (seqBeta (k + 1) D E0 + E0 + seqBeta (k + 1) D E0 * E0) + 4 := by
          linarith only [hnn, hE0, hprod_nn]
        have hmul : 1 * (48 * (seqBeta (k + 1) D E0 + E0 + seqBeta (k + 1) D E0 * E0) + 4) ≤
            (2 : ℝ) ^ ((k + 2) * D) *
              (48 * (seqBeta (k + 1) D E0 + E0 + seqBeta (k + 1) D E0 * E0) + 4) :=
          mul_le_mul_of_nonneg_right hpow (by linarith only [hnn, hbase])
        linarith only [hbase, hmul]
    exact ih.trans hstep

/-- Helper for `realize_tuple_chunk`: expands a proportional slice `sl ≤ pool` of mass `M ≥ 1`
into an array `V : Fin M → ℕ` supported in `pool.support` with exact product and scaled
multiplicity bound `M * (48 * C) / x + (48 * E + 4)`. -/
lemma expand_slice_bounds {M xmin_s : ℕ} {C E : ℝ}
    (pool sl : ℕ →₀ ℕ)
    (hM : 1 ≤ M) (hxmin : 1 ≤ xmin_s) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hle : ∀ x, sl x ≤ pool x)
    (hsum : (sl.sum fun _ c => c) = M)
    (hM_le : M ≤ (pool.sum fun _ c => c))
    (hsl : ∀ x, sl x ≤ 48 * M * pool x / (pool.sum fun _ c => c) + 4)
    (hsupp : ∀ x ∈ pool.support, (pool x : ℝ) ≤ C * ((pool.sum fun _ c => c : ℕ) : ℝ) / (x : ℝ) + E) :
    ∃ V : Fin M → ℕ,
      (∀ i, V i ∈ pool.support) ∧
      (∏ i, V i = sl.prod fun x c => x ^ c) ∧
      (∀ x, xmin_s ≤ x →
        ((Finset.univ.filter fun i : Fin M => V i = x).card : ℝ) ≤
          (M : ℝ) * (48 * C) / (x : ℝ) + (48 * E + 4)) := by
  classical
  obtain ⟨V0, hV0_fib, hV0_prod⟩ := exists_expandFinsupp sl
  let V : Fin M → ℕ := fun i => V0 (Fin.cast hsum.symm i)
  have hV_fib_eq : ∀ x, (Finset.univ.filter fun i : Fin M => V i = x).card = sl x := by
    intro x
    rw [← hV0_fib x]
    refine Finset.card_bij (fun i _ => Fin.cast hsum.symm i) ?_ ?_ ?_
    · intro i hi; simpa [V] using hi
    · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj; exact ⟨Fin.cast hsum j, by simpa [V] using hj, by ext; simp⟩
  refine ⟨V, ?_, ?_, ?_⟩
  · intro i
    have hpos : 0 < sl (V i) := by
      rw [← hV_fib_eq (V i)]; exact Finset.card_pos.mpr ⟨i, by simp⟩
    have hle_i := hle (V i)
    rw [Finsupp.mem_support_iff]; omega
  · rw [← hV0_prod]; exact Equiv.prod_comp (finCongr hsum.symm) V0
  · intro x hx
    rw [hV_fib_eq x]
    by_cases hxm : x ∈ pool.support
    · let R := pool.sum fun _ c => c
      have hR_pos : 0 < R := lt_of_lt_of_le hM hM_le
      have hR_posR : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
      have hslR : (sl x : ℝ) ≤ 48 * (M : ℝ) * (pool x : ℝ) / (R : ℝ) + 4 := by
        have hcast : ((48 * M * pool x / R + 4 : ℕ) : ℝ) ≤
            48 * (M : ℝ) * (pool x : ℝ) / (R : ℝ) + 4 := by
          push_cast
          have hdiv : ((48 * M * pool x / R : ℕ) : ℝ) ≤
              ((48 * M * pool x : ℕ) : ℝ) / (R : ℝ) := Nat.cast_div_le
          push_cast at hdiv; linarith
        exact le_trans (by exact_mod_cast hsl x) hcast
      have hpx := hsupp x hxm
      have hx_posR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (lt_of_lt_of_le hxmin hx)
      have hMR : (M : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hR_posR).mpr (by exact_mod_cast hM_le)
      have hstep1 : 48 * (M : ℝ) * (pool x : ℝ) / (R : ℝ) ≤
          48 * (M : ℝ) * (C * (R : ℝ) / (x : ℝ) + E) / (R : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hR_posR.le
        exact mul_le_mul_of_nonneg_left hpx (by positivity)
      have hstep2 : 48 * (M : ℝ) * (C * (R : ℝ) / (x : ℝ) + E) / (R : ℝ) =
          (M : ℝ) * (48 * C) / (x : ℝ) + 48 * ((M : ℝ) / (R : ℝ)) * E := by
        field_simp [hR_posR.ne', hx_posR.ne']
      have hstep3 : 48 * ((M : ℝ) / (R : ℝ)) * E ≤ 48 * E := by nlinarith only [hMR, hE]
      linarith only [hslR, hstep1, hstep2, hstep3]
    · have h0 : pool x = 0 := Finsupp.notMem_support_iff.mp hxm
      have hle_x := hle x
      have hz : sl x = 0 := by omega
      rw [hz, Nat.cast_zero]; positivity

/-- Per-tuple chunk array construction for `master_realize_U1_seeded`: given already-sliced
seed multiset `uSlice` and intermediate multisets `midSlice idx` of exact mass `M`, pairs them
via `pairArraysSeq` and `pairSmoothRough_bitRev` into `A : Fin M → ℕ` with exact product,
collision hygiene, target-window membership, and multiplicity bound. -/
lemma realize_tuple_chunk {n Z D mMax M : ℕ} {E_U E_mid C_U_val B_val : ℝ}
    (τ : TupleSpec) (uPool_s0 : ℕ →₀ ℕ) (midPool finPool_j : ℕ → (ℕ →₀ ℕ))
    (uSlice : ℕ →₀ ℕ) (midSlice : Fin τ.midShells.length → (ℕ →₀ ℕ))
    (xmin : ℕ → ℕ) (C_mid : ℕ → ℝ) (cutoff_j : ℕ)
    (hn : 1 ≤ n) (hlen1 : 1 ≤ τ.midShells.length) (hlenMax : τ.midShells.length ≤ mMax)
    (hEU : 0 ≤ E_U) (hEmid : 0 ≤ E_mid) (hCU : 0 ≤ C_U_val) (hB_nn : 0 ≤ B_val)
    (hCmid_nn : ∀ idx : Fin τ.midShells.length, 0 ≤ C_mid (τ.midShells[idx]))
    (hxmin_pos : ∀ idx : Fin τ.midShells.length, 1 ≤ xmin (τ.midShells[idx]))
    (hu_le : ∀ u, uSlice u ≤ uPool_s0 u)
    (hu_sum : (uSlice.sum fun _ c => c) = M)
    (hu_M_le : M ≤ (uPool_s0.sum fun _ c => c))
    (hu_sl : ∀ u, uSlice u ≤ 48 * M * uPool_s0 u / (uPool_s0.sum fun _ c => c) + 4)
    (hu_supp : ∀ u ∈ uPool_s0.support,
      1 ≤ u ∧ (∀ p, p.Prime → p ∣ u → p ≤ Z) ∧
      ((uPool_s0 u : ℝ) ≤ C_U_val * ((uPool_s0.sum fun _ c => c : ℕ) : ℝ) / (u : ℝ) + E_U))
    (hm_le : ∀ idx : Fin τ.midShells.length, ∀ x, midSlice idx x ≤ midPool (τ.midShells[idx]) x)
    (hm_sum : ∀ idx : Fin τ.midShells.length, ((midSlice idx).sum fun _ c => c) = M)
    (hm_M_le : ∀ idx : Fin τ.midShells.length, M ≤ ((midPool (τ.midShells[idx])).sum fun _ c => c))
    (hm_sl : ∀ idx : Fin τ.midShells.length, ∀ x,
      midSlice idx x ≤ 48 * M * midPool (τ.midShells[idx]) x /
        ((midPool (τ.midShells[idx])).sum fun _ c => c) + 4)
    (hm_supp : ∀ idx : Fin τ.midShells.length, ∀ x ∈ (midPool (τ.midShells[idx])).support,
      xmin (τ.midShells[idx]) ≤ x ∧ microShell x = τ.midShells[idx] ∧
      (∀ p, p.Prime → p ∣ x → Z < p) ∧ x.primeFactorsList.length ≤ D ∧
      ((midPool (τ.midShells[idx]) x : ℝ) ≤
        C_mid (τ.midShells[idx]) * (((midPool (τ.midShells[idx])).sum fun _ c => c : ℕ) : ℝ) / (x : ℝ) + E_mid))
    (hfin_supp : ∀ q ∈ (finPool_j τ.finShell).support, q ∈ microPrimes τ.finShell)
    (hwin : ∀ u ∈ uPool_s0.support,
      T0 n ≤ microShell u + τ.midShells.sum + τ.finShell ∧
      microShell u + τ.midShells.sum + τ.finShell + (τ.midShells.length + 2) ≤ T0 n + 19)
    (hhyg_Z : Z ≤ cutoff_j)
    (hhyg_mid : ∀ idx : Fin τ.midShells.length, ∀ x ∈ (midPool (τ.midShells[idx])).support,
      ∀ p, p.Prime → p ∣ x → p ≤ cutoff_j)
    (hMid_small : ∀ idx : Fin τ.midShells.length,
      48 * (2 : ℝ) ^ (mMax * D) * (48 * C_mid (τ.midShells[idx])) ≤ (xmin (τ.midShells[idx]) : ℝ))
    (hB_bd : (M : ℝ) *
      (48 * (48 * C_U_val) *
        (seqAlpha τ.midShells.length D *
          (τ.midShells.map (fun s => 48 * C_mid s)).prod)) ≤ B_val) :
    let E_U' : ℝ := 48 * E_U + 4
    let E_mid' : ℝ := 48 * E_mid + 4
    let E_err : ℝ := 48 * (E_U' + seqBeta mMax D E_mid') + 4
    ∃ A_τ : Fin M → ℕ,
      (∀ i, 1 ≤ A_τ i) ∧
      (∀ i, ∀ p, p.Prime → p ∣ A_τ i → p ≤ cutoff_j) ∧
      (∀ i, ∀ q ∈ (finPool_j τ.finShell).support, A_τ i * q ∈ Finset.Ioc n (2 * n)) ∧
      (∀ i, ∃ u ∈ uPool_s0.support, ∃ bs : List ℕ,
        bs.length = τ.midShells.length ∧
        (∀ b ∈ bs, 1 ≤ b ∧ (∀ p, p.Prime → p ∣ b → Z < p) ∧ b.primeFactorsList.length ≤ D) ∧
        bs.map microShell = τ.midShells ∧ A_τ i = u * bs.prod) ∧
      (∏ i, A_τ i = (uSlice.prod fun x c => x ^ c) *
        ∏ idx : Fin τ.midShells.length, ((midSlice idx).prod fun x c => x ^ c)) ∧
      (∀ a, 1 ≤ a →
        ((Finset.univ.filter fun i : Fin M => A_τ i = a).card : ℝ) ≤
          B_val / (a : ℝ) + E_err) := by
  classical
  intro E_U' E_mid' E_err
  have hEU'_nn : 0 ≤ E_U' := by dsimp only [E_U']; linarith
  have hEmid'_nn : 0 ≤ E_mid' := by dsimp only [E_mid']; linarith
  by_cases hM0 : M = 0
  · have hu_zero : uSlice = 0 := by
      ext x
      by_cases hx : x ∈ uSlice.support
      · have hle : uSlice x ≤ ∑ y ∈ uSlice.support, uSlice y :=
          Finset.single_le_sum (f := fun y => uSlice y) (fun _ _ => Nat.zero_le _) hx
        change uSlice x ≤ (uSlice.sum fun _ c => c) at hle
        have hpos : 0 < uSlice x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
        omega
      · exact Finsupp.notMem_support_iff.mp hx
    have hmid_zero : ∀ idx : Fin τ.midShells.length, midSlice idx = 0 := by
      intro idx
      ext x
      by_cases hx : x ∈ (midSlice idx).support
      · have hle : midSlice idx x ≤ ∑ y ∈ (midSlice idx).support, midSlice idx y :=
          Finset.single_le_sum (f := fun y => midSlice idx y) (fun _ _ => Nat.zero_le _) hx
        change midSlice idx x ≤ ((midSlice idx).sum fun _ c => c) at hle
        have hpos : 0 < midSlice idx x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
        have hsum_i := hm_sum idx
        omega
      · exact Finsupp.notMem_support_iff.mp hx
    refine ⟨fun i => Fin.elim0 (Fin.cast hM0 i),
      fun i => Fin.elim0 (Fin.cast hM0 i),
      fun i => Fin.elim0 (Fin.cast hM0 i),
      fun i => Fin.elim0 (Fin.cast hM0 i),
      fun i => Fin.elim0 (Fin.cast hM0 i), ?_, ?_⟩
    · have hL : (∏ i : Fin M, (Fin.elim0 (Fin.cast hM0 i) : ℕ)) = 1 := by
        rw [Finset.prod_eq_one]; intro i _; exact Fin.elim0 (Fin.cast hM0 i)
      rw [hL, hu_zero, Finsupp.prod_zero_index, one_mul]
      symm
      exact Finset.prod_eq_one fun idx _ => by rw [hmid_zero idx, Finsupp.prod_zero_index]
    · intro a _
      have hemp : (Finset.univ.filter fun i : Fin M => (Fin.elim0 (Fin.cast hM0 i) : ℕ) = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _; exact Fin.elim0 (Fin.cast hM0 i)
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      have hsb := seqBeta_nonneg mMax D hEmid'_nn
      dsimp only [E_err]
      positivity
  · have hM_pos : 1 ≤ M := by omega
    obtain ⟨U, hU_mem_pool, hU_prod_eq, hU_fib_bd⟩ :=
      expand_slice_bounds (xmin_s := 1) uPool_s0 uSlice hM_pos le_rfl hCU hEU
        hu_le hu_sum hu_M_le hu_sl (fun u hu => (hu_supp u hu).2.2)
    have hB_ex : ∀ idx : Fin τ.midShells.length,
        ∃ B_idx : Fin M → ℕ,
          (∀ i, B_idx i ∈ (midPool (τ.midShells[idx])).support) ∧
          (∏ i, B_idx i = ((midSlice idx).prod fun x c => x ^ c)) ∧
          (∀ x, xmin (τ.midShells[idx]) ≤ x →
            ((Finset.univ.filter fun i : Fin M => B_idx i = x).card : ℝ) ≤
              (M : ℝ) * (48 * C_mid (τ.midShells[idx])) / (x : ℝ) + E_mid') :=
      fun idx => expand_slice_bounds (midPool (τ.midShells[idx])) (midSlice idx)
        hM_pos (hxmin_pos idx) (hCmid_nn idx) hEmid
        (hm_le idx) (hm_sum idx) (hm_M_le idx) (hm_sl idx) (fun x hx => (hm_supp idx x hx).2.2.2.2)
    let B : Fin τ.midShells.length → Fin M → ℕ := fun idx => (hB_ex idx).choose
    have hB_spec : ∀ idx : Fin τ.midShells.length,
        (∀ i, B idx i ∈ (midPool (τ.midShells[idx])).support) ∧
        (∏ i, B idx i = ((midSlice idx).prod fun x c => x ^ c)) ∧
        (∀ x, xmin (τ.midShells[idx]) ≤ x →
          ((Finset.univ.filter fun i : Fin M => B idx i = x).card : ℝ) ≤
            (M : ℝ) * (48 * C_mid (τ.midShells[idx])) / (x : ℝ) + E_mid') :=
      fun idx => (hB_ex idx).choose_spec
    have hA_small_tau : ∀ idx : Fin τ.midShells.length,
        48 * (2 : ℝ) ^ (τ.midShells.length * D) * (48 * C_mid (τ.midShells[idx])) ≤
          (xmin (τ.midShells[idx]) : ℝ) := by
      intro idx
      have hpow : (2 : ℝ) ^ (τ.midShells.length * D) ≤ (2 : ℝ) ^ (mMax * D) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right D hlenMax)
      have hCnn := hCmid_nn idx
      exact le_trans (by nlinarith only [hpow, hCnn]) (hMid_small idx)
    obtain ⟨σ, hW_ge, _, hW_prod, hAW_le, hW_fib⟩ :=
      pairArraysSeq (m := τ.midShells.length) (M := M) (D := D) (E0 := E_mid')
        hlen1 hM_pos hEmid'_nn
        (fun idx => xmin (τ.midShells[idx])) (fun idx => 48 * C_mid (τ.midShells[idx])) B
        hxmin_pos (fun idx => mul_nonneg (by norm_num) (hCmid_nn idx))
        hA_small_tau
        (fun idx i => (hm_supp idx _ ((hB_spec idx).1 i)).1)
        (fun idx i => (hm_supp idx _ ((hB_spec idx).1 i)).2.2.2.1)
        (fun idx x hx => (hB_spec idx).2.2 x hx)
    let W : Fin M → ℕ := fun i => ∏ idx : Fin τ.midShells.length, B idx (σ idx i)
    let w_min : ℕ := ∏ idx : Fin τ.midShells.length, xmin (τ.midShells[idx])
    let A_W : ℝ := seqAlpha τ.midShells.length D * ∏ idx : Fin τ.midShells.length, (48 * C_mid (τ.midShells[idx]))
    have hw_min_pos : 1 ≤ w_min := Finset.one_le_prod fun idx _ => hxmin_pos idx
    have hAW_nn : 0 ≤ A_W := mul_nonneg (seqAlpha_pos _ D).le
      (Finset.prod_nonneg fun idx _ => mul_nonneg (by norm_num) (hCmid_nn idx))
    have hW_rg : ∀ j : Fin M, ∀ p, p.Prime → p ∣ W j → Z < p := by
      intro j p hp hd
      rcases (hp.prime.dvd_finsetProd_iff _).mp hd with ⟨idx, _, hdp⟩
      exact (hm_supp idx _ ((hB_spec idx).1 (σ idx j))).2.2.1 p hp hdp
    obtain ⟨π, hA_pos, hA_prod, hA_fib⟩ :=
      pairSmoothRough_bitRev (M := M) (Z := Z) (w_min := w_min)
        (A_U := 48 * C_U_val) (A_W := A_W) (E_U := E_U') (E_W := seqBeta τ.midShells.length D E_mid')
        U W hM_pos hw_min_pos (by positivity) hAW_nn hEU'_nn
        (seqBeta_nonneg _ D hEmid'_nn) hAW_le
        (fun i => (hu_supp _ (hU_mem_pool i)).1)
        (fun i => (hu_supp _ (hU_mem_pool i)).2.1)
        hW_ge hW_rg hU_fib_bd hW_fib
    let A_τ : Fin M → ℕ := fun i => U i * W (π i)
    refine ⟨A_τ, hA_pos, ?_, ?_, ?_, ?_, ?_⟩
    · intro i p hp hd
      rcases hp.dvd_mul.mp hd with hpu | hpw
      · exact le_trans ((hu_supp _ (hU_mem_pool i)).2.1 p hp hpu) hhyg_Z
      · rcases (hp.prime.dvd_finsetProd_iff _).mp hpw with ⟨idx, _, hpb⟩
        exact hhyg_mid idx _ ((hB_spec idx).1 (σ idx (π i))) p hp hpb
    · intro i q hq
      have hq_pr := mem_microPrimes_iff.mp (hfin_supp q hq)
      let bs : List ℕ := List.ofFn fun idx : Fin τ.midShells.length => B idx (σ idx (π i))
      have hbs_prod : bs.prod = W (π i) := by
        dsimp only [bs, W]; rw [List.prod_ofFn]
      have hbs_map : bs.map microShell = τ.midShells := by
        apply List.ext_getElem (by simp [bs])
        intro k hk1 hk2
        simp only [bs, List.getElem_map, List.getElem_ofFn]
        exact (hm_supp ⟨k, hk2⟩ _ ((hB_spec ⟨k, hk2⟩).1 _)).2.1
      have hbs_pos : ∀ b ∈ bs, 1 ≤ b := by
        intro b hb
        rcases List.mem_ofFn.mp hb with ⟨idx, rfl⟩
        exact le_trans (hxmin_pos idx) (hm_supp idx _ ((hB_spec idx).1 _)).1
      have hwin_i := hwin (U i) (hU_mem_pool i)
      dsimp only [A_τ]
      rw [← hbs_prod]
      refine mul_mem_Ioc_of_microShell_window bs hn
        (hu_supp _ (hU_mem_pool i)).1 hq_pr.1.one_lt.le hbs_pos ?_ ?_
      · rw [hbs_map, hq_pr.2]; exact hwin_i.1
      · rw [hbs_map, hq_pr.2]; simp only [bs, List.length_ofFn]; exact hwin_i.2
    · intro i
      let bs : List ℕ := List.ofFn fun idx : Fin τ.midShells.length => B idx (σ idx (π i))
      refine ⟨U i, hU_mem_pool i, bs, by simp [bs], ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_ofFn.mp hb with ⟨idx, rfl⟩
        have hm := hm_supp idx (B idx (σ idx (π i))) ((hB_spec idx).1 (σ idx (π i)))
        exact ⟨le_trans (hxmin_pos idx) hm.1, hm.2.2.1, hm.2.2.2.1⟩
      · apply List.ext_getElem (by simp [bs])
        intro k hk1 hk2
        simp only [bs, List.getElem_map, List.getElem_ofFn]
        exact (hm_supp ⟨k, hk2⟩ _ ((hB_spec ⟨k, hk2⟩).1 _)).2.1
      · dsimp only [A_τ, bs, W]; rw [List.prod_ofFn]
    · rw [hA_prod, hU_prod_eq, hW_prod]
      congr 1
      exact Finset.prod_congr rfl fun idx _ => (hB_spec idx).2.1
    · intro a ha
      have hfib := hA_fib a ha
      have hprod_map : (∏ idx : Fin τ.midShells.length, (48 * C_mid (τ.midShells[idx]))) =
          (τ.midShells.map (fun s => 48 * C_mid s)).prod := by
        rw [← List.prod_ofFn]
        have hlist : List.ofFn (fun idx : Fin τ.midShells.length => 48 * C_mid (τ.midShells[idx])) =
            τ.midShells.map (fun s => 48 * C_mid s) :=
          List.ext_getElem (by simp) (fun k hk1 hk2 => by simp)
        rw [hlist]
      have hmain_le : (M : ℝ) * (48 * (48 * C_U_val) * A_W) / (a : ℝ) ≤ B_val / (a : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg a)
        dsimp only [A_W]
        rw [hprod_map]
        exact hB_bd
      have hsb_le : seqBeta τ.midShells.length D E_mid' ≤ seqBeta mMax D E_mid' :=
        seqBeta_mono hEmid'_nn hlen1 hlenMax
      have herr_le : 48 * (E_U' + seqBeta τ.midShells.length D E_mid') + 4 ≤ E_err := by
        dsimp only [E_err]
        linarith only [hsb_le]
      linarith only [hfib, hmain_le, herr_le]

/-- **Master Sequential `U₁`-Seeded Realization Theorem:**
Given `Z`-smooth seed pools `uPool`, `Z`-rough intermediate pools `midPool`, finishing-prime pools
`finPool`, and an integer tuple plan `(Γ, count)` whose micro-shell sums fall in the consecutive
`L = 20` target window `[T0 n, T0 n + 19 - (midShells.length + 2)]`, realizes EVERY tuple into a
single **100% pairwise-distinct** `Finset ℕ` `T ⊆ Finset.Ioc n (2 * n)` with exact product
conservation, via `proportional_slice`, `pairArraysSeq`, `pairSmoothRough_bitRev`,
`active_tupleSpecs_card_le`, `realize_finishing_shell`, and `disjoint_finishing_shells`. -/
theorem master_realize_U1_seeded {n Z D mMax : ℕ} {E_U E_mid : ℝ}
    (uKey : ℕ → ℕ)
    (uShells midShells finShells : Finset ℕ)
    (uPool midPool finPool : ℕ → (ℕ →₀ ℕ))
    (C_U : ℕ → ℝ) (xmin : ℕ → ℕ) (C_mid : ℕ → ℝ) (cutoff : ℕ → ℕ) (B_fin : ℕ → ℝ)
    (Γ : Finset TupleSpec) (count : TupleSpec → ℕ)
    (hn : 1 ≤ n)
    (hEU : 0 ≤ E_U) (hEmid : 0 ≤ E_mid)
    (hCU_nn : ∀ s0 ∈ uShells, 0 ≤ C_U s0)
    (hCmid_nn : ∀ s ∈ midShells, 0 ≤ C_mid s)
    (hxmin_pos : ∀ s ∈ midShells, 1 ≤ xmin s)
    (hΓ_valid : ∀ τ ∈ Γ,
      τ.uShell ∈ uShells ∧ τ.finShell ∈ finShells ∧
      1 ≤ τ.midShells.length ∧ τ.midShells.length ≤ mMax ∧
      (∀ s ∈ τ.midShells, s ∈ midShells))
    -- Exact pool mass conservation
    (hU_balance : ∀ s0 ∈ uShells,
      (∑ τ ∈ Γ.filter (fun τ => τ.uShell = s0), count τ) = (uPool s0).sum fun _ c => c)
    (hMid_balance : ∀ s ∈ midShells,
      (∑ τ ∈ Γ, τ.midShells.count s * count τ) = (midPool s).sum fun _ c => c)
    (hFin_balance : ∀ j ∈ finShells,
      (∑ τ ∈ Γ.filter (fun τ => τ.finShell = j), count τ) = (finPool j).sum fun _ c => c)
    -- Seed pool properties (`Z`-smooth + multiplicity bound)
    (hU_supp : ∀ s0 ∈ uShells, ∀ u ∈ (uPool s0).support,
      1 ≤ u ∧ (∀ p, p.Prime → p ∣ u → p ≤ Z) ∧ uKey u = s0 ∧
      ((uPool s0 u : ℝ) ≤ C_U s0 * (((uPool s0).sum fun _ c => c : ℕ) : ℝ) / (u : ℝ) + E_U))
    -- Intermediate pool properties (`Z`-rough + `Ω ≤ D` + `microShell = s` + multiplicity bound)
    (hMid_supp : ∀ s ∈ midShells, ∀ x ∈ (midPool s).support,
      xmin s ≤ x ∧ microShell x = s ∧ (∀ p, p.Prime → p ∣ x → Z < p) ∧
      x.primeFactorsList.length ≤ D ∧
      ((midPool s x : ℝ) ≤ C_mid s * (((midPool s).sum fun _ c => c : ℕ) : ℝ) / (x : ℝ) + E_mid))
    -- Finishing-prime pool properties (`microPrimes j` + `> cutoff j`)
    (hFin_supp : ∀ j ∈ finShells, ∀ q ∈ (finPool j).support,
      q ∈ microPrimes j ∧ cutoff j < q)
    -- Consecutive `L = 20` target window
    (hWindow : ∀ τ ∈ Γ, ∀ u ∈ (uPool τ.uShell).support,
      T0 n ≤ microShell u + τ.midShells.sum + τ.finShell ∧
      microShell u + τ.midShells.sum + τ.finShell + (τ.midShells.length + 2) ≤ T0 n + 19)
    -- Collision hygiene: all prime factors of `u` and intermediate items are `≤ cutoff τ.finShell`
    (hHygiene : ∀ τ ∈ Γ,
      Z ≤ cutoff τ.finShell ∧
      ∀ s ∈ τ.midShells, ∀ x ∈ (midPool s).support, ∀ p, p.Prime → p ∣ x → p ≤ cutoff τ.finShell)
    -- Smallness for sequential pairing (`A_r ≤ xmin_r / (48 * 2^(mMax * D))`)
    (hMid_small : ∀ s ∈ midShells,
      48 * (2 : ℝ) ^ (mMax * D) * (48 * C_mid s) ≤ (xmin s : ℝ))
    -- Scale-invariant tuple budget per finishing shell
    (hBfin_nn : ∀ j ∈ finShells, 0 ≤ B_fin j)
    (hBfin_bd : ∀ τ ∈ Γ,
      (count τ : ℝ) *
        (48 * (48 * C_U τ.uShell) *
          (seqAlpha τ.midShells.length D *
            (τ.midShells.map (fun s => 48 * C_mid s)).prod)) ≤ B_fin τ.finShell)
    -- Hall's condition per finishing shell
    (hHall : ∀ j ∈ finShells, ∀ q ∈ (finPool j).support, ∀ a : ℕ,
      a * q ∈ Finset.Ioc n (2 * n) →
      let E_U' : ℝ := 48 * E_U + 4
      let E_mid' : ℝ := 48 * E_mid + 4
      let E_err : ℝ := 48 * (E_U' + seqBeta mMax D E_mid') + 4
      (((mMax : ℝ) * ((2 : ℝ) ^ (mMax * D)) ^ mMax) * (B_fin j / (a : ℝ) + E_err)) *
        ((finPool j q : ℝ) + 1) ≤ (((finPool j).sum fun _ c => c : ℕ) : ℝ)) :
    ∃ T : Finset ℕ,
      T ⊆ Finset.Ioc n (2 * n) ∧
      T.card = (∑ τ ∈ Γ, count τ) ∧
      (∏ b ∈ T, b) =
        (∏ s0 ∈ uShells, (uPool s0).prod fun x c => x ^ c) *
        (∏ s ∈ midShells, (midPool s).prod fun x c => x ^ c) *
        (∏ j ∈ finShells, (finPool j).prod fun x c => x ^ c) ∧
      (∀ b ∈ T, ∃ s0 ∈ uShells, ∃ u ∈ (uPool s0).support, ∃ m : ℕ,
        (∀ p, p.Prime → p ∣ m → Z < p) ∧ b = u * m) := by
  classical
  set E_U' : ℝ := 48 * E_U + 4
  set E_mid' : ℝ := 48 * E_mid + 4
  set E_err : ℝ := 48 * (E_U' + seqBeta mMax D E_mid') + 4
  have hEU'_nn : 0 ≤ E_U' := by dsimp only [E_U']; linarith
  have hEmid'_nn : 0 ≤ E_mid' := by dsimp only [E_mid']; linarith
  -- Step 1: Proportionally slice `uPool s0` across `τ ∈ Γ` with `τ.uShell = s0`.
  have hU_slice_ex : ∀ s0 ∈ uShells,
      ∃ sl : TupleSpec → (ℕ →₀ ℕ),
        (∑ τ ∈ Γ.filter (fun τ => τ.uShell = s0), sl τ = uPool s0) ∧
        (∀ τ ∈ Γ.filter (fun τ => τ.uShell = s0), (sl τ).sum (fun _ c => c) = count τ) ∧
        (∀ τ ∈ Γ.filter (fun τ => τ.uShell = s0), ∀ u,
          sl τ u ≤ 48 * count τ * uPool s0 u / ((uPool s0).sum fun _ c => c) + 4) := fun s0 hs0 =>
    proportional_slice (Γ.filter fun τ => τ.uShell = s0) (uPool s0) count (hU_balance s0 hs0)
  let uSl : ℕ → TupleSpec → (ℕ →₀ ℕ) := fun s0 =>
    if h : s0 ∈ uShells then (hU_slice_ex s0 h).choose else fun _ => 0
  have huSl_spec : ∀ s0 ∈ uShells,
      (∑ τ ∈ Γ.filter (fun τ => τ.uShell = s0), uSl s0 τ = uPool s0) ∧
      (∀ τ ∈ Γ.filter (fun τ => τ.uShell = s0), (uSl s0 τ).sum (fun _ c => c) = count τ) ∧
      (∀ τ ∈ Γ.filter (fun τ => τ.uShell = s0), ∀ u,
        uSl s0 τ u ≤ 48 * count τ * uPool s0 u / ((uPool s0).sum fun _ c => c) + 4) := by
    intro s0 hs0; simp only [uSl, dite_eq_left hs0]; exact (hU_slice_ex s0 hs0).choose_spec
  -- Step 2: Proportionally slice `midPool s` across all slots `(τ, idx)` with `τ.midShells[idx] = s`.
  let slotSet (s : ℕ) : Finset (TupleSpec × ℕ) :=
    (Γ.biUnion fun τ => (Finset.range τ.midShells.length).image fun idx => (τ, idx)).filter
      fun p => p.1.midShells[p.2]? = some s
  have hslot_sum : ∀ s ∈ midShells,
      (∑ p ∈ slotSet s, count p.1) = (midPool s).sum fun _ c => c := by
    intro s hs
    rw [← hMid_balance s hs]
    have hdisj : (Γ : Set TupleSpec).PairwiseDisjoint
        (fun τ => ((Finset.range τ.midShells.length).filter
          fun idx => τ.midShells[idx]? = some s).image fun idx => (τ, idx)) := by
      intro τ1 _ τ2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
    have hslot_eq : slotSet s = Γ.biUnion (fun τ =>
        ((Finset.range τ.midShells.length).filter
          fun idx => τ.midShells[idx]? = some s).image fun idx => (τ, idx)) := by
      ext ⟨τ, idx⟩
      simp only [slotSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨τ', hτ', idx', hidx', heq⟩, hget⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨τ', hτ', idx', ⟨hidx', hget⟩, rfl⟩
      · rintro ⟨τ', hτ', idx', ⟨hidx', hget⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨τ', hτ', idx', hidx', rfl⟩, hget⟩
    rw [hslot_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hinj : Function.Injective (fun idx : ℕ => (τ, idx)) := fun _ _ h => congrArg Prod.snd h
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    dsimp only
    rw [Finset.sum_const, smul_eq_mul]
    congr 1
    have hcnt : ∀ l : List ℕ,
        ((Finset.range l.length).filter fun idx => l[idx]? = some s).card = l.count s := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        have hrange : Finset.range (tl.length + 1) = insert 0 ((Finset.range tl.length).image (· + 1)) := by
          ext k
          cases k with
          | zero => simp
          | succ m => simp
        rw [List.length_cons, List.count_cons, hrange, Finset.filter_insert]
        have hnot0 : 0 ∉ (Finset.range tl.length).image (· + 1) := by simp
        have hmap_card : (((Finset.range tl.length).image (· + 1)).filter
            fun idx => (a :: tl)[idx]? = some s).card =
            ((Finset.range tl.length).filter fun idx => tl[idx]? = some s).card := by
          refine Finset.card_bij (fun idx _ => idx - 1) ?_ ?_ ?_
          · intro idx hidx
            rw [Finset.mem_filter] at hidx ⊢
            rcases Finset.mem_image.mp hidx.1 with ⟨k, hk, rfl⟩
            exact ⟨by simpa using hk, by simpa using hidx.2⟩
          · intro idx1 h1 idx2 h2 heq
            rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨k1, _, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨k2, _, rfl⟩
            omega
          · intro k hk
            rw [Finset.mem_filter] at hk
            refine ⟨k + 1, ?_, by omega⟩
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_image.mpr ⟨k, hk.1, rfl⟩, by simpa using hk.2⟩
        by_cases has : a = s
        · subst has
          simp only [List.getElem?_cons_zero, beq_self_eq_true, ↓reduceIte]
          rw [Finset.card_insert_of_notMem (fun h => hnot0 (Finset.mem_filter.mp h).1),
            hmap_card, ih, add_comm]
        · have h0 : (a :: tl)[0]? ≠ some s := by simp [has]
          simp only [h0, ↓reduceIte, beq_false_of_ne has]
          rw [hmap_card, ih]
          simp
    exact hcnt τ.midShells
  have hMid_slice_ex : ∀ s ∈ midShells,
      ∃ sl : (TupleSpec × ℕ) → (ℕ →₀ ℕ),
        (∑ p ∈ slotSet s, sl p = midPool s) ∧
        (∀ p ∈ slotSet s, (sl p).sum (fun _ c => c) = count p.1) ∧
        (∀ p ∈ slotSet s, ∀ x,
          sl p x ≤ 48 * count p.1 * midPool s x / ((midPool s).sum fun _ c => c) + 4) := fun s hs =>
    proportional_slice (slotSet s) (midPool s) (fun p => count p.1) (hslot_sum s hs)
  let midSl : ℕ → (TupleSpec × ℕ) → (ℕ →₀ ℕ) := fun s =>
    if h : s ∈ midShells then (hMid_slice_ex s h).choose else fun _ => 0
  have hmidSl_spec : ∀ s ∈ midShells,
      (∑ p ∈ slotSet s, midSl s p = midPool s) ∧
      (∀ p ∈ slotSet s, (midSl s p).sum (fun _ c => c) = count p.1) ∧
      (∀ p ∈ slotSet s, ∀ x,
        midSl s p x ≤ 48 * count p.1 * midPool s x / ((midPool s).sum fun _ c => c) + 4) := by
    intro s hs; simp only [midSl, dite_eq_left hs]; exact (hMid_slice_ex s hs).choose_spec
  -- Step 3: For every `τ ∈ Γ`, construct chunk array `A_τ : Fin (count τ) → ℕ` via `realize_tuple_chunk`.
  have htau_ex : ∀ τ ∈ Γ,
      ∃ A_τ : Fin (count τ) → ℕ,
        (∀ i, 1 ≤ A_τ i) ∧
        (∀ i, ∀ p, p.Prime → p ∣ A_τ i → p ≤ cutoff τ.finShell) ∧
        (∀ i, ∀ q ∈ (finPool τ.finShell).support, A_τ i * q ∈ Finset.Ioc n (2 * n)) ∧
        (∀ i, ∃ u ∈ (uPool τ.uShell).support, ∃ bs : List ℕ,
          bs.length = τ.midShells.length ∧
          (∀ b ∈ bs, 1 ≤ b ∧ (∀ p, p.Prime → p ∣ b → Z < p) ∧ b.primeFactorsList.length ≤ D) ∧
          bs.map microShell = τ.midShells ∧ A_τ i = u * bs.prod) ∧
        (∏ i, A_τ i = ((uSl τ.uShell τ).prod fun x c => x ^ c) *
          ∏ idx : Fin τ.midShells.length, ((midSl (τ.midShells[idx]) (τ, idx.val)).prod fun x c => x ^ c)) ∧
        (∀ a, 1 ≤ a →
          ((Finset.univ.filter fun i : Fin (count τ) => A_τ i = a).card : ℝ) ≤
            B_fin τ.finShell / (a : ℝ) + E_err) := by
    intro τ hτ
    have hτv := hΓ_valid τ hτ
    have hτ_u_mem : τ ∈ Γ.filter (fun τ' => τ'.uShell = τ.uShell) :=
      Finset.mem_filter.mpr ⟨hτ, rfl⟩
    have hp_mem : ∀ idx : Fin τ.midShells.length, (τ, idx.val) ∈ slotSet (τ.midShells[idx]) := by
      intro idx
      simp only [slotSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
      exact ⟨⟨τ, hτ, idx.val, idx.isLt, rfl⟩, by simp⟩
    exact realize_tuple_chunk (n := n) (Z := Z) (D := D) (mMax := mMax) (M := count τ)
      (E_U := E_U) (E_mid := E_mid) (C_U_val := C_U τ.uShell) (B_val := B_fin τ.finShell)
      τ (uPool τ.uShell) midPool finPool (uSl τ.uShell τ)
      (fun idx => midSl (τ.midShells[idx]) (τ, idx.val))
      xmin C_mid (cutoff τ.finShell)
      hn hτv.2.2.1 hτv.2.2.2.1 hEU hEmid (hCU_nn τ.uShell hτv.1) (hBfin_nn τ.finShell hτv.2.1)
      (fun idx => hCmid_nn _ (hτv.2.2.2.2 _ (List.getElem_mem idx.isLt)))
      (fun idx => hxmin_pos _ (hτv.2.2.2.2 _ (List.getElem_mem idx.isLt)))
      (fun u => by
        rw [← (huSl_spec τ.uShell hτv.1).1, Finsupp.finsetSum_apply]
        exact Finset.single_le_sum (f := fun t => uSl τ.uShell t u) (fun _ _ => Nat.zero_le _) hτ_u_mem)
      ((huSl_spec τ.uShell hτv.1).2.1 τ hτ_u_mem)
      (by
        rw [← hU_balance τ.uShell hτv.1]
        exact Finset.single_le_sum (f := count) (fun _ _ => Nat.zero_le _) hτ_u_mem)
      ((huSl_spec τ.uShell hτv.1).2.2 τ hτ_u_mem)
      (fun u hu => let h := hU_supp τ.uShell hτv.1 u hu; ⟨h.1, h.2.1, h.2.2.2⟩)
      (fun idx x => by
        have hs : τ.midShells[idx] ∈ midShells := hτv.2.2.2.2 _ (List.getElem_mem idx.isLt)
        rw [← (hmidSl_spec (τ.midShells[idx]) hs).1, Finsupp.finsetSum_apply]
        exact Finset.single_le_sum (f := fun p => midSl (τ.midShells[idx]) p x)
          (fun _ _ => Nat.zero_le _) (hp_mem idx))
      (fun idx => (hmidSl_spec (τ.midShells[idx]) (hτv.2.2.2.2 _ (List.getElem_mem idx.isLt))).2.1 _ (hp_mem idx))
      (fun idx => by
        have hs : τ.midShells[idx] ∈ midShells := hτv.2.2.2.2 _ (List.getElem_mem idx.isLt)
        rw [← hslot_sum (τ.midShells[idx]) hs]
        exact Finset.single_le_sum (f := fun p : TupleSpec × ℕ => count p.1)
          (fun _ _ => Nat.zero_le _) (hp_mem idx))
      (fun idx => (hmidSl_spec _ (hτv.2.2.2.2 _ (List.getElem_mem idx.isLt))).2.2 _ (hp_mem idx))
      (fun idx => hMid_supp _ (hτv.2.2.2.2 _ (List.getElem_mem idx.isLt)))
      (fun q hq => (hFin_supp τ.finShell hτv.2.1 q hq).1)
      (hWindow τ hτ)
      (hHygiene τ hτ).1
      (fun idx => (hHygiene τ hτ).2 _ (List.getElem_mem idx.isLt))
      (fun idx => hMid_small _ (hτv.2.2.2.2 _ (List.getElem_mem idx.isLt)))
      (hBfin_bd τ hτ)
  let A_of : ∀ τ : TupleSpec, Fin (count τ) → ℕ := fun τ =>
    if h : τ ∈ Γ then (htau_ex τ h).choose else fun _ => 1
  have hA_of_spec : ∀ τ ∈ Γ,
      (∀ i, 1 ≤ A_of τ i) ∧
      (∀ i, ∀ p, p.Prime → p ∣ A_of τ i → p ≤ cutoff τ.finShell) ∧
      (∀ i, ∀ q ∈ (finPool τ.finShell).support, A_of τ i * q ∈ Finset.Ioc n (2 * n)) ∧
      (∀ i, ∃ u ∈ (uPool τ.uShell).support, ∃ bs : List ℕ,
        bs.length = τ.midShells.length ∧
        (∀ b ∈ bs, 1 ≤ b ∧ (∀ p, p.Prime → p ∣ b → Z < p) ∧ b.primeFactorsList.length ≤ D) ∧
        bs.map microShell = τ.midShells ∧ A_of τ i = u * bs.prod) ∧
      (∏ i, A_of τ i = ((uSl τ.uShell τ).prod fun x c => x ^ c) *
        ∏ idx : Fin τ.midShells.length, ((midSl (τ.midShells[idx]) (τ, idx.val)).prod fun x c => x ^ c)) ∧
      (∀ a, 1 ≤ a →
        ((Finset.univ.filter fun i : Fin (count τ) => A_of τ i = a).card : ℝ) ≤
          B_fin τ.finShell / (a : ℝ) + E_err) := by
    intro τ hτ; simp only [A_of, dite_eq_left hτ]; exact (htau_ex τ hτ).choose_spec
  -- Step 4: For each finishing shell `j ∈ finShells`, concatenate `A_of τ` over `τ ∈ Γ_j` and
  -- apply `realize_finishing_shell`.
  have hfin_ex : ∀ j ∈ finShells,
      ∃ T_j : Finset ℕ,
        T_j.card = (finPool j).sum (fun _ c => c) ∧
        T_j ⊆ Finset.Ioc n (2 * n) ∧
        (∏ b ∈ T_j, b) =
          (∏ τ ∈ Γ.filter (fun τ => τ.finShell = j), ∏ i : Fin (count τ), A_of τ i) *
          ((finPool j).prod fun x c => x ^ c) ∧
        (∀ b ∈ T_j, ∃ a q, q ∈ microPrimes j ∧ (∀ p, p.Prime → p ∣ a → p < q) ∧ b = a * q) ∧
        (∀ b ∈ T_j, ∃ s0 ∈ uShells, ∃ u ∈ (uPool s0).support, ∃ m : ℕ,
          (∀ p, p.Prime → p ∣ m → Z < p) ∧ b = u * m) := by
    intro j hj
    set Γ_j := Γ.filter (fun τ => τ.finShell = j)
    set M_j := (finPool j).sum fun _ c => c
    set S_A : Finset (Σ τ : TupleSpec, Fin (count τ)) :=
      Γ_j.sigma fun τ => (Finset.univ : Finset (Fin (count τ)))
    have hSA_card : S_A.card = M_j := by
      dsimp only [S_A, Γ_j, M_j]
      rw [Finset.card_sigma, ← hFin_balance j hj]
      refine Finset.sum_congr rfl fun τ _ => by simp
    let e_A : Fin M_j ≃ S_A := (Fintype.equivFinOfCardEq (by simp [hSA_card])).symm
    let A_all : Fin M_j → ℕ := fun i => A_of (e_A i).1.1 (e_A i).1.2
    obtain ⟨P_all, hP_fib, hP_prod⟩ := exists_expandFinsupp (finPool j)
    have hP_mem_supp : ∀ k : Fin M_j, P_all k ∈ (finPool j).support := by
      intro k
      rw [Finsupp.mem_support_iff, ← hP_fib (P_all k)]
      exact (Finset.card_pos.mpr ⟨k, by simp⟩).ne'
    have hA_smooth : ∀ i : Fin M_j, ∀ p, p.Prime → p ∣ A_all i → p ≤ cutoff j := by
      intro i p hp hd
      have hτ_mem := (Finset.mem_sigma.mp (e_A i).2).1
      have hτf := Finset.mem_filter.mp hτ_mem
      have := (hA_of_spec _ hτf.1).2.1 (e_A i).1.2 p hp hd
      rwa [hτf.2] at this
    have hbound : ∀ i k : Fin M_j, A_all i * P_all k ∈ Finset.Ioc n (2 * n) := by
      intro i k
      have hτ_mem := (Finset.mem_sigma.mp (e_A i).2).1
      have hτf := Finset.mem_filter.mp hτ_mem
      have hspec := (hA_of_spec _ hτf.1).2.2.1 (e_A i).1.2 (P_all k)
      rw [hτf.2] at hspec
      exact hspec (hP_mem_supp k)
    have hA_prod : ∏ i : Fin M_j, A_all i = ∏ τ ∈ Γ_j, ∏ r : Fin (count τ), A_of τ r := by
      calc ∏ i : Fin M_j, A_all i
          = ∏ s : S_A, A_of s.1.1 s.1.2 := Equiv.prod_comp e_A (fun s : S_A => A_of s.1.1 s.1.2)
        _ = ∏ p ∈ S_A, A_of p.1 p.2 := Finset.prod_coe_sort S_A (fun p => A_of p.1 p.2)
        _ = ∏ τ ∈ Γ_j, ∏ r : Fin (count τ), A_of τ r := Finset.prod_sigma _ _ _
    have hmult : ∀ a q : ℕ,
        (Finset.univ.filter fun i : Fin M_j => A_all i = a).card *
          ((Finset.univ.filter fun k : Fin M_j => P_all k = q).card + 1) ≤ M_j := by
      intro a q
      by_cases hA0 : (Finset.univ.filter fun i : Fin M_j => A_all i = a).card = 0
      · rw [hA0, zero_mul]; exact Nat.zero_le _
      by_cases hP0 : (Finset.univ.filter fun k : Fin M_j => P_all k = q).card = 0
      · rw [hP0, zero_add, mul_one]
        exact (Finset.card_le_univ _).trans (by simp)
      obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hA0)
      obtain ⟨k0, hk0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hP0)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0 hk0
      have hq_supp : q ∈ (finPool j).support := hk0 ▸ hP_mem_supp k0
      have haq_mem : a * q ∈ Finset.Ioc n (2 * n) := hi0 ▸ hk0 ▸ hbound i0 k0
      have ha_pos : 1 ≤ a := by
        have hτf := Finset.mem_filter.mp (Finset.mem_sigma.mp (e_A i0).2).1
        exact hi0 ▸ (hA_of_spec _ hτf.1).1 (e_A i0).1.2
      -- Count `{i | A_all i = a}` by summing over `Active ⊆ Γ_j`
      let Active := Γ_j.filter fun τ =>
        ∃ u : ℕ, 1 ≤ u ∧ (∀ p, p.Prime → p ∣ u → p ≤ Z) ∧ uKey u = τ.uShell ∧
        ∃ bs : List ℕ, bs.length = τ.midShells.length ∧
          (∀ b ∈ bs, 1 ≤ b ∧ (∀ p, p.Prime → p ∣ b → Z < p) ∧ b.primeFactorsList.length ≤ D) ∧
          bs.map microShell = τ.midShells ∧ a = u * bs.prod
      have hA_fib_sum : (Finset.univ.filter fun i : Fin M_j => A_all i = a).card =
          ∑ τ ∈ Active, (Finset.univ.filter fun r : Fin (count τ) => A_of τ r = a).card := by
        have hbij : (Finset.univ.filter fun i : Fin M_j => A_all i = a).card =
            (S_A.filter fun p => A_of p.1 p.2 = a).card := by
          refine Finset.card_bij (fun i _ => (e_A i).1) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_filter.mpr ⟨(e_A i).2, hi⟩
          · intro i1 _ i2 _ h; exact e_A.injective (Subtype.ext h)
          · intro p hp
            rw [Finset.mem_filter] at hp
            refine ⟨e_A.symm ⟨p, hp.1⟩, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A_all]
            rw [Equiv.apply_symm_apply]
            exact hp.2
        rw [hbij]
        have hfilt_eq : (S_A.filter fun p => A_of p.1 p.2 = a) =
            Active.sigma (fun τ => Finset.univ.filter fun r : Fin (count τ) => A_of τ r = a) := by
          ext ⟨τ, r⟩
          simp only [S_A, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and, and_true]
          constructor
          · rintro ⟨hτj, hr⟩
            refine ⟨Finset.mem_filter.mpr ⟨hτj, ?_⟩, hr⟩
            have hτ := (Finset.mem_filter.mp hτj).1
            obtain ⟨u, hu_supp, bs, hbs_len, hbs_prop, hbs_map, ha_eq⟩ := (hA_of_spec τ hτ).2.2.2.1 r
            have hu_spec := hU_supp τ.uShell (hΓ_valid τ hτ).1 u hu_supp
            exact ⟨u, hu_spec.1, hu_spec.2.1, hu_spec.2.2.1, bs, hbs_len, hbs_prop, hbs_map,
              hr.symm.trans ha_eq⟩
          · rintro ⟨hτa, hr⟩
            exact ⟨(Finset.mem_filter.mp hτa).1, hr⟩
        rw [hfilt_eq, Finset.card_sigma]
      have hActive_card : Active.card ≤ mMax * (2 ^ (mMax * D)) ^ mMax := by
        refine active_tupleSpecs_card_le (Z := Z) (D := D) (mMax := mMax) (j := j) (a := a)
          uKey Active fun τ hτ => ?_
        have hτa := Finset.mem_filter.mp hτ
        have hτf := Finset.mem_filter.mp hτa.1
        have hv := hΓ_valid τ hτf.1
        exact ⟨hτf.2, hv.2.2.1, hv.2.2.2.1, hτa.2⟩
      have hA_card_R : ((Finset.univ.filter fun i : Fin M_j => A_all i = a).card : ℝ) ≤
          ((mMax : ℝ) * ((2 : ℝ) ^ (mMax * D)) ^ mMax) * (B_fin j / (a : ℝ) + E_err) := by
        rw [hA_fib_sum, Nat.cast_sum]
        have hsum_le : ∑ τ ∈ Active, ((Finset.univ.filter fun r : Fin (count τ) => A_of τ r = a).card : ℝ) ≤
            ∑ _τ ∈ Active, (B_fin j / (a : ℝ) + E_err) := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          have hτj := (Finset.mem_filter.mp hτ).1
          have hτf := Finset.mem_filter.mp hτj
          have hbd := (hA_of_spec τ hτf.1).2.2.2.2.2 a ha_pos
          rwa [hτf.2] at hbd
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
        have hBnn := hBfin_nn j hj
        have hsb := seqBeta_nonneg mMax D hEmid'_nn
        have hrhs_nn : 0 ≤ B_fin j / (a : ℝ) + E_err := by dsimp only [E_err]; positivity
        have hActR : (Active.card : ℝ) ≤ (mMax : ℝ) * ((2 : ℝ) ^ (mMax * D)) ^ mMax := by
          exact_mod_cast hActive_card
        exact hsum_le.trans (mul_le_mul_of_nonneg_right hActR hrhs_nn)
      have hfinalR : (((Finset.univ.filter fun i : Fin M_j => A_all i = a).card *
            ((Finset.univ.filter fun k : Fin M_j => P_all k = q).card + 1) : ℕ) : ℝ) ≤ (M_j : ℝ) := by
        push_cast
        rw [hP_fib q]
        have h1 := mul_le_mul_of_nonneg_right hA_card_R (by positivity : (0 : ℝ) ≤ (finPool j q : ℝ) + 1)
        exact h1.trans (hHall j hj q hq_supp a haq_mem)
      exact_mod_cast hfinalR
    obtain ⟨T_j, hcard, hsub, hprod, hcert, hdecomp⟩ :=
      realize_finishing_shell A_all P_all hA_smooth
        (fun k => (hFin_supp j hj _ (hP_mem_supp k)).1)
        (fun k => (hFin_supp j hj _ (hP_mem_supp k)).2) hbound hmult
    rw [hA_prod, hP_prod] at hprod
    refine ⟨T_j, hcard, hsub, hprod, hcert, ?_⟩
    intro b hb
    obtain ⟨i, k, rfl⟩ := hdecomp b hb
    have hτf := Finset.mem_filter.mp (Finset.mem_sigma.mp (e_A i).2).1
    have hτ := hτf.1
    have hτj : (e_A i).1.1.finShell = j := hτf.2
    obtain ⟨u, hu_supp, bs, _, hbs_prop, _, hAeq⟩ := (hA_of_spec _ hτ).2.2.2.1 (e_A i).1.2
    refine ⟨(e_A i).1.1.uShell, (hΓ_valid _ hτ).1, u, hu_supp, bs.prod * P_all k, ?_, ?_⟩
    · intro p hp hpd
      rcases hp.dvd_mul.mp hpd with h1 | h2
      · have hrough : ∀ l : List ℕ, (∀ c ∈ l, ∀ q, q.Prime → q ∣ c → Z < q) →
            ∀ q, q.Prime → q ∣ l.prod → Z < q := by
          intro l hl q hq hql
          induction l with
          | nil => simp at hql; exact absurd hql hq.ne_one
          | cons c cs ih =>
            rw [List.prod_cons] at hql
            rcases hq.dvd_mul.mp hql with hc | hcs
            · exact hl c (by simp) q hq hc
            · exact ih (fun x hx => hl x (by simp [hx])) hcs
        exact hrough bs (fun c hc => (hbs_prop c hc).2.1) p hp h1
      · have hq_spec := hFin_supp j hj (P_all k) (hP_mem_supp k)
        have hq_pr : (P_all k).Prime := (mem_microPrimes_iff.mp hq_spec.1).1
        have hp_eq : p = P_all k := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp h2
        rw [hp_eq]
        have hZle : Z ≤ cutoff j := by
          have := (hHygiene _ hτ).1
          rwa [hτj] at this
        exact lt_of_le_of_lt hZle hq_spec.2
    · dsimp only [A_all]
      rw [hAeq, mul_assoc]
  let T_of : ℕ → Finset ℕ := fun j => if h : j ∈ finShells then (hfin_ex j h).choose else ∅
  have hT_of_spec : ∀ j ∈ finShells,
      (T_of j).card = (finPool j).sum (fun _ c => c) ∧
      T_of j ⊆ Finset.Ioc n (2 * n) ∧
      (∏ b ∈ T_of j, b) =
        (∏ τ ∈ Γ.filter (fun τ => τ.finShell = j), ∏ i : Fin (count τ), A_of τ i) *
        ((finPool j).prod fun x c => x ^ c) ∧
      (∀ b ∈ T_of j, ∃ a q, q ∈ microPrimes j ∧ (∀ p, p.Prime → p ∣ a → p < q) ∧ b = a * q) ∧
      (∀ b ∈ T_of j, ∃ s0 ∈ uShells, ∃ u ∈ (uPool s0).support, ∃ m : ℕ,
        (∀ p, p.Prime → p ∣ m → Z < p) ∧ b = u * m) := by
    intro j hj; simp only [T_of, dite_eq_left hj]; exact (hfin_ex j hj).choose_spec
  have hT_disj : (finShells : Set ℕ).PairwiseDisjoint T_of := by
    intro j1 hj1 j2 hj2 hne
    exact disjoint_finishing_shells hne (hT_of_spec j1 hj1).2.2.2.1 (hT_of_spec j2 hj2).2.2.2.1
  refine ⟨finShells.biUnion T_of, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨j, hj, hbj⟩
    exact (hT_of_spec j hj).2.1 hbj
  · rw [Finset.card_biUnion hT_disj]
    calc ∑ j ∈ finShells, (T_of j).card
        = ∑ j ∈ finShells, ∑ τ ∈ Γ.filter (fun τ => τ.finShell = j), count τ := by
            refine Finset.sum_congr rfl fun j hj => by rw [(hT_of_spec j hj).1, ← hFin_balance j hj]
      _ = ∑ τ ∈ Γ, count τ := by
            rw [← Finset.sum_fiberwise_of_maps_to (fun τ hτ => (hΓ_valid τ hτ).2.1)]
  · rw [Finset.prod_biUnion hT_disj]
    have hstep1 : ∏ j ∈ finShells, (∏ b ∈ T_of j, b) =
        (∏ τ ∈ Γ, ∏ i : Fin (count τ), A_of τ i) *
        (∏ j ∈ finShells, (finPool j).prod fun x c => x ^ c) := by
      calc ∏ j ∈ finShells, (∏ b ∈ T_of j, b)
          = ∏ j ∈ finShells,
              ((∏ τ ∈ Γ.filter (fun τ => τ.finShell = j), ∏ i : Fin (count τ), A_of τ i) *
                ((finPool j).prod fun x c => x ^ c)) :=
              Finset.prod_congr rfl fun j hj => (hT_of_spec j hj).2.2.1
        _ = (∏ j ∈ finShells, ∏ τ ∈ Γ.filter (fun τ => τ.finShell = j), ∏ i : Fin (count τ), A_of τ i) *
            (∏ j ∈ finShells, (finPool j).prod fun x c => x ^ c) := Finset.prod_mul_distrib
        _ = (∏ τ ∈ Γ, ∏ i : Fin (count τ), A_of τ i) *
            (∏ j ∈ finShells, (finPool j).prod fun x c => x ^ c) := by
              congr 1
              exact Finset.prod_fiberwise_of_maps_to (fun τ hτ => (hΓ_valid τ hτ).2.1) _
    rw [hstep1]
    congr 1
    have hprod_A : ∏ τ ∈ Γ, (∏ i : Fin (count τ), A_of τ i) =
        (∏ τ ∈ Γ, (uSl τ.uShell τ).prod fun x c => x ^ c) *
        (∏ τ ∈ Γ, ∏ idx : Fin τ.midShells.length,
          ((midSl (τ.midShells[idx]) (τ, idx.val)).prod fun x c => x ^ c)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun τ hτ => (hA_of_spec τ hτ).2.2.2.2.1
    rw [hprod_A]
    congr 1
    · -- Regroup `uSl` product by `s0 ∈ uShells`
      have hfib := Finset.prod_fiberwise_of_maps_to (s := Γ) (t := uShells)
        (g := fun τ => τ.uShell) (fun τ hτ => (hΓ_valid τ hτ).1)
        (fun τ => (uSl τ.uShell τ).prod fun x c => x ^ c)
      rw [← hfib]
      refine Finset.prod_congr rfl fun s0 hs0 => ?_
      have hcongr : ∏ τ ∈ Γ.filter (fun τ => τ.uShell = s0), (uSl τ.uShell τ).prod (fun x c => x ^ c) =
          ∏ τ ∈ Γ.filter (fun τ => τ.uShell = s0), (uSl s0 τ).prod (fun x c => x ^ c) :=
        Finset.prod_congr rfl fun τ hτ => by rw [(Finset.mem_filter.mp hτ).2]
      rw [hcongr]
      have hprod_sum : ∀ (S : Finset TupleSpec) (f : TupleSpec → (ℕ →₀ ℕ)),
          (∏ τ ∈ S, (f τ).prod fun x c => x ^ c) = ((∑ τ ∈ S, f τ).prod fun x c => x ^ c) := by
        intro S f
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            Finsupp.prod_add_index' (by intro _; exact pow_zero _) (by intro _ _ _; exact pow_add _ _ _)]
      rw [hprod_sum, (huSl_spec s0 hs0).1]
    · -- Regroup `midSl` product by `s ∈ midShells` via `slotSet s`
      let allSlots : Finset (TupleSpec × ℕ) :=
        Γ.biUnion fun τ => (Finset.range τ.midShells.length).image fun idx => (τ, idx)
      let slotShell (p : TupleSpec × ℕ) : ℕ := p.1.midShells.getD p.2 0
      have hall_disj : (Γ : Set TupleSpec).PairwiseDisjoint
          (fun τ => (Finset.range τ.midShells.length).image fun idx => (τ, idx)) := by
        intro τ1 _ τ2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
      have hLHS_eq : (∏ τ ∈ Γ, ∏ idx : Fin τ.midShells.length,
          ((midSl (τ.midShells[idx]) (τ, idx.val)).prod fun x c => x ^ c)) =
          ∏ p ∈ allSlots, ((midSl (slotShell p) p).prod fun x c => x ^ c) := by
        rw [Finset.prod_biUnion hall_disj]
        refine Finset.prod_congr rfl fun τ _ => ?_
        have hinj : Function.Injective (fun idx : ℕ => (τ, idx)) := fun _ _ h => congrArg Prod.snd h
        rw [Finset.prod_image (fun _ _ _ _ h => hinj h), ← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun idx _ => ?_
        have hget : slotShell (τ, idx.val) = τ.midShells[idx] := by
          simp [slotShell, List.getD_eq_getElem?_getD, idx.isLt]
        rw [hget]
      rw [hLHS_eq]
      have hmaps : ∀ p ∈ allSlots, slotShell p ∈ midShells := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨τ, hτ, hp'⟩
        rcases Finset.mem_image.mp hp' with ⟨idx, hidx, rfl⟩
        have hidx_lt : idx < τ.midShells.length := Finset.mem_range.mp hidx
        have hget : slotShell (τ, idx) = τ.midShells[idx] := by
          simp [slotShell, List.getD_eq_getElem?_getD, hidx_lt]
        rw [hget]
        exact (hΓ_valid τ hτ).2.2.2.2 _ (List.getElem_mem hidx_lt)
      rw [← Finset.prod_fiberwise_of_maps_to hmaps]
      refine Finset.prod_congr rfl fun s hs => ?_
      have hfilt_eq : allSlots.filter (fun p => slotShell p = s) = slotSet s := by
        ext ⟨τ, idx⟩
        simp only [allSlots, slotSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_range]
        constructor
        · rintro ⟨⟨τ', hτ', idx', hidx', heq⟩, hsh⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          refine ⟨⟨τ', hτ', idx', hidx', rfl⟩, ?_⟩
          simp only [slotShell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx',
            Option.getD_some] at hsh
          simp [hidx', hsh]
        · rintro ⟨⟨τ', hτ', idx', hidx', heq⟩, hget⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          refine ⟨⟨τ', hτ', idx', hidx', rfl⟩, ?_⟩
          simp [slotShell, List.getD_eq_getElem?_getD, hget]
      rw [hfilt_eq]
      have hcongr : ∏ p ∈ slotSet s, ((midSl (slotShell p) p).prod fun x c => x ^ c) =
          ∏ p ∈ slotSet s, ((midSl s p).prod fun x c => x ^ c) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hget := (Finset.mem_filter.mp hp).2
        have hsh : slotShell p = s := by simp [slotShell, List.getD_eq_getElem?_getD, hget]
        rw [hsh]
      rw [hcongr]
      have hprod_sum : ∀ (S : Finset (TupleSpec × ℕ)) (f : (TupleSpec × ℕ) → (ℕ →₀ ℕ)),
          (∏ p ∈ S, (f p).prod fun x c => x ^ c) = ((∑ p ∈ S, f p).prod fun x c => x ^ c) := by
        intro S f
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            Finsupp.prod_add_index' (by intro _; exact pow_zero _) (by intro _ _ _; exact pow_add _ _ _)]
      rw [hprod_sum, (hmidSl_spec s hs).1]
  · intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨j, hj, hbj⟩
    exact (hT_of_spec j hj).2.2.2.2 b hbj

/-! ### Section 4: Exact Zero-Remainder Integer Rounding on `(2 * (n / Y), Y]` -/

/-- **Exact Zero-Remainder Integer Rounding Theorem:**
Given a continuous tuple-weight solution `w : ι → ℝ` (`0 ≤ w τ`) on a finite set of tuple types `Γ`
and shells `S` with exact-zero-remainder subset `S_exact ⊆ S` (the upper shells `s > ⌊0.35 T0⌋`),
where every exact shell `s ∈ S_exact` has a designated repair tuple `rep s ∈ Γ` touching `s` with
coefficient `1` and all other `s' ∈ S_exact` with coefficient `0`, produces integer counts `x : ι → ℕ`
achieving:
1. **EXACT `0` remainder** on every `s ∈ S_exact`: `∑ τ ∈ Γ, coeff τ s * x τ = supply s`,
2. **NO overshoot** on every lower shell `s ∈ S \ S_exact`: `∑ τ ∈ Γ, coeff τ s * x τ ≤ supply s`,
3. **Explicit remainder bound** on every lower shell `s ∈ S \ S_exact`,
4. **Scale-bound preservation**: `⌊w τ⌋₊ ≤ x τ` and `x τ ≤ ⌊w τ⌋₊ + ∑ τ' ∈ Γ, coeff τ' s'` for
   `τ = rep s'` (and `x τ = ⌊w τ⌋₊` for all other `τ`). -/
theorem exact_zero_remainder_rounding {ι : Type*} [DecidableEq ι]
    (Γ : Finset ι) (S S_exact : Finset ℕ) (_hsub : S_exact ⊆ S)
    (coeff : ι → ℕ → ℕ) (supply : ℕ → ℕ) (w : ι → ℝ) (rep : ℕ → ι)
    (hw_nn : ∀ τ ∈ Γ, 0 ≤ w τ)
    (hrep_mem : ∀ s ∈ S_exact, rep s ∈ Γ)
    (hrep_diag : ∀ s ∈ S_exact, coeff (rep s) s = 1)
    (hrep_off : ∀ s ∈ S_exact, ∀ s' ∈ S_exact, s' ≠ s → coeff (rep s) s' = 0)
    -- Exact continuous balance on `S_exact`
    (hbal_exact : ∀ s ∈ S_exact,
      ∑ τ ∈ Γ, (coeff τ s : ℝ) * w τ = (supply s : ℝ))
    -- Slack on lower shells `s ∈ S \ S_exact` absorbing repair-tuple demand
    (hslack_lower : ∀ s ∈ S \ S_exact,
      (∑ τ ∈ Γ, (coeff τ s : ℝ) * w τ) +
        ((∑ s' ∈ S_exact, coeff (rep s') s * (∑ τ ∈ Γ, coeff τ s') : ℕ) : ℝ) ≤ (supply s : ℝ)) :
    ∃ x : ι → ℕ,
      (∀ s ∈ S_exact, ∑ τ ∈ Γ, coeff τ s * x τ = supply s) ∧
      (∀ s ∈ S \ S_exact, ∑ τ ∈ Γ, coeff τ s * x τ ≤ supply s) ∧
      (∀ s ∈ S \ S_exact,
        ((supply s - ∑ τ ∈ Γ, coeff τ s * x τ : ℕ) : ℝ) ≤
          (supply s : ℝ) - (∑ τ ∈ Γ, (coeff τ s : ℝ) * w τ) + ((∑ τ ∈ Γ, coeff τ s : ℕ) : ℝ)) ∧
      (∀ τ ∈ Γ, ⌊w τ⌋₊ ≤ x τ) ∧
      (∀ τ ∈ Γ, (∀ s' ∈ S_exact, rep s' ≠ τ) → x τ = ⌊w τ⌋₊) ∧
      (∀ s' ∈ S_exact, x (rep s') ≤ ⌊w (rep s')⌋₊ + ∑ τ ∈ Γ, coeff τ s') := by
  classical
  -- Step 1: Floor deficit on each exact shell `s ∈ S_exact`.
  let base (s : ℕ) : ℕ := ∑ τ ∈ Γ, coeff τ s * ⌊w τ⌋₊
  let defic (s : ℕ) : ℕ := supply s - base s
  have hbase_le_exact : ∀ s ∈ S_exact, base s ≤ supply s := by
    intro s hs
    have hR : (base s : ℝ) ≤ (supply s : ℝ) := by
      rw [← hbal_exact s hs]
      dsimp only [base]
      push_cast
      refine Finset.sum_le_sum fun τ hτ => ?_
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (hw_nn τ hτ)) (Nat.cast_nonneg _)
    exact_mod_cast hR
  have hdefic_le : ∀ s ∈ S_exact, defic s ≤ ∑ τ ∈ Γ, coeff τ s := by
    intro s hs
    have hR : (defic s : ℝ) ≤ ((∑ τ ∈ Γ, coeff τ s : ℕ) : ℝ) := by
      dsimp only [defic]
      rw [Nat.cast_sub (hbase_le_exact s hs), ← hbal_exact s hs]
      dsimp only [base]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun τ hτ => ?_
      have hlt : w τ - (⌊w τ⌋₊ : ℝ) ≤ 1 := by
        have := Nat.lt_floor_add_one (w τ)
        linarith
      have hrew : (coeff τ s : ℝ) * w τ - (coeff τ s : ℝ) * (⌊w τ⌋₊ : ℝ) =
          (coeff τ s : ℝ) * (w τ - (⌊w τ⌋₊ : ℝ)) := by ring
      rw [hrew]
      nlinarith only [hlt, Nat.cast_nonneg (α := ℝ) (coeff τ s)]
    exact_mod_cast hR
  -- `rep` is automatically injective on `S_exact`!
  have hrep_inj : Set.InjOn rep S_exact := by
    intro s1 hs1 s2 hs2 heq
    by_contra hne
    have h1 := hrep_diag s1 hs1
    have h0 := hrep_off s2 hs2 s1 hs1 hne
    rw [← heq] at h0
    omega
  -- Step 2: Define rounded counts `x τ`.
  let x : ι → ℕ := fun τ => ⌊w τ⌋₊ + ∑ s' ∈ S_exact, if rep s' = τ then defic s' else 0
  have hsum_x : ∀ s : ℕ,
      ∑ τ ∈ Γ, coeff τ s * x τ = base s + ∑ s' ∈ S_exact, coeff (rep s') s * defic s' := by
    intro s
    dsimp only [x, base]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' hs' => ?_
    have hite : ∀ τ : ι, coeff τ s * (if rep s' = τ then defic s' else 0) =
        if τ = rep s' then coeff (rep s') s * defic s' else 0 := by
      intro τ
      by_cases h1 : rep s' = τ
      · subst h1; simp
      · simp [h1, Ne.symm h1]
    simp_rw [hite]
    rw [Finset.sum_ite_eq' Γ (rep s'), ite_eq_left (hrep_mem s' hs')]
  refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Exact `0` remainder on `S_exact`
    intro s hs
    rw [hsum_x s]
    have hdiag_sum : ∑ s' ∈ S_exact, coeff (rep s') s * defic s' = defic s := by
      have hpt : ∀ s' ∈ S_exact, coeff (rep s') s * defic s' = if s' = s then defic s else 0 := by
        intro s' hs'
        split_ifs with heq
        · rw [heq, hrep_diag s hs, one_mul]
        · rw [hrep_off s' hs' s hs (Ne.symm heq), zero_mul]
      rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq' S_exact s, ite_eq_left hs]
    rw [hdiag_sum]
    exact Nat.add_sub_of_le (hbase_le_exact s hs)
  · -- No overshoot on `S \ S_exact`
    intro s hs
    rw [hsum_x s]
    have hR : ((base s + ∑ s' ∈ S_exact, coeff (rep s') s * defic s' : ℕ) : ℝ) ≤ (supply s : ℝ) := by
      have h1 : (base s : ℝ) ≤ ∑ τ ∈ Γ, (coeff τ s : ℝ) * w τ := by
        dsimp only [base]; push_cast
        exact Finset.sum_le_sum fun τ hτ =>
          mul_le_mul_of_nonneg_left (Nat.floor_le (hw_nn τ hτ)) (Nat.cast_nonneg _)
      have h2 : (∑ s' ∈ S_exact, coeff (rep s') s * defic s') ≤
          ∑ s' ∈ S_exact, coeff (rep s') s * (∑ τ ∈ Γ, coeff τ s') :=
        Finset.sum_le_sum fun s' hs' => Nat.mul_le_mul_left _ (hdefic_le s' hs')
      have h2R : ((∑ s' ∈ S_exact, coeff (rep s') s * defic s' : ℕ) : ℝ) ≤
          ((∑ s' ∈ S_exact, coeff (rep s') s * (∑ τ ∈ Γ, coeff τ s') : ℕ) : ℝ) := by
        exact_mod_cast h2
      have hcast : ((base s + ∑ s' ∈ S_exact, coeff (rep s') s * defic s' : ℕ) : ℝ) =
          (base s : ℝ) + ((∑ s' ∈ S_exact, coeff (rep s') s * defic s' : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      linarith only [h1, h2R, hslack_lower s hs]
    exact_mod_cast hR
  · -- Explicit remainder bound on `S \ S_exact`
    intro s hs
    have hno_over : ∑ τ ∈ Γ, coeff τ s * x τ ≤ supply s := by
      rw [hsum_x s]
      have hR : ((base s + ∑ s' ∈ S_exact, coeff (rep s') s * defic s' : ℕ) : ℝ) ≤ (supply s : ℝ) := by
        have h1 : (base s : ℝ) ≤ ∑ τ ∈ Γ, (coeff τ s : ℝ) * w τ := by
          dsimp only [base]; push_cast
          exact Finset.sum_le_sum fun τ hτ =>
            mul_le_mul_of_nonneg_left (Nat.floor_le (hw_nn τ hτ)) (Nat.cast_nonneg _)
        have h2 : (∑ s' ∈ S_exact, coeff (rep s') s * defic s') ≤
            ∑ s' ∈ S_exact, coeff (rep s') s * (∑ τ ∈ Γ, coeff τ s') :=
          Finset.sum_le_sum fun s' hs' => Nat.mul_le_mul_left _ (hdefic_le s' hs')
        have h2R : ((∑ s' ∈ S_exact, coeff (rep s') s * defic s' : ℕ) : ℝ) ≤
            ((∑ s' ∈ S_exact, coeff (rep s') s * (∑ τ ∈ Γ, coeff τ s') : ℕ) : ℝ) := by
          exact_mod_cast h2
        rw [Nat.cast_add]; linarith only [h1, h2R, hslack_lower s hs]
      exact_mod_cast hR
    rw [Nat.cast_sub hno_over]
    have hge_base : (base s : ℝ) ≤ ((∑ τ ∈ Γ, coeff τ s * x τ : ℕ) : ℝ) := by
      rw [hsum_x s]; exact_mod_cast Nat.le_add_right _ _
    have hgap : (∑ τ ∈ Γ, (coeff τ s : ℝ) * w τ) - (base s : ℝ) ≤ ((∑ τ ∈ Γ, coeff τ s : ℕ) : ℝ) := by
      dsimp only [base]; push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun τ hτ => ?_
      have hlt : w τ - (⌊w τ⌋₊ : ℝ) ≤ 1 := by have := Nat.lt_floor_add_one (w τ); linarith
      have hrew : (coeff τ s : ℝ) * w τ - (coeff τ s : ℝ) * (⌊w τ⌋₊ : ℝ) =
          (coeff τ s : ℝ) * (w τ - (⌊w τ⌋₊ : ℝ)) := by ring
      rw [hrew]; nlinarith only [hlt, Nat.cast_nonneg (α := ℝ) (coeff τ s)]
    linarith only [hge_base, hgap]
  · intro τ _; exact Nat.le_add_right _ _
  · intro τ _ hne
    dsimp only [x]
    have hzero : (∑ s' ∈ S_exact, if rep s' = τ then defic s' else 0) = 0 :=
      Finset.sum_eq_zero fun s' hs' => by rw [ite_eq_right (hne s' hs')]
    rw [hzero, add_zero]
  · intro s' hs'
    dsimp only [x]
    have hsum_eq : (∑ s ∈ S_exact, if rep s = rep s' then defic s else 0) = defic s' := by
      have hpt : ∀ s ∈ S_exact, (if rep s = rep s' then defic s else 0) =
          if s = s' then defic s' else 0 := by
        intro s hs
        by_cases heq : s = s'
        · subst heq; simp
        · rw [ite_eq_right heq, ite_eq_right (fun h => heq (hrep_inj hs hs' h))]
      rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq' S_exact s', ite_eq_left hs']
    rw [hsum_eq]
    exact Nat.add_le_add_left (hdefic_le s' hs') _

/-- Drop `rem` distinct single primes (`c(q) = 1`) from a prime pool `m : ℕ →₀ ℕ` supported on
`P_s` (`∀ q ∈ P_s, 1 ≤ m q`) whenever `rem ≤ P_s.card`. -/
theorem drop_single_prime_remainders (P_s : Finset ℕ) (m : ℕ →₀ ℕ) (rem : ℕ)
    (hrem : rem ≤ P_s.card) (hm_pos : ∀ q ∈ P_s, 1 ≤ m q) :
    ∃ (S_drop : Finset ℕ) (m' : ℕ →₀ ℕ),
      S_drop ⊆ P_s ∧
      S_drop.card = rem ∧
      (∀ x, m' x ≤ m x) ∧
      ((m'.sum fun _ c => c) + rem = (m.sum fun _ c => c)) ∧
      ((m'.prod fun x c => x ^ c) * (∏ q ∈ S_drop, q) = (m.prod fun x c => x ^ c)) := by
  classical
  obtain ⟨S_drop, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hrem
  let d : ℕ →₀ ℕ := ∑ q ∈ S_drop, Finsupp.single q 1
  have hd_apply : ∀ x, d x = if x ∈ S_drop then 1 else 0 := by
    intro x
    dsimp only [d]
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq' S_drop x]
  have hd_le : ∀ x, d x ≤ m x := by
    intro x
    rw [hd_apply]
    split_ifs with hx
    · exact hm_pos x (hS_sub hx)
    · exact Nat.zero_le _
  let m' : ℕ →₀ ℕ := m - d
  have hm'_add : m' + d = m := by
    ext x
    simp only [m', Finsupp.add_apply, Finsupp.tsub_apply]
    exact Nat.sub_add_cancel (hd_le x)
  have hd_sum : (d.sum fun _ c => c) = rem := by
    rw [← hS_card]
    have hgen : ∀ s : Finset ℕ, ((∑ q ∈ s, Finsupp.single q (1 : ℕ)).sum fun _ c => c) = s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.sum_add_index' (by simp) (by intros; ring),
          Finsupp.sum_single_index (by simp), ih, Finset.card_insert_of_notMem ha]
        omega
    exact hgen S_drop
  have hd_prod : (d.prod fun x c => x ^ c) = ∏ q ∈ S_drop, q := by
    have hgen : ∀ s : Finset ℕ, ((∑ q ∈ s, Finsupp.single q (1 : ℕ)).prod fun x c => x ^ c) = ∏ q ∈ s, q := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha,
          Finsupp.prod_add_index' (by intro _; exact pow_zero _) (by intro _ _ _; exact pow_add _ _ _),
          Finsupp.prod_single_index (pow_zero _), pow_one, ih, Finset.prod_insert ha]
    exact hgen S_drop
  refine ⟨S_drop, m', hS_sub, hS_card, fun x => by simp [m'], ?_, ?_⟩
  · have h := congrArg (fun f : ℕ →₀ ℕ => f.sum fun _ c => c) hm'_add
    rw [Finsupp.sum_add_index' (by simp) (by intros; ring), hd_sum] at h
    exact h
  · have h := congrArg (fun f : ℕ →₀ ℕ => f.prod fun x c => x ^ c) hm'_add
    rw [Finsupp.prod_add_index' (by intro _; exact pow_zero _) (by intro _ _ _; exact pow_add _ _ _),
      hd_prod] at h
    exact h

/-- Multi-shell single-prime remainder dropping across lower shells `S_rem`: since `microPrimes s`
are pairwise disjoint across distinct `s`, returns a single `Finset ℕ` `S_drop` of distinct primes
(`c(q) = 1`) with exact cardinality `∑ s ∈ S_rem, rem s` and exact product conservation. -/
theorem drop_single_prime_remainders_multi (S_rem : Finset ℕ)
    (P_of : ℕ → Finset ℕ) (m_of : ℕ → (ℕ →₀ ℕ)) (rem : ℕ → ℕ)
    (hP_sub : ∀ s ∈ S_rem, P_of s ⊆ microPrimes s)
    (hrem : ∀ s ∈ S_rem, rem s ≤ (P_of s).card)
    (hm_pos : ∀ s ∈ S_rem, ∀ q ∈ P_of s, 1 ≤ m_of s q) :
    ∃ (S_drop : Finset ℕ) (m'_of : ℕ → (ℕ →₀ ℕ)),
      (∀ q ∈ S_drop, ∃ s ∈ S_rem, q ∈ P_of s) ∧
      S_drop.card = ∑ s ∈ S_rem, rem s ∧
      (∀ s ∈ S_rem, ∀ x, m'_of s x ≤ m_of s x) ∧
      (∀ s ∈ S_rem, ((m'_of s).sum fun _ c => c) + rem s = ((m_of s).sum fun _ c => c)) ∧
      ((∏ s ∈ S_rem, (m'_of s).prod fun x c => x ^ c) * (∏ q ∈ S_drop, q) =
        ∏ s ∈ S_rem, (m_of s).prod fun x c => x ^ c) := by
  classical
  have hex : ∀ s ∈ S_rem, ∃ S_d : Finset ℕ, ∃ m' : ℕ →₀ ℕ,
      S_d ⊆ P_of s ∧ S_d.card = rem s ∧ (∀ x, m' x ≤ m_of s x) ∧
      ((m'.sum fun _ c => c) + rem s = ((m_of s).sum fun _ c => c)) ∧
      ((m'.prod fun x c => x ^ c) * (∏ q ∈ S_d, q) = ((m_of s).prod fun x c => x ^ c)) :=
    fun s hs => drop_single_prime_remainders (P_of s) (m_of s) (rem s) (hrem s hs) (hm_pos s hs)
  let Sd : ℕ → Finset ℕ := fun s => if h : s ∈ S_rem then (hex s h).choose else ∅
  let m'_of : ℕ → (ℕ →₀ ℕ) := fun s => if h : s ∈ S_rem then (hex s h).choose_spec.choose else 0
  have hspec : ∀ s ∈ S_rem,
      Sd s ⊆ P_of s ∧ (Sd s).card = rem s ∧ (∀ x, m'_of s x ≤ m_of s x) ∧
      (((m'_of s).sum fun _ c => c) + rem s = ((m_of s).sum fun _ c => c)) ∧
      (((m'_of s).prod fun x c => x ^ c) * (∏ q ∈ Sd s, q) = ((m_of s).prod fun x c => x ^ c)) := by
    intro s hs
    simp only [Sd, m'_of, dite_eq_left hs]
    exact (hex s hs).choose_spec.choose_spec
  have hdisj : (S_rem : Set ℕ).PairwiseDisjoint Sd := by
    intro s1 hs1 s2 hs2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq1 hq2
    have h1 := mem_microPrimes_iff.mp (hP_sub s1 hs1 ((hspec s1 hs1).1 hq1))
    have h2 := mem_microPrimes_iff.mp (hP_sub s2 hs2 ((hspec s2 hs2).1 hq2))
    exact hne (h1.2.symm.trans h2.2)
  refine ⟨S_rem.biUnion Sd, m'_of, ?_, ?_, fun s hs => (hspec s hs).2.2.1,
    fun s hs => (hspec s hs).2.2.2.1, ?_⟩
  · intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨s, hs, hqs⟩
    exact ⟨s, hs, (hspec s hs).1 hqs⟩
  · rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun s hs => (hspec s hs).2.1
  · rw [Finset.prod_biUnion hdisj, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s hs => (hspec s hs).2.2.2.2

/-- **Micro-shell `Y` and `Z`-Cutoff Localization:**
For eventually all `n : ℕ` (with `Y = ⌊n^{13/20}⌋₊` and `Z = ⌊n^{6/100}⌋₊`):
1. Every integer `p > 2 * (n / Y)` satisfies `35 * T0 n / 100 < microShell p` (so exact-zero-remainder
   rounding on `s > 35 * T0 n / 100` covers ALL primes in `(2 * (n / Y), Y]` with zero leftovers!).
2. Every integer `x ≥ 1` with `microShell x ≤ 35 * T0 n / 100` satisfies `x ≤ ⌊n^{36/100}⌋₊`
   (automatically disjoint from `R ∪ R3 ⊆ (n^{0.40}, n^{0.50}]`!).
3. Every integer `x ≥ 1` with `x ≤ Y` satisfies `microShell x ≤ 65 * T0 n / 100 + 1`.
4. Every integer `x ≥ 1` with `x ≤ Z` satisfies `microShell x ≤ 6 * T0 n / 100`, and
   contrapositively every integer `x` with `6 * T0 n / 100 < microShell x` satisfies `Z < x`
   (so every prime in micro-shell `s > 6 * T0 n / 100` is strictly `Z`-rough). -/
theorem eventually_microShell_Y_cutoffs :
    ∀ᶠ n : ℕ in atTop,
      let Y := ⌊(n : ℝ) ^ ((13 : ℝ) / 20)⌋₊
      let Z := ⌊(n : ℝ) ^ ((6 : ℝ) / 100)⌋₊
      (∀ p, 2 * (n / Y) < p → 35 * T0 n / 100 < microShell p) ∧
      (∀ x, 1 ≤ x → microShell x ≤ 35 * T0 n / 100 → x ≤ ⌊(n : ℝ) ^ ((36 : ℝ) / 100)⌋₊) ∧
      (∀ x, 1 ≤ x → x ≤ Y → microShell x ≤ 65 * T0 n / 100 + 1) ∧
      (∀ x, 1 ≤ x → x ≤ Z → microShell x ≤ 6 * T0 n / 100) ∧
      (∀ x, 6 * T0 n / 100 < microShell x → Z < x) := by
  have h1 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 20) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ((7 : ℝ) / 20)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop 4
  have h2 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 5)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop 4
  have h3 : ∀ᶠ n : ℕ in atTop, (16 : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ((13 : ℝ) / 20)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13 / 20)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop 16
  filter_upwards [eventually_ge_atTop 100, h1, h2, h3] with n hn h7 h5 h13
  intro Y Z
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hT0_pow_le : (2 : ℝ) ^ (T0 n) ≤ 2 * (n : ℝ) ^ (20 : ℕ) := by
    have hdef : T0 n = Nat.log 2 (n ^ 20) + 1 := rfl
    rw [hdef, pow_succ, mul_comm]
    have hlog : (2 : ℕ) ^ Nat.log 2 (n ^ 20) ≤ n ^ 20 := Nat.pow_log_le_self 2 (by positivity)
    have hlogR : (2 : ℝ) ^ Nat.log 2 (n ^ 20) ≤ (n : ℝ) ^ (20 : ℕ) := by exact_mod_cast hlog
    linarith
  have hT0_pow_gt : (n : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (T0 n) := by
    have hdef : T0 n = Nat.log 2 (n ^ 20) + 1 := rfl
    have hlt : n ^ 20 < 2 ^ (Nat.log 2 (n ^ 20) + 1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [hdef]
    exact_mod_cast hlt
  -- Key bound: `2 ^ (35 * T0 n / 100 + 1) ≤ 4 * n ^ 7`
  have hpow35 : (2 : ℝ) ^ (35 * T0 n / 100 + 1) ≤ 4 * (n : ℝ) ^ (7 : ℕ) := by
    -- Raise both sides to the 20th power: `(2^(35*T0/100 + 1))^20 ≤ 2^(7*T0 + 20) ≤ 2^20 * (2*n^20)^7 = 2^27 * n^140 < (4*n^7)^20 = 2^40 * n^140`
    have h20 : ((2 : ℝ) ^ (35 * T0 n / 100 + 1)) ^ (20 : ℕ) ≤ (4 * (n : ℝ) ^ (7 : ℕ)) ^ (20 : ℕ) := by
      have hexp : (35 * T0 n / 100 + 1) * 20 ≤ 7 * T0 n + 20 := by omega
      calc ((2 : ℝ) ^ (35 * T0 n / 100 + 1)) ^ (20 : ℕ)
          = (2 : ℝ) ^ ((35 * T0 n / 100 + 1) * 20) := by rw [← pow_mul]
        _ ≤ (2 : ℝ) ^ (7 * T0 n + 20) := pow_le_pow_right₀ (by norm_num) hexp
        _ = (2 : ℝ) ^ (20 : ℕ) * ((2 : ℝ) ^ (T0 n)) ^ (7 : ℕ) := by rw [pow_add, mul_comm 7, pow_mul, mul_comm]
        _ ≤ (2 : ℝ) ^ (20 : ℕ) * (2 * (n : ℝ) ^ (20 : ℕ)) ^ (7 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT0_pow_le 7) (by positivity)
        _ = (2 : ℝ) ^ (27 : ℕ) * (n : ℝ) ^ (140 : ℕ) := by ring
        _ ≤ (4 * (n : ℝ) ^ (7 : ℕ)) ^ (20 : ℕ) := by
            have h4 : (4 * (n : ℝ) ^ (7 : ℕ)) ^ (20 : ℕ) = (2 : ℝ) ^ (40 : ℕ) * (n : ℝ) ^ (140 : ℕ) := by ring
            rw [h4]
            have h27 : (2 : ℝ) ^ (27 : ℕ) ≤ (2 : ℝ) ^ (40 : ℕ) := by norm_num
            nlinarith [pow_nonneg hn_pos.le 140]
    exact le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity) h20
  have hZ_upper : ∀ x, 1 ≤ x → x ≤ Z → microShell x ≤ 6 * T0 n / 100 := by
    intro x hx hxZ
    have hxR : (x : ℝ) ≤ (n : ℝ) ^ ((6 : ℝ) / 100) :=
      le_trans (by exact_mod_cast hxZ) (Nat.floor_le (by positivity))
    have hx20_50 : ((x : ℝ) ^ (20 : ℕ)) ^ (50 : ℕ) ≤ (n : ℝ) ^ (60 : ℕ) := by
      calc ((x : ℝ) ^ (20 : ℕ)) ^ (50 : ℕ)
          = (x : ℝ) ^ (1000 : ℕ) := by ring
        _ ≤ ((n : ℝ) ^ ((6 : ℝ) / 100)) ^ (1000 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hxR 1000
        _ = (n : ℝ) ^ (60 : ℕ) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ ((6 : ℝ) / 100)), ← Real.rpow_mul hn_pos.le]
            norm_num
    have h60_lt : (n : ℝ) ^ (60 : ℕ) < ((2 : ℝ) ^ (6 * T0 n / 100 + 1)) ^ (50 : ℕ) := by
      have hexp : 3 * T0 n < (6 * T0 n / 100 + 1) * 50 := by omega
      calc (n : ℝ) ^ (60 : ℕ)
          = ((n : ℝ) ^ (20 : ℕ)) ^ (3 : ℕ) := by ring
        _ < ((2 : ℝ) ^ (T0 n)) ^ (3 : ℕ) := pow_lt_pow_left₀ hT0_pow_gt (by positivity) (by decide)
        _ = (2 : ℝ) ^ (3 * T0 n) := by rw [← pow_mul, mul_comm]
        _ < (2 : ℝ) ^ ((6 * T0 n / 100 + 1) * 50) := pow_lt_pow_right₀ (by norm_num) hexp
        _ = ((2 : ℝ) ^ (6 * T0 n / 100 + 1)) ^ (50 : ℕ) := by rw [pow_mul]
    have hx20_lt : (x : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (6 * T0 n / 100 + 1) :=
      lt_of_pow_lt_pow_left₀ 50 (by positivity) (lt_of_le_of_lt hx20_50 h60_lt)
    by_contra hgt
    push Not at hgt
    have hge_sh : 2 ^ (6 * T0 n / 100 + 1) ≤ x ^ 20 := by
      have h1 := ((microShell_eq_iff hx).mp rfl).1
      exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h1
    have hge_shR : (2 : ℝ) ^ (6 * T0 n / 100 + 1) ≤ (x : ℝ) ^ (20 : ℕ) := by exact_mod_cast hge_sh
    linarith
  refine ⟨?_, ?_, ?_, hZ_upper, ?_⟩
  · -- Part 1: `2 * (n / Y) < p → 35 * T0 n / 100 < microShell p`
    intro p hp
    have hY_pos : 0 < Y := by
      have : 1 ≤ Y := Nat.le_floor (by linarith)
      omega
    have hY_le : (Y : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) := Nat.floor_le (by positivity)
    have hdiv_ge : (n : ℝ) ^ ((7 : ℝ) / 20) - 1 ≤ ((n / Y : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod n Y
      have hmod := Nat.mod_lt n hY_pos
      have hlt : (n : ℝ) < (((n / Y : ℕ) : ℝ) + 1) * (Y : ℝ) := by
        have hnat : n < (n / Y + 1) * Y := by rw [add_mul, one_mul, mul_comm (n / Y)]; omega
        exact_mod_cast hnat
      have hdiv1 : (n : ℝ) / (Y : ℝ) < ((n / Y : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ (by exact_mod_cast hY_pos)).mpr hlt
      have hdiv2 : (n : ℝ) ^ ((7 : ℝ) / 20) ≤ (n : ℝ) / (Y : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hY_pos)]
        calc (n : ℝ) ^ ((7 : ℝ) / 20) * (Y : ℝ)
            ≤ (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((13 : ℝ) / 20) :=
              mul_le_mul_of_nonneg_left hY_le (by positivity)
          _ = (n : ℝ) ^ ((7 : ℝ) / 20 + (13 : ℝ) / 20) := (Real.rpow_add hn_pos _ _).symm
          _ = (n : ℝ) := by norm_num
      linarith
    have hp_ge : (3 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20) ≤ (p : ℝ) := by
      have hpR : 2 * ((n / Y : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_lt hp)
      linarith
    have hp20_gt : (2 : ℝ) ^ (35 * T0 n / 100 + 1) < (p : ℝ) ^ (20 : ℕ) := by
      have hpow_ge : ((3 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20)) ^ (20 : ℕ) ≤ (p : ℝ) ^ (20 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hp_ge 20
      have hsimp : ((3 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 20)) ^ (20 : ℕ) =
          (3 / 2 : ℝ) ^ (20 : ℕ) * (n : ℝ) ^ (7 : ℕ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((7 : ℝ) / 20)), ← Real.rpow_mul hn_pos.le]
        norm_num
      rw [hsimp] at hpow_ge
      have h32 : (4 : ℝ) < (3 / 2 : ℝ) ^ (20 : ℕ) := by norm_num
      have hn7_pos : (0 : ℝ) < (n : ℝ) ^ (7 : ℕ) := by positivity
      linarith [hpow35, mul_lt_mul_of_pos_right h32 hn7_pos]
    have hp_pos : 1 ≤ p := by omega
    by_contra hle
    push Not at hle
    have hlt20 := ((microShell_eq_iff hp_pos).mp rfl).2
    have hle_pow : p ^ 20 < 2 ^ (35 * T0 n / 100 + 1) :=
      lt_of_lt_of_le hlt20 (Nat.pow_le_pow_right (by decide) (by omega))
    have hle_powR : (p : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (35 * T0 n / 100 + 1) := by exact_mod_cast hle_pow
    linarith
  · -- Part 2: `microShell x ≤ 35 * T0 n / 100 → x ≤ ⌊n^{36/100}⌋₊`
    intro x hx hxsh
    apply Nat.le_floor
    have hx20_lt : (x : ℝ) ^ (20 : ℕ) < 4 * (n : ℝ) ^ (7 : ℕ) := by
      have hlt20 := ((microShell_eq_iff hx).mp rfl).2
      have hle_pow : x ^ 20 < 2 ^ (35 * T0 n / 100 + 1) :=
        lt_of_lt_of_le hlt20 (Nat.pow_le_pow_right (by decide) (by omega))
      have hle_powR : (x : ℝ) ^ (20 : ℕ) < (2 : ℝ) ^ (35 * T0 n / 100 + 1) := by exact_mod_cast hle_pow
      linarith [hpow35]
    have hrpow20 : ((n : ℝ) ^ ((36 : ℝ) / 100)) ^ (20 : ℕ) = (n : ℝ) ^ (7 : ℕ) * (n : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((36 : ℝ) / 100)), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (n : ℝ) 7, ← Real.rpow_add hn_pos]
      norm_num
    have h20_le : (x : ℝ) ^ (20 : ℕ) ≤ ((n : ℝ) ^ ((36 : ℝ) / 100)) ^ (20 : ℕ) := by
      rw [hrpow20]
      nlinarith [h5, pow_nonneg hn_pos.le 7]
    exact le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity) h20_le
  · -- Part 3: `x ≤ Y → microShell x ≤ 65 * T0 n / 100 + 1`
    intro x hx hxY
    have hxR : (x : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 20) :=
      le_trans (by exact_mod_cast hxY) (Nat.floor_le (by positivity))
    have hx20_le : (x : ℝ) ^ (20 : ℕ) ≤ (n : ℝ) ^ (13 : ℕ) := by
      calc (x : ℝ) ^ (20 : ℕ)
          ≤ ((n : ℝ) ^ ((13 : ℝ) / 20)) ^ (20 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hxR 20
        _ = (n : ℝ) ^ (13 : ℕ) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ ((13 : ℝ) / 20)), ← Real.rpow_mul hn_pos.le]
            norm_num
    have h20_gt : (n : ℝ) ^ (13 : ℕ) < (2 : ℝ) ^ (65 * T0 n / 100 + 2) := by
      -- Raise to 20th power: `(n^13)^20 = (n^20)^13 < (2^T0)^13 = 2^(13*T0) < 2^((65*T0/100 + 2)*20)`
      have hexp : 13 * T0 n < (65 * T0 n / 100 + 2) * 20 := by omega
      have hlt : ((n : ℝ) ^ (13 : ℕ)) ^ (20 : ℕ) < ((2 : ℝ) ^ (65 * T0 n / 100 + 2)) ^ (20 : ℕ) := by
        calc ((n : ℝ) ^ (13 : ℕ)) ^ (20 : ℕ)
            = ((n : ℝ) ^ (20 : ℕ)) ^ (13 : ℕ) := by ring
          _ < ((2 : ℝ) ^ (T0 n)) ^ (13 : ℕ) := pow_lt_pow_left₀ hT0_pow_gt (by positivity) (by decide)
          _ = (2 : ℝ) ^ (13 * T0 n) := by rw [← pow_mul, mul_comm]
          _ < (2 : ℝ) ^ ((65 * T0 n / 100 + 2) * 20) := pow_lt_pow_right₀ (by norm_num) hexp
          _ = ((2 : ℝ) ^ (65 * T0 n / 100 + 2)) ^ (20 : ℕ) := by rw [pow_mul]
      exact lt_of_pow_lt_pow_left₀ 20 (by positivity) hlt
    by_contra hgt
    push Not at hgt
    have hge_sh : 2 ^ (65 * T0 n / 100 + 2) ≤ x ^ 20 := by
      have h1 := ((microShell_eq_iff hx).mp rfl).1
      exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h1
    have hge_shR : (2 : ℝ) ^ (65 * T0 n / 100 + 2) ≤ (x : ℝ) ^ (20 : ℕ) := by exact_mod_cast hge_sh
    linarith
  · -- Part 5: `6 * T0 n / 100 < microShell x → Z < x`
    intro x hxsh
    have hx_pos : 1 ≤ x := by
      by_contra h0
      have hx0 : x = 0 := by omega
      subst hx0
      simp [microShell, Erdos390Stage4Base.logShell] at hxsh
    by_contra hle
    push Not at hle
    exact absurd (hZ_upper x hx_pos hle) (not_le.mpr hxsh)

end Erdos390Stage4Stride
