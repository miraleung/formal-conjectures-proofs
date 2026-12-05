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

public import Erdos1063.Defs
public import Erdos1063.Ws49Defs

/-!
# Analytic and Asymptotic Bounds for Erdős Problem 1063

Establishes parameter validity, the subexponential upper bound on `witnessBound`, and the
asymptotic domination `answerExpr =o[atTop] fun k => k * lcm(1, ..., k - 1)`.
-/

@[expose] public section

namespace Erdos1063

private theorem four_mul_pow_four_le_two_pow {n : ℕ} (hn : 20 ≤ n) :
    4 * n ^ 4 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
      have hm2 : 20 * m ≤ m ^ 2 := by nlinarith
      have hm3 : 20 * m ^ 2 ≤ m ^ 3 := by nlinarith
      have hm4 : 20 * m ^ 3 ≤ m ^ 4 := by nlinarith
      nlinarith
    calc
      4 * (m + 1) ^ 4 ≤ 4 * (2 * m ^ 4) := Nat.mul_le_mul_left 4 hstep
      _ = 2 * (4 * m ^ 4) := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

private theorem params_valid_of_ge {k : ℕ} (hk : 2 ^ 20 ≤ k) :
    2 ≤ k ∧ 1 ≤ k / (Nat.log 2 k) ^ 3 ∧ k / (Nat.log 2 k) ^ 3 + 1 ≤ k - 1 ∧
      k < (k / Nat.log 2 k + 1) ^ 2 := by
  set L := Nat.log 2 k
  have hL : 20 ≤ L := Nat.le_log_of_pow_le (by norm_num) hk
  have hpow : 2 ^ L ≤ k := Nat.pow_log_le_self 2 (by omega)
  have h4L4 : 4 * L ^ 4 ≤ k := (four_mul_pow_four_le_two_pow hL).trans hpow
  have hL3pos : 0 < L ^ 3 := by positivity
  have h4L3 : 4 * L ^ 3 ≤ k := by nlinarith
  have hΔ_ge : 4 ≤ k / L ^ 3 :=
    (Nat.le_div_iff_mul_le hL3pos).2 h4L3
  have h4_le_L3 : 4 ≤ L ^ 3 := by
    calc
      4 ≤ 20 ^ 3 := by norm_num
      _ ≤ L ^ 3 := Nat.pow_le_pow_left hL 3
  have hΔ_le : k / L ^ 3 ≤ k / 4 :=
    Nat.div_le_div_left h4_le_L3 (by norm_num)
  have hk_lt_mul : k < (k / L + 1) * L := by
    have hmod : k % L < L := Nat.mod_lt k (by omega)
    have hdiv : L * (k / L) + k % L = k := Nat.div_add_mod k L
    nlinarith
  have hsq : k < (k / L + 1) ^ 2 := by
    have hk2 : k * k < ((k / L + 1) * L) * ((k / L + 1) * L) :=
      Nat.mul_lt_mul'' hk_lt_mul hk_lt_mul
    have hL2 : L ^ 2 ≤ k := by nlinarith
    have hmul : (k / L + 1) ^ 2 * L ^ 2 ≤ (k / L + 1) ^ 2 * k :=
      Nat.mul_le_mul_left _ hL2
    have hk_lt : k * k < (k / L + 1) ^ 2 * k := by
      calc
        k * k < ((k / L + 1) * L) * ((k / L + 1) * L) := hk2
        _ = (k / L + 1) ^ 2 * L ^ 2 := by ring
        _ ≤ (k / L + 1) ^ 2 * k := hmul
    exact Nat.lt_of_mul_lt_mul_right hk_lt
  refine ⟨by omega, by omega, by omega, hsq⟩

/-- For all sufficiently large `k`, the choice `y = k / Nat.log 2 k` and `Δ = k / (Nat.log 2 k) ^ 3`
satisfies the side conditions needed by the prime-partition witness construction. -/
theorem eventually_params_valid :
    ∀ᶠ k in Filter.atTop,
      2 ≤ k ∧ 1 ≤ k / (Nat.log 2 k) ^ 3 ∧ k / (Nat.log 2 k) ^ 3 + 1 ≤ k - 1 ∧
      k < (k / Nat.log 2 k + 1) ^ 2 := by
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 20)] with k hk
  exact params_valid_of_ge hk

private theorem k_le_div_sq {k : ℕ} (hk : 2 ^ 20 ≤ k) :
    k ≤ (k / Nat.log 2 k) ^ 2 := by
  set L := Nat.log 2 k
  have hL : 20 ≤ L := Nat.le_log_of_pow_le (by norm_num) hk
  have hpow : 2 ^ L ≤ k := Nat.pow_log_le_self 2 (by omega)
  have h4L4 : 4 * L ^ 4 ≤ k := (four_mul_pow_four_le_two_pow hL).trans hpow
  have hmod : k % L < L := Nat.mod_lt k (by omega)
  have hdiv : L * (k / L) + k % L = k := Nat.div_add_mod k L
  have hL_le_L4 : L ≤ L ^ 4 := Nat.le_self_pow (by norm_num) L
  have h2L : 2 * L ≤ k := by omega
  have hk_le : k ≤ 2 * (L * (k / L)) := by nlinarith
  have hsq : k * k ≤ (2 * (L * (k / L))) * (2 * (L * (k / L))) :=
    Nat.mul_le_mul hk_le hk_le
  have h4L2 : 4 * L ^ 2 ≤ k := by nlinarith
  have hcomb : 4 * L ^ 2 * k ≤ 4 * L ^ 2 * (k / L) ^ 2 := by
    calc
      4 * L ^ 2 * k ≤ k * k := Nat.mul_le_mul_right k h4L2
      _ ≤ (2 * (L * (k / L))) * (2 * (L * (k / L))) := hsq
      _ = 4 * L ^ 2 * (k / L) ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_left hcomb (by positivity)

private theorem log_k_bounds {k : ℕ} (hk : 2 ^ 20 ≤ k) :
    ((Nat.log 2 k : ℝ) ≤ 2 * Real.log (k : ℝ)) ∧
    (Real.log (k : ℝ) ≤ (Nat.log 2 k : ℝ)) ∧
    (1 ≤ Real.log (k : ℝ)) ∧
    ((1 / 2) * Real.log (k : ℝ) ≤ Real.log ((k / Nat.log 2 k : ℕ) : ℝ)) := by
  set L := Nat.log 2 k
  set y := k / L
  have hL : 20 ≤ L := Nat.le_log_of_pow_le (by norm_num) hk
  have hL_real : (20 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hpow_le : ((2 : ℝ) ^ L) ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hpow_lt : (k : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k).le
  have hL_log2_le : (L : ℝ) * Real.log 2 ≤ Real.log (k : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ L) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by positivity) hpow_le
    simpa [Real.log_pow] using h1
  have hlog_le_L1 : Real.log (k : ℝ) ≤ ((L : ℝ) + 1) * Real.log 2 := by
    have h1 : Real.log (k : ℝ) ≤ Real.log ((2 : ℝ) ^ (L + 1)) :=
      Real.log_le_log (by positivity) hpow_lt
    simpa [Real.log_pow, Nat.cast_add, Nat.cast_one] using h1
  have hL_le : (L : ℝ) ≤ 2 * Real.log (k : ℝ) := by nlinarith
  have hlog_le_L : Real.log (k : ℝ) ≤ (L : ℝ) := by nlinarith
  have hlog_ge_one : 1 ≤ Real.log (k : ℝ) := by nlinarith
  have hy_pos : (0 : ℝ) < (y : ℝ) := by
    have hky : k ≤ y ^ 2 := k_le_div_sq hk
    have hy0 : 0 < y := by nlinarith
    exact_mod_cast hy0
  have hlog_y : (1 / 2) * Real.log (k : ℝ) ≤ Real.log (y : ℝ) := by
    have hky_real : (k : ℝ) ≤ (y : ℝ) ^ 2 := by exact_mod_cast k_le_div_sq hk
    have h1 : Real.log (k : ℝ) ≤ Real.log ((y : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) hky_real
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith
  exact ⟨hL_le, hlog_le_L, hlog_ge_one, hlog_y⟩

private theorem sum_log_primes_le_theta {S : Finset ℕ} {n : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ n) :
    ∑ p ∈ S, Real.log (p : ℝ) ≤ Real.log 4 * (n : ℝ) := by
  have hsub : S ⊆ (Finset.Icc 0 ⌊(n : ℝ)⌋₊).filter Nat.Prime := by
    intro p hp
    rcases hS p hp with ⟨hprime, hpn⟩
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.floor_natCast]
    exact ⟨⟨Nat.zero_le p, hpn⟩, hprime⟩
  have hnonneg : ∀ p ∈ (Finset.Icc 0 ⌊(n : ℝ)⌋₊).filter Nat.Prime,
      p ∉ S → 0 ≤ Real.log (p : ℝ) := by
    intro p hp _
    simp only [Finset.mem_filter] at hp
    exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
  calc
    ∑ p ∈ S, Real.log (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 0 ⌊(n : ℝ)⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ = Chebyshev.theta (n : ℝ) := (Chebyshev.theta_eq_sum_Icc (n : ℝ)).symm
    _ ≤ Real.log 4 * (n : ℝ) := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)

private theorem log_pigeonholeBound_le {k : ℕ} (hk : 2 ^ 20 ≤ k) :
    Real.log (pigeonholeBound k (k / Nat.log 2 k) (k / (Nat.log 2 k) ^ 3) : ℝ) ≤
      9 * (k : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) +
        3 * Real.log 24 * (k : ℝ) / Real.log (k : ℝ) := by
  set L := Nat.log 2 k
  set y := k / L
  set Δ := k / L ^ 3
  have hL : 20 ≤ L := Nat.le_log_of_pow_le (by norm_num) hk
  have hpow : 2 ^ L ≤ k := Nat.pow_log_le_self 2 (by omega)
  have h4L4 : 4 * L ^ 4 ≤ k := (four_mul_pow_four_le_two_pow hL).trans hpow
  have hL3pos : 0 < L ^ 3 := by positivity
  have hΔ_ge : 1 ≤ Δ := by
    have h4L3 : 4 * L ^ 3 ≤ k := by nlinarith
    have : 4 ≤ Δ := (Nat.le_div_iff_mul_le hL3pos).2 h4L3
    omega
  rcases log_k_bounds hk with ⟨hL_le, _, hlog_ge_one, hlog_y⟩
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hk_div_Δ : k / Δ + 1 ≤ 3 * L ^ 3 := by
    have hmod : k % L ^ 3 < L ^ 3 := Nat.mod_lt k hL3pos
    have hdiv : L ^ 3 * Δ + k % L ^ 3 = k := Nat.div_add_mod k (L ^ 3)
    have hkle : k ≤ Δ * (2 * L ^ 3) := by nlinarith
    have hq : k / Δ ≤ 2 * L ^ 3 := Nat.div_le_of_le_mul hkle
    have hL3ge : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L (by omega)
    omega
  have hlog_prod :
      Real.log (pigeonholeBound k y Δ : ℝ) =
        ∑ p ∈ goodPrimes k y Δ, Real.log ((p / Δ + 1 : ℕ) : ℝ) := by
    unfold pigeonholeBound
    rw [Nat.cast_prod, Real.log_prod]
    intro p _
    exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have hterm : ∀ p ∈ goodPrimes k y Δ,
      Real.log ((p / Δ + 1 : ℕ) : ℝ) ≤ 3 * Real.log (Real.log (k : ℝ)) + Real.log 24 := by
    intro p hp
    have hp_le_k : p ≤ k := by
      simp only [goodPrimes, Finset.mem_filter, Finset.mem_Icc] at hp
      omega
    have hstep1 : p / Δ + 1 ≤ 3 * L ^ 3 :=
      (Nat.add_le_add_right (Nat.div_le_div_right hp_le_k) 1).trans hk_div_Δ
    have hstep2 : ((p / Δ + 1 : ℕ) : ℝ) ≤ 24 * (Real.log (k : ℝ)) ^ 3 := by
      have h1 : ((p / Δ + 1 : ℕ) : ℝ) ≤ 3 * (L : ℝ) ^ 3 := by exact_mod_cast hstep1
      have h2 : (L : ℝ) ^ 3 ≤ (2 * Real.log (k : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le 3
      linarith [show (2 * Real.log (k : ℝ)) ^ 3 = 8 * (Real.log (k : ℝ)) ^ 3 by ring]
    have hpos_lhs : (0 : ℝ) < ((p / Δ + 1 : ℕ) : ℝ) := by positivity
    calc
      Real.log ((p / Δ + 1 : ℕ) : ℝ)
          ≤ Real.log (24 * (Real.log (k : ℝ)) ^ 3) := Real.log_le_log hpos_lhs hstep2
      _ = Real.log 24 + Real.log ((Real.log (k : ℝ)) ^ 3) :=
          Real.log_mul (by norm_num) (by positivity)
      _ = Real.log 24 + 3 * Real.log (Real.log (k : ℝ)) := by
          rw [Real.log_pow]
          norm_num
      _ = 3 * Real.log (Real.log (k : ℝ)) + Real.log 24 := by ring
  have hsum_le :
      Real.log (pigeonholeBound k y Δ : ℝ) ≤
        ((goodPrimes k y Δ).card : ℝ) * (3 * Real.log (Real.log (k : ℝ)) + Real.log 24) := by
    rw [hlog_prod]
    calc
      ∑ p ∈ goodPrimes k y Δ, Real.log ((p / Δ + 1 : ℕ) : ℝ)
          ≤ ∑ _p ∈ goodPrimes k y Δ, (3 * Real.log (Real.log (k : ℝ)) + Real.log 24) :=
            Finset.sum_le_sum hterm
      _ = ((goodPrimes k y Δ).card : ℝ) * (3 * Real.log (Real.log (k : ℝ)) + Real.log 24) := by
            simp; ring
  have hcard_le : ((goodPrimes k y Δ).card : ℝ) ≤ 3 * (k : ℝ) / Real.log (k : ℝ) := by
    have hy_pos : (0 : ℝ) < (y : ℝ) := by
      have hky : k ≤ y ^ 2 := k_le_div_sq hk
      have hy0 : 0 < y := by nlinarith
      exact_mod_cast hy0
    have hcard_log :
        ((goodPrimes k y Δ).card : ℝ) * Real.log (y : ℝ) ≤
          ∑ p ∈ goodPrimes k y Δ, Real.log (p : ℝ) := by
      calc
        ((goodPrimes k y Δ).card : ℝ) * Real.log (y : ℝ)
            = ∑ _p ∈ goodPrimes k y Δ, Real.log (y : ℝ) := by simp
        _ ≤ ∑ p ∈ goodPrimes k y Δ, Real.log (p : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            simp only [goodPrimes, Finset.mem_filter, Finset.mem_Icc] at hp
            exact Real.log_le_log hy_pos (by exact_mod_cast (by omega : y ≤ p))
    have htheta : ∑ p ∈ goodPrimes k y Δ, Real.log (p : ℝ) ≤ Real.log 4 * (k : ℝ) := by
      apply sum_log_primes_le_theta
      intro p hp
      simp only [goodPrimes, Finset.mem_filter, Finset.mem_Icc] at hp
      exact ⟨hp.2.1, by omega⟩
    have hlog4 : Real.log 4 ≤ 3 / 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    have hmul : ((goodPrimes k y Δ).card : ℝ) * Real.log (k : ℝ) ≤ 3 * (k : ℝ) := by
      have h1 : ((goodPrimes k y Δ).card : ℝ) * ((1 / 2) * Real.log (k : ℝ)) ≤
          ((goodPrimes k y Δ).card : ℝ) * Real.log (y : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_y (Nat.cast_nonneg _)
      have h2 : Real.log 4 * (k : ℝ) ≤ (3 / 2) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg k)
      linarith
    exact (le_div_iff₀ hlog_pos).2 hmul
  have hfac_nonneg : 0 ≤ 3 * Real.log (Real.log (k : ℝ)) + Real.log 24 := by
    have h1 : 0 ≤ Real.log (Real.log (k : ℝ)) := Real.log_nonneg hlog_ge_one
    have h2 : 0 ≤ Real.log 24 := Real.log_nonneg (by norm_num)
    linarith
  calc
    Real.log (pigeonholeBound k y Δ : ℝ)
        ≤ ((goodPrimes k y Δ).card : ℝ) * (3 * Real.log (Real.log (k : ℝ)) + Real.log 24) :=
          hsum_le
    _ ≤ (3 * (k : ℝ) / Real.log (k : ℝ)) * (3 * Real.log (Real.log (k : ℝ)) + Real.log 24) :=
          mul_le_mul_of_nonneg_right hcard_le hfac_nonneg
    _ = 9 * (k : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) +
          3 * Real.log 24 * (k : ℝ) / Real.log (k : ℝ) := by ring

private theorem log_two_mul_k_choose_le {k : ℕ} (hk : 2 ^ 20 ≤ k) :
    Real.log ((2 * k * (k - 1).choose (k / (Nat.log 2 k) ^ 3) : ℕ) : ℝ) ≤
      2 * (k : ℝ) / Real.log (k : ℝ) := by
  set L := Nat.log 2 k
  set Δ := k / L ^ 3
  have hL : 20 ≤ L := Nat.le_log_of_pow_le (by norm_num) hk
  have hpow : 2 ^ L ≤ k := Nat.pow_log_le_self 2 (by omega)
  have h4L4 : 4 * L ^ 4 ≤ k := (four_mul_pow_four_le_two_pow hL).trans hpow
  rcases log_k_bounds hk with ⟨_, hlog_le_L, hlog_ge_one, _⟩
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hΔ_le_k1 : Δ ≤ k - 1 := by
    have h := (params_valid_of_ge hk).2.2.1
    change Δ + 1 ≤ k - 1 at h
    omega
  have hchoose_pos : 0 < (k - 1).choose Δ := Nat.choose_pos hΔ_le_k1
  have hlhs_pos : (0 : ℝ) < ((2 * k * (k - 1).choose Δ : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) hchoose_pos
  have hchoose_le : (k - 1).choose Δ ≤ k ^ Δ :=
    (Nat.choose_le_pow (k - 1) Δ).trans (Nat.pow_le_pow_left (Nat.sub_le k 1) Δ)
  have hprod_le : 2 * k * (k - 1).choose Δ ≤ k ^ (Δ + 2) := by
    calc
      2 * k * (k - 1).choose Δ ≤ k * k * k ^ Δ := by
        have h2k : 2 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
        exact Nat.mul_le_mul h2k hchoose_le
      _ = k ^ (Δ + 2) := by ring
  have hlog_le :
      Real.log ((2 * k * (k - 1).choose Δ : ℕ) : ℝ) ≤ ((Δ : ℝ) + 2) * Real.log (k : ℝ) := by
    have h1 : Real.log ((2 * k * (k - 1).choose Δ : ℕ) : ℝ) ≤ Real.log ((k : ℝ) ^ (Δ + 2)) :=
      Real.log_le_log hlhs_pos (by exact_mod_cast hprod_le)
    simpa [Real.log_pow, Nat.cast_add] using h1
  have hΔL3 : (Δ : ℝ) * (L : ℝ) ^ 3 ≤ (k : ℝ) := by
    have hnat : Δ * L ^ 3 ≤ k := Nat.div_mul_le_self k (L ^ 3)
    exact_mod_cast hnat
  have hL_ge_one : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hsq_le : ((Δ : ℝ) + 2) * (Real.log (k : ℝ)) ^ 2 ≤ 2 * (k : ℝ) := by
    have hlog2_le_L2 : (Real.log (k : ℝ)) ^ 2 ≤ (L : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le_L 2
    have hL2_le_L3 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 := by nlinarith
    have h2L2_le_k : 2 * (L : ℝ) ^ 2 ≤ (k : ℝ) := by
      have : 2 * L ^ 2 ≤ k := by nlinarith
      exact_mod_cast this
    have hΔ_part : (Δ : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (k : ℝ) := by
      calc
        (Δ : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (Δ : ℝ) * (L : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog2_le_L2 (Nat.cast_nonneg Δ)
        _ ≤ (Δ : ℝ) * (L : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hL2_le_L3 (Nat.cast_nonneg Δ)
        _ ≤ (k : ℝ) := hΔL3
    have h2_part : 2 * (Real.log (k : ℝ)) ^ 2 ≤ (k : ℝ) := by nlinarith
    linarith
  calc
    Real.log ((2 * k * (k - 1).choose Δ : ℕ) : ℝ)
        ≤ ((Δ : ℝ) + 2) * Real.log (k : ℝ) := hlog_le
    _ ≤ 2 * (k : ℝ) / Real.log (k : ℝ) := by
        rw [le_div_iff₀ hlog_pos]
        nlinarith

private theorem log_badModulus_le {k : ℕ} (hk : 2 ^ 20 ≤ k) :
    Real.log (badModulus k (k / Nat.log 2 k) (k / (Nat.log 2 k) ^ 3) : ℝ) ≤
      6 * (k : ℝ) / Real.log (k : ℝ) := by
  set L := Nat.log 2 k
  set y := k / L
  set Δ := k / L ^ 3
  have hL : 20 ≤ L := Nat.le_log_of_pow_le (by norm_num) hk
  have hpow : 2 ^ L ≤ k := Nat.pow_log_le_self 2 (by omega)
  have h4L4 : 4 * L ^ 4 ≤ k := (four_mul_pow_four_le_two_pow hL).trans hpow
  rcases log_k_bounds hk with ⟨_, hlog_le_L, hlog_ge_one, _⟩
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hlog_prod :
      Real.log (badModulus k y Δ : ℝ) =
        ∑ p ∈ badPrimes k y Δ, Real.log ((p ^ Nat.log p (k - 1) : ℕ) : ℝ) := by
    unfold badModulus
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    simp only [badPrimes, Finset.mem_filter] at hp
    exact Nat.cast_ne_zero.2 (pow_ne_zero _ hp.2.1.ne_zero)
  set f : ℕ → ℝ := fun p => Real.log ((p ^ Nat.log p (k - 1) : ℕ) : ℝ)
  set B₁ := (badPrimes k y Δ).filter (· ≤ Nat.sqrt k)
  set B₂ := (badPrimes k y Δ).filter (fun p => Nat.sqrt k < p ∧ p ≤ y)
  set B₃ := (badPrimes k y Δ).filter (y < ·)
  have hf_nonneg : ∀ p ∈ badPrimes k y Δ, 0 ≤ f p := by
    intro p hp
    simp only [badPrimes, Finset.mem_filter] at hp
    have h1 : 1 ≤ p ^ Nat.log p (k - 1) := Nat.one_le_pow _ _ hp.2.1.pos
    exact Real.log_nonneg (by exact_mod_cast h1)
  have hf_le_log_k : ∀ p ∈ badPrimes k y Δ, f p ≤ Real.log (k : ℝ) := by
    intro p hp
    simp only [badPrimes, Finset.mem_filter] at hp
    have hpos : 0 < p ^ Nat.log p (k - 1) := pow_pos hp.2.1.pos _
    have hle : p ^ Nat.log p (k - 1) ≤ k :=
      (Nat.pow_log_le_self p (by omega : k - 1 ≠ 0)).trans (Nat.sub_le k 1)
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
  have hsplit : ∑ p ∈ badPrimes k y Δ, f p ≤
      (∑ p ∈ B₁, f p) + (∑ p ∈ B₂, f p) + (∑ p ∈ B₃, f p) := by
    have hsub : badPrimes k y Δ ⊆ B₁ ∪ (B₂ ∪ B₃) := by
      intro p hp
      simp only [B₁, B₂, B₃, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : p ≤ Nat.sqrt k
      · exact Or.inl ⟨hp, h1⟩
      · by_cases h2 : p ≤ y
        · exact Or.inr (Or.inl ⟨hp, by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨hp, by omega⟩)
    have hnonneg_union : ∀ p ∈ B₁ ∪ (B₂ ∪ B₃), 0 ≤ f p := by
      intro p hp
      simp only [B₁, B₂, B₃, Finset.mem_union, Finset.mem_filter] at hp
      rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact hf_nonneg p h
    have hdisj23 : Disjoint B₂ B₃ := by
      rw [Finset.disjoint_left]
      intro p hp2 hp3
      simp only [B₂, B₃, Finset.mem_filter] at hp2 hp3
      omega
    have hdisj1 : Disjoint B₁ (B₂ ∪ B₃) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp23
      simp only [B₁, B₂, B₃, Finset.mem_union, Finset.mem_filter] at hp1 hp23
      rcases hp23 with ⟨_, h2, _⟩ | ⟨_, h3⟩
      · omega
      · have hsq_le : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
        have hky : k ≤ y ^ 2 := k_le_div_sq hk
        have hsq_le_y : Nat.sqrt k ≤ y := by nlinarith
        omega
    calc
      ∑ p ∈ badPrimes k y Δ, f p
          ≤ ∑ p ∈ B₁ ∪ (B₂ ∪ B₃), f p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnonneg_union p hp
      _ = (∑ p ∈ B₁, f p) + ∑ p ∈ B₂ ∪ B₃, f p := Finset.sum_union hdisj1
      _ = (∑ p ∈ B₁, f p) + ((∑ p ∈ B₂, f p) + ∑ p ∈ B₃, f p) := by
            rw [Finset.sum_union hdisj23]
      _ = (∑ p ∈ B₁, f p) + (∑ p ∈ B₂, f p) + (∑ p ∈ B₃, f p) := by ring
  have hB₁ : ∑ p ∈ B₁, f p ≤ (k : ℝ) / Real.log (k : ℝ) := by
    have hcard : B₁.card ≤ Nat.sqrt k + 1 := by
      have hsub : B₁ ⊆ Finset.Icc 0 (Nat.sqrt k) := by
        intro p hp
        simp only [B₁, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨Nat.zero_le p, hp.2⟩
      calc
        B₁.card ≤ (Finset.Icc 0 (Nat.sqrt k)).card := Finset.card_le_card hsub
        _ = Nat.sqrt k + 1 := by simp
    have hsum1 : ∑ p ∈ B₁, f p ≤ ((Nat.sqrt k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) := by
      calc
        ∑ p ∈ B₁, f p ≤ ∑ _p ∈ B₁, Real.log (k : ℝ) :=
          Finset.sum_le_sum fun p hp => hf_le_log_k p (Finset.mem_of_mem_filter p hp)
        _ = (B₁.card : ℝ) * Real.log (k : ℝ) := by simp
        _ ≤ ((Nat.sqrt k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog_pos.le
    have hnat_bound : (Nat.sqrt k + 1) * L ^ 2 ≤ k := by
      have hsq_pos : 1 ≤ Nat.sqrt k := Nat.le_sqrt.2 (by omega)
      have hsq_le : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
      have h2sq : (Nat.sqrt k + 1) ^ 2 ≤ 4 * k := by nlinarith
      have hprod_sq : ((Nat.sqrt k + 1) * L ^ 2) ^ 2 ≤ k ^ 2 := by
        calc
          ((Nat.sqrt k + 1) * L ^ 2) ^ 2 = (Nat.sqrt k + 1) ^ 2 * L ^ 4 := by ring
          _ ≤ (4 * k) * L ^ 4 := Nat.mul_le_mul_right _ h2sq
          _ = k * (4 * L ^ 4) := by ring
          _ ≤ k * k := Nat.mul_le_mul_left k h4L4
          _ = k ^ 2 := by ring
      nlinarith
    have hreal_bound : ((Nat.sqrt k + 1 : ℕ) : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ (k : ℝ) := by
      have h1 : (Real.log (k : ℝ)) ^ 2 ≤ (L : ℝ) ^ 2 :=
        pow_le_pow_left₀ hlog_pos.le hlog_le_L 2
      have h2 : ((Nat.sqrt k + 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 ≤ (k : ℝ) := by
        exact_mod_cast hnat_bound
      calc
        ((Nat.sqrt k + 1 : ℕ) : ℝ) * (Real.log (k : ℝ)) ^ 2
            ≤ ((Nat.sqrt k + 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ (k : ℝ) := h2
    calc
      ∑ p ∈ B₁, f p ≤ ((Nat.sqrt k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) := hsum1
      _ ≤ (k : ℝ) / Real.log (k : ℝ) := by
          rw [le_div_iff₀ hlog_pos]
          nlinarith
  have hB₂ : ∑ p ∈ B₂, f p ≤ 2 * (k : ℝ) / Real.log (k : ℝ) := by
    have hle_log_p : ∀ p ∈ B₂, f p ≤ Real.log (p : ℝ) := by
      intro p hp
      simp only [B₂, badPrimes, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_prime : p.Prime := hp.1.2.1
      have hlt_sq : k < p ^ 2 := by
        have := Nat.sqrt_lt'.1 hp.2.1
        simpa [pow_two] using this
      have hlog_lt : Nat.log p (k - 1) < 2 :=
        Nat.log_lt_of_lt_pow (by omega : k - 1 ≠ 0) (by omega : k - 1 < p ^ 2)
      have hpow_le_p : p ^ Nat.log p (k - 1) ≤ p := by
        calc
          p ^ Nat.log p (k - 1) ≤ p ^ 1 := Nat.pow_le_pow_right hp_prime.pos (by omega)
          _ = p := pow_one p
      exact Real.log_le_log (by exact_mod_cast pow_pos hp_prime.pos _)
        (by exact_mod_cast hpow_le_p)
    have htheta_y : ∑ p ∈ B₂, Real.log (p : ℝ) ≤ Real.log 4 * (y : ℝ) := by
      apply sum_log_primes_le_theta
      intro p hp
      simp only [B₂, badPrimes, Finset.mem_filter] at hp
      exact ⟨hp.1.2.1, hp.2.2⟩
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    have hyL : (y : ℝ) * (L : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self k L
    have hy_le : (y : ℝ) ≤ (k : ℝ) / Real.log (k : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      have h1 : (y : ℝ) * Real.log (k : ℝ) ≤ (y : ℝ) * (L : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le_L (Nat.cast_nonneg y)
      linarith
    calc
      ∑ p ∈ B₂, f p ≤ ∑ p ∈ B₂, Real.log (p : ℝ) := Finset.sum_le_sum hle_log_p
      _ ≤ Real.log 4 * (y : ℝ) := htheta_y
      _ ≤ 2 * (y : ℝ) := mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg y)
      _ ≤ 2 * ((k : ℝ) / Real.log (k : ℝ)) := mul_le_mul_of_nonneg_left hy_le (by norm_num)
      _ = 2 * (k : ℝ) / Real.log (k : ℝ) := by ring
  have hB₃ : ∑ p ∈ B₃, f p ≤ 3 * (k : ℝ) / Real.log (k : ℝ) := by
    have hcard : B₃.card ≤ L * (2 * Δ + 1) := by
      let g : ℕ → ℕ × ℕ := fun p => (k / p, (k / p) * p)
      have hinj : Set.InjOn g (B₃ : Set ℕ) := by
        intro p₁ hp₁ p₂ hp₂ hEq
        simp only [Finset.mem_coe, B₃, badPrimes, Finset.mem_filter, Finset.mem_Icc] at hp₁ hp₂
        have hq_eq : k / p₁ = k / p₂ := congrArg Prod.fst hEq
        have hm_eq : (k / p₁) * p₁ = (k / p₂) * p₂ := congrArg Prod.snd hEq
        have hq_pos : 0 < k / p₁ := Nat.div_pos (by omega) hp₁.1.2.1.pos
        rw [← hq_eq] at hm_eq
        exact Nat.eq_of_mul_eq_mul_left hq_pos hm_eq
      have hmaps : Set.MapsTo g (B₃ : Set ℕ)
          (((Finset.Icc 1 L) ×ˢ (Finset.Icc (k - 2 * Δ) k) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro p hp
        simp only [Finset.mem_coe, B₃, badPrimes, Finset.mem_filter, Finset.mem_Icc] at hp
        have hp_prime : p.Prime := hp.1.2.1
        have hp_not_good : p ∉ goodPrimes k y Δ := hp.1.2.2
        have hmod_le : k % p ≤ 2 * Δ := by
          by_contra hgt
          push Not at hgt
          apply hp_not_good
          simp only [goodPrimes, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, hp.1.1.2⟩, hp_prime, hgt⟩
        have hq_ge : 1 ≤ k / p := Nat.div_pos (by omega) hp_prime.pos
        have hq_le : k / p ≤ L := by
          by_contra hgt
          have h1 : L + 1 ≤ k / p := by omega
          have h2 : y + 1 ≤ p := by omega
          have hmul1 : (L + 1) * (y + 1) ≤ (k / p) * p := Nat.mul_le_mul h1 h2
          have hmul2 : (k / p) * p ≤ k := Nat.div_mul_le_self k p
          have hmodL : k % L < L := Nat.mod_lt k (by omega)
          have hdivL : L * y + k % L = k := Nat.div_add_mod k L
          nlinarith
        have hdivp : p * (k / p) + k % p = k := Nat.div_add_mod k p
        have hprod_ge : k - 2 * Δ ≤ (k / p) * p := by
          have : (k / p) * p + k % p = k := by linarith
          omega
        have hprod_le : (k / p) * p ≤ k := Nat.div_mul_le_self k p
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hq_ge, hq_le⟩, ⟨hprod_ge, hprod_le⟩⟩
      have hcard_le : B₃.card ≤ ((Finset.Icc 1 L) ×ˢ (Finset.Icc (k - 2 * Δ) k)).card :=
        Finset.card_le_card_of_injOn g hmaps hinj
      have h2Δ_le_k : 2 * Δ ≤ k := by
        have h4_le_L3 : 4 ≤ L ^ 3 := by
          calc
            4 ≤ 20 ^ 3 := by norm_num
            _ ≤ L ^ 3 := Nat.pow_le_pow_left hL 3
        have hΔ_le : Δ ≤ k / 4 := Nat.div_le_div_left h4_le_L3 (by norm_num)
        omega
      calc
        B₃.card ≤ ((Finset.Icc 1 L) ×ˢ (Finset.Icc (k - 2 * Δ) k)).card := hcard_le
        _ = (Finset.Icc 1 L).card * (Finset.Icc (k - 2 * Δ) k).card := Finset.card_product _ _
        _ = L * (k + 1 - (k - 2 * Δ)) := by simp
        _ = L * (2 * Δ + 1) := by congr 1; omega
    have hsum3 : ∑ p ∈ B₃, f p ≤ (L : ℝ) * (2 * (Δ : ℝ) + 1) * Real.log (k : ℝ) := by
      calc
        ∑ p ∈ B₃, f p ≤ ∑ _p ∈ B₃, Real.log (k : ℝ) :=
          Finset.sum_le_sum fun p hp => hf_le_log_k p (Finset.mem_of_mem_filter p hp)
        _ = (B₃.card : ℝ) * Real.log (k : ℝ) := by simp
        _ ≤ ((L * (2 * Δ + 1) : ℕ) : ℝ) * Real.log (k : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog_pos.le
        _ = (L : ℝ) * (2 * (Δ : ℝ) + 1) * Real.log (k : ℝ) := by push_cast; ring
    have hΔL3 : (Δ : ℝ) * (L : ℝ) ^ 3 ≤ (k : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self k (L ^ 3)
    have hL3_le_k : (L : ℝ) ^ 3 ≤ (k : ℝ) := by
      have : L ^ 3 ≤ k := by nlinarith
      exact_mod_cast this
    have hlog2_le_L2 : (Real.log (k : ℝ)) ^ 2 ≤ (L : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le_L 2
    have hprod_le : (L : ℝ) * (2 * (Δ : ℝ) + 1) * (Real.log (k : ℝ)) ^ 2 ≤ 3 * (k : ℝ) := by
      calc
        (L : ℝ) * (2 * (Δ : ℝ) + 1) * (Real.log (k : ℝ)) ^ 2
            ≤ (L : ℝ) * (2 * (Δ : ℝ) + 1) * (L : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hlog2_le_L2 (by positivity)
        _ = 2 * ((Δ : ℝ) * (L : ℝ) ^ 3) + (L : ℝ) ^ 3 := by ring
        _ ≤ 2 * (k : ℝ) + (k : ℝ) := by linarith
        _ = 3 * (k : ℝ) := by ring
    calc
      ∑ p ∈ B₃, f p ≤ (L : ℝ) * (2 * (Δ : ℝ) + 1) * Real.log (k : ℝ) := hsum3
      _ ≤ 3 * (k : ℝ) / Real.log (k : ℝ) := by
          rw [le_div_iff₀ hlog_pos]
          nlinarith
  rw [hlog_prod]
  have hsum_eq : (k : ℝ) / Real.log (k : ℝ) + 2 * (k : ℝ) / Real.log (k : ℝ) +
      3 * (k : ℝ) / Real.log (k : ℝ) = 6 * (k : ℝ) / Real.log (k : ℝ) := by ring
  have hsplit' : ∑ p ∈ badPrimes k y Δ, Real.log ((p ^ Nat.log p (k - 1) : ℕ) : ℝ) ≤
      (∑ p ∈ B₁, f p) + (∑ p ∈ B₂, f p) + (∑ p ∈ B₃, f p) := hsplit
  linarith

/-- For all sufficiently large `k`, the explicit witness upper bound is bounded above by
`answerExpr k`. -/
theorem eventually_witnessBound_le_answer :
    ∀ᶠ k in Filter.atTop,
      (witnessBound k (k / Nat.log 2 k) (k / (Nat.log 2 k) ^ 3) : ℝ) ≤ answerExpr k := by
  have hloglog : Filter.Tendsto (fun k : ℕ => Real.log (Real.log (k : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev_loglog : ∀ᶠ (k : ℕ) in Filter.atTop,
      (3 * Real.log 24 + 8) / 3 ≤ Real.log (Real.log (k : ℝ)) :=
    hloglog.eventually_ge_atTop _
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 20), hev_loglog] with k hk hll
  set L := Nat.log 2 k
  set y := k / L
  set Δ := k / L ^ 3
  have hval := params_valid_of_ge hk
  have hΔ_valid : 1 ≤ Δ ∧ Δ + 1 ≤ k - 1 := ⟨hval.2.1, hval.2.2.1⟩
  have hbad_pos : 0 < badModulus k y Δ := by
    unfold badModulus
    apply Finset.prod_pos
    intro p hp
    simp only [badPrimes, Finset.mem_filter] at hp
    exact pow_pos hp.2.1.pos _
  have hchoose_pos : 0 < (k - 1).choose Δ := Nat.choose_pos (by omega)
  have hbase_ge_k : k ≤ baseModulus k y Δ := by
    unfold baseModulus
    have h1 : 1 ≤ (k - 1).choose Δ * badModulus k y Δ := Nat.mul_pos hchoose_pos hbad_pos
    calc
      k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * ((k - 1).choose Δ * badModulus k y Δ) := Nat.mul_le_mul_left k h1
      _ = k * (k - 1).choose Δ * badModulus k y Δ := by ring
  have hΔ_le_base : Δ ≤ baseModulus k y Δ := (by omega : Δ ≤ k).trans hbase_ge_k
  have hpig_pos : 0 < pigeonholeBound k y Δ := by
    unfold pigeonholeBound
    exact Finset.prod_pos fun _ _ => Nat.succ_pos _
  have hwit_pos : 0 < witnessBound k y Δ := by
    unfold witnessBound
    exact Nat.add_pos_left (Nat.mul_pos hpig_pos (by omega)) Δ
  have hwit_le :
      witnessBound k y Δ ≤
        pigeonholeBound k y Δ * (2 * k * (k - 1).choose Δ) * badModulus k y Δ := by
    unfold witnessBound
    have h1 : Δ ≤ pigeonholeBound k y Δ * baseModulus k y Δ :=
      hΔ_le_base.trans (Nat.le_mul_of_pos_left _ hpig_pos)
    calc
      pigeonholeBound k y Δ * baseModulus k y Δ + Δ
          ≤ pigeonholeBound k y Δ * baseModulus k y Δ +
              pigeonholeBound k y Δ * baseModulus k y Δ := Nat.add_le_add_left h1 _
      _ = pigeonholeBound k y Δ * (2 * k * (k - 1).choose Δ) * badModulus k y Δ := by
            unfold baseModulus; ring
  have hlog_wit_le :
      Real.log (witnessBound k y Δ : ℝ) ≤
        Real.log (pigeonholeBound k y Δ : ℝ) +
          Real.log ((2 * k * (k - 1).choose Δ : ℕ) : ℝ) +
          Real.log (badModulus k y Δ : ℝ) := by
    have h1 : Real.log (witnessBound k y Δ : ℝ) ≤
        Real.log (((pigeonholeBound k y Δ * (2 * k * (k - 1).choose Δ) *
          badModulus k y Δ : ℕ) : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hwit_pos) (by exact_mod_cast hwit_le)
    have hmid_ne : ((2 * k * (k - 1).choose Δ : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.mul_pos (by omega) hchoose_pos).ne'
    have hpig_ne : (pigeonholeBound k y Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpig_pos.ne'
    have hbad_ne : (badModulus k y Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hbad_pos.ne'
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_ne_zero hpig_ne hmid_ne) hbad_ne,
        Real.log_mul hpig_ne hmid_ne] at h1
    exact h1
  have hterm1 := log_pigeonholeBound_le hk
  have hterm2 := log_two_mul_k_choose_le hk
  have hterm3 := log_badModulus_le hk
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith [(log_k_bounds hk).2.2.1]
  have hconst_le :
      (3 * Real.log 24 + 8) * (k : ℝ) / Real.log (k : ℝ) ≤
        3 * (k : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) := by
    have h1 : 3 * Real.log 24 + 8 ≤ 3 * Real.log (Real.log (k : ℝ)) := by linarith
    have h2 : (3 * Real.log 24 + 8) * (k : ℝ) ≤
        3 * (k : ℝ) * Real.log (Real.log (k : ℝ)) := by
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    exact div_le_div_of_nonneg_right h2 hlog_pos.le
  have hlog_final :
      Real.log (witnessBound k y Δ : ℝ) ≤
        12 * (k : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) := by
    have hsum :
        Real.log (witnessBound k y Δ : ℝ) ≤
          9 * (k : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) +
            (3 * Real.log 24 + 8) * (k : ℝ) / Real.log (k : ℝ) := by
      have hcomb :
          (9 * (k : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) +
              3 * Real.log 24 * (k : ℝ) / Real.log (k : ℝ)) +
            2 * (k : ℝ) / Real.log (k : ℝ) +
            6 * (k : ℝ) / Real.log (k : ℝ) =
          9 * (k : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) +
            (3 * Real.log 24 + 8) * (k : ℝ) / Real.log (k : ℝ) := by ring
      linarith
    have h93 :
        9 * (k : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) +
          3 * (k : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) =
        12 * (k : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) := by ring
    linarith
  unfold answerExpr
  calc
    (witnessBound k y Δ : ℝ) = Real.exp (Real.log (witnessBound k y Δ : ℝ)) :=
      (Real.exp_log (by exact_mod_cast hwit_pos)).symm
    _ ≤ Real.exp (12 * (k : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) :=
      Real.exp_le_exp.2 hlog_final

/-- The subexponential upper bound `answerExpr k` is little-o of `k * lcm(1, ..., k - 1)`. -/
theorem answerExpr_isLittleO_cambie :
    answerExpr =o[Filter.atTop] fun k =>
      (k : ℝ) * (((Finset.Icc 1 (k - 1)).lcm id : ℕ) : ℝ) := by
  let g : ℕ → ℝ := fun k => (k : ℝ) * (((Finset.Icc 1 (k - 1)).lcm id : ℕ) : ℝ)
  have hg_pos : ∀ᶠ k in Filter.atTop, 0 < g k := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hlcm_pos : 0 < Nat.lcmUpto (k - 1) := Nat.lcmUpto_pos (k - 1)
    exact mul_pos (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hlcm_pos)
  rw [Asymptotics.isLittleO_iff_tendsto' (hg_pos.mono fun k hk => by intro h0; linarith)]
  have hlog_div : Filter.Tendsto
      (fun k : ℕ => Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    have h2 := h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def, Real.rpow_one] using h2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : ∀ᶠ (k : ℕ) in Filter.atTop,
      Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < Real.log 2 / 24 :=
    hlog_div.eventually (gt_mem_nhds (by positivity))
  let E : ℕ → ℝ := fun k =>
    12 * (k : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) -
      ((k - 1 : ℕ) : ℝ) * Real.log 2
  have hE_atBot : Filter.Tendsto E Filter.atTop Filter.atBot := by
    have hlin : Filter.Tendsto (fun k : ℕ => Real.log 2 - (Real.log 2 / 2) * (k : ℝ))
        Filter.atTop Filter.atBot := by
      have hmul : Filter.Tendsto (fun k : ℕ => (Real.log 2 / 2) * (k : ℝ))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
      have hneg : Filter.Tendsto (fun k : ℕ => -((Real.log 2 / 2) * (k : ℝ)))
          Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp hmul
      simpa [sub_eq_add_neg] using
        Filter.tendsto_atBot_add_const_left Filter.atTop (Real.log 2) hneg
    refine Filter.tendsto_atBot_mono' Filter.atTop ?_ hlin
    filter_upwards [Filter.eventually_ge_atTop 2, hsmall] with k hk hs
    have hsub_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hterm : 12 * (k : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) ≤
        (Real.log 2 / 2) * (k : ℝ) := by
      have hmul : 12 * (k : ℝ) * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) ≤
          12 * (k : ℝ) * (Real.log 2 / 24) :=
        mul_le_mul_of_nonneg_left hs.le (by positivity)
      calc
        12 * (k : ℝ) * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)
            = 12 * (k : ℝ) * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) := by ring
        _ ≤ 12 * (k : ℝ) * (Real.log 2 / 24) := hmul
        _ = (Real.log 2 / 2) * (k : ℝ) := by ring
    dsimp only [E]
    rw [hsub_cast]
    linarith
  have hexp_zero : Filter.Tendsto (fun k => Real.exp (E k)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hE_atBot
  refine squeeze_zero' ?_ ?_ hexp_zero
  · filter_upwards [hg_pos] with k hk
    exact div_nonneg (Real.exp_pos _).le hk.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto (k - 1) : ℝ) := by
      exact_mod_cast Nat.lcmUpto_pos (k - 1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hpsi : ((k - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (((k - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (Nat.lcmUpto (k - 1) : ℝ) := by
      rw [← Chebyshev.psi_eq_log_lcmUpto (k - 1)]
      exact Chebyshev.psi_ge (k - 1)
    have hk1 : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
      rw [Nat.cast_sub hk]
      ring
    rw [hk1] at hpsi
    have hlog_g : ((k - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (g k) := by
      change ((k - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((k : ℝ) * (Nat.lcmUpto (k - 1) : ℝ))
      rw [Real.log_mul hk_pos.ne' hlcm_pos.ne']
      linarith
    have hexp_le_g : Real.exp (((k - 1 : ℕ) : ℝ) * Real.log 2) ≤ g k := by
      have hg_k_pos : 0 < g k := mul_pos hk_pos hlcm_pos
      calc
        Real.exp (((k - 1 : ℕ) : ℝ) * Real.log 2) ≤ Real.exp (Real.log (g k)) :=
          Real.exp_le_exp.2 hlog_g
        _ = g k := Real.exp_log hg_k_pos
    calc
      answerExpr k / g k
          ≤ answerExpr k / Real.exp (((k - 1 : ℕ) : ℝ) * Real.log 2) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hexp_le_g
      _ = Real.exp (E k) := by
            unfold answerExpr
            dsimp only [E]
            rw [← Real.exp_sub]

end Erdos1063
