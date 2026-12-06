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

/-! # WS54 Prime Sums & Elementary Turán–Kubilius -/

@[expose] public section

open Finset

namespace Erdos1201.Ws54

/-! ### Chebyshev upper bound on `π(x)` -/

theorem chebyshev_pi_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * x / Real.log x := by
  refine ⟨2 * Real.log 4 + 2, by positivity, fun x hx ↦ ?_⟩
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hpi := Chebyshev.pi_le_log4_mul_div hx1
  have hsqrt_log : Real.log √x = Real.log x / 2 := Real.log_sqrt hx0.le
  have hlog_le : Real.log x ≤ 2 * √x := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    linarith [hsqrt_log]
  have hsqrt_le : √x ≤ 2 * x / Real.log x := by
    rw [le_div_iff₀ hlog]
    calc
      √x * Real.log x ≤ √x * (2 * √x) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg x)
      _ = 2 * (√x * √x) := by ring
      _ = 2 * x := by rw [Real.mul_self_sqrt hx0.le]
  calc
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ Real.log 4 * x / Real.log √x + √x := hpi
    _ = 2 * Real.log 4 * x / Real.log x + √x := by
      rw [hsqrt_log]
      ring
    _ ≤ 2 * Real.log 4 * x / Real.log x + 2 * x / Real.log x := by linarith
    _ = (2 * Real.log 4 + 2) * x / Real.log x := by ring

/-! ### Elementary harmonic and reciprocal-square bounds -/

private lemma harmonic_Ioc_le_log (M N : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, (1 : ℝ) / (n : ℝ) ≤ Real.log ((N : ℝ) / (M : ℝ)) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    simp [div_self (show (M : ℝ) ≠ 0 by positivity)]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      have h2 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          -Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      rw [h2] at h1
      have h3 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      linarith
    rw [Finset.sum_Ioc_succ_top hk]
    calc
      ∑ n ∈ Finset.Ioc M k, (1 : ℝ) / (n : ℝ) + (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
        ≤ Real.log ((k : ℝ) / (M : ℝ)) + Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) :=
          add_le_add ih hstep
      _ = Real.log (((k : ℝ) / (M : ℝ)) * (((k + 1 : ℕ) : ℝ) / (k : ℝ))) :=
          (Real.log_mul (div_pos hk_pos hM_pos).ne' (div_pos hk1_pos hk_pos).ne').symm
      _ = Real.log (((k + 1 : ℕ) : ℝ) / (M : ℝ)) := by
          congr 1
          field_simp

theorem harmonic_Ioc_le (M N : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, (1 : ℝ) / (n : ℝ) ≤ Real.log ((N : ℝ) / (M : ℝ)) + 1 / (M : ℝ) := by
  have h1 := harmonic_Ioc_le_log M N hM hMN
  have h2 : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  linarith

private lemma recip_sq_Ioc_le (P N : ℕ) (hP : 1 ≤ P) (hPN : P ≤ N) :
    ∑ n ∈ Finset.Ioc P N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (P : ℝ) - 1 / (N : ℝ) := by
  induction N, hPN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      have hdiff : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
          1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      rw [hdiff]
      gcongr
      rw [sq]
      gcongr
      omega
    rw [Finset.sum_Ioc_succ_top hk]
    linarith

theorem prime_recip_sq_sum_le (P N : ℕ) (hP : 2 ≤ P) :
    ∑ p ∈ (Finset.Ioc P N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / (P : ℝ) := by
  have hsub :
      ∑ p ∈ (Finset.Ioc P N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      ∑ n ∈ Finset.Ioc P N, (1 : ℝ) / ((n : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
  rcases le_or_gt N P with hNP | hPN
  · rw [Finset.Ioc_eq_empty_of_le hNP, Finset.filter_empty, Finset.sum_empty]
    positivity
  · have h1 := recip_sq_Ioc_le P N (by omega) hPN.le
    have h2 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have h3 : (0 : ℝ) ≤ 1 / (P : ℝ) := by positivity
    have h4 : (2 : ℝ) / (P : ℝ) = 2 * (1 / (P : ℝ)) := by ring
    linarith

/-! ### Mertens' First Theorem -/

private lemma log_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) ∧
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  constructor
  · have hst := Stirling.le_log_factorial_stirling (n := n) (by omega)
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg h2pi
    linarith
  · have hfac_le : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    calc
      Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hfac_pos hfac_le
      _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

private lemma sum_inv_mul_sqrt_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 n, (1 : ℝ) / ((m : ℝ) * √(m : ℝ)) ≤ 2 := by
  rcases lt_or_ge n 2 with hn | hn
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    norm_num
  · have htele :
        ∑ m ∈ Finset.Icc 2 n, (1 : ℝ) / ((m : ℝ) * √(m : ℝ)) ≤
        2 / √(1 : ℝ) - 2 / √(n : ℝ) := by
      induction n, hn using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_ofNat, Real.sqrt_one, div_one]
        have hsqrt2_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
        have hsq2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
        have hdiv2 : (2 : ℝ) / √(2 : ℝ) = √(2 : ℝ) := by
          rw [div_eq_iff hsqrt2_pos.ne']
          linarith
        have hge : (5 / 4 : ℝ) ≤ √(2 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
        rw [hdiv2, div_le_iff₀ (by positivity)]
        nlinarith
      | succ k hk ih =>
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hsk_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
        have hsk1_pos : 0 < √((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
        have hsk_le : √(k : ℝ) ≤ √((k + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
        have hsq_diff : (√((k + 1 : ℕ) : ℝ) - √(k : ℝ)) * (√((k + 1 : ℕ) : ℝ) + √(k : ℝ)) = 1 := by
          have h1 := Real.mul_self_sqrt hk1_pos.le
          have h2 := Real.mul_self_sqrt hk_pos.le
          push_cast at h1 ⊢
          nlinarith
        have hstep :
            (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ)) ≤
            2 / √(k : ℝ) - 2 / √((k + 1 : ℕ) : ℝ) := by
          have hdenom :
              √(k : ℝ) * √((k + 1 : ℕ) : ℝ) * (√((k + 1 : ℕ) : ℝ) + √(k : ℝ)) ≤
              2 * (((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ)) := by
            have h1 : √(k : ℝ) * √((k + 1 : ℕ) : ℝ) ≤ √((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hsk_le hsk1_pos.le
            have h2 : √((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
              Real.mul_self_sqrt hk1_pos.le
            have h3 : √((k + 1 : ℕ) : ℝ) + √(k : ℝ) ≤ 2 * √((k + 1 : ℕ) : ℝ) := by linarith
            calc
              √(k : ℝ) * √((k + 1 : ℕ) : ℝ) * (√((k + 1 : ℕ) : ℝ) + √(k : ℝ))
                ≤ ((k + 1 : ℕ) : ℝ) * (2 * √((k + 1 : ℕ) : ℝ)) :=
                  mul_le_mul (h1.trans_eq h2) h3 (by positivity) hk1_pos.le
              _ = 2 * (((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ)) := by ring
          have hdiff_eq :
              2 / √(k : ℝ) - 2 / √((k + 1 : ℕ) : ℝ) =
              2 / (√(k : ℝ) * √((k + 1 : ℕ) : ℝ) * (√((k + 1 : ℕ) : ℝ) + √(k : ℝ))) := by
            have hsum_pos : 0 < √((k + 1 : ℕ) : ℝ) + √(k : ℝ) := by positivity
            field_simp
            linarith [hsq_diff]
          rw [hdiff_eq]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        rw [Finset.sum_Icc_succ_top (by omega)]
        linarith
    have hnonneg : (0 : ℝ) ≤ 2 / √(n : ℝ) := by positivity
    simp only [Real.sqrt_one, div_one] at htele
    linarith

private lemma log_prime_div_mul_sub_one_sum_le (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆ Finset.Icc 2 n := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.2.two_le, hp.1.2⟩
  have hterm : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      4 * ((1 : ℝ) / ((p : ℝ) * √(p : ℝ))) := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hlogp : Real.log (p : ℝ) ≤ 2 * √(p : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)
      have h2 : Real.log √(p : ℝ) = Real.log (p : ℝ) / 2 := Real.log_sqrt hp_pos.le
      linarith
    have hpm1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hsq : √(p : ℝ) * √(p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
    calc
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ (2 * √(p : ℝ)) / ((p : ℝ) * ((p : ℝ) / 2)) := by
          gcongr
      _ = 4 * ((1 : ℝ) / ((p : ℝ) * √(p : ℝ))) := by
          have hsp : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
          field_simp
          nlinarith [hsq]
  calc
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          4 * ((1 : ℝ) / ((p : ℝ) * √(p : ℝ))) := Finset.sum_le_sum hterm
    _ = 4 * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (1 : ℝ) / ((p : ℝ) * √(p : ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ 4 * ∑ m ∈ Finset.Icc 2 n, (1 : ℝ) / ((m : ℝ) * √(m : ℝ)) := by
        gcongr
    _ ≤ 4 * 2 := by
        exact mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le n) (by norm_num)
    _ = 8 := by norm_num

private lemma log_factorial_eq_sum_padicValNat (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) := by
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hpf : n.factorial.primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp.one_le, hp.dvd_factorial.mp hdvd⟩, hp⟩
    · rintro ⟨⟨_, hpn⟩, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr hpn, hfac_ne⟩
  have hprod : (n.factorial : ℝ) =
      ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ((p : ℝ) ^ (padicValNat p n.factorial)) := by
    have hnat : n.factorial =
        ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ^ (n.factorial.factorization p) := by
      rw [← hpf, ← Nat.prod_factorization_eq_prod_primeFactors,
        Nat.prod_factorization_pow_eq_self hfac_ne]
    conv_lhs => rw [hnat]
    push_cast
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.factorization_def _ (Finset.mem_filter.mp hp).2]
  rw [hprod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Real.log_pow]
  · intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    exact (pow_pos hp_pos _).ne'

private lemma mertens_first_nat {n : ℕ} (hn : 1 ≤ n) :
    |∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) -
      Real.log (n : ℝ)| ≤ 9 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let Ps := (Finset.Icc 1 n).filter Nat.Prime
  -- Decompose padicValNat p (n!) = n / p + padicValNat p ((n / p)!)
  have hval : ∀ p ∈ Ps,
      (padicValNat p n.factorial : ℝ) =
        ((n / p : ℕ) : ℝ) + (padicValNat p (n / p).factorial : ℝ) := by
    intro p hp
    have : Fact p.Prime := ⟨(Finset.mem_filter.mp hp).2⟩
    have h1 : padicValNat p n.factorial = padicValNat p (p * (n / p)).factorial :=
      (padicValNat_mul_div_factorial n).symm
    have h2 : padicValNat p (p * (n / p)).factorial =
        padicValNat p (n / p).factorial + n / p :=
      padicValNat_factorial_mul (n / p)
    have h3 : padicValNat p n.factorial = n / p + padicValNat p (n / p).factorial := by
      omega
    exact_mod_cast h3
  have hlogfac :
      Real.log (n.factorial : ℝ) =
        ∑ p ∈ Ps, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) +
        ∑ p ∈ Ps, (padicValNat p (n / p).factorial : ℝ) * Real.log (p : ℝ) := by
    rw [log_factorial_eq_sum_padicValNat, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hval p hp, add_mul]
  -- Define the two error sums
  let E1 : ℝ := (1 / (n : ℝ)) *
      ∑ p ∈ Ps, ((n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ)) * Real.log (p : ℝ)
  let E2 : ℝ := (1 / (n : ℝ)) *
      ∑ p ∈ Ps, (padicValNat p (n / p).factorial : ℝ) * Real.log (p : ℝ)
  have hM_eq :
      ∑ p ∈ Ps, Real.log (p : ℝ) / (p : ℝ) - Real.log (n.factorial : ℝ) / (n : ℝ) =
        E1 - E2 := by
    have hsum1 :
        ∑ p ∈ Ps, Real.log (p : ℝ) / (p : ℝ) =
          (1 / (n : ℝ)) * ∑ p ∈ Ps, ((n : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      field_simp
    rw [hsum1, hlogfac]
    simp only [E1, E2]
    have hsub_eq :
        ∑ p ∈ Ps, ((n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ)) * Real.log (p : ℝ) =
        ∑ p ∈ Ps, ((n : ℝ) / (p : ℝ)) * Real.log (p : ℝ) -
        ∑ p ∈ Ps, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsub_eq]
    ring
  -- Bound E1 ∈ [0, log 4]
  have hE1_nonneg : 0 ≤ E1 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp ↦ ?_)
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have hdiv_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
    exact mul_nonneg (by linarith) hlogp
  have hE1_le : E1 ≤ Real.log 4 := by
    have hsum_le :
        ∑ p ∈ Ps, ((n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ)) * Real.log (p : ℝ) ≤
          ∑ p ∈ Ps, Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      have hrem : (n : ℝ) / (p : ℝ) - ((n / p : ℕ) : ℝ) ≤ 1 := by
        have hmod := Nat.div_add_mod n p
        have hmod_lt : ((n % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.mod_lt n hp_prime.pos
        have hcast : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by
          exact_mod_cast hmod.symm
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
        linarith
      nlinarith
    have htheta_eq : ∑ p ∈ Ps, Real.log (p : ℝ) = Chebyshev.theta (n : ℝ) := by
      rw [Chebyshev.theta, Nat.floor_natCast]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p
      simp only [Ps, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.pos, h2⟩, hp⟩, fun ⟨⟨_, h2⟩, hp⟩ ↦ ⟨⟨hp.one_le, h2⟩, hp⟩⟩
    have htheta_le : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
      Chebyshev.theta_le_log4_mul_x hn_pos.le
    calc
      E1 ≤ (1 / (n : ℝ)) * ∑ p ∈ Ps, Real.log (p : ℝ) := by
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / (n : ℝ)) * Chebyshev.theta (n : ℝ) := by rw [htheta_eq]
      _ ≤ (1 / (n : ℝ)) * (Real.log 4 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left htheta_le (by positivity)
      _ = Real.log 4 := by field_simp
  -- Bound E2 ∈ [0, 8]
  have hE2_nonneg : 0 ≤ E2 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp ↦ ?_)
    have hlogp : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
    positivity
  have hE2_le : E2 ≤ 8 := by
    have hterm_le : ∀ p ∈ Ps,
        (padicValNat p (n / p).factorial : ℝ) * Real.log (p : ℝ) ≤
          (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have : Fact p.Prime := ⟨hp_prime⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        linarith
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      have hval_le : ((p : ℝ) - 1) * (padicValNat p (n / p).factorial : ℝ) ≤ ((n / p : ℕ) : ℝ) := by
        rcases eq_or_ne (n / p) 0 with h0 | hne
        · simp [h0]
        · have hlt := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hne
          have hcast : ((p - 1 : ℕ) : ℝ) * (padicValNat p (n / p).factorial : ℝ) ≤
              ((n / p : ℕ) : ℝ) := by
            exact_mod_cast hlt.le
          rwa [Nat.cast_sub hp_prime.one_le, Nat.cast_one] at hcast
      have hdiv_le : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
      have hv : (padicValNat p (n / p).factorial : ℝ) ≤
          (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [le_div_iff₀ (mul_pos hp_pos hpm1_pos)]
        have h1 : ((p : ℝ) - 1) * (padicValNat p (n / p).factorial : ℝ) ≤ (n : ℝ) / (p : ℝ) :=
          hval_le.trans hdiv_le
        have h2 := (le_div_iff₀ hp_pos).mp h1
        linarith
      calc
        (padicValNat p (n / p).factorial : ℝ) * Real.log (p : ℝ)
          ≤ ((n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hv hlogp
        _ = (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    calc
      E2 ≤ (1 / (n : ℝ)) * ∑ p ∈ Ps,
            (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = ∑ p ∈ Ps, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel hn_pos.ne', one_mul]
      _ ≤ 8 := log_prime_div_mul_sub_one_sum_le n
  -- Combine with Stirling/factorial bounds
  have hlog4_le : Real.log 4 ≤ 8 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hfac := log_factorial_bounds hn
  have hfac_div_lo : Real.log (n : ℝ) - 1 ≤ Real.log (n.factorial : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    linarith [hfac.1]
  have hfac_div_hi : Real.log (n.factorial : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    linarith [hfac.2]
  rw [abs_le]
  constructor <;> linarith

theorem mertens_first :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) - Real.log x| ≤ C := by
  refine ⟨10, by norm_num, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hn2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hn1 : 1 ≤ ⌊x⌋₊ := by omega
  have hn_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by positivity
  have hnat := mertens_first_nat hn1
  have hlog_diff : 0 ≤ Real.log x - Real.log (⌊x⌋₊ : ℝ) ∧
      Real.log x - Real.log (⌊x⌋₊ : ℝ) ≤ 1 := by
    constructor
    · have : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
        Real.log_le_log hn_pos (Nat.floor_le hx0)
      linarith
    · rw [← Real.log_div (by linarith : x ≠ 0) hn_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x) hn_pos)
      have h2 : x / (⌊x⌋₊ : ℝ) - 1 ≤ 1 := by
        have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have hge : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn1
        rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]
        linarith
      linarith
  rw [abs_le] at hnat ⊢
  constructor <;> linarith

/-! ### Mertens' Second Theorem & Interval Corollary -/

private lemma hasDerivAt_neg_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ -(Real.log u)⁻¹) (1 / (t * Real.log t ^ 2)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
  have h2 : HasDerivAt (fun u ↦ (Real.log u)⁻¹) (-(t⁻¹) / Real.log t ^ 2) t :=
    h1.inv hlog0
  have h3 : HasDerivAt (fun u ↦ -(Real.log u)⁻¹) (-(-(t⁻¹) / Real.log t ^ 2)) t := h2.neg
  convert h3 using 1
  field_simp

private lemma hasDerivAt_log_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) (1 / (t * Real.log t)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
  have h2 := h1.log hlog0
  convert h2 using 1
  field_simp

private lemma integrableOn_inv_mul_log_sq {a : ℝ} (ha : 1 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ 1 / (t * Real.log t ^ 2)) (Set.Ioi a) := by
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (g := fun u ↦ -(Real.log u)⁻¹) (l := 0) ?_ ?_ ?_
  · intro t ht
    exact hasDerivAt_neg_inv_log (ha.trans_le ht)
  · intro t ht
    have ht1 : 1 < t := ha.trans ht
    have hlog : 0 < Real.log t := Real.log_pos ht1
    positivity
  · simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.neg

private lemma integral_Ioi_inv_mul_log_sq {a : ℝ} (ha : 1 < a) :
    ∫ t in Set.Ioi a, 1 / (t * Real.log t ^ 2) = 1 / Real.log a := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun u ↦ -(Real.log u)⁻¹) (l := 0)
    (fun t ht ↦ hasDerivAt_neg_inv_log (ha.trans_le ht))
    (fun t ht ↦ by
      have ht1 : 1 < t := ha.trans ht
      have hlog : 0 < Real.log t := Real.log_pos ht1
      positivity)
    (by simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.neg)
  rw [h]
  simp [one_div]

theorem mertens_second :
    ∃ (B C : ℝ), 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x) - B| ≤ C / Real.log x := by
  obtain ⟨C1, hC1, hM1⟩ := mertens_first
  let c : ℕ → ℝ := fun k ↦ if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  let A : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
  let R : ℝ → ℝ := fun t ↦ A t - Real.log t
  let g : ℝ → ℝ := fun t ↦ R t / (t * Real.log t ^ 2)
  have hc0 : c 0 = 0 := by simp [c, Nat.not_prime_zero]
  have hc1 : c 1 = 0 := by simp [c, Nat.not_prime_one]
  have hA_eq : ∀ t : ℝ, A t =
      ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    intro t
    simp only [A, c, Finset.sum_filter]
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    simp only [Nat.not_prime_zero, ↓reduceIte, zero_add]
    rfl
  have hR_bdd : ∀ t : ℝ, 2 ≤ t → |R t| ≤ C1 := by
    intro t ht
    simpa [R, hA_eq t] using hM1 t ht
  -- Integrability of g on Set.Ioi 2
  have hg_loc_A : MeasureTheory.LocallyIntegrableOn
      (fun t : ℝ ↦ (1 / (t * Real.log t ^ 2)) * A t) (Set.Ici (2 : ℝ)) := by
    refine locallyIntegrableOn_mul_sum_Icc c (by norm_num) ?_
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hg_loc_log : MeasureTheory.LocallyIntegrableOn
      (fun t : ℝ ↦ 1 / (t * Real.log t)) (Set.Ici (2 : ℝ)) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hden : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlog0
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hg_meas : MeasureTheory.AEStronglyMeasurable g
      (MeasureTheory.volume.restrict (Set.Ioi (2 : ℝ))) := by
    have hsub := (hg_loc_A.sub hg_loc_log).aestronglyMeasurable.mono_set Set.Ioi_subset_Ici_self
    refine hsub.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := lt_trans (by norm_num) ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    simp only [Pi.sub_apply, g, R]
    field_simp
  have hg_int_Ioi2 : MeasureTheory.IntegrableOn g (Set.Ioi (2 : ℝ)) := by
    refine MeasureTheory.Integrable.mono'
      ((integrableOn_inv_mul_log_sq (a := 2) (by norm_num)).const_mul C1)
      hg_meas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht2 : 2 ≤ t := le_of_lt ht
    have ht1 : 1 < t := by linarith
    have ht0 : 0 < t := by linarith
    have hlog0 : 0 < Real.log t := Real.log_pos ht1
    rw [Real.norm_eq_abs]
    simp only [g, abs_div, abs_of_pos (mul_pos ht0 (pow_pos hlog0 2))]
    calc
      |R t| / (t * Real.log t ^ 2) ≤ C1 / (t * Real.log t ^ 2) :=
        div_le_div_of_nonneg_right (hR_bdd t ht2) (by positivity)
      _ = C1 * (1 / (t * Real.log t ^ 2)) := by ring
  let I_inf : ℝ := ∫ t in Set.Ioi (2 : ℝ), g t
  refine ⟨1 - Real.log (Real.log 2) + I_inf, 2 * C1, by positivity, fun x hx ↦ ?_⟩
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  -- Apply Abel summation with f(t) = (log t)⁻¹
  have hsum_lhs :
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (k : ℝ))⁻¹ * c k := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    simp only [Nat.cast_zero, hc0, mul_zero, zero_add]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.Prime
    · have hlogk : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      simp only [c, hk, ↓reduceIte]
      field_simp
    · simp [c, hk]
  have hderiv_inv_log : ∀ t : ℝ, 1 < t →
      deriv (fun u ↦ (Real.log u)⁻¹) t = -(t * Real.log t ^ 2)⁻¹ := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have hd : HasDerivAt (fun u ↦ (Real.log u)⁻¹) (-(t * Real.log t ^ 2)⁻¹) t := by
      have h1 := (Real.hasDerivAt_log ht0).inv hlog0
      rwa [show -t⁻¹ / Real.log t ^ 2 = -(t * Real.log t ^ 2)⁻¹ by field_simp] at h1
    exact hd.deriv
  have habel :
      ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (k : ℝ))⁻¹ * c k =
        (Real.log x)⁻¹ * A x -
          ∫ t in Set.Ioc (2 : ℝ) x, deriv (fun u ↦ (Real.log u)⁻¹) t * A t := by
    refine sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x (f := fun u ↦ (Real.log u)⁻¹) ?_ ?_
    · intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht.1
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      fun_prop
    · refine (ContinuousOn.integrableOn_Icc (f := fun t ↦ -(t * Real.log t ^ 2)⁻¹) fun t ht ↦ ?_).congr_fun
        (fun t ht ↦ (hderiv_inv_log t (lt_of_lt_of_le (by norm_num) ht.1)).symm) measurableSet_Icc
      have ht1 : 1 < t := lt_of_lt_of_le (by norm_num) ht.1
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
      exact ContinuousAt.continuousWithinAt (by fun_prop)
  -- Rewrite the Abel integral as ∫_{2}^x A(t)/(t log^2 t)
  have hint_eq :
      -(∫ t in Set.Ioc (2 : ℝ) x, deriv (fun u ↦ (Real.log u)⁻¹) t * A t) =
        ∫ t in Set.Ioc (2 : ℝ) x, (1 / (t * Real.log t)) + g t := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht1 : 1 < t := lt_trans (by norm_num) ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    rw [hderiv_inv_log t ht1]
    simp only [g, R]
    field_simp
    ring
  -- Integrability on Set.Ioc 2 x
  have hlog_int_Ioc : MeasureTheory.IntegrableOn (fun t : ℝ ↦ 1 / (t * Real.log t))
      (Set.Ioc (2 : ℝ) x) :=
    (hg_loc_log.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hg_int_Ioc : MeasureTheory.IntegrableOn g (Set.Ioc (2 : ℝ) x) :=
    hg_int_Ioi2.mono_set (Set.Ioc_subset_Ioi_self)
  have hg_int_Ioix : MeasureTheory.IntegrableOn g (Set.Ioi x) :=
    hg_int_Ioi2.mono_set (Set.Ioi_subset_Ioi hx)
  -- Evaluate ∫_{2}^x 1/(t log t) = log (log x) - log (log 2)
  have hint_loglog :
      ∫ t in Set.Ioc (2 : ℝ) x, 1 / (t * Real.log t) =
        Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ Real.log (Real.log u)) ?_ ?_
    · intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact hasDerivAt_log_log (lt_of_lt_of_le (by norm_num) ht.1)
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
      exact hlog_int_Ioc
  -- Split ∫_{Ioi 2} g = ∫_{Ioc 2 x} g + ∫_{Ioi x} g
  have hsplit : I_inf = (∫ t in Set.Ioc (2 : ℝ) x, g t) + ∫ t in Set.Ioi x, g t := by
    have hunion : Set.Ioi (2 : ℝ) = Set.Ioc (2 : ℝ) x ∪ Set.Ioi x :=
      (Set.Ioc_union_Ioi_eq_Ioi hx).symm
    have hdisj : Disjoint (Set.Ioc (2 : ℝ) x) (Set.Ioi x) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      exact not_lt.mpr ht1.2 ht2
    dsimp only [I_inf]
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hg_int_Ioc hg_int_Ioix]
  -- Bound the tail |∫_{Ioi x} g| ≤ C1 / log x
  have htail : |∫ t in Set.Ioi x, g t| ≤ C1 / Real.log x := by
    calc
      |∫ t in Set.Ioi x, g t|
        ≤ ∫ t in Set.Ioi x, |g t| := by
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm (f := g)
      _ ≤ ∫ t in Set.Ioi x, C1 * (1 / (t * Real.log t ^ 2)) := by
          refine MeasureTheory.setIntegral_mono_on hg_int_Ioix.abs
            ((integrableOn_inv_mul_log_sq hx1).const_mul C1) measurableSet_Ioi fun t ht ↦ ?_
          have ht2 : 2 ≤ t := le_trans hx (le_of_lt ht)
          have ht1 : 1 < t := by linarith
          have ht0 : 0 < t := by linarith
          have hlogt : 0 < Real.log t := Real.log_pos ht1
          simp only [g, abs_div, abs_of_pos (mul_pos ht0 (pow_pos hlogt 2))]
          calc
            |R t| / (t * Real.log t ^ 2) ≤ C1 / (t * Real.log t ^ 2) :=
              div_le_div_of_nonneg_right (hR_bdd t ht2) (by positivity)
            _ = C1 * (1 / (t * Real.log t ^ 2)) := by ring
      _ = C1 * ∫ t in Set.Ioi x, 1 / (t * Real.log t ^ 2) :=
          MeasureTheory.integral_const_mul _ _
      _ = C1 * (1 / Real.log x) := by rw [integral_Ioi_inv_mul_log_sq hx1]
      _ = C1 / Real.log x := by ring
  -- Combine all pieces
  have hident :
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x) - (1 - Real.log (Real.log 2) + I_inf) =
      R x / Real.log x - ∫ t in Set.Ioi x, g t := by
    have hint_add :
        ∫ t in Set.Ioc (2 : ℝ) x, (1 / (t * Real.log t)) + g t =
          (∫ t in Set.Ioc (2 : ℝ) x, 1 / (t * Real.log t)) + ∫ t in Set.Ioc (2 : ℝ) x, g t :=
      MeasureTheory.integral_add hlog_int_Ioc hg_int_Ioc
    have hAx : (Real.log x)⁻¹ * A x = 1 + R x / Real.log x := by
      simp only [R]
      field_simp
      ring
    linarith [hsum_lhs, habel, hint_eq, hint_add, hint_loglog, hsplit, hAx]
  rw [hident]
  calc
    |R x / Real.log x - ∫ t in Set.Ioi x, g t|
      ≤ |R x / Real.log x| + |∫ t in Set.Ioi x, g t| := abs_sub _ _
    _ = |R x| / Real.log x + |∫ t in Set.Ioi x, g t| := by
        rw [abs_div, abs_of_pos hlogx]
    _ ≤ C1 / Real.log x + C1 / Real.log x :=
        add_le_add (div_le_div_of_nonneg_right (hR_bdd x hx) hlogx.le) htail
    _ = 2 * C1 / Real.log x := by ring

theorem mertens_prime_recip_Ioc :
    ∃ C : ℝ, 0 < C ∧ ∀ (y x : ℝ), 2 ≤ y → y ≤ x →
      |∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x / Real.log y)| ≤ C / Real.log y := by
  obtain ⟨B, C, hC, hM2⟩ := mertens_second
  refine ⟨2 * C, by positivity, fun y x hy hyx ↦ ?_⟩
  have hx : 2 ≤ x := hy.trans hyx
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_le : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
  have hfl_y : 1 ≤ ⌊y⌋₊ := by
    have : 2 ≤ ⌊y⌋₊ := Nat.le_floor hy
    omega
  have hfl_le : ⌊y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hyx
  have hsum_split :
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) +
        ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_union]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · intro ⟨⟨h1, h2⟩, hp⟩
        rcases le_or_gt p ⌊y⌋₊ with hpy | hpy
        · exact Or.inl ⟨⟨h1, hpy⟩, hp⟩
        · exact Or.inr ⟨⟨hpy, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hfl_le⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
      omega
  have hdiff :
      ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x / Real.log y) =
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x) - B) -
      (∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log y) - B) := by
    rw [Real.log_div hlogx.ne' hlogy.ne']
    linarith
  rw [hdiff]
  calc
    |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log x) - B) -
      (∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log y) - B)|
      ≤ |∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
          Real.log (Real.log x) - B| +
        |∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
          Real.log (Real.log y) - B| := abs_sub _ _
    _ ≤ C / Real.log x + C / Real.log y := add_le_add (hM2 x hx) (hM2 y hy)
    _ ≤ C / Real.log y + C / Real.log y := by
        gcongr
    _ = 2 * C / Real.log y := by ring

/-! ### Exact divisor count in `(A, 2A]` & Elementary Turán–Kubilius -/

private lemma card_Ioc_multiples (A d : ℕ) (hd : 1 ≤ d) :
    #((Finset.Ioc A (2 * A)).filter fun a ↦ d ∣ a) = 2 * A / d - A / d := by
  have hd_pos : 0 < d := by omega
  have hbij :
      #((Finset.Ioc A (2 * A)).filter fun a ↦ d ∣ a) =
        #(Finset.Ioc (A / d) (2 * A / d)) := by
    symm
    refine Finset.card_bij (fun k _ ↦ d * k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ioc, Finset.mem_filter] at hk ⊢
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · have h1 := (Nat.div_lt_iff_lt_mul hd_pos).mp hk.1
        linarith
      · have h2 := (Nat.le_div_iff_mul_le hd_pos).mp hk.2
        linarith
    · intro k1 _ k2 _ h
      exact Nat.eq_of_mul_eq_mul_left hd_pos h
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Ioc] at ha
      obtain ⟨k, rfl⟩ := ha.2
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_Ioc]
      refine ⟨(Nat.div_lt_iff_lt_mul hd_pos).mpr (by linarith),
        (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩
  rw [hbij, Nat.card_Ioc]

private lemma card_Ioc_multiples_bounds (A d : ℕ) (hd : 1 ≤ d) :
    (A : ℝ) / (d : ℝ) - 1 ≤ (#((Finset.Ioc A (2 * A)).filter fun a ↦ d ∣ a) : ℝ) ∧
    (#((Finset.Ioc A (2 * A)).filter fun a ↦ d ∣ a) : ℝ) ≤ (A : ℝ) / (d : ℝ) + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [card_Ioc_multiples A d hd]
  have hle : A / d ≤ 2 * A / d := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hle]
  have h1 : (A : ℝ) / (d : ℝ) - 1 ≤ ((A / d : ℕ) : ℝ) ∧
      ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / (d : ℝ) := by
    refine ⟨?_, Nat.cast_div_le⟩
    have hmod := Nat.div_add_mod A d
    have hlt : ((A % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt A (by omega)
    have hcast : (A : ℝ) = (d : ℝ) * ((A / d : ℕ) : ℝ) + ((A % d : ℕ) : ℝ) := by
      exact_mod_cast hmod.symm
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith
  have h2 : (2 * A : ℝ) / (d : ℝ) - 1 ≤ ((2 * A / d : ℕ) : ℝ) ∧
      ((2 * A / d : ℕ) : ℝ) ≤ (2 * A : ℝ) / (d : ℝ) := by
    refine ⟨?_, by exact_mod_cast (Nat.cast_div_le (m := 2 * A) (n := d) (α := ℝ))⟩
    have hmod := Nat.div_add_mod (2 * A) d
    have hlt : (((2 * A) % d : ℕ) : ℝ) < (d : ℝ) := by
      exact_mod_cast Nat.mod_lt (2 * A) (by omega)
    have hcast : (2 * A : ℝ) = (d : ℝ) * ((2 * A / d : ℕ) : ℝ) + (((2 * A) % d : ℕ) : ℝ) := by
      exact_mod_cast hmod.symm
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith
  have htwo : (2 * A : ℝ) / (d : ℝ) - (A : ℝ) / (d : ℝ) = (A : ℝ) / (d : ℝ) := by ring
  constructor <;> linarith

theorem turan_kubilius_missing_primes (P Q A : ℕ) (hP : 2 ≤ P) (hPQ : P < Q) (hA : 1 ≤ A) :
    let S : ℝ := ∑ p ∈ (Finset.Ioc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
    0 < S →
      (#((Finset.Ioc A (2 * A)).filter fun a ↦
        ∀ p ∈ (Finset.Ioc P Q).filter Nat.Prime, ¬ (p ∣ a)) : ℝ) ≤
        (A : ℝ) / S + 4 * (Q : ℝ) ^ 2 / S ^ 2 := by
  intro S hS
  let I := Finset.Ioc A (2 * A)
  let Ps := (Finset.Ioc P Q).filter Nat.Prime
  let ω : ℕ → ℝ := fun a ↦ ∑ p ∈ Ps, if p ∣ a then (1 : ℝ) else 0
  have hI_card : (#I : ℝ) = (A : ℝ) := by
    simp only [I, Nat.card_Ioc]
    have : 2 * A - A = A := by omega
    exact_mod_cast this
  -- Chebyshev / Markov inequality on the second moment
  have hmarkov :
      S ^ 2 * (#(I.filter fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)) : ℝ) ≤
        ∑ a ∈ I, (ω a - S) ^ 2 := by
    have hsub :
        ∑ a ∈ I.filter (fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)), (ω a - S) ^ 2 ≤
          ∑ a ∈ I, (ω a - S) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    have hconst :
        ∑ a ∈ I.filter (fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)), (ω a - S) ^ 2 =
          S ^ 2 * (#(I.filter fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)) : ℝ) := by
      calc
        ∑ a ∈ I.filter (fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)), (ω a - S) ^ 2
          = ∑ _a ∈ I.filter (fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)), S ^ 2 := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            have h0 : ω a = 0 := by
              refine Finset.sum_eq_zero fun p hp ↦ ?_
              simp [(Finset.mem_filter.mp ha).2 p hp]
            rw [h0]
            ring
        _ = S ^ 2 * (#(I.filter fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  -- Expand ∑_{a ∈ I} (ω a - S)^2
  have hexpand :
      ∑ a ∈ I, (ω a - S) ^ 2 =
        (∑ a ∈ I, ω a ^ 2) - 2 * S * (∑ a ∈ I, ω a) + (A : ℝ) * S ^ 2 := by
    have h1 : ∀ a ∈ I, (ω a - S) ^ 2 = ω a ^ 2 - 2 * S * ω a + S ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hI_card]
  -- First moment lower bound
  have hfirst_eq : ∑ a ∈ I, ω a = ∑ p ∈ Ps, (#(I.filter fun a ↦ p ∣ a) : ℝ) := by
    simp only [ω]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfirst_lo : (A : ℝ) * S - (#Ps : ℝ) ≤ ∑ a ∈ I, ω a := by
    rw [hfirst_eq]
    calc
      (A : ℝ) * S - (#Ps : ℝ)
        = ∑ p ∈ Ps, ((A : ℝ) / (p : ℝ) - 1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          simp only [S, Ps, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ ∑ p ∈ Ps, (#(I.filter fun a ↦ p ∣ a) : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          exact (card_Ioc_multiples_bounds A p (Finset.mem_filter.mp hp).2.one_le).1
  -- Second moment upper bound
  have hsecond_eq :
      ∑ a ∈ I, ω a ^ 2 =
        ∑ p ∈ Ps, ∑ q ∈ Ps, (#(I.filter fun a ↦ p ∣ a ∧ q ∣ a) : ℝ) := by
    have hsq : ∀ a ∈ I,
        ω a ^ 2 = ∑ p ∈ Ps, ∑ q ∈ Ps, if p ∣ a ∧ q ∣ a then (1 : ℝ) else 0 := by
      intro a _
      simp only [ω, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsecond_hi :
      ∑ a ∈ I, ω a ^ 2 ≤ (A : ℝ) * S + (A : ℝ) * S ^ 2 + (#Ps : ℝ) ^ 2 := by
    rw [hsecond_eq]
    have hpair : ∀ p ∈ Ps, ∀ q ∈ Ps,
        (#(I.filter fun a ↦ p ∣ a ∧ q ∣ a) : ℝ) ≤
          (if p = q then (A : ℝ) / (p : ℝ) else (A : ℝ) / ((p : ℝ) * (q : ℝ))) + 1 := by
      intro p hp q hq
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte, and_self]
        exact (card_Ioc_multiples_bounds A p hp_prime.one_le).2
      · simp only [hpq, ↓reduceIte]
        have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
        have hfilt :
            (I.filter fun a ↦ p ∣ a ∧ q ∣ a) = (I.filter fun a ↦ p * q ∣ a) := by
          ext a
          simp only [Finset.mem_filter]
          exact and_congr_right fun _ ↦
            ⟨fun ⟨h1, h2⟩ ↦ hcop.mul_dvd_of_dvd_of_dvd h1 h2,
              fun h ↦ ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩⟩
        rw [hfilt]
        have hpq1 : 1 ≤ p * q := Nat.mul_pos hp_prime.pos hq_prime.pos
        have hbd := (card_Ioc_multiples_bounds A (p * q) hpq1).2
        simpa [Nat.cast_mul] using hbd
    have hsum_le :
        ∑ p ∈ Ps, ∑ q ∈ Ps, (#(I.filter fun a ↦ p ∣ a ∧ q ∣ a) : ℝ) ≤
          ∑ p ∈ Ps, ∑ q ∈ Ps,
            ((if p = q then (A : ℝ) / (p : ℝ) else (A : ℝ) / ((p : ℝ) * (q : ℝ))) + 1) :=
      Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hpair p hp q hq
    have hdiag_le :
        ∑ p ∈ Ps, ∑ q ∈ Ps,
          ((if p = q then (A : ℝ) / (p : ℝ) else (A : ℝ) / ((p : ℝ) * (q : ℝ))) + 1) ≤
        (A : ℝ) * S + (A : ℝ) * S ^ 2 + (#Ps : ℝ) ^ 2 := by
      have hterm_le : ∀ p ∈ Ps, ∀ q ∈ Ps,
          (if p = q then (A : ℝ) / (p : ℝ) else (A : ℝ) / ((p : ℝ) * (q : ℝ))) + 1 ≤
            (if p = q then (A : ℝ) / (p : ℝ) else 0) + (A : ℝ) / ((p : ℝ) * (q : ℝ)) + 1 := by
        intro p _ q _
        split_ifs
        · have : (0 : ℝ) ≤ (A : ℝ) / ((p : ℝ) * (q : ℝ)) := by positivity
          linarith
        · linarith
      calc
        ∑ p ∈ Ps, ∑ q ∈ Ps,
            ((if p = q then (A : ℝ) / (p : ℝ) else (A : ℝ) / ((p : ℝ) * (q : ℝ))) + 1)
          ≤ ∑ p ∈ Ps, ∑ q ∈ Ps,
              ((if p = q then (A : ℝ) / (p : ℝ) else 0) +
                (A : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) :=
            Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hterm_le p hp q hq
        _ = (∑ p ∈ Ps, ∑ q ∈ Ps, if p = q then (A : ℝ) / (p : ℝ) else 0) +
            (∑ p ∈ Ps, ∑ q ∈ Ps, (A : ℝ) / ((p : ℝ) * (q : ℝ))) +
            ∑ p ∈ Ps, ∑ _q ∈ Ps, (1 : ℝ) := by
            simp only [Finset.sum_add_distrib]
        _ = (A : ℝ) * S + (A : ℝ) * S ^ 2 + (#Ps : ℝ) ^ 2 := by
            have h1 : ∑ p ∈ Ps, ∑ q ∈ Ps, (if p = q then (A : ℝ) / (p : ℝ) else 0) =
                (A : ℝ) * S := by
              have hinner : ∀ p ∈ Ps,
                  ∑ q ∈ Ps, (if p = q then (A : ℝ) / (p : ℝ) else 0) = (A : ℝ) / (p : ℝ) := by
                intro p hp
                rw [Finset.sum_ite_eq Ps p]
                simp [hp]
              rw [Finset.sum_congr rfl hinner]
              simp only [S, Ps, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ by ring
            have h2 : ∑ p ∈ Ps, ∑ q ∈ Ps, (A : ℝ) / ((p : ℝ) * (q : ℝ)) =
                (A : ℝ) * S ^ 2 := by
              simp only [S, Ps, sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
            have h3 : ∑ _p ∈ Ps, ∑ _q ∈ Ps, (1 : ℝ) = (#Ps : ℝ) ^ 2 := by
              simp [sq]
            rw [h1, h2, h3]
    exact hsum_le.trans hdiag_le
  -- Bound #Ps ≤ Q and S ≤ Q
  have hPs_le : (#Ps : ℝ) ≤ (Q : ℝ) := by
    have h1 : #Ps ≤ #(Finset.Ioc P Q) := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : #(Finset.Ioc P Q) ≤ Q := by
      rw [Nat.card_Ioc]
      omega
    exact_mod_cast h1.trans h2
  have hS_le : S ≤ (#Ps : ℝ) := by
    calc
      S = ∑ p ∈ Ps, (1 : ℝ) / (p : ℝ) := rfl
      _ ≤ ∑ _p ∈ Ps, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
          exact div_le_one_of_le₀ hp1 (by positivity)
      _ = (#Ps : ℝ) := by simp
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have herr_le : (#Ps : ℝ) ^ 2 + 2 * S * (#Ps : ℝ) ≤ 4 * (Q : ℝ) ^ 2 := by
    have hPs_nonneg : (0 : ℝ) ≤ (#Ps : ℝ) := by positivity
    have hS_le_Q : S ≤ (Q : ℝ) := hS_le.trans hPs_le
    nlinarith
  have hmoment :
      S ^ 2 * (#(I.filter fun a ↦ ∀ p ∈ Ps, ¬ (p ∣ a)) : ℝ) ≤
        (A : ℝ) * S + 4 * (Q : ℝ) ^ 2 := by
    have h1 : ∑ a ∈ I, (ω a - S) ^ 2 ≤
        (A : ℝ) * S + (#Ps : ℝ) ^ 2 + 2 * S * (#Ps : ℝ) := by
      rw [hexpand]
      nlinarith [hfirst_lo, hsecond_hi]
    linarith
  have hS2_pos : 0 < S ^ 2 := sq_pos_of_pos hS
  rw [show (A : ℝ) / S + 4 * (Q : ℝ) ^ 2 / S ^ 2 =
      ((A : ℝ) * S + 4 * (Q : ℝ) ^ 2) / S ^ 2 by field_simp]
  rw [le_div_iff₀ hS2_pos]
  linarith

/-! ### Numbers divisible by a large prime square -/

open scoped Classical in
theorem card_div_prime_sq_le (P A : ℕ) (hP : 2 ≤ P) (hA : 1 ≤ A) :
    (#((Finset.Ioc A (2 * A)).filter fun a ↦
      ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ a) : ℝ) ≤
      2 * (A : ℝ) / (P : ℝ) + Real.sqrt (2 * (A : ℝ)) := by
  let N := Nat.sqrt (2 * A)
  let I := Finset.Ioc A (2 * A)
  let Ps := (Finset.Ioc P N).filter Nat.Prime
  have hsub :
      (I.filter fun a ↦ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ a) ⊆
        Ps.biUnion fun p ↦ I.filter fun a ↦ p ^ 2 ∣ a := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ioc, I, Ps, N] at ha ⊢
    obtain ⟨⟨ha1, ha2⟩, p, hp, hPp, hdvd⟩ := ha
    have ha_pos : 0 < a := by omega
    have hp2_le : p ^ 2 ≤ 2 * A := (Nat.le_of_dvd ha_pos hdvd).trans ha2
    have hp_le_N : p ≤ Nat.sqrt (2 * A) := by
      rw [Nat.le_sqrt, ← sq]
      exact hp2_le
    exact ⟨p, ⟨⟨hPp, hp_le_N⟩, hp⟩, ⟨ha1, ha2⟩, hdvd⟩
  have hcard_le :
      (#(I.filter fun a ↦ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ a) : ℝ) ≤
        ∑ p ∈ Ps, (#(I.filter fun a ↦ p ^ 2 ∣ a) : ℝ) := by
    have hnat :
        #(I.filter fun a ↦ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ a) ≤
          ∑ p ∈ Ps, #(I.filter fun a ↦ p ^ 2 ∣ a) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hsum_bd :
      ∑ p ∈ Ps, (#(I.filter fun a ↦ p ^ 2 ∣ a) : ℝ) ≤
        ∑ p ∈ Ps, ((A : ℝ) / ((p : ℝ) ^ 2) + 1) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2_pos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp_prime.pos
    have hbd := (card_Ioc_multiples_bounds A (p ^ 2) hp2_pos).2
    simpa [Nat.cast_pow] using hbd
  have hPs_le_sqrt : (#Ps : ℝ) ≤ Real.sqrt (2 * (A : ℝ)) := by
    have h1 : #Ps ≤ N := by
      calc
        #Ps ≤ #(Finset.Ioc P N) := Finset.card_le_card (Finset.filter_subset _ _)
        _ = N - P := Nat.card_Ioc P N
        _ ≤ N := Nat.sub_le N P
    have h2 : (N : ℝ) ≤ Real.sqrt (2 * (A : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg N) (by positivity)]
      have hsq : N * N ≤ 2 * A := Nat.sqrt_le (2 * A)
      have hsq' : (N : ℝ) * (N : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hsq
      nlinarith
    exact (Nat.cast_le.mpr h1).trans h2
  calc
    (#(I.filter fun a ↦ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ a) : ℝ)
      ≤ ∑ p ∈ Ps, ((A : ℝ) / ((p : ℝ) ^ 2) + 1) := hcard_le.trans hsum_bd
    _ = (A : ℝ) * (∑ p ∈ Ps, (1 : ℝ) / ((p : ℝ) ^ 2)) + (#Ps : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ ≤ (A : ℝ) * (2 / (P : ℝ)) + Real.sqrt (2 * (A : ℝ)) := by
        gcongr
        exact prime_recip_sq_sum_le P N hP
    _ = 2 * (A : ℝ) / (P : ℝ) + Real.sqrt (2 * (A : ℝ)) := by ring

end Erdos1201.Ws54
