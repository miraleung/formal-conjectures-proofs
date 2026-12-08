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

public import Oeis69004Lower.Defs

@[expose] public section

namespace OeisA69004

section DisproofHelpers

open Finset Real Nat ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius

/-! ### Piece 1: Chebyshev lower bound on `Nat.primeCounting` -/

private lemma two_pow_five_mul_ge (k : ℕ) (hk : 15 ≤ k) : 100 * k ≤ 2 ^ (5 * k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    calc 100 * (m + 1) = 100 * m + 100 := by ring
      _ ≤ 2 ^ (5 * m) + 2 ^ (5 * m) := by
        have h1 : 100 ≤ 2 ^ (5 * m) := le_trans (by omega) ih
        omega
      _ ≤ 2 ^ (5 * m) * 32 := by omega
      _ = 2 ^ (5 * (m + 1)) := by ring

private lemma two_pow_ge_250_mul (k : ℕ) (hk : 15 ≤ k) : 250 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    calc 250 * (m + 1) = 250 * m + 250 := by ring
      _ ≤ 2 ^ m + 2 ^ m := by
        have h1 : 250 ≤ 2 ^ m := le_trans (by omega) ih
        omega
      _ = 2 ^ (m + 1) := by ring

private lemma primeCounting_lower_bound {n k : ℕ} (hk : 15 ≤ k)
    (hn_lo : 2 ^ (5 * k) ≤ n) (hn_hi : n + 1 ≤ 2 ^ (6 * k)) :
    (n : ℝ) / (10 * k) ≤ (Nat.primeCounting n : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ 2 ^ (5 * k) := Nat.one_le_two_pow
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans this hn_lo)
  have hpsi_ge : (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) ≤ Chebyshev.psi (n : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Chebyshev.psi_ge n
  have hpsi_le : Chebyshev.psi (n : ℝ) ≤ (Nat.primeCounting n : ℝ) * Real.log (n : ℝ) :=
    Chebyshev.psi_le_primeCounting_mul_log n
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ 6 * (k : ℝ) := by
    have h1 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (6 * k) := by exact_mod_cast hn_hi
    calc Real.log ((n : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (6 * k)) :=
          Real.log_le_log (by positivity) h1
      _ = (6 * k : ℕ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ (6 * k : ℕ) * 1 := by gcongr
      _ = 6 * (k : ℝ) := by push_cast; ring
  have hlog_n : Real.log (n : ℝ) ≤ 6 * (k : ℝ) := by
    calc Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
          Real.log_le_log hn_pos (by linarith)
      _ ≤ 6 * (k : ℝ) := hlog_n1
  have h100k_le_n : (100 * k : ℝ) ≤ n := by
    have := le_trans (two_pow_five_mul_ge k hk) hn_lo
    exact_mod_cast this
  have hnum : (6 / 10 : ℝ) * n ≤ (Nat.primeCounting n : ℝ) * (6 * k) := by
    have hpi_nonneg : (0 : ℝ) ≤ (Nat.primeCounting n : ℝ) := Nat.cast_nonneg _
    have h1 : (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) ≤
        (Nat.primeCounting n : ℝ) * Real.log n := le_trans hpsi_ge hpsi_le
    have h2 : (Nat.primeCounting n : ℝ) * Real.log n ≤ (Nat.primeCounting n : ℝ) * (6 * k) :=
      mul_le_mul_of_nonneg_left hlog_n hpi_nonneg
    nlinarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 10 * k)]
  nlinarith

/-! ### Piece 2: Unboundedness of `∏_{p ∈ P} p / (p - 1)` for primes `p ≡ 3 [MOD 4]` -/

private def chi4 (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

private lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have h : (a * b) % 4 = (a % 4 * (b % 4)) % 4 := Nat.mul_mod a b 4
  rw [h]
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> norm_num

private lemma chi4_one : chi4 1 = 1 := by simp [chi4]

private lemma chi4_pow (a k : ℕ) : chi4 (a ^ k) = (chi4 a) ^ k := by
  induction k with
  | zero => simp [chi4_one]
  | succ k ih => rw [pow_succ, chi4_mul, ih, pow_succ]

private lemma chi4_odd_val (j : ℕ) : chi4 (2 * j + 1) = (-1 : ℝ) ^ j := by
  unfold chi4
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h : (2 * (m + m) + 1) % 4 = 1 := by omega
    rw [h, ite_eq_left rfl]
    simp [← two_mul, pow_mul]
  · have h1 : (2 * (2 * m + 1) + 1) % 4 = 3 := by omega
    rw [h1]
    simp [pow_add, pow_mul]

private lemma sum_alt_odd_rpow_le_one (r : ℕ) {s : ℝ} (hs : 0 < s) :
    ∑ j ∈ Finset.range r, (-1 : ℝ) ^ j * ((2 * j + 1 : ℕ) : ℝ) ^ (-s) ≤ 1 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · cases m with
        | zero =>
          have h0 : ((2 * 0 + 1 : ℕ) : ℝ) ^ (-s) = 1 := by norm_num
          simp only [pow_zero, one_mul, pow_one, neg_one_mul, Finset.sum_range_zero, zero_add]
          have h3 : (0 : ℝ) ≤ ((2 * 1 + 1 : ℕ) : ℝ) ^ (-s) := by positivity
          linarith
        | succ m' =>
          have hih2 := ih (2 * m' + 1) (by omega)
          have hsplit : ∑ j ∈ Finset.range (m' + 1 + (m' + 1)),
              (-1 : ℝ) ^ j * ((2 * j + 1 : ℕ) : ℝ) ^ (-s) =
            (∑ j ∈ Finset.range (2 * m' + 1),
              (-1 : ℝ) ^ j * ((2 * j + 1 : ℕ) : ℝ) ^ (-s)) +
            (-1 : ℝ) ^ (2 * m' + 1) * ((2 * (2 * m' + 1) + 1 : ℕ) : ℝ) ^ (-s) := by
            have : m' + 1 + (m' + 1) = (2 * m' + 1) + 1 := by omega
            rw [this, Finset.sum_range_succ]
          rw [hsplit]
          have hsign1 : (-1 : ℝ) ^ (2 * m' + 1) = -1 := by simp [pow_add, pow_mul]
          have hsign2 : (-1 : ℝ) ^ (m' + 1 + (m' + 1)) = 1 := by
            have : m' + 1 + (m' + 1) = 2 * (m' + 1) := by omega
            rw [this, pow_mul]; norm_num
          have hsign3 : (-1 : ℝ) ^ (m' + 1 + (m' + 1) + 1) = -1 := by
            rw [pow_succ, hsign2]; norm_num
          rw [hsign1, hsign2, hsign3]
          have hdec : ((2 * (m' + 1 + (m' + 1)) + 1 : ℕ) : ℝ) ^ (-s) ≤
              ((2 * (2 * m' + 1) + 1 : ℕ) : ℝ) ^ (-s) := by
            apply Real.rpow_le_rpow_of_nonpos (by positivity)
            · exact_mod_cast (by omega : 2 * (2 * m' + 1) + 1 ≤ 2 * (m' + 1 + (m' + 1)) + 1)
            · linarith
          have hpos : (0 : ℝ) ≤ ((2 * (m' + 1 + (m' + 1) + 1) + 1 : ℕ) : ℝ) ^ (-s) := by
            positivity
          linarith
      · have hih := ih (2 * m + 1) (by omega)
        have hsign1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
        have hsign2 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
          rw [pow_succ, hsign1]; norm_num
        rw [hsign1, hsign2]
        have hdec : ((2 * (2 * m + 1 + 1) + 1 : ℕ) : ℝ) ^ (-s) ≤
            ((2 * (2 * m + 1) + 1 : ℕ) : ℝ) ^ (-s) := by
          apply Real.rpow_le_rpow_of_nonpos (by positivity)
          · exact_mod_cast (by omega : 2 * (2 * m + 1) + 1 ≤ 2 * (2 * m + 1 + 1) + 1)
          · linarith
        linarith

private lemma sum_chi4_odd_le_one (N : ℕ) {s : ℝ} (hs : 0 < s) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m % 2 = 1), chi4 m * (m : ℝ) ^ (-s) ≤ 1 := by
  have hbij : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m % 2 = 1), chi4 m * (m : ℝ) ^ (-s) =
      ∑ j ∈ Finset.range ((N + 1) / 2), (-1 : ℝ) ^ j * ((2 * j + 1 : ℕ) : ℝ) ^ (-s) := by
    refine Finset.sum_nbij (fun m => m / 2) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
      omega
    · intro m1 hm1 m2 hm2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm1 hm2
      dsimp only at heq
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨2 * j + 1, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have hm_eq : 2 * (m / 2) + 1 = m := by omega
      nth_rw 1 [← hm_eq]
      rw [chi4_odd_val, hm_eq]
  rw [hbij]
  exact sum_alt_odd_rpow_le_one ((N + 1) / 2) hs

private def evalExp (S : Finset ℕ) (e : ∀ p ∈ S, ℕ) : ℕ :=
  ∏ p ∈ S.attach, p.1 ^ e p.1 p.2

private lemma evalExp_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (e : ∀ p ∈ S, ℕ) :
    0 < evalExp S e := by
  unfold evalExp
  refine Finset.prod_pos fun p _ => pow_pos (hS p.1 p.2).pos _

private lemma evalExp_factorization {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (e : ∀ p ∈ S, ℕ) (q : ℕ) :
    (evalExp S e).factorization q = if hq : q ∈ S then e q hq else 0 := by
  unfold evalExp
  rw [Nat.factorization_prod (fun p _ => pow_ne_zero _ (hS p.1 p.2).ne_zero)]
  simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  split_ifs with hq
  · rw [Finset.sum_eq_single ⟨q, hq⟩]
    · simp [(hS q hq).factorization_self]
    · intro p _ hp
      have hne : p.1 ≠ q := fun h => hp (Subtype.ext h)
      have hndvd : ¬ q ∣ p.1 := fun hdvd => by
        rcases (Nat.dvd_prime (hS p.1 p.2)).mp hdvd with h1 | h2
        · exact (hS q hq).ne_one h1
        · exact hne h2.symm
      simp [Nat.factorization_eq_zero_of_not_dvd hndvd]
    · intro h; exact absurd (Finset.mem_attach S ⟨q, hq⟩) h
  · refine Finset.sum_eq_zero fun p _ => ?_
    have hne : p.1 ≠ q := fun h => hq (h ▸ p.2)
    by_cases hqp : q.Prime
    · have hndvd : ¬ q ∣ p.1 := fun hdvd => by
        rcases (Nat.dvd_prime (hS p.1 p.2)).mp hdvd with h1 | h2
        · exact hqp.ne_one h1
        · exact hne h2.symm
      simp [Nat.factorization_eq_zero_of_not_dvd hndvd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hqp]

private lemma evalExp_inj {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Function.Injective (evalExp S) := by
  intro e1 e2 heq
  funext q hq
  have h1 := evalExp_factorization hS e1 q
  have h2 := evalExp_factorization hS e2 q
  rw [heq] at h1
  simpa [hq] using h1.symm.trans h2

private lemma prod_sum_eq_sum_smooth {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (K : ℕ)
    (f : ℕ → ℝ) (hf1 : f 1 = 1) (hfmul : ∀ a b, 0 < a → 0 < b → f (a * b) = f a * f b) :
    ∏ p ∈ S, (∑ e ∈ Finset.range (K + 1), (f p) ^ e) =
      ∑ m ∈ (S.pi (fun _ => Finset.range (K + 1))).image (evalExp S), f m := by
  have hf_pow : ∀ p, 0 < p → ∀ k : ℕ, f (p ^ k) = (f p) ^ k := by
    intro p hp k
    induction k with
    | zero => simp [hf1]
    | succ k ih => rw [pow_succ, hfmul _ _ (pow_pos hp k) hp, ih, pow_succ]
  have hf_eval : ∀ e : ∀ p ∈ S, ℕ, f (evalExp S e) = ∏ p ∈ S.attach, (f p.1) ^ (e p.1 p.2) := by
    intro e
    unfold evalExp
    have hprod : ∀ (t : Finset {x // x ∈ S}),
        f (∏ p ∈ t, p.1 ^ e p.1 p.2) = ∏ p ∈ t, (f p.1) ^ (e p.1 p.2) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp [hf1]
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, hfmul, hf_pow _ (hS a.1 a.2).pos, ih]
        · exact pow_pos (hS a.1 a.2).pos _
        · exact Finset.prod_pos fun p _ => pow_pos (hS p.1 p.2).pos _
    exact hprod S.attach
  rw [Finset.prod_sum]
  rw [Finset.sum_image (fun e1 _ e2 _ h => evalExp_inj hS h)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hf_eval e]

private lemma mem_smooth_of_primeFactors {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {K m : ℕ} (hm : 1 ≤ m) (hpf : ∀ p ∈ m.primeFactors, p ∈ S)
    (hexp : ∀ p ∈ S, m.factorization p ≤ K) :
    m ∈ (S.pi (fun _ => Finset.range (K + 1))).image (evalExp S) := by
  rw [Finset.mem_image]
  refine ⟨fun p _ => m.factorization p, ?_, ?_⟩
  · rw [Finset.mem_pi]
    intro p hp
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hexp p hp)
  · have hm0 : m ≠ 0 := by omega
    apply Nat.eq_of_factorization_eq (evalExp_pos hS _).ne' hm0
    intro q
    rw [evalExp_factorization hS]
    split_ifs with hq
    · rfl
    · symm
      by_contra hne
      have hmem : q ∈ m.primeFactors :=
        Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne
      exact hq (hpf q hmem)

private lemma exists_primes_mod4_eq3_prod_gt (C : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 3) ∧
      C < ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) := by
  by_contra h_all
  push Not at h_all
  set B : ℝ := max C 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hB_bound : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 3) →
      ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) ≤ B :=
    fun P hP => le_trans (h_all P hP) (le_max_left C 1)
  -- Step 1: Pick M0 ≥ 2 with ∑_{m=1}^{M0} 1/m > 8 * B^2
  have hharm := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [Filter.tendsto_atTop_atTop] at hharm
  obtain ⟨M0', hM0'⟩ := hharm (8 * B ^ 2 + 1)
  set M0 : ℕ := max M0' 2
  have hM0_sum : 8 * B ^ 2 < ∑ m ∈ Finset.Icc 1 M0, ((m : ℝ)⁻¹) := by
    have h1 : 8 * B ^ 2 + 1 ≤ ∑ i ∈ Finset.range M0, ((i : ℝ) + 1)⁻¹ := by
      simpa only [one_div] using hM0' M0 (le_max_left M0' 2)
    have h2 : ∑ i ∈ Finset.range M0, ((i : ℝ) + 1)⁻¹ = ∑ m ∈ Finset.Icc 1 M0, ((m : ℝ)⁻¹) := by
      refine Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
      · intro i1 _ i2 _ h; dsimp only at h; omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro i _; push_cast; rfl
    linarith
  -- Step 2: By continuity at s = 1, pick s > 1 such that ∑_{m=1}^{M0} m^(-s) > 4 * B^2
  have hcont : Continuous (fun s : ℝ => ∑ m ∈ Finset.Icc 1 M0, (m : ℝ) ^ (-s)) := by
    refine continuous_finsetSum _ fun m hm => ?_
    have hm_pos : (0 : ℝ) < m := by
      simp only [Finset.mem_Icc] at hm; exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hm.1
    exact (Real.continuous_const_rpow hm_pos.ne').comp continuous_neg
  have hval1 : (∑ m ∈ Finset.Icc 1 M0, (m : ℝ) ^ (-(1 : ℝ))) =
      ∑ m ∈ Finset.Icc 1 M0, ((m : ℝ)⁻¹) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Real.rpow_neg_one]
  have hnhds : ∀ᶠ s in nhds (1 : ℝ), 4 * B ^ 2 < ∑ m ∈ Finset.Icc 1 M0, (m : ℝ) ^ (-s) := by
    have hgt : 4 * B ^ 2 < (fun s : ℝ => ∑ m ∈ Finset.Icc 1 M0, (m : ℝ) ^ (-s)) 1 := by
      dsimp only; rw [hval1]; nlinarith [sq_nonneg B]
    exact hcont.continuousAt.eventually (Ioi_mem_nhds hgt)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨ε, hε_pos, hε⟩ := hnhds
  set s : ℝ := 1 + ε / 2
  have hs_gt1 : 1 < s := by dsimp only [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hs_sum : 4 * B ^ 2 < ∑ m ∈ Finset.Icc 1 M0, (m : ℝ) ^ (-s) := by
    apply hε
    rw [Real.dist_eq]
    have : s - 1 = ε / 2 := by ring
    rw [this, abs_of_pos (half_pos hε_pos)]
    linarith
  -- Step 3: Using summability of m^(-s), choose N ≥ M0 so tail sum outside range (N+1) is ≤ 1
  have hsumm : Summable (fun m : ℕ => (m : ℝ) ^ (-s)) := by
    have h := Real.summable_nat_rpow_inv.mpr hs_gt1
    refine h.congr fun m => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg m)]
  have htend := hsumm.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N0, hN0⟩ := htend 1 zero_lt_one
  set N : ℕ := max (max N0 M0) 2
  have hM0_le_N : M0 ≤ N := le_trans (le_max_right N0 M0) (le_max_left _ 2)
  have htail : ∀ F : Finset ℕ, (∀ m ∈ F, N < m) → ∑ m ∈ F, (m : ℝ) ^ (-s) ≤ 1 := by
    intro F hF
    have hdisj : Disjoint (Finset.range (N + 1)) F := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_range] at hm1
      have := hF m hm2
      omega
    have hle_tsum : ∑ m ∈ Finset.range (N + 1), (m : ℝ) ^ (-s) + ∑ m ∈ F, (m : ℝ) ^ (-s) ≤
        ∑' m : ℕ, (m : ℝ) ^ (-s) := by
      rw [← Finset.sum_union hdisj]
      exact hsumm.sum_le_tsum _ (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)
    have hclose := hN0 (N + 1) (by omega)
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  -- Step 4: Define finite prime sets PN and PN_odd
  set PN : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
  set PN_odd : Finset ℕ := PN.filter (fun p => p ≠ 2)
  have hPN_prime : ∀ p ∈ PN, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hPN_odd_prime : ∀ p ∈ PN_odd, p.Prime := fun p hp => hPN_prime p (Finset.mem_filter.mp hp).1
  set ZN : ℝ := ∏ p ∈ PN, (1 - (p : ℝ) ^ (-s))⁻¹
  set LN : ℝ := ∏ p ∈ PN_odd, (1 - chi4 p * (p : ℝ) ^ (-s))⁻¹
  -- Step 5: Lower bound ∑_{m=1}^{M0} m^(-s) ≤ ZN
  have hZ_lower : ∑ m ∈ Finset.Icc 1 M0, (m : ℝ) ^ (-s) ≤ ZN := by
    have hK_le : ∏ p ∈ PN, (∑ e ∈ Finset.range (M0 + 1), ((p : ℝ) ^ (-s)) ^ e) ≤ ZN := by
      unfold ZN
      gcongr with p hp
      have hp_prime := hPN_prime p hp
      have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
      have hr_lt1 : (p : ℝ) ^ (-s) < 1 := by
        rw [Real.rpow_neg (Nat.cast_nonneg p)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 hs_pos)
      have hr_nonneg : 0 ≤ (p : ℝ) ^ (-s) := by positivity
      calc ∑ e ∈ Finset.range (M0 + 1), ((p : ℝ) ^ (-s)) ^ e
          ≤ ∑' e : ℕ, ((p : ℝ) ^ (-s)) ^ e :=
            (summable_geometric_of_lt_one hr_nonneg hr_lt1).sum_le_tsum _
              (fun _ _ => pow_nonneg hr_nonneg _)
        _ = (1 - (p : ℝ) ^ (-s))⁻¹ := tsum_geometric_of_lt_one hr_nonneg hr_lt1
    refine le_trans ?_ hK_le
    rw [prod_sum_eq_sum_smooth hPN_prime M0 (fun m => (m : ℝ) ^ (-s)) (by simp)
      (fun a b _ _ => by rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)])]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => by positivity)
    intro m hm
    simp only [Finset.mem_Icc] at hm
    refine mem_smooth_of_primeFactors hPN_prime hm.1 ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_le := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨⟨hp_prime.one_le, le_trans hp_le (le_trans hm.2 hM0_le_N)⟩, hp_prime⟩
    · intro p _
      exact le_trans (Nat.le_of_lt (Nat.factorization_lt p (by omega))) hm.2
  -- Step 6: Ratio bound ZN ≤ 2 * B^2 * LN
  have hLN_pos : 0 < LN := by
    refine Finset.prod_pos fun p hp => ?_
    have hp_prime := hPN_odd_prime p hp
    have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
    have hr_lt1 : (p : ℝ) ^ (-s) < 1 := by
      rw [Real.rpow_neg (Nat.cast_nonneg p)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 hs_pos)
    have hchi : |chi4 p| ≤ 1 := by unfold chi4; split_ifs <;> norm_num
    have hprod_lt1 : chi4 p * (p : ℝ) ^ (-s) < 1 := by
      calc chi4 p * (p : ℝ) ^ (-s) ≤ |chi4 p| * (p : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ 1 * (p : ℝ) ^ (-s) := mul_le_mul_of_nonneg_right hchi (by positivity)
        _ < 1 := by linarith
    exact inv_pos.mpr (by linarith)
  have hZ_ratio : ZN ≤ 2 * B ^ 2 * LN := by
    have h2_mem : 2 ∈ PN := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, le_max_right _ 2⟩, Nat.prime_two⟩
    have hPN_split : PN = insert 2 PN_odd := by
      ext p
      simp only [PN_odd, Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hp; by_cases h : p = 2 <;> [exact Or.inl h; exact Or.inr ⟨hp, h⟩]
      · rintro (rfl | ⟨hp, _⟩) <;> [exact h2_mem; exact hp]
    have h2_not_mem : 2 ∉ PN_odd := by simp [PN_odd]
    have hZ_split : ZN = (1 - (2 : ℝ) ^ (-s))⁻¹ * ∏ p ∈ PN_odd, (1 - (p : ℝ) ^ (-s))⁻¹ := by
      change ∏ p ∈ PN, (1 - (p : ℝ) ^ (-s))⁻¹ = _
      rw [hPN_split, Finset.prod_insert h2_not_mem]
      norm_cast
    have h2_le : (1 - (2 : ℝ) ^ (-s))⁻¹ ≤ 2 := by
      have h2r : (2 : ℝ) ^ (-s) ≤ (2 : ℝ)⁻¹ := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ s :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_gt1.le
        rw [Real.rpow_one] at h1
        exact inv_anti₀ (by norm_num) h1
      have hpos : 0 < 1 - (2 : ℝ) ^ (-s) := by linarith
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    set P3 : Finset ℕ := PN_odd.filter (fun p => p % 4 = 3)
    have hP3_prop : ∀ p ∈ P3, p.Prime ∧ p % 4 = 3 := fun p hp =>
      ⟨hPN_odd_prime p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
    have hB3 : ∏ p ∈ P3, (p : ℝ) / ((p : ℝ) - 1) ≤ B := hB_bound P3 hP3_prop
    have hodd_le : ∏ p ∈ PN_odd, (1 - (p : ℝ) ^ (-s))⁻¹ ≤
        (∏ p ∈ P3, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) * LN := by
      have h1 : (∏ p ∈ P3, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) =
          ∏ p ∈ PN_odd, (if p % 4 = 3 then ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 else 1) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      rw [h1, ← Finset.prod_mul_distrib]
      have h_nn_odd : ∀ p ∈ PN_odd, 0 ≤ (1 - (p : ℝ) ^ (-s))⁻¹ := by
        intro p hp
        have hp_prime := hPN_odd_prime p hp
        have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
        have hr_lt1 : (p : ℝ) ^ (-s) < 1 := by
          rw [Real.rpow_neg (Nat.cast_nonneg p)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 hs_pos)
        exact inv_nonneg.mpr (by linarith)
      have h_le_odd : ∀ p ∈ PN_odd, (1 - (p : ℝ) ^ (-s))⁻¹ ≤
          (if p % 4 = 3 then ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 else 1) *
            (1 - chi4 p * (p : ℝ) ^ (-s))⁻¹ := by
        intro p hp
        have hp_prime := hPN_odd_prime p hp
        have hp_ne2 : p ≠ 2 := (Finset.mem_filter.mp hp).2
        have hp_odd : p % 2 = 1 := hp_prime.odd_of_ne_two hp_ne2 |> Nat.odd_iff.mp
        have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hp_mod4 with h1 | h3
        · have hne3 : ¬ (p % 4 = 3) := by omega
          rw [ite_eq_right hne3, one_mul]
          unfold chi4
          rw [ite_eq_left h1, one_mul]
        · rw [ite_eq_left h3]
          have hchi : chi4 p = -1 := by unfold chi4; rw [ite_eq_right (by omega), ite_eq_left h3]
          rw [hchi, neg_one_mul, sub_neg_eq_add]
          have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
          have hr_pos : 0 < (p : ℝ) ^ (-s) := by positivity
          have hr_le : (p : ℝ) ^ (-s) ≤ (p : ℝ)⁻¹ := by
            rw [Real.rpow_neg (Nat.cast_nonneg p)]
            have hpow : (p : ℝ) ^ (1 : ℝ) ≤ (p : ℝ) ^ s :=
              Real.rpow_le_rpow_of_exponent_le hp_gt1.le hs_gt1.le
            rw [Real.rpow_one] at hpow
            exact inv_anti₀ (by positivity) hpow
          have hr_lt1 : (p : ℝ) ^ (-s) < 1 := lt_of_le_of_lt hr_le (inv_lt_one_of_one_lt₀ hp_gt1)
          have hsub_pos : 0 < 1 - (p : ℝ) ^ (-s) := by linarith
          have hadd_pos : 0 < 1 + (p : ℝ) ^ (-s) := by linarith
          have hp_sub_pos : 0 < (p : ℝ) - 1 := by linarith
          have hstep1 : (1 - (p : ℝ) ^ (-s))⁻¹ ≤ (1 - (p : ℝ) ^ (-s))⁻¹ ^ 2 * (1 + (p : ℝ) ^ (-s))⁻¹ := by
            -- Equivalent to (1 + r) * (1 - r) ≤ 1, i.e., 1 - r^2 ≤ 1!
            have hprod : (1 - (p : ℝ) ^ (-s)) * (1 + (p : ℝ) ^ (-s)) ≤ 1 := by nlinarith
            calc (1 - (p : ℝ) ^ (-s))⁻¹
                = (1 - (p : ℝ) ^ (-s))⁻¹ ^ 2 * (1 - (p : ℝ) ^ (-s)) := by field_simp
              _ ≤ (1 - (p : ℝ) ^ (-s))⁻¹ ^ 2 * (1 + (p : ℝ) ^ (-s))⁻¹ := by
                gcongr
                rw [← one_div, le_div_iff₀ hadd_pos]
                linarith
          have hstep2 : (1 - (p : ℝ) ^ (-s))⁻¹ ≤ (p : ℝ) / ((p : ℝ) - 1) := by
            have heq : (p : ℝ) / ((p : ℝ) - 1) = (1 - (p : ℝ)⁻¹)⁻¹ := by
              field_simp
            rw [heq]
            exact inv_anti₀ (by
              have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
              linarith) (by linarith)
          calc (1 - (p : ℝ) ^ (-s))⁻¹
              ≤ (1 - (p : ℝ) ^ (-s))⁻¹ ^ 2 * (1 + (p : ℝ) ^ (-s))⁻¹ := hstep1
            _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (1 + (p : ℝ) ^ (-s))⁻¹ := by
              gcongr
      have h_prod_sub : ∀ S : Finset ℕ, (∀ q ∈ S, q ∈ PN_odd) →
          ∏ q ∈ S, (1 - (q : ℝ) ^ (-s))⁻¹ ≤
          ∏ q ∈ S, (if q % 4 = 3 then ((q : ℝ) / ((q : ℝ) - 1)) ^ 2 else 1) *
            (1 - chi4 q * (q : ℝ) ^ (-s))⁻¹ := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => simp
        | @insert q S hq ih =>
          rw [Finset.prod_insert hq, Finset.prod_insert hq]
          have hq_mem : q ∈ PN_odd := hS q (Finset.mem_insert_self q S)
          have hS_sub : ∀ r ∈ S, r ∈ PN_odd := fun r hr => hS r (Finset.mem_insert_of_mem hr)
          exact mul_le_mul (h_le_odd q hq_mem) (ih hS_sub)
            (Finset.prod_nonneg fun r hr => h_nn_odd r (hS_sub r hr))
            (le_trans (h_nn_odd q hq_mem) (h_le_odd q hq_mem))
      exact h_prod_sub PN_odd fun _ h => h
    have hP3_sq : (∏ p ∈ P3, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) ≤ B ^ 2 := by
      rw [Finset.prod_pow]
      have hnonneg : 0 ≤ ∏ p ∈ P3, (p : ℝ) / ((p : ℝ) - 1) :=
        Finset.prod_nonneg fun p hp => by
          have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (hP3_prop p hp).1.one_lt
          exact div_nonneg (by linarith) (by linarith)
      exact pow_le_pow_left₀ hnonneg hB3 2
    rw [hZ_split]
    have hodd_nonneg : 0 ≤ ∏ p ∈ PN_odd, (1 - (p : ℝ) ^ (-s))⁻¹ :=
      Finset.prod_nonneg fun p hp => by
        have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (hPN_odd_prime p hp).one_lt
        have hr_lt1 : (p : ℝ) ^ (-s) < 1 := by
          rw [Real.rpow_neg (Nat.cast_nonneg p)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 hs_pos)
        exact inv_nonneg.mpr (by linarith)
    calc (1 - (2 : ℝ) ^ (-s))⁻¹ * ∏ p ∈ PN_odd, (1 - (p : ℝ) ^ (-s))⁻¹
        ≤ 2 * ((∏ p ∈ P3, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) * LN) :=
          mul_le_mul h2_le hodd_le hodd_nonneg (by norm_num)
      _ ≤ 2 * (B ^ 2 * LN) := by gcongr
      _ = 2 * B ^ 2 * LN := by ring
  -- Step 7: Upper bound LN ≤ 2 via finite truncations K ≥ N and K → ∞
  have hLN_le : LN ≤ 2 := by
    have hL_trunc_le : ∀ K : ℕ, N ≤ K →
        ∏ p ∈ PN_odd, (∑ e ∈ Finset.range (K + 1), (chi4 p * (p : ℝ) ^ (-s)) ^ e) ≤ 2 := by
      intro K hK
      have hf_mul : ∀ a b, 0 < a → 0 < b →
          chi4 (a * b) * ((a * b : ℕ) : ℝ) ^ (-s) =
            (chi4 a * (a : ℝ) ^ (-s)) * (chi4 b * (b : ℝ) ^ (-s)) := by
        intro a b _ _
        rw [chi4_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
        ring
      rw [prod_sum_eq_sum_smooth hPN_odd_prime K (fun m => chi4 m * (m : ℝ) ^ (-s))
        (by simp [chi4_one]) hf_mul]
      set T := (PN_odd.pi (fun _ => Finset.range (K + 1))).image (evalExp PN_odd)
      rw [← Finset.sum_filter_add_sum_filter_not T (fun m => m ≤ N)]
      have hT_le : T.filter (fun m => m ≤ N) = (Finset.Icc 1 N).filter (fun m => m % 2 = 1) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hmT, hmN⟩
          rw [Finset.mem_image] at hmT
          obtain ⟨e, _, rfl⟩ := hmT
          refine ⟨⟨evalExp_pos hPN_odd_prime e, hmN⟩, ?_⟩
          -- Product of odd prime powers is odd
          have hodd : Odd (evalExp PN_odd e) := by
            unfold evalExp
            refine Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one fun p _ => ?_
            exact Odd.pow ((hPN_odd_prime p.1 p.2).odd_of_ne_two (Finset.mem_filter.mp p.2).2)
          exact Nat.odd_iff.mp hodd
        · rintro ⟨⟨hm1, hmN⟩, hm_odd⟩
          refine ⟨mem_smooth_of_primeFactors hPN_odd_prime hm1 ?_ ?_, hmN⟩
          · intro p hp
            rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
            have hp_prime := Nat.prime_of_mem_primeFactors hp
            have hp_dvd := Nat.dvd_of_mem_primeFactors hp
            have hp_le := Nat.le_of_dvd (by omega) hp_dvd
            have hp_ne2 : p ≠ 2 := by
              rintro rfl
              omega
            exact ⟨⟨⟨hp_prime.one_le, le_trans hp_le hmN⟩, hp_prime⟩, hp_ne2⟩
          · intro p _
            exact le_trans (Nat.le_of_lt (Nat.factorization_lt p (by omega))) (le_trans hmN hK)
      have hpart1 : ∑ m ∈ T.filter (fun m => m ≤ N), chi4 m * (m : ℝ) ^ (-s) ≤ 1 := by
        rw [hT_le]
        exact sum_chi4_odd_le_one N hs_pos
      have hpart2 : ∑ m ∈ T.filter (fun m => ¬ m ≤ N), chi4 m * (m : ℝ) ^ (-s) ≤ 1 := by
        calc ∑ m ∈ T.filter (fun m => ¬ m ≤ N), chi4 m * (m : ℝ) ^ (-s)
            ≤ ∑ m ∈ T.filter (fun m => ¬ m ≤ N), (m : ℝ) ^ (-s) := by
              refine Finset.sum_le_sum fun m _ => ?_
              have hchi : chi4 m ≤ 1 := by unfold chi4; split_ifs <;> norm_num
              calc chi4 m * (m : ℝ) ^ (-s) ≤ 1 * (m : ℝ) ^ (-s) :=
                    mul_le_mul_of_nonneg_right hchi (by positivity)
                _ = (m : ℝ) ^ (-s) := one_mul _
          _ ≤ 1 := htail _ fun m hm => by
            simp only [Finset.mem_filter] at hm; omega
      linarith
    have hL_tend : Filter.Tendsto
        (fun K : ℕ => ∏ p ∈ PN_odd, (∑ e ∈ Finset.range (K + 1), (chi4 p * (p : ℝ) ^ (-s)) ^ e))
        Filter.atTop (nhds LN) := by
      refine tendsto_finsetProd PN_odd fun p hp => ?_
      have hp_prime := hPN_odd_prime p hp
      have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
      have hr_lt1 : (p : ℝ) ^ (-s) < 1 := by
        rw [Real.rpow_neg (Nat.cast_nonneg p)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp_gt1 hs_pos)
      have habs : |chi4 p * (p : ℝ) ^ (-s)| < 1 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) ^ (-s))]
        have hchi : |chi4 p| ≤ 1 := by unfold chi4; split_ifs <;> norm_num
        calc |chi4 p| * (p : ℝ) ^ (-s) ≤ 1 * (p : ℝ) ^ (-s) :=
              mul_le_mul_of_nonneg_right hchi (by positivity)
          _ < 1 := by linarith
      have hhas := hasSum_geometric_of_abs_lt_one habs
      exact (hhas.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    exact le_of_tendsto hL_tend (Filter.eventually_atTop.mpr ⟨N, hL_trunc_le⟩)
  -- Final contradiction: 4 * B^2 < ∑ m^(-s) ≤ ZN ≤ 2 * B^2 * LN ≤ 4 * B^2
  have hfinal : 4 * B ^ 2 < 4 * B ^ 2 := by
    calc 4 * B ^ 2 < ∑ m ∈ Finset.Icc 1 M0, (m : ℝ) ^ (-s) := hs_sum
      _ ≤ ZN := hZ_lower
      _ ≤ 2 * B ^ 2 * LN := hZ_ratio
      _ ≤ 2 * B ^ 2 * 2 := by gcongr
      _ = 4 * B ^ 2 := by ring
  exact lt_irrefl _ hfinal

/-! ### Piece 3: Selberg Sieve Upper Bound -/

private def siftPrimes (P : Finset ℕ) (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun p => p.Prime ∧ (p = 2 ∨ p % 4 = 1 ∨ p ∈ P))

private lemma prod_primes_squarefree {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (ha_prime.coprime_iff_not_dvd).mpr fun hdvd =>
        ha (((Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime p hp)).mp hdvd) ▸ hp)
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_prime.squarefree, ih hs_prime⟩

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hs_ne : ∏ p ∈ s, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hs_prime p hp).ne_zero
    rw [Nat.primeFactors_mul ha_prime.ne_zero hs_ne, ha_prime.primeFactors, ih hs_prime]
    ext x
    simp

private noncomputable def nuFn : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => if p % 4 = 1 then (2 : ℝ) / p else (1 : ℝ) / p)

private lemma nuFn_isMultiplicative : nuFn.IsMultiplicative := by
  unfold nuFn
  arith_mult

private lemma nuFn_apply_prime {p : ℕ} (hp : p.Prime) :
    nuFn p = if p % 4 = 1 then (2 : ℝ) / p else (1 : ℝ) / p := by
  unfold nuFn
  rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]

private noncomputable def mkSieve (P : Finset ℕ) (z n : ℕ) : BoundingSieve where
  support := (Finset.range n).image (fun x => n ^ 2 + x ^ 2)
  prodPrimes := ∏ p ∈ siftPrimes P z, p
  prodPrimes_squarefree := prod_primes_squarefree fun p hp => (Finset.mem_filter.mp hp).2.1
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (n : ℝ)
  nu := nuFn
  nu_mult := nuFn_isMultiplicative
  nu_pos_of_prime := fun p hp _ => by
    rw [nuFn_apply_prime hp]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    split_ifs <;> positivity
  nu_lt_one_of_prime := fun p hp _ => by
    rw [nuFn_apply_prime hp]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    split_ifs with h1
    · have hp5 : 5 ≤ p := by
        have h2 := hp.two_le
        by_contra hlt
        push Not at hlt
        interval_cases p
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd hp (by decide)
      rw [div_lt_one hp_pos]
      exact_mod_cast (by omega : 2 < p)
    · rw [div_lt_one hp_pos]
      exact_mod_cast hp.one_lt

private def cardSol (n m : ℕ) [NeZero m] : ℕ :=
  ((Finset.univ : Finset (ZMod m)).filter (fun x => (n : ZMod m) ^ 2 + x ^ 2 = 0)).card

private lemma cardSol_mul_of_coprime (n a b : ℕ) [NeZero a] [NeZero b] (hcop : a.Coprime b) :
    haveI : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
    cardSol n (a * b) = cardSol n a * cardSol n b := by
  have : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  unfold cardSol
  rw [← Finset.card_product]
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
  refine Finset.card_nbij (fun x => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product] at hx ⊢
    have hmap : e ((n : ZMod (a * b)) ^ 2 + x ^ 2) = 0 := by rw [hx, _root_.map_zero]
    rw [map_add, map_pow, map_pow, map_natCast] at hmap
    exact ⟨congr_arg Prod.fst hmap, congr_arg Prod.snd hmap⟩
  · intro x1 _ x2 _ h
    exact e.injective h
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    rw [map_add, map_pow, map_pow, map_natCast, _root_.map_zero, e.apply_symm_apply]
    exact Prod.ext hy.1 hy.2

private lemma cardSol_prime {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 3)
    {z n p : ℕ} (h2n : 2 ∣ n) (hMn : (∏ q ∈ P, q) ∣ n)
    (h1n : ∀ q, q.Prime → q % 4 = 1 → ¬ q ∣ n)
    (hp : p ∈ siftPrimes P z) [NeZero p] :
    cardSol n p = if p % 4 = 1 then 2 else 1 := by
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2.1
  have hp_case : p = 2 ∨ p % 4 = 1 ∨ p ∈ P := (Finset.mem_filter.mp hp).2.2
  have : Fact p.Prime := ⟨hp_prime⟩
  unfold cardSol
  rcases hp_case with rfl | h1 | hpP
  · have hne1 : ¬ (2 % 4 = 1) := by decide
    rw [ite_eq_right hne1]
    have hn0 : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr h2n
    have hfilt : (Finset.univ : Finset (ZMod 2)).filter (fun x => (n : ZMod 2) ^ 2 + x ^ 2 = 0) =
        {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hn0,
        zero_pow (by norm_num : 2 ≠ 0), zero_add, sq_eq_zero_iff]
    rw [hfilt, Finset.card_singleton]
  · rw [ite_eq_left h1]
    have hndvd : ¬ p ∣ n := h1n p hp_prime h1
    have hn_ne : (n : ZMod p) ≠ 0 := by
      intro h
      exact hndvd ((ZMod.natCast_eq_zero_iff n p).mp h)
    obtain ⟨i, hi_mul⟩ : IsSquare (-1 : ZMod p) :=
      ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have hi : i ^ 2 = -1 := by rw [sq, ← hi_mul]
    have hfilt : (Finset.univ : Finset (ZMod p)).filter (fun x => (n : ZMod p) ^ 2 + x ^ 2 = 0) =
        {i * (n : ZMod p), -(i * (n : ZMod p))} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have h_add : i ^ 2 + 1 = 0 := by rw [hi]; convert neg_add_cancel (1 : ZMod p); congr!
      have hfac : (n : ZMod p) ^ 2 + x ^ 2 = (x - i * (n : ZMod p)) * (x + i * (n : ZMod p)) := by
        have h1 : (x - i * (n : ZMod p)) * (x + i * (n : ZMod p)) =
            (n : ZMod p) ^ 2 + x ^ 2 - (i ^ 2 + 1) * (n : ZMod p) ^ 2 := by ring
        rw [h1, h_add]; ring
      simp only [hfac, _root_.mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]; rfl
    rw [hfilt, Finset.card_pair]
    intro heq
    have h2in : (2 : ZMod p) * (i * (n : ZMod p)) = 0 := by
      calc (2 : ZMod p) * (i * (n : ZMod p))
          = i * (n : ZMod p) + i * (n : ZMod p) := by ring
        _ = i * (n : ZMod p) + -(i * (n : ZMod p)) := by nth_rw 2 [heq]
        _ = 0 := add_neg_cancel _
    have hi_ne : i ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hi
      have h10 : (1 : ZMod p) = 0 := by rw [← neg_neg (1 : ZMod p)]; exact neg_eq_zero.mpr hi.symm
      exact one_ne_zero h10
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      have := hp_prime.two_le
      omega
    rcases _root_.mul_eq_zero.mp h2in with h | h
    · exact h2_ne h
    · rcases _root_.mul_eq_zero.mp h with h | h
      · exact hi_ne h
      · exact hn_ne h
  · have hp3 : p % 4 = 3 := (hP p hpP).2
    have hne1 : ¬ (p % 4 = 1) := by omega
    rw [ite_eq_right hne1]
    have hpdvd : p ∣ n := (Finset.dvd_prod_of_mem id hpP).trans hMn
    have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpdvd
    have hfilt : (Finset.univ : Finset (ZMod p)).filter (fun x => (n : ZMod p) ^ 2 + x ^ 2 = 0) =
        {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hn0,
        zero_pow (by norm_num : 2 ≠ 0), zero_add, sq_eq_zero_iff]
    rw [hfilt, Finset.card_singleton]

private lemma cardSol_eq_mul_nu {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 3)
    {z n d : ℕ} (h2n : 2 ∣ n) (hMn : (∏ q ∈ P, q) ∣ n)
    (h1n : ∀ q, q.Prime → q % 4 = 1 → ¬ q ∣ n)
    (hd : d ∣ (mkSieve P z n).prodPrimes) [NeZero d] :
    (cardSol n d : ℝ) = (d : ℝ) * (mkSieve P z n).nu d := by
  have hd_sq : Squarefree d := (mkSieve P z n).squarefree_of_dvd_prodPrimes hd
  have hsub : d.primeFactors ⊆ siftPrimes P z := by
    intro p hp
    have hpdvd : p ∣ (mkSieve P z n).prodPrimes := (Nat.dvd_of_mem_primeFactors hp).trans hd
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hmem : p ∈ (∏ q ∈ siftPrimes P z, q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hpdvd, (mkSieve P z n).prodPrimes_ne_zero⟩
    rwa [primeFactors_prod_primes (fun q hq => (Finset.mem_filter.mp hq).2.1)] at hmem
  have hd_eq : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sq
  suffices ∀ (S : Finset ℕ) (hS : S ⊆ siftPrimes P z),
      let m := ∏ p ∈ S, p
      haveI : NeZero m := ⟨Finset.prod_ne_zero_iff.mpr fun q hq =>
        ((Finset.mem_filter.mp (hS hq)).2.1).ne_zero⟩
      (cardSol n m : ℝ) = (m : ℝ) * (mkSieve P z n).nu m by
    have h := this d.primeFactors hsub
    dsimp only at h
    have hcard_eq : @cardSol n d _ = @cardSol n (∏ p ∈ d.primeFactors, p)
        ⟨Finset.prod_ne_zero_iff.mpr fun q hq =>
          ((Finset.mem_filter.mp (hsub hq)).2.1).ne_zero⟩ := by
      congr 1; exact hd_eq.symm
    rw [hcard_eq, h, hd_eq]
  intro S
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.prod_empty, Nat.cast_one, one_mul, (mkSieve P z n).nu_mult.map_one]
    have h1 : cardSol n 1 = 1 := by
      unfold cardSol
      rw [Finset.filter_true_of_mem (fun x _ => Subsingleton.elim _ _), Finset.card_univ, ZMod.card]
    rw [h1]
    norm_num
  | insert a s ha ih =>
    intro hS
    have ha_mem : a ∈ siftPrimes P z := hS (Finset.mem_insert_self a s)
    have hs_sub : s ⊆ siftPrimes P z := fun q hq => hS (Finset.mem_insert_of_mem hq)
    have ha_prime : a.Prime := (Finset.mem_filter.mp ha_mem).2.1
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => (Finset.mem_filter.mp (hs_sub hq)).2.1
    have hs_ne : ∏ p ∈ s, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hs_prime q hq).ne_zero
    have : NeZero a := ⟨ha_prime.ne_zero⟩
    have : NeZero (∏ p ∈ s, p) := ⟨hs_ne⟩
    have hcop : a.Coprime (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (ha_prime.coprime_iff_not_dvd).mpr fun hdvd =>
        ha (((Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime q hq)).mp hdvd) ▸ hq)
    have hmul_card := cardSol_mul_of_coprime n a (∏ p ∈ s, p) hcop
    have hprod_eq : ∏ p ∈ insert a s, p = a * ∏ p ∈ s, p := Finset.prod_insert ha
    have hcard_congr : @cardSol n (∏ p ∈ insert a s, p)
        ⟨Finset.prod_ne_zero_iff.mpr fun q hq => ((Finset.mem_filter.mp (hS hq)).2.1).ne_zero⟩ =
        @cardSol n (a * ∏ p ∈ s, p) ⟨mul_ne_zero ha_prime.ne_zero hs_ne⟩ := by
      congr 1
    dsimp only
    rw [hcard_congr, hmul_card, hprod_eq, Nat.cast_mul, Nat.cast_mul,
      (mkSieve P z n).nu_mult.map_mul_of_coprime hcop]
    have ihs := ih hs_sub
    dsimp only at ihs
    rw [ihs]
    have ha_sol : (cardSol n a : ℝ) = (a : ℝ) * (mkSieve P z n).nu a := by
      rw [cardSol_prime hP h2n hMn h1n ha_mem]
      change _ = (a : ℝ) * nuFn a
      rw [nuFn_apply_prime ha_prime]
      have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_prime.ne_zero
      split_ifs <;> (push_cast; field_simp)
    rw [ha_sol]
    ring

private lemma eq_of_ico_mod_eq {d k x1 x2 : ℕ}
    (h1a : k * d ≤ x1) (h1b : x1 < k * d + d)
    (h2a : k * d ≤ x2) (h2b : x2 < k * d + d)
    (hmod : x1 % d = x2 % d) : x1 = x2 := by
  have he1 : (x1 - k * d) % d = x1 % d := by
    have : x1 = (x1 - k * d) + k * d := by omega
    conv_rhs => rw [this]
    rw [Nat.add_mul_mod_self_right]
  have he2 : (x2 - k * d) % d = x2 % d := by
    have : x2 = (x2 - k * d) + k * d := by omega
    conv_rhs => rw [this]
    rw [Nat.add_mul_mod_self_right]
  have hlt1 : x1 - k * d < d := by omega
  have hlt2 : x2 - k * d < d := by omega
  rw [Nat.mod_eq_of_lt hlt1] at he1
  rw [Nat.mod_eq_of_lt hlt2] at he2
  omega

private lemma abs_rem_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 3)
    {z n d : ℕ} (h2n : 2 ∣ n) (hMn : (∏ q ∈ P, q) ∣ n)
    (h1n : ∀ q, q.Prime → q % 4 = 1 → ¬ q ∣ n)
    (hd : d ∣ (mkSieve P z n).prodPrimes) :
    |(mkSieve P z n).rem d| ≤ (d : ℝ) := by
  have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero (mkSieve P z n).prodPrimes_ne_zero hd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
  have : NeZero d := ⟨hd_ne⟩
  have hmult : (mkSieve P z n).multSum d =
      (((Finset.range n).filter (fun x => d ∣ n ^ 2 + x ^ 2)).card : ℝ) := by
    simp only [BoundingSieve.multSum, mkSieve]
    rw [Finset.sum_image (fun x1 _ x2 _ h => by
      have hsq : x1 ^ 2 = x2 ^ 2 := Nat.add_left_cancel h
      nlinarith)]
    rw [Finset.sum_boole]
  have hblock : ∀ j : ℕ,
      ((Finset.Ico (j * d) ((j + 1) * d)).filter (fun x => d ∣ n ^ 2 + x ^ 2)).card =
        cardSol n d := by
    intro j
    unfold cardSol
    refine Finset.card_nbij (fun x => (x : ZMod d)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_univ,
        true_and] at hx ⊢
      have := (ZMod.natCast_eq_zero_iff (n ^ 2 + x ^ 2) d).mpr hx.2
      simpa using this
    · intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
      have hmod : x1 % d = x2 % d := by
        have h1 := congr_arg ZMod.val heq
        simpa [ZMod.val_natCast] using h1
      exact eq_of_ico_mod_eq hx1.1.1 (by linarith [hx1.1.2]) hx2.1.1 (by linarith [hx2.1.2]) hmod
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨j * d + y.val, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by have := y.val_lt; nlinarith⟩, ?_⟩
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        simpa [ZMod.natCast_zmod_val] using hy
      · push_cast
        simp
  set q := n / d
  set r := n % d
  have hr_lt : r < d := Nat.mod_lt n hd_pos
  have hn_eq : n = q * d + r := (Nat.div_add_mod' n d).symm
  have htail_le : ((Finset.Ico (q * d) (q * d + r)).filter (fun x => d ∣ n ^ 2 + x ^ 2)).card ≤
      cardSol n d := by
    unfold cardSol
    refine Finset.card_le_card_of_injOn (fun x => (x : ZMod d)) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_univ,
        true_and] at hx ⊢
      have := (ZMod.natCast_eq_zero_iff (n ^ 2 + x ^ 2) d).mpr hx.2
      simpa using this
    · intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
      have hmod : x1 % d = x2 % d := by
        have h1 := congr_arg ZMod.val heq
        simpa [ZMod.val_natCast] using h1
      exact eq_of_ico_mod_eq hx1.1.1 (by omega) hx2.1.1 (by omega) hmod
  have hpart : ((Finset.range n).filter (fun x => d ∣ n ^ 2 + x ^ 2)).card =
      q * cardSol n d +
        ((Finset.Ico (q * d) (q * d + r)).filter (fun x => d ∣ n ^ 2 + x ^ 2)).card := by
    have hsplit : Finset.range n = Finset.range (q * d) ∪ Finset.Ico (q * d) (q * d + r) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (q * d)) (Finset.Ico (q * d) (q * d + r)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1
    have hblocks : ∀ m : ℕ,
        ((Finset.range (m * d)).filter (fun x => d ∣ n ^ 2 + x ^ 2)).card = m * cardSol n d := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hs : Finset.range ((m + 1) * d) =
            Finset.range (m * d) ∪ Finset.Ico (m * d) ((m + 1) * d) := by
          ext x
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          have : (m + 1) * d = m * d + d := by ring
          omega
        have hd' : Disjoint (Finset.range (m * d)) (Finset.Ico (m * d) ((m + 1) * d)) := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
          omega
        rw [hs, Finset.filter_union, Finset.card_union_of_disjoint
          (hd'.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih, hblock m]
        ring
    exact hblocks q
  have hsol_eq := cardSol_eq_mul_nu hP h2n hMn h1n hd
  have hnu_n : (mkSieve P z n).nu d * (n : ℝ) =
      (q : ℝ) * (cardSol n d : ℝ) + ((r : ℝ) / (d : ℝ)) * (cardSol n d : ℝ) := by
    have hd_r : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
    have hnu_eq : (mkSieve P z n).nu d = (cardSol n d : ℝ) / (d : ℝ) := by
      rw [eq_div_iff hd_r, mul_comm, ← hsol_eq]
    rw [hnu_eq, hn_eq]
    push_cast
    field_simp
  have hcardSol_le_d : (cardSol n d : ℝ) ≤ (d : ℝ) := by
    have h : cardSol n d ≤ d := by
      unfold cardSol
      calc ((Finset.univ : Finset (ZMod d)).filter _).card
          ≤ (Finset.univ : Finset (ZMod d)).card := Finset.card_filter_le _ _
        _ = d := ZMod.card d
    exact_mod_cast h
  have hlo : (q : ℝ) * (cardSol n d : ℝ) ≤ (mkSieve P z n).multSum d := by
    rw [hmult, hpart]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ((Finset.Ico (q * d) (q * d + r)).filter (fun x => d ∣ n ^ 2 + x ^ 2)).card]
  have hhi : (mkSieve P z n).multSum d ≤ (q : ℝ) * (cardSol n d : ℝ) + (cardSol n d : ℝ) := by
    rw [hmult, hpart]
    push_cast
    have : (((Finset.Ico (q * d) (q * d + r)).filter (fun x => d ∣ n ^ 2 + x ^ 2)).card : ℝ) ≤
        (cardSol n d : ℝ) := by exact_mod_cast htail_le
    linarith
  have hnu_lo : (q : ℝ) * (cardSol n d : ℝ) ≤ (mkSieve P z n).nu d * (n : ℝ) := by
    rw [hnu_n]
    have : 0 ≤ ((r : ℝ) / (d : ℝ)) * (cardSol n d : ℝ) := by positivity
    linarith
  have hnu_hi : (mkSieve P z n).nu d * (n : ℝ) ≤
      (q : ℝ) * (cardSol n d : ℝ) + (cardSol n d : ℝ) := by
    rw [hnu_n]
    have hrd : (r : ℝ) / (d : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hr_lt.le
    have : ((r : ℝ) / (d : ℝ)) * (cardSol n d : ℝ) ≤ 1 * (cardSol n d : ℝ) :=
      mul_le_mul_of_nonneg_right hrd (Nat.cast_nonneg _)
    linarith
  rw [BoundingSieve.rem]
  change |(mkSieve P z n).multSum d - (mkSieve P z n).nu d * (n : ℝ)| ≤ (d : ℝ)
  rw [abs_le]
  constructor <;> linarith

private noncomputable def selbergWeight (s : BoundingSieve) (z : ℕ) (d : ℕ) : ℝ :=
  let D := s.prodPrimes.divisors.filter (· ≤ z)
  let G := ∑ m ∈ D, s.selbergTerms m
  if d ∈ D then
    (μ d : ℝ) * (s.nu d)⁻¹ * G⁻¹ * ∑ m ∈ D.filter (d ∣ ·), s.selbergTerms m
  else 0

private lemma sum_moebius_divisors_real (k : ℕ) (hk : k ≠ 0) :
    (∑ t ∈ k.divisors, (μ t : ℝ)) = if k = 1 then 1 else 0 := by
  have h2 : (∑ t ∈ k.divisors, μ t : ℤ) = if k = 1 then 1 else 0 := by
    have h3 := congr_arg (fun f : ArithmeticFunction ℤ => f k)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.one_apply, ArithmeticFunction.mul_apply] at h3
    rw [← h3, Nat.sum_divisorsAntidiagonal (f := fun x y => μ x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht_dvd := Nat.dvd_of_mem_divisors ht
    have ht_pos : 0 < t := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hk ht_dvd)
    have hdiv_ne : k / t ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) ht_dvd) ht_pos).ne'
    simp [ArithmeticFunction.zeta_apply, hdiv_ne]
  have h4 := congr_arg (Int.cast : ℤ → ℝ) h2
  simpa using h4

private lemma selbergWeight_one (s : BoundingSieve) {z : ℕ} (hz1 : 1 ≤ z) :
    selbergWeight s z 1 = 1 := by
  unfold selbergWeight
  set D := s.prodPrimes.divisors.filter (· ≤ z)
  set G := ∑ m ∈ D, s.selbergTerms m
  have h1D : 1 ∈ D := by
    simp only [D, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd _, s.prodPrimes_ne_zero⟩, hz1⟩
  have hG_pos : 0 < G := Finset.sum_pos (fun m hm =>
    s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)) ⟨1, h1D⟩
  simp only [h1D, ↓reduceIte, ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul,
    s.nu_mult.map_one, inv_one, one_dvd, Finset.filter_true]
  exact inv_mul_cancel₀ hG_pos.ne'

private lemma mainSum_selbergWeight (s : BoundingSieve) {z : ℕ} (hz1 : 1 ≤ z) :
    s.mainSum (lambdaSquared (selbergWeight s z)) =
      (∑ m ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms m)⁻¹ := by
  set D := s.prodPrimes.divisors.filter (· ≤ z)
  set G := ∑ m ∈ D, s.selbergTerms m
  have h1D : 1 ∈ D := by
    simp only [D, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd _, s.prodPrimes_ne_zero⟩, hz1⟩
  have hG_pos : 0 < G := Finset.sum_pos (fun m hm =>
    s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)) ⟨1, h1D⟩
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hinner : ∀ l ∈ s.prodPrimes.divisors,
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeight s z d else 0) =
        if l ∈ D then G⁻¹ * (μ l : ℝ) * s.selbergTerms l else 0 := by
    intro l hl
    have h1 : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeight s z d else 0) =
        ∑ d ∈ D.filter (l ∣ ·),
          G⁻¹ * (μ d : ℝ) * ∑ m ∈ D.filter (d ∣ ·), s.selbergTerms m := by
      rw [← Finset.sum_filter]
      have hsub : D.filter (l ∣ ·) ⊆ s.prodPrimes.divisors.filter (l ∣ ·) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
        have hddvd : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hdD).1
        have hnu_ne : s.nu d ≠ 0 := s.nu_ne_zero hddvd
        dsimp only [selbergWeight]
        change s.nu d * (if d ∈ D then (μ d : ℝ) * (s.nu d)⁻¹ * G⁻¹ * ∑ m ∈ D.filter (d ∣ ·), s.selbergTerms m else 0) = _
        rw [ite_eq_left hdD]
        field_simp
      · intro d hd hnotD
        have hnot : d ∉ D := fun hD => hnotD (Finset.mem_filter.mpr ⟨hD, (Finset.mem_filter.mp hd).2⟩)
        dsimp only [selbergWeight]
        change s.nu d * (if d ∈ D then (μ d : ℝ) * (s.nu d)⁻¹ * G⁻¹ * ∑ m ∈ D.filter (d ∣ ·), s.selbergTerms m else 0) = 0
        rw [ite_eq_right hnot, mul_zero]
    rw [h1]
    have hswap : (∑ d ∈ D.filter (l ∣ ·),
          G⁻¹ * (μ d : ℝ) * ∑ m ∈ D.filter (d ∣ ·), s.selbergTerms m) =
        G⁻¹ * ∑ m ∈ D, s.selbergTerms m *
          ∑ d ∈ D, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0 := by
      calc (∑ d ∈ D.filter (l ∣ ·),
              G⁻¹ * (μ d : ℝ) * ∑ m ∈ D.filter (d ∣ ·), s.selbergTerms m)
          = ∑ d ∈ D, ∑ m ∈ D,
              if l ∣ d ∧ d ∣ m then G⁻¹ * (μ d : ℝ) * s.selbergTerms m else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ => ?_
            split_ifs with hld
            · rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp_all
            · symm
              refine Finset.sum_eq_zero fun m _ => by simp [hld]
        _ = ∑ m ∈ D, ∑ d ∈ D,
              if l ∣ d ∧ d ∣ m then G⁻¹ * (μ d : ℝ) * s.selbergTerms m else 0 := Finset.sum_comm
        _ = G⁻¹ * ∑ m ∈ D, s.selbergTerms m *
              ∑ d ∈ D, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [hswap]
    have hmob : ∀ m ∈ D,
        (∑ d ∈ D, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
          if m = l then (μ l : ℝ) else 0 := by
      intro m hm
      have hm_dvd : m ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1
      have hm_le : m ≤ z := (Finset.mem_filter.mp hm).2
      have hm_sq : Squarefree m := s.squarefree_of_dvd_prodPrimes hm_dvd
      by_cases hlm : l ∣ m
      · obtain ⟨k, hk⟩ := hlm
        have hk_ne : k ≠ 0 := fun h0 => by rw [h0, mul_zero] at hk; exact hm_sq.ne_zero hk
        have hcop : l.Coprime k := by rw [hk] at hm_sq; exact (Nat.squarefree_mul_iff.mp hm_sq).1
        have hl_ne : l ≠ 0 := ne_zero_of_dvd_ne_zero hm_sq.ne_zero ⟨k, hk⟩
        have hbij : (∑ d ∈ D, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
            ∑ t ∈ k.divisors, (μ (l * t) : ℝ) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_nbij (fun d => d / l) ?_ ?_ ?_ ?_
          · intro d hd
            simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
            refine ⟨?_, hk_ne⟩
            obtain ⟨t, ht⟩ := hd.2.1
            have hdiv : d / l = t := by rw [ht, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hl_ne)]
            rw [hdiv]
            have hdvd : l * t ∣ l * k := by rw [← ht, ← hk]; exact hd.2.2
            exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hl_ne)).mp hdvd
          · intro d1 hd1 d2 hd2 heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hd1 hd2
            dsimp only at heq
            have h1 := Nat.mul_div_cancel' hd1.2.1
            have h2 := Nat.mul_div_cancel' hd2.2.1
            rw [← h1, ← h2, heq]
          · intro t ht
            simp only [Finset.mem_coe, Nat.mem_divisors] at ht
            refine ⟨l * t, ?_, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hl_ne)⟩
            simp only [Finset.mem_coe, Finset.mem_filter, D, Nat.mem_divisors]
            have hlt_dvd_m : l * t ∣ m := by rw [hk]; exact Nat.mul_dvd_mul_left l ht.1
            have hlt_le : l * t ≤ z := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm_sq.ne_zero) hlt_dvd_m) hm_le
            exact ⟨⟨⟨hlt_dvd_m.trans hm_dvd, s.prodPrimes_ne_zero⟩, hlt_le⟩, dvd_mul_right l t, hlt_dvd_m⟩
          · intro d hd
            simp only [Finset.mem_filter] at hd
            rw [Nat.mul_div_cancel' hd.2.1]
        rw [hbij]
        have hmul : ∑ t ∈ k.divisors, (μ (l * t) : ℝ) = (μ l : ℝ) * ∑ t ∈ k.divisors, (μ t : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hlt_cop : l.Coprime t := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors ht)
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hlt_cop, Int.cast_mul]
        rw [hmul, sum_moebius_divisors_real k hk_ne]
        by_cases hk1 : k = 1
        · subst hk1; simp [hk]
        · have hml : m ≠ l := by
            intro heq; rw [heq] at hk
            exact hk1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl_ne) (by simpa using hk)).symm
          simp [hk1, hml]
      · have hml : m ≠ l := fun heq => hlm (heq ▸ dvd_refl l)
        rw [ite_eq_right hml]
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [ite_eq_right]
        rintro ⟨h1, h2⟩
        exact hlm (h1.trans h2)
    rw [Finset.sum_congr rfl fun m hm => by rw [hmob m hm]]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
    split_ifs with hlD
    · ring
    · simp
  rw [Finset.sum_congr rfl fun l hl => by rw [hinner l hl]]
  have hsplit : (∑ l ∈ s.prodPrimes.divisors,
      (s.selbergTerms l)⁻¹ * (if l ∈ D then G⁻¹ * (μ l : ℝ) * s.selbergTerms l else 0) ^ 2) =
      ∑ l ∈ D, (s.selbergTerms l)⁻¹ * (G⁻¹ * (μ l : ℝ) * s.selbergTerms l) ^ 2 := by
    rw [← Finset.sum_subset (Finset.filter_subset (· ≤ z) s.prodPrimes.divisors)]
    · refine Finset.sum_congr rfl fun l hl => by rw [ite_eq_left hl]
    · intro l _ hlD
      have hnot : l ∉ D := hlD
      rw [ite_eq_right hnot]; norm_num
  rw [hsplit]
  have hterm : ∀ l ∈ D,
      (s.selbergTerms l)⁻¹ * (G⁻¹ * (μ l : ℝ) * s.selbergTerms l) ^ 2 =
        G⁻¹ ^ 2 * s.selbergTerms l := by
    intro l hl
    have hl_dvd : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1
    have hl_sq : Squarefree l := s.squarefree_of_dvd_prodPrimes hl_dvd
    have hmu_sq : (μ l : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hl_sq]
      have h : ((-1 : ℤ) ^ ArithmeticFunction.cardFactors l) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      exact_mod_cast h
    have hsl_ne : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hl_dvd).ne'
    calc (s.selbergTerms l)⁻¹ * (G⁻¹ * (μ l : ℝ) * s.selbergTerms l) ^ 2
        = G⁻¹ ^ 2 * ((μ l : ℝ) ^ 2) * ((s.selbergTerms l)⁻¹ * s.selbergTerms l * s.selbergTerms l) := by ring
      _ = G⁻¹ ^ 2 * 1 * (1 * s.selbergTerms l) := by rw [hmu_sq, inv_mul_cancel₀ hsl_ne]
      _ = G⁻¹ ^ 2 * s.selbergTerms l := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  change G⁻¹ ^ 2 * G = G⁻¹
  field_simp [hG_pos.ne']

private lemma abs_selbergWeight_le_one (s : BoundingSieve) {z : ℕ} (hz1 : 1 ≤ z) (d : ℕ) :
    |selbergWeight s z d| ≤ 1 := by
  set D := s.prodPrimes.divisors.filter (· ≤ z)
  set G := ∑ m ∈ D, s.selbergTerms m
  have h1D : 1 ∈ D := by
    simp only [D, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd _, s.prodPrimes_ne_zero⟩, hz1⟩
  have hG_pos : 0 < G := Finset.sum_pos (fun m hm =>
    s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)) ⟨1, h1D⟩
  unfold selbergWeight
  change |if d ∈ D then (μ d : ℝ) * (s.nu d)⁻¹ * G⁻¹ * ∑ m ∈ D.filter (d ∣ ·), s.selbergTerms m else 0| ≤ 1
  by_cases hdD : d ∈ D
  · rw [ite_eq_left hdD]
    have hd_dvd : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hdD).1
    have hd_sq : Squarefree d := s.squarefree_of_dvd_prodPrimes hd_dvd
    have hmu_abs : |(μ d : ℝ)| ≤ 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sq]
      simp
    have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hd_dvd
    have hsum_nonneg : 0 ≤ ∑ m ∈ D.filter (d ∣ ·), s.selbergTerms m :=
      Finset.sum_nonneg fun m hm =>
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1)).le
    have hkey : (s.nu d)⁻¹ * ∑ m ∈ D.filter (d ∣ ·), s.selbergTerms m ≤ G := by
      let Q := (D.filter (d ∣ ·)).image (fun m => m / d)
      have hstep1 : ∑ m ∈ D.filter (d ∣ ·), s.selbergTerms m =
          s.selbergTerms d * ∑ q ∈ Q, s.selbergTerms q := by
        rw [Finset.mul_sum, Finset.sum_image]
        · refine Finset.sum_congr rfl fun m hm => ?_
          have hmD := (Finset.mem_filter.mp hm).1
          have hdm := (Finset.mem_filter.mp hm).2
          have hm_sq : Squarefree m := s.squarefree_of_dvd_prodPrimes
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hmD).1)
          have hcop : d.Coprime (m / d) := by
            rw [← Nat.mul_div_cancel' hdm] at hm_sq
            exact (Nat.squarefree_mul_iff.mp hm_sq).1
          rw [← s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop, Nat.mul_div_cancel' hdm]
        · intro m1 hm1 m2 hm2 heq
          dsimp only at heq
          have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm1).2
          have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm2).2
          rw [← h1, ← h2, heq]
      rw [hstep1, ← mul_assoc, mul_comm (s.nu d)⁻¹,
        ← BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd_dvd]
      rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd_dvd]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hprod_eq : ∑ p ∈ d.divisors ×ˢ Q, s.selbergTerms p.1 * s.selbergTerms p.2 =
          ∑ p ∈ d.divisors ×ˢ Q, s.selbergTerms (p.1 * p.2) := by
        refine Finset.sum_congr rfl fun ⟨u, q⟩ hp => ?_
        simp only [Finset.mem_product, Q, Finset.mem_image, Finset.mem_filter] at hp
        obtain ⟨hu, m, ⟨hmD, hdm⟩, rfl⟩ := hp
        have hm_sq : Squarefree m := s.squarefree_of_dvd_prodPrimes
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hmD).1)
        have hcop : d.Coprime (m / d) := by
          rw [← Nat.mul_div_cancel' hdm] at hm_sq
          exact (Nat.squarefree_mul_iff.mp hm_sq).1
        have hucop : u.Coprime (m / d) := hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hu)
        rw [s.selbergTerms_isMultiplicative.map_mul_of_coprime hucop]
      rw [hprod_eq]
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (d.divisors ×ˢ Q : Finset (ℕ × ℕ)) := by
        rintro ⟨u1, q1⟩ hp1 ⟨u2, q2⟩ hp2 heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_product, Q, Finset.mem_image, Finset.mem_filter] at hp1 hp2
        obtain ⟨hu1, m1, ⟨hm1D, hdm1⟩, rfl⟩ := hp1
        obtain ⟨hu2, m2, ⟨hm2D, hdm2⟩, rfl⟩ := hp2
        have hcop1 : d.Coprime (m1 / d) := by
          have hsq := s.squarefree_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm1D).1)
          rw [← Nat.mul_div_cancel' hdm1] at hsq
          exact (Nat.squarefree_mul_iff.mp hsq).1
        have hcop2 : d.Coprime (m2 / d) := by
          have hsq := s.squarefree_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm2D).1)
          rw [← Nat.mul_div_cancel' hdm2] at hsq
          exact (Nat.squarefree_mul_iff.mp hsq).1
        have hu1_dvd : u1 ∣ d := Nat.dvd_of_mem_divisors hu1
        have hu2_dvd : u2 ∣ d := Nat.dvd_of_mem_divisors hu2
        have hg1 : (u1 * (m1 / d)).gcd d = u1 := by
          rw [hcop1.symm.gcd_mul_right_cancel u1, Nat.gcd_eq_left hu1_dvd]
        have hg2 : (u2 * (m2 / d)).gcd d = u2 := by
          rw [hcop2.symm.gcd_mul_right_cancel u2, Nat.gcd_eq_left hu2_dvd]
        have hu_eq : u1 = u2 := by rw [← hg1, ← hg2, heq]
        have hu1_pos : 0 < u1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd_sq.ne_zero hu1_dvd)
        have hq_eq : m1 / d = m2 / d := Nat.eq_of_mul_eq_mul_left hu1_pos (hu_eq ▸ heq)
        exact Prod.ext hu_eq hq_eq
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m hm _ =>
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)).le)
      intro r hr
      simp only [Finset.mem_image, Finset.mem_product, Q, Finset.mem_filter] at hr
      obtain ⟨⟨u, q⟩, ⟨hu, m, ⟨hmD, hdm⟩, rfl⟩, rfl⟩ := hr
      have hm_dvd : m ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hmD).1
      have hm_le : m ≤ z := (Finset.mem_filter.mp hmD).2
      have hu_dvd : u ∣ d := Nat.dvd_of_mem_divisors hu
      have hur_dvd : u * (m / d) ∣ m := by
        calc u * (m / d) ∣ d * (m / d) := Nat.mul_dvd_mul_right hu_dvd (m / d)
          _ = m := Nat.mul_div_cancel' hdm
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hm_dvd)
      simp only [D, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hur_dvd.trans hm_dvd, s.prodPrimes_ne_zero⟩, le_trans (Nat.le_of_dvd hm_pos hur_dvd) hm_le⟩
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hnu_pos),
      abs_of_pos (inv_pos.mpr hG_pos), abs_of_nonneg hsum_nonneg]
    calc |(μ d : ℝ)| * (s.nu d)⁻¹ * G⁻¹ * (∑ m ∈ D.filter (d ∣ ·), s.selbergTerms m)
        ≤ 1 * (s.nu d)⁻¹ * G⁻¹ * (∑ m ∈ D.filter (d ∣ ·), s.selbergTerms m) := by gcongr
      _ = G⁻¹ * ((s.nu d)⁻¹ * ∑ m ∈ D.filter (d ∣ ·), s.selbergTerms m) := by ring
      _ ≤ G⁻¹ * G := by gcongr
      _ = 1 := inv_mul_cancel₀ hG_pos.ne'
  · rw [ite_eq_right hdD]; norm_num

private lemma errSum_selbergWeight_le (s : BoundingSieve) {z : ℕ} (hz1 : 1 ≤ z)
    (hrem : ∀ m, m ∣ s.prodPrimes → |s.rem m| ≤ (m : ℝ)) :
    s.errSum (lambdaSquared (selbergWeight s z)) ≤ (z : ℝ) ^ 4 := by
  set w := selbergWeight s z
  set D := s.prodPrimes.divisors.filter (· ≤ z)
  have hw_abs : ∀ d, |w d| ≤ 1 := abs_selbergWeight_le_one s hz1
  have hw_zero : ∀ d, d ∉ D → w d = 0 := fun d hd => by
    dsimp only [w, selbergWeight]
    change (if d ∈ D then _ else 0) = 0
    rw [ite_eq_right hd]
  unfold BoundingSieve.errSum
  have h1 : ∑ m ∈ s.prodPrimes.divisors, |lambdaSquared w m| * |s.rem m| ≤
      ∑ m ∈ s.prodPrimes.divisors,
        (∑ d1 ∈ m.divisors, ∑ d2 ∈ m.divisors,
          if m = d1.lcm d2 then |w d1| * |w d2| * (m : ℝ) else 0) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_dvd := Nat.dvd_of_mem_divisors hm
    have hrem_m := hrem m hm_dvd
    have hlam : |lambdaSquared w m| ≤
        ∑ d1 ∈ m.divisors, ∑ d2 ∈ m.divisors, if m = d1.lcm d2 then |w d1| * |w d2| else 0 := by
      unfold lambdaSquared
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d1 _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d2 _ => ?_)
      split_ifs
      · rw [abs_mul]
      · simp
    calc |lambdaSquared w m| * |s.rem m|
        ≤ (∑ d1 ∈ m.divisors, ∑ d2 ∈ m.divisors, if m = d1.lcm d2 then |w d1| * |w d2| else 0) * (m : ℝ) :=
          mul_le_mul hlam hrem_m (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      _ = ∑ d1 ∈ m.divisors, ∑ d2 ∈ m.divisors, if m = d1.lcm d2 then |w d1| * |w d2| * (m : ℝ) else 0 := by
          simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  refine h1.trans ?_
  have h2 : (∑ m ∈ s.prodPrimes.divisors, ∑ d1 ∈ m.divisors, ∑ d2 ∈ m.divisors,
        if m = d1.lcm d2 then |w d1| * |w d2| * (m : ℝ) else 0) =
      ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
        |w d1| * |w d2| * ((d1.lcm d2 : ℕ) : ℝ) := by
    have hexp : ∀ m ∈ s.prodPrimes.divisors,
        (∑ d1 ∈ m.divisors, ∑ d2 ∈ m.divisors,
          if m = d1.lcm d2 then |w d1| * |w d2| * (m : ℝ) else 0) =
        (∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
          if m = d1.lcm d2 then |w d1| * |w d2| * (m : ℝ) else 0) := by
      intro m hm
      have hm_dvd := Nat.dvd_of_mem_divisors hm
      have hm_ne : m ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hm_dvd
      have hsub : m.divisors ⊆ s.prodPrimes.divisors :=
        Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero hm_dvd
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [← Finset.sum_subset hsub]
        intro d2 _ hd2m
        rw [ite_eq_right]
        intro heq
        apply hd2m
        rw [Nat.mem_divisors]
        exact ⟨heq ▸ Nat.dvd_lcm_right d1 d2, hm_ne⟩
      · intro d1 _ hd1m
        refine Finset.sum_eq_zero fun d2 _ => ?_
        rw [ite_eq_right]
        intro heq
        apply hd1m
        rw [Nat.mem_divisors]
        exact ⟨heq ▸ Nat.dvd_lcm_left d1 d2, hm_ne⟩
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d1 hd1 => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d2 hd2 => ?_
    have hlcm_mem : d1.lcm d2 ∈ s.prodPrimes.divisors := by
      rw [Nat.mem_divisors]
      exact ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd1) (Nat.dvd_of_mem_divisors hd2),
        s.prodPrimes_ne_zero⟩
    rw [Finset.sum_ite_eq_of_mem' _ _ _ hlcm_mem]
  rw [h2]
  have h3 : (∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
        |w d1| * |w d2| * ((d1.lcm d2 : ℕ) : ℝ)) =
      ∑ d1 ∈ D, ∑ d2 ∈ D, |w d1| * |w d2| * ((d1.lcm d2 : ℕ) : ℝ) := by
    rw [← Finset.sum_subset (Finset.filter_subset (· ≤ z) s.prodPrimes.divisors)]
    · refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [← Finset.sum_subset (Finset.filter_subset (· ≤ z) s.prodPrimes.divisors)]
      intro d2 _ hd2; simp [hw_zero d2 hd2]
    · intro d1 _ hd1
      refine Finset.sum_eq_zero fun d2 _ => by simp [hw_zero d1 hd1]
  rw [h3]
  have hD_card : (D.card : ℝ) ≤ (z : ℝ) := by
    have hsub : D ⊆ Finset.Icc 1 z := by
      intro d hd
      simp only [D, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
      exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd.1.2 hd.1.1), hd.2⟩
    have hle := Finset.card_le_card hsub
    simp only [Nat.card_Icc, add_tsub_cancel_right] at hle
    exact_mod_cast hle
  calc ∑ d1 ∈ D, ∑ d2 ∈ D, |w d1| * |w d2| * ((d1.lcm d2 : ℕ) : ℝ)
      ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, (z : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => ?_
        have hd1_le : (d1 : ℝ) ≤ z := by exact_mod_cast (Finset.mem_filter.mp hd1).2
        have hd2_le : (d2 : ℝ) ≤ z := by exact_mod_cast (Finset.mem_filter.mp hd2).2
        have hd1_pos : 0 < d1 :=
          Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1))
        have hd2_pos : 0 < d2 :=
          Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1))
        have hlcm_le : ((d1.lcm d2 : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
          have hle_r : ((d1.lcm d2 : ℕ) : ℝ) ≤ (d1 : ℝ) * (d2 : ℝ) := by
            exact_mod_cast Nat.lcm_le_mul hd1_pos hd2_pos
          nlinarith
        have hprod_le : |w d1| * |w d2| ≤ 1 := by
          calc |w d1| * |w d2| ≤ 1 * 1 := mul_le_mul (hw_abs d1) (hw_abs d2) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc |w d1| * |w d2| * ((d1.lcm d2 : ℕ) : ℝ)
            ≤ 1 * (z : ℝ) ^ 2 := mul_le_mul hprod_le hlcm_le (Nat.cast_nonneg _) zero_le_one
          _ = (z : ℝ) ^ 2 := one_mul _
    _ = (D.card : ℝ) * ((D.card : ℝ) * (z : ℝ) ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (z : ℝ) * ((z : ℝ) * (z : ℝ) ^ 2) := by gcongr
    _ = (z : ℝ) ^ 4 := by ring

private lemma selberg_sieve_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 3)
    {z n : ℕ} (hz1 : 1 ≤ z) (hzn : z < n)
    (h2n : 2 ∣ n) (hMn : (∏ q ∈ P, q) ∣ n)
    (h1n : ∀ q, q.Prime → q % 4 = 1 → ¬ q ∣ n) :
    let s := mkSieve P z n
    let D := s.prodPrimes.divisors.filter (· ≤ z)
    let G := ∑ m ∈ D, s.selbergTerms m
    ((∑ x ∈ Finset.Ico 1 n, if (n ^ 2 + x ^ 2).Prime then 1 else 0 : ℕ) : ℝ) ≤
      (n : ℝ) / G + (z : ℝ) ^ 4 := by
  intro s D G
  have ha_le : ((∑ x ∈ Finset.Ico 1 n, if (n ^ 2 + x ^ 2).Prime then 1 else 0 : ℕ) : ℝ) ≤
      s.siftedSum := by
    rw [BoundingSieve.siftedSum]
    simp only [s, mkSieve]
    rw [Finset.sum_image (fun x1 _ x2 _ h => by
      have hsq : x1 ^ 2 = x2 ^ 2 := Nat.add_left_cancel h
      nlinarith)]
    rw [Nat.cast_sum]
    have hsub : Finset.Ico 1 n ⊆ Finset.range n := fun x hx => by
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> norm_num).trans ?_
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hpr hcop
    · norm_num
    · exfalso
      apply hcop
      rw [Nat.coprime_comm]
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime := (Finset.mem_filter.mp hp).2.1
      have hp_le : p ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      rw [hpr.coprime_iff_not_dvd]
      intro hdvd
      have hle := Nat.le_of_dvd hp_prime.pos hdvd
      have hgt : z < n ^ 2 + x ^ 2 := by nlinarith
      omega
    · norm_num
    · norm_num
  have hsieve := s.siftedSum_le_mainSum_errSum_of_upperMoebius (lambdaSquared (selbergWeight s z))
    (BoundingSieve.upperMoebius_lambdaSquared _ (selbergWeight_one s hz1))
  have hmain := mainSum_selbergWeight s hz1
  have herr := errSum_selbergWeight_le s hz1 (fun m hm => abs_rem_le hP h2n hMn h1n hm)
  calc ((∑ x ∈ Finset.Ico 1 n, if (n ^ 2 + x ^ 2).Prime then 1 else 0 : ℕ) : ℝ)
      ≤ s.siftedSum := ha_le
    _ ≤ s.totalMass * s.mainSum (lambdaSquared (selbergWeight s z)) +
        s.errSum (lambdaSquared (selbergWeight s z)) := hsieve
    _ = (n : ℝ) / G + s.errSum (lambdaSquared (selbergWeight s z)) := by
        rw [hmain]
        change (n : ℝ) * G⁻¹ + _ = (n : ℝ) / G + _
        rw [div_eq_mul_inv]
    _ ≤ (n : ℝ) / G + (z : ℝ) ^ 4 := by linarith

/-! ### Piece 4: Elementary Lower Bound on `G` -/

private lemma int_sq_lt_one {t : ℤ} (h : t ^ 2 < 1) : t = 0 := by
  nlinarith

private def cardSolNegOne (m : ℕ) [NeZero m] : ℕ :=
  ((Finset.univ : Finset (ZMod m)).filter (fun x => x ^ 2 = -1)).card

private lemma card_sol_neg_one_prime_pow {p e : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (he : 1 ≤ e)
    [NeZero (p ^ e)] :
    cardSolNegOne (p ^ e) ≤ 2 := by
  unfold cardSolNegOne
  set S := (Finset.univ : Finset (ZMod (p ^ e))).filter (fun x => x ^ 2 = -1)
  by_cases hne : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hx0_sq : x0 ^ 2 = -1 := (Finset.mem_filter.mp hx0).2
    have hsub : S ⊆ {x0, -x0} := by
      intro x hx
      have hx_sq : x ^ 2 = -1 := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      -- In ℤ, p^e ∣ (x.val - x0.val) * (x.val + x0.val)
      have hdiff_zero : (x - x0) * (x + x0) = 0 := by
        calc (x - x0) * (x + x0) = x ^ 2 - x0 ^ 2 := by ring
          _ = -1 - (-1) := by rw [hx_sq, hx0_sq]
          _ = 0 := sub_self _
      have hdvd_prod : (p ^ e : ℤ) ∣ ((x.val : ℤ) - x0.val) * ((x.val : ℤ) + x0.val) := by
        have hcast : ((p ^ e : ℕ) : ℤ) = (p : ℤ) ^ e := by push_cast; rfl
        rw [← hcast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simpa [ZMod.natCast_zmod_val] using hdiff_zero
      -- p cannot divide both (x.val - x0.val) and (x.val + x0.val)
      have hnot_both : ¬ ((p : ℤ) ∣ ((x.val : ℤ) - x0.val) ∧ (p : ℤ) ∣ ((x.val : ℤ) + x0.val)) := by
        rintro ⟨h1, h2⟩
        have h2x0 : (p : ℤ) ∣ 2 * (x0.val : ℤ) := by
          have : 2 * (x0.val : ℤ) = ((x.val : ℤ) + x0.val) - ((x.val : ℤ) - x0.val) := by ring
          rw [this]
          exact dvd_sub h2 h1
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hx0_dvd : (p : ℤ) ∣ (x0.val : ℤ) := by
          rcases hp_int.dvd_or_dvd h2x0 with h2p | hx0p
          · exfalso
            have hd2 : p ∣ 2 := Int.ofNat_dvd.mp h2p
            have := Nat.le_of_dvd (by norm_num) hd2
            have := hp.two_le
            omega
          · exact hx0p
        have hsq_dvd : (p : ℤ) ∣ (x0.val : ℤ) ^ 2 := dvd_pow hx0_dvd (by norm_num)
        have hpe_dvd : (p ^ e : ℤ) ∣ (x0.val : ℤ) ^ 2 + 1 := by
          have hcast : ((p ^ e : ℕ) : ℤ) = (p : ℤ) ^ e := by push_cast; rfl
          rw [← hcast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          simp [hx0_sq]
        have hp_dvd_pe : (p : ℤ) ∣ (p ^ e : ℤ) := dvd_pow_self (p : ℤ) (by omega)
        have hp_dvd_1 : (p : ℤ) ∣ 1 := by
          have hsum := hp_dvd_pe.trans hpe_dvd
          have : (1 : ℤ) = ((x0.val : ℤ) ^ 2 + 1) - (x0.val : ℤ) ^ 2 := by ring
          rw [this]
          exact dvd_sub hsum hsq_dvd
        have : p ∣ 1 := Int.ofNat_dvd.mp hp_dvd_1
        have := Nat.le_of_dvd (by norm_num) this
        have := hp.two_le
        omega
      -- Use Prime.pow_dvd_iff or coprimality in ℤ
      by_cases hp1 : (p : ℤ) ∣ ((x.val : ℤ) - x0.val)
      · have hnot2 : ¬ (p : ℤ) ∣ ((x.val : ℤ) + x0.val) := fun h2 => hnot_both ⟨hp1, h2⟩
        have hcop : IsCoprime ((p : ℤ) ^ e) ((x.val : ℤ) + x0.val) := by
          refine IsCoprime.pow_left ?_
          exact (Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr hnot2
        have hdvd1 : (p ^ e : ℤ) ∣ ((x.val : ℤ) - x0.val) :=
          hcop.dvd_of_dvd_mul_right (by simpa [mul_comm] using hdvd_prod)
        have hzero : x - x0 = 0 := by
          have hcast : ((p ^ e : ℕ) : ℤ) = (p : ℤ) ^ e := by push_cast; rfl
          rw [← hcast] at hdvd1
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).mpr hdvd1
          push_cast at this
          simpa [ZMod.natCast_zmod_val] using this
        exact Or.inl (sub_eq_zero.mp hzero)
      · have hcop : IsCoprime ((p : ℤ) ^ e) ((x.val : ℤ) - x0.val) := by
          refine IsCoprime.pow_left ?_
          exact (Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr hp1
        have hdvd2 : (p ^ e : ℤ) ∣ ((x.val : ℤ) + x0.val) :=
          hcop.dvd_of_dvd_mul_left hdvd_prod
        have hzero : x + x0 = 0 := by
          have hcast : ((p ^ e : ℕ) : ℤ) = (p : ℤ) ^ e := by push_cast; rfl
          rw [← hcast] at hdvd2
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).mpr hdvd2
          push_cast at this
          simpa [ZMod.natCast_zmod_val] using this
        exact Or.inr (add_eq_zero_iff_eq_neg.mp hzero)
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

private lemma card_sol_neg_one_le (m : ℕ) (hm : 1 ≤ m) (h4 : ¬ 4 ∣ m) :
    haveI : NeZero m := ⟨by omega⟩
    cardSolNegOne m ≤ 2 ^ (m.primeFactors.erase 2).card := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have : NeZero m := ⟨by omega⟩
    by_cases hm1 : m = 1
    · subst hm1
      unfold cardSolNegOne
      have hcard : ((Finset.univ : Finset (ZMod 1)).filter (fun x => x ^ 2 = -1)).card ≤ 1 := by
        calc ((Finset.univ : Finset (ZMod 1)).filter _).card
            ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_filter_le _ _
          _ = 1 := ZMod.card 1
      simpa using hcard
    · have hm_gt1 : 1 < m := by omega
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      let e := m.factorization p
      have he : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.support_factorization m ▸ Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩))
      let a := p ^ e
      let b := m / a
      have ha_dvd : a ∣ m := Nat.ordProj_dvd m p
      have hm_eq : m = a * b := (Nat.mul_div_cancel' ha_dvd).symm
      have ha_pos : 0 < a := pow_pos hp.pos e
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm_eq; omega
      have hcop : a.Coprime b := by
        have hnot : ¬ p ∣ b := by
          intro hpb
          have hdvd_succ : p ^ (e + 1) ∣ m := by
            rw [hm_eq, pow_succ]
            exact Nat.mul_dvd_mul_left a hpb
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hdvd_succ
          omega
        exact (hp.coprime_iff_not_dvd.mpr hnot).pow_left e
      have : NeZero a := ⟨ha_pos.ne'⟩
      have : NeZero b := ⟨hb_pos.ne'⟩
      have : NeZero (a * b) := ⟨mul_ne_zero ha_pos.ne' hb_pos.ne'⟩
      have hcrt : cardSolNegOne (a * b) = cardSolNegOne a * cardSolNegOne b := by
        unfold cardSolNegOne
        rw [← Finset.card_product]
        let f : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
        refine Finset.card_nbij (fun x => f x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_product] at hx ⊢
          have hmap : f (x ^ 2) = f (-1) := congr_arg f hx
          rw [map_pow, map_neg, map_one] at hmap
          exact ⟨congr_arg Prod.fst hmap, congr_arg Prod.snd hmap⟩
        · intro x1 _ x2 _ h; exact f.injective h
        · intro y hy
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and] at hy
          refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          apply f.injective
          rw [map_pow, map_neg, map_one, f.apply_symm_apply]
          exact Prod.ext hy.1 hy.2
      have hmeq_card : @cardSolNegOne m ⟨by omega⟩ = cardSolNegOne (a * b) := by
        congr 1
      rw [hmeq_card, hcrt, hm_eq]
      have hb_lt : b < m := by
        have ha_gt1 : 1 < a := one_lt_pow₀ hp.one_lt (by omega)
        calc b = 1 * b := (one_mul b).symm
          _ < a * b := Nat.mul_lt_mul_of_pos_right ha_gt1 hb_pos
          _ = m := hm_eq.symm
      have hb_not4 : ¬ 4 ∣ b := fun h => h4 (h.trans (hm_eq ▸ dvd_mul_left b a))
      have ih_b : cardSolNegOne b ≤ 2 ^ (b.primeFactors.erase 2).card := ih b hb_lt hb_pos hb_not4
      have hpf_ab : (a * b).primeFactors = insert p b.primeFactors := by
        rw [Nat.primeFactors_mul ha_pos.ne' hb_pos.ne', Nat.primeFactors_pow p (by omega),
          hp.primeFactors]
        ext q; simp
      have hp_not_b : p ∉ b.primeFactors := by
        intro hmem
        have hpb := Nat.dvd_of_mem_primeFactors hmem
        have hdvd_succ : p ^ (e + 1) ∣ m := by
          rw [hm_eq, pow_succ]; exact Nat.mul_dvd_mul_left a hpb
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hdvd_succ
        omega
      by_cases hp2 : p = 2
      · have he1 : e = 1 := by
          by_contra hne1
          have h2le : 2 ≤ e := by omega
          have h4a : 4 ∣ a := by
            have : 2 ^ 2 ∣ 2 ^ e := pow_dvd_pow 2 h2le
            simpa [a, hp2] using this
          exact h4 (h4a.trans ha_dvd)
        have ha2 : a = 2 := by simp [a, hp2, he1]
        have ha_card : cardSolNegOne a ≤ 1 := by
          have : cardSolNegOne a = cardSolNegOne 2 := by congr 1
          rw [this]
          unfold cardSolNegOne
          decide
        have herase : ((a * b).primeFactors.erase 2) = b.primeFactors.erase 2 := by
          rw [hpf_ab, hp2]
          ext x; simp
        rw [herase]
        calc cardSolNegOne a * cardSolNegOne b
            ≤ 1 * 2 ^ (b.primeFactors.erase 2).card := Nat.mul_le_mul ha_card ih_b
          _ = 2 ^ (b.primeFactors.erase 2).card := one_mul _
      · have ha_card : cardSolNegOne a ≤ 2 := card_sol_neg_one_prime_pow hp hp2 he
        have herase : ((a * b).primeFactors.erase 2) = insert p (b.primeFactors.erase 2) := by
          rw [hpf_ab, Finset.erase_insert_of_ne hp2]
        have hp_not_er : p ∉ b.primeFactors.erase 2 := fun h => hp_not_b (Finset.mem_of_mem_erase h)
        rw [herase, Finset.card_insert_of_notMem hp_not_er, _root_.pow_succ']
        exact Nat.mul_le_mul ha_card ih_b

private lemma card_coprime_sq_sum_le (m : ℕ) (hm : 1 ≤ m) (h4 : ¬ 4 ∣ m) :
    (((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
        (fun p => p.1.Coprime p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m)).card) ≤
      2 ^ (m.primeFactors.erase 2).card := by
  have : NeZero m := ⟨by omega⟩
  refine le_trans ?_ (card_sol_neg_one_le m hm h4)
  unfold cardSolNegOne
  refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 : ZMod m) * (p.2 : ZMod m)⁻¹) ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hp with ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hcop, hsum⟩
    have hcop_bm : b.Coprime m := by
      rw [← hsum]
      have h1 : b.Coprime (a ^ 2) := hcop.symm.pow_right 2
      have h2 : b.Coprime (a ^ 2 + b * b) := (Nat.coprime_add_mul_right_right b (a ^ 2) b).mpr h1
      simpa [sq] using h2
    have hb_mul_inv : (b : ZMod m) * (b : ZMod m)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit (b : ZMod m) ((ZMod.isUnit_iff_coprime b m).mpr hcop_bm)
    have hsum_zmod : (a : ZMod m) ^ 2 + (b : ZMod m) ^ 2 = 0 := by
      have h0 : ((a ^ 2 + b ^ 2 : ℕ) : ZMod m) = 0 := by rw [hsum, ZMod.natCast_self]
      simpa using h0
    have ha2_eq : (a : ZMod m) ^ 2 = -(b : ZMod m) ^ 2 := eq_neg_of_add_eq_zero_left hsum_zmod
    calc ((a : ZMod m) * (b : ZMod m)⁻¹) ^ 2
        = (a : ZMod m) ^ 2 * ((b : ZMod m)⁻¹) ^ 2 := mul_pow _ _ 2
      _ = -(b : ZMod m) ^ 2 * ((b : ZMod m)⁻¹) ^ 2 := by rw [ha2_eq]
      _ = -(((b : ZMod m) * (b : ZMod m)⁻¹) ^ 2) := by ring
      _ = -1 := by rw [hb_mul_inv]; ring
  · rintro ⟨a1, b1⟩ hp1 ⟨a2, b2⟩ hp2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1 hp2
    rcases hp1 with ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hcop1, hsum1⟩
    rcases hp2 with ⟨⟨⟨ha2, _⟩, ⟨hb2, _⟩⟩, hcop2, hsum2⟩
    have hcop_b1m : b1.Coprime m := by
      rw [← hsum1]
      have h1 : b1.Coprime (a1 ^ 2) := hcop1.symm.pow_right 2
      simpa [sq] using (Nat.coprime_add_mul_right_right b1 (a1 ^ 2) b1).mpr h1
    have hcop_b2m : b2.Coprime m := by
      rw [← hsum2]
      have h1 : b2.Coprime (a2 ^ 2) := hcop2.symm.pow_right 2
      simpa [sq] using (Nat.coprime_add_mul_right_right b2 (a2 ^ 2) b2).mpr h1
    have hb1_inv : (b1 : ZMod m) * (b1 : ZMod m)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime b1 m).mpr hcop_b1m)
    have hb2_inv : (b2 : ZMod m) * (b2 : ZMod m)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime b2 m).mpr hcop_b2m)
    have hcross : (a1 : ZMod m) * (b2 : ZMod m) = (a2 : ZMod m) * (b1 : ZMod m) := by
      have h := congr_arg (fun x => x * (b1 : ZMod m) * (b2 : ZMod m)) heq
      dsimp only at h
      have hL : (a1 : ZMod m) * (b1 : ZMod m)⁻¹ * (b1 : ZMod m) * (b2 : ZMod m) =
          (a1 : ZMod m) * (b2 : ZMod m) := by
        calc (a1 : ZMod m) * (b1 : ZMod m)⁻¹ * (b1 : ZMod m) * (b2 : ZMod m)
            = (a1 : ZMod m) * ((b1 : ZMod m) * (b1 : ZMod m)⁻¹) * (b2 : ZMod m) := by ring
          _ = (a1 : ZMod m) * 1 * (b2 : ZMod m) := by rw [hb1_inv]
          _ = (a1 : ZMod m) * (b2 : ZMod m) := by ring
      have hR : (a2 : ZMod m) * (b2 : ZMod m)⁻¹ * (b1 : ZMod m) * (b2 : ZMod m) =
          (a2 : ZMod m) * (b1 : ZMod m) := by
        calc (a2 : ZMod m) * (b2 : ZMod m)⁻¹ * (b1 : ZMod m) * (b2 : ZMod m)
            = (a2 : ZMod m) * ((b2 : ZMod m) * (b2 : ZMod m)⁻¹) * (b1 : ZMod m) := by ring
          _ = (a2 : ZMod m) * 1 * (b1 : ZMod m) := by rw [hb2_inv]
          _ = (a2 : ZMod m) * (b1 : ZMod m) := by ring
      rw [hL, hR] at h
      exact h
    have hdvd : (m : ℤ) ∣ ((a1 : ℤ) * b2 - (a2 : ℤ) * b1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr hcross
    have hlag : ((a1 : ℤ) * b2 - (a2 : ℤ) * b1) ^ 2 + ((a1 : ℤ) * a2 + (b1 : ℤ) * b2) ^ 2 =
        (m : ℤ) ^ 2 := by
      have hs1 : (a1 : ℤ) ^ 2 + (b1 : ℤ) ^ 2 = (m : ℤ) := by exact_mod_cast hsum1
      have hs2 : (a2 : ℤ) ^ 2 + (b2 : ℤ) ^ 2 = (m : ℤ) := by exact_mod_cast hsum2
      calc ((a1 : ℤ) * b2 - (a2 : ℤ) * b1) ^ 2 + ((a1 : ℤ) * a2 + (b1 : ℤ) * b2) ^ 2
          = ((a1 : ℤ) ^ 2 + (b1 : ℤ) ^ 2) * ((a2 : ℤ) ^ 2 + (b2 : ℤ) ^ 2) := by ring
        _ = (m : ℤ) * (m : ℤ) := by rw [hs1, hs2]
        _ = (m : ℤ) ^ 2 := by ring
    have hpos_sum : (0 : ℤ) < (a1 : ℤ) * a2 + (b1 : ℤ) * b2 := by
      have : (1 : ℤ) ≤ a1 := by exact_mod_cast ha1
      have : (1 : ℤ) ≤ a2 := by exact_mod_cast ha2
      have : (1 : ℤ) ≤ b1 := by exact_mod_cast hb1
      have : (1 : ℤ) ≤ b2 := by exact_mod_cast hb2
      nlinarith
    have hdelta_zero : (a1 : ℤ) * b2 - (a2 : ℤ) * b1 = 0 := by
      obtain ⟨t, ht⟩ := hdvd
      have ht2 : (m : ℤ) ^ 2 * t ^ 2 < (m : ℤ) ^ 2 := by
        have hsq : ((a1 : ℤ) * b2 - (a2 : ℤ) * b1) ^ 2 = (m : ℤ) ^ 2 * t ^ 2 := by rw [ht]; ring
        nlinarith
      have hm2_pos : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
      have ht_lt1 : t ^ 2 < 1 := by
        have hlt : (m : ℤ) ^ 2 * t ^ 2 < (m : ℤ) ^ 2 * 1 := by simpa using ht2
        exact lt_of_mul_lt_mul_left hlt hm2_pos.le
      have ht0 : t = 0 := int_sq_lt_one ht_lt1
      rw [ht, ht0, mul_zero]
    have hnat_eq : a1 * b2 = a2 * b1 := by
      have : (a1 : ℤ) * b2 = (a2 : ℤ) * b1 := sub_eq_zero.mp hdelta_zero
      exact_mod_cast this
    have ha1_dvd : a1 ∣ a2 := hcop1.dvd_of_dvd_mul_right ⟨b2, hnat_eq.symm⟩
    have ha2_dvd : a2 ∣ a1 := hcop2.dvd_of_dvd_mul_right ⟨b1, hnat_eq⟩
    have ha_eq : a1 = a2 := Nat.dvd_antisymm ha1_dvd ha2_dvd
    have hb_eq : b1 = b2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a1) (by rw [← ha_eq] at hnat_eq; exact hnat_eq.symm)
    exact Prod.ext ha_eq hb_eq

private lemma sum_inv_sq_le_two (y : ℕ) :
    ∑ g ∈ Finset.Icc 1 y, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 := by
  have hstrong : ∀ n : ℕ, 1 ≤ n → ∑ g ∈ Finset.Icc 1 n, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hk_pos : (0 : ℝ) < k := by positivity
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hdiff : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
          field_simp
          ring
        rw [hdiff]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      linarith
  cases y with
  | zero => simp
  | succ k =>
    have h := hstrong (k + 1) (by omega)
    have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma sum_inv_sq_sum_ge_dyadic (y L : ℕ) (hL : 2 ^ (2 * L + 1) ≤ y) :
    (L : ℝ) / 8 ≤
      ∑ p ∈ (Finset.Icc 1 y ×ˢ Finset.Icc 1 y).filter (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ y),
        (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) := by
  let Box : ℕ → Finset (ℕ × ℕ) := fun j =>
    Finset.Ico (2 ^ j) (2 ^ (j + 1)) ×ˢ Finset.Ico (2 ^ j) (2 ^ (j + 1))
  let Target := (Finset.Icc 1 y ×ˢ Finset.Icc 1 y).filter (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ y)
  have hdisj : Set.PairwiseDisjoint (Finset.range L : Set ℕ) Box := by
    intro j1 _ j2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Box, Finset.mem_product, Finset.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (j1 + 1) ≤ 2 ^ j2 := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (j2 + 1) ≤ 2 ^ j1 := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hsub : (Finset.range L).biUnion Box ⊆ Target := by
    rintro ⟨a, b⟩ hmem
    simp only [Finset.mem_biUnion, Finset.mem_range, Box, Finset.mem_product, Finset.mem_Ico] at hmem
    obtain ⟨j, hjL, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ := hmem
    have hsq : a ^ 2 + b ^ 2 ≤ y := by
      have ha_sq : a ^ 2 < (2 ^ (j + 1)) ^ 2 := Nat.pow_lt_pow_left ha2 (by norm_num)
      have hb_sq : b ^ 2 < (2 ^ (j + 1)) ^ 2 := Nat.pow_lt_pow_left hb2 (by norm_num)
      have hpow : 2 * (2 ^ (j + 1)) ^ 2 ≤ 2 ^ (2 * L + 1) := by
        have h1 : 2 * (2 ^ (j + 1)) ^ 2 = 2 ^ (2 * j + 3) := by ring
        rw [h1]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have ha_pos : 1 ≤ a := le_trans Nat.one_le_two_pow ha1
    have hb_pos : 1 ≤ b := le_trans Nat.one_le_two_pow hb1
    have ha_le_y : a ≤ y := le_trans (by nlinarith) hsq
    have hb_le_y : b ≤ y := le_trans (by nlinarith) hsq
    simp only [Target, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨ha_pos, ha_le_y⟩, ⟨hb_pos, hb_le_y⟩⟩, hsq⟩
  have hbox_ge : ∀ j ∈ Finset.range L,
      (1 / 8 : ℝ) ≤ ∑ p ∈ Box j, (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) := by
    intro j _
    have hcard : (Box j).card = 4 ^ j := by
      simp only [Box, Finset.card_product, Nat.card_Ico]
      have h1 : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
      rw [h1, ← mul_pow]
      norm_num
    have hterm : ∀ p ∈ Box j, (1 : ℝ) / (8 * (4 : ℝ) ^ j) ≤ (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) := by
      rintro ⟨a, b⟩ hp
      simp only [Box, Finset.mem_product, Finset.mem_Ico] at hp
      have hpos : 0 < a ^ 2 + b ^ 2 := by
        have := Nat.one_le_two_pow (n := j)
        nlinarith
      have hle : a ^ 2 + b ^ 2 ≤ 8 * 4 ^ j := by
        have ha : a ^ 2 ≤ (2 ^ (j + 1)) ^ 2 := Nat.pow_le_pow_left hp.1.2.le 2
        have hb : b ^ 2 ≤ (2 ^ (j + 1)) ^ 2 := Nat.pow_le_pow_left hp.2.2.le 2
        have heq : 2 * (2 ^ (j + 1)) ^ 2 = 8 * 4 ^ j := by
          calc 2 * (2 ^ (j + 1)) ^ 2 = 2 * (2 ^ j * 2) ^ 2 := by rw [pow_succ 2 j]
            _ = 8 * (2 ^ j * 2 ^ j) := by ring
            _ = 8 * (2 * 2) ^ j := by rw [← mul_pow]
            _ = 8 * 4 ^ j := by norm_num
        omega
      refine one_div_le_one_div_of_le (by exact_mod_cast hpos) ?_
      exact_mod_cast hle
    calc (1 / 8 : ℝ) = ((4 ^ j : ℕ) : ℝ) * (1 / (8 * (4 : ℝ) ^ j)) := by
          push_cast; field_simp
      _ = ∑ _p ∈ Box j, (1 : ℝ) / (8 * (4 : ℝ) ^ j) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Box j, (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) := Finset.sum_le_sum hterm
  calc (L : ℝ) / 8 = ∑ _j ∈ Finset.range L, (1 / 8 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ j ∈ Finset.range L, ∑ p ∈ Box j, (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) :=
        Finset.sum_le_sum hbox_ge
    _ = ∑ p ∈ (Finset.range L).biUnion Box, (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ p ∈ Target, (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

/-! ### Piece 4 Glue & Final Assembly -/

private lemma coprime_sq_sum_not_dvd_four {a b : ℕ} (hcop : a.Coprime b) :
    ¬ 4 ∣ (a ^ 2 + b ^ 2) := by
  have hnot_even : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
    rintro ⟨ha, hb⟩
    have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha
    have h2b : 2 ∣ b := Nat.dvd_of_mod_eq_zero hb
    have h2g : 2 ∣ a.gcd b := Nat.dvd_gcd h2a h2b
    rw [hcop.gcd_eq_one] at h2g
    omega
  intro hdvd
  have hmod : (a ^ 2 + b ^ 2) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have h1 : (a ^ 2 + b ^ 2) % 4 = ((a % 4) ^ 2 + (b % 4) ^ 2) % 4 := by
    rw [Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b, ← Nat.add_mod]
  rw [h1] at hmod
  have ha4 : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb4 : b % 4 < 4 := Nat.mod_lt b (by decide)
  interval_cases ha : a % 4 <;> interval_cases hb : b % 4 <;> omega

private lemma coprime_sq_sum_primeFactors {a b p : ℕ} (hcop : a.Coprime b)
    (hp : p ∈ (a ^ 2 + b ^ 2).primeFactors) : p = 2 ∨ p % 4 = 1 := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ a ^ 2 + b ^ 2 := Nat.dvd_of_mem_primeFactors hp
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp2)
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with h1 | h3
    · exact h1
    · exfalso
      have : Fact p.Prime := ⟨hp_prime⟩
      have hpb : ¬ p ∣ b := by
        intro hdb
        have hdb2 : p ∣ b ^ 2 := dvd_pow hdb (by norm_num)
        have hda2 : p ∣ a ^ 2 := (Nat.dvd_add_left hdb2).mp hp_dvd
        have hda : p ∣ a := hp_prime.dvd_of_dvd_pow hda2
        have hdg : p ∣ a.gcd b := Nat.dvd_gcd hda hdb
        rw [hcop.gcd_eq_one] at hdg
        have := hp_prime.two_le
        have := Nat.le_of_dvd (by norm_num) hdg
        omega
      have hb_ne : (b : ZMod p) ≠ 0 := fun h => hpb ((ZMod.natCast_eq_zero_iff b p).mp h)
      have hsum0 : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
        have h0 := (ZMod.natCast_eq_zero_iff (a ^ 2 + b ^ 2) p).mpr hp_dvd
        simpa using h0
      have hsq : ((a : ZMod p) * (b : ZMod p)⁻¹) ^ 2 = -1 := by
        have ha2 : (a : ZMod p) ^ 2 = -(b : ZMod p) ^ 2 := eq_neg_of_add_eq_zero_left hsum0
        calc ((a : ZMod p) * (b : ZMod p)⁻¹) ^ 2
            = (a : ZMod p) ^ 2 * ((b : ZMod p)⁻¹) ^ 2 := mul_pow _ _ 2
          _ = (-(b : ZMod p) ^ 2) * ((b : ZMod p)⁻¹) ^ 2 := by rw [ha2]
          _ = -((b : ZMod p) ^ 2 * ((b : ZMod p)⁻¹) ^ 2) := neg_mul _ _
          _ = -(((b : ZMod p) * (b : ZMod p)⁻¹) ^ 2) := by rw [mul_pow]
          _ = -1 := by rw [mul_inv_cancel₀ hb_ne, one_pow]
      have hissq : IsSquare (-1 : ZMod p) := ⟨(a : ZMod p) * (b : ZMod p)⁻¹, by rw [← sq, hsq]⟩
      have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hissq
      exact hne3 h3

private lemma sum_rad_fiber_le_selbergTerms {P : Finset ℕ} {z n y d : ℕ}
    (hd_sq : Squarefree d)
    (hd_pf : ∀ p ∈ d.primeFactors, p = 2 ∨ p % 4 = 1) :
    let s := mkSieve P z n
    let S_d := (Finset.Icc 1 y).filter (fun m => m.primeFactors = d.primeFactors ∧ ¬ 4 ∣ m)
    ∑ m ∈ S_d, (2 : ℝ) ^ (d.primeFactors.erase 2).card / (m : ℝ) ≤ s.selbergTerms d := by
  intro s S_d
  set O := d.primeFactors.erase 2
  have hO_prime : ∀ p ∈ O, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hO_mod4 : ∀ p ∈ O, p % 4 = 1 := fun p hp => by
    have hmem := Finset.mem_of_mem_erase hp
    have hne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    rcases hd_pf p hmem with rfl | h1
    · exact absurd rfl hne2
    · exact h1
  -- Bound ∑_{m ∈ S_d} 1/m using Finset.prod_sum over O.pi (fun _ => Icc 1 y)
  set c2 : ℝ := if 2 ∈ d.primeFactors then (1 / 2 : ℝ) else 1
  have hc2_pos : 0 < c2 := by dsimp only [c2]; split_ifs <;> norm_num
  have hsum_inv_le : ∑ m ∈ S_d, ((m : ℝ)⁻¹) ≤
      c2 * ∏ p ∈ O, ∑ e ∈ Finset.Icc 1 y, ((p : ℝ)⁻¹) ^ e := by
    rw [Finset.prod_sum, Finset.mul_sum]
    -- Inject S_d into O.pi (fun _ => Finset.Icc 1 y) via factorization
    let φf : ℕ → (∀ p ∈ O, ℕ) := fun m p _ => m.factorization p
    have hm_decomp : ∀ m ∈ S_d,
        (m : ℝ)⁻¹ = c2 * ∏ p ∈ O.attach, ((p.1 : ℝ)⁻¹) ^ (m.factorization p.1) := by
      intro m hm
      simp only [S_d, Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm with ⟨⟨hm1, _⟩, hpf_eq, hnot4⟩
      have hm_ne : m ≠ 0 := by omega
      have hm_prod : m = (if 2 ∈ d.primeFactors then 2 else 1) *
          ∏ p ∈ O.attach, p.1 ^ (m.factorization p.1) := by
        apply Nat.eq_of_factorization_eq hm_ne
        · refine mul_ne_zero (by split_ifs <;> decide) ?_
          exact Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hO_prime p.1 p.2).ne_zero
        intro q
        rw [Nat.factorization_mul (by split_ifs <;> decide)
          (Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hO_prime p.1 p.2).ne_zero)]
        rw [Nat.factorization_prod (fun p _ => pow_ne_zero _ (hO_prime p.1 p.2).ne_zero)]
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Nat.factorization_pow,
          Finsupp.smul_apply, smul_eq_mul]
        by_cases hq2 : q = 2
        · subst hq2
          have hsum0 : ∑ x ∈ O.attach, m.factorization x.1 * x.1.factorization 2 = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            have hne : x.1 ≠ 2 := Finset.ne_of_mem_erase x.2
            have hndvd : ¬ 2 ∣ x.1 := fun hdvd => by
              rcases (Nat.dvd_prime (hO_prime x.1 x.2)).mp hdvd with h1 | h2
              · exact absurd h1 (by decide)
              · exact hne h2.symm
            simp [Nat.factorization_eq_zero_of_not_dvd hndvd]
          rw [hsum0, add_zero]
          by_cases h2d : 2 ∈ d.primeFactors
          · rw [ite_eq_left h2d, Nat.prime_two.factorization_self]
            have h2m : 2 ∈ m.primeFactors := hpf_eq ▸ h2d
            have hge1 : 1 ≤ m.factorization 2 :=
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ h2m))
            have hlt2 : m.factorization 2 < 2 := by
              by_contra hge2
              have h4m : 2 ^ 2 ∣ m :=
                (Nat.prime_two.pow_dvd_iff_le_factorization hm_ne).mpr (by omega)
              exact hnot4 (by simpa using h4m)
            omega
          · rw [ite_eq_right h2d, Nat.factorization_one]
            simp only [Finsupp.coe_zero, Pi.zero_apply]
            have h2notm : 2 ∉ m.primeFactors := hpf_eq ▸ h2d
            exact Finsupp.notMem_support_iff.mp (Nat.support_factorization m ▸ h2notm)
        · have hfirst0 : (if 2 ∈ d.primeFactors then 2 else 1).factorization q = 0 := by
            split_ifs
            · by_cases hqp : q.Prime
              · have hndvd : ¬ q ∣ 2 := fun hdvd => by
                  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
                  · exact hqp.ne_one h1
                  · exact hq2 h2
                exact Nat.factorization_eq_zero_of_not_dvd hndvd
              · exact Nat.factorization_eq_zero_of_not_prime 2 hqp
            · simp
          rw [hfirst0, zero_add]
          by_cases hqO : q ∈ O
          · rw [Finset.sum_eq_single ⟨q, hqO⟩]
            · simp [(hO_prime q hqO).factorization_self]
            · intro x _ hx
              have hne : x.1 ≠ q := fun h => hx (Subtype.ext h)
              have hndvd : ¬ q ∣ x.1 := fun hdvd => by
                rcases (Nat.dvd_prime (hO_prime x.1 x.2)).mp hdvd with h1 | h2
                · exact (hO_prime q hqO).ne_one h1
                · exact hne h2.symm
              simp [Nat.factorization_eq_zero_of_not_dvd hndvd]
            · intro h; exact absurd (Finset.mem_attach O ⟨q, hqO⟩) h
          · have hqnotd : q ∉ d.primeFactors := fun h => hqO (Finset.mem_erase.mpr ⟨hq2, h⟩)
            have hqnotm : q ∉ m.primeFactors := hpf_eq ▸ hqnotd
            have hL0 : m.factorization q = 0 :=
              Finsupp.notMem_support_iff.mp (Nat.support_factorization m ▸ hqnotm)
            rw [hL0]
            symm
            refine Finset.sum_eq_zero fun x _ => ?_
            have hne : x.1 ≠ q := fun h => hqO (h ▸ x.2)
            by_cases hqp : q.Prime
            · have hndvd : ¬ q ∣ x.1 := fun hdvd => by
                rcases (Nat.dvd_prime (hO_prime x.1 x.2)).mp hdvd with h1 | h2
                · exact hqp.ne_one h1
                · exact hne h2.symm
              simp [Nat.factorization_eq_zero_of_not_dvd hndvd]
            · simp [Nat.factorization_eq_zero_of_not_prime _ hqp]
      have hcast : (m : ℝ) = (if 2 ∈ d.primeFactors then (2 : ℝ) else 1) *
          ∏ p ∈ O.attach, (p.1 : ℝ) ^ (m.factorization p.1) := by
        conv_lhs => rw [hm_prod]
        simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
        split_ifs <;> simp
      rw [hcast, mul_inv, ← Finset.prod_inv_distrib]
      congr 1
      · dsimp only [c2]; split_ifs <;> norm_num
      · refine Finset.prod_congr rfl fun p _ => (inv_pow (p.1 : ℝ) _).symm
    have hinj : Set.InjOn φf (S_d : Set ℕ) := by
      intro m1 hm1 m2 hm2 heq
      have h1 := hm_decomp m1 hm1
      have h2 := hm_decomp m2 hm2
      have hprod_eq : (∏ p ∈ O.attach, ((p.1 : ℝ)⁻¹) ^ (m1.factorization p.1)) =
          ∏ p ∈ O.attach, ((p.1 : ℝ)⁻¹) ^ (m2.factorization p.1) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        have hfp : m1.factorization p.1 = m2.factorization p.1 := by
          have := congr_fun (congr_fun heq p.1) p.2
          exact this
        rw [hfp]
      have hinv_eq : (m1 : ℝ)⁻¹ = (m2 : ℝ)⁻¹ := by rw [h1, h2, hprod_eq]
      have hm_eq_r : (m1 : ℝ) = (m2 : ℝ) := inv_injective hinv_eq
      exact_mod_cast hm_eq_r
    have hmaps : Set.MapsTo φf (S_d : Set ℕ) (O.pi (fun _ => Finset.Icc 1 y) : Set _) := by
      intro m hm
      simp only [Finset.mem_coe, S_d, Finset.mem_filter, Finset.mem_Icc] at hm
      simp only [Finset.mem_coe, Finset.mem_pi, Finset.mem_Icc]
      intro p hp
      have hp_m : p ∈ m.primeFactors := hm.2.1 ▸ Finset.mem_of_mem_erase hp
      refine ⟨Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp_m)),
        le_trans (Nat.le_of_lt (Nat.factorization_lt p (by omega))) hm.1.2⟩
    have hsum_img : ∑ m ∈ S_d, ((m : ℝ)⁻¹) =
        ∑ e ∈ S_d.image φf, c2 * ∏ p ∈ O.attach, ((p.1 : ℝ)⁻¹) ^ (e p.1 p.2) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun m hm => hm_decomp m hm
    rw [hsum_img]
    have hsub : S_d.image φf ⊆ O.pi (fun _ => Finset.Icc 1 y) := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨m, hm, rfl⟩ := he
      exact hmaps hm
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg hc2_pos.le (Finset.prod_nonneg fun _ _ => by positivity)
  -- Bound each geometric sum ∑_{e=1}^y p^(-e) ≤ 1 / (p - 1)
  have hgeom : ∀ p ∈ O, ∑ e ∈ Finset.Icc 1 y, ((p : ℝ)⁻¹) ^ e ≤ 1 / ((p : ℝ) - 1) := by
    intro p hp
    have hp_prime := hO_prime p hp
    have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
    have hr_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    have hr_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
    have hshift : ∑ e ∈ Finset.Icc 1 y, ((p : ℝ)⁻¹) ^ e =
        (p : ℝ)⁻¹ * ∑ j ∈ Finset.range y, ((p : ℝ)⁻¹) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun e => e - 1) ?_ ?_ ?_ ?_
      · intro e he; simp only [Finset.mem_Icc, Finset.mem_range] at he ⊢; omega
      · intro e1 he1 e2 he2 h
        simp only [Finset.mem_coe, Finset.mem_Icc] at he1 he2
        dsimp only at h; omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro e he
        simp only [Finset.mem_Icc] at he
        have heq : (e - 1) + 1 = e := by omega
        rw [← _root_.pow_succ', heq]
    rw [hshift]
    have htsum : ∑ j ∈ Finset.range y, ((p : ℝ)⁻¹) ^ j ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
      calc ∑ j ∈ Finset.range y, ((p : ℝ)⁻¹) ^ j
          ≤ ∑' j : ℕ, ((p : ℝ)⁻¹) ^ j :=
            (summable_geometric_of_lt_one hr_pos.le hr_lt1).sum_le_tsum _
              (fun _ _ => pow_nonneg hr_pos.le _)
        _ = (1 - (p : ℝ)⁻¹)⁻¹ := tsum_geometric_of_lt_one hr_pos.le hr_lt1
    have hsimp : (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ = 1 / ((p : ℝ) - 1) := by
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    calc (p : ℝ)⁻¹ * ∑ j ∈ Finset.range y, ((p : ℝ)⁻¹) ^ j
        ≤ (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ := mul_le_mul_of_nonneg_left htsum hr_pos.le
      _ = 1 / ((p : ℝ) - 1) := hsimp
  -- Express s.selbergTerms d as product over primeFactors
  have hselb_d : s.selbergTerms d = ∏ p ∈ d.primeFactors, s.selbergTerms p := by
    rw [← s.selbergTerms_isMultiplicative.map_prod_of_subset_primeFactors _ _ Subset.rfl,
      Nat.prod_primeFactors_of_squarefree hd_sq]
  have hselb_2 : s.selbergTerms 2 = 1 := by
    rw [BoundingSieve.selbergTerms_apply]
    change nuFn 2 * ∏ p ∈ (2 : ℕ).primeFactors, (1 - nuFn p)⁻¹ = 1
    rw [Nat.prime_two.primeFactors, Finset.prod_singleton, nuFn_apply_prime Nat.prime_two]
    norm_num
  have hselb_O : ∀ p ∈ O, 2 / ((p : ℝ) - 1) ≤ s.selbergTerms p := by
    intro p hp
    have hp_prime := hO_prime p hp
    have hp1 := hO_mod4 p hp
    have hp5 : (5 : ℝ) ≤ p := by
      have h2 := hp_prime.two_le
      have : 5 ≤ p := by
        by_contra hlt; push Not at hlt
        interval_cases p
        · exact absurd hp1 (by decide)
        · exact absurd hp1 (by decide)
        · exact absurd hp_prime (by decide)
      exact_mod_cast this
    rw [BoundingSieve.selbergTerms_apply]
    change _ ≤ nuFn p * ∏ q ∈ p.primeFactors, (1 - nuFn q)⁻¹
    rw [hp_prime.primeFactors, Finset.prod_singleton, nuFn_apply_prime hp_prime, ite_eq_left hp1]
    have hsimp : (2 : ℝ) / (p : ℝ) * (1 - (2 : ℝ) / (p : ℝ))⁻¹ = 2 / ((p : ℝ) - 2) := by
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have hp2_ne : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp
    rw [hsimp]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hselb_split : s.selbergTerms d = ∏ p ∈ O, s.selbergTerms p := by
    rw [hselb_d]
    by_cases h2d : 2 ∈ d.primeFactors
    · have hdecomp : d.primeFactors = insert 2 O := (Finset.insert_erase h2d).symm
      rw [hdecomp, Finset.prod_insert (Finset.notMem_erase 2 _), hselb_2, one_mul]
    · have hOeq : O = d.primeFactors := Finset.erase_eq_of_notMem h2d
      rw [hOeq]
  have hc2_le1 : c2 ≤ 1 := by dsimp only [c2]; split_ifs <;> norm_num
  calc ∑ m ∈ S_d, (2 : ℝ) ^ O.card / (m : ℝ)
      = (2 : ℝ) ^ O.card * ∑ m ∈ S_d, ((m : ℝ)⁻¹) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [div_eq_mul_inv]
    _ ≤ (2 : ℝ) ^ O.card * (c2 * ∏ p ∈ O, ∑ e ∈ Finset.Icc 1 y, ((p : ℝ)⁻¹) ^ e) := by
        gcongr
    _ ≤ (2 : ℝ) ^ O.card * (1 * ∏ p ∈ O, (1 / ((p : ℝ) - 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hc2_le1
          (by gcongr with p hp; exact hgeom p hp)
          (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          (by norm_num)
    _ = ∏ p ∈ O, (2 / ((p : ℝ) - 1)) := by
        rw [one_mul, show (2 : ℝ) ^ O.card = ∏ _p ∈ O, (2 : ℝ) by rw [Finset.prod_const],
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => by ring
    _ ≤ ∏ p ∈ O, s.selbergTerms p := by
        clear hsum_inv_le hgeom hselb_d hselb_2 hselb_split hc2_le1 hc2_pos
        revert hO_prime hselb_O
        refine Finset.induction_on O ?_ ?_
        · intro _ _; simp
        · intro p s' hp ih hO_prime hselb_O
          rw [Finset.prod_insert hp, Finset.prod_insert hp]
          have hp_mem : p ∈ insert p s' := Finset.mem_insert_self p s'
          have hnonneg : 0 ≤ 2 / ((p : ℝ) - 1) := div_nonneg (by norm_num)
            (sub_nonneg.mpr (by exact_mod_cast (hO_prime p hp_mem).one_lt.le))
          exact mul_le_mul (hselb_O p hp_mem)
            (ih (fun q hq => hO_prime q (Finset.mem_insert_of_mem hq))
              (fun q hq => hselb_O q (Finset.mem_insert_of_mem hq)))
            (Finset.prod_nonneg fun q hq => div_nonneg (by norm_num)
              (sub_nonneg.mpr (by exact_mod_cast (hO_prime q (Finset.mem_insert_of_mem hq)).one_lt.le)))
            (le_trans hnonneg (hselb_O p hp_mem))
    _ = s.selbergTerms d := hselb_split.symm

private lemma G0_ge_dyadic {P : Finset ℕ} {z n y L : ℕ}
    (hL : 2 ^ (2 * L + 1) ≤ y) :
    let s := mkSieve P z n
    let Q := (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, p = 2 ∨ p % 4 = 1)
    (L : ℝ) / 16 ≤ ∑ d ∈ Q, s.selbergTerms d := by
  intro s Q
  set AllPairs := (Finset.Icc 1 y ×ˢ Finset.Icc 1 y).filter (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ y)
  set CopPairs := AllPairs.filter (fun p => p.1.Coprime p.2)
  -- Step 1: ∑_{AllPairs} 1/(A^2+B^2) ≤ 2 * ∑_{CopPairs} 1/(a^2+b^2)
  have hall_le_cop : ∑ p ∈ AllPairs, (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) ≤
      2 * ∑ p ∈ CopPairs, (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) := by
    have hprod_bound : ∑ p ∈ AllPairs, (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) ≤
        (∑ g ∈ Finset.Icc 1 y, (1 : ℝ) / (g : ℝ) ^ 2) *
          (∑ p ∈ CopPairs, (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      let ψ : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun p => (p.1.gcd p.2, (p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2))
      have hinj : Set.InjOn ψ (AllPairs : Set (ℕ × ℕ)) := by
        rintro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 heq
        simp only [ψ, Prod.mk.injEq] at heq
        rcases heq with ⟨hg, hA, hB⟩
        have h1A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A1 B1)
        have h1B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A1 B1)
        have h2A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A2 B2)
        have h2B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A2 B2)
        exact Prod.ext (by rw [← h1A, ← h2A, hA, hg]) (by rw [← h1B, ← h2B, hB, hg])
      have hterm : ∀ p ∈ AllPairs,
          (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) =
            (1 : ℝ) / ((ψ p).1 : ℝ) ^ 2 * ((1 : ℝ) / (((ψ p).2.1 ^ 2 + (ψ p).2.2 ^ 2 : ℕ) : ℝ)) := by
        rintro ⟨A, B⟩ hp
        dsimp only [ψ]
        set g := A.gcd B
        have hA : g * (A / g) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
        have hB : g * (B / g) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
        have hsq : A ^ 2 + B ^ 2 = g ^ 2 * ((A / g) ^ 2 + (B / g) ^ 2) := by
          calc A ^ 2 + B ^ 2 = (g * (A / g)) ^ 2 + (g * (B / g)) ^ 2 := by rw [hA, hB]
            _ = g ^ 2 * ((A / g) ^ 2 + (B / g) ^ 2) := by ring
        rw [hsq]
        push_cast
        rw [one_div, one_div, one_div, mul_inv]
      have hmaps : AllPairs.image ψ ⊆ Finset.Icc 1 y ×ˢ CopPairs := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨⟨A, B⟩, hAB, rfl⟩ := hx
        simp only [AllPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hAB
        rcases hAB with ⟨⟨⟨hA1, hAy⟩, ⟨hB1, hBy⟩⟩, hsq⟩
        set g := A.gcd B
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left B (by omega)
        have hg_le : g ≤ y := le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left A B)) hAy
        have hA_eq : g * (A / g) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
        have hB_eq : g * (B / g) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
        have ha1 : 1 ≤ A / g :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left A B)) hg_pos
        have hb1 : 1 ≤ B / g :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right A B)) hg_pos
        have hcop_ab : (A / g).Coprime (B / g) := Nat.coprime_div_gcd_div_gcd hg_pos
        have hsq_ab : (A / g) ^ 2 + (B / g) ^ 2 ≤ y := by
          have : (A / g) ^ 2 + (B / g) ^ 2 ≤ A ^ 2 + B ^ 2 := by
            have h1 : A / g ≤ A := Nat.div_le_self A g
            have h2 : B / g ≤ B := Nat.div_le_self B g
            nlinarith
          omega
        simp only [Finset.mem_product, Finset.mem_Icc, CopPairs, AllPairs, Finset.mem_filter, ψ]
        exact ⟨⟨hg_pos, hg_le⟩, ⟨⟨⟨ha1, le_trans (Nat.div_le_self A g) hAy⟩,
          ⟨hb1, le_trans (Nat.div_le_self B g) hBy⟩⟩, hsq_ab⟩, hcop_ab⟩
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun q : ℕ × (ℕ × ℕ) =>
        (1 : ℝ) / (q.1 : ℝ) ^ 2 * ((1 : ℝ) / ((q.2.1 ^ 2 + q.2.2 ^ 2 : ℕ) : ℝ))) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
    calc ∑ p ∈ AllPairs, (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ)
        ≤ (∑ g ∈ Finset.Icc 1 y, (1 : ℝ) / (g : ℝ) ^ 2) *
            (∑ p ∈ CopPairs, (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ)) := hprod_bound
      _ ≤ 2 * ∑ p ∈ CopPairs, (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right (sum_inv_sq_le_two y)
            (Finset.sum_nonneg fun _ _ => by positivity)
  -- Step 2: ∑_{CopPairs} 1/(a^2+b^2) ≤ ∑_{d ∈ Q} s.selbergTerms d
  have hcop_le_G0 : ∑ p ∈ CopPairs, (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) ≤
      ∑ d ∈ Q, s.selbergTerms d := by
    -- Group CopPairs by m = a^2 + b^2 ∈ Mset := (Icc 1 y).filter (fun m => ¬ 4 ∣ m ∧ ∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1)
    set Mset := (Finset.Icc 1 y).filter (fun m => ¬ 4 ∣ m ∧ ∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1)
    have hgroup_m : ∑ p ∈ CopPairs, (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) =
        ∑ m ∈ Mset, ∑ p ∈ CopPairs.filter (fun p => p.1 ^ 2 + p.2 ^ 2 = m),
          (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2)]
      rintro ⟨a, b⟩ hp
      simp only [CopPairs, AllPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hsq⟩, hcop⟩
      simp only [Mset, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by nlinarith, hsq⟩, coprime_sq_sum_not_dvd_four hcop,
        fun p hp' => coprime_sq_sum_primeFactors hcop hp'⟩
    have hbound_m : ∑ m ∈ Mset, ∑ p ∈ CopPairs.filter (fun p => p.1 ^ 2 + p.2 ^ 2 = m),
          (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) ≤
        ∑ m ∈ Mset, (2 : ℝ) ^ (m.primeFactors.erase 2).card / (m : ℝ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      simp only [Mset, Finset.mem_filter, Finset.mem_Icc] at hm
      have hconst : ∑ p ∈ CopPairs.filter (fun p => p.1 ^ 2 + p.2 ^ 2 = m),
            (1 : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℝ) =
          ((CopPairs.filter (fun p => p.1 ^ 2 + p.2 ^ 2 = m)).card : ℝ) / (m : ℝ) := by
        rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hconst]
      have hcard_le : (CopPairs.filter (fun p => p.1 ^ 2 + p.2 ^ 2 = m)).card ≤
          2 ^ (m.primeFactors.erase 2).card := by
        refine le_trans (Finset.card_le_card ?_) (card_coprime_sq_sum_le m hm.1.1 hm.2.1)
        rintro ⟨a, b⟩ hp
        simp only [CopPairs, AllPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        rcases hp with ⟨⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, _⟩, hcop⟩, hsum⟩
        exact ⟨⟨⟨ha1, by nlinarith⟩, ⟨hb1, by nlinarith⟩⟩, hcop, hsum⟩
      have hcard_r : ((CopPairs.filter (fun p => p.1 ^ 2 + p.2 ^ 2 = m)).card : ℝ) ≤
          (2 : ℝ) ^ (m.primeFactors.erase 2).card := by exact_mod_cast hcard_le
      exact div_le_div_of_nonneg_right hcard_r (Nat.cast_nonneg m)
    -- Group Mset by radical rad(m) = ∏ p ∈ m.primeFactors, p ∈ Q
    have hgroup_d : ∑ m ∈ Mset, (2 : ℝ) ^ (m.primeFactors.erase 2).card / (m : ℝ) =
        ∑ d ∈ Q, ∑ m ∈ Mset.filter (fun m => ∏ p ∈ m.primeFactors, p = d),
          (2 : ℝ) ^ (m.primeFactors.erase 2).card / (m : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : ℕ => ∏ p ∈ m.primeFactors, p)]
      intro m hm
      simp only [Mset, Finset.mem_filter, Finset.mem_Icc] at hm
      have hrad_sq : Squarefree (∏ p ∈ m.primeFactors, p) :=
        prod_primes_squarefree fun p hp => Nat.prime_of_mem_primeFactors hp
      have hrad_pf : (∏ p ∈ m.primeFactors, p).primeFactors = m.primeFactors :=
        primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
      have hrad_dvd : (∏ p ∈ m.primeFactors, p) ∣ m := Nat.prod_primeFactors_dvd m
      have hrad_pos : 1 ≤ ∏ p ∈ m.primeFactors, p :=
        Nat.pos_of_ne_zero (hrad_sq.ne_zero)
      have hrad_le : (∏ p ∈ m.primeFactors, p) ≤ y :=
        le_trans (Nat.le_of_dvd (by omega) hrad_dvd) hm.1.2
      simp only [Q, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hrad_pos, hrad_le⟩, hrad_sq, fun p hp => hm.2.2 p (hrad_pf ▸ hp)⟩
    rw [hgroup_m]
    refine hbound_m.trans ?_
    rw [hgroup_d]
    refine Finset.sum_le_sum fun d hd => ?_
    simp only [Q, Finset.mem_filter, Finset.mem_Icc] at hd
    have hfiber_sub : Mset.filter (fun m => ∏ p ∈ m.primeFactors, p = d) ⊆
        (Finset.Icc 1 y).filter (fun m => m.primeFactors = d.primeFactors ∧ ¬ 4 ∣ m) := by
      intro m hm
      simp only [Mset, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hpf : m.primeFactors = d.primeFactors := by
        rw [← hm.2, primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp]
      exact ⟨hm.1.1, hpf, hm.1.2.1⟩
    have hcongr : ∑ m ∈ Mset.filter (fun m => ∏ p ∈ m.primeFactors, p = d),
          (2 : ℝ) ^ (m.primeFactors.erase 2).card / (m : ℝ) =
        ∑ m ∈ Mset.filter (fun m => ∏ p ∈ m.primeFactors, p = d),
          (2 : ℝ) ^ (d.primeFactors.erase 2).card / (m : ℝ) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hpf : m.primeFactors = d.primeFactors := by
        rw [← (Finset.mem_filter.mp hm).2,
          primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp]
      rw [hpf]
    rw [hcongr]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hfiber_sub fun _ _ _ => by positivity).trans ?_
    exact sum_rad_fiber_le_selbergTerms hd.2.1 hd.2.2
  have hdyad := sum_inv_sq_sum_ge_dyadic y L hL
  linarith

private lemma G_ge_prod_mul_dyadic {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 3)
    {z n L : ℕ} (hzM : (∏ p ∈ P, p) ≤ z) (hL : 2 ^ (2 * L + 1) ≤ z / (∏ p ∈ P, p)) :
    let s := mkSieve P z n
    let D := s.prodPrimes.divisors.filter (· ≤ z)
    (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)) * ((L : ℝ) / 16) ≤ ∑ m ∈ D, s.selbergTerms m := by
  intro s D
  set M := ∏ p ∈ P, p
  set y := z / M
  set Q := (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, p = 2 ∨ p % 4 = 1)
  have hM_sq : Squarefree M := prod_primes_squarefree fun p hp => (hP p hp).1
  have hM_pf : M.primeFactors = P := primeFactors_prod_primes fun p hp => (hP p hp).1
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM_sq.ne_zero
  have hM_dvd : M ∣ s.prodPrimes := by
    have hsub : P ⊆ siftPrimes P z := by
      intro p hp
      simp only [siftPrimes, Finset.mem_filter, Finset.mem_Icc]
      have hp_le : p ≤ M := Nat.le_of_dvd hM_pos (Finset.dvd_prod_of_mem id hp)
      exact ⟨⟨(hP p hp).1.one_le, le_trans hp_le hzM⟩, (hP p hp).1, Or.inr (Or.inr hp)⟩
    exact Finset.prod_dvd_prod_of_subset P (siftPrimes P z) id hsub
  -- Factor ∑_{d1 ∣ M} selbergTerms d1 = ∏_{p ∈ P} p / (p - 1)
  have hsum_M : ∑ d1 ∈ M.divisors, s.selbergTerms d1 = ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) := by
    have h1 := BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv (s := s) hM_dvd
    rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hM_dvd] at h1
    rw [h1, BoundingSieve.selbergTerms_apply]
    have hnu_ne : s.nu M ≠ 0 := s.nu_ne_zero hM_dvd
    calc s.nu M * (∏ p ∈ M.primeFactors, (1 - s.nu p)⁻¹) * (s.nu M)⁻¹
        = ∏ p ∈ M.primeFactors, (1 - s.nu p)⁻¹ := by field_simp
      _ = ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) := by
          rw [hM_pf]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hp_prime := (hP p hp).1
          have hp3 := (hP p hp).2
          change (1 - nuFn p)⁻¹ = _
          rw [nuFn_apply_prime hp_prime, ite_eq_right (by omega : ¬ p % 4 = 1)]
          have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
          have hp_ne : (p : ℝ) ≠ 0 := by linarith
          have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp
  -- Every d2 ∈ Q is coprime to M and divides s.prodPrimes
  have hQ_props : ∀ d2 ∈ Q, M.Coprime d2 ∧ d2 ∣ s.prodPrimes := by
    intro d2 hd2
    simp only [Q, Finset.mem_filter, Finset.mem_Icc] at hd2
    have hcop : M.Coprime d2 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      let p := (M.gcd d2).minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      have hpM : p ∣ M := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left M d2)
      have hpd2 : p ∣ d2 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right M d2)
      have hpP : p ∈ P := hM_pf ▸ Nat.mem_primeFactors.mpr ⟨hp, hpM, hM_sq.ne_zero⟩
      have hp_d2pf : p ∈ d2.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd2, by omega⟩
      have h3 := (hP p hpP).2
      rcases hd2.2.2 p hp_d2pf with h2 | h1 <;> omega
    have hd2_dvd : d2 ∣ s.prodPrimes := by
      rw [← Nat.prod_primeFactors_of_squarefree hd2.2.1]
      have hsub : d2.primeFactors ⊆ siftPrimes P z := by
        intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_le : p ≤ z := le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
          (le_trans hd2.1.2 (Nat.div_le_self z M))
        simp only [siftPrimes, Finset.mem_filter, Finset.mem_Icc]
        rcases hd2.2.2 p hp with h2 | h1
        · exact ⟨⟨hp_prime.one_le, hp_le⟩, hp_prime, Or.inl h2⟩
        · exact ⟨⟨hp_prime.one_le, hp_le⟩, hp_prime, Or.inr (Or.inl h1)⟩
      exact Finset.prod_dvd_prod_of_subset d2.primeFactors (siftPrimes P z) id hsub
    exact ⟨hcop, hd2_dvd⟩
  -- Inject M.divisors ×ˢ Q into D via (d1, d2) ↦ d1 * d2
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (M.divisors ×ˢ Q : Finset (ℕ × ℕ)) := by
    rintro ⟨d1, e1⟩ h1 ⟨d2, e2⟩ h2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
    have hd1_dvd : d1 ∣ M := Nat.dvd_of_mem_divisors h1.1
    have hd2_dvd : d2 ∣ M := Nat.dvd_of_mem_divisors h2.1
    have hcop1 : M.Coprime e1 := (hQ_props e1 h1.2).1
    have hcop2 : M.Coprime e2 := (hQ_props e2 h2.2).1
    have hg1 : (d1 * e1).gcd M = d1 := by
      rw [hcop1.symm.gcd_mul_right_cancel d1, Nat.gcd_eq_left hd1_dvd]
    have hg2 : (d2 * e2).gcd M = d2 := by
      rw [hcop2.symm.gcd_mul_right_cancel d2, Nat.gcd_eq_left hd2_dvd]
    have hd_eq : d1 = d2 := by rw [← hg1, ← hg2, heq]
    have hd1_pos : 0 < d1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hM_sq.ne_zero hd1_dvd)
    have he_eq : e1 = e2 := Nat.eq_of_mul_eq_mul_left hd1_pos (hd_eq ▸ heq)
    exact Prod.ext hd_eq he_eq
  have hmaps : (M.divisors ×ˢ Q).image (fun p : ℕ × ℕ => p.1 * p.2) ⊆ D := by
    intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨⟨d1, d2⟩, hmem, rfl⟩ := hr
    simp only [Finset.mem_product] at hmem
    have hd1_dvd : d1 ∣ M := Nat.dvd_of_mem_divisors hmem.1
    have ⟨hcop, hd2_dvd⟩ := hQ_props d2 hmem.2
    have hcop12 : d1.Coprime d2 := hcop.coprime_dvd_left hd1_dvd
    have hd1_le : d1 ≤ M := Nat.le_of_dvd hM_pos hd1_dvd
    have hd2_le : d2 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem.2).1).2
    have hle_z : d1 * d2 ≤ z := by
      calc d1 * d2 ≤ M * y := Nat.mul_le_mul hd1_le hd2_le
        _ ≤ z := Nat.mul_div_le z M
    simp only [D, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hcop12.mul_dvd_of_dvd_of_dvd (hd1_dvd.trans hM_dvd) hd2_dvd, s.prodPrimes_ne_zero⟩, hle_z⟩
  have hprod_ge : (∑ d1 ∈ M.divisors, s.selbergTerms d1) * (∑ d2 ∈ Q, s.selbergTerms d2) ≤
      ∑ m ∈ D, s.selbergTerms m := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hmul_eq : ∑ p ∈ M.divisors ×ˢ Q, s.selbergTerms p.1 * s.selbergTerms p.2 =
        ∑ p ∈ M.divisors ×ˢ Q, s.selbergTerms (p.1 * p.2) := by
      refine Finset.sum_congr rfl fun ⟨d1, d2⟩ hmem => ?_
      simp only [Finset.mem_product] at hmem
      have hcop12 : d1.Coprime d2 := (hQ_props d2 hmem.2).1.coprime_dvd_left (Nat.dvd_of_mem_divisors hmem.1)
      rw [s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop12]
    rw [hmul_eq, ← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun m hm _ =>
      (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)).le
  have hG0 := G0_ge_dyadic (P := P) (z := z) (n := n) hL
  have hB_nonneg : 0 ≤ ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_nonneg fun p hp => by
      have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (hP p hp).1.one_lt
      exact div_nonneg (by linarith) (by linarith)
  calc (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)) * ((L : ℝ) / 16)
      ≤ (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)) * (∑ d2 ∈ Q, s.selbergTerms d2) :=
        mul_le_mul_of_nonneg_left hG0 hB_nonneg
    _ = (∑ d1 ∈ M.divisors, s.selbergTerms d1) * (∑ d2 ∈ Q, s.selbergTerms d2) := by rw [hsum_M]
    _ ≤ ∑ m ∈ D, s.selbergTerms m := hprod_ge

private lemma final_arith_contradiction {n_r a_r pi_r G_r B_r z_r k_r L_r : ℝ}
    (hk_pos : 0 < k_r) (hn_pos : 0 < n_r) (hB_gt : 10000 < B_r)
    (hL_ge : k_r / 5 ≤ L_r) (hG_lower : B_r * (L_r / 16) ≤ G_r)
    (hpi_lower : n_r / (10 * k_r) ≤ pi_r) (ha_sieve : a_r ≤ n_r / G_r + z_r ^ 4)
    (hz4_le : z_r ^ 4 * (250 * k_r) ≤ n_r) (h_hyp : pi_r ≤ 5 * a_r) : False := by
  have hB_pos : 0 < B_r := by linarith
  have hG_ge_k : B_r * k_r / 80 ≤ G_r := by
    have h1 : B_r * (k_r / 5 / 16) ≤ B_r * (L_r / 16) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL_ge (by norm_num)) hB_pos.le
    calc B_r * k_r / 80 = B_r * (k_r / 5 / 16) := by ring
      _ ≤ B_r * (L_r / 16) := h1
      _ ≤ G_r := hG_lower
  have hBk80_pos : 0 < B_r * k_r / 80 := by positivity
  have hmain_bound : 5 * (n_r / G_r) ≤ n_r / (25 * k_r) := by
    have hdiv : n_r / G_r ≤ n_r / (B_r * k_r / 80) :=
      div_le_div_of_nonneg_left hn_pos.le hBk80_pos hG_ge_k
    have hstep : 5 * (n_r / (B_r * k_r / 80)) = 400 * n_r / (B_r * k_r) := by ring
    have h400 : 400 * n_r / (B_r * k_r) ≤ n_r / (25 * k_r) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 < n_r * k_r := mul_pos hn_pos hk_pos
      nlinarith
    linarith
  have herr_bound : 5 * z_r ^ 4 ≤ n_r / (50 * k_r) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 50 * k_r)]
    linarith
  have h3 : n_r / (25 * k_r) + n_r / (50 * k_r) < n_r / (10 * k_r) := by
    have hpos : 0 < n_r / k_r := div_pos hn_pos hk_pos
    have h1 : n_r / (25 * k_r) = (1 / 25 : ℝ) * (n_r / k_r) := by ring
    have h2 : n_r / (50 * k_r) = (1 / 50 : ℝ) * (n_r / k_r) := by ring
    have h4 : n_r / (10 * k_r) = (1 / 10 : ℝ) * (n_r / k_r) := by ring
    rw [h1, h2, h4]
    linarith
  linarith

end DisproofHelpers

/--
The part of the stronger conjecture that survives the counterexample to its upper bound:
$5 a(n) \ge \pi(n)$ for $n > 1$, together with the three claimed equalities
$\pi(2) = a(2)$, $\pi(10) = a(10)$ and $a(12) = \pi(12)/5$.

This conjunction is false: by choosing $n = 2^{5k} \prod_{p \in P} p$ for a finite set $P$ of
primes $p \equiv 3 \pmod{4}$ with $\prod_{p \in P} \frac{p}{p-1} > 10000$ and sufficiently large
$k$, a Selberg upper-bound sieve shows $5 a(n) < \pi(n)$.
-/
theorem conjecture2_variants_without_upper_bound :
    ¬ ((∀ n : ℕ, 1 < n → 5 * a n ≥ Nat.primeCounting n) ∧
    Nat.primeCounting 2 = a 2 ∧
    Nat.primeCounting 10 = a 10 ∧
    5 * a 12 = Nat.primeCounting 12) := by
  rintro ⟨h_lower, -, -, -⟩
  obtain ⟨P, hP, hB_gt⟩ := exists_primes_mod4_eq3_prod_gt 10000
  set B : ℝ := ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)
  set M : ℕ := ∏ p ∈ P, p
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => (hP p hp).1.pos
  -- Choose k ≥ 15 large enough that 2 * M ≤ 2 ^ (k / 2)
  set k : ℕ := max 16 (2 * (2 * M + 1))
  have hk15 : 15 ≤ k := by omega
  have h2M_le : 2 * M ≤ 2 ^ (k / 2) := by
    have hk2 : 2 * M + 1 ≤ k / 2 := by omega
    exact le_of_lt <| calc
      2 * M < 2 * M + 1 := by omega
      _ ≤ k / 2 := hk2
      _ < 2 ^ (k / 2) := Nat.lt_two_pow_self
  set L : ℕ := k / 4
  set z : ℕ := 2 ^ k
  set n : ℕ := 2 ^ (5 * k) * M
  have hM_le_z : M ≤ z := by
    calc M ≤ 2 * M := by omega
      _ ≤ 2 ^ (k / 2) := h2M_le
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL_bound : 2 ^ (2 * L + 1) ≤ z / M := by
    rw [Nat.le_div_iff_mul_le hM_pos]
    have hexp : 2 * L + 1 ≤ k / 2 + 1 := by omega
    calc 2 ^ (2 * L + 1) * M
        ≤ 2 ^ (k / 2 + 1) * M := Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by norm_num) hexp)
      _ = 2 ^ (k / 2) * (2 * M) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (k / 2) * 2 ^ (k / 2) := Nat.mul_le_mul_left _ h2M_le
      _ = 2 ^ (k / 2 + k / 2) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hz1 : 1 ≤ z := Nat.one_le_two_pow
  have hzn : z < n := by
    have hlt : 2 ^ k < 2 ^ (5 * k) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    calc z = 2 ^ k * 1 := (mul_one _).symm
      _ < 2 ^ (5 * k) * 1 := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      _ ≤ 2 ^ (5 * k) * M := Nat.mul_le_mul_left _ hM_pos
  have hn_gt1 : 1 < n := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2n : 2 ∣ n := by
    have h2pow : 2 ∣ 2 ^ (5 * k) := dvd_pow_self 2 (by omega)
    exact dvd_mul_of_dvd_left h2pow M
  have hMn : M ∣ n := dvd_mul_left M (2 ^ (5 * k))
  have h1n : ∀ q, q.Prime → q % 4 = 1 → ¬ q ∣ n := by
    intro q hq hq1 hdvd
    rcases hq.dvd_mul.mp hdvd with hq2 | hqM
    · have hq_dvd_2 : q ∣ 2 := hq.dvd_of_dvd_pow hq2
      have hle := Nat.le_of_dvd (by norm_num) hq_dvd_2
      have := hq.two_le
      omega
    · have hqP : q ∈ P := by
        have hmem : q ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqM, hM_pos.ne'⟩
        rwa [primeFactors_prod_primes (fun p hp => (hP p hp).1)] at hmem
      have hq3 := (hP q hqP).2
      omega
  -- Lower bound on π(n) via Chebyshev
  have hn_lo : 2 ^ (5 * k) ≤ n := Nat.le_mul_of_pos_right _ hM_pos
  have hn_hi : n + 1 ≤ 2 ^ (6 * k) := by
    calc n + 1 ≤ 2 * n := by omega
      _ = 2 ^ (5 * k) * (2 * M) := by ring
      _ ≤ 2 ^ (5 * k) * 2 ^ (k / 2) := Nat.mul_le_mul_left _ h2M_le
      _ = 2 ^ (5 * k + k / 2) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (6 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpi_lower : (n : ℝ) / (10 * k) ≤ (Nat.primeCounting n : ℝ) :=
    primeCounting_lower_bound hk15 hn_lo hn_hi
  -- Upper bound on a(n) via Selberg sieve + G lower bound
  have hsieve := selberg_sieve_bound hP hz1 hzn h2n hMn h1n
  dsimp only at hsieve
  have hG_lower := G_ge_prod_mul_dyadic (n := n) hP hM_le_z hL_bound
  dsimp only at hG_lower
  have hL_ge : (k : ℝ) / 5 ≤ (L : ℝ) := by
    have hnat : k ≤ 5 * L := by omega
    have hreal : (k : ℝ) ≤ 5 * (L : ℝ) := by exact_mod_cast hnat
    linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hz4_le : (z : ℝ) ^ 4 * (250 * (k : ℝ)) ≤ (n : ℝ) := by
    have hnat : z ^ 4 * (250 * k) ≤ n := by
      have h2k : 250 * k ≤ 2 ^ k := two_pow_ge_250_mul k hk15
      calc z ^ 4 * (250 * k) ≤ z ^ 4 * 2 ^ k := Nat.mul_le_mul_left _ h2k
        _ = (2 ^ k) ^ 4 * 2 ^ k := rfl
        _ = 2 ^ (5 * k) := by rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ 2 ^ (5 * k) * M := Nat.le_mul_of_pos_right _ hM_pos
    exact_mod_cast hnat
  have h_hyp : (Nat.primeCounting n : ℝ) ≤ 5 * (a n : ℝ) := by
    exact_mod_cast h_lower n hn_gt1
  exact final_arith_contradiction hk_pos hn_pos hB_gt hL_ge hG_lower hpi_lower hsieve hz4_le h_hyp

end OeisA69004
