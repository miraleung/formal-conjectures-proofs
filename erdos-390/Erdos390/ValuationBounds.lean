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
public import Erdos390.SmoothU
public import Erdos390.UpperMid
public import Erdos390.UpperGlue

/-!
# Prime-Valuation Bounds, Divisor Thinning, and Stage 3 Wrapper for Erdős Problem 390

This file provides elementary prime-valuation upper and lower bounds for
`Erdos390SmoothU.smoothU` and `Nat.choose (2 * n) n`, multiplicity bounds for
divisor-valued functions on `(2n, 2n + t]`, greedy divisor thinning preserving
`w' u ∣ w u`, and a direct `smoothU` wrapper around `Erdos390UpperMid.exists_T_mid`.
-/

@[expose] public section

open Filter Asymptotics Topology

namespace Erdos390ValuationBounds

/-! ### Section 1: Multiplicity Bounds on `(a, a + t]` -/

/-- The number of multiples of `c > 0` in `(a, a + t]` is at most `t / c + 1`. -/
theorem card_filter_dvd_Ioc_le (a t c : ℕ) (hc : 0 < c) :
    ((Finset.Ioc a (a + t)).filter (fun u ↦ c ∣ u)).card ≤ t / c + 1 := by
  rw [Erdos390SmoothU.card_filter_dvd_Ioc a (a + t) c hc]
  have ha := Nat.div_add_mod a c
  have hma := Nat.mod_lt a hc
  have ht := Nat.div_add_mod t c
  have hmt := Nat.mod_lt t hc
  have hlt : a + t < c * (a / c + t / c + 2) := by nlinarith
  have hdiv : (a + t) / c < a / c + t / c + 2 :=
    (Nat.div_lt_iff_lt_mul hc).mpr (by linarith)
  have hle : (a + t) / c ≤ (t / c + 1) + a / c := by linarith
  exact Nat.sub_le_of_le_add hle

/-- For any `U ⊆ (2n, 2n + t]` and divisor map `f` (`f u ∣ u` on `U`), each value `c > 0`
occurs at most `t / c + 1` times. -/
theorem card_filter_eq_of_dvd_le {n t c : ℕ} {U : Finset ℕ} {f : ℕ → ℕ}
    (hc : 0 < c) (hU : U ⊆ Finset.Ioc (2 * n) (2 * n + t)) (hf : ∀ u ∈ U, f u ∣ u) :
    (U.filter (fun u ↦ f u = c)).card ≤ t / c + 1 := by
  have hsub : U.filter (fun u ↦ f u = c) ⊆
      (Finset.Ioc (2 * n) (2 * n + t)).filter (fun u ↦ c ∣ u) := by
    intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    refine ⟨hU hu.1, ?_⟩
    rw [← hu.2]
    exact hf u hu.1
  exact (Finset.card_le_card hsub).trans (card_filter_dvd_Ioc_le (2 * n) t c hc)

/-! ### Section 2: Valuation Lower and Upper Bounds for `smoothU` -/

/-- Lower bound `t / q ≤ v_q(∏ smoothU n t (2 * M_cut))` for primes
`q ∈ [4 * M_cut, n / M_cut]` whenever `t ≤ n`. -/
theorem factorization_prod_U_ge_div {n t q : ℕ} (hq : q.Prime)
    (hq_lo : 4 * Erdos390UpperMid.M_cut ≤ q) (hq_hi : q ≤ n / Erdos390UpperMid.M_cut) (ht : t ≤ n) :
    t / q ≤ (∏ u ∈ Erdos390SmoothU.smoothU n t (2 * Erdos390UpperMid.M_cut), u).factorization q := by
  set M := 2 * Erdos390UpperMid.M_cut
  have hMcut_pos : 0 < Erdos390UpperMid.M_cut := by
    have := Erdos390UpperMid.M_cut_ge
    omega
  have hdiv_eq : 2 * n / M = n / Erdos390UpperMid.M_cut :=
    Nat.mul_div_mul_left n Erdos390UpperMid.M_cut (by omega : 0 < 2)
  set S := (Finset.Ioc (2 * n) (2 * n + t)).filter (fun u ↦ q ∣ u)
  have hS_sub : S ⊆ Erdos390SmoothU.smoothU n t M := by
    intro u hu
    simp only [S, Finset.mem_filter] at hu
    rw [Erdos390SmoothU.mem_smoothU]
    refine ⟨hu.1, fun p hp hpu ↦ ?_⟩
    rw [hdiv_eq]
    rcases hu.2 with ⟨m, rfl⟩
    have hm_pos : 0 < m := by
      have h1 := (Finset.mem_Ioc.mp hu.1).1
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at h1
      · exact Nat.pos_of_ne_zero hm0
    rcases hp.dvd_mul.mp hpu with hpq | hpm
    · have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      omega
    · have hp_le_m : p ≤ m := Nat.le_of_dvd hm_pos hpm
      have hu_hi : q * m ≤ 2 * n + t := (Finset.mem_Ioc.mp hu.1).2
      have hMm : Erdos390UpperMid.M_cut * m ≤ n := by nlinarith
      have hm_le : m ≤ n / Erdos390UpperMid.M_cut :=
        (Nat.le_div_iff_mul_le hMcut_pos).mpr (by linarith)
      omega
  have hU_ne : ∀ u ∈ Erdos390SmoothU.smoothU n t M, u ≠ 0 :=
    fun u hu ↦ (Erdos390SmoothU.mem_smoothU_pos hu).ne'
  rw [Nat.factorization_prod_apply hU_ne]
  have hS_card_le : S.card ≤ ∑ u ∈ Erdos390SmoothU.smoothU n t M, u.factorization q := by
    calc S.card
      _ = ∑ _u ∈ S, 1 := by simp
      _ ≤ ∑ u ∈ S, u.factorization q := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          simp only [S, Finset.mem_filter] at hu
          have hu_ne : u ≠ 0 := by
            have := (Finset.mem_Ioc.mp hu.1).1
            omega
          exact (hq.pow_dvd_iff_le_factorization hu_ne).mp (by simpa using hu.2)
      _ ≤ ∑ u ∈ Erdos390SmoothU.smoothU n t M, u.factorization q :=
          Finset.sum_le_sum_of_subset hS_sub
  refine le_trans ?_ hS_card_le
  rw [Erdos390SmoothU.card_filter_dvd_Ioc (2 * n) (2 * n + t) q hq.pos]
  have hmul : q * (2 * n / q + t / q) ≤ 2 * n + t := by
    have h1 := Nat.mul_div_le (2 * n) q
    have h2 := Nat.mul_div_le t q
    linarith
  have hle : 2 * n / q + t / q ≤ (2 * n + t) / q :=
    (Nat.le_div_iff_mul_le hq.pos).mpr (by linarith)
  omega

/-- Helper geometric sum `∑ j ∈ Icc 1 K, ((q : ℝ) ^ j)⁻¹ ≤ 1 / (q - 1)` for `q ≥ 2`. -/
private lemma sum_inv_pow_Icc_le {q : ℕ} (hq : 2 ≤ q) (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, ((q : ℝ) ^ j)⁻¹ ≤ 1 / ((q : ℝ) - 1) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hinv_ne : (q : ℝ)⁻¹ ≠ 1 := by
    intro h
    have : (q : ℝ) = 1 := by simpa using congr_arg Inv.inv h
    linarith
  have hsum : ∑ j ∈ Finset.Icc 1 K, ((q : ℝ) ^ j)⁻¹ =
      (q : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ((q : ℝ)⁻¹) ^ k := by
    induction K with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, ih, Finset.sum_range_succ, mul_add, inv_pow, pow_succ']
      ring
  rw [hsum, geom_sum_eq hinv_ne]
  have hclosed : (q : ℝ)⁻¹ * ((((q : ℝ)⁻¹) ^ K - 1) / ((q : ℝ)⁻¹ - 1)) =
      (1 - ((q : ℝ)⁻¹) ^ K) / ((q : ℝ) - 1) := by
    have h1q : (q : ℝ) - 1 ≠ 0 := hq1_pos.ne'
    have h1q' : 1 - (q : ℝ) ≠ 0 := by linarith
    have hsub : (q : ℝ)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hinv_ne
    field_simp [hq0, h1q, h1q', hsub]
    ring
  rw [hclosed]
  refine div_le_div_of_nonneg_right ?_ hq1_pos.le
  have : 0 ≤ ((q : ℝ)⁻¹) ^ K := by positivity
  linarith

/-- Helper: `v_q(∏ smoothU n t M) ≤ (∑ j ∈ Icc 1 (Nat.log q (2n + t)), t / q^j) + Nat.log q (2n + t)`. -/
private lemma factorization_prod_smoothU_le_sum_div (n t M q : ℕ) (hq : q.Prime) :
    (∏ u ∈ Erdos390SmoothU.smoothU n t M, u).factorization q ≤
      (∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), t / q ^ j) + Nat.log q (2 * n + t) := by
  rw [Erdos390SmoothU.factorization_prod_eq_sum_card_filter hq (Erdos390SmoothU.smoothU_subset n t M)]
  calc ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)),
        ((Erdos390SmoothU.smoothU n t M).filter (fun u ↦ q ^ j ∣ u)).card
    _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)),
          ((Finset.Ioc (2 * n) (2 * n + t)).filter (fun u ↦ q ^ j ∣ u)).card := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact Finset.card_le_card
          (Finset.filter_subset_filter _ (Erdos390SmoothU.smoothU_subset n t M))
    _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), (t / q ^ j + 1) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact card_filter_dvd_Ioc_le (2 * n) t (q ^ j) (pow_pos hq.pos j)
    _ = (∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), t / q ^ j) + Nat.log q (2 * n + t) := by
        rw [Finset.sum_add_distrib]
        simp

/-- For `2n + t < q^2`, `v_q(∏ smoothU n t M) ≤ t / q + 1`. -/
theorem factorization_prod_U_le_of_sq_gt (n t M q : ℕ) (hq : q.Prime)
    (hsq : 2 * n + t < q ^ 2) :
    (∏ u ∈ Erdos390SmoothU.smoothU n t M, u).factorization q ≤ t / q + 1 := by
  rw [Erdos390SmoothU.factorization_prod_eq_sum_card_filter hq (Erdos390SmoothU.smoothU_subset n t M)]
  have hlog : Nat.log q (2 * n + t) ≤ 1 := by
    rcases eq_or_ne (2 * n + t) 0 with h0 | hne
    · simp [h0]
    · have hlt : Nat.log q (2 * n + t) < 2 := Nat.log_lt_of_lt_pow hne hsq
      omega
  have hsum_le : ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)),
        ((Erdos390SmoothU.smoothU n t M).filter (fun u ↦ q ^ j ∣ u)).card ≤
      ((Erdos390SmoothU.smoothU n t M).filter (fun u ↦ q ^ 1 ∣ u)).card := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlog with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  refine hsum_le.trans ?_
  have hsub : ((Erdos390SmoothU.smoothU n t M).filter (fun u ↦ q ^ 1 ∣ u)).card ≤
      ((Finset.Ioc (2 * n) (2 * n + t)).filter (fun u ↦ q ∣ u)).card := by
    simp only [pow_one]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Erdos390SmoothU.smoothU_subset n t M))
  exact hsub.trans (card_filter_dvd_Ioc_le (2 * n) t q hq.pos)

/-- Real geometric upper bound on `v_q(∏ smoothU n t M)` for every prime `q`. -/
theorem factorization_prod_U_le_geo_real (n t M q : ℕ) (hq : q.Prime) :
    ((∏ u ∈ Erdos390SmoothU.smoothU n t M, u).factorization q : ℝ) ≤
      (t : ℝ) / ((q : ℝ) - 1) + (Nat.log q (2 * n + t) + 1 : ℝ) := by
  have hnat := factorization_prod_smoothU_le_sum_div n t M q hq
  have hcast : ((∏ u ∈ Erdos390SmoothU.smoothU n t M, u).factorization q : ℝ) ≤
      (∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), ((t / q ^ j : ℕ) : ℝ)) +
        (Nat.log q (2 * n + t) : ℝ) := by
    exact_mod_cast hnat
  have hsum : ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), ((t / q ^ j : ℕ) : ℝ) ≤
      (t : ℝ) / ((q : ℝ) - 1) := by
    calc ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), ((t / q ^ j : ℕ) : ℝ)
      _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), (t : ℝ) * ((q : ℝ) ^ j)⁻¹ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hqj_pos : (0 : ℝ) < (q : ℝ) ^ j := pow_pos (by exact_mod_cast hq.pos) j
          rw [← div_eq_mul_inv, le_div_iff₀ hqj_pos]
          have hmul : q ^ j * (t / q ^ j) ≤ t := Nat.mul_div_le t (q ^ j)
          have hmulR : ((q : ℝ) ^ j) * ((t / q ^ j : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hmul
          linarith
      _ = (t : ℝ) * ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), ((q : ℝ) ^ j)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ (t : ℝ) * (1 / ((q : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_pow_Icc_le hq.two_le _) (Nat.cast_nonneg t)
      _ = (t : ℝ) / ((q : ℝ) - 1) := by ring
  linarith

/-- Natural-number geometric upper bound on `v_q(∏ smoothU n t M)` for every prime `q`:
`v_q(∏ smoothU) ≤ t / q + t / q^2 + (t / (q^2 * (q - 1)) + 1) + Nat.log q (2n + t)`. -/
theorem factorization_prod_U_le_geo (n t M q : ℕ) (hq : q.Prime) :
    (∏ u ∈ Erdos390SmoothU.smoothU n t M, u).factorization q ≤
      t / q + t / q ^ 2 + (t / (q ^ 2 * (q - 1)) + 1) + Nat.log q (2 * n + t) := by
  refine (factorization_prod_smoothU_le_sum_div n t M q hq).trans ?_
  suffices hsum : ∑ j ∈ Finset.Icc 1 (Nat.log q (2 * n + t)), t / q ^ j ≤
      t / q + t / q ^ 2 + (t / (q ^ 2 * (q - 1)) + 1) by
    omega
  set K := Nat.log q (2 * n + t)
  by_cases hK2 : K ≤ 2
  · interval_cases K
    · simp
    · simp
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    · have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc]
      simp
  · have hK3 : 3 ≤ K := by omega
    have hsplit : Finset.Icc 1 K = insert 1 (insert 2 (Finset.Icc 3 K)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), pow_one]
    suffices htail : ∑ j ∈ Finset.Icc 3 K, t / q ^ j ≤ t / (q ^ 2 * (q - 1)) + 1 by
      omega
    have hq2 : 2 ≤ q := hq.two_le
    have hq2_pos : 0 < q ^ 2 * (q - 1) := by
      have : 0 < q ^ 2 := pow_pos hq.pos 2
      have : 0 < q - 1 := by omega
      positivity
    have htailR : (∑ j ∈ Finset.Icc 3 K, ((t / q ^ j : ℕ) : ℝ)) ≤
        (t : ℝ) / ((q ^ 2 * (q - 1) : ℕ) : ℝ) := by
      have hshift : ∑ j ∈ Finset.Icc 3 K, ((t / q ^ j : ℕ) : ℝ) ≤
          ((t : ℝ) / (q : ℝ) ^ 2) * ∑ i ∈ Finset.Icc 1 (K - 2), ((q : ℝ) ^ i)⁻¹ := by
        have hbij : ∑ i ∈ Finset.Icc 1 (K - 2), ((q : ℝ) ^ i)⁻¹ =
            ∑ j ∈ Finset.Icc 3 K, ((q : ℝ) ^ (j - 2))⁻¹ := by
          refine Finset.sum_bij (fun i _ ↦ i + 2) ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_Icc] at hi ⊢
            omega
          · intro i₁ _ i₂ _ h; omega
          · intro j hj
            simp only [Finset.mem_Icc] at hj
            exact ⟨j - 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro i _
            simp
        rw [hbij, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj3 : 3 ≤ j := (Finset.mem_Icc.mp hj).1
        have hqj_pos : (0 : ℝ) < (q : ℝ) ^ j := pow_pos (by exact_mod_cast hq.pos) j
        have hpow : (q : ℝ) ^ 2 * (q : ℝ) ^ (j - 2) = (q : ℝ) ^ j := by
          rw [← pow_add]
          congr 1
          omega
        have hrhs : (t : ℝ) / (q : ℝ) ^ 2 * ((q : ℝ) ^ (j - 2))⁻¹ = (t : ℝ) / (q : ℝ) ^ j := by
          rw [← div_eq_mul_inv, div_div, hpow]
        rw [hrhs, le_div_iff₀ hqj_pos]
        have hmul : q ^ j * (t / q ^ j) ≤ t := Nat.mul_div_le t (q ^ j)
        have hmulR : ((q : ℝ) ^ j) * ((t / q ^ j : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hmul
        linarith
      calc ∑ j ∈ Finset.Icc 3 K, ((t / q ^ j : ℕ) : ℝ)
        _ ≤ ((t : ℝ) / (q : ℝ) ^ 2) * ∑ i ∈ Finset.Icc 1 (K - 2), ((q : ℝ) ^ i)⁻¹ := hshift
        _ ≤ ((t : ℝ) / (q : ℝ) ^ 2) * (1 / ((q : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_pow_Icc_le hq2 _) (by positivity)
        _ = (t : ℝ) / ((q ^ 2 * (q - 1) : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one,
              div_mul_div_comm, mul_one]
    have hdiv_lt : (t : ℝ) / ((q ^ 2 * (q - 1) : ℕ) : ℝ) <
        ((t / (q ^ 2 * (q - 1)) + 1 : ℕ) : ℝ) := by
      have hden_pos : (0 : ℝ) < ((q ^ 2 * (q - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hq2_pos
      rw [div_lt_iff₀ hden_pos]
      have h1 : t < (q ^ 2 * (q - 1)) * (t / (q ^ 2 * (q - 1)) + 1) := by
        have := Nat.div_add_mod t (q ^ 2 * (q - 1))
        have := Nat.mod_lt t hq2_pos
        nlinarith
      have hR : (t : ℝ) < ((q ^ 2 * (q - 1) : ℕ) : ℝ) * ((t / (q ^ 2 * (q - 1)) + 1 : ℕ) : ℝ) := by
        exact_mod_cast h1
      linarith
    have hlt_cast : ((∑ j ∈ Finset.Icc 3 K, t / q ^ j : ℕ) : ℝ) <
        ((t / (q ^ 2 * (q - 1)) + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact lt_of_le_of_lt htailR hdiv_lt
    exact Nat.le_of_lt (Nat.cast_lt.mp hlt_cast)

/-! ### Section 3: Central Binomial Valuation Bound for `2n < p^2` -/

/-- If `2n < p^2` for prime `p`, then `v_p(choose (2n) n) ≤ 1`. -/
theorem factorization_choose_le_one_of_sq_gt {n p : ℕ} (hp : p.Prime) (hsq : 2 * n < p ^ 2) :
    (Nat.choose (2 * n) n).factorization p ≤ 1 := by
  refine (Erdos390UpperGlue.factorization_choose_le_log n p hp).trans ?_
  rcases eq_or_ne (2 * n) 0 with h0 | hne
  · simp [h0]
  · have hlt : Nat.log p (2 * n) < 2 := Nat.log_lt_of_lt_pow hne hsq
    omega

/-! ### Section 4: Greedy Divisor Thinning -/

/-- Helper: given `m ≠ 0` and `e : ℕ → ℕ`, constructing `∏ q ∈ m.primeFactors, q ^ (m.factorization q - e q)`
yields a divisor `m' ∣ m` with `m'.factorization q = m.factorization q - e q` for all `q`. -/
private lemma exists_divisor_sub_factorization {m : ℕ} (hm : m ≠ 0) (e : ℕ → ℕ) :
    ∃ m' : ℕ, m' ≠ 0 ∧ m' ∣ m ∧ ∀ q : ℕ, m'.factorization q = m.factorization q - e q := by
  let m' : ℕ := ∏ q ∈ m.primeFactors, q ^ (m.factorization q - e q)
  have hm'_ne : m' ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun q hq ↦ ?_
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hm'_fac : ∀ p : ℕ, m'.factorization p = m.factorization p - e p := by
    intro p
    rw [Nat.factorization_prod (fun q hq ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero), Finsupp.finsetSum_apply]
    have hterm : ∀ q ∈ m.primeFactors,
        (q ^ (m.factorization q - e q)).factorization p =
          if q = p then m.factorization q - e q else 0 := by
      intro q hq
      have hqP := Nat.prime_of_mem_primeFactors hq
      rw [hqP.factorization_pow, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hp : p ∈ m.primeFactors
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      have h0 : m.factorization p = 0 := by
        by_contra hne
        exact hp (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne |> fun h ↦
            by rwa [Nat.support_factorization] at h),
          (Nat.dvd_of_factorization_pos hne), hm⟩)
      simp [h0]
  have hdvd : m' ∣ m := by
    rw [← Nat.factorization_le_iff_dvd hm'_ne hm]
    intro p
    rw [hm'_fac p]
    exact Nat.sub_le _ _
  exact ⟨m', hm'_ne, hdvd, hm'_fac⟩

/-- Greedy divisor thinning: given `U` (all positive), `w` with `w u ∣ u` on `U`, and prime
demands `d q ≤ v_q(∏_{u ∈ U} w u)`, there exists `w'` with `w' u ∣ w u` on `U` and
`v_q(∏_{u ∈ U} w' u) = v_q(∏_{u ∈ U} w u) - d q` for every prime `q`. -/
theorem exists_divisor_thinning (U : Finset ℕ) (hU_pos : ∀ u ∈ U, 0 < u)
    (w : ℕ → ℕ) (hw : ∀ u ∈ U, w u ∣ u)
    (d : ℕ → ℕ) (hd : ∀ q, q.Prime → d q ≤ (∏ u ∈ U, w u).factorization q) :
    ∃ w' : ℕ → ℕ,
      (∀ u ∈ U, w' u ∣ w u) ∧
      (∀ q, q.Prime →
        (∏ u ∈ U, w' u).factorization q = (∏ u ∈ U, w u).factorization q - d q) := by
  classical
  induction U using Finset.induction_on generalizing d with
  | empty =>
    refine ⟨w, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun q hq ↦ ?_⟩
    have h0 := hd q hq
    simp only [Finset.prod_empty, Nat.factorization_one, Finsupp.zero_apply] at h0 ⊢
    omega
  | @insert a s ha ih =>
    have ha_pos : 0 < a := hU_pos a (Finset.mem_insert_self a s)
    have hwa_dvd : w a ∣ a := hw a (Finset.mem_insert_self a s)
    have hwa_ne : w a ≠ 0 := fun h0 ↦ by
      rw [h0, zero_dvd_iff] at hwa_dvd
      omega
    have hs_pos : ∀ u ∈ s, 0 < u := fun u hu ↦ hU_pos u (Finset.mem_insert_of_mem hu)
    have hws_dvd : ∀ u ∈ s, w u ∣ u := fun u hu ↦ hw u (Finset.mem_insert_of_mem hu)
    have hps_ne : (∏ u ∈ s, w u) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun u hu h0 ↦ ?_
      have hdvd := hws_dvd u hu
      rw [h0, zero_dvd_iff] at hdvd
      have := hs_pos u hu
      omega
    let da : ℕ → ℕ := fun q ↦ min (d q) ((w a).factorization q)
    let ds : ℕ → ℕ := fun q ↦ d q - da q
    have hds_le : ∀ q, q.Prime → ds q ≤ (∏ u ∈ s, w u).factorization q := by
      intro q hq
      have htot := hd q hq
      rw [Finset.prod_insert ha, Nat.factorization_mul hwa_ne hps_ne, Finsupp.add_apply] at htot
      dsimp only [ds, da]
      omega
    obtain ⟨wa', hwa'_ne, hwa'_dvd, hwa'_fac⟩ := exists_divisor_sub_factorization hwa_ne da
    obtain ⟨ws', hws'_dvd, hws'_fac⟩ := ih hs_pos hws_dvd ds hds_le
    let w' : ℕ → ℕ := fun u ↦ if u = a then wa' else ws' u
    have hws'_ne : (∏ u ∈ s, ws' u) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun u hu h0 ↦ ?_
      have hdvd := dvd_trans (hws'_dvd u hu) (hws_dvd u hu)
      rw [h0, zero_dvd_iff] at hdvd
      have := hs_pos u hu
      omega
    refine ⟨w', ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hus
      · simpa [w'] using hwa'_dvd
      · have hne : u ≠ a := fun h ↦ ha (h ▸ hus)
        simpa [w', hne] using hws'_dvd u hus
    · intro q hq
      have hprod_s : ∏ u ∈ s, w' u = ∏ u ∈ s, ws' u := by
        refine Finset.prod_congr rfl fun u hu ↦ ?_
        have hne : u ≠ a := fun h ↦ ha (h ▸ hu)
        simp [w', hne]
      rw [Finset.prod_insert ha, Finset.prod_insert ha, hprod_s]
      simp only [w', ↓reduceIte]
      rw [Nat.factorization_mul hwa'_ne hws'_ne, Nat.factorization_mul hwa_ne hps_ne,
        Finsupp.add_apply, Finsupp.add_apply, hwa'_fac q, hws'_fac q hq]
      have htot := hd q hq
      rw [Finset.prod_insert ha, Nat.factorization_mul hwa_ne hps_ne, Finsupp.add_apply] at htot
      dsimp only [da, ds]
      omega

/-! ### Section 5: Stage 3 Convenience Wrapper for `smoothU` -/

/-- The constant `C0` in `Erdos390UpperMid` agrees with `Erdos390UpperFlow.C0`. -/
theorem C0_eq : Erdos390UpperMid.C0 = Erdos390UpperFlow.C0 := by
  unfold Erdos390UpperMid.C0 Erdos390UpperFlow.C0 Erdos390UpperFlow.C0_rat
  push_cast
  rfl

/-- Direct wrapper applying `Erdos390UpperMid.exists_T_mid` to
`t n := ⌊(Erdos390UpperMid.C0 + ε) * n / log n⌋₊` and
`U n := Erdos390SmoothU.smoothU n (t n) (2 * Erdos390UpperMid.M_cut)`. -/
theorem exists_T_mid_smoothU {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 100) :
    let t := fun n : ℕ ↦ Nat.floor ((Erdos390UpperMid.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))
    let U := fun n : ℕ ↦ Erdos390SmoothU.smoothU n (t n) (2 * Erdos390UpperMid.M_cut)
    ∀ᶠ n : ℕ in atTop, ∃ T_mid : Finset ℕ,
      T_mid ⊆ Finset.Ioc n (2 * n) ∧
      (∀ b ∈ T_mid, ∃ q p, q.Prime ∧ p.Prime ∧ 29 ≤ q ∧ q < Erdos390UpperMid.Y n ∧
        Erdos390UpperMid.Y n < p ∧ p ≤ n / 14 ∧ b = q * p) ∧
      (∀ p, p.Prime → Erdos390UpperMid.Y n < p → p ≤ n / 14 →
        (∏ b ∈ T_mid, b).factorization p =
          (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization p) ∧
      (∀ p, p.Prime → (p ≤ 23 ∨ n / 14 < p) →
        (∏ b ∈ T_mid, b).factorization p = 0) ∧
      (∀ q, q.Prime → 2 * (n / Erdos390UpperMid.Y n) < q → q ≤ Erdos390UpperMid.Y n →
        (∏ b ∈ T_mid, b).factorization q = 0) ∧
      (∀ q, q.Prime → 29 ≤ q → q ≤ Erdos390UpperMid.Y n →
        (∏ b ∈ T_mid, b).factorization q ≤
          (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization q ∧
        ⌊(1 / 5 : ℝ) * (t n : ℝ) / (q : ℝ)⌋₊ ≤
          (Nat.choose (2 * n) n * ∏ u ∈ U n, u).factorization q -
            (∏ b ∈ T_mid, b).factorization q) := by
  intro t U
  have hc_pos : 0 < Erdos390UpperMid.C0 + ε := by
    rw [C0_eq]
    linarith [Erdos390UpperFlow.C0_pos]
  have ht : Tendsto (fun n : ℕ ↦ (t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (Erdos390UpperMid.C0 + ε)) :=
    Erdos390UpperGlue.tendsto_floor_mul_div_n_div_log (Erdos390UpperMid.C0 + ε) hc_pos
  have hM_ge : 1 ≤ 2 * Erdos390UpperMid.M_cut := by
    have := Erdos390UpperMid.M_cut_ge
    omega
  refine Erdos390UpperMid.exists_T_mid hε0 hε1 t ht U
    (fun n ↦ Erdos390SmoothU.smoothU_subset n (t n) (2 * Erdos390UpperMid.M_cut))
    (fun n u hu p hp hdvd ↦ ?_)
    (fun n u hu hsm ↦ ?_)
    (fun q hq _ _ ↦ Erdos390SmoothU.tendsto_factorization_prod_smoothU
      (2 * Erdos390UpperMid.M_cut) hM_ge q hq (Erdos390UpperMid.C0 + ε) hc_pos t ht)
  · have hle := (Erdos390SmoothU.mem_smoothU.mp hu).2 p hp hdvd
    rwa [Nat.mul_div_mul_left n Erdos390UpperMid.M_cut (by omega : 0 < 2)] at hle
  · rw [Erdos390SmoothU.mem_smoothU]
    refine ⟨hu, fun p hp hdvd ↦ ?_⟩
    rw [Nat.mul_div_mul_left n Erdos390UpperMid.M_cut (by omega : 0 < 2)]
    exact hsm p hp hdvd

end Erdos390ValuationBounds
