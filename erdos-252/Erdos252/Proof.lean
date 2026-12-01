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

public import Erdos252.Defs
public import Mathlib

/-!
# Proof of Erdős Problem 252

Proves `Irrational (erdos_252_sum k)` for all `k ≥ 1` (and hence `k ≥ 5`), via
the Pratt–Friedlander–Luca–Stoiciu–Schlage-Puchta–Erdős–Straus factorial-series
expansion and CRT prime-power progression argument.
-/

section Erdos252Helpers


open scoped Nat ArithmeticFunction.sigma
open Filter Topology BigOperators

private noncomputable def rho (k m : ℕ) : ℝ :=
  if m = 0 then 0 else (σ k m : ℝ) / (m : ℝ) ^ k

private noncomputable def tail (k n : ℕ) : ℝ :=
  (n ! : ℝ) * ∑' m : ℕ, (σ k (n + 1 + m) : ℝ) / ((n + 1 + m)! : ℝ)

private lemma rho_nonneg (k m : ℕ) : 0 ≤ rho k m := by
  unfold rho
  split_ifs
  · exact le_rfl
  · positivity

private lemma div_mem_divisors_of_mem {m d : ℕ} (hd : d ∈ m.divisors) :
    m / d ∈ m.divisors := by
  rw [Nat.mem_divisors] at hd ⊢
  exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩

private lemma rho_eq_sum_divisors (k m : ℕ) (hm : 0 < m) :
    rho k m = ∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ) ^ k := by
  have hm0 : m ≠ 0 := hm.ne'
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  rw [rho, if_neg hm0, ArithmeticFunction.sigma_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_bij (fun d _ => m / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact div_mem_divisors_of_mem hd
  · intro d₁ hd₁ d₂ hd₂ h
    have hd₁' : d₁ ∣ m := Nat.dvd_of_mem_divisors hd₁
    have hd₂' : d₂ ∣ m := Nat.dvd_of_mem_divisors hd₂
    have hq : m / d₁ ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hd₁'
      rw [h0, mul_zero] at this
      exact hm0 this.symm
    have h1 : d₁ * (m / d₁) = d₂ * (m / d₁) := by
      rw [Nat.mul_div_cancel' hd₁', h, Nat.mul_div_cancel' hd₂']
    exact mul_right_cancel₀ hq h1
  · intro d hd
    refine ⟨m / d, div_mem_divisors_of_mem hd, ?_⟩
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm0
  · intro d hd
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hmul : ((m / d : ℕ) : ℝ) * (d : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hd_dvd
    have hq0 : ((m / d : ℕ) : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      exact hmR hmul.symm
    have h1 : (d : ℝ) / (m : ℝ) = 1 / ((m / d : ℕ) : ℝ) := by
      rw [div_eq_div_iff hmR hq0, one_mul, mul_comm, hmul]
    rw [← div_pow, h1, one_div_pow]

private lemma rho_mul_coprime (k a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    rho k (a * b) = rho k a * rho k b := by
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  rw [rho, rho, rho, if_neg hab0, if_neg ha0, if_neg hb0]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab]
  push_cast
  rw [mul_pow, mul_div_mul_comm]

private lemma rho_le_two_sqrt (k m : ℕ) : rho k m ≤ 2 * Real.sqrt m := by
  by_cases hm : m = 0
  · subst hm
    simp [rho]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  rw [rho_eq_sum_divisors k m hm_pos]
  have hsum_le : ∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ) ^ k ≤ (m.divisors.card : ℝ) := by
    calc
      ∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ) ^ k
          ≤ ∑ _d ∈ m.divisors, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
              exact_mod_cast Nat.pos_of_mem_divisors hd
            have hpow : (1 : ℝ) ≤ (d : ℝ) ^ k := one_le_pow₀ hd1
            exact div_le_one_of_le₀ hpow (by positivity)
      _ = (m.divisors.card : ℝ) := by simp
  have hcard : m.divisors.card ≤ 2 * Nat.sqrt m := by
    set A := m.divisors.filter (fun d => d * d ≤ m)
    set B := m.divisors.filter (fun d => ¬ d * d ≤ m)
    have hsplit : A.card + B.card = m.divisors.card :=
      Finset.card_filter_add_card_filter_not _
    have hA : A.card ≤ Nat.sqrt m := by
      have hsub : A ⊆ Finset.Icc 1 (Nat.sqrt m) := by
        intro d hd
        rw [Finset.mem_filter] at hd
        rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_mem_divisors hd.1, Nat.le_sqrt.mpr hd.2⟩
      calc
        A.card ≤ (Finset.Icc 1 (Nat.sqrt m)).card := Finset.card_le_card hsub
        _ = Nat.sqrt m := by simp
    have hB : B.card ≤ A.card := by
      refine Finset.card_le_card_of_injOn (fun d => m / d) ?_ ?_
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_filter, A, B] at hd ⊢
        refine ⟨div_mem_divisors_of_mem hd.1, ?_⟩
        have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd.1
        have hlt : m < d * d := Nat.lt_of_not_ge hd.2
        have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
        have hq_le : m / d ≤ d := by
          by_contra hgt
          have h1 : d * d < d * (m / d) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hgt) (Nat.pos_of_mem_divisors hd.1)
          omega
        calc
          (m / d) * (m / d) ≤ d * (m / d) := Nat.mul_le_mul_right _ hq_le
          _ = m := hmul
      · intro d₁ hd₁ d₂ hd₂ h
        simp only [Finset.mem_coe, Finset.mem_filter, B] at hd₁ hd₂
        have hd₁' : d₁ ∣ m := Nat.dvd_of_mem_divisors hd₁.1
        have hd₂' : d₂ ∣ m := Nat.dvd_of_mem_divisors hd₂.1
        have hq : m / d₁ ≠ 0 := by
          intro h0
          have := Nat.mul_div_cancel' hd₁'
          rw [h0, mul_zero] at this
          exact hm this.symm
        have h1 : d₁ * (m / d₁) = d₂ * (m / d₁) := by
          dsimp only at h
          rw [Nat.mul_div_cancel' hd₁', h, Nat.mul_div_cancel' hd₂']
        exact mul_right_cancel₀ hq h1
    omega
  have hsqrt : (Nat.sqrt m : ℝ) ≤ Real.sqrt m := by
    refine Real.le_sqrt_of_sq_le ?_
    have : ((Nat.sqrt m : ℝ) ^ 2) = ((Nat.sqrt m * Nat.sqrt m : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
    exact_mod_cast Nat.sqrt_le m
  calc
    ∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ) ^ k
        ≤ (m.divisors.card : ℝ) := hsum_le
    _ ≤ (2 * Nat.sqrt m : ℕ) := by exact_mod_cast hcard
    _ = 2 * (Nat.sqrt m : ℝ) := by push_cast; ring
    _ ≤ 2 * Real.sqrt m := by linarith

private lemma sigma_le_two_mul_pow_sqrt (k m : ℕ) :
    (σ k m : ℝ) ≤ 2 * (m : ℝ) ^ k * Real.sqrt m := by
  by_cases hm : m = 0
  · subst hm
    simp
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    positivity
  have hrho : (σ k m : ℝ) = rho k m * (m : ℝ) ^ k := by
    rw [rho, if_neg hm, div_mul_cancel₀ _ hmk.ne']
  rw [hrho]
  have h := mul_le_mul_of_nonneg_right (rho_le_two_sqrt k m) hmk.le
  linarith

private lemma summable_sigma_div_factorial (k : ℕ) :
    Summable (fun n : ℕ => (σ k n : ℝ) / (n ! : ℝ)) := by
  have hdom : Summable (fun n : ℕ => 2 * (((2 : ℝ) ^ (k + 1)) ^ n / (n ! : ℝ))) :=
    (Real.summable_pow_div_factorial ((2 : ℝ) ^ (k + 1))).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
  by_cases hn : n = 0
  · subst hn
    simp
  have hfact : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hfact.le
  have h1 := sigma_le_two_mul_pow_sqrt k n
  have hsqrt : Real.sqrt n ≤ (n : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    nlinarith
  have h2 : (n : ℝ) ^ (k + 1) ≤ ((2 : ℝ) ^ (k + 1)) ^ n := by
    have hlt : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    calc
      (n : ℝ) ^ (k + 1) ≤ ((2 : ℝ) ^ n) ^ (k + 1) := by
        gcongr
      _ = ((2 : ℝ) ^ (k + 1)) ^ n := by
        rw [← pow_mul, ← pow_mul, mul_comm]
  calc
    (σ k n : ℝ) ≤ 2 * (n : ℝ) ^ k * Real.sqrt n := h1
    _ ≤ 2 * (n : ℝ) ^ k * (n : ℝ) := by
      gcongr
    _ = 2 * (n : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    _ ≤ 2 * ((2 : ℝ) ^ (k + 1)) ^ n := by
      gcongr

private lemma tail_is_int_of_rat (k : ℕ) (q : ℚ)
    (hq : (∑' n : ℕ, (σ k n : ℝ) / (n ! : ℝ)) = q) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ z : ℤ, tail k n = z := by
  refine ⟨q.den, fun n hn => ?_⟩
  have hsum := (summable_sigma_div_factorial k).sum_add_tsum_nat_add (n + 1)
  have htail :
      tail k n = (n ! : ℝ) * (q : ℝ) -
        ∑ i ∈ Finset.range (n + 1), (n ! : ℝ) * ((σ k i : ℝ) / (i ! : ℝ)) := by
    have hshift :
        (∑' m : ℕ, (σ k (n + 1 + m) : ℝ) / ((n + 1 + m)! : ℝ)) =
          ∑' m : ℕ, (σ k (m + (n + 1)) : ℝ) / ((m + (n + 1))! : ℝ) := by
      congr 1; ext m; rw [add_comm]
    rw [tail, hshift]
    have hsub :
        (∑' m : ℕ, (σ k (m + (n + 1)) : ℝ) / ((m + (n + 1))! : ℝ)) =
          (q : ℝ) - ∑ i ∈ Finset.range (n + 1), (σ k i : ℝ) / (i ! : ℝ) := by
      linarith [hsum, hq]
    rw [hsub, mul_sub, Finset.mul_sum]
  have hdvd_den : q.den ∣ n ! := Nat.dvd_factorial q.pos hn
  have hq_int : (n ! : ℝ) * (q : ℝ) = ((q.num * ((n ! / q.den : ℕ) : ℤ) : ℤ) : ℝ) := by
    have hden0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
    have hmul : ((n ! / q.den : ℕ) : ℝ) * (q.den : ℝ) = (n ! : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd_den
    rw [Int.cast_mul, Int.cast_natCast, hq_eq, ← hmul]
    field_simp [hden0]
  have hsum_int :
      ∑ i ∈ Finset.range (n + 1), (n ! : ℝ) * ((σ k i : ℝ) / (i ! : ℝ)) =
        (((∑ i ∈ Finset.range (n + 1), (n ! / i !) * σ k i : ℕ) : ℤ) : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hdvd : i ! ∣ n ! := Nat.factorial_dvd_factorial hi_le
    have hi0 : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hmul : ((n ! / i ! : ℕ) : ℝ) * (i ! : ℝ) = (n ! : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [Nat.cast_mul, ← hmul]
    field_simp [hi0]
  refine ⟨q.num * ((n ! / q.den : ℕ) : ℤ) -
    ((∑ i ∈ Finset.range (n + 1), (n ! / i !) * σ k i : ℕ) : ℤ), ?_⟩
  rw [htail, hq_int, hsum_int, Int.cast_sub]

private noncomputable def geomPoly (j M : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (M + 1), (-Polynomial.C (j : ℤ) * Polynomial.X) ^ r

private noncomputable def expPoly (k h : ℕ) : Polynomial ℤ :=
  (1 + Polynomial.C (h : ℤ) * Polynomial.X) ^ k *
    ∏ j ∈ Finset.Icc 1 h, geomPoly j (k + 1 - h)

private noncomputable def expCoeff (k h r : ℕ) : ℤ :=
  (expPoly k h).coeff r

private lemma expCoeff_top (k : ℕ) : expCoeff k (k + 1) 0 = 1 := by
  unfold expCoeff expPoly geomPoly
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp

private lemma geomPoly_mul (j M : ℕ) :
    (1 + Polynomial.C (j : ℤ) * Polynomial.X) * geomPoly j M =
      1 - (-Polynomial.C (j : ℤ) * Polynomial.X) ^ (M + 1) := by
  unfold geomPoly
  have h := mul_geom_sum (-Polynomial.C (j : ℤ) * Polynomial.X) (M + 1)
  have h1 : -Polynomial.C (j : ℤ) * Polynomial.X - 1 =
      -(1 + Polynomial.C (j : ℤ) * Polynomial.X) := by ring
  rw [h1] at h
  linear_combination -h

private lemma X_pow_dvd_one_sub_prod (s : Finset ℕ) (M : ℕ) :
    Polynomial.X ^ (M + 1) ∣
      (1 - ∏ j ∈ s, (1 - (-Polynomial.C (j : ℤ) * Polynomial.X) ^ (M + 1))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    set P := ∏ j ∈ s, (1 - (-Polynomial.C (j : ℤ) * Polynomial.X) ^ (M + 1))
    have hrew :
        1 - (1 - (-Polynomial.C (a : ℤ) * Polynomial.X) ^ (M + 1)) * P =
          (1 - P) + (-Polynomial.C (a : ℤ) * Polynomial.X) ^ (M + 1) * P := by ring
    rw [hrew]
    refine dvd_add ih ?_
    rw [mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

private lemma X_pow_dvd_sub_trunc (P : Polynomial ℤ) (M : ℕ) :
    Polynomial.X ^ (M + 1) ∣
      (P - ∑ r ∈ Finset.range (M + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
  have hsum :
      ∑ r ∈ Finset.range (M + 1),
        (Polynomial.C (P.coeff r) * Polynomial.X ^ r).coeff d = P.coeff d := by
    rw [Finset.sum_eq_single d]
    · simp
    · intro r _ hrd
      simp [Ne.symm hrd]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hd) hnot
  rw [hsum, sub_self]

private lemma expPoly_remainder (k h : ℕ) (hh : h ≤ k + 1) :
    ∃ R : Polynomial ℤ,
      (1 + Polynomial.C (h : ℤ) * Polynomial.X) ^ k -
        (∏ j ∈ Finset.Icc 1 h, (1 + Polynomial.C (j : ℤ) * Polynomial.X)) *
          (∑ r ∈ Finset.range (k + 2 - h),
            Polynomial.C (expCoeff k h r) * Polynomial.X ^ r) =
        Polynomial.X ^ (k + 2 - h) * R := by
  set M := k + 1 - h
  have hM : k + 2 - h = M + 1 := by omega
  rw [hM]
  have h_eq :
      (1 + Polynomial.C (h : ℤ) * Polynomial.X) ^ k -
        (∏ j ∈ Finset.Icc 1 h, (1 + Polynomial.C (j : ℤ) * Polynomial.X)) *
          (∑ r ∈ Finset.range (M + 1),
            Polynomial.C (expCoeff k h r) * Polynomial.X ^ r) =
      (1 + Polynomial.C (h : ℤ) * Polynomial.X) ^ k *
        (1 - ∏ j ∈ Finset.Icc 1 h,
          ((1 + Polynomial.C (j : ℤ) * Polynomial.X) * geomPoly j M)) +
      (∏ j ∈ Finset.Icc 1 h, (1 + Polynomial.C (j : ℤ) * Polynomial.X)) *
        (expPoly k h - ∑ r ∈ Finset.range (M + 1),
          Polynomial.C (expCoeff k h r) * Polynomial.X ^ r) := by
    rw [Finset.prod_mul_distrib]
    unfold expPoly
    ring
  have hdvd1 :
      Polynomial.X ^ (M + 1) ∣
        (1 - ∏ j ∈ Finset.Icc 1 h,
          ((1 + Polynomial.C (j : ℤ) * Polynomial.X) * geomPoly j M)) := by
    have hprod :
        ∏ j ∈ Finset.Icc 1 h, ((1 + Polynomial.C (j : ℤ) * Polynomial.X) * geomPoly j M) =
          ∏ j ∈ Finset.Icc 1 h, (1 - (-Polynomial.C (j : ℤ) * Polynomial.X) ^ (M + 1)) := by
      refine Finset.prod_congr rfl fun j _ => geomPoly_mul j M
    rw [hprod]
    exact X_pow_dvd_one_sub_prod (Finset.Icc 1 h) M
  have hdvd2 :
      Polynomial.X ^ (M + 1) ∣
        (expPoly k h - ∑ r ∈ Finset.range (M + 1),
          Polynomial.C (expCoeff k h r) * Polynomial.X ^ r) :=
    X_pow_dvd_sub_trunc (expPoly k h) M
  have hdvd :
      Polynomial.X ^ (M + 1) ∣
        ((1 + Polynomial.C (h : ℤ) * Polynomial.X) ^ k -
          (∏ j ∈ Finset.Icc 1 h, (1 + Polynomial.C (j : ℤ) * Polynomial.X)) *
            (∑ r ∈ Finset.range (M + 1),
              Polynomial.C (expCoeff k h r) * Polynomial.X ^ r)) := by
    rw [h_eq]
    exact dvd_add (dvd_mul_of_dvd_right hdvd1 _) (dvd_mul_of_dvd_right hdvd2 _)
  exact hdvd

private lemma eval_int_poly_bound (R : Polynomial ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |R.eval₂ (Int.castRingHom ℝ) x| ≤ K := by
  refine ⟨∑ i ∈ Finset.range (R.natDegree + 1), |(R.coeff i : ℝ)|, ?_, ?_⟩
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · intro x hx0 hx1
    rw [Polynomial.eval₂_eq_sum_range]
    calc
      |∑ i ∈ Finset.range (R.natDegree + 1), (Int.castRingHom ℝ (R.coeff i)) * x ^ i|
          ≤ ∑ i ∈ Finset.range (R.natDegree + 1),
              |(Int.castRingHom ℝ (R.coeff i)) * x ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (R.natDegree + 1), |(R.coeff i : ℝ)| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_pow, abs_of_nonneg hx0]
          have hpow : x ^ i ≤ 1 := pow_le_one₀ hx0 hx1
          simpa using mul_le_mul_of_nonneg_left hpow (abs_nonneg (R.coeff i : ℝ))

private lemma factorial_add_eq (n h : ℕ) :
    ((n + h)! : ℝ) = (n ! : ℝ) * ∏ j ∈ Finset.Icc 1 h, ((n + j : ℕ) : ℝ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hIcc : Finset.Icc 1 (h + 1) = insert (h + 1) (Finset.Icc 1 h) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : h + 1 ∉ Finset.Icc 1 h := by simp
    rw [hIcc, Finset.prod_insert hnot, ← add_assoc, Nat.factorial_succ, Nat.cast_mul, ih]
    ring

private lemma prod_ge_pow (n h : ℕ) :
    (n : ℝ) ^ h ≤ ∏ j ∈ Finset.Icc 1 h, ((n + j : ℕ) : ℝ) := by
  have hnat : n ^ h ≤ ∏ j ∈ Finset.Icc 1 h, (n + j) := by
    calc n ^ h = ∏ _j ∈ Finset.Icc 1 h, n := by simp
      _ ≤ ∏ j ∈ Finset.Icc 1 h, (n + j) := by
          induction Finset.Icc 1 h using Finset.induction with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact Nat.mul_le_mul (Nat.le_add_right n a) ih
  exact_mod_cast hnat

private lemma sqrt_le_two_sqrt_of_le_four {a b : ℝ} (hb : 0 ≤ b)
    (h : a ≤ 4 * b) : Real.sqrt a ≤ 2 * Real.sqrt b := by
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt b)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt hb]
  linarith

private lemma term_expansion_bound (k h : ℕ) (hh1 : 1 ≤ h) (hh2 : h ≤ k + 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, k + 1 ≤ n →
      |(n ! : ℝ) * ((σ k (n + h) : ℝ) / ((n + h)! : ℝ)) -
        rho k (n + h) * ∑ r ∈ Finset.range (k + 2 - h),
          (expCoeff k h r : ℝ) * (n : ℝ) ^ ((k : ℤ) - (h : ℤ) - (r : ℤ))|
      ≤ K / ((n : ℝ) * Real.sqrt n) := by
  obtain ⟨R, hR⟩ := expPoly_remainder k h hh2
  obtain ⟨K₀, hK₀, hR_bd⟩ := eval_int_poly_bound R
  refine ⟨4 * K₀, by positivity, fun n hn => ?_⟩
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set x : ℝ := (n : ℝ)⁻¹
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn_pos_nat)
  set P_den : ℝ := ∏ j ∈ Finset.Icc 1 h, (1 + (j : ℝ) * x)
  have hP_ge : 1 ≤ P_den := by
    dsimp only [P_den]
    induction Finset.Icc 1 h using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) ih
  have hP_pos : 0 < P_den := by linarith
  have heval :
      (1 + (h : ℝ) * x) ^ k -
        P_den * (∑ r ∈ Finset.range (k + 2 - h), (expCoeff k h r : ℝ) * x ^ r) =
      x ^ (k + 2 - h) * R.eval₂ (Int.castRingHom ℝ) x := by
    have h1 := congr_arg (Polynomial.eval₂ (Int.castRingHom ℝ) x) hR
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
      Polynomial.eval₂_finsetProd, Polynomial.eval₂_finsetSum, Int.coe_castRingHom,
      Int.cast_natCast] at h1
    exact h1
  have hdiff :
      |(1 + (h : ℝ) * x) ^ k / P_den -
        ∑ r ∈ Finset.range (k + 2 - h), (expCoeff k h r : ℝ) * x ^ r|
      ≤ x ^ (k + 2 - h) * K₀ := by
    have hdiv :
        (1 + (h : ℝ) * x) ^ k / P_den -
          ∑ r ∈ Finset.range (k + 2 - h), (expCoeff k h r : ℝ) * x ^ r =
        (x ^ (k + 2 - h) * R.eval₂ (Int.castRingHom ℝ) x) / P_den := by
      rw [← heval]
      field_simp [hP_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hP_pos, abs_mul, abs_of_nonneg (by positivity)]
    calc
      x ^ (k + 2 - h) * |R.eval₂ (Int.castRingHom ℝ) x| / P_den
          ≤ x ^ (k + 2 - h) * |R.eval₂ (Int.castRingHom ℝ) x| :=
            div_le_self (by positivity) hP_ge
      _ ≤ x ^ (k + 2 - h) * K₀ := by
            gcongr
            exact hR_bd x hx0 hx1
  have hterm_eq :
      (n ! : ℝ) * ((σ k (n + h) : ℝ) / ((n + h)! : ℝ)) =
        rho k (n + h) * (n : ℝ) ^ ((k : ℤ) - (h : ℤ)) *
          ((1 + (h : ℝ) * x) ^ k / P_den) := by
    have hnh0 : n + h ≠ 0 := by omega
    have hnh_pos : (0 : ℝ) < ((n + h : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsig : (σ k (n + h) : ℝ) = rho k (n + h) * ((n + h : ℕ) : ℝ) ^ k := by
      rw [rho, if_neg hnh0, div_mul_cancel₀ _ (pow_ne_zero k hnh_pos.ne')]
    have hnum : ((n + h : ℕ) : ℝ) ^ k = (n : ℝ) ^ k * (1 + (h : ℝ) * x) ^ k := by
      rw [← mul_pow]
      congr 1
      push_cast
      simp only [x]
      field_simp [hn_ne]
    have hprod :
        ∏ j ∈ Finset.Icc 1 h, ((n + j : ℕ) : ℝ) = (n : ℝ) ^ h * P_den := by
      have hcard : (Finset.Icc 1 h).card = h := by simp
      calc
        ∏ j ∈ Finset.Icc 1 h, ((n + j : ℕ) : ℝ)
            = ∏ j ∈ Finset.Icc 1 h, ((n : ℝ) * (1 + (j : ℝ) * x)) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              push_cast
              simp only [x]
              field_simp [hn_ne]
        _ = (∏ _j ∈ Finset.Icc 1 h, (n : ℝ)) * P_den := Finset.prod_mul_distrib
        _ = (n : ℝ) ^ h * P_den := by rw [Finset.prod_const, hcard]
    have hzpow : (n : ℝ) ^ ((k : ℤ) - (h : ℤ)) = (n : ℝ) ^ k / (n : ℝ) ^ h := by
      rw [zpow_sub₀ hn_ne, zpow_natCast, zpow_natCast]
    rw [factorial_add_eq, hsig, hnum, hprod, hzpow]
    have hfact0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfact0, hn_ne, hP_pos.ne']
  have hsum_eq :
      rho k (n + h) * ∑ r ∈ Finset.range (k + 2 - h),
        (expCoeff k h r : ℝ) * (n : ℝ) ^ ((k : ℤ) - (h : ℤ) - (r : ℤ)) =
      rho k (n + h) * (n : ℝ) ^ ((k : ℤ) - (h : ℤ)) *
        ∑ r ∈ Finset.range (k + 2 - h), (expCoeff k h r : ℝ) * x ^ r := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hz : (n : ℝ) ^ ((k : ℤ) - (h : ℤ) - (r : ℤ)) =
        (n : ℝ) ^ ((k : ℤ) - (h : ℤ)) * x ^ r := by
      rw [zpow_sub₀ hn_ne, zpow_natCast, div_eq_mul_inv, ← inv_pow]
    rw [hz]
    ring
  rw [hterm_eq, hsum_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (mul_nonneg (rho_nonneg k (n + h)) (by positivity))]
  have hpow_simp :
      (n : ℝ) ^ ((k : ℤ) - (h : ℤ)) * x ^ (k + 2 - h) = 1 / (n : ℝ) ^ 2 := by
    have hcast : ((k + 2 - h : ℕ) : ℤ) = (k : ℤ) + 2 - (h : ℤ) := by omega
    have hxpow : x ^ (k + 2 - h) = (n : ℝ) ^ (-((k + 2 - h : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hxpow, ← zpow_add₀ hn_ne, hcast]
    have hexp : (k : ℤ) - (h : ℤ) + -((k : ℤ) + 2 - (h : ℤ)) = -2 := by ring
    rw [hexp, zpow_neg, zpow_two, one_div, sq]
  have hrho_bd : rho k (n + h) ≤ 4 * Real.sqrt n := by
    have h1 := rho_le_two_sqrt k (n + h)
    have h2 : Real.sqrt (n + h : ℕ) ≤ 2 * Real.sqrt n := by
      refine sqrt_le_two_sqrt_of_le_four (by positivity) ?_
      have : (n + h : ℕ) ≤ 4 * n := by omega
      exact_mod_cast this
    linarith
  have hsqrt_id : (4 * Real.sqrt n) * (1 / (n : ℝ) ^ 2 * K₀) =
      4 * K₀ / ((n : ℝ) * Real.sqrt n) := by
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hn_ne, hsqrt_ne]
    nlinarith [hsq]
  calc
    rho k (n + h) * (n : ℝ) ^ ((k : ℤ) - (h : ℤ)) *
        |(1 + (h : ℝ) * x) ^ k / P_den -
          ∑ r ∈ Finset.range (k + 2 - h), (expCoeff k h r : ℝ) * x ^ r|
        ≤ rho k (n + h) * (n : ℝ) ^ ((k : ℤ) - (h : ℤ)) * (x ^ (k + 2 - h) * K₀) := by
          gcongr
          exact mul_nonneg (rho_nonneg k (n + h)) (by positivity)
    _ = rho k (n + h) * (((n : ℝ) ^ ((k : ℤ) - (h : ℤ)) * x ^ (k + 2 - h)) * K₀) := by ring
    _ = rho k (n + h) * (1 / (n : ℝ) ^ 2 * K₀) := by rw [hpow_simp]
    _ ≤ (4 * Real.sqrt n) * (1 / (n : ℝ) ^ 2 * K₀) := by gcongr
    _ = 4 * K₀ / ((n : ℝ) * Real.sqrt n) := hsqrt_id

private lemma omitted_tail_bound (k n : ℕ) (hn : 2 ^ (k + 2) ≤ n) :
    0 ≤ (n ! : ℝ) * ∑' m : ℕ,
          (σ k (n + k + 2 + m) : ℝ) / ((n + k + 2 + m)! : ℝ) ∧
    (n ! : ℝ) * ∑' m : ℕ,
          (σ k (n + k + 2 + m) : ℝ) / ((n + k + 2 + m)! : ℝ)
      ≤ (2 : ℝ) ^ (k + 3) / ((n : ℝ) * Real.sqrt n) := by
  have hk2_le_n : k + 2 ≤ n := le_trans (Nat.lt_two_pow_self (n := k + 2)).le hn
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hnonneg :
      0 ≤ (n ! : ℝ) * ∑' m : ℕ,
        (σ k (n + k + 2 + m) : ℝ) / ((n + k + 2 + m)! : ℝ) := by
    refine mul_nonneg (by positivity) (tsum_nonneg fun m => by positivity)
  refine ⟨hnonneg, ?_⟩
  let B : ℕ → ℝ := fun m =>
    2 * ((n + k + 2 + m : ℕ) : ℝ) ^ k * Real.sqrt ((n + k + 2 + m : ℕ) : ℝ) *
      (n ! : ℝ) / ((n + k + 2 + m)! : ℝ)
  have hB_step : ∀ m : ℕ, B (m + 1) ≤ (1 / 2 : ℝ) * B m := by
    intro m
    set N := n + k + 2 + m
    have hN_pos_nat : 0 < N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNfact_pos : (0 : ℝ) < (N ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hN1_eq : n + k + 2 + (m + 1) = N + 1 := by omega
    dsimp only [B]
    rw [hN1_eq, Nat.factorial_succ, Nat.cast_mul]
    rw [div_le_iff₀ (mul_pos hN1_pos hNfact_pos)]
    have hpow_le : ((N + 1 : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ k * (N : ℝ) ^ k := by
      rw [← mul_pow]
      have : (N + 1 : ℕ) ≤ 2 * N := by omega
      gcongr
      exact_mod_cast this
    have hsqrt_le : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      refine sqrt_le_two_sqrt_of_le_four (by positivity) ?_
      have : (N + 1 : ℕ) ≤ 4 * N := by omega
      exact_mod_cast this
    have hpow2_le : (2 : ℝ) ^ (k + 2) ≤ ((N + 1 : ℕ) : ℝ) := by
      have : 2 ^ (k + 2) ≤ N + 1 := by omega
      exact_mod_cast this
    have hcore :
        2 * ((N + 1 : ℕ) : ℝ) ^ k * Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
          ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ k * Real.sqrt (N : ℝ) := by
      calc
        2 * ((N + 1 : ℕ) : ℝ) ^ k * Real.sqrt ((N + 1 : ℕ) : ℝ)
            ≤ 2 * ((2 : ℝ) ^ k * (N : ℝ) ^ k) * (2 * Real.sqrt (N : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (k + 2) * (N : ℝ) ^ k * Real.sqrt (N : ℝ) := by
            rw [pow_add]; ring
        _ ≤ ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ k * Real.sqrt (N : ℝ) := by gcongr
    have hmul := mul_le_mul_of_nonneg_right hcore (by positivity : (0 : ℝ) ≤ (n ! : ℝ))
    have hrhs :
        (1 / 2 : ℝ) * (2 * (N : ℝ) ^ k * Real.sqrt (N : ℝ) * (n ! : ℝ) / (N ! : ℝ)) *
          (((N + 1 : ℕ) : ℝ) * (N ! : ℝ)) =
        ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ k * Real.sqrt (N : ℝ) * (n ! : ℝ) := by
      field_simp [hNfact_pos.ne']
    rw [hrhs]
    exact hmul
  have hB_geom : ∀ m : ℕ, B m ≤ B 0 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        B (m + 1) ≤ (1 / 2 : ℝ) * B m := hB_step m
        _ ≤ (1 / 2 : ℝ) * (B 0 * (1 / 2 : ℝ) ^ m) := by gcongr
        _ = B 0 * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  have hterm_le : ∀ m : ℕ,
      (n ! : ℝ) * ((σ k (n + k + 2 + m) : ℝ) / ((n + k + 2 + m)! : ℝ)) ≤
        B 0 * (1 / 2 : ℝ) ^ m := by
    intro m
    have h1 := sigma_le_two_mul_pow_sqrt k (n + k + 2 + m)
    have h2 :
        (n ! : ℝ) * ((σ k (n + k + 2 + m) : ℝ) / ((n + k + 2 + m)! : ℝ)) ≤ B m := by
      dsimp only [B]
      rw [mul_div_assoc', mul_comm (n ! : ℝ)]
      gcongr
    exact le_trans h2 (hB_geom m)
  have hsumm_lhs :
      Summable (fun m : ℕ =>
        (n ! : ℝ) * ((σ k (n + k + 2 + m) : ℝ) / ((n + k + 2 + m)! : ℝ))) := by
    have hshift :
        Summable (fun m : ℕ =>
          (σ k (m + (n + k + 2)) : ℝ) / ((m + (n + k + 2))! : ℝ)) :=
      (summable_sigma_div_factorial k).comp_injective (add_left_injective (n + k + 2))
    have hrew :
        (fun m : ℕ =>
          (n ! : ℝ) * ((σ k (n + k + 2 + m) : ℝ) / ((n + k + 2 + m)! : ℝ))) =
        (fun m : ℕ =>
          (n ! : ℝ) * ((σ k (m + (n + k + 2)) : ℝ) / ((m + (n + k + 2))! : ℝ))) := by
      ext m; rw [add_comm]
    rw [hrew]
    exact hshift.mul_left (n ! : ℝ)
  have hsumm_rhs : Summable (fun m : ℕ => B 0 * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_two).mul_left (B 0)
  have htsum_le :
      (n ! : ℝ) * ∑' m : ℕ,
          (σ k (n + k + 2 + m) : ℝ) / ((n + k + 2 + m)! : ℝ) ≤
        B 0 * 2 := by
    rw [← tsum_mul_left]
    calc
      ∑' m : ℕ, (n ! : ℝ) * ((σ k (n + k + 2 + m) : ℝ) / ((n + k + 2 + m)! : ℝ))
          ≤ ∑' m : ℕ, B 0 * (1 / 2 : ℝ) ^ m :=
            hsumm_lhs.tsum_le_tsum hterm_le hsumm_rhs
      _ = B 0 * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := tsum_mul_left
      _ = B 0 * 2 := by rw [tsum_geometric_two]
  have hB0_le : B 0 * 2 ≤ (2 : ℝ) ^ (k + 3) / ((n : ℝ) * Real.sqrt n) := by
    have hB0_def :
        B 0 * 2 = 4 * ((n + (k + 2) : ℕ) : ℝ) ^ k * Real.sqrt ((n + (k + 2) : ℕ) : ℝ) *
          (n ! : ℝ) / ((n + (k + 2))! : ℝ) := by
      dsimp only [B]
      have h0 : n + k + 2 + 0 = n + (k + 2) := by omega
      rw [h0]
      ring
    rw [hB0_def, factorial_add_eq]
    have hfact0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hcancel :
        4 * ((n + (k + 2) : ℕ) : ℝ) ^ k * Real.sqrt ((n + (k + 2) : ℕ) : ℝ) * (n ! : ℝ) /
          ((n ! : ℝ) * ∏ j ∈ Finset.Icc 1 (k + 2), ((n + j : ℕ) : ℝ)) =
        4 * ((n + (k + 2) : ℕ) : ℝ) ^ k * Real.sqrt ((n + (k + 2) : ℕ) : ℝ) /
          ∏ j ∈ Finset.Icc 1 (k + 2), ((n + j : ℕ) : ℝ) := by
      rw [mul_comm (n ! : ℝ), mul_div_mul_right _ _ hfact0]
    rw [hcancel]
    have hpow_le : ((n + (k + 2) : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ k * (n : ℝ) ^ k := by
      rw [← mul_pow]
      have : n + (k + 2) ≤ 2 * n := by omega
      gcongr
      exact_mod_cast this
    have hsqrt_le : Real.sqrt ((n + (k + 2) : ℕ) : ℝ) ≤ 2 * Real.sqrt n := by
      refine sqrt_le_two_sqrt_of_le_four (by positivity) ?_
      have : n + (k + 2) ≤ 4 * n := by omega
      exact_mod_cast this
    have hden_ge : (n : ℝ) ^ (k + 2) ≤ ∏ j ∈ Finset.Icc 1 (k + 2), ((n + j : ℕ) : ℝ) :=
      prod_ge_pow n (k + 2)
    have hnum_le :
        4 * ((n + (k + 2) : ℕ) : ℝ) ^ k * Real.sqrt ((n + (k + 2) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (k + 3) * (n : ℝ) ^ k * Real.sqrt n := by
      calc
        4 * ((n + (k + 2) : ℕ) : ℝ) ^ k * Real.sqrt ((n + (k + 2) : ℕ) : ℝ)
            ≤ 4 * ((2 : ℝ) ^ k * (n : ℝ) ^ k) * (2 * Real.sqrt n) := by gcongr
        _ = (2 : ℝ) ^ (k + 3) * (n : ℝ) ^ k * Real.sqrt n := by
            rw [pow_add]; ring
    calc
      4 * ((n + (k + 2) : ℕ) : ℝ) ^ k * Real.sqrt ((n + (k + 2) : ℕ) : ℝ) /
          ∏ j ∈ Finset.Icc 1 (k + 2), ((n + j : ℕ) : ℝ)
          ≤ ((2 : ℝ) ^ (k + 3) * (n : ℝ) ^ k * Real.sqrt n) / (n : ℝ) ^ (k + 2) := by
            exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = (2 : ℝ) ^ (k + 3) / ((n : ℝ) * Real.sqrt n) := by
            have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
            have hpow : (n : ℝ) ^ (k + 2) = (n : ℝ) ^ k * (n : ℝ) ^ 2 := by rw [pow_add]
            rw [hpow]
            field_simp [hn_pos.ne', hsqrt_ne]
            nlinarith [hsq]
  exact le_trans htsum_le hB0_le

private lemma tail_expansion (k : ℕ) (_hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      |tail k n - ∑ h ∈ Finset.Icc 1 (k + 1),
        rho k (n + h) * ∑ r ∈ Finset.range (k + 2 - h),
          (expCoeff k h r : ℝ) * (n : ℝ) ^ ((k : ℤ) - (h : ℤ) - (r : ℤ))|
      ≤ C / ((n : ℝ) * Real.sqrt n) := by
  have hK :
      ∀ h ∈ Finset.Icc 1 (k + 1),
        ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, k + 1 ≤ n →
          |(n ! : ℝ) * ((σ k (n + h) : ℝ) / ((n + h)! : ℝ)) -
            rho k (n + h) * ∑ r ∈ Finset.range (k + 2 - h),
              (expCoeff k h r : ℝ) * (n : ℝ) ^ ((k : ℤ) - (h : ℤ) - (r : ℤ))|
          ≤ K / ((n : ℝ) * Real.sqrt n) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    exact term_expansion_bound k h hh.1 hh.2
  choose K hK_nonneg hK_bd using hK
  refine ⟨(∑ h ∈ (Finset.Icc 1 (k + 1)).attach, K h.1 h.2) + (2 : ℝ) ^ (k + 3), ?_,
    2 ^ (k + 2), fun n hn => ?_⟩
  · refine add_nonneg (Finset.sum_nonneg fun h _ => hK_nonneg h.1 h.2) (by positivity)
  have hk1_le_n : k + 1 ≤ n := by
    have := (Nat.lt_two_pow_self (n := k + 2)).le
    omega
  have hsumm_shift :
      Summable (fun m : ℕ => (σ k (n + 1 + m) : ℝ) / ((n + 1 + m)! : ℝ)) := by
    have h1 := (summable_sigma_div_factorial k).comp_injective (add_left_injective (n + 1))
    have h2 :
        (fun m : ℕ => (σ k (n + 1 + m) : ℝ) / ((n + 1 + m)! : ℝ)) =
        (fun m : ℕ => (σ k (m + (n + 1)) : ℝ) / ((m + (n + 1))! : ℝ)) := by
      ext m; rw [add_comm]
    rw [h2]
    exact h1
  have htail_split :
      tail k n =
        (∑ h ∈ Finset.Icc 1 (k + 1), (n ! : ℝ) * ((σ k (n + h) : ℝ) / ((n + h)! : ℝ))) +
        (n ! : ℝ) * ∑' m : ℕ, (σ k (n + k + 2 + m) : ℝ) / ((n + k + 2 + m)! : ℝ) := by
    have hsplit := hsumm_shift.sum_add_tsum_nat_add (k + 1)
    rw [tail, ← hsplit, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_range] at hm
        rw [Finset.mem_Icc]
        omega
      · intro m₁ _ m₂ _ h; omega
      · intro h hh
        rw [Finset.mem_Icc] at hh
        refine ⟨h - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _
        have h1 : n + 1 + m = n + (m + 1) := by omega
        rw [h1]
    · congr 1
      refine tsum_congr fun m => ?_
      have h1 : n + 1 + (m + (k + 1)) = n + k + 2 + m := by omega
      rw [h1]
  rw [htail_split]
  set S_main := ∑ h ∈ Finset.Icc 1 (k + 1),
    (n ! : ℝ) * ((σ k (n + h) : ℝ) / ((n + h)! : ℝ))
  set S_approx := ∑ h ∈ Finset.Icc 1 (k + 1),
    rho k (n + h) * ∑ r ∈ Finset.range (k + 2 - h),
      (expCoeff k h r : ℝ) * (n : ℝ) ^ ((k : ℤ) - (h : ℤ) - (r : ℤ))
  set T_rem := (n ! : ℝ) * ∑' m : ℕ,
    (σ k (n + k + 2 + m) : ℝ) / ((n + k + 2 + m)! : ℝ)
  have hrew : S_main + T_rem - S_approx = (S_main - S_approx) + T_rem := by ring
  rw [hrew]
  have hmain_bd :
      |S_main - S_approx| ≤
        (∑ h ∈ (Finset.Icc 1 (k + 1)).attach, K h.1 h.2) / ((n : ℝ) * Real.sqrt n) := by
    rw [Finset.sum_div]
    have hsub :
        S_main - S_approx =
          ∑ h ∈ (Finset.Icc 1 (k + 1)).attach,
            ((n ! : ℝ) * ((σ k (n + h.1) : ℝ) / ((n + h.1)! : ℝ)) -
              rho k (n + h.1) * ∑ r ∈ Finset.range (k + 2 - h.1),
                (expCoeff k h.1 r : ℝ) * (n : ℝ) ^ ((k : ℤ) - (h.1 : ℤ) - (r : ℤ))) := by
      dsimp only [S_main, S_approx]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_attach (Finset.Icc 1 (k + 1))]
    rw [hsub]
    calc
      |∑ h ∈ (Finset.Icc 1 (k + 1)).attach, _|
          ≤ ∑ h ∈ (Finset.Icc 1 (k + 1)).attach,
              |(n ! : ℝ) * ((σ k (n + h.1) : ℝ) / ((n + h.1)! : ℝ)) -
                rho k (n + h.1) * ∑ r ∈ Finset.range (k + 2 - h.1),
                  (expCoeff k h.1 r : ℝ) * (n : ℝ) ^ ((k : ℤ) - (h.1 : ℤ) - (r : ℤ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ (Finset.Icc 1 (k + 1)).attach, K h.1 h.2 / ((n : ℝ) * Real.sqrt n) :=
            Finset.sum_le_sum fun h _ => hK_bd h.1 h.2 n hk1_le_n
  have hrem_bd := omitted_tail_bound k n hn
  calc
    |(S_main - S_approx) + T_rem|
        ≤ |S_main - S_approx| + |T_rem| := abs_add_le _ _
    _ = |S_main - S_approx| + T_rem := by rw [abs_of_nonneg hrem_bd.1]
    _ ≤ (∑ h ∈ (Finset.Icc 1 (k + 1)).attach, K h.1 h.2) / ((n : ℝ) * Real.sqrt n) +
        (2 : ℝ) ^ (k + 3) / ((n : ℝ) * Real.sqrt n) := add_le_add hmain_bd hrem_bd.2
    _ = ((∑ h ∈ (Finset.Icc 1 (k + 1)).attach, K h.1 h.2) + (2 : ℝ) ^ (k + 3)) /
        ((n : ℝ) * Real.sqrt n) := by rw [add_div]

private lemma natDegree_comp_X_add_one_sub_le (d : ℕ) (P : Polynomial ℝ)
    (hP : P.natDegree ≤ d + 1) :
    (P.comp (Polynomial.X + 1) - P).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [Polynomial.coeff_sub]
  have hX1 : (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X + Polynomial.C 1 := by simp
  have hX : (Polynomial.X + 1 : Polynomial ℝ).natDegree = 1 := by
    rw [hX1]
    exact Polynomial.natDegree_X_add_C 1
  have hX_monic : (Polynomial.X + 1 : Polynomial ℝ).Monic := by
    rw [hX1]
    exact Polynomial.monic_X_add_C 1
  have hdeg_comp : (P.comp (Polynomial.X + 1)).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hX, mul_one]
  by_cases hlt : P.natDegree < n
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (P.comp _).natDegree < n),
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, sub_self]
  · have hEq : P.natDegree = n := by omega
    have h1 : (P.comp (Polynomial.X + 1)).coeff n = (P.comp (Polynomial.X + 1)).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg_comp, hEq]
    have h2 : P.coeff n = P.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hEq]
    rw [h1, h2, Polynomial.leadingCoeff_comp (by rw [hX]; omega), hX_monic.leadingCoeff, one_pow,
      mul_one, sub_self]

private lemma finDiff_poly_eq_zero (d : ℕ) (P : Polynomial ℝ) (hP : P.natDegree ≤ d) :
    ∑ i : Fin (d + 2), ((-1 : ℝ) ^ (i : ℕ) * (Nat.choose (d + 1) (i : ℕ) : ℝ)) *
      P.eval (i : ℝ) = 0 := by
  induction d generalizing P with
  | zero =>
    have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    rw [hC]
    simp [Fin.sum_univ_two]
  | succ d ih =>
    let Q : Polynomial ℝ := P.comp (Polynomial.X + 1) - P
    have hQ : Q.natDegree ≤ d := natDegree_comp_X_add_one_sub_le d P hP
    have hIH := ih Q hQ
    rw [Fin.sum_univ_eq_sum_range
      (fun i => ((-1 : ℝ) ^ i * (Nat.choose (d + 1) i : ℝ)) * Q.eval (i : ℝ))] at hIH
    rw [Fin.sum_univ_eq_sum_range
      (fun i => ((-1 : ℝ) ^ i * (Nat.choose (d + 2) i : ℝ)) * P.eval (i : ℝ))]
    have hQ_eval : ∀ i : ℕ, Q.eval (i : ℝ) = P.eval ((i : ℝ) + 1) - P.eval (i : ℝ) := by
      intro i
      simp [Q, Polynomial.eval_sub, Polynomial.eval_comp]
    simp_rw [hQ_eval, mul_sub, Finset.sum_sub_distrib] at hIH
    have h_eq :
        ∑ i ∈ Finset.range (d + 3),
          ((-1 : ℝ) ^ i * (Nat.choose (d + 2) i : ℝ)) * P.eval (i : ℝ) =
        (∑ i ∈ Finset.range (d + 2),
          ((-1 : ℝ) ^ i * (Nat.choose (d + 1) i : ℝ)) * P.eval (i : ℝ)) -
        (∑ i ∈ Finset.range (d + 2),
          ((-1 : ℝ) ^ i * (Nat.choose (d + 1) i : ℝ)) * P.eval ((i : ℝ) + 1)) := by
      let gL : ℕ → ℝ := fun i =>
        ((-1 : ℝ) ^ i * (Nat.choose (d + 2) i : ℝ)) * P.eval (i : ℝ)
      let gR₁ : ℕ → ℝ := fun i =>
        ((-1 : ℝ) ^ i * (Nat.choose (d + 1) i : ℝ)) * P.eval (i : ℝ)
      let gR₂ : ℕ → ℝ := fun i =>
        ((-1 : ℝ) ^ i * (Nat.choose (d + 1) i : ℝ)) * P.eval ((i : ℝ) + 1)
      change ∑ i ∈ Finset.range (d + 3), gL i =
        (∑ i ∈ Finset.range (d + 2), gR₁ i) - ∑ i ∈ Finset.range (d + 2), gR₂ i
      rw [Finset.sum_range_succ gL (d + 2), Finset.sum_range_succ' gL (d + 1),
        Finset.sum_range_succ' gR₁ (d + 1), Finset.sum_range_succ gR₂ (d + 1)]
      have h_mid :
          ∑ k ∈ Finset.range (d + 1), gL (k + 1) =
          (∑ k ∈ Finset.range (d + 1), gR₁ (k + 1)) -
            ∑ k ∈ Finset.range (d + 1), gR₂ k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [gL, gR₁, gR₂]
        rw [Nat.choose_succ_succ (d + 1) k]
        push_cast
        ring
      rw [h_mid]
      have harg : ((d + 1 : ℕ) : ℝ) + 1 = ((d + 2 : ℕ) : ℝ) := by push_cast; ring
      simp only [gL, gR₁, gR₂, harg, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one,
        pow_zero, one_mul, Nat.cast_zero]
      ring
    rw [h_eq]
    linarith

private abbrev GridIdx (k : ℕ) := Fin k → Fin (k + 2)
private def gridB (k : ℕ) : ℕ := (k + 2) ^ k
private def gridF (k : ℕ) : ℕ := (gridB k)!
private def gridC (k : ℕ) : ℕ := k * (k + 1) * gridB k
private def gridS (k : ℕ) (e : GridIdx k) : ℕ := ∑ m : Fin k, (e m : ℕ) * (k + 2) ^ (m : ℕ)
private def gridP (k : ℕ) (e : GridIdx k) : ℕ := 1 + gridF k * (gridC k + gridS k e)
private def gridT (k : ℕ) (e : GridIdx k) : ℕ :=
  gridF k * ∑ m : Fin k, ((m : ℕ) + 1) * (e m : ℕ) * (k + 2) ^ (m : ℕ)
private def gridW (k : ℕ) (e : GridIdx k) : ℤ :=
  ∏ m : Fin k, (-1 : ℤ) ^ (e m : ℕ) * (Nat.choose (k + 1) (e m : ℕ) : ℤ)
private def gridShift (k : ℕ) (e : GridIdx k) (h : ℕ) : ℕ := h * gridP k e - gridT k e
private def gridMax (k : ℕ) : GridIdx k := fun _ => ⟨k + 1, by omega⟩

private lemma base_sum_lt (b : ℕ) (n : ℕ) (d : ℕ → ℕ) (hd : ∀ m < n, d m < b) :
    ∑ m ∈ Finset.range n, d m * b ^ m < b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have h1 := ih (fun m hm => hd m (by omega))
    have h2 : d n < b := hd n (by omega)
    have h3 : (d n + 1) * b ^ n ≤ b * b ^ n := Nat.mul_le_mul_right _ (by omega)
    linarith

private lemma base_sum_inj (b : ℕ) (n : ℕ) (d₁ d₂ : ℕ → ℕ)
    (h₁ : ∀ m < n, d₁ m < b) (h₂ : ∀ m < n, d₂ m < b)
    (heq : ∑ m ∈ Finset.range n, d₁ m * b ^ m = ∑ m ∈ Finset.range n, d₂ m * b ^ m) :
    ∀ m < n, d₁ m = d₂ m := by
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at heq
    have hs₁ := base_sum_lt b n d₁ (fun m hm => h₁ m (by omega))
    have hs₂ := base_sum_lt b n d₂ (fun m hm => h₂ m (by omega))
    have htop : d₁ n = d₂ n := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (d₁ n + 1) * b ^ n ≤ d₂ n * b ^ n := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at hle
        omega
      · have hle : (d₂ n + 1) * b ^ n ≤ d₁ n * b ^ n := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at hle
        omega
    have hrest :
        ∑ m ∈ Finset.range n, d₁ m * b ^ m = ∑ m ∈ Finset.range n, d₂ m * b ^ m := by
      rw [htop] at heq
      omega
    have hih := ih (fun m hm => h₁ m (by omega)) (fun m hm => h₂ m (by omega)) hrest
    intro m hm
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
    · exact hih m hlt
    · exact htop

private lemma gridS_lt_gridB (k : ℕ) (e : GridIdx k) : gridS k e < gridB k := by
  unfold gridS gridB
  let d : ℕ → ℕ := fun m => if h : m < k then (e ⟨m, h⟩ : ℕ) else 0
  have hsum : ∑ m : Fin k, (e m : ℕ) * (k + 2) ^ (m : ℕ) =
      ∑ m ∈ Finset.range k, d m * (k + 2) ^ m := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => d m * (k + 2) ^ m)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [d]
  rw [hsum]
  refine base_sum_lt (k + 2) k d fun m hm => ?_
  simp only [d, dif_pos hm]
  exact (e ⟨m, hm⟩).isLt

private lemma gridS_injective (k : ℕ) : Function.Injective (gridS k) := by
  intro e₁ e₂ heq
  let d₁ : ℕ → ℕ := fun m => if h : m < k then (e₁ ⟨m, h⟩ : ℕ) else 0
  let d₂ : ℕ → ℕ := fun m => if h : m < k then (e₂ ⟨m, h⟩ : ℕ) else 0
  have hsum₁ : gridS k e₁ = ∑ m ∈ Finset.range k, d₁ m * (k + 2) ^ m := by
    unfold gridS
    rw [← Fin.sum_univ_eq_sum_range (fun m => d₁ m * (k + 2) ^ m)]
    exact Finset.sum_congr rfl fun m _ => by simp [d₁]
  have hsum₂ : gridS k e₂ = ∑ m ∈ Finset.range k, d₂ m * (k + 2) ^ m := by
    unfold gridS
    rw [← Fin.sum_univ_eq_sum_range (fun m => d₂ m * (k + 2) ^ m)]
    exact Finset.sum_congr rfl fun m _ => by simp [d₂]
  rw [hsum₁, hsum₂] at heq
  have hd := base_sum_inj (k + 2) k d₁ d₂
    (fun m hm => by simp only [d₁, dif_pos hm]; exact (e₁ ⟨m, hm⟩).isLt)
    (fun m hm => by simp only [d₂, dif_pos hm]; exact (e₂ ⟨m, hm⟩).isLt)
    heq
  funext m
  have hm := hd m.val m.isLt
  simp only [d₁, d₂, dif_pos m.isLt, Fin.eta] at hm
  exact Fin.ext hm

private lemma gridP_pos (k : ℕ) (e : GridIdx k) : 0 < gridP k e := by
  unfold gridP
  omega

private lemma gridT_lt_gridP (k : ℕ) (e : GridIdx k) : gridT k e < gridP k e := by
  unfold gridT gridP
  have hsum : ∑ m : Fin k, ((m : ℕ) + 1) * (e m : ℕ) * (k + 2) ^ (m : ℕ) ≤ gridC k := by
    have h1 : ∑ m : Fin k, ((m : ℕ) + 1) * (e m : ℕ) * (k + 2) ^ (m : ℕ) ≤
        ∑ m : Fin k, k * ((e m : ℕ) * (k + 2) ^ (m : ℕ)) := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    rw [← Finset.mul_sum] at h1
    have h2 : k * gridS k e ≤ k * gridB k := Nat.mul_le_mul_left k (le_of_lt (gridS_lt_gridB k e))
    have h3 : k * gridB k ≤ k * (k + 1) * gridB k := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left k (Nat.le_mul_of_pos_left _ (by omega))
    exact h1.trans (h2.trans h3)
  have hmul : gridF k * ∑ m : Fin k, ((m : ℕ) + 1) * (e m : ℕ) * (k + 2) ^ (m : ℕ) ≤
      gridF k * (gridC k + gridS k e) :=
    Nat.mul_le_mul_left _ (hsum.trans (Nat.le_add_right _ _))
  omega

private lemma gridShift_pos (k : ℕ) (e : GridIdx k) (h : ℕ) (hh : 1 ≤ h) : 1 ≤ gridShift k e h := by
  unfold gridShift
  have h1 : gridT k e < gridP k e := gridT_lt_gridP k e
  have h2 : gridP k e ≤ h * gridP k e := Nat.le_mul_of_pos_left _ (by omega)
  omega

private lemma gridP_pairwise_coprime (k : ℕ) (hk : 1 ≤ k) :
    Pairwise (fun e₁ e₂ : GridIdx k => Nat.Coprime (gridP k e₁) (gridP k e₂)) := by
  have _ := hk
  intro e₁ e₂ hne
  by_contra hnc
  rw [Nat.Coprime] at hnc
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hnc
  have hq1 : q ∣ gridP k e₁ := hq_dvd.trans (Nat.gcd_dvd_left _ _)
  have hq2 : q ∣ gridP k e₂ := hq_dvd.trans (Nat.gcd_dvd_right _ _)
  have hs_ne : gridS k e₁ ≠ gridS k e₂ := fun h => hne (gridS_injective k h)
  have hqF : q ∣ gridF k := by
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · have hsub : gridP k e₂ - gridP k e₁ = gridF k * (gridS k e₂ - gridS k e₁) := by
        unfold gridP
        have : gridC k + gridS k e₁ ≤ gridC k + gridS k e₂ := by omega
        calc 1 + gridF k * (gridC k + gridS k e₂) - (1 + gridF k * (gridC k + gridS k e₁))
            = gridF k * (gridC k + gridS k e₂) - gridF k * (gridC k + gridS k e₁) := by omega
          _ = gridF k * ((gridC k + gridS k e₂) - (gridC k + gridS k e₁)) := by
              rw [Nat.mul_sub]
          _ = gridF k * (gridS k e₂ - gridS k e₁) := by congr 1; omega
      have hqd : q ∣ gridF k * (gridS k e₂ - gridS k e₁) := by
        rw [← hsub]
        exact Nat.dvd_sub hq2 hq1
      rcases hq_prime.dvd_mul.mp hqd with hqF | hqS
      · exact hqF
      · have hltB : gridS k e₂ - gridS k e₁ ≤ gridB k := by
          have := gridS_lt_gridB k e₂; omega
        exact hqS.trans (Nat.dvd_factorial (by omega) hltB)
    · have hsub : gridP k e₁ - gridP k e₂ = gridF k * (gridS k e₁ - gridS k e₂) := by
        unfold gridP
        calc 1 + gridF k * (gridC k + gridS k e₁) - (1 + gridF k * (gridC k + gridS k e₂))
            = gridF k * (gridC k + gridS k e₁) - gridF k * (gridC k + gridS k e₂) := by omega
          _ = gridF k * ((gridC k + gridS k e₁) - (gridC k + gridS k e₂)) := by
              rw [Nat.mul_sub]
          _ = gridF k * (gridS k e₁ - gridS k e₂) := by congr 1; omega
      have hqd : q ∣ gridF k * (gridS k e₁ - gridS k e₂) := by
        rw [← hsub]
        exact Nat.dvd_sub hq1 hq2
      rcases hq_prime.dvd_mul.mp hqd with hqF | hqS
      · exact hqF
      · have hltB : gridS k e₁ - gridS k e₂ ≤ gridB k := by
          have := gridS_lt_gridB k e₁; omega
        exact hqS.trans (Nat.dvd_factorial (by omega) hltB)
  have hq_prod : q ∣ gridF k * (gridC k + gridS k e₁) := hqF.mul_right _
  have hq_one : q ∣ 1 := (Nat.dvd_add_left hq_prod).mp hq1
  exact hq_prime.not_dvd_one hq_one

private lemma gridP_coprime_h (k : ℕ) (hk : 1 ≤ k) (e : GridIdx k) (h : ℕ)
    (hh1 : 1 ≤ h) (hh2 : h ≤ k + 1) : Nat.Coprime (gridP k e) h := by
  have hleB : h ≤ gridB k := by
    unfold gridB
    have h1 : k + 2 = (k + 2) ^ 1 := (pow_one (k + 2)).symm
    have h2 : (k + 2) ^ 1 ≤ (k + 2) ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hhF : h ∣ gridF k := Nat.dvd_factorial (by omega) hleB
  have hh_prod : h ∣ gridF k * (gridC k + gridS k e) := hhF.mul_right _
  rw [Nat.Coprime]
  have hg1 : Nat.gcd (gridP k e) h ∣ 1 := by
    have hgp : Nat.gcd (gridP k e) h ∣ gridP k e := Nat.gcd_dvd_left _ _
    have hgh : Nat.gcd (gridP k e) h ∣ h := Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_left (hgh.trans hh_prod)).mp hgp
  exact Nat.eq_one_of_dvd_one hg1

private lemma gridShift_lt_max (k : ℕ) (hk : 1 ≤ k) (e : GridIdx k) (h : ℕ)
    (hh1 : 1 ≤ h) (hh2 : h ≤ k + 1) (hne : (e, h) ≠ (gridMax k, k + 1)) :
    gridShift k e h < gridShift k (gridMax k) (k + 1) := by
  have _ := hk
  unfold gridShift
  have hT_le : gridT k e ≤ h * gridP k e :=
    le_trans (le_of_lt (gridT_lt_gridP k e)) (Nat.le_mul_of_pos_left _ (by omega))
  have hTm_le : gridT k (gridMax k) ≤ (k + 1) * gridP k (gridMax k) :=
    le_trans (le_of_lt (gridT_lt_gridP k (gridMax k))) (Nat.le_mul_of_pos_left _ (by omega))
  suffices hgoal :
      h * gridP k e + gridT k (gridMax k) < (k + 1) * gridP k (gridMax k) + gridT k e by
    omega
  by_cases hh_lt : h < k + 1
  · have hS_le : gridS k e ≤ gridS k (gridMax k) := by
      unfold gridS gridMax
      refine Finset.sum_le_sum fun m _ => ?_
      refine Nat.mul_le_mul_right _ ?_
      dsimp only
      have := (e m).isLt
      omega
    have hP_le : gridP k e ≤ gridP k (gridMax k) := by
      unfold gridP
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left hS_le _)) _
    have h1 : h * gridP k e ≤ k * gridP k (gridMax k) :=
      Nat.mul_le_mul (by omega) hP_le
    have h2 : gridT k (gridMax k) < gridP k (gridMax k) := gridT_lt_gridP k (gridMax k)
    calc h * gridP k e + gridT k (gridMax k)
        < k * gridP k (gridMax k) + gridP k (gridMax k) := by omega
      _ = (k + 1) * gridP k (gridMax k) := by ring
      _ ≤ (k + 1) * gridP k (gridMax k) + gridT k e := Nat.le_add_right _ _
  · have hh_eq : h = k + 1 := by omega
    subst hh_eq
    have he_ne : e ≠ gridMax k := fun he => hne (by simp [he])
    have hex : ∃ m : Fin k, (e m : ℕ) < k + 1 := by
      by_contra hall
      push Not at hall
      apply he_ne
      funext m
      apply Fin.ext
      have := (e m).isLt
      have := hall m
      simp only [gridMax]
      omega
    have hF_pos : 0 < gridF k := Nat.factorial_pos _
    have hsum_lt :
        (k + 1) * gridS k e +
          ∑ m : Fin k, ((m : ℕ) + 1) * (gridMax k m : ℕ) * (k + 2) ^ (m : ℕ) <
        (k + 1) * gridS k (gridMax k) +
          ∑ m : Fin k, ((m : ℕ) + 1) * (e m : ℕ) * (k + 2) ^ (m : ℕ) := by
      unfold gridS
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_lt_sum ?_ ?_
      · intro m _
        have hm_lt : (m : ℕ) < k := m.isLt
        have he_le : (e m : ℕ) ≤ k + 1 := by have := (e m).isLt; omega
        simp only [gridMax]
        have hcoeff : (k + 1) * (e m : ℕ) + ((m : ℕ) + 1) * (k + 1) ≤
            (k + 1) * (k + 1) + ((m : ℕ) + 1) * (e m : ℕ) := by nlinarith
        have hpow := Nat.mul_le_mul_right ((k + 2) ^ (m : ℕ)) hcoeff
        linarith
      · obtain ⟨m₀, hm₀⟩ := hex
        refine ⟨m₀, Finset.mem_univ m₀, ?_⟩
        have hm_lt : (m₀ : ℕ) < k := m₀.isLt
        simp only [gridMax]
        have hcoeff : (k + 1) * (e m₀ : ℕ) + ((m₀ : ℕ) + 1) * (k + 1) <
            (k + 1) * (k + 1) + ((m₀ : ℕ) + 1) * (e m₀ : ℕ) := by nlinarith
        have hpow_pos : 0 < (k + 2) ^ (m₀ : ℕ) := by positivity
        have hpow := Nat.mul_lt_mul_of_pos_right hcoeff hpow_pos
        linarith
    unfold gridP gridT
    have hmul := Nat.mul_lt_mul_of_pos_left hsum_lt hF_pos
    linarith

private lemma gridW_max_ne_zero (k : ℕ) : gridW k (gridMax k) ≠ 0 := by
  unfold gridW gridMax
  rw [Finset.prod_ne_zero_iff]
  intro m _
  simp

private lemma exists_crt_list {α : Type*} (l : List α) (f m : α → ℕ)
    (hm_pos : ∀ a ∈ l, 0 < m a)
    (hcop : l.Pairwise (fun a b => Nat.Coprime (m a) (m b))) :
    ∃ Q A : ℕ, 0 < Q ∧ Q = (l.map m).prod ∧ ∀ a ∈ l, A ≡ f a [MOD m a] := by
  induction l with
  | nil =>
    exact ⟨1, 0, Nat.one_pos, rfl, fun _ h => by cases h⟩
  | cons a t ih =>
    rw [List.pairwise_cons] at hcop
    obtain ⟨Q_t, A_t, hQt_pos, hQt_eq, hAt⟩ := ih
      (fun b hb => hm_pos b (List.mem_cons_of_mem a hb)) hcop.2
    have hcop_prod : Nat.Coprime (m a) Q_t := by
      rw [hQt_eq]
      exact Nat.coprime_list_prod_right_iff.mpr (by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨b, hb, rfl⟩ := hx
        exact hcop.1 b hb)
    let cr := Nat.chineseRemainder hcop_prod (f a) A_t
    refine ⟨m a * Q_t, cr.val, Nat.mul_pos (hm_pos a List.mem_cons_self) hQt_pos, ?_, ?_⟩
    · simp [hQt_eq]
    · intro b hb
      rw [List.mem_cons] at hb
      rcases hb with rfl | hbt
      · exact cr.property.1
      · have hdvd : m b ∣ Q_t := by
          rw [hQt_eq]
          exact List.dvd_prod (List.mem_map_of_mem hbt)
        exact (cr.property.2.of_dvd hdvd).trans (hAt b hbt)

private lemma exists_crt_progression (k : ℕ) (hk : 1 ≤ k) :
    ∃ Q A : ℕ, 0 < Q ∧ ∀ e : GridIdx k, A ≡ gridT k e [MOD (gridP k e) ^ 2] := by
  let l : List (GridIdx k) := (Finset.univ : Finset (GridIdx k)).toList
  have hnodup : l.Nodup := Finset.nodup_toList _
  have hcop : l.Pairwise (fun e₁ e₂ => Nat.Coprime ((gridP k e₁) ^ 2) ((gridP k e₂) ^ 2)) :=
    hnodup.imp (fun hne => (gridP_pairwise_coprime k hk hne).pow 2 2)
  obtain ⟨Q, A, hQ_pos, _, hA⟩ := exists_crt_list l (gridT k) (fun e => (gridP k e) ^ 2)
    (fun e _ => pow_pos (gridP_pos k e) 2) hcop
  refine ⟨Q, A, hQ_pos, fun e => hA e ?_⟩
  exact Finset.mem_toList.mpr (Finset.mem_univ e)

private lemma grid_cancel_nonneg (k : ℕ) (hk : 1 ≤ k) (h : ℕ) (hh1 : 1 ≤ h) (hh2 : h ≤ k)
    (r : ℕ) (hr : r ≤ k - h) (N : ℝ) (f : ℕ → ℝ) :
    ∑ e : GridIdx k, (gridW k e : ℝ) *
      ((gridP k e : ℝ) ^ (h + r) * (N - (gridT k e : ℝ)) ^ (k - h - r)) *
      f (gridShift k e h) = 0 := by
  have _ := hk
  let m₀ : Fin k := ⟨h - 1, by omega⟩
  have hm₀_val : (m₀ : ℕ) + 1 = h := by simp [m₀]; omega
  let splitEquiv := Equiv.piSplitAt m₀ (fun _ : Fin k => Fin (k + 2))
  rw [← Fintype.sum_equiv splitEquiv.symm _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun e' _ => ?_
  let e : Fin (k + 2) → GridIdx k := fun i => splitEquiv.symm (i, e')
  have he_m₀ : ∀ i : Fin (k + 2), e i m₀ = i := fun i => by
    simp [e, splitEquiv]
  have he_ne : ∀ (i : Fin (k + 2)) (m : Fin k) (hm : m ≠ m₀), e i m = e' ⟨m, hm⟩ := by
    intro i m hm
    simp [e, splitEquiv, Equiv.piSplitAt_symm_apply, hm]
  -- 1. gridShift k (e i) h is independent of i
  let i₀ : Fin (k + 2) := ⟨0, by omega⟩
  have hshift_const : ∀ i : Fin (k + 2), gridShift k (e i) h = gridShift k (e i₀) h := by
    intro i
    have hcast : ∀ j : Fin (k + 2), (gridShift k (e j) h : ℤ) =
        (h : ℤ) * (gridP k (e j) : ℤ) - (gridT k (e j) : ℤ) := by
      intro j
      unfold gridShift
      have hle : gridT k (e j) ≤ h * gridP k (e j) :=
        le_trans (le_of_lt (gridT_lt_gridP k (e j))) (Nat.le_mul_of_pos_left _ (by omega))
      rw [Nat.cast_sub hle]
      push_cast
      rfl
    apply Nat.cast_injective (R := ℤ)
    rw [hcast i, hcast i₀]
    have hexpand : ∀ j : Fin (k + 2),
        (h : ℤ) * (gridP k (e j) : ℤ) - (gridT k (e j) : ℤ) =
        (h : ℤ) + (h : ℤ) * (gridF k : ℤ) * (gridC k : ℤ) +
        (gridF k : ℤ) * ∑ m ∈ Finset.univ.erase m₀,
          (((h : ℤ) - ((m : ℕ) + 1 : ℤ)) * (e j m : ℕ) * ((k + 2 : ℤ) ^ (m : ℕ))) := by
      intro j
      unfold gridP gridS gridT
      push_cast
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀)]
      have hterm :
          (h : ℤ) * ((gridF k : ℤ) * ((e j m₀ : ℕ) * (k + 2 : ℤ) ^ (m₀ : ℕ))) =
          (gridF k : ℤ) *
            ((((m₀ : ℕ) : ℤ) + 1) * (e j m₀ : ℕ) * (k + 2 : ℤ) ^ (m₀ : ℕ)) := by
        have hm₀z : ((m₀ : ℕ) : ℤ) + 1 = (h : ℤ) := by exact_mod_cast hm₀_val
        rw [hm₀z]; ring
      have hrest :
          (h : ℤ) * ((gridF k : ℤ) *
            ∑ m ∈ Finset.univ.erase m₀, (e j m : ℕ) * (k + 2 : ℤ) ^ (m : ℕ)) -
          (gridF k : ℤ) *
            ∑ m ∈ Finset.univ.erase m₀,
              (((m : ℕ) : ℤ) + 1) * (e j m : ℕ) * (k + 2 : ℤ) ^ (m : ℕ) =
          (gridF k : ℤ) * ∑ m ∈ Finset.univ.erase m₀,
            (((h : ℤ) - ((m : ℕ) + 1 : ℤ)) * (e j m : ℕ) *
              ((k + 2 : ℤ) ^ (m : ℕ))) := by
        rw [mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      linear_combination hterm + hrest
    rw [hexpand i, hexpand i₀]
    congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    have hne : m ≠ m₀ := Finset.ne_of_mem_erase hm
    rw [he_ne i m hne, he_ne i₀ m hne]
  -- 2. Factor gridW k (e i)
  let W₀ : ℝ := ∏ m ∈ Finset.univ.erase m₀,
    ((-1 : ℝ) ^ (e i₀ m : ℕ) * (Nat.choose (k + 1) (e i₀ m : ℕ) : ℝ))
  have hW_factor : ∀ i : Fin (k + 2),
      (gridW k (e i) : ℝ) =
      ((-1 : ℝ) ^ (i : ℕ) * (Nat.choose (k + 1) (i : ℕ) : ℝ)) * W₀ := by
    intro i
    unfold gridW
    push_cast
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m₀), he_m₀ i]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    have hne : m ≠ m₀ := Finset.ne_of_mem_erase hm
    rw [he_ne i m hne, he_ne i₀ m hne]
  -- 3. Express gridP and N - gridT as degree ≤ 1 polynomials in (i : ℝ)
  let a₁ : ℝ := (gridF k : ℝ) * (k + 2 : ℝ) ^ (m₀ : ℕ)
  let b₁ : ℝ := 1 + (gridF k : ℝ) * ((gridC k : ℝ) +
    ∑ m ∈ Finset.univ.erase m₀, (e i₀ m : ℕ) * (k + 2 : ℝ) ^ (m : ℕ))
  let P₁ : Polynomial ℝ := Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁
  have hP₁_eval : ∀ i : Fin (k + 2), (gridP k (e i) : ℝ) = P₁.eval (i : ℝ) := by
    intro i
    unfold gridP gridS
    push_cast
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀), he_m₀ i]
    have hsum_eq :
        ∑ m ∈ Finset.univ.erase m₀, ((e i m : ℕ) : ℝ) * (k + 2 : ℝ) ^ (m : ℕ) =
        ∑ m ∈ Finset.univ.erase m₀, ((e i₀ m : ℕ) : ℝ) * (k + 2 : ℝ) ^ (m : ℕ) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hne : m ≠ m₀ := Finset.ne_of_mem_erase hm
      rw [he_ne i m hne, he_ne i₀ m hne]
    rw [hsum_eq]
    simp only [P₁, a₁, b₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    ring
  let a₂ : ℝ := -((gridF k : ℝ) * ((((m₀ : ℕ) : ℝ) + 1) * (k + 2 : ℝ) ^ (m₀ : ℕ)))
  let b₂ : ℝ := N - (gridF k : ℝ) *
    ∑ m ∈ Finset.univ.erase m₀,
      ((((m : ℕ) : ℝ) + 1) * (e i₀ m : ℕ) * (k + 2 : ℝ) ^ (m : ℕ))
  let P₂ : Polynomial ℝ := Polynomial.C a₂ * Polynomial.X + Polynomial.C b₂
  have hP₂_eval : ∀ i : Fin (k + 2), N - (gridT k (e i) : ℝ) = P₂.eval (i : ℝ) := by
    intro i
    unfold gridT
    push_cast
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀), he_m₀ i]
    have hsum_eq :
        ∑ m ∈ Finset.univ.erase m₀,
          ((((m : ℕ) : ℝ) + 1) * ((e i m : ℕ) : ℝ) * (k + 2 : ℝ) ^ (m : ℕ)) =
        ∑ m ∈ Finset.univ.erase m₀,
          ((((m : ℕ) : ℝ) + 1) * ((e i₀ m : ℕ) : ℝ) * (k + 2 : ℝ) ^ (m : ℕ)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hne : m ≠ m₀ := Finset.ne_of_mem_erase hm
      rw [he_ne i m hne, he_ne i₀ m hne]
    rw [hsum_eq]
    simp only [P₂, a₂, b₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    ring
  have hdeg₁ : P₁.natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
    · simp
  have hdeg₂ : P₂.natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
    · simp
  let P : Polynomial ℝ := P₁ ^ (h + r) * P₂ ^ (k - h - r)
  have hdegP : P.natDegree ≤ k := by
    have hd1 : (P₁ ^ (h + r)).natDegree ≤ h + r :=
      le_trans Polynomial.natDegree_pow_le (by nlinarith)
    have hd2 : (P₂ ^ (k - h - r)).natDegree ≤ k - h - r :=
      le_trans Polynomial.natDegree_pow_le (by nlinarith)
    exact le_trans Polynomial.natDegree_mul_le (by omega)
  have hrewrite :
      ∑ i : Fin (k + 2),
        (gridW k (e i) : ℝ) *
          ((gridP k (e i) : ℝ) ^ (h + r) * (N - (gridT k (e i) : ℝ)) ^ (k - h - r)) *
          f (gridShift k (e i) h) =
      (W₀ * f (gridShift k (e i₀) h)) *
        ∑ i : Fin (k + 2),
          ((-1 : ℝ) ^ (i : ℕ) * (Nat.choose (k + 1) (i : ℕ) : ℝ)) * P.eval (i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hW_factor i, hP₁_eval i, hP₂_eval i, hshift_const i]
    simp only [P, Polynomial.eval_mul, Polynomial.eval_pow]
    ring
  rw [hrewrite, finDiff_poly_eq_zero k P hdegP, mul_zero]

private noncomputable def progTerm (k Q a d : ℕ) : ℝ :=
  if d = 0 then 0 else
    if Nat.gcd d Q ∣ a then (Nat.gcd d Q : ℝ) / (d : ℝ) ^ (k + 1) else 0

private noncomputable def progMean (k Q a : ℕ) : ℝ :=
  ∑' d : ℕ, if d = 0 then 0 else
    if Nat.gcd d Q ∣ a then (Nat.gcd d Q : ℝ) / (d : ℝ) ^ (k + 1) else 0

private lemma progMean_eq_tsum_progTerm (k Q a : ℕ) :
    progMean k Q a = ∑' d : ℕ, progTerm k Q a d := rfl

private lemma summable_const_div_pow (k : ℕ) (hk : 1 ≤ k) (C : ℝ) :
    Summable (fun d : ℕ => C / (d : ℝ) ^ (k + 1)) := by
  have h1 : Summable (fun d : ℕ => (1 : ℝ) / (d : ℝ) ^ (k + 1)) := by
    rw [Real.summable_one_div_nat_pow]
    omega
  simpa [div_eq_mul_inv] using h1.mul_left C

private lemma progTerm_nonneg (k Q a d : ℕ) : 0 ≤ progTerm k Q a d := by
  unfold progTerm
  split_ifs <;> positivity

private lemma progTerm_le (k Q a d : ℕ) (hQ : 0 < Q) :
    progTerm k Q a d ≤ (Q : ℝ) / (d : ℝ) ^ (k + 1) := by
  unfold progTerm
  split_ifs with hd hdiv
  · positivity
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.gcd_le_right d hQ
  · positivity

private lemma summable_progTerm (k Q a : ℕ) (hk : 1 ≤ k) (hQ : 0 < Q) :
    Summable (progTerm k Q a) :=
  Summable.of_nonneg_of_le (progTerm_nonneg k Q a) (fun d => progTerm_le k Q a d hQ)
    (summable_const_div_pow k hk (Q : ℝ))

private lemma progMean_pos (k Q a : ℕ) (hk : 1 ≤ k) (hQ : 0 < Q) :
    1 ≤ progMean k Q a := by
  rw [progMean_eq_tsum_progTerm]
  have h1 : progTerm k Q a 1 = 1 := by
    simp [progTerm]
  rw [← h1]
  exact (summable_progTerm k Q a hk hQ).le_tsum 1 (fun d _ => progTerm_nonneg k Q a d)

private lemma progMean_mod (k Q a b : ℕ) (hab : a ≡ b [MOD Q]) :
    progMean k Q a = progMean k Q b := by
  unfold progMean
  congr 1
  ext d
  by_cases hd : d = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    have hmod : a ≡ b [MOD Nat.gcd d Q] := hab.of_dvd (Nat.gcd_dvd_right d Q)
    have hiff : Nat.gcd d Q ∣ a ↔ Nat.gcd d Q ∣ b := hmod.dvd_iff (dvd_refl _)
    simp [hiff]

private lemma card_filter_mod_bounds (M d m₀ : ℕ) (hd : 0 < d) (hm₀ : m₀ < d) :
    M / d ≤ ((Finset.range M).filter (fun m => m % d = m₀)).card ∧
    ((Finset.range M).filter (fun m => m % d = m₀)).card ≤ M / d + 1 := by
  set S := (Finset.range M).filter (fun m => m % d = m₀)
  constructor
  · have hcard : (Finset.range (M / d)).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun j => d * j + m₀) ?_ ?_
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_range] at hj
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        dsimp only
        refine ⟨?_, ?_⟩
        · have h1 : d * (j + 1) ≤ d * (M / d) := Nat.mul_le_mul_left d hj
          have h2 : d * (M / d) ≤ M := Nat.mul_div_le M d
          have h3 : d * j + m₀ < d * (j + 1) := by
            rw [Nat.mul_add, mul_one]
            omega
          omega
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm₀]
      · intro j₁ _ j₂ _ heq
        dsimp only at heq
        have : d * j₁ = d * j₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left hd this
    simpa using hcard
  · have hcard : S.card ≤ (Finset.range (M / d + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun m => m / d) ?_ ?_
      · intro m hm
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
        rw [Finset.mem_coe, Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.le)
      · intro m₁ hm₁ m₂ hm₂ heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
        have h1 := Nat.div_add_mod m₁ d
        have h2 := Nat.div_add_mod m₂ d
        rw [heq, hm₁.2, ← hm₂.2] at h1
        omega
    simpa using hcard

private lemma exists_unique_mod_dvd (d' Q' a' : ℕ) (hd' : 0 < d') (hcop : Nat.Coprime d' Q') :
    ∃ m₀ < d', ∀ m : ℕ, d' ∣ Q' * m + a' ↔ m % d' = m₀ := by
  have : NeZero d' := ⟨hd'.ne'⟩
  have hu : IsUnit (Q' : ZMod d') := (ZMod.isUnit_iff_coprime Q' d').2 hcop.symm
  obtain ⟨u, hu_eq⟩ := hu
  let x : ZMod d' := -((u⁻¹ : (ZMod d')ˣ) : ZMod d') * (a' : ZMod d')
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  intro m
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hiff : (Q' : ZMod d') * (m : ZMod d') + (a' : ZMod d') = 0 ↔ (m : ZMod d') = x := by
    constructor
    · intro h
      have h1 : ((u : ZMod d') * (m : ZMod d')) = -(a' : ZMod d') := by
        rw [hu_eq]
        exact eq_neg_of_add_eq_zero_left h
      have h2 := congrArg (fun z : ZMod d' => ((u⁻¹ : (ZMod d')ˣ) : ZMod d') * z) h1
      simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at h2
      simpa [x, mul_neg, neg_mul] using h2
    · intro h
      rw [h, ← hu_eq]
      simp only [x, mul_neg, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      ring
  rw [hiff]
  have hx : ((x.val : ℕ) : ZMod d') = x := ZMod.natCast_zmod_val x
  conv_lhs => rw [← hx]
  rw [ZMod.natCast_eq_natCast_iff]
  simp only [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt x)]

private noncomputable def cesaroTerm (k Q a M d : ℕ) : ℝ :=
  if d = 0 then 0 else
    (((Finset.range M).filter (fun m => d ∣ Q * m + a)).card : ℝ) / ((M : ℝ) * (d : ℝ) ^ k)

private lemma cesaro_eq_tsum (k Q a M : ℕ) (ha : 0 < a) :
    (1 / (M : ℝ)) * ∑ m ∈ Finset.range M, rho k (Q * m + a) =
      ∑' d : ℕ, cesaroTerm k Q a M d := by
  set N := Q * M + a + 1
  have hsum_eq : ∑' d : ℕ, cesaroTerm k Q a M d =
      ∑ d ∈ Finset.range N, cesaroTerm k Q a M d := by
    refine tsum_eq_sum ?_
    intro d hd
    rw [Finset.mem_range, not_lt] at hd
    have hd0 : d ≠ 0 := by omega
    simp only [cesaroTerm, hd0, ↓reduceIte]
    have hempty : (Finset.range M).filter (fun m => d ∣ Q * m + a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m hm
      rw [Finset.mem_range] at hm
      intro hdvd
      have hpos : 0 < Q * m + a := by omega
      have hle : d ≤ Q * m + a := Nat.le_of_dvd hpos hdvd
      have hmul : Q * m ≤ Q * M := Nat.mul_le_mul_left Q hm.le
      omega
    simp [hempty]
  rw [hsum_eq]
  have hrho : ∀ m ∈ Finset.range M,
      rho k (Q * m + a) =
        ∑ d ∈ Finset.range N, if d ∣ Q * m + a then (1 : ℝ) / (d : ℝ) ^ k else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hpos : 0 < Q * m + a := by omega
    rw [rho_eq_sum_divisors k (Q * m + a) hpos]
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨hdvd, _⟩
      have hle : d ≤ Q * m + a := Nat.le_of_dvd hpos hdvd
      have hmul : Q * m ≤ Q * M := Nat.mul_le_mul_left Q hm.le
      exact ⟨by omega, hdvd⟩
    · intro ⟨_, hdvd⟩
      exact ⟨hdvd, hpos.ne'⟩
  rw [Finset.sum_congr rfl hrho, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d _
  by_cases hd : d = 0
  · subst hd
    simp only [cesaroTerm, ↓reduceIte]
    have hfalse : ∀ m ∈ Finset.range M, ¬ (0 ∣ Q * m + a) := by
      intro m _ h0
      have := zero_dvd_iff.mp h0
      omega
    rw [Finset.sum_ite_of_false hfalse, Finset.sum_const_zero, mul_zero]
  · simp only [cesaroTerm, hd, ↓reduceIte]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring

private lemma card_dvd_bounds (Q a M d : ℕ) (hd : 0 < d) :
    (¬ Nat.gcd d Q ∣ a →
      ((Finset.range M).filter (fun m => d ∣ Q * m + a)).card = 0) ∧
    (Nat.gcd d Q ∣ a →
      M / (d / Nat.gcd d Q) ≤ ((Finset.range M).filter (fun m => d ∣ Q * m + a)).card ∧
      ((Finset.range M).filter (fun m => d ∣ Q * m + a)).card ≤ M / (d / Nat.gcd d Q) + 1) := by
  set g := Nat.gcd d Q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left Q hd
  constructor
  · intro hndvd
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _ hdvd
    have hgd : g ∣ d := Nat.gcd_dvd_left d Q
    have hgQ : g ∣ Q := Nat.gcd_dvd_right d Q
    have h1 : g ∣ Q * m + a := dvd_trans hgd hdvd
    have h2 : g ∣ Q * m := dvd_mul_of_dvd_left hgQ m
    exact hndvd ((Nat.dvd_add_right h2).mp h1)
  · intro hdvd_a
    set d' := d / g
    set Q' := Q / g
    set a' := a / g
    have hd_eq : g * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d Q)
    have hQ_eq : g * Q' = Q := Nat.mul_div_cancel' (Nat.gcd_dvd_right d Q)
    have ha_eq : g * a' = a := Nat.mul_div_cancel' hdvd_a
    have hd'_pos : 0 < d' := by
      rcases Nat.eq_zero_or_pos d' with h0 | hpos
      · rw [h0, mul_zero] at hd_eq; omega
      · exact hpos
    have hcop : Nat.Coprime d' Q' := Nat.coprime_div_gcd_div_gcd hg
    obtain ⟨m₀, hm₀, hm_iff⟩ := exists_unique_mod_dvd d' Q' a' hd'_pos hcop
    have hfilt : (Finset.range M).filter (fun m => d ∣ Q * m + a) =
        (Finset.range M).filter (fun m => m % d' = m₀) := by
      refine Finset.filter_congr ?_
      intro m _
      rw [← hm_iff, ← hd_eq, ← hQ_eq, ← ha_eq, mul_assoc, ← mul_add]
      exact Nat.mul_dvd_mul_iff_left hg
    rw [hfilt]
    exact card_filter_mod_bounds M d' m₀ hd'_pos hm₀

private lemma norm_cesaroTerm_le (k Q a M d : ℕ) (hQ : 0 < Q) (ha : 0 < a) :
    ‖cesaroTerm k Q a M d‖ ≤ ((2 * Q + a : ℕ) : ℝ) / (d : ℝ) ^ (k + 1) := by
  have hnonneg : 0 ≤ cesaroTerm k Q a M d := by
    unfold cesaroTerm
    split_ifs <;> positivity
  rw [Real.norm_of_nonneg hnonneg]
  by_cases hd : d = 0
  · simp only [cesaroTerm, hd, ↓reduceIte]
    positivity
  by_cases hM : M = 0
  · simp only [cesaroTerm, hd, hM, ↓reduceIte, Nat.cast_zero, zero_mul, div_zero]
    positivity
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
  simp only [cesaroTerm, hd, ↓reduceIte]
  set S := (Finset.range M).filter (fun m => d ∣ Q * m + a)
  by_cases hS : S.card = 0
  · simp only [hS, Nat.cast_zero, zero_div]
    positivity
  have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS)
  obtain ⟨m, hm⟩ := hS_ne
  rw [Finset.mem_filter, Finset.mem_range] at hm
  have hd_le : d ≤ (Q + a) * M := by
    have h1 : d ≤ Q * m + a := Nat.le_of_dvd (by omega) hm.2
    have h2 : Q * m ≤ Q * M := Nat.mul_le_mul_left Q hm.1.le
    have h3 : a ≤ a * M := Nat.le_mul_of_pos_right a hM_pos
    rw [Nat.add_mul]
    omega
  set g := Nat.gcd d Q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left Q hd_pos
  have hgdvd_a : g ∣ a := by
    by_contra hndvd
    exact hS ((card_dvd_bounds Q a M d hd_pos).1 hndvd)
  have hcard_le : S.card ≤ M / (d / g) + 1 :=
    ((card_dvd_bounds Q a M d hd_pos).2 hgdvd_a).2
  have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d Q)
  have hd'_pos : 0 < d / g := by
    rcases Nat.eq_zero_or_pos (d / g) with h0 | hpos
    · rw [h0, mul_zero] at hd_eq; omega
    · exact hpos
  have hdiv_le : ((M / (d / g) : ℕ) : ℝ) ≤ (M : ℝ) / ((d / g : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self M (d / g)
  have h1 : (S.card : ℝ) / (M : ℝ) ≤ 1 / ((d / g : ℕ) : ℝ) + 1 / (M : ℝ) := by
    have hcard_r : (S.card : ℝ) ≤ ((M / (d / g) : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    calc (S.card : ℝ) / (M : ℝ)
        ≤ (((M / (d / g) : ℕ) : ℝ) + 1) / (M : ℝ) := by
          gcongr
      _ = ((M / (d / g) : ℕ) : ℝ) / (M : ℝ) + 1 / (M : ℝ) := add_div _ _ _
      _ ≤ ((M : ℝ) / ((d / g : ℕ) : ℝ)) / (M : ℝ) + 1 / (M : ℝ) := by
          gcongr
      _ = 1 / ((d / g : ℕ) : ℝ) + 1 / (M : ℝ) := by
          have hMr : (M : ℝ) ≠ 0 := by positivity
          field_simp [hMr]
  have h2 : 1 / ((d / g : ℕ) : ℝ) ≤ (Q : ℝ) / (d : ℝ) := by
    have hdeq_r : (g : ℝ) * ((d / g : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hd_eq
    have hgd'_eq : 1 / ((d / g : ℕ) : ℝ) = (g : ℝ) / (d : ℝ) := by
      rw [← hdeq_r]
      have hgr : (g : ℝ) ≠ 0 := by positivity
      have hd'r : ((d / g : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hgr, hd'r]
    rw [hgd'_eq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.gcd_le_right d hQ
  have h3 : 1 / (M : ℝ) ≤ ((Q + a : ℕ) : ℝ) / (d : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hd_le
  have h4 : (S.card : ℝ) / (M : ℝ) ≤ ((2 * Q + a : ℕ) : ℝ) / (d : ℝ) := by
    calc (S.card : ℝ) / (M : ℝ)
        ≤ 1 / ((d / g : ℕ) : ℝ) + 1 / (M : ℝ) := h1
      _ ≤ (Q : ℝ) / (d : ℝ) + ((Q + a : ℕ) : ℝ) / (d : ℝ) := add_le_add h2 h3
      _ = ((2 * Q + a : ℕ) : ℝ) / (d : ℝ) := by
          push_cast
          ring
  calc (S.card : ℝ) / ((M : ℝ) * (d : ℝ) ^ k)
      = ((S.card : ℝ) / (M : ℝ)) / (d : ℝ) ^ k := by rw [div_div]
    _ ≤ (((2 * Q + a : ℕ) : ℝ) / (d : ℝ)) / (d : ℝ) ^ k := by gcongr
    _ = ((2 * Q + a : ℕ) : ℝ) / (d : ℝ) ^ (k + 1) := by
        rw [div_div, pow_succ']

private lemma tendsto_cesaroTerm (k Q a d : ℕ) :
    Tendsto (fun M : ℕ => cesaroTerm k Q a M d) atTop (nhds (progTerm k Q a d)) := by
  by_cases hd : d = 0
  · simp [cesaroTerm, progTerm, hd]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  by_cases hdiv : Nat.gcd d Q ∣ a
  · simp only [cesaroTerm, progTerm, hd, hdiv, ↓reduceIte]
    set g := Nat.gcd d Q
    set d' := d / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left Q hd_pos
    have hd_eq : g * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d Q)
    have hd'_pos : 0 < d' := by
      rcases Nat.eq_zero_or_pos d' with h0 | hpos
      · rw [h0, mul_zero] at hd_eq; omega
      · exact hpos
    have hlim_eq : (g : ℝ) / (d : ℝ) ^ (k + 1) =
        (1 / (d' : ℝ)) / (d : ℝ) ^ k := by
      have hdeq_r : (g : ℝ) * (d' : ℝ) = (d : ℝ) := by exact_mod_cast hd_eq
      rw [div_div, pow_succ', ← hdeq_r]
      have hgr : (g : ℝ) ≠ 0 := by positivity
      have hd'r : (d' : ℝ) ≠ 0 := by positivity
      field_simp [hgr, hd'r]
    rw [hlim_eq]
    have hmain : Tendsto (fun M : ℕ =>
        (((Finset.range M).filter (fun m => d ∣ Q * m + a)).card : ℝ) / (M : ℝ))
        atTop (nhds (1 / (d' : ℝ))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun M : ℕ => 1 / (d' : ℝ) - 1 / (M : ℝ))
        (h := fun M : ℕ => 1 / (d' : ℝ) + 1 / (M : ℝ)) ?_ ?_ ?_ ?_
      · simpa using (tendsto_const_nhds (x := 1 / (d' : ℝ))).sub
          tendsto_one_div_atTop_nhds_zero_nat
      · simpa using (tendsto_const_nhds (x := 1 / (d' : ℝ))).add
          tendsto_one_div_atTop_nhds_zero_nat
      · filter_upwards [eventually_ge_atTop 1] with M hM
        have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
        have hlo : M / d' ≤ ((Finset.range M).filter (fun m => d ∣ Q * m + a)).card :=
          ((card_dvd_bounds Q a M d hd_pos).2 hdiv).1
        have hdiv_ge : (M : ℝ) / (d' : ℝ) - 1 ≤ ((M / d' : ℕ) : ℝ) := by
          have hrem : M = d' * (M / d') + M % d' := (Nat.div_add_mod M d').symm
          have hmod_lt : M % d' < d' := Nat.mod_lt M hd'_pos
          have hrem_r : (M : ℝ) =
              (d' : ℝ) * ((M / d' : ℕ) : ℝ) + ((M % d' : ℕ) : ℝ) := by
            exact_mod_cast hrem
          have hmod_r : ((M % d' : ℕ) : ℝ) < (d' : ℝ) := by exact_mod_cast hmod_lt
          have hd'r : (0 : ℝ) < (d' : ℝ) := by positivity
          rw [sub_le_iff_le_add, div_le_iff₀ hd'r]
          linarith
        calc 1 / (d' : ℝ) - 1 / (M : ℝ)
            = ((M : ℝ) / (d' : ℝ) - 1) / (M : ℝ) := by
              have hMr : (M : ℝ) ≠ 0 := hM_pos.ne'
              field_simp [hMr]
          _ ≤ ((M / d' : ℕ) : ℝ) / (M : ℝ) := by gcongr
          _ ≤ (((Finset.range M).filter (fun m => d ∣ Q * m + a)).card : ℝ) / (M : ℝ) := by
              gcongr
      · filter_upwards [eventually_ge_atTop 1] with M hM
        have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
        have hhi : ((Finset.range M).filter (fun m => d ∣ Q * m + a)).card ≤ M / d' + 1 :=
          ((card_dvd_bounds Q a M d hd_pos).2 hdiv).2
        have hdiv_le : ((M / d' : ℕ) : ℝ) ≤ (M : ℝ) / (d' : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self M d'
        have hhi_r : (((Finset.range M).filter (fun m => d ∣ Q * m + a)).card : ℝ) ≤
            ((M / d' : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
        calc (((Finset.range M).filter (fun m => d ∣ Q * m + a)).card : ℝ) / (M : ℝ)
            ≤ (((M / d' : ℕ) : ℝ) + 1) / (M : ℝ) := by gcongr
          _ ≤ ((M : ℝ) / (d' : ℝ) + 1) / (M : ℝ) := by gcongr
          _ = 1 / (d' : ℝ) + 1 / (M : ℝ) := by
              have hMr : (M : ℝ) ≠ 0 := hM_pos.ne'
              field_simp [hMr]
    have hdiv_pow := hmain.div_const ((d : ℝ) ^ k)
    refine hdiv_pow.congr ?_
    intro M
    rw [div_div]
  · simp only [cesaroTerm, progTerm, hd, hdiv, ↓reduceIte]
    have hzero : ∀ M : ℕ,
        (((Finset.range M).filter (fun m => d ∣ Q * m + a)).card : ℝ) /
          ((M : ℝ) * (d : ℝ) ^ k) = 0 := by
      intro M
      rw [(card_dvd_bounds Q a M d hd_pos).1 hdiv]
      simp
    simp [hzero]

private lemma tendsto_cesaro_rho (k Q a : ℕ) (hk : 1 ≤ k) (hQ : 0 < Q) (ha : 0 < a) :
    Tendsto (fun M : ℕ => (1 / (M : ℝ)) * ∑ m ∈ Finset.range M, rho k (Q * m + a))
      atTop (nhds (progMean k Q a)) := by
  rw [progMean_eq_tsum_progTerm]
  have htsum : Tendsto (fun M : ℕ => ∑' d : ℕ, cesaroTerm k Q a M d)
      atTop (nhds (∑' d : ℕ, progTerm k Q a d)) := by
    refine tendsto_tsum_of_dominated_convergence
      (summable_const_div_pow k hk ((2 * Q + a : ℕ) : ℝ))
      (fun d => tendsto_cesaroTerm k Q a d) ?_
    exact Eventually.of_forall (fun M d => norm_cesaroTerm_le k Q a M d hQ ha)
  refine htsum.congr ?_
  intro M
  exact (cesaro_eq_tsum k Q a M ha).symm

private lemma tsum_split_dvd (f : ℕ → ℝ) (L : ℕ) (hL : 0 < L)
    (hf_nn : ∀ d, 0 ≤ f d) (hf : Summable f) :
    (∑' d : ℕ, f d) =
      (∑' d : ℕ, if ¬ L ∣ d then f d else 0) + (∑' d₁ : ℕ, f (L * d₁)) := by
  have h1 : Summable (fun d : ℕ => if ¬ L ∣ d then f d else 0) :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> [exact le_rfl; exact hf_nn d])
      (fun d => by split_ifs <;> [exact hf_nn d; exact le_rfl]) hf
  have h2 : Summable (fun d : ℕ => if L ∣ d then f d else 0) :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> [exact hf_nn d; exact le_rfl])
      (fun d => by split_ifs <;> [exact le_rfl; exact hf_nn d]) hf
  have hsplit : (∑' d : ℕ, f d) =
      (∑' d : ℕ, if ¬ L ∣ d then f d else 0) +
        (∑' d : ℕ, if L ∣ d then f d else 0) := by
    rw [← h1.tsum_add h2]
    congr 1
    ext d
    by_cases h : L ∣ d <;> simp [h]
  rw [hsplit]
  congr 1
  have hinj : Function.Injective (fun d₁ : ℕ => L * d₁) := mul_right_injective₀ hL.ne'
  have hcomp := hinj.tsum_eq (f := fun d : ℕ => if L ∣ d then f d else 0) (by
    intro d hd
    by_cases h : L ∣ d
    · rcases h with ⟨d₁, rfl⟩
      exact ⟨d₁, rfl⟩
    · simp [h] at hd)
  rw [← hcomp]
  congr 1
  ext d₁
  simp

private lemma progTerm_mul_prime_not_dvd_d (k Q a L d : ℕ) (hL : L.Prime) (hnd : ¬ L ∣ d) :
    progTerm k (Q * L) a d = progTerm k Q a d := by
  have hcop : Nat.Coprime L d := hL.coprime_iff_not_dvd.mpr hnd
  have hgcd : Nat.gcd d (Q * L) = Nat.gcd d Q := by
    rw [Nat.gcd_comm, Nat.gcd_comm d Q]
    exact hcop.gcd_mul_right_cancel Q
  simp [progTerm, hgcd]

private lemma progTerm_scale_prime (k Q a L d₁ : ℕ) (hL : L.Prime) (hcop : Nat.Coprime L Q) :
    progTerm k Q a (L * d₁) = (1 / (L : ℝ) ^ (k + 1)) * progTerm k Q a d₁ := by
  by_cases hd₁ : d₁ = 0
  · simp [progTerm, hd₁]
  have hLd : L * d₁ ≠ 0 := mul_ne_zero hL.ne_zero hd₁
  have hgcd : Nat.gcd (L * d₁) Q = Nat.gcd d₁ Q := by
    rw [mul_comm]
    exact hcop.gcd_mul_right_cancel d₁
  simp only [progTerm, hLd, hd₁, ↓reduceIte, hgcd]
  split_ifs
  · push_cast
    rw [mul_pow]
    ring
  · ring

private lemma progMean_not_dvd_part (k Q a L : ℕ) (hk : 1 ≤ k) (hQ : 0 < Q)
    (hL : L.Prime) (hcop : Nat.Coprime L Q) :
    (∑' d : ℕ, if ¬ L ∣ d then progTerm k Q a d else 0) =
      (1 - 1 / (L : ℝ) ^ (k + 1)) * progMean k Q a := by
  have hsplit := tsum_split_dvd (progTerm k Q a) L hL.pos (progTerm_nonneg k Q a)
    (summable_progTerm k Q a hk hQ)
  have hmul : (∑' d₁ : ℕ, progTerm k Q a (L * d₁)) =
      (1 / (L : ℝ) ^ (k + 1)) * progMean k Q a := by
    rw [progMean_eq_tsum_progTerm, ← tsum_mul_left]
    congr 1
    ext d₁
    exact progTerm_scale_prime k Q a L d₁ hL hcop
  rw [← progMean_eq_tsum_progTerm, hmul] at hsplit
  linarith

private lemma progMean_mul_prime_not_dvd (k Q a L : ℕ) (hk : 1 ≤ k) (hQ : 0 < Q)
    (hL : L.Prime) (hcop : Nat.Coprime L Q) (hna : ¬ L ∣ a) :
    progMean k (Q * L) a = (1 - 1 / (L : ℝ) ^ (k + 1)) * progMean k Q a := by
  have hQL : 0 < Q * L := Nat.mul_pos hQ hL.pos
  rw [progMean_eq_tsum_progTerm,
    tsum_split_dvd (progTerm k (Q * L) a) L hL.pos (progTerm_nonneg k (Q * L) a)
      (summable_progTerm k (Q * L) a hk hQL)]
  have hpart1 : (∑' d : ℕ, if ¬ L ∣ d then progTerm k (Q * L) a d else 0) =
      (∑' d : ℕ, if ¬ L ∣ d then progTerm k Q a d else 0) := by
    congr 1
    ext d
    split_ifs with h
    · rfl
    · exact progTerm_mul_prime_not_dvd_d k Q a L d hL h
  have hpart2 : (∑' d₁ : ℕ, progTerm k (Q * L) a (L * d₁)) = 0 := by
    have hzero : ∀ d₁ : ℕ, progTerm k (Q * L) a (L * d₁) = 0 := by
      intro d₁
      by_cases hd₁ : d₁ = 0
      · simp [progTerm, hd₁]
      have hLd : L * d₁ ≠ 0 := mul_ne_zero hL.ne_zero hd₁
      have hgcd : Nat.gcd (L * d₁) (Q * L) = L * Nat.gcd d₁ Q := by
        rw [mul_comm Q L, Nat.gcd_mul_left]
      have hnd : ¬ (L * Nat.gcd d₁ Q ∣ a) := fun h => hna (dvd_trans (dvd_mul_right L _) h)
      simp [progTerm, hLd, hgcd, hnd]
    simp [hzero]
  rw [hpart1, hpart2, add_zero, progMean_not_dvd_part k Q a L hk hQ hL hcop]

private lemma progMean_mul_prime_dvd (k Q a L : ℕ) (hk : 1 ≤ k) (hQ : 0 < Q)
    (hL : L.Prime) (hcop : Nat.Coprime L Q) (ha : L ∣ a) :
    progMean k (Q * L) a =
      (1 - 1 / (L : ℝ) ^ (k + 1) + 1 / (L : ℝ) ^ k) * progMean k Q a := by
  have hQL : 0 < Q * L := Nat.mul_pos hQ hL.pos
  rw [progMean_eq_tsum_progTerm,
    tsum_split_dvd (progTerm k (Q * L) a) L hL.pos (progTerm_nonneg k (Q * L) a)
      (summable_progTerm k (Q * L) a hk hQL)]
  have hpart1 : (∑' d : ℕ, if ¬ L ∣ d then progTerm k (Q * L) a d else 0) =
      (∑' d : ℕ, if ¬ L ∣ d then progTerm k Q a d else 0) := by
    congr 1
    ext d
    split_ifs with h
    · rfl
    · exact progTerm_mul_prime_not_dvd_d k Q a L d hL h
  have hpart2 : (∑' d₁ : ℕ, progTerm k (Q * L) a (L * d₁)) =
      (1 / (L : ℝ) ^ k) * progMean k Q a := by
    rw [progMean_eq_tsum_progTerm, ← tsum_mul_left]
    congr 1
    ext d₁
    by_cases hd₁ : d₁ = 0
    · simp [progTerm, hd₁]
    have hLd : L * d₁ ≠ 0 := mul_ne_zero hL.ne_zero hd₁
    have hgcd : Nat.gcd (L * d₁) (Q * L) = L * Nat.gcd d₁ Q := by
      rw [mul_comm Q L, Nat.gcd_mul_left]
    have hcop_g : Nat.Coprime L (Nat.gcd d₁ Q) :=
      hcop.coprime_dvd_right (Nat.gcd_dvd_right d₁ Q)
    have hiff : L * Nat.gcd d₁ Q ∣ a ↔ Nat.gcd d₁ Q ∣ a := by
      constructor
      · exact fun h => dvd_trans (dvd_mul_left _ L) h
      · exact fun h => hcop_g.mul_dvd_of_dvd_of_dvd ha h
    simp only [progTerm, hLd, hd₁, ↓reduceIte, hgcd, hiff]
    split_ifs
    · have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne_zero
      push_cast
      rw [mul_pow, pow_succ']
      field_simp [hLr]
    · ring
  rw [hpart1, hpart2, progMean_not_dvd_part k Q a L hk hQ hL hcop]
  ring

private lemma tendsto_cesaro_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0)) :
    Tendsto (fun M : ℕ => (1 / (M : ℝ)) * ∑ m ∈ Finset.range M, u m) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  set B : ℝ := ∑ m ∈ Finset.range N, ‖u m‖
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg (fun m _ => norm_nonneg _)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * B / ε)
  refine ⟨max N (max M₀ 1), fun M hM => ?_⟩
  have hMN : N ≤ M := le_trans (le_max_left _ _) hM
  have hMM₀ : M₀ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM1 : 1 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero]
  have hsplit : ∑ m ∈ Finset.range M, u m =
      (∑ m ∈ Finset.range N, u m) + ∑ m ∈ Finset.Ico N M, u m := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun m hm₁ hm₂ => by
      rw [Finset.mem_range] at hm₁
      rw [Finset.mem_Ico] at hm₂
      omega))]
    congr 1
    ext m
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hnorm1 : ‖∑ m ∈ Finset.range N, u m‖ ≤ B := norm_sum_le _ _
  have hnorm2 : ‖∑ m ∈ Finset.Ico N M, u m‖ ≤ ((M - N : ℕ) : ℝ) * (ε / 2) := by
    calc ‖∑ m ∈ Finset.Ico N M, u m‖
        ≤ ∑ m ∈ Finset.Ico N M, ‖u m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Ico N M, (ε / 2) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          rw [Finset.mem_Ico] at hm
          have := hN m hm.1
          rw [Real.dist_eq, sub_zero] at this
          exact this.le
      _ = ((M - N : ℕ) : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hBM : B / (M : ℝ) < ε / 2 := by
    have hgt : 2 * B / ε < (M : ℝ) := lt_of_lt_of_le hM₀ (by exact_mod_cast hMM₀)
    rw [div_lt_iff₀ hM_pos]
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  have hMN_le : ((M - N : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM_pos]
    exact_mod_cast Nat.sub_le M N
  calc ‖(1 / (M : ℝ)) * ∑ m ∈ Finset.range M, u m‖
      = (1 / (M : ℝ)) * ‖∑ m ∈ Finset.range M, u m‖ := by
        rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (1 / (M : ℝ)) * (B + ((M - N : ℕ) : ℝ) * (ε / 2)) := by
        gcongr
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add hnorm1 hnorm2)
    _ = B / (M : ℝ) + (((M - N : ℕ) : ℝ) / (M : ℝ)) * (ε / 2) := by ring
    _ < ε / 2 + 1 * (ε / 2) := by
        have h2 : (((M - N : ℕ) : ℝ) / (M : ℝ)) * (ε / 2) ≤ 1 * (ε / 2) :=
          mul_le_mul_of_nonneg_right hMN_le (by positivity)
        linarith
    _ = ε := by ring

private theorem progression_mean_contradiction
    {I : Type*} [Fintype I]
    (k : ℕ) (hk : 1 ≤ k)
    (Q A : ℕ) (hQ : 0 < Q)
    (r : I → ℕ) (hr_pos : ∀ i, 1 ≤ r i)
    (c : I → ℝ)
    (i₀ : I) (hc₀ : c i₀ ≠ 0)
    (huniq : ∀ i, i ≠ i₀ → r i ≠ r i₀)
    (htend : Tendsto (fun m : ℕ => ∑ i : I, c i * rho k (Q * m + A + r i)) atTop (nhds 0)) :
    False := by
  classical
  obtain ⟨L, hL_ge, hL_prime⟩ :=
    Nat.exists_infinite_primes (Q + Fintype.card I + (∑ i : I, r i) + 2)
  have : Fact L.Prime := ⟨hL_prime⟩
  have hcop : Nat.Coprime L Q := by
    refine hL_prime.coprime_iff_not_dvd.mpr ?_
    intro hdvd
    have := Nat.le_of_dvd hQ hdvd
    omega
  have hQ_ne : (Q : ZMod L) ≠ 0 := by
    intro h0
    have hdvd : L ∣ Q := (ZMod.natCast_eq_zero_iff Q L).mp h0
    have := Nat.le_of_dvd hQ hdvd
    omega
  have hsubseq_zero : ∀ m_star : ℕ,
      ∑ i : I, c i * progMean k (Q * L) (Q * m_star + A + r i) = 0 := by
    intro m_star
    have hlim1 : Tendsto (fun M : ℕ =>
        (1 / (M : ℝ)) * ∑ t ∈ Finset.range M,
          ∑ i : I, c i * rho k (Q * (L * t + m_star) + A + r i))
        atTop (nhds (∑ i : I, c i * progMean k (Q * L) (Q * m_star + A + r i))) := by
      have hterm : ∀ i : I, Tendsto (fun M : ℕ =>
          c i * ((1 / (M : ℝ)) *
            ∑ t ∈ Finset.range M, rho k ((Q * L) * t + (Q * m_star + A + r i))))
          atTop (nhds (c i * progMean k (Q * L) (Q * m_star + A + r i))) := by
        intro i
        exact (tendsto_cesaro_rho k (Q * L) (Q * m_star + A + r i) hk
          (Nat.mul_pos hQ hL_prime.pos) (by have := hr_pos i; omega)).const_mul (c i)
      have hsum := tendsto_finsetSum Finset.univ (fun i _ => hterm i)
      refine hsum.congr ?_
      intro M
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.mul_sum]
      have harg : ∀ t : ℕ,
          (Q * L) * t + (Q * m_star + A + r i) = Q * (L * t + m_star) + A + r i := by
        intro t; ring
      simp_rw [harg]
      ring
    have hlim2 : Tendsto (fun M : ℕ =>
        (1 / (M : ℝ)) * ∑ t ∈ Finset.range M,
          ∑ i : I, c i * rho k (Q * (L * t + m_star) + A + r i))
        atTop (nhds 0) := by
      refine tendsto_cesaro_zero (htend.comp ?_)
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b, fun t ht => ?_⟩
      have hL1 : 1 ≤ L := hL_prime.one_le
      nlinarith
    exact tendsto_nhds_unique hlim1 hlim2
  let bad : Finset (ZMod L) :=
    Finset.univ.image (fun i : I => -((Q : ZMod L)⁻¹ * ((A + r i : ℕ) : ZMod L)))
  have hbad_lt : bad.card < Fintype.card (ZMod L) := by
    calc bad.card ≤ (Finset.univ : Finset I).card := Finset.card_image_le
      _ = Fintype.card I := Finset.card_univ
      _ < L := by omega
      _ = Fintype.card (ZMod L) := (ZMod.card L).symm
  have hbad_ne : bad ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ] at hbad_lt
    exact lt_irrefl _ hbad_lt
  obtain ⟨x₀, hx₀⟩ : ∃ x : ZMod L, x ∉ bad := by
    by_contra hall
    push Not at hall
    apply hbad_ne
    ext x
    simp [hall x]
  let m₀ : ℕ := x₀.val
  have hm₀_ndvd : ∀ i : I, ¬ L ∣ (Q * m₀ + A + r i) := by
    intro i hdvd
    apply hx₀
    rw [Finset.mem_image]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    have h0 : ((Q * m₀ + A + r i : ℕ) : ZMod L) = 0 :=
      (ZMod.natCast_eq_zero_iff _ L).mpr hdvd
    have h0' : (Q : ZMod L) * x₀ + ((A + r i : ℕ) : ZMod L) = 0 := by
      have hm₀_eq : (m₀ : ZMod L) = x₀ := ZMod.natCast_zmod_val x₀
      push_cast at h0 ⊢
      rw [hm₀_eq] at h0
      linear_combination h0
    have h0'' : x₀ + (Q : ZMod L)⁻¹ * ((A + r i : ℕ) : ZMod L) = 0 := by
      have h0_mul := congrArg (fun z : ZMod L => (Q : ZMod L)⁻¹ * z) h0'
      simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ hQ_ne, one_mul, mul_zero] at h0_mul
      exact h0_mul
    exact (eq_neg_of_add_eq_zero_left h0'').symm
  let x₁ : ZMod L := -((Q : ZMod L)⁻¹ * ((A + r i₀ : ℕ) : ZMod L))
  let m₁ : ℕ := x₁.val
  have hm₁_dvd : L ∣ (Q * m₁ + A + r i₀) := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hm₁_eq : (m₁ : ZMod L) = x₁ := ZMod.natCast_zmod_val x₁
    have hadd : x₁ + (Q : ZMod L)⁻¹ * ((A + r i₀ : ℕ) : ZMod L) = 0 := neg_add_cancel _
    have hmul0 := congrArg (fun z : ZMod L => (Q : ZMod L) * z) hadd
    simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hQ_ne, one_mul, mul_zero] at hmul0
    have hcast : ((Q * m₁ + A + r i₀ : ℕ) : ZMod L) =
        (Q : ZMod L) * x₁ + ((A + r i₀ : ℕ) : ZMod L) := by
      rw [add_assoc, Nat.cast_add, Nat.cast_mul, hm₁_eq]
    rw [hcast]
    exact hmul0
  have hm₁_ndvd : ∀ i : I, i ≠ i₀ → ¬ L ∣ (Q * m₁ + A + r i) := by
    intro i hi hdvd
    have h1 : ((Q * m₁ + A + r i : ℕ) : ZMod L) = 0 :=
      (ZMod.natCast_eq_zero_iff _ L).mpr hdvd
    have h2 : ((Q * m₁ + A + r i₀ : ℕ) : ZMod L) = 0 :=
      (ZMod.natCast_eq_zero_iff _ L).mpr hm₁_dvd
    have hri : (r i : ZMod L) = (r i₀ : ZMod L) := by
      push_cast at h1 h2
      linear_combination h1 - h2
    have hmod : r i ≡ r i₀ [MOD L] := (ZMod.natCast_eq_natCast_iff (r i) (r i₀) L).mp hri
    have hri_lt : r i < L := by
      have : r i ≤ ∑ j : I, r j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hri₀_lt : r i₀ < L := by
      have : r i₀ ≤ ∑ j : I, r j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
      omega
    have heq : r i = r i₀ := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hri_lt, Nat.mod_eq_of_lt hri₀_lt] at hmod
      exact hmod
    exact huniq i hi heq
  have hmod_mean : ∀ (m_star : ℕ) (i : I),
      progMean k Q (Q * m_star + A + r i) = progMean k Q (A + r i) := by
    intro m_star i
    refine progMean_mod k Q _ _ ?_
    rw [add_assoc]
    have h := Nat.ModEq.add_right (A + r i) (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right Q m_star))
    rwa [zero_add] at h
  have heq₀ : (1 - 1 / (L : ℝ) ^ (k + 1)) * ∑ i : I, c i * progMean k Q (A + r i) = 0 := by
    have h0 := hsubseq_zero m₀
    rw [Finset.mul_sum]
    rw [← h0]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [progMean_mul_prime_not_dvd k Q _ L hk hQ hL_prime hcop (hm₀_ndvd i), hmod_mean]
    ring
  have heq₁ : (1 - 1 / (L : ℝ) ^ (k + 1)) * (∑ i : I, c i * progMean k Q (A + r i)) +
      (1 / (L : ℝ) ^ k) * c i₀ * progMean k Q (A + r i₀) = 0 := by
    have h1 := hsubseq_zero m₁
    rw [← h1]
    have hrewrite : ∀ i : I,
        c i * progMean k (Q * L) (Q * m₁ + A + r i) =
          (1 - 1 / (L : ℝ) ^ (k + 1)) * (c i * progMean k Q (A + r i)) +
            if i = i₀ then (1 / (L : ℝ) ^ k) * c i₀ * progMean k Q (A + r i₀) else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        rw [if_pos rfl, progMean_mul_prime_dvd k Q _ L hk hQ hL_prime hcop hm₁_dvd, hmod_mean]
        ring
      · rw [if_neg hi,
          progMean_mul_prime_not_dvd k Q _ L hk hQ hL_prime hcop (hm₁_ndvd i hi), hmod_mean]
        ring
    simp_rw [hrewrite]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ i₀]
    simp
  have hprod : (1 / (L : ℝ) ^ k) * c i₀ * progMean k Q (A + r i₀) = 0 := by linarith
  have hLpow : (1 / (L : ℝ) ^ k) ≠ 0 := by
    have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL_prime.ne_zero
    positivity
  have hpm : progMean k Q (A + r i₀) ≠ 0 := by
    have := progMean_pos k Q (A + r i₀) hk hQ
    linarith
  exact mul_ne_zero (mul_ne_zero hLpow hc₀) hpm hprod

private lemma tendsto_const_div_sqrt_linear (C : ℝ) (Q A : ℕ) (hQ : 0 < Q) :
    Tendsto (fun m : ℕ => C / Real.sqrt ((Q * m + A : ℕ) : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun m : ℕ => ((Q * m + A : ℕ) : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop.2 fun b => ?_
    obtain ⟨M, hM⟩ := exists_nat_ge b
    refine Filter.eventually_atTop.2 ⟨M, fun m hm => ?_⟩
    have hle : M ≤ Q * m + A := by
      calc M ≤ m := hm
        _ = 1 * m := (one_mul m).symm
        _ ≤ Q * m := Nat.mul_le_mul_right m hQ
        _ ≤ Q * m + A := Nat.le_add_right _ _
    exact le_trans hM (by exact_mod_cast hle)
  have h2 : Tendsto (fun m : ℕ => Real.sqrt ((Q * m + A : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp h1
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h2).const_mul C

private lemma eventually_zero_of_int_tendsto_zero {W : ℕ → ℝ}
    (hint : ∀ᶠ m in atTop, ∃ z : ℤ, W m = z)
    (htend : Tendsto W atTop (nhds 0)) :
    ∀ᶠ m in atTop, W m = 0 := by
  have hlt : ∀ᶠ m in atTop, |W m| < 1 := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [htend.eventually hmem] with m hm
    exact abs_lt.2 hm
  filter_upwards [hint, hlt] with m ⟨z, hz⟩ h1
  rw [hz] at h1 ⊢
  have hzlt : |z| < 1 := by exact_mod_cast h1
  rw [abs_lt] at hzlt
  have hz0 : z = 0 := by omega
  simp [hz0]

private theorem erdos_252_irrational (k : ℕ) (hk : 1 ≤ k) :
    Irrational (∑' n : ℕ, (σ k n : ℝ) / (n ! : ℝ)) := by
  intro ⟨q, hq⟩
  obtain ⟨N_int, hN_int⟩ := tail_is_int_of_rat k q hq.symm
  obtain ⟨C_exp, hC_exp, N_exp, hN_exp⟩ := tail_expansion k hk
  obtain ⟨_, A, _, hA⟩ := exists_crt_progression k hk
  let Q : ℕ := ∏ e : GridIdx k, (gridP k e) ^ 2
  have hQ : 0 < Q := Finset.prod_pos fun e _ => pow_pos (gridP_pos k e) 2
  have hQ_dvd : ∀ e : GridIdx k, (gridP k e) ^ 2 ∣ Q := fun e =>
    Finset.dvd_prod_of_mem (fun e => (gridP k e) ^ 2) (Finset.mem_univ e)
  let N : ℕ → ℕ := fun m => Q * m + A
  let ne : GridIdx k → ℕ → ℕ := fun e m => (N m - gridT k e) / gridP k e
  let Pmax : ℕ := Finset.univ.sup (gridP k)
  let Tmax : ℕ := Finset.univ.sup (gridT k)
  let N_req : ℕ := max N_int (max N_exp 1)
  have hPmax_pos : 0 < Pmax := by
    have hle : gridP k (gridMax k) ≤ Pmax := Finset.le_sup (f := gridP k) (Finset.mem_univ _)
    exact lt_of_lt_of_le (gridP_pos k (gridMax k)) hle
  let M₀ : ℕ := 2 * Tmax + Pmax * N_req + Tmax + 1
  have hNm_ge : ∀ m ≥ M₀, ∀ e : GridIdx k,
      2 * gridT k e ≤ N m ∧ N_req ≤ ne e m := by
    intro m hm e
    have hTe : gridT k e ≤ Tmax := Finset.le_sup (f := gridT k) (Finset.mem_univ e)
    have hPe : gridP k e ≤ Pmax := Finset.le_sup (f := gridP k) (Finset.mem_univ e)
    have hNm_lb : m ≤ N m := by
      calc m = 1 * m := (one_mul m).symm
        _ ≤ Q * m := Nat.mul_le_mul_right m hQ
        _ ≤ Q * m + A := Nat.le_add_right _ _
    have h1 : 2 * gridT k e ≤ N m := by omega
    have h2 : gridP k e * N_req ≤ N m - gridT k e := by
      have hmul : gridP k e * N_req ≤ Pmax * N_req := Nat.mul_le_mul_right N_req hPe
      omega
    refine ⟨h1, ?_⟩
    exact (Nat.le_div_iff_mul_le (gridP_pos k e)).2 (by linarith)
  have hne_eq : ∀ m ≥ M₀, ∀ e : GridIdx k,
      gridP k e * ne e m = N m - gridT k e ∧ gridP k e ∣ ne e m := by
    intro m hm e
    have hTe_le : gridT k e ≤ N m := by have := (hNm_ge m hm e).1; omega
    have hmod_N : N m ≡ gridT k e [MOD (gridP k e) ^ 2] := by
      have h0 : Q * m ≡ 0 [MOD (gridP k e) ^ 2] :=
        Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_left (hQ_dvd e) m)
      have h1 : Q * m + A ≡ A [MOD (gridP k e) ^ 2] := by
        simpa using h0.add_right A
      exact h1.trans (hA e)
    have hdvd2 : (gridP k e) ^ 2 ∣ N m - gridT k e :=
      (Nat.modEq_iff_dvd' hTe_le).1 hmod_N.symm
    obtain ⟨u, hu⟩ := hdvd2
    have hne_val : ne e m = gridP k e * u := by
      dsimp only [ne]
      rw [hu, sq, mul_assoc]
      exact Nat.mul_div_cancel_left _ (gridP_pos k e)
    refine ⟨?_, ⟨u, hne_val⟩⟩
    rw [hne_val, hu, sq, mul_assoc]
  have hne_real : ∀ m ≥ M₀, ∀ e : GridIdx k,
      (ne e m : ℝ) = ((N m : ℝ) - (gridT k e : ℝ)) / (gridP k e : ℝ) := by
    intro m hm e
    have hTe_le : gridT k e ≤ N m := by have := (hNm_ge m hm e).1; omega
    have hPe_pos : (0 : ℝ) < (gridP k e : ℝ) := by exact_mod_cast gridP_pos k e
    have hmul : (gridP k e : ℝ) * (ne e m : ℝ) = (N m : ℝ) - (gridT k e : ℝ) := by
      have := congrArg (fun x : ℕ => (x : ℝ)) (hne_eq m hm e).1
      simpa [Nat.cast_sub hTe_le] using this
    rw [eq_div_iff (ne_of_gt hPe_pos), mul_comm]
    exact hmul
  have hrho_mul : ∀ m ≥ M₀, ∀ e : GridIdx k, ∀ h ∈ Finset.Icc 1 (k + 1),
      (σ k (gridP k e) : ℝ) * rho k (ne e m + h) =
        (gridP k e : ℝ) ^ k * rho k (N m + gridShift k e h) := by
    intro m hm e h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.1 hh).1
    have hh2 : h ≤ k + 1 := (Finset.mem_Icc.1 hh).2
    have hcop : Nat.Coprime (gridP k e) (ne e m + h) := by
      obtain ⟨u, hu⟩ := (hne_eq m hm e).2
      rw [hu, Nat.Coprime, Nat.gcd_mul_left_add_right]
      exact gridP_coprime_h k hk e h hh1 hh2
    have hprod_nat : gridP k e * (ne e m + h) = N m + gridShift k e h := by
      have hTe_le : gridT k e ≤ N m := by have := (hNm_ge m hm e).1; omega
      have hTh : gridT k e < h * gridP k e := by
        have hlt := gridT_lt_gridP k e
        have hmul : gridP k e ≤ h * gridP k e := by
          simpa using Nat.mul_le_mul_right (gridP k e) hh1
        omega
      have h1 := (hne_eq m hm e).1
      rw [mul_add, h1]
      have hcomm : gridP k e * h = h * gridP k e := mul_comm _ _
      dsimp only [gridShift]
      omega
    have hrm := rho_mul_coprime k (gridP k e) (ne e m + h) (gridP_pos k e) (by omega) hcop
    rw [hprod_nat] at hrm
    have hPe_ne : ((gridP k e : ℝ) ^ k) ≠ 0 := by
      have hpos : (0 : ℝ) < (gridP k e : ℝ) := by exact_mod_cast gridP_pos k e
      positivity
    have hrho_p : rho k (gridP k e) = (σ k (gridP k e) : ℝ) / (gridP k e : ℝ) ^ k := by
      simp [rho, (gridP_pos k e).ne']
    rw [hrm, hrho_p]
    field_simp [hPe_ne]
  let W : ℕ → ℝ := fun m =>
    ∑ e : GridIdx k, (gridW k e : ℝ) * (σ k (gridP k e) : ℝ) * tail k (ne e m)
  let S1 : ℕ → ℝ := fun m =>
    ∑ e : GridIdx k, ∑ h ∈ Finset.Icc 1 (k + 1),
      (gridW k e : ℝ) * (expCoeff k h (k + 1 - h) : ℝ) *
        ((gridP k e : ℝ) ^ (k + 1) / ((N m : ℝ) - (gridT k e : ℝ))) *
        rho k (N m + gridShift k e h)
  let R : ℕ → ℝ := fun m =>
    ∑ e : GridIdx k, ∑ h ∈ Finset.Icc 1 (k + 1),
      (gridW k e : ℝ) * (expCoeff k h (k + 1 - h) : ℝ) *
        (gridP k e : ℝ) ^ (k + 1) * rho k (N m + gridShift k e h)
  -- Step A: W m is an integer for m ≥ M₀
  have hW_int : ∀ᶠ m in atTop, ∃ z : ℤ, W m = z := by
    refine Filter.eventually_atTop.2 ⟨M₀, fun m hm => ?_⟩
    have hex : ∀ e : GridIdx k, ∃ z : ℤ, tail k (ne e m) = z := fun e =>
      hN_int (ne e m) (le_trans (le_max_left _ _) (hNm_ge m hm e).2)
    choose z hz using hex
    refine ⟨∑ e : GridIdx k, gridW k e * (σ k (gridP k e) : ℤ) * z e, ?_⟩
    simp only [W, hz, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  -- Step B: |W m - S1 m| ≤ C1 / (N m * √(N m)) for m ≥ M₀
  let C1 : ℝ :=
    ∑ e : GridIdx k, |(gridW k e : ℝ)| * (σ k (gridP k e) : ℝ) *
      (C_exp * ((2 * (gridP k e : ℝ)) * Real.sqrt (2 * (gridP k e : ℝ))))
  have hW_sub_S1 : ∀ m ≥ M₀, |W m - S1 m| ≤ C1 / ((N m : ℝ) * Real.sqrt (N m : ℝ)) := by
    intro m hm
    have hNm_pos : (0 : ℝ) < (N m : ℝ) := by
      have : 1 ≤ N m := by
        have hge := (hNm_ge m hm (gridMax k)).2
        have h1 := (hne_eq m hm (gridMax k)).1
        have hp := gridP_pos k (gridMax k)
        have hreq : 1 ≤ N_req := le_trans (le_max_right _ _) (le_max_right _ _)
        have hmul_pos : 1 ≤ gridP k (gridMax k) * ne (gridMax k) m :=
          Nat.mul_pos hp (lt_of_lt_of_le (by omega) hge)
        omega
      exact_mod_cast this
    -- Rewrite S1 m as the sum over e of the full expansion (since non-negative powers cancel!)
    have hS1_eq : S1 m = ∑ e : GridIdx k, (gridW k e : ℝ) * (σ k (gridP k e) : ℝ) *
        (∑ h ∈ Finset.Icc 1 (k + 1), rho k (ne e m + h) *
          ∑ r ∈ Finset.range (k + 2 - h),
            (expCoeff k h r : ℝ) * (ne e m : ℝ) ^ ((k : ℤ) - (h : ℤ) - (r : ℤ))) := by
      have hterm : ∀ e : GridIdx k, (gridW k e : ℝ) * (σ k (gridP k e) : ℝ) *
          (∑ h ∈ Finset.Icc 1 (k + 1), rho k (ne e m + h) *
            ∑ r ∈ Finset.range (k + 2 - h),
              (expCoeff k h r : ℝ) * (ne e m : ℝ) ^ ((k : ℤ) - (h : ℤ) - (r : ℤ))) =
          ∑ h ∈ Finset.Icc 1 (k + 1),
            ((∑ r ∈ Finset.range (k + 1 - h),
              (expCoeff k h r : ℝ) * ((gridW k e : ℝ) *
                ((gridP k e : ℝ) ^ (h + r) * ((N m : ℝ) - (gridT k e : ℝ)) ^ (k - h - r)) *
                rho k (N m + gridShift k e h))) +
            (gridW k e : ℝ) * (expCoeff k h (k + 1 - h) : ℝ) *
              ((gridP k e : ℝ) ^ (k + 1) / ((N m : ℝ) - (gridT k e : ℝ))) *
              rho k (N m + gridShift k e h)) := by
        intro e
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hh1 : 1 ≤ h := (Finset.mem_Icc.1 hh).1
        have hh2 : h ≤ k + 1 := (Finset.mem_Icc.1 hh).2
        have hne_pos : (0 : ℝ) < (ne e m : ℝ) := by
          have : 1 ≤ ne e m :=
            le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hNm_ge m hm e).2
          exact_mod_cast this
        have hPe_pos : (0 : ℝ) < (gridP k e : ℝ) := by exact_mod_cast gridP_pos k e
        have hNT_pos : (0 : ℝ) < (N m : ℝ) - (gridT k e : ℝ) := by
          have h1 : 2 * gridT k e ≤ N m := (hNm_ge m hm e).1
          have h1r : (2 : ℝ) * (gridT k e : ℝ) ≤ (N m : ℝ) := by exact_mod_cast h1
          linarith
        have hstep : (gridW k e : ℝ) * (σ k (gridP k e) : ℝ) *
            (rho k (ne e m + h) * ∑ r ∈ Finset.range (k + 2 - h),
              (expCoeff k h r : ℝ) * (ne e m : ℝ) ^ ((k : ℤ) - (h : ℤ) - (r : ℤ))) =
            (gridW k e : ℝ) * rho k (N m + gridShift k e h) *
              ∑ r ∈ Finset.range (k + 2 - h),
                (expCoeff k h r : ℝ) * ((gridP k e : ℝ) ^ k *
                  (ne e m : ℝ) ^ ((k : ℤ) - (h : ℤ) - (r : ℤ))) := by
          have hrm := hrho_mul m hm e h hh
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hcalc : (gridW k e : ℝ) * (σ k (gridP k e) : ℝ) * (rho k (ne e m + h) *
              ((expCoeff k h r : ℝ) * (ne e m : ℝ) ^ ((k : ℤ) - (h : ℤ) - (r : ℤ)))) =
            (gridW k e : ℝ) * ((σ k (gridP k e) : ℝ) * rho k (ne e m + h)) *
              ((expCoeff k h r : ℝ) *
                (ne e m : ℝ) ^ ((k : ℤ) - (h : ℤ) - (r : ℤ))) := by ring
          rw [hcalc, hrm]
          ring
        rw [hstep]
        have hsplit : k + 2 - h = (k + 1 - h) + 1 := by omega
        rw [hsplit, Finset.sum_range_succ, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun r hr => ?_
          have hr_lt : r < k + 1 - h := Finset.mem_range.1 hr
          have hexp : ((k : ℤ) - (h : ℤ) - (r : ℤ)) = ((k - h - r : ℕ) : ℤ) := by omega
          rw [hexp, zpow_natCast, hne_real m hm e, div_pow]
          have hpow : (gridP k e : ℝ) ^ k =
              (gridP k e : ℝ) ^ (h + r) * (gridP k e : ℝ) ^ (k - h - r) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hpow]
          have hPe_ne : (gridP k e : ℝ) ^ (k - h - r) ≠ 0 := pow_ne_zero _ (ne_of_gt hPe_pos)
          field_simp [hPe_ne]
        · have hexp : ((k : ℤ) - (h : ℤ) - ((k + 1 - h : ℕ) : ℤ)) = (-1 : ℤ) := by omega
          rw [hexp, zpow_neg_one, hne_real m hm e, inv_div]
          rw [pow_succ]
          field_simp [ne_of_gt hNT_pos]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hcancel : ∑ e : GridIdx k, ∑ h ∈ Finset.Icc 1 (k + 1),
          ∑ r ∈ Finset.range (k + 1 - h),
            (expCoeff k h r : ℝ) * ((gridW k e : ℝ) *
              ((gridP k e : ℝ) ^ (h + r) * ((N m : ℝ) - (gridT k e : ℝ)) ^ (k - h - r)) *
              rho k (N m + gridShift k e h)) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun h hh => ?_
        have hh1 : 1 ≤ h := (Finset.mem_Icc.1 hh).1
        have hh2 : h ≤ k + 1 := (Finset.mem_Icc.1 hh).2
        by_cases hhk : h ≤ k
        · rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr_le : r ≤ k - h := by have := Finset.mem_range.1 hr; omega
          rw [← Finset.mul_sum]
          have h0 := grid_cancel_nonneg k hk h hh1 hhk r hr_le (N m : ℝ)
            (fun s => rho k (N m + s))
          rw [h0, mul_zero]
        · have hheq : h = k + 1 := by omega
          subst hheq
          simp
      rw [hcancel, zero_add]
    rw [hS1_eq]
    dsimp only [W]
    rw [← Finset.sum_sub_distrib]
    calc |∑ e : GridIdx k, ((gridW k e : ℝ) * (σ k (gridP k e) : ℝ) * tail k (ne e m) -
            (gridW k e : ℝ) * (σ k (gridP k e) : ℝ) *
              (∑ h ∈ Finset.Icc 1 (k + 1), rho k (ne e m + h) *
                ∑ r ∈ Finset.range (k + 2 - h),
                  (expCoeff k h r : ℝ) * (ne e m : ℝ) ^ ((k : ℤ) - (h : ℤ) - (r : ℤ))))|
        ≤ ∑ e : GridIdx k, |(gridW k e : ℝ) * (σ k (gridP k e) : ℝ) *
            (tail k (ne e m) - ∑ h ∈ Finset.Icc 1 (k + 1), rho k (ne e m + h) *
              ∑ r ∈ Finset.range (k + 2 - h),
                (expCoeff k h r : ℝ) *
                  (ne e m : ℝ) ^ ((k : ℤ) - (h : ℤ) - (r : ℤ)))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun e _ => by ring_nf
      _ ≤ ∑ e : GridIdx k, |(gridW k e : ℝ)| * (σ k (gridP k e) : ℝ) *
            (C_exp * ((2 * (gridP k e : ℝ)) * Real.sqrt (2 * (gridP k e : ℝ)))) /
            ((N m : ℝ) * Real.sqrt (N m : ℝ)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          have hsig_nn : (0 : ℝ) ≤ (σ k (gridP k e) : ℝ) := Nat.cast_nonneg _
          rw [abs_mul, abs_mul, abs_of_nonneg hsig_nn]
          have hexp_e := hN_exp (ne e m)
            (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hNm_ge m hm e).2)
          have hPe_pos : (0 : ℝ) < (gridP k e : ℝ) := by exact_mod_cast gridP_pos k e
          have hne_lb : (N m : ℝ) / (2 * (gridP k e : ℝ)) ≤ (ne e m : ℝ) := by
            rw [hne_real m hm e]
            have h1 : (2 : ℝ) * (gridT k e : ℝ) ≤ (N m : ℝ) := by
              exact_mod_cast (hNm_ge m hm e).1
            rw [div_le_div_iff₀ (by positivity) hPe_pos]
            nlinarith
          have hne_pos : (0 : ℝ) < (ne e m : ℝ) :=
            lt_of_lt_of_le (by positivity) hne_lb
          have hsqrt_lb : Real.sqrt (N m : ℝ) / Real.sqrt (2 * (gridP k e : ℝ)) ≤
              Real.sqrt (ne e m : ℝ) := by
            rw [← Real.sqrt_div (le_of_lt hNm_pos)]
            exact Real.sqrt_le_sqrt hne_lb
          have hprod_lb : ((N m : ℝ) * Real.sqrt (N m : ℝ)) /
              ((2 * (gridP k e : ℝ)) * Real.sqrt (2 * (gridP k e : ℝ))) ≤
              (ne e m : ℝ) * Real.sqrt (ne e m : ℝ) := by
            have h1 := mul_le_mul hne_lb hsqrt_lb (by positivity) (le_of_lt hne_pos)
            simpa [div_mul_div_comm] using h1
          have hdiv_le : C_exp / ((ne e m : ℝ) * Real.sqrt (ne e m : ℝ)) ≤
              C_exp * ((2 * (gridP k e : ℝ)) * Real.sqrt (2 * (gridP k e : ℝ))) /
                ((N m : ℝ) * Real.sqrt (N m : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hdenom_pos :
                (0 : ℝ) < (2 * (gridP k e : ℝ)) * Real.sqrt (2 * (gridP k e : ℝ)) := by
              positivity
            have h3 := (div_le_iff₀ hdenom_pos).1 hprod_lb
            have h2 := mul_le_mul_of_nonneg_left h3 hC_exp
            linarith
          have hstep := mul_le_mul_of_nonneg_left (hexp_e.trans hdiv_le)
            (mul_nonneg (abs_nonneg (gridW k e : ℝ)) hsig_nn)
          exact hstep.trans_eq (mul_div_assoc _ _ _).symm
      _ = C1 / ((N m : ℝ) * Real.sqrt (N m : ℝ)) := by
          dsimp only [C1]
          rw [Finset.sum_div]
  -- Step C: Show S1 m → 0 and W m → 0, hence eventually W m = 0
  let Smax : ℕ := Finset.univ.sup (fun e : GridIdx k => gridShift k e (k + 1))
  have hshift_le : ∀ e : GridIdx k, ∀ h ∈ Finset.Icc 1 (k + 1),
      gridShift k e h ≤ Smax := by
    intro e h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.1 hh).1
    have hh2 : h ≤ k + 1 := (Finset.mem_Icc.1 hh).2
    have h1 : gridShift k e h ≤ gridShift k e (k + 1) := by
      dsimp only [gridShift]
      have := Nat.mul_le_mul_right (gridP k e) hh2
      omega
    exact le_trans h1 (Finset.le_sup (f := fun e => gridShift k e (k + 1)) (Finset.mem_univ e))
  let M₁ : ℕ := max M₀ (Smax + 1)
  have hrho_bound : ∀ m ≥ M₁, ∀ e : GridIdx k, ∀ h ∈ Finset.Icc 1 (k + 1),
      rho k (N m + gridShift k e h) ≤ 4 * Real.sqrt (N m : ℝ) := by
    intro m hm e h hh
    have h1 := rho_le_two_sqrt k (N m + gridShift k e h)
    have hNm_lb : Smax ≤ N m := by
      have hm1 : Smax + 1 ≤ m := le_trans (le_max_right _ _) hm
      have hQ1 : m ≤ N m := by
        calc m = 1 * m := (one_mul m).symm
          _ ≤ Q * m := Nat.mul_le_mul_right m hQ
          _ ≤ Q * m + A := Nat.le_add_right _ _
      omega
    have hadd : ((N m + gridShift k e h : ℕ) : ℝ) ≤ 4 * (N m : ℝ) := by
      have hs := hshift_le e h hh
      have hnat : N m + gridShift k e h ≤ 4 * N m := by omega
      exact_mod_cast hnat
    have hsq : Real.sqrt ((N m + gridShift k e h : ℕ) : ℝ) ≤ 2 * Real.sqrt (N m : ℝ) := by
      calc Real.sqrt ((N m + gridShift k e h : ℕ) : ℝ)
          ≤ Real.sqrt (4 * (N m : ℝ)) := Real.sqrt_le_sqrt hadd
        _ = Real.sqrt 4 * Real.sqrt (N m : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (N m : ℝ) := by
            have : Real.sqrt 4 = 2 := by norm_num
            rw [this]
    linarith
  let C2 : ℝ := ∑ e : GridIdx k, ∑ h ∈ Finset.Icc 1 (k + 1),
    |(gridW k e : ℝ)| * |(expCoeff k h (k + 1 - h) : ℝ)| * (gridP k e : ℝ) ^ (k + 1) * 8
  have hS1_bound : ∀ m ≥ M₁, |S1 m| ≤ C2 / Real.sqrt (N m : ℝ) := by
    intro m hm
    have hm0 : M₀ ≤ m := le_trans (le_max_left _ _) hm
    have hNm_pos : (0 : ℝ) < (N m : ℝ) := by
      have hm1 : 1 ≤ m := by have := le_trans (le_max_right _ _) hm; omega
      have : 1 ≤ N m := by
        calc 1 ≤ m := hm1
          _ = 1 * m := (one_mul m).symm
          _ ≤ Q * m := Nat.mul_le_mul_right m hQ
          _ ≤ Q * m + A := Nat.le_add_right _ _
      exact_mod_cast this
    dsimp only [S1]
    calc |∑ e : GridIdx k, ∑ h ∈ Finset.Icc 1 (k + 1),
            (gridW k e : ℝ) * (expCoeff k h (k + 1 - h) : ℝ) *
              ((gridP k e : ℝ) ^ (k + 1) / ((N m : ℝ) - (gridT k e : ℝ))) *
              rho k (N m + gridShift k e h)|
        ≤ ∑ e : GridIdx k, ∑ h ∈ Finset.Icc 1 (k + 1),
            |(gridW k e : ℝ) * (expCoeff k h (k + 1 - h) : ℝ) *
              ((gridP k e : ℝ) ^ (k + 1) / ((N m : ℝ) - (gridT k e : ℝ))) *
              rho k (N m + gridShift k e h)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun e _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : GridIdx k, ∑ h ∈ Finset.Icc 1 (k + 1),
            (|(gridW k e : ℝ)| * |(expCoeff k h (k + 1 - h) : ℝ)| *
              (gridP k e : ℝ) ^ (k + 1) * 8) / Real.sqrt (N m : ℝ) := by
          refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun h hh => ?_
          have hNT_lb : (N m : ℝ) / 2 ≤ (N m : ℝ) - (gridT k e : ℝ) := by
            have h1 : (2 : ℝ) * (gridT k e : ℝ) ≤ (N m : ℝ) := by
              exact_mod_cast (hNm_ge m hm0 e).1
            linarith
          have hNT_pos : (0 : ℝ) < (N m : ℝ) - (gridT k e : ℝ) :=
            lt_of_lt_of_le (by positivity) hNT_lb
          have hPe_nn : (0 : ℝ) ≤ (gridP k e : ℝ) ^ (k + 1) := by positivity
          have hrho_nn : (0 : ℝ) ≤ rho k (N m + gridShift k e h) := rho_nonneg _ _
          rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_nonneg hPe_nn,
            abs_of_pos hNT_pos, abs_of_nonneg hrho_nn]
          have hinv : 1 / ((N m : ℝ) - (gridT k e : ℝ)) ≤ 2 / (N m : ℝ) := by
            rw [div_le_div_iff₀ hNT_pos hNm_pos]
            linarith
          have hquot : rho k (N m + gridShift k e h) / ((N m : ℝ) - (gridT k e : ℝ)) ≤
              8 / Real.sqrt (N m : ℝ) := by
            have hrb := hrho_bound m hm e h hh
            have hsq_pos : (0 : ℝ) < Real.sqrt (N m : ℝ) := Real.sqrt_pos.2 hNm_pos
            have hsq_mul : Real.sqrt (N m : ℝ) * Real.sqrt (N m : ℝ) = (N m : ℝ) :=
              Real.mul_self_sqrt (le_of_lt hNm_pos)
            rw [div_le_div_iff₀ hNT_pos hsq_pos]
            nlinarith
          have hcoeff_nn : (0 : ℝ) ≤ |(gridW k e : ℝ)| *
              |(expCoeff k h (k + 1 - h) : ℝ)| * (gridP k e : ℝ) ^ (k + 1) := by positivity
          have hstep := mul_le_mul_of_nonneg_left hquot hcoeff_nn
          calc |(gridW k e : ℝ)| * |(expCoeff k h (k + 1 - h) : ℝ)| *
                ((gridP k e : ℝ) ^ (k + 1) / ((N m : ℝ) - (gridT k e : ℝ))) *
                rho k (N m + gridShift k e h)
              = (|(gridW k e : ℝ)| * |(expCoeff k h (k + 1 - h) : ℝ)| *
                  (gridP k e : ℝ) ^ (k + 1)) *
                (rho k (N m + gridShift k e h) / ((N m : ℝ) - (gridT k e : ℝ))) := by ring
            _ ≤ (|(gridW k e : ℝ)| * |(expCoeff k h (k + 1 - h) : ℝ)| *
                  (gridP k e : ℝ) ^ (k + 1)) * (8 / Real.sqrt (N m : ℝ)) := hstep
            _ = (|(gridW k e : ℝ)| * |(expCoeff k h (k + 1 - h) : ℝ)| *
                  (gridP k e : ℝ) ^ (k + 1) * 8) / Real.sqrt (N m : ℝ) := by ring
      _ = C2 / Real.sqrt (N m : ℝ) := by
          dsimp only [C2]
          simp_rw [Finset.sum_div]
  have hW_tendsto : Tendsto W atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun m => (C1 + C2) / Real.sqrt (N m : ℝ)) ?_ ?_
    · refine Filter.eventually_atTop.2 ⟨M₁, fun m hm => ?_⟩
      have hm0 : M₀ ≤ m := le_trans (le_max_left _ _) hm
      have hNm_ge1 : (1 : ℝ) ≤ (N m : ℝ) := by
        have hm1 : 1 ≤ m := by have := le_trans (le_max_right _ _) hm; omega
        have : 1 ≤ N m := by
          calc 1 ≤ m := hm1
            _ = 1 * m := (one_mul m).symm
            _ ≤ Q * m := Nat.mul_le_mul_right m hQ
            _ ≤ Q * m + A := Nat.le_add_right _ _
        exact_mod_cast this
      have hC1_nn : 0 ≤ C1 := Finset.sum_nonneg fun e _ => by
        have h1 : (0 : ℝ) ≤ (σ k (gridP k e) : ℝ) := Nat.cast_nonneg _
        positivity
      have h1 := hW_sub_S1 m hm0
      have h2 := hS1_bound m hm
      have hdiv : C1 / ((N m : ℝ) * Real.sqrt (N m : ℝ)) ≤ C1 / Real.sqrt (N m : ℝ) := by
        have hsq_pos : (0 : ℝ) < Real.sqrt (N m : ℝ) := Real.sqrt_pos.2 (by linarith)
        rw [div_le_div_iff₀ (by positivity) hsq_pos]
        have hmul : Real.sqrt (N m : ℝ) ≤ (N m : ℝ) * Real.sqrt (N m : ℝ) := by nlinarith
        exact mul_le_mul_of_nonneg_left hmul hC1_nn
      rw [Real.norm_eq_abs]
      have htri : |W m| ≤ |W m - S1 m| + |S1 m| := by
        simpa [sub_add_cancel] using abs_add_le (W m - S1 m) (S1 m)
      have hsum : (C1 + C2) / Real.sqrt (N m : ℝ) =
          C1 / Real.sqrt (N m : ℝ) + C2 / Real.sqrt (N m : ℝ) := add_div _ _ _
      linarith
    · exact tendsto_const_div_sqrt_linear (C1 + C2) Q A hQ
  have hW_zero : ∀ᶠ m in atTop, W m = 0 :=
    eventually_zero_of_int_tendsto_zero hW_int hW_tendsto
  -- Step D: Multiply by N m to get R m → 0
  let C3 : ℝ := ∑ e : GridIdx k, ∑ h ∈ Finset.Icc 1 (k + 1),
    |(gridW k e : ℝ)| * |(expCoeff k h (k + 1 - h) : ℝ)| *
      (gridP k e : ℝ) ^ (k + 1) * (gridT k e : ℝ) * 8
  have hR_tendsto : Tendsto R atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun m => (C1 + C3) / Real.sqrt (N m : ℝ)) ?_ ?_
    · filter_upwards [hW_zero, Filter.eventually_atTop.2 ⟨M₁, fun _ h => h⟩] with m hWm hm
      have hm0 : M₀ ≤ m := le_trans (le_max_left _ _) hm
      have hNm_pos : (0 : ℝ) < (N m : ℝ) := by
        have hm1 : 1 ≤ m := by have := le_trans (le_max_right _ _) hm; omega
        have : 1 ≤ N m := by
          calc 1 ≤ m := hm1
            _ = 1 * m := (one_mul m).symm
            _ ≤ Q * m := Nat.mul_le_mul_right m hQ
            _ ≤ Q * m + A := Nat.le_add_right _ _
        exact_mod_cast this
      have hNS1 : |(N m : ℝ) * S1 m| ≤ C1 / Real.sqrt (N m : ℝ) := by
        have h1 := hW_sub_S1 m hm0
        rw [hWm, zero_sub, abs_neg] at h1
        rw [abs_mul, abs_of_pos hNm_pos]
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hNm_pos)
        have hne : (N m : ℝ) ≠ 0 := ne_of_gt hNm_pos
        calc (N m : ℝ) * |S1 m|
            ≤ (N m : ℝ) * (C1 / ((N m : ℝ) * Real.sqrt (N m : ℝ))) := h2
          _ = C1 / Real.sqrt (N m : ℝ) := by field_simp [hne]
      have hR_sub : |R m - (N m : ℝ) * S1 m| ≤ C3 / Real.sqrt (N m : ℝ) := by
        have hdiff : R m - (N m : ℝ) * S1 m =
            ∑ e : GridIdx k, ∑ h ∈ Finset.Icc 1 (k + 1),
              -((gridW k e : ℝ) * (expCoeff k h (k + 1 - h) : ℝ) *
                (gridP k e : ℝ) ^ (k + 1) * (gridT k e : ℝ) *
                (rho k (N m + gridShift k e h) / ((N m : ℝ) - (gridT k e : ℝ)))) := by
          dsimp only [R, S1]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun h _ => ?_
          have hNT_pos : (0 : ℝ) < (N m : ℝ) - (gridT k e : ℝ) := by
            have h1 : (2 : ℝ) * (gridT k e : ℝ) ≤ (N m : ℝ) := by
              exact_mod_cast (hNm_ge m hm0 e).1
            linarith
          have hNT_ne : (N m : ℝ) - (gridT k e : ℝ) ≠ 0 := ne_of_gt hNT_pos
          field_simp [hNT_ne]
          ring
        rw [hdiff]
        calc |∑ e : GridIdx k, ∑ h ∈ Finset.Icc 1 (k + 1),
                -((gridW k e : ℝ) * (expCoeff k h (k + 1 - h) : ℝ) *
                  (gridP k e : ℝ) ^ (k + 1) * (gridT k e : ℝ) *
                  (rho k (N m + gridShift k e h) / ((N m : ℝ) - (gridT k e : ℝ))))|
            ≤ ∑ e : GridIdx k, ∑ h ∈ Finset.Icc 1 (k + 1),
                |((gridW k e : ℝ) * (expCoeff k h (k + 1 - h) : ℝ) *
                  (gridP k e : ℝ) ^ (k + 1) * (gridT k e : ℝ) *
                  (rho k (N m + gridShift k e h) / ((N m : ℝ) - (gridT k e : ℝ))))| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              refine Finset.sum_le_sum fun e _ => (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun h _ => abs_neg _
          _ ≤ ∑ e : GridIdx k, ∑ h ∈ Finset.Icc 1 (k + 1),
                (|(gridW k e : ℝ)| * |(expCoeff k h (k + 1 - h) : ℝ)| *
                  (gridP k e : ℝ) ^ (k + 1) * (gridT k e : ℝ) * 8) / Real.sqrt (N m : ℝ) := by
              refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun h hh => ?_
              have hNT_lb : (N m : ℝ) / 2 ≤ (N m : ℝ) - (gridT k e : ℝ) := by
                have h1 : (2 : ℝ) * (gridT k e : ℝ) ≤ (N m : ℝ) := by
                  exact_mod_cast (hNm_ge m hm0 e).1
                linarith
              have hNT_pos : (0 : ℝ) < (N m : ℝ) - (gridT k e : ℝ) :=
                lt_of_lt_of_le (by positivity) hNT_lb
              have hPe_nn : (0 : ℝ) ≤ (gridP k e : ℝ) ^ (k + 1) := by positivity
              have hTe_nn : (0 : ℝ) ≤ (gridT k e : ℝ) := Nat.cast_nonneg _
              have hrho_nn : (0 : ℝ) ≤ rho k (N m + gridShift k e h) := rho_nonneg _ _
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_nonneg hPe_nn,
                abs_of_nonneg hTe_nn, abs_of_nonneg hrho_nn, abs_of_pos hNT_pos]
              have hquot : rho k (N m + gridShift k e h) / ((N m : ℝ) - (gridT k e : ℝ)) ≤
                  8 / Real.sqrt (N m : ℝ) := by
                have hrb := hrho_bound m hm e h hh
                have hsq_pos : (0 : ℝ) < Real.sqrt (N m : ℝ) := Real.sqrt_pos.2 hNm_pos
                have hsq_mul : Real.sqrt (N m : ℝ) * Real.sqrt (N m : ℝ) = (N m : ℝ) :=
                  Real.mul_self_sqrt (le_of_lt hNm_pos)
                rw [div_le_div_iff₀ hNT_pos hsq_pos]
                nlinarith
              have hcoeff_nn : (0 : ℝ) ≤ |(gridW k e : ℝ)| *
                  |(expCoeff k h (k + 1 - h) : ℝ)| * (gridP k e : ℝ) ^ (k + 1) *
                  (gridT k e : ℝ) := by positivity
              have hstep := mul_le_mul_of_nonneg_left hquot hcoeff_nn
              simpa [mul_div_assoc] using hstep
          _ = C3 / Real.sqrt (N m : ℝ) := by
              dsimp only [C3]
              simp_rw [Finset.sum_div]
      rw [Real.norm_eq_abs]
      have htri : |R m| ≤ |R m - (N m : ℝ) * S1 m| + |(N m : ℝ) * S1 m| := by
        simpa [sub_add_cancel] using abs_add_le (R m - (N m : ℝ) * S1 m) ((N m : ℝ) * S1 m)
      have hsum : (C1 + C3) / Real.sqrt (N m : ℝ) =
          C1 / Real.sqrt (N m : ℝ) + C3 / Real.sqrt (N m : ℝ) := add_div _ _ _
      linarith
    · exact tendsto_const_div_sqrt_linear (C1 + C3) Q A hQ
  -- Step E: Apply progression_mean_contradiction on I = GridIdx k × Fin (k + 1)
  let rIdx : GridIdx k × Fin (k + 1) → ℕ := fun i => gridShift k i.1 ((i.2 : ℕ) + 1)
  let cIdx : GridIdx k × Fin (k + 1) → ℝ := fun i =>
    (gridW k i.1 : ℝ) * (expCoeff k ((i.2 : ℕ) + 1) (k - (i.2 : ℕ)) : ℝ) *
      (gridP k i.1 : ℝ) ^ (k + 1)
  let i₀ : GridIdx k × Fin (k + 1) := (gridMax k, ⟨k, Nat.lt_succ_self k⟩)
  have hR_eq : ∀ m : ℕ,
      R m = ∑ i : GridIdx k × Fin (k + 1), cIdx i * rho k (Q * m + A + rIdx i) := by
    intro m
    dsimp only [R, N, cIdx, rIdx]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hIcc : Finset.Icc 1 (k + 1) = Finset.Ico 1 (k + 2) := rfl
    rw [hIcc, ← Finset.sum_Ico_add' (f := fun h => (gridW k e : ℝ) *
      (expCoeff k h (k + 1 - h) : ℝ) * (gridP k e : ℝ) ^ (k + 1) *
      rho k (Q * m + A + gridShift k e h)) 0 (k + 1) 1]
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : k + 1 - ((j : ℕ) + 1) = k - (j : ℕ) := by omega
    simp [add_comm, hsub]
  have hc₀ : cIdx i₀ ≠ 0 := by
    dsimp only [cIdx, i₀]
    have hw : (gridW k (gridMax k) : ℝ) ≠ 0 := by exact_mod_cast gridW_max_ne_zero k
    have he : (expCoeff k (k + 1) (k - k) : ℝ) ≠ 0 := by
      simp [expCoeff_top k]
    have hp : (gridP k (gridMax k) : ℝ) ^ (k + 1) ≠ 0 := by
      have : (0 : ℝ) < (gridP k (gridMax k) : ℝ) := by exact_mod_cast gridP_pos k (gridMax k)
      positivity
    exact mul_ne_zero (mul_ne_zero hw he) hp
  have huniq : ∀ i : GridIdx k × Fin (k + 1), i ≠ i₀ → rIdx i ≠ rIdx i₀ := by
    intro i hi
    have hne : (i.1, (i.2 : ℕ) + 1) ≠ (gridMax k, k + 1) := by
      intro heq
      apply hi
      have h1 : i.1 = gridMax k := congrArg Prod.fst heq
      have h2 : (i.2 : ℕ) + 1 = k + 1 := congrArg Prod.snd heq
      exact Prod.ext h1 (Fin.ext (by dsimp only [i₀]; omega))
    have hlt := gridShift_lt_max k hk i.1 ((i.2 : ℕ) + 1) (by omega) (by omega) hne
    exact ne_of_lt hlt
  have htend' : Tendsto (fun m : ℕ =>
      ∑ i : GridIdx k × Fin (k + 1), cIdx i * rho k (Q * m + A + rIdx i)) atTop (nhds 0) := by
    have hfun : (fun m : ℕ =>
        ∑ i : GridIdx k × Fin (k + 1), cIdx i * rho k (Q * m + A + rIdx i)) = R :=
      funext fun m => (hR_eq m).symm
    rw [hfun]
    exact hR_tendsto
  exact progression_mean_contradiction k hk Q A hQ rIdx
    (fun i => gridShift_pos k i.1 ((i.2 : ℕ) + 1) (by omega)) cIdx i₀ hc₀ huniq htend'

end Erdos252Helpers

@[expose] public section

namespace Erdos252

theorem erdos_252_proof :
    ∀ k ≥ 1, Irrational (erdos_252_sum k) :=
  fun k hk => erdos_252_irrational k hk

theorem erdos_252_k_ge_five_proof :
    ∀ k ≥ 5, Irrational (erdos_252_sum k) :=
  fun k hk => erdos_252_proof k (by omega)

end Erdos252
