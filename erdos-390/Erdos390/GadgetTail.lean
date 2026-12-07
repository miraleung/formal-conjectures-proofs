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
public import Erdos390.Absorber

/-!
# Stage 5 `{2, 3, M}`-Gadgets and Odd-Tail Zero-Remainder Absorber

This file implements the Stage 5 gadgets and exact zero-remainder absorbers on top of
`Erdos390Absorber`:

1. **Lemma 5.1 (`gadget3M`):** For any odd `M ≥ 1` with `4 * 3 ^ 7 * M ≤ n`, a binary switch
   gadget in `(n, 2n]` whose elements are all divisible by `4`, have odd parts of the form
   `3 ^ β * M` (`β ≤ 7`), and satisfy `∏ state1 = 2 * ∏ state0` with identical `v_3` and `M^2`.
2. **Lemma 5.2a (`odd_tail_pack`):** Exact packing of small-multiplicity odd primes `q ∈ [5, Y]`
   (`c q ≤ 10`) into distinct multiples of `4` in `(n, 2n]` with `v_3` and `v_2` bounds.
3. **Lemma 5.2b (`exact_two_three_absorb`):** Exact absorption of target exponents `(e2, e3)` using
   disjoint prime pools `R` (two copies each via `gadget3M`) and `R3` (one copy each via
   `lift2 n (3 ^ β * r')` with `β ≤ 7`), producing `T_gad ⊆ (n, 2n]` with exact product
   `2 ^ e2 * 3 ^ e3 * (∏ r ∈ R, r ^ 2) * (∏ r ∈ R3, r)`.
-/

@[expose] public section

open Finset Erdos390Absorber

namespace Erdos390GadgetTail

/-! ### Helper arithmetic lemmas for powers of `2` and `3` -/

/-- Multiplying by `3` decreases `lift2_exp n` by either `1` or `2`. -/
lemma lift2_exp_three_mul_step {n u : ℕ} (hu : 0 < u) (h3u : 3 * u ≤ 2 * n) :
    lift2_exp n (3 * u) + 1 = lift2_exp n u ∨ lift2_exp n (3 * u) + 2 = lift2_exp n u := by
  set a := lift2_exp n u with ha_def
  have hbu : n < 2 ^ a * u ∧ 2 ^ a * u ≤ 2 * n := lift2_bounds hu (by omega)
  by_cases hle : 3 * (2 ^ a * u) ≤ 4 * n
  · left
    have ha1 : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, pow_zero, one_mul] at hbu
      omega
    have hpow1 : 2 ^ a = 2 * 2 ^ (a - 1) := by
      have : a = 1 + (a - 1) := by omega
      conv_lhs => rw [this, pow_add]
      norm_num
    have heq : lift2_exp n (3 * u) = a - 1 := by
      apply lift2_exp_unique (by omega)
      · have hmul : 2 * (2 ^ (a - 1) * (3 * u)) = 3 * (2 ^ a * u) := by rw [hpow1]; ring
        omega
      · have hmul : 2 * (2 ^ (a - 1) * (3 * u)) = 3 * (2 ^ a * u) := by rw [hpow1]; ring
        omega
    omega
  · right
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have : a = 0 ∨ a = 1 := by omega
      rcases this with ha | ha
      · rw [ha] at hbu; simp at hbu; omega
      · rw [ha] at hle; simp at hle; omega
    have hpow2 : 2 ^ a = 4 * 2 ^ (a - 2) := by
      have : a = 2 + (a - 2) := by omega
      conv_lhs => rw [this, pow_add]
      norm_num
    have heq : lift2_exp n (3 * u) = a - 2 := by
      apply lift2_exp_unique (by omega)
      · have hmul : 4 * (2 ^ (a - 2) * (3 * u)) = 3 * (2 ^ a * u) := by rw [hpow2]; ring
        omega
      · have hmul : 4 * (2 ^ (a - 2) * (3 * u)) = 3 * (2 ^ a * u) := by rw [hpow2]; ring
        omega
    omega

/-- Multiplying by `27 = 3 ^ 3` decreases `lift2_exp n` by either `4` or `5`. -/
lemma lift2_exp_27_mul {n u : ℕ} (hu : 0 < u) (h27u : 27 * u ≤ 2 * n) :
    lift2_exp n u = lift2_exp n (27 * u) + 4 ∨ lift2_exp n u = lift2_exp n (27 * u) + 5 := by
  set a := lift2_exp n u with ha_def
  set b := lift2_exp n (27 * u) with hb_def
  have hbu : n < 2 ^ a * u ∧ 2 ^ a * u ≤ 2 * n := lift2_bounds hu (by omega)
  have hb27 : n < 2 ^ b * (27 * u) ∧ 2 ^ b * (27 * u) ≤ 2 * n := lift2_bounds (by omega) h27u
  have hlo : b + 4 ≤ a := by
    have h1 : 2 ^ b * (27 * u) < 2 ^ (a + 1) * u := by
      rw [pow_succ', mul_assoc]; omega
    have h2 : 2 ^ (b + 4) * u < 2 ^ (a + 1) * u := by
      have : 2 ^ (b + 4) * u = 16 * (2 ^ b * u) := by rw [pow_add]; ring
      nlinarith
    have h3 : 2 ^ (b + 4) < 2 ^ (a + 1) := Nat.lt_of_mul_lt_mul_right h2
    have h4 : b + 4 < a + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3
    omega
  have hhi : a ≤ b + 5 := by
    have h1 : 2 ^ a * u < 2 * (2 ^ b * (27 * u)) := by omega
    have h2 : 2 ^ a * u < 2 ^ (b + 6) * u := by
      have : 2 ^ (b + 6) * u = 64 * (2 ^ b * u) := by rw [pow_add]; ring
      nlinarith
    have h3 : 2 ^ a < 2 ^ (b + 6) := Nat.lt_of_mul_lt_mul_right h2
    have h4 : a < b + 6 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3
    omega
  omega

/-- If `4 * u ≤ 2 * n` and `u > 0`, then `lift2_exp n u ≥ 2` and `4 ∣ lift2 n u`. -/
lemma two_le_lift2_exp {n u : ℕ} (hu : 0 < u) (h4u : 4 * u ≤ 2 * n) :
    2 ≤ lift2_exp n u := by
  unfold lift2_exp
  exact Nat.le_log_of_pow_le (by decide) ((Nat.le_div_iff_mul_le hu).mpr (by omega))

lemma four_dvd_lift2 {n u : ℕ} (hu : 0 < u) (h4u : 4 * u ≤ 2 * n) :
    4 ∣ lift2 n u := by
  have h2 : 2 ≤ lift2_exp n u := two_le_lift2_exp hu h4u
  have hpow : 2 ^ 2 ∣ 2 ^ lift2_exp n u := Nat.pow_dvd_pow 2 h2
  exact dvd_mul_of_dvd_left (by simpa using hpow) u

/-- Monotonicity of `lift2_exp n` in its second argument. -/
lemma lift2_exp_antitone {n u v : ℕ} (hu : 0 < u) (huv : u ≤ v) :
    lift2_exp n v ≤ lift2_exp n u :=
  Nat.log_mono_right (Nat.div_le_div_left huv hu)

/-- `lift2_exp n u ≤ Nat.log 2 (2 * n)` for any `u`. -/
lemma lift2_exp_le_log {n u : ℕ} :
    lift2_exp n u ≤ Nat.log 2 (2 * n) := by
  unfold lift2_exp
  exact Nat.log_mono_right (Nat.div_le_self (2 * n) u)

/-- Uniqueness of `(β, M)` in `3 ^ β * M` when `M` is coprime to `3`. -/
lemma three_pow_mul_inj_of_coprime {a₁ a₂ M₁ M₂ : ℕ}
    (h1 : Nat.Coprime M₁ 3) (h2 : Nat.Coprime M₂ 3)
    (heq : 3 ^ a₁ * M₁ = 3 ^ a₂ * M₂) : a₁ = a₂ ∧ M₁ = M₂ := by
  have hM1_ne : M₁ ≠ 0 := by
    rintro rfl
    simp at h1
  have hM2_ne : M₂ ≠ 0 := by
    rintro rfl
    simp at h2
  have hnd1 : ¬ 3 ∣ M₁ := by
    intro hd
    have hgcd := Nat.dvd_gcd hd (dvd_refl 3)
    rw [h1.gcd_eq_one] at hgcd
    omega
  have hnd2 : ¬ 3 ∣ M₂ := by
    intro hd
    have hgcd := Nat.dvd_gcd hd (dvd_refl 3)
    rw [h2.gcd_eq_one] at hgcd
    omega
  have hf := congr_arg (fun m ↦ m.factorization 3) heq
  rw [Nat.factorization_mul (by positivity) hM1_ne, Nat.factorization_mul (by positivity) hM2_ne,
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnd1, Nat.factorization_eq_zero_of_not_dvd hnd2,
    add_zero, add_zero] at hf
  subst hf
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) heq⟩

/-- Prime factors `≥ 5` of `2 ^ a * 3 ^ β * r` (for prime `r ≥ 5`) equal `r`. -/
lemma prime_ge_five_dvd_two_three_prime {a β r p : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r)
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ∣ 2 ^ a * 3 ^ β * r ↔ p = r := by
  have _ := hr5
  constructor
  · intro hd
    rcases hp.dvd_mul.mp hd with h23 | hpr
    · rcases hp.dvd_mul.mp h23 with h2 | h3
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
        omega
    · exact (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
  · rintro rfl
    exact dvd_mul_left p (2 ^ a * 3 ^ β)

/-- Prime `r ≥ 5` is odd and coprime to `3`. -/
lemma odd_of_prime_ge_five {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) : Odd r :=
  hr.odd_of_ne_two (by omega)

lemma coprime_three_of_prime_ge_five {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) : Nat.Coprime r 3 :=
  (Nat.coprime_primes hr Nat.prime_three).mpr (by omega)

/-- Any two sets whose odd parts have the form `3 ^ β * p` with `p` from disjoint sets of primes
`≥ 5` are disjoint. -/
lemma disjoint_of_oddPart_prime_disjoint {T₁ T₂ P₁ P₂ : Finset ℕ}
    (hP₁ : ∀ p ∈ P₁, p.Prime ∧ 5 ≤ p) (hP₂ : ∀ q ∈ P₂, q.Prime ∧ 5 ≤ q)
    (hdisj : Disjoint P₁ P₂)
    (hT₁ : ∀ b ∈ T₁, ∃ p ∈ P₁, ∃ β, oddPart b = 3 ^ β * p)
    (hT₂ : ∀ b ∈ T₂, ∃ q ∈ P₂, ∃ γ, oddPart b = 3 ^ γ * q) :
    Disjoint T₁ T₂ := by
  rw [Finset.disjoint_left]
  intro b hb₁ hb₂
  obtain ⟨p, hpP, β, hβ⟩ := hT₁ b hb₁
  obtain ⟨q, hqP, γ, hγ⟩ := hT₂ b hb₂
  have h1 := hP₁ p hpP
  have h2 := hP₂ q hqP
  have heq : 3 ^ β * p = 3 ^ γ * q := hβ.symm.trans hγ
  have hpq : p = q :=
    (three_pow_mul_inj_of_coprime (coprime_three_of_prime_ge_five h1.1 h1.2)
      (coprime_three_of_prime_ge_five h2.1 h2.2) heq).2
  subst hpq
  exact Finset.disjoint_left.mp hdisj hpP hqP

/-! ### Section 1: Lemma 5.1 — Exact `{2, 3, M}`-Gadget (`gadget3M`) -/

/-- Shorthand for `lift2_exp n (3 ^ β * M)`. -/
def alpha3 (n M β : ℕ) : ℕ := lift2_exp n (3 ^ β * M)

/-- Step drop between `alpha3 n M β` and `alpha3 n M (β + 1)` is `1` or `2`. -/
lemma alpha3_step {n M β : ℕ} (hM : 0 < M) (hbound : 3 ^ (β + 1) * M ≤ 2 * n) :
    alpha3 n M (β + 1) + 1 = alpha3 n M β ∨ alpha3 n M (β + 1) + 2 = alpha3 n M β := by
  unfold alpha3
  have heq : 3 ^ (β + 1) * M = 3 * (3 ^ β * M) := by rw [pow_succ']; ring
  rw [heq]
  exact lift2_exp_three_mul_step (by positivity) (by rw [← heq]; exact hbound)

/-- Three-step drop `alpha3 n M k - alpha3 n M (k + 3)` is `4` or `5`. -/
lemma alpha3_three_step {n M k : ℕ} (hM : 0 < M) (hbound : 3 ^ (k + 3) * M ≤ 2 * n) :
    alpha3 n M k = alpha3 n M (k + 3) + 4 ∨ alpha3 n M k = alpha3 n M (k + 3) + 5 := by
  unfold alpha3
  have heq : 3 ^ (k + 3) * M = 27 * (3 ^ k * M) := by rw [pow_add]; ring
  rw [heq]
  exact lift2_exp_27_mul (by positivity) (by rw [← heq]; exact hbound)

/-- Explicit witness `β₁ ∈ {0, 1, 2}` where `alpha3 n M (β₁ + 1) + 1 = alpha3 n M β₁`. -/
def gadget3M_beta1 (n M : ℕ) : ℕ :=
  if alpha3 n M 1 + 1 = alpha3 n M 0 then 0
  else if alpha3 n M 2 + 1 = alpha3 n M 1 then 1
  else 2

/-- Explicit witness `β₂ ∈ {4, 5, 6}` where `alpha3 n M (β₂ + 1) + 2 = alpha3 n M β₂`. -/
def gadget3M_beta2 (n M : ℕ) : ℕ :=
  if alpha3 n M 5 + 2 = alpha3 n M 4 then 4
  else if alpha3 n M 6 + 2 = alpha3 n M 5 then 5
  else 6

lemma gadget3M_beta1_le (n M : ℕ) : gadget3M_beta1 n M ≤ 2 := by
  unfold gadget3M_beta1
  split_ifs <;> omega

lemma gadget3M_beta2_bounds (n M : ℕ) :
    4 ≤ gadget3M_beta2 n M ∧ gadget3M_beta2 n M ≤ 6 := by
  unfold gadget3M_beta2
  split_ifs <;> omega

lemma gadget3M_beta1_spec {n M : ℕ} (hM : 0 < M) (hbound : 3 ^ 3 * M ≤ 2 * n) :
    alpha3 n M (gadget3M_beta1 n M + 1) + 1 = alpha3 n M (gadget3M_beta1 n M) := by
  have h01 := alpha3_step (n := n) (M := M) (β := 0) hM (by norm_num at hbound ⊢; linarith)
  have h12 := alpha3_step (n := n) (M := M) (β := 1) hM (by norm_num at hbound ⊢; linarith)
  have h23 := alpha3_step (n := n) (M := M) (β := 2) hM (by norm_num at hbound ⊢; linarith)
  have h03 := alpha3_three_step (n := n) (M := M) (k := 0) hM hbound
  norm_num at h01 h12 h23 h03
  unfold gadget3M_beta1
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · norm_num at *; omega

lemma gadget3M_beta2_spec {n M : ℕ} (hM : 0 < M) (hbound : 3 ^ 7 * M ≤ 2 * n) :
    alpha3 n M (gadget3M_beta2 n M + 1) + 2 = alpha3 n M (gadget3M_beta2 n M) := by
  have h45 := alpha3_step (n := n) (M := M) (β := 4) hM (by norm_num at hbound ⊢; linarith)
  have h56 := alpha3_step (n := n) (M := M) (β := 5) hM (by norm_num at hbound ⊢; linarith)
  have h67 := alpha3_step (n := n) (M := M) (β := 6) hM (by norm_num at hbound ⊢; linarith)
  have h47 := alpha3_three_step (n := n) (M := M) (k := 4) hM hbound
  norm_num at h45 h56 h67 h47
  unfold gadget3M_beta2
  split_ifs with h4 h5
  · exact h4
  · exact h5
  · norm_num at *; omega

/-- Base `2`-exponent of `gadget3M` in State 0. -/
def gadget3M_a0 (n M : ℕ) : ℕ :=
  alpha3 n M (gadget3M_beta1 n M) + alpha3 n M (gadget3M_beta2 n M + 1)

/-- Shared `3`-exponent of `gadget3M` in both State 0 and State 1. -/
def gadget3M_b0 (n M : ℕ) : ℕ :=
  gadget3M_beta1 n M + gadget3M_beta2 n M + 1

lemma gadget3M_b0_bounds (n M : ℕ) : 5 ≤ gadget3M_b0 n M ∧ gadget3M_b0 n M ≤ 9 := by
  have h1 := gadget3M_beta1_le n M
  have h2 := gadget3M_beta2_bounds n M
  unfold gadget3M_b0
  omega

/-- State 0 of the `{2, 3, M}`-gadget: `{lift2 n (3^β₁ * M), lift2 n (3^(β₂ + 1) * M)}`. -/
def gadget3M_state0 (n M : ℕ) : Finset ℕ :=
  {lift2 n (3 ^ gadget3M_beta1 n M * M), lift2 n (3 ^ (gadget3M_beta2 n M + 1) * M)}

/-- State 1 of the `{2, 3, M}`-gadget: `{lift2 n (3^(β₁ + 1) * M), lift2 n (3^β₂ * M)}`. -/
def gadget3M_state1 (n M : ℕ) : Finset ℕ :=
  {lift2 n (3 ^ (gadget3M_beta1 n M + 1) * M), lift2 n (3 ^ gadget3M_beta2 n M * M)}

/-- Odd parts used by the `{2, 3, M}`-gadget. -/
def gadget3M_oddParts (n M : ℕ) : Finset ℕ :=
  {3 ^ gadget3M_beta1 n M * M, 3 ^ (gadget3M_beta1 n M + 1) * M,
    3 ^ gadget3M_beta2 n M * M, 3 ^ (gadget3M_beta2 n M + 1) * M}

/-- **Lemma 5.1:** Exact `{2, 3, M}` binary switch gadget for any odd `M ≥ 1` with
`4 * 3 ^ 7 * M ≤ n`. -/
def gadget3M (n M : ℕ) (hM_odd : Odd M) (hM : 4 * 3 ^ 7 * M ≤ n) : BinarySwitchGadget n where
  state0 := gadget3M_state0 n M
  state1 := gadget3M_state1 n M
  oddParts := gadget3M_oddParts n M
  state0_subset := by
    intro b hb
    have hM_pos : 0 < M := Odd.pos hM_odd
    have hn : 1 ≤ n := by nlinarith
    have h1 := gadget3M_beta1_le n M
    have h2 := gadget3M_beta2_bounds n M
    simp only [gadget3M_state0, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · refine lift2_mem_Ioc hn (Odd.mul (Odd.pow (by decide)) hM_odd) ?_
      have hpow : 3 ^ gadget3M_beta1 n M ≤ 3 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    · refine lift2_mem_Ioc hn (Odd.mul (Odd.pow (by decide)) hM_odd) ?_
      have hpow : 3 ^ (gadget3M_beta2 n M + 1) ≤ 3 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
  state1_subset := by
    intro b hb
    have hM_pos : 0 < M := Odd.pos hM_odd
    have hn : 1 ≤ n := by nlinarith
    have h1 := gadget3M_beta1_le n M
    have h2 := gadget3M_beta2_bounds n M
    simp only [gadget3M_state1, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · refine lift2_mem_Ioc hn (Odd.mul (Odd.pow (by decide)) hM_odd) ?_
      have hpow : 3 ^ (gadget3M_beta1 n M + 1) ≤ 3 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    · refine lift2_mem_Ioc hn (Odd.mul (Odd.pow (by decide)) hM_odd) ?_
      have hpow : 3 ^ gadget3M_beta2 n M ≤ 3 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
  oddParts_odd := by
    intro u hu
    simp only [gadget3M_oddParts, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> exact Odd.mul (Odd.pow (by decide)) hM_odd
  state0_oddPart := by
    intro b hb
    simp only [gadget3M_state0, mem_insert, mem_singleton] at hb
    simp only [gadget3M_oddParts, mem_insert, mem_singleton]
    rcases hb with rfl | rfl
    · left; exact oddPart_lift2 n (Odd.mul (Odd.pow (by decide)) hM_odd)
    · right; right; right; exact oddPart_lift2 n (Odd.mul (Odd.pow (by decide)) hM_odd)
  state1_oddPart := by
    intro b hb
    simp only [gadget3M_state1, mem_insert, mem_singleton] at hb
    simp only [gadget3M_oddParts, mem_insert, mem_singleton]
    rcases hb with rfl | rfl
    · right; left; exact oddPart_lift2 n (Odd.mul (Odd.pow (by decide)) hM_odd)
    · right; right; left; exact oddPart_lift2 n (Odd.mul (Odd.pow (by decide)) hM_odd)
  prod_ratio := by
    have hM_pos : 0 < M := Odd.pos hM_odd
    have h1 := gadget3M_beta1_le n M
    have h2 := gadget3M_beta2_bounds n M
    have hspec1 := gadget3M_beta1_spec (n := n) hM_pos (by norm_num at hM ⊢; linarith)
    have hspec2 := gadget3M_beta2_spec (n := n) hM_pos (by norm_num at hM ⊢; linarith)
    have hne0 : lift2 n (3 ^ gadget3M_beta1 n M * M) ≠
        lift2 n (3 ^ (gadget3M_beta2 n M + 1) * M) := by
      intro heq
      have hu := lift2_injOn (Odd.mul (Odd.pow (by decide)) hM_odd)
        (Odd.mul (Odd.pow (by decide)) hM_odd) heq
      have hpow : 3 ^ gadget3M_beta1 n M = 3 ^ (gadget3M_beta2 n M + 1) :=
        Nat.eq_of_mul_eq_mul_right hM_pos hu
      have hlt : 3 ^ gadget3M_beta1 n M < 3 ^ (gadget3M_beta2 n M + 1) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    have hne1 : lift2 n (3 ^ (gadget3M_beta1 n M + 1) * M) ≠
        lift2 n (3 ^ gadget3M_beta2 n M * M) := by
      intro heq
      have hu := lift2_injOn (Odd.mul (Odd.pow (by decide)) hM_odd)
        (Odd.mul (Odd.pow (by decide)) hM_odd) heq
      have hpow : 3 ^ (gadget3M_beta1 n M + 1) = 3 ^ gadget3M_beta2 n M :=
        Nat.eq_of_mul_eq_mul_right hM_pos hu
      have hlt : 3 ^ (gadget3M_beta1 n M + 1) < 3 ^ gadget3M_beta2 n M :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    rw [gadget3M_state0, gadget3M_state1, prod_pair hne0, prod_pair hne1]
    unfold lift2
    change (2 ^ alpha3 n M (gadget3M_beta1 n M + 1) * (3 ^ (gadget3M_beta1 n M + 1) * M)) *
        (2 ^ alpha3 n M (gadget3M_beta2 n M) * (3 ^ gadget3M_beta2 n M * M)) =
      2 * ((2 ^ alpha3 n M (gadget3M_beta1 n M) * (3 ^ gadget3M_beta1 n M * M)) *
        (2 ^ alpha3 n M (gadget3M_beta2 n M + 1) * (3 ^ (gadget3M_beta2 n M + 1) * M)))
    have hpow2 : 2 ^ alpha3 n M (gadget3M_beta1 n M + 1) * 2 ^ alpha3 n M (gadget3M_beta2 n M) =
        2 * (2 ^ alpha3 n M (gadget3M_beta1 n M) * 2 ^ alpha3 n M (gadget3M_beta2 n M + 1)) := by
      rw [← pow_add, ← pow_add, ← pow_succ']
      congr 1
      omega
    have hpow3 : 3 ^ (gadget3M_beta1 n M + 1) * 3 ^ gadget3M_beta2 n M =
        3 ^ gadget3M_beta1 n M * 3 ^ (gadget3M_beta2 n M + 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    calc
      (2 ^ alpha3 n M (gadget3M_beta1 n M + 1) * (3 ^ (gadget3M_beta1 n M + 1) * M)) *
          (2 ^ alpha3 n M (gadget3M_beta2 n M) * (3 ^ gadget3M_beta2 n M * M))
        = (2 ^ alpha3 n M (gadget3M_beta1 n M + 1) * 2 ^ alpha3 n M (gadget3M_beta2 n M)) *
          (3 ^ (gadget3M_beta1 n M + 1) * 3 ^ gadget3M_beta2 n M) * (M * M) := by ring
      _ = (2 * (2 ^ alpha3 n M (gadget3M_beta1 n M) * 2 ^ alpha3 n M (gadget3M_beta2 n M + 1))) *
          (3 ^ gadget3M_beta1 n M * 3 ^ (gadget3M_beta2 n M + 1)) * (M * M) := by
          rw [hpow2, hpow3]
      _ = 2 * ((2 ^ alpha3 n M (gadget3M_beta1 n M) * (3 ^ gadget3M_beta1 n M * M)) *
          (2 ^ alpha3 n M (gadget3M_beta2 n M + 1) * (3 ^ (gadget3M_beta2 n M + 1) * M))) := by
          ring

/-- Exact product of `gadget3M` in State 0. -/
lemma gadget3M_prod_state0 (n M : ℕ) (hM_odd : Odd M) (hM : 4 * 3 ^ 7 * M ≤ n) :
    ∏ b ∈ (gadget3M n M hM_odd hM).state0, b =
      2 ^ gadget3M_a0 n M * 3 ^ gadget3M_b0 n M * M ^ 2 := by
  have hM_pos : 0 < M := Odd.pos hM_odd
  have h1 := gadget3M_beta1_le n M
  have h2 := gadget3M_beta2_bounds n M
  have hne0 : lift2 n (3 ^ gadget3M_beta1 n M * M) ≠
      lift2 n (3 ^ (gadget3M_beta2 n M + 1) * M) := by
    intro heq
    have hu := lift2_injOn (Odd.mul (Odd.pow (by decide)) hM_odd)
      (Odd.mul (Odd.pow (by decide)) hM_odd) heq
    have hpow : 3 ^ gadget3M_beta1 n M = 3 ^ (gadget3M_beta2 n M + 1) :=
      Nat.eq_of_mul_eq_mul_right hM_pos hu
    have hlt : 3 ^ gadget3M_beta1 n M < 3 ^ (gadget3M_beta2 n M + 1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  change ∏ b ∈ gadget3M_state0 n M, b = _
  rw [gadget3M_state0, prod_pair hne0]
  unfold lift2 gadget3M_a0 gadget3M_b0 alpha3
  have hb3 : gadget3M_beta1 n M + gadget3M_beta2 n M + 1 =
      gadget3M_beta1 n M + (gadget3M_beta2 n M + 1) := by omega
  rw [hb3, pow_add, pow_add]
  ring

/-- Every element in either state of `gadget3M` is divisible by `4`. -/
lemma gadget3M_four_dvd (n M : ℕ) (hM_odd : Odd M) (hM : 4 * 3 ^ 7 * M ≤ n)
    (flag : Bool) {b : ℕ} (hb : b ∈ (gadget3M n M hM_odd hM).state flag) : 4 ∣ b := by
  have hM_pos : 0 < M := Odd.pos hM_odd
  have h1 := gadget3M_beta1_le n M
  have h2 := gadget3M_beta2_bounds n M
  cases flag
  · simp only [BinarySwitchGadget.state, Bool.false_eq_true, ↓reduceIte, gadget3M,
      gadget3M_state0, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · refine four_dvd_lift2 (by positivity) ?_
      have hpow : 3 ^ gadget3M_beta1 n M ≤ 3 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    · refine four_dvd_lift2 (by positivity) ?_
      have hpow : 3 ^ (gadget3M_beta2 n M + 1) ≤ 3 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
  · simp only [BinarySwitchGadget.state, ↓reduceIte, gadget3M,
      gadget3M_state1, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · refine four_dvd_lift2 (by positivity) ?_
      have hpow : 3 ^ (gadget3M_beta1 n M + 1) ≤ 3 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    · refine four_dvd_lift2 (by positivity) ?_
      have hpow : 3 ^ gadget3M_beta2 n M ≤ 3 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith

/-- Every odd part of `gadget3M` has the form `3 ^ β * M` with `β ≤ 7`. -/
lemma gadget3M_oddPart_form (n M : ℕ) (hM_odd : Odd M) (hM : 4 * 3 ^ 7 * M ≤ n)
    {u : ℕ} (hu : u ∈ (gadget3M n M hM_odd hM).oddParts) :
    ∃ β ≤ 7, u = 3 ^ β * M := by
  have h1 := gadget3M_beta1_le n M
  have h2 := gadget3M_beta2_bounds n M
  simp only [gadget3M, gadget3M_oddParts, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨gadget3M_beta1 n M, by omega, rfl⟩
  · exact ⟨gadget3M_beta1 n M + 1, by omega, rfl⟩
  · exact ⟨gadget3M_beta2 n M, by omega, rfl⟩
  · exact ⟨gadget3M_beta2 n M + 1, by omega, rfl⟩

/-- Distinct odd parameters coprime to `3` yield disjoint `gadget3M` odd-part sets. -/
lemma gadget3M_oddParts_disjoint {n M₁ M₂ : ℕ}
    (h1_odd : Odd M₁) (h2_odd : Odd M₂)
    (h1_le : 4 * 3 ^ 7 * M₁ ≤ n) (h2_le : 4 * 3 ^ 7 * M₂ ≤ n)
    (h1_cop : Nat.Coprime M₁ 3) (h2_cop : Nat.Coprime M₂ 3) (hne : M₁ ≠ M₂) :
    Disjoint (gadget3M n M₁ h1_odd h1_le).oddParts (gadget3M n M₂ h2_odd h2_le).oddParts := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  obtain ⟨β₁, _, rfl⟩ := gadget3M_oddPart_form n M₁ h1_odd h1_le hu1
  obtain ⟨β₂, _, heq⟩ := gadget3M_oddPart_form n M₂ h2_odd h2_le hu2
  exact hne (three_pow_mul_inj_of_coprime h1_cop h2_cop heq).2

/-! ### Section 2: Lemma 5.2a — Exact Odd-Tail Packing (`odd_tail_pack`) -/

/-- Explicit odd-tail set `⋃_{q ∈ S_primes} {lift2 n (3^j * q) | j < c q}`. -/
def oddTailSet (n : ℕ) (S_primes : Finset ℕ) (c : ℕ → ℕ) : Finset ℕ :=
  S_primes.biUnion fun q ↦ (Finset.range (c q)).image fun j ↦ lift2 n (3 ^ j * q)

/-- **Lemma 5.2a (`odd_tail_pack`):** Pack odd primes `q ∈ S_primes ⊆ [5, Y]` with
multiplicities `c q ≤ 10` into distinct multiples of `4` in `(n, 2n]` with exact prime
valuations for `q ≥ 5` and explicit bounds on `v_3` and `v_2`. -/
theorem odd_tail_pack {n Y : ℕ} (hY : 4 * 3 ^ 10 * Y ≤ n)
    (S_primes : Finset ℕ)
    (hS_prime : ∀ q ∈ S_primes, q.Prime)
    (hS_ge5 : ∀ q ∈ S_primes, 5 ≤ q)
    (hS_leY : ∀ q ∈ S_primes, q ≤ Y)
    (c : ℕ → ℕ) (hc : ∀ q ∈ S_primes, c q ≤ 10) :
    let T_tail := oddTailSet n S_primes c
    T_tail ⊆ Finset.Ioc n (2 * n) ∧
    (∀ b ∈ T_tail, 4 ∣ b) ∧
    (∀ b ∈ T_tail, ∀ p, p.Prime → p ∣ b → p ≤ Y) ∧
    (∀ b ∈ T_tail, ∃ q ∈ S_primes, ∃ j < c q,
      oddPart b = 3 ^ j * q ∧
      b.factorization q = 1 ∧
      b.factorization 3 = j ∧
      (∀ p, p.Prime → 5 ≤ p → (p ∣ b ↔ p = q))) ∧
    (∀ p, p.Prime → 5 ≤ p →
      (∏ b ∈ T_tail, b).factorization p = if p ∈ S_primes then c p else 0) ∧
    (∏ b ∈ T_tail, b).factorization 3 = ∑ q ∈ S_primes, c q * (c q - 1) / 2 ∧
    (∏ b ∈ T_tail, b).factorization 3 ≤ ∑ q ∈ S_primes, (c q) ^ 2 ∧
    (∏ b ∈ T_tail, b).factorization 3 ≤ 45 * S_primes.card ∧
    (∏ b ∈ T_tail, b).factorization 2 ≤ (∑ q ∈ S_primes, c q) * (Nat.log 2 (2 * n) + 1) := by
  intro T_tail
  have hmem_decomp : ∀ b ∈ T_tail, ∃ q ∈ S_primes, ∃ j < c q, b = lift2 n (3 ^ j * q) := by
    intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨q, hqS, hbq⟩
    rcases Finset.mem_image.mp hbq with ⟨j, hj, rfl⟩
    exact ⟨q, hqS, j, Finset.mem_range.mp hj, rfl⟩
  have hbound_qj : ∀ q ∈ S_primes, ∀ j < c q, 4 * (3 ^ j * q) ≤ n := by
    intro q hqS j hj
    have hqY : q ≤ Y := hS_leY q hqS
    have hj10 : j ≤ 10 := by have := hc q hqS; omega
    have hpow : 3 ^ j ≤ 3 ^ 10 := Nat.pow_le_pow_right (by decide) hj10
    have hmul : 4 * (3 ^ j * q) ≤ 4 * 3 ^ 10 * Y := by
      have : 3 ^ j * q ≤ 3 ^ 10 * Y := Nat.mul_le_mul hpow hqY
      linarith
    exact hmul.trans hY
  have hsub : T_tail ⊆ Finset.Ioc n (2 * n) := by
    intro b hb
    obtain ⟨q, hqS, j, hj, rfl⟩ := hmem_decomp b hb
    have hq_odd : Odd q := odd_of_prime_ge_five (hS_prime q hqS) (hS_ge5 q hqS)
    have h4 : 4 * (3 ^ j * q) ≤ n := hbound_qj q hqS j hj
    have hpos : 0 < 3 ^ j * q := by
      have := (hS_prime q hqS).pos; positivity
    exact lift2_mem_Ioc (by omega) (Odd.mul (Odd.pow (by decide)) hq_odd) (by omega)
  have h4dvd : ∀ b ∈ T_tail, 4 ∣ b := by
    intro b hb
    obtain ⟨q, hqS, j, hj, rfl⟩ := hmem_decomp b hb
    have h4 : 4 * (3 ^ j * q) ≤ n := hbound_qj q hqS j hj
    have hpos : 0 < 3 ^ j * q := by
      have := (hS_prime q hqS).pos; positivity
    exact four_dvd_lift2 hpos (by omega)
  have hstruct : ∀ b ∈ T_tail, ∃ q ∈ S_primes, ∃ j < c q,
      oddPart b = 3 ^ j * q ∧
      b.factorization q = 1 ∧
      b.factorization 3 = j ∧
      (∀ p, p.Prime → 5 ≤ p → (p ∣ b ↔ p = q)) := by
    intro b hb
    obtain ⟨q, hqS, j, hj, rfl⟩ := hmem_decomp b hb
    have hqP := hS_prime q hqS
    have hq5 := hS_ge5 q hqS
    have hq_odd := odd_of_prime_ge_five hqP hq5
    have hq_cop3 := coprime_three_of_prime_ge_five hqP hq5
    refine ⟨q, hqS, j, hj, oddPart_lift2 n (Odd.mul (Odd.pow (by decide)) hq_odd), ?_, ?_, ?_⟩
    · unfold lift2
      rw [← mul_assoc, Nat.factorization_mul (by positivity) hqP.ne_zero, Finsupp.add_apply,
        Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three,
        Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega),
        hqP.factorization_self]
      omega
    · unfold lift2
      have hnd3 : ¬ 3 ∣ q := by
        intro hd
        have hgcd := Nat.dvd_gcd hd (dvd_refl 3)
        rw [hq_cop3.gcd_eq_one] at hgcd
        omega
      rw [← mul_assoc, Nat.factorization_mul (by positivity) hqP.ne_zero, Finsupp.add_apply,
        Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three,
        Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hnd3]
      omega
    · intro p hp hp5
      unfold lift2
      rw [← mul_assoc]
      exact prime_ge_five_dvd_two_three_prime hqP hq5 hp hp5
  have hsmooth : ∀ b ∈ T_tail, ∀ p, p.Prime → p ∣ b → p ≤ Y := by
    intro b hb p hp hpb
    obtain ⟨q, hqS, _, _, _, _, _, hge5⟩ := hstruct b hb
    have hq5 := hS_ge5 q hqS
    have hqY := hS_leY q hqS
    by_cases hp5 : 5 ≤ p
    · rw [(hge5 p hp hp5).mp hpb]
      exact hqY
    · omega
  -- Product decomposition over `(q, j)` using disjointness and injectivity.
  have hdisj_bi : Set.Pairwise (S_primes : Set ℕ) fun q₁ q₂ ↦
      Disjoint ((Finset.range (c q₁)).image fun j ↦ lift2 n (3 ^ j * q₁))
        ((Finset.range (c q₂)).image fun j ↦ lift2 n (3 ^ j * q₂)) := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    rcases Finset.mem_image.mp hb₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨j₂, _, heq⟩
    have h1 := odd_of_prime_ge_five (hS_prime q₁ hq₁) (hS_ge5 q₁ hq₁)
    have h2 := odd_of_prime_ge_five (hS_prime q₂ hq₂) (hS_ge5 q₂ hq₂)
    have hodd_eq := lift2_injOn (Odd.mul (Odd.pow (by decide)) h1)
      (Odd.mul (Odd.pow (by decide)) h2) heq.symm
    have hq_eq := (three_pow_mul_inj_of_coprime
      (coprime_three_of_prime_ge_five (hS_prime q₁ hq₁) (hS_ge5 q₁ hq₁))
      (coprime_three_of_prime_ge_five (hS_prime q₂ hq₂) (hS_ge5 q₂ hq₂)) hodd_eq).2
    exact hne hq_eq
  have hinj_j : ∀ q ∈ S_primes, Set.InjOn (fun j ↦ lift2 n (3 ^ j * q)) (Finset.range (c q)) := by
    intro q hqS j₁ _ j₂ _ heq
    have hq_odd := odd_of_prime_ge_five (hS_prime q hqS) (hS_ge5 q hqS)
    have hq_cop3 := coprime_three_of_prime_ge_five (hS_prime q hqS) (hS_ge5 q hqS)
    have hodd_eq := lift2_injOn (Odd.mul (Odd.pow (by decide)) hq_odd)
      (Odd.mul (Odd.pow (by decide)) hq_odd) heq
    exact (three_pow_mul_inj_of_coprime hq_cop3 hq_cop3 hodd_eq).1
  have hprod_eq : ∏ b ∈ T_tail, b =
      ∏ q ∈ S_primes, ∏ j ∈ Finset.range (c q), lift2 n (3 ^ j * q) := by
    unfold T_tail oddTailSet
    rw [Finset.prod_biUnion hdisj_bi]
    refine Finset.prod_congr rfl fun q hqS ↦ ?_
    exact Finset.prod_image (hinj_j q hqS)
  have hfac_sum : ∀ p : ℕ, (∏ b ∈ T_tail, b).factorization p =
      ∑ q ∈ S_primes, ∑ j ∈ Finset.range (c q), (lift2 n (3 ^ j * q)).factorization p := by
    intro p
    rw [hprod_eq]
    have hne_outer : ∀ q ∈ S_primes, (∏ j ∈ Finset.range (c q), lift2 n (3 ^ j * q)) ≠ 0 := by
      intro q hqS
      rw [Finset.prod_ne_zero_iff]
      intro j _
      unfold lift2
      have := (hS_prime q hqS).pos
      positivity
    rw [Nat.factorization_prod_apply hne_outer]
    refine Finset.sum_congr rfl fun q hqS ↦ ?_
    refine Nat.factorization_prod_apply fun j _ ↦ ?_
    unfold lift2
    have := (hS_prime q hqS).pos
    positivity
  have hval_ge5 : ∀ p, p.Prime → 5 ≤ p →
      (∏ b ∈ T_tail, b).factorization p = if p ∈ S_primes then c p else 0 := by
    intro p hp hp5
    rw [hfac_sum p]
    have hinner : ∀ q ∈ S_primes,
        ∑ j ∈ Finset.range (c q), (lift2 n (3 ^ j * q)).factorization p =
          if p = q then c q else 0 := by
      intro q hqS
      have hqP := hS_prime q hqS
      have hq5 := hS_ge5 q hqS
      have hterm : ∀ j ∈ Finset.range (c q),
          (lift2 n (3 ^ j * q)).factorization p = if p = q then 1 else 0 := by
        intro j _
        unfold lift2
        rw [← mul_assoc, Nat.factorization_mul (by positivity) hqP.ne_zero, Finsupp.add_apply,
          Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three,
          Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega),
          hqP.factorization, Finsupp.single_apply]
        simp [eq_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hinner]
    split_ifs with hpS
    · rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [Ne.symm hqp]
      · intro h; exact absurd hpS h
    · refine Finset.sum_eq_zero fun q hqS ↦ ?_
      have : p ≠ q := fun h ↦ hpS (h ▸ hqS)
      simp [this]
  have hval3 : (∏ b ∈ T_tail, b).factorization 3 = ∑ q ∈ S_primes, c q * (c q - 1) / 2 := by
    rw [hfac_sum 3]
    refine Finset.sum_congr rfl fun q hqS ↦ ?_
    have hqP := hS_prime q hqS
    have hq5 := hS_ge5 q hqS
    have hq_cop3 := coprime_three_of_prime_ge_five hqP hq5
    have hnd3 : ¬ 3 ∣ q := by
      intro hd
      have hgcd := Nat.dvd_gcd hd (dvd_refl 3)
      rw [hq_cop3.gcd_eq_one] at hgcd
      omega
    have hterm : ∀ j ∈ Finset.range (c q), (lift2 n (3 ^ j * q)).factorization 3 = j := by
      intro j _
      unfold lift2
      rw [← mul_assoc, Nat.factorization_mul (by positivity) hqP.ne_zero, Finsupp.add_apply,
        Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three,
        Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hnd3]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_id]
  have hval3_sq : (∏ b ∈ T_tail, b).factorization 3 ≤ ∑ q ∈ S_primes, (c q) ^ 2 := by
    rw [hval3]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have h1 : c q * (c q - 1) ≤ (c q) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left (c q) (Nat.sub_le (c q) 1)
    exact (Nat.div_le_self _ 2).trans h1
  have hval3_45 : (∏ b ∈ T_tail, b).factorization 3 ≤ 45 * S_primes.card := by
    rw [hval3]
    calc ∑ q ∈ S_primes, c q * (c q - 1) / 2
      _ ≤ ∑ _q ∈ S_primes, 45 := by
          refine Finset.sum_le_sum fun q hqS ↦ ?_
          have hcq := hc q hqS
          have h1 : c q * (c q - 1) ≤ 10 * 9 := Nat.mul_le_mul hcq (by omega)
          omega
      _ = 45 * S_primes.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hval2 : (∏ b ∈ T_tail, b).factorization 2 ≤
      (∑ q ∈ S_primes, c q) * (Nat.log 2 (2 * n) + 1) := by
    rw [hfac_sum 2]
    calc ∑ q ∈ S_primes, ∑ j ∈ Finset.range (c q), (lift2 n (3 ^ j * q)).factorization 2
      _ ≤ ∑ q ∈ S_primes, ∑ _j ∈ Finset.range (c q), (Nat.log 2 (2 * n) + 1) := by
          refine Finset.sum_le_sum fun q hqS ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hqP := hS_prime q hqS
          have hq_odd := odd_of_prime_ge_five hqP (hS_ge5 q hqS)
          have hu_odd : Odd (3 ^ j * q) := Odd.mul (Odd.pow (by decide)) hq_odd
          have hnd2 : ¬ 2 ∣ (3 ^ j * q) := by
            intro h2
            exact (Nat.not_even_iff_odd.mpr hu_odd) (even_iff_two_dvd.mpr h2)
          unfold lift2
          rw [Nat.factorization_mul (by positivity) (Odd.pos hu_odd).ne', Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnd2, add_zero]
          exact (lift2_exp_le_log (n := n) (u := 3 ^ j * q)).trans (Nat.le_succ _)
      _ = ∑ q ∈ S_primes, c q * (Nat.log 2 (2 * n) + 1) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = (∑ q ∈ S_primes, c q) * (Nat.log 2 (2 * n) + 1) := by
          rw [Finset.sum_mul]
  exact ⟨hsub, h4dvd, hsmooth, hstruct, hval_ge5, hval3, hval3_sq, hval3_45, hval2⟩

/-! ### Section 3: Lemma 5.2b — Exact `{2, 3}` Absorption (`exact_two_three_absorb`) -/

/-- Greedily assign values in `[0, cap]` to elements of a list so their sum equals `rem`. -/
def assignCaps (cap : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | x :: xs, rem, r =>
      if r = x then min cap rem else assignCaps cap xs (rem - min cap rem) r

lemma assignCaps_le (cap : ℕ) : ∀ (xs : List ℕ) (rem r : ℕ), assignCaps cap xs rem r ≤ cap
  | [], _, _ => Nat.zero_le cap
  | x :: xs, rem, r => by
      unfold assignCaps
      split_ifs
      · exact min_le_left cap rem
      · exact assignCaps_le cap xs (rem - min cap rem) r

lemma sum_map_assignCaps (cap : ℕ) :
    ∀ (xs : List ℕ), xs.Nodup → ∀ (rem : ℕ), rem ≤ cap * xs.length →
      (xs.map (assignCaps cap xs rem)).sum = rem
  | [], _, rem, hrem => by
      simp at hrem ⊢
      omega
  | x :: xs, hnd, rem, hrem => by
      rw [List.nodup_cons] at hnd
      obtain ⟨hx_not, hxs_nd⟩ := hnd
      simp only [List.map_cons, List.sum_cons, assignCaps, ↓reduceIte]
      have hmap : xs.map (fun r ↦ if r = x then min cap rem else
            assignCaps cap xs (rem - min cap rem) r) =
          xs.map (assignCaps cap xs (rem - min cap rem)) := by
        refine List.map_congr_left fun y hy ↦ ?_
        have hyx : y ≠ x := fun h ↦ hx_not (h ▸ hy)
        simp [hyx]
      rw [hmap]
      have hrem' : rem - min cap rem ≤ cap * xs.length := by
        rw [List.length_cons, Nat.mul_succ] at hrem
        have : min cap rem = cap ∨ min cap rem = rem := min_choice cap rem
        omega
      rw [sum_map_assignCaps cap xs hxs_nd (rem - min cap rem) hrem']
      have : min cap rem ≤ rem := min_le_right cap rem
      omega

/-- Deterministic assignment of `3`-exponents in `[0, 7]` on `R3` summing to `Δ₃`. -/
def r3Exp (R3 : Finset ℕ) (Δ₃ : ℕ) : ℕ → ℕ :=
  assignCaps 7 (R3.sort (· ≤ ·)) Δ₃

lemma r3Exp_le_seven (R3 : Finset ℕ) (Δ₃ r : ℕ) : r3Exp R3 Δ₃ r ≤ 7 :=
  assignCaps_le 7 (R3.sort (· ≤ ·)) Δ₃ r

lemma sum_r3Exp (R3 : Finset ℕ) {Δ₃ : ℕ} (hΔ : Δ₃ ≤ 7 * R3.card) :
    ∑ r ∈ R3, r3Exp R3 Δ₃ r = Δ₃ := by
  have hval : (R3.sort (· ≤ ·) : Multiset ℕ) = R3.val := R3.sort_eq (· ≤ ·)
  have hlen : (R3.sort (· ≤ ·)).length = R3.card := Finset.length_sort (· ≤ ·)
  have hnd : (R3.sort (· ≤ ·)).Nodup := R3.sort_nodup (· ≤ ·)
  change (R3.val.map (r3Exp R3 Δ₃)).sum = Δ₃
  rw [← hval, Multiset.map_coe, Multiset.sum_coe]
  exact sum_map_assignCaps 7 (R3.sort (· ≤ ·)) hnd Δ₃ (by omega)

/-- Baseline `3`-exponent contributed by the `{2, 3, r}` gadgets over `r ∈ R`. -/
def absorbBBase (n : ℕ) (R : Finset ℕ) : ℕ :=
  ∑ r ∈ R, gadget3M_b0 n r

/-- Baseline `2`-exponent contributed by `R` (all in State 0) plus `R3` (at target `e3`). -/
def absorbAMin (n : ℕ) (R R3 : Finset ℕ) (e3 : ℕ) : ℕ :=
  (∑ r ∈ R, gadget3M_a0 n r) +
    ∑ r' ∈ R3, lift2_exp n (3 ^ r3Exp R3 (e3 - absorbBBase n R) r' * r')

lemma absorbBBase_bounds (n : ℕ) (R : Finset ℕ) :
    5 * R.card ≤ absorbBBase n R ∧ absorbBBase n R ≤ 9 * R.card := by
  unfold absorbBBase
  constructor
  · calc 5 * R.card = ∑ _r ∈ R, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ R, gadget3M_b0 n r := Finset.sum_le_sum fun r _ ↦ (gadget3M_b0_bounds n r).1
  · calc ∑ r ∈ R, gadget3M_b0 n r
      _ ≤ ∑ _r ∈ R, 9 := Finset.sum_le_sum fun r _ ↦ (gadget3M_b0_bounds n r).2
      _ = 9 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma absorbAMin_bounds (n : ℕ) (R R3 : Finset ℕ) (e3 : ℕ)
    (hR3_pos : ∀ r' ∈ R3, 0 < r') :
    (∑ r ∈ R, gadget3M_a0 n r) + (∑ r' ∈ R3, lift2_exp n (3 ^ 7 * r')) ≤ absorbAMin n R R3 e3 ∧
    absorbAMin n R R3 e3 ≤ (∑ r ∈ R, gadget3M_a0 n r) + (∑ r' ∈ R3, lift2_exp n r') := by
  unfold absorbAMin
  constructor
  · refine Nat.add_le_add_left (Finset.sum_le_sum fun r' hr' ↦ ?_) _
    have hr'_pos := hR3_pos r' hr'
    have hle7 := r3Exp_le_seven R3 (e3 - absorbBBase n R) r'
    have hpow : 3 ^ r3Exp R3 (e3 - absorbBBase n R) r' ≤ 3 ^ 7 :=
      Nat.pow_le_pow_right (by decide) hle7
    exact lift2_exp_antitone (by positivity) (Nat.mul_le_mul_right r' hpow)
  · refine Nat.add_le_add_left (Finset.sum_le_sum fun r' hr' ↦ ?_) _
    have hr'_pos := hR3_pos r' hr'
    have h1 : 1 ≤ 3 ^ r3Exp R3 (e3 - absorbBBase n R) r' := Nat.one_le_pow _ _ (by decide)
    exact lift2_exp_antitone hr'_pos (Nat.le_mul_of_pos_left r' h1)

lemma absorbAMin_le_log (n : ℕ) (R R3 : Finset ℕ) (e3 : ℕ) :
    absorbAMin n R R3 e3 ≤ (2 * R.card + R3.card) * Nat.log 2 (2 * n) := by
  unfold absorbAMin
  have h1 : ∑ r ∈ R, gadget3M_a0 n r ≤ 2 * R.card * Nat.log 2 (2 * n) := by
    calc ∑ r ∈ R, gadget3M_a0 n r
      _ ≤ ∑ _r ∈ R, (2 * Nat.log 2 (2 * n)) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          unfold gadget3M_a0 alpha3
          have ha := lift2_exp_le_log (n := n) (u := 3 ^ gadget3M_beta1 n r * r)
          have hb := lift2_exp_le_log (n := n) (u := 3 ^ (gadget3M_beta2 n r + 1) * r)
          omega
      _ = 2 * R.card * Nat.log 2 (2 * n) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  have h2 : ∑ r' ∈ R3, lift2_exp n (3 ^ r3Exp R3 (e3 - absorbBBase n R) r' * r') ≤
      R3.card * Nat.log 2 (2 * n) := by
    calc ∑ r' ∈ R3, lift2_exp n (3 ^ r3Exp R3 (e3 - absorbBBase n R) r' * r')
      _ ≤ ∑ _r' ∈ R3, Nat.log 2 (2 * n) := by
          refine Finset.sum_le_sum fun r' _ ↦ lift2_exp_le_log
      _ = R3.card * Nat.log 2 (2 * n) := by rw [Finset.sum_const, smul_eq_mul]
  rw [add_mul]
  exact Nat.add_le_add h1 h2

/-- **Lemma 5.2b (`exact_two_three_absorb`):** Given disjoint prime pools `R, R3 ⊆ [5, n / (4 * 3^7)]`
and target exponents `(e2, e3)` with `e3 ∈ [absorbBBase n R, absorbBBase n R + 7 * R3.card]` and
`e2 ∈ [absorbAMin n R R3 e3, absorbAMin n R R3 e3 + R.card]`, produce `T_gad ⊆ (n, 2n]` of
multiples of `4` whose unique prime factor `≥ 5` lies in `R ∪ R3` and whose exact product is
`2 ^ e2 * 3 ^ e3 * (∏ r ∈ R, r ^ 2) * (∏ r ∈ R3, r)`. -/
theorem exact_two_three_absorb {n e2 e3 : ℕ}
    (R R3 : Finset ℕ)
    (hR_prime : ∀ r ∈ R, r.Prime)
    (hR_ge5 : ∀ r ∈ R, 5 ≤ r)
    (hR_le : ∀ r ∈ R, 4 * 3 ^ 7 * r ≤ n)
    (hR3_prime : ∀ r' ∈ R3, r'.Prime)
    (hR3_ge5 : ∀ r' ∈ R3, 5 ≤ r')
    (hR3_le : ∀ r' ∈ R3, 4 * 3 ^ 7 * r' ≤ n)
    (hdisj : Disjoint R R3)
    (he3_lo : absorbBBase n R ≤ e3)
    (he3_hi : e3 ≤ absorbBBase n R + 7 * R3.card)
    (he2_lo : absorbAMin n R R3 e3 ≤ e2)
    (he2_hi : e2 ≤ absorbAMin n R R3 e3 + R.card) :
    ∃ T_gad : Finset ℕ,
      T_gad ⊆ Finset.Ioc n (2 * n) ∧
      (∀ b ∈ T_gad, 4 ∣ b) ∧
      (∀ b ∈ T_gad, ∃ r ∈ R ∪ R3, ∃ β ≤ 7, oddPart b = 3 ^ β * r) ∧
      (∀ b ∈ T_gad, ∃ r ∈ R ∪ R3, ∀ p, p.Prime → 5 ≤ p → (p ∣ b ↔ p = r)) ∧
      ∏ b ∈ T_gad, b = 2 ^ e2 * 3 ^ e3 * (∏ r ∈ R, r ^ 2) * (∏ r ∈ R3, r) := by
  set Δ₃ := e3 - absorbBBase n R
  set β : ℕ → ℕ := r3Exp R3 Δ₃
  set d := e2 - absorbAMin n R R3 e3
  have hd_le : d ≤ R.card := by omega
  obtain ⟨S, hSR, hScard⟩ := Finset.exists_subset_card_eq hd_le
  -- Choose State 1 on `S ⊆ R` and State 0 on `R \ S`.
  let stateR : ℕ → Finset ℕ := fun r ↦
    if r ∈ S then gadget3M_state1 n r else gadget3M_state0 n r
  let T_R : Finset ℕ := R.biUnion stateR
  let T_R3 : Finset ℕ := R3.image fun r' ↦ lift2 n (3 ^ β r' * r')
  let T_gad : Finset ℕ := T_R ∪ T_R3
  -- Helper: properties of every `b ∈ stateR r` for `r ∈ R`.
  have hstateR_eq : ∀ r (hr : r ∈ R),
      stateR r = (gadget3M n r (odd_of_prime_ge_five (hR_prime r hr) (hR_ge5 r hr))
        (hR_le r hr)).state (decide (r ∈ S)) := by
    intro r hr
    by_cases hrS : r ∈ S <;> simp [stateR, BinarySwitchGadget.state, gadget3M, hrS]
  have hTR_prop : ∀ b ∈ T_R,
      b ∈ Finset.Ioc n (2 * n) ∧ 4 ∣ b ∧ ∃ r ∈ R, ∃ γ ≤ 7, oddPart b = 3 ^ γ * r := by
    intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨r, hr, hbr⟩
    rw [hstateR_eq r hr] at hbr
    set g := gadget3M n r (odd_of_prime_ge_five (hR_prime r hr) (hR_ge5 r hr)) (hR_le r hr)
    refine ⟨g.state_subset _ hbr, gadget3M_four_dvd n r _ _ _ hbr, r, hr, ?_⟩
    exact gadget3M_oddPart_form n r _ _ (g.state_oddPart _ hbr)
  have hTR3_prop : ∀ b ∈ T_R3,
      b ∈ Finset.Ioc n (2 * n) ∧ 4 ∣ b ∧ ∃ r' ∈ R3, ∃ γ ≤ 7, oddPart b = 3 ^ γ * r' := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨r', hr', rfl⟩
    have hr'_odd := odd_of_prime_ge_five (hR3_prime r' hr') (hR3_ge5 r' hr')
    have hr'_pos := (hR3_prime r' hr').pos
    have hle7 : β r' ≤ 7 := r3Exp_le_seven R3 Δ₃ r'
    have h4 : 4 * (3 ^ β r' * r') ≤ n := by
      have hpow : 3 ^ β r' ≤ 3 ^ 7 := Nat.pow_le_pow_right (by decide) hle7
      have := hR3_le r' hr'
      nlinarith
    have hpow_pos : 1 ≤ 3 ^ β r' := Nat.one_le_pow _ _ (by decide)
    have hn1 : 1 ≤ n := by nlinarith
    refine ⟨lift2_mem_Ioc hn1 (Odd.mul (Odd.pow (by decide)) hr'_odd) (by omega),
      four_dvd_lift2 (by positivity) (by omega),
      r', hr', β r', hle7, oddPart_lift2 n (Odd.mul (Odd.pow (by decide)) hr'_odd)⟩
  have hsub : T_gad ⊆ Finset.Ioc n (2 * n) := by
    refine Finset.union_subset (fun b hb ↦ (hTR_prop b hb).1) (fun b hb ↦ (hTR3_prop b hb).1)
  have h4dvd : ∀ b ∈ T_gad, 4 ∣ b := by
    intro b hb
    rcases Finset.mem_union.mp hb with hbR | hbR3
    · exact (hTR_prop b hbR).2.1
    · exact (hTR3_prop b hbR3).2.1
  have hodd_form : ∀ b ∈ T_gad, ∃ r ∈ R ∪ R3, ∃ γ ≤ 7, oddPart b = 3 ^ γ * r := by
    intro b hb
    rcases Finset.mem_union.mp hb with hbR | hbR3
    · obtain ⟨r, hr, γ, hγ, hodd⟩ := (hTR_prop b hbR).2.2
      exact ⟨r, Finset.mem_union_left R3 hr, γ, hγ, hodd⟩
    · obtain ⟨r', hr', γ, hγ, hodd⟩ := (hTR3_prop b hbR3).2.2
      exact ⟨r', Finset.mem_union_right R hr', γ, hγ, hodd⟩
  have hprime5 : ∀ b ∈ T_gad, ∃ r ∈ R ∪ R3, ∀ p, p.Prime → 5 ≤ p → (p ∣ b ↔ p = r) := by
    intro b hb
    obtain ⟨r, hr, γ, _, hodd⟩ := hodd_form b hb
    have hrP : r.Prime := by
      rcases Finset.mem_union.mp hr with hrR | hrR3
      · exact hR_prime r hrR
      · exact hR3_prime r hrR3
    have hr5 : 5 ≤ r := by
      rcases Finset.mem_union.mp hr with hrR | hrR3
      · exact hR_ge5 r hrR
      · exact hR3_ge5 r hrR3
    have hb_eq : b = 2 ^ b.factorization 2 * 3 ^ γ * r := by
      have hdvd : 2 ^ b.factorization 2 ∣ b := Nat.ordProj_dvd b 2
      have hmul : 2 ^ b.factorization 2 * oddPart b = b := Nat.mul_div_cancel' hdvd
      rw [hodd] at hmul
      linarith
    refine ⟨r, hr, fun p hp hp5 ↦ ?_⟩
    rw [hb_eq]
    exact prime_ge_five_dvd_two_three_prime hrP hr5 hp hp5
  -- Disjointness between `T_R` and `T_R3`, pairwise disjointness of `stateR`, injectivity on `R3`.
  have hTR_TR3_disj : Disjoint T_R T_R3 := by
    refine disjoint_of_oddPart_prime_disjoint
      (fun r hr ↦ ⟨hR_prime r hr, hR_ge5 r hr⟩)
      (fun r' hr' ↦ ⟨hR3_prime r' hr', hR3_ge5 r' hr'⟩) hdisj ?_ ?_
    · intro b hb
      obtain ⟨r, hr, γ, _, hodd⟩ := (hTR_prop b hb).2.2
      exact ⟨r, hr, γ, hodd⟩
    · intro b hb
      obtain ⟨r', hr', γ, _, hodd⟩ := (hTR3_prop b hb).2.2
      exact ⟨r', hr', γ, hodd⟩
  have hR_pair : Set.Pairwise (R : Set ℕ) fun r₁ r₂ ↦ Disjoint (stateR r₁) (stateR r₂) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [hstateR_eq r₁ hr₁, hstateR_eq r₂ hr₂, Finset.disjoint_left]
    intro b hb₁ hb₂
    have hg1 := (gadget3M n r₁ (odd_of_prime_ge_five (hR_prime r₁ hr₁) (hR_ge5 r₁ hr₁))
      (hR_le r₁ hr₁)).state_oddPart _ hb₁
    have hg2 := (gadget3M n r₂ (odd_of_prime_ge_five (hR_prime r₂ hr₂) (hR_ge5 r₂ hr₂))
      (hR_le r₂ hr₂)).state_oddPart _ hb₂
    have hdj := gadget3M_oddParts_disjoint
      (odd_of_prime_ge_five (hR_prime r₁ hr₁) (hR_ge5 r₁ hr₁))
      (odd_of_prime_ge_five (hR_prime r₂ hr₂) (hR_ge5 r₂ hr₂))
      (hR_le r₁ hr₁) (hR_le r₂ hr₂)
      (coprime_three_of_prime_ge_five (hR_prime r₁ hr₁) (hR_ge5 r₁ hr₁))
      (coprime_three_of_prime_ge_five (hR_prime r₂ hr₂) (hR_ge5 r₂ hr₂)) hne
    exact Finset.disjoint_left.mp hdj hg1 hg2
  have hR3_inj : Set.InjOn (fun r' ↦ lift2 n (3 ^ β r' * r')) R3 := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := odd_of_prime_ge_five (hR3_prime r₁ hr₁) (hR3_ge5 r₁ hr₁)
    have h2 := odd_of_prime_ge_five (hR3_prime r₂ hr₂) (hR3_ge5 r₂ hr₂)
    have hodd_eq := lift2_injOn (Odd.mul (Odd.pow (by decide)) h1)
      (Odd.mul (Odd.pow (by decide)) h2) heq
    exact (three_pow_mul_inj_of_coprime
      (coprime_three_of_prime_ge_five (hR3_prime r₁ hr₁) (hR3_ge5 r₁ hr₁))
      (coprime_three_of_prime_ge_five (hR3_prime r₂ hr₂) (hR3_ge5 r₂ hr₂)) hodd_eq).2
  -- Compute exact products of `T_R` and `T_R3`.
  have hprod_R : ∏ b ∈ T_R, b =
      2 ^ (d + ∑ r ∈ R, gadget3M_a0 n r) * 3 ^ absorbBBase n R * ∏ r ∈ R, r ^ 2 := by
    unfold T_R
    rw [Finset.prod_biUnion hR_pair]
    have hterm : ∀ r ∈ R, ∏ b ∈ stateR r, b =
        (if r ∈ S then 2 else 1) * (2 ^ gadget3M_a0 n r * 3 ^ gadget3M_b0 n r * r ^ 2) := by
      intro r hr
      rw [hstateR_eq r hr, BinarySwitchGadget.prod_state, gadget3M_prod_state0]
      simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
    have hbit : ∏ r ∈ R, (if r ∈ S then (2 : ℕ) else 1) = 2 ^ d := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hfilt : R.filter (fun r ↦ r ∈ S) = S := by
        ext r; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h ↦ hSR h
      rw [hfilt, hScard]
    rw [hbit, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    unfold absorbBBase
    rw [pow_add]
    ring
  have hprod_R3 : ∏ b ∈ T_R3, b =
      2 ^ (∑ r' ∈ R3, lift2_exp n (3 ^ β r' * r')) * 3 ^ Δ₃ * ∏ r' ∈ R3, r' := by
    unfold T_R3
    rw [Finset.prod_image hR3_inj]
    unfold lift2
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    have hsum_beta : ∑ r' ∈ R3, β r' = Δ₃ := sum_r3Exp R3 (by omega)
    rw [hsum_beta, mul_assoc]
  have hprod_total : ∏ b ∈ T_gad, b =
      2 ^ e2 * 3 ^ e3 * (∏ r ∈ R, r ^ 2) * (∏ r ∈ R3, r) := by
    unfold T_gad
    rw [Finset.prod_union hTR_TR3_disj, hprod_R, hprod_R3]
    have he2_eq : d + ∑ r ∈ R, gadget3M_a0 n r + ∑ r' ∈ R3, lift2_exp n (3 ^ β r' * r') = e2 := by
      have hmin_eq : absorbAMin n R R3 e3 =
          (∑ r ∈ R, gadget3M_a0 n r) + ∑ r' ∈ R3, lift2_exp n (3 ^ β r' * r') := rfl
      omega
    have he3_eq : absorbBBase n R + Δ₃ = e3 := by omega
    calc
      (2 ^ (d + ∑ r ∈ R, gadget3M_a0 n r) * 3 ^ absorbBBase n R * ∏ r ∈ R, r ^ 2) *
          (2 ^ (∑ r' ∈ R3, lift2_exp n (3 ^ β r' * r')) * 3 ^ Δ₃ * ∏ r' ∈ R3, r')
        = (2 ^ (d + ∑ r ∈ R, gadget3M_a0 n r) * 2 ^ (∑ r' ∈ R3, lift2_exp n (3 ^ β r' * r'))) *
          (3 ^ absorbBBase n R * 3 ^ Δ₃) * (∏ r ∈ R, r ^ 2) * (∏ r' ∈ R3, r') := by ring
      _ = 2 ^ (d + ∑ r ∈ R, gadget3M_a0 n r + ∑ r' ∈ R3, lift2_exp n (3 ^ β r' * r')) *
          3 ^ (absorbBBase n R + Δ₃) * (∏ r ∈ R, r ^ 2) * (∏ r' ∈ R3, r') := by
          rw [← pow_add, ← pow_add]
      _ = 2 ^ e2 * 3 ^ e3 * (∏ r ∈ R, r ^ 2) * (∏ r' ∈ R3, r') := by
          rw [he2_eq, he3_eq]
  exact ⟨T_gad, hsub, h4dvd, hodd_form, hprime5, hprod_total⟩

/-- Corollary of `exact_two_three_absorb` using `e3`-independent bounds on `e2`. -/
theorem exact_two_three_absorb_of_bounds {n e2 e3 : ℕ}
    (R R3 : Finset ℕ)
    (hR_prime : ∀ r ∈ R, r.Prime)
    (hR_ge5 : ∀ r ∈ R, 5 ≤ r)
    (hR_le : ∀ r ∈ R, 4 * 3 ^ 7 * r ≤ n)
    (hR3_prime : ∀ r' ∈ R3, r'.Prime)
    (hR3_ge5 : ∀ r' ∈ R3, 5 ≤ r')
    (hR3_le : ∀ r' ∈ R3, 4 * 3 ^ 7 * r' ≤ n)
    (hdisj : Disjoint R R3)
    (he3_lo : absorbBBase n R ≤ e3)
    (he3_hi : e3 ≤ absorbBBase n R + 7 * R3.card)
    (he2_lo : (∑ r ∈ R, gadget3M_a0 n r) + (∑ r' ∈ R3, lift2_exp n r') ≤ e2)
    (he2_hi : e2 ≤ (∑ r ∈ R, gadget3M_a0 n r) + (∑ r' ∈ R3, lift2_exp n (3 ^ 7 * r')) + R.card) :
    ∃ T_gad : Finset ℕ,
      T_gad ⊆ Finset.Ioc n (2 * n) ∧
      (∀ b ∈ T_gad, 4 ∣ b) ∧
      (∀ b ∈ T_gad, ∃ r ∈ R ∪ R3, ∃ β ≤ 7, oddPart b = 3 ^ β * r) ∧
      (∀ b ∈ T_gad, ∃ r ∈ R ∪ R3, ∀ p, p.Prime → 5 ≤ p → (p ∣ b ↔ p = r)) ∧
      ∏ b ∈ T_gad, b = 2 ^ e2 * 3 ^ e3 * (∏ r ∈ R, r ^ 2) * (∏ r ∈ R3, r) := by
  have hb := absorbAMin_bounds n R R3 e3 (fun r' hr' ↦ (hR3_prime r' hr').pos)
  exact exact_two_three_absorb R R3 hR_prime hR_ge5 hR_le hR3_prime hR3_ge5 hR3_le hdisj
    he3_lo he3_hi (hb.2.trans he2_lo) (he2_hi.trans (Nat.add_le_add_right hb.1 R.card))

/-- Pure-`R` specialization (`R3 = ∅`) of `exact_two_three_absorb`. -/
theorem exact_two_absorb {n e2 : ℕ}
    (R : Finset ℕ)
    (hR_prime : ∀ r ∈ R, r.Prime)
    (hR_ge5 : ∀ r ∈ R, 5 ≤ r)
    (hR_le : ∀ r ∈ R, 4 * 3 ^ 7 * r ≤ n)
    (he2_lo : ∑ r ∈ R, gadget3M_a0 n r ≤ e2)
    (he2_hi : e2 ≤ (∑ r ∈ R, gadget3M_a0 n r) + R.card) :
    ∃ T_gad : Finset ℕ,
      T_gad ⊆ Finset.Ioc n (2 * n) ∧
      (∀ b ∈ T_gad, 4 ∣ b) ∧
      (∀ b ∈ T_gad, ∃ r ∈ R, ∃ β ≤ 7, oddPart b = 3 ^ β * r) ∧
      (∀ b ∈ T_gad, ∃ r ∈ R, ∀ p, p.Prime → 5 ≤ p → (p ∣ b ↔ p = r)) ∧
      ∏ b ∈ T_gad, b = 2 ^ e2 * 3 ^ absorbBBase n R * ∏ r ∈ R, r ^ 2 := by
  obtain ⟨T_gad, hsub, h4, hodd, hprime5, hprod⟩ :=
    exact_two_three_absorb (e2 := e2) (e3 := absorbBBase n R) R ∅
      hR_prime hR_ge5 hR_le (by simp) (by simp) (by simp) (Finset.disjoint_empty_right R)
      (le_refl _) (by simp) (by simpa [absorbAMin] using he2_lo) (by simpa [absorbAMin] using he2_hi)
  refine ⟨T_gad, hsub, h4, by simpa using hodd, by simpa using hprime5, by simpa using hprod⟩

end Erdos390GadgetTail
