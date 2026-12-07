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
# Exact Zero-Remainder Absorber Engine and Column-Stride Pairing

This file provides elementary, pure-`ℕ` building blocks for smooth-number packing into distinct
elements of `(n, 2n]`, as used in the upper bound for Erdős Problem 390:

1. `lift2_exp` and `lift2`: lifting any odd integer `u ≤ 2 * n` into `Finset.Ioc n (2 * n)` via a
   power of `2`, together with `oddPart` and injectivity on odd inputs.
2. Binary switch gadgets with exact product ratio `2` and identical odd-part valuations:
   - **Form A (Mega-Absorber):** `{15 * x, 16 * x}` vs `{20 * x, 24 * x}` for
     `x ∈ (n / 15, n / 12]` with `Nat.Coprime x 30`.
   - **Form B (`{3, 5}`-Smooth Absorber):** `{lift2 n x, lift2 n (15 * x)}` vs
     `{lift2 n (3 * x), lift2 n (5 * x)}` for `x = 3 ^ (2 * j) * 5 ^ (2 * k)` with
     `lift2 n x ∈ (16n / 15, 4n / 3]`, including the 6-step density lemma.
3. `CompositeOddSplit` and `exact_prod_of_odd_packing`: burning excess powers of `2` into `[0, M]`
   and flipping exact binary switches to obtain `∏ b ∈ T₂, b = Q` with zero remainder and
   disjointness from a forbidden set.
4. `column_stride_pairing`: deterministic distinct-tuple pairing for two `M`-tuples with maximum
   multiplicities `Δ_A, Δ_B` whenever `M ≥ Δ_A * (Δ_B + 1)`.
-/

@[expose] public section

open Finset

namespace Erdos390Absorber

/-! ### Section 1: Odd Part and Lifting into `(n, 2n]` -/

/-- The odd part of a natural number `m` (with `oddPart 0 = 0`). -/
def oddPart (m : ℕ) : ℕ := m / 2 ^ m.factorization 2

/-- The unique exponent `a` such that `2 ^ a * u ∈ (n, 2n]` when `1 ≤ u ≤ 2 * n`. -/
def lift2_exp (n u : ℕ) : ℕ := Nat.log 2 (2 * n / u)

/-- Lift an integer `u` by `2 ^ (lift2_exp n u)` into `(n, 2n]`. -/
def lift2 (n u : ℕ) : ℕ := 2 ^ lift2_exp n u * u

lemma two_pow_mul_odd_inj {a₁ a₂ u₁ u₂ : ℕ} (hu₁ : Odd u₁) (hu₂ : Odd u₂)
    (h : 2 ^ a₁ * u₁ = 2 ^ a₂ * u₂) : a₁ = a₂ ∧ u₁ = u₂ := by
  have hle : ∀ {x y v w : ℕ}, Odd v → Odd w → x ≤ y → 2 ^ x * v = 2 ^ y * w → x = y ∧ v = w := by
    intro x y v w hv _ hxy hEq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
    have hpow : 2 ^ (x + d) * w = 2 ^ x * (2 ^ d * w) := by rw [pow_add, mul_assoc]
    rw [hpow] at hEq
    have hcancel : v = 2 ^ d * w := Nat.eq_of_mul_eq_mul_left (by positivity) hEq
    cases d with
    | zero =>
      simp only [pow_zero, one_mul] at hcancel
      exact ⟨by omega, hcancel⟩
    | succ d' =>
      have heven : Even v := by
        rw [hcancel, pow_succ, mul_assoc]
        exact ⟨2 ^ d' * w, by ring⟩
      exact absurd heven (Nat.not_even_iff_odd.mpr hv)
  rcases le_total a₁ a₂ with h12 | h21
  · exact hle hu₁ hu₂ h12 h
  · obtain ⟨ha, hu⟩ := hle hu₂ hu₁ h21 h.symm
    exact ⟨ha.symm, hu.symm⟩

lemma oddPart_two_pow_mul {a u : ℕ} (hu : Odd u) : oddPart (2 ^ a * u) = u := by
  have hu_pos : 0 < u := Odd.pos hu
  have h2_ndvd : ¬ (2 ∣ u) := by
    intro h2
    exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr h2)
  have hfac_u : u.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h2_ndvd
  have hfac : (2 ^ a * u).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hu_pos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hfac_u, add_zero]
  unfold oddPart
  rw [hfac, Nat.mul_div_cancel_left _ (by positivity)]

lemma oddPart_lift2 (n : ℕ) {u : ℕ} (hu : Odd u) : oddPart (lift2 n u) = u :=
  oddPart_two_pow_mul hu

lemma lift2_bounds {n u : ℕ} (hu_pos : 0 < u) (hu_le : u ≤ 2 * n) :
    n < lift2 n u ∧ lift2 n u ≤ 2 * n := by
  have hdiv_pos : 0 < 2 * n / u := Nat.div_pos hu_le hu_pos
  have hle : 2 ^ lift2_exp n u ≤ 2 * n / u :=
    Nat.pow_log_le_self 2 hdiv_pos.ne'
  have hlt : 2 * n / u < 2 ^ (lift2_exp n u + 1) :=
    Nat.lt_pow_succ_log_self (by decide) (2 * n / u)
  constructor
  · have hmul : 2 * n < 2 ^ (lift2_exp n u + 1) * u :=
      (Nat.div_lt_iff_lt_mul hu_pos).mp hlt
    rw [pow_succ', mul_assoc] at hmul
    unfold lift2
    omega
  · unfold lift2
    exact (Nat.le_div_iff_mul_le hu_pos).mp hle

lemma lift2_mem_Ioc {n u : ℕ} (hn : 1 ≤ n) (hu : Odd u) (hu_le : u ≤ 2 * n) :
    lift2 n u ∈ Finset.Ioc n (2 * n) := by
  have _ := hn
  rw [Finset.mem_Ioc]
  exact lift2_bounds (Odd.pos hu) hu_le

lemma lift2_injOn {n u₁ u₂ : ℕ} (hu₁ : Odd u₁) (hu₂ : Odd u₂)
    (h : lift2 n u₁ = lift2 n u₂) : u₁ = u₂ :=
  (two_pow_mul_odd_inj hu₁ hu₂ h).2

lemma lift2_exp_unique {n u a : ℕ} (hu_pos : 0 < u)
    (hlo : n < 2 ^ a * u) (hhi : 2 ^ a * u ≤ 2 * n) :
    lift2_exp n u = a := by
  have hle : 2 ^ a ≤ 2 * n / u := (Nat.le_div_iff_mul_le hu_pos).mpr hhi
  have hlt : 2 * n / u < 2 ^ (a + 1) := by
    rw [Nat.div_lt_iff_lt_mul hu_pos, pow_succ', mul_assoc]
    omega
  have hdiv_ne : 2 * n / u ≠ 0 := by
    have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
    omega
  unfold lift2_exp
  exact (Nat.log_eq_iff (Or.inr ⟨by decide, hdiv_ne⟩)).mpr ⟨hle, hlt⟩

/-! ### Section 2: Abstract Binary Switch Gadget -/

/-- A binary switch gadget in `(n, 2n]` with exact product ratio `2` and controlled odd parts. -/
structure BinarySwitchGadget (n : ℕ) where
  /-- Element set in State 0. -/
  state0 : Finset ℕ
  /-- Element set in State 1. -/
  state1 : Finset ℕ
  /-- Finset containing all odd parts of elements in either state. -/
  oddParts : Finset ℕ
  /-- State 0 lies in `(n, 2n]`. -/
  state0_subset : state0 ⊆ Finset.Ioc n (2 * n)
  /-- State 1 lies in `(n, 2n]`. -/
  state1_subset : state1 ⊆ Finset.Ioc n (2 * n)
  /-- Every declared odd part is odd. -/
  oddParts_odd : ∀ u ∈ oddParts, Odd u
  /-- State 0 elements have odd parts in `oddParts`. -/
  state0_oddPart : ∀ b ∈ state0, oddPart b ∈ oddParts
  /-- State 1 elements have odd parts in `oddParts`. -/
  state1_oddPart : ∀ b ∈ state1, oddPart b ∈ oddParts
  /-- State 1 has product equal to exactly `2` times State 0. -/
  prod_ratio : ∏ b ∈ state1, b = 2 * ∏ b ∈ state0, b

/-- Select State 1 if `b = true` and State 0 if `b = false`. -/
def BinarySwitchGadget.state {n : ℕ} (g : BinarySwitchGadget n) (flag : Bool) : Finset ℕ :=
  if flag then g.state1 else g.state0

lemma BinarySwitchGadget.state_subset {n : ℕ} (g : BinarySwitchGadget n) (flag : Bool) :
    g.state flag ⊆ Finset.Ioc n (2 * n) := by
  cases flag <;> simp [BinarySwitchGadget.state, g.state0_subset, g.state1_subset]

lemma BinarySwitchGadget.state_oddPart {n : ℕ} (g : BinarySwitchGadget n) (flag : Bool)
    {b : ℕ} (hb : b ∈ g.state flag) : oddPart b ∈ g.oddParts := by
  cases flag
  · exact g.state0_oddPart b (by simpa [BinarySwitchGadget.state] using hb)
  · exact g.state1_oddPart b (by simpa [BinarySwitchGadget.state] using hb)

lemma BinarySwitchGadget.prod_state {n : ℕ} (g : BinarySwitchGadget n) (flag : Bool) :
    ∏ b ∈ g.state flag, b = (if flag then 2 else 1) * ∏ b ∈ g.state0, b := by
  cases flag
  · simp [BinarySwitchGadget.state]
  · simp [BinarySwitchGadget.state, g.prod_ratio]

/-! ### Section 3: Form A (Mega-Absorber `{15x, 16x}` vs `{20x, 24x}`) -/

/-- State 0 of the Form A Mega-Absorber gadget: `{15 * x, 16 * x}`. -/
def formA0 (x : ℕ) : Finset ℕ := {15 * x, 16 * x}

/-- State 1 of the Form A Mega-Absorber gadget: `{20 * x, 24 * x}`. -/
def formA1 (x : ℕ) : Finset ℕ := {20 * x, 24 * x}

/-- The odd parts `{x, 3 * x, 5 * x, 15 * x}` used by a Form A or Form B gadget at `x`. -/
def gadgetOddParts (x : ℕ) : Finset ℕ := {x, 3 * x, 5 * x, 15 * x}

lemma formA0_subset_Ioc {n x : ℕ} (hlo : n < 15 * x) (hhi : 12 * x ≤ n) :
    formA0 x ⊆ Finset.Ioc n (2 * n) := by
  intro b hb
  simp only [formA0, mem_insert, mem_singleton] at hb
  rw [mem_Ioc]
  rcases hb with rfl | rfl <;> omega

lemma formA1_subset_Ioc {n x : ℕ} (hlo : n < 15 * x) (hhi : 12 * x ≤ n) :
    formA1 x ⊆ Finset.Ioc n (2 * n) := by
  intro b hb
  simp only [formA1, mem_insert, mem_singleton] at hb
  rw [mem_Ioc]
  rcases hb with rfl | rfl <;> omega

lemma formA0_prod {x : ℕ} (hx : 0 < x) :
    ∏ b ∈ formA0 x, b = 2 ^ 4 * 3 * 5 * x ^ 2 := by
  have hne : 15 * x ≠ 16 * x := by omega
  rw [formA0, prod_pair hne]
  ring

lemma formA1_prod {x : ℕ} (hx : 0 < x) :
    ∏ b ∈ formA1 x, b = 2 ^ 5 * 3 * 5 * x ^ 2 := by
  have hne : 20 * x ≠ 24 * x := by omega
  rw [formA1, prod_pair hne]
  ring

lemma formA_prod_ratio {x : ℕ} (hx : 0 < x) :
    ∏ b ∈ formA1 x, b = 2 * ∏ b ∈ formA0 x, b := by
  rw [formA0_prod hx, formA1_prod hx]
  ring

lemma odd_of_coprime_30 {x : ℕ} (hx : Nat.Coprime x 30) : Odd x := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have h2_30 : 2 ∣ 30 := by decide
  have h2_gcd : 2 ∣ Nat.gcd x 30 := Nat.dvd_gcd h2 h2_30
  rw [hx.gcd_eq_one] at h2_gcd
  omega

lemma formA_oddParts_disjoint {x₁ x₂ : ℕ}
    (hc₁ : Nat.Coprime x₁ 30) (hc₂ : Nat.Coprime x₂ 30) (hne : x₁ ≠ x₂) :
    Disjoint (gadgetOddParts x₁) (gadgetOddParts x₂) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  have hdvd : ∀ {a b : ℕ}, Nat.Coprime a 30 → y ∈ gadgetOddParts a → y ∈ gadgetOddParts b →
      a ∣ b := by
    intro a b ha hya hyb
    have hcop15 : Nat.Coprime a 15 :=
      Nat.Coprime.coprime_dvd_right (by decide : 15 ∣ 30) ha
    simp only [gadgetOddParts, mem_insert, mem_singleton] at hya hyb
    have ha_y : a ∣ y := by
      rcases hya with hy | hy | hy | hy
      · rw [hy]
      · rw [hy]; exact dvd_mul_left a 3
      · rw [hy]; exact dvd_mul_left a 5
      · rw [hy]; exact dvd_mul_left a 15
    have hy_15b : y ∣ 15 * b := by
      rcases hyb with hy | hy | hy | hy
      · rw [hy]; exact dvd_mul_left b 15
      · rw [hy]; exact ⟨5, by ring⟩
      · rw [hy]; exact ⟨3, by ring⟩
      · rw [hy]
    exact hcop15.dvd_of_dvd_mul_left (dvd_trans ha_y hy_15b)
  exact hne (Nat.dvd_antisymm (hdvd hc₁ hy₁ hy₂) (hdvd hc₂ hy₂ hy₁))

/-- Package a valid Form A parameter `x` as a `BinarySwitchGadget n`. -/
def formAGadget (n x : ℕ) (hlo : n < 15 * x) (hhi : 12 * x ≤ n) (hcop : Nat.Coprime x 30) :
    BinarySwitchGadget n where
  state0 := formA0 x
  state1 := formA1 x
  oddParts := gadgetOddParts x
  state0_subset := formA0_subset_Ioc hlo hhi
  state1_subset := formA1_subset_Ioc hlo hhi
  oddParts_odd := by
    intro u hu
    have hox : Odd x := odd_of_coprime_30 hcop
    simp only [gadgetOddParts, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hox
    · exact Odd.mul (by decide) hox
    · exact Odd.mul (by decide) hox
    · exact Odd.mul (by decide) hox
  state0_oddPart := by
    intro b hb
    have hox : Odd x := odd_of_coprime_30 hcop
    simp only [formA0, mem_insert, mem_singleton] at hb
    simp only [gadgetOddParts, mem_insert, mem_singleton]
    rcases hb with rfl | rfl
    · right; right; right
      have h15 : 15 * x = 2 ^ 0 * (15 * x) := by ring
      conv_lhs => rw [h15]
      exact oddPart_two_pow_mul (Odd.mul (by decide) hox)
    · left
      have h16 : 16 * x = 2 ^ 4 * x := by ring
      conv_lhs => rw [h16]
      exact oddPart_two_pow_mul hox
  state1_oddPart := by
    intro b hb
    have hox : Odd x := odd_of_coprime_30 hcop
    simp only [formA1, mem_insert, mem_singleton] at hb
    simp only [gadgetOddParts, mem_insert, mem_singleton]
    rcases hb with rfl | rfl
    · right; right; left
      have h20 : 20 * x = 2 ^ 2 * (5 * x) := by ring
      conv_lhs => rw [h20]
      exact oddPart_two_pow_mul (Odd.mul (by decide) hox)
    · right; left
      have h24 : 24 * x = 2 ^ 3 * (3 * x) := by ring
      conv_lhs => rw [h24]
      exact oddPart_two_pow_mul (Odd.mul (by decide) hox)
  prod_ratio := formA_prod_ratio (Odd.pos (odd_of_coprime_30 hcop))

/-! ### Section 4: Form B (`{3, 5}`-Smooth Absorber) -/

/-- State 0 of the Form B `{3, 5}`-smooth absorber gadget. -/
def formB0 (n x : ℕ) : Finset ℕ := {lift2 n x, lift2 n (15 * x)}

/-- State 1 of the Form B `{3, 5}`-smooth absorber gadget. -/
def formB1 (n x : ℕ) : Finset ℕ := {lift2 n (3 * x), lift2 n (5 * x)}

lemma formB_exp_ge_four {n x : ℕ} (hx_pos : 0 < x) (h15 : 15 * x ≤ 2 * n)
    (hlo : 16 * n < 15 * lift2 n x) : 4 ≤ lift2_exp n x := by
  have hn_pos : 0 < n := by omega
  have hmul : 16 * n < 2 ^ lift2_exp n x * (2 * n) := by
    calc
      16 * n < 15 * (2 ^ lift2_exp n x * x) := hlo
      _ = 2 ^ lift2_exp n x * (15 * x) := by ring
      _ ≤ 2 ^ lift2_exp n x * (2 * n) := Nat.mul_le_mul_left _ h15
  have hpow : 8 < 2 ^ lift2_exp n x := by
    have : 8 * (2 * n) < 2 ^ lift2_exp n x * (2 * n) := by linarith
    exact Nat.lt_of_mul_lt_mul_right this
  by_contra hlt
  push Not at hlt
  have hle : 2 ^ lift2_exp n x ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma formB_exponents {n x : ℕ} (hx_pos : 0 < x) (h15 : 15 * x ≤ 2 * n)
    (hlo : 16 * n < 15 * lift2 n x) (hhi : 3 * lift2 n x ≤ 4 * n) :
    lift2_exp n (15 * x) = lift2_exp n x - 4 ∧
    lift2_exp n (3 * x) = lift2_exp n x - 1 ∧
    lift2_exp n (5 * x) = lift2_exp n x - 2 := by
  set a := lift2_exp n x with ha_def
  have ha4 : 4 ≤ a := formB_exp_ge_four hx_pos h15 hlo
  have hbx : n < 2 ^ a * x ∧ 2 ^ a * x ≤ 2 * n := lift2_bounds hx_pos (by omega)
  have hpow4 : 2 ^ a = 16 * 2 ^ (a - 4) := by
    have : a = 4 + (a - 4) := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  have hpow1 : 2 ^ a = 2 * 2 ^ (a - 1) := by
    have : a = 1 + (a - 1) := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  have hpow2 : 2 ^ a = 4 * 2 ^ (a - 2) := by
    have : a = 2 + (a - 2) := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  have h15_eq : lift2_exp n (15 * x) = a - 4 := by
    apply lift2_exp_unique (by omega)
    · have : 16 * (2 ^ (a - 4) * (15 * x)) = 15 * lift2 n x := by
        unfold lift2; rw [← ha_def, hpow4]; ring
      omega
    · have : 16 * (2 ^ (a - 4) * (15 * x)) = 15 * (2 ^ a * x) := by
        rw [hpow4]; ring
      omega
  have h3_eq : lift2_exp n (3 * x) = a - 1 := by
    apply lift2_exp_unique (by omega)
    · have : 2 * (2 ^ (a - 1) * (3 * x)) = 3 * (2 ^ a * x) := by
        rw [hpow1]; ring
      omega
    · have : 2 * (2 ^ (a - 1) * (3 * x)) = 3 * lift2 n x := by
        unfold lift2; rw [← ha_def, hpow1]; ring
      omega
  have h5_eq : lift2_exp n (5 * x) = a - 2 := by
    apply lift2_exp_unique (by omega)
    · have : 4 * (2 ^ (a - 2) * (5 * x)) = 5 * (2 ^ a * x) := by
        rw [hpow2]; ring
      omega
    · have : 4 * (2 ^ (a - 2) * (5 * x)) = 5 * lift2 n x := by
        unfold lift2; rw [← ha_def, hpow2]; ring
      omega
  exact ⟨h15_eq, h3_eq, h5_eq⟩

lemma formB_prod_ratio {n x : ℕ} (hx : Odd x) (h15 : 15 * x ≤ 2 * n)
    (hlo : 16 * n < 15 * lift2 n x) (hhi : 3 * lift2 n x ≤ 4 * n) :
    ∏ b ∈ formB1 n x, b = 2 * ∏ b ∈ formB0 n x, b := by
  have hx_pos : 0 < x := Odd.pos hx
  have ha4 : 4 ≤ lift2_exp n x := formB_exp_ge_four hx_pos h15 hlo
  obtain ⟨h15e, h3e, h5e⟩ := formB_exponents hx_pos h15 hlo hhi
  have hne0 : lift2 n x ≠ lift2 n (15 * x) := by
    intro h
    have := lift2_injOn hx (Odd.mul (by decide) hx) h
    omega
  have hne1 : lift2 n (3 * x) ≠ lift2 n (5 * x) := by
    intro h
    have := lift2_injOn (Odd.mul (by decide) hx) (Odd.mul (by decide) hx) h
    omega
  rw [formB0, formB1, prod_pair hne0, prod_pair hne1]
  unfold lift2
  rw [h15e, h3e, h5e]
  set a := lift2_exp n x
  have hmul0 : 2 ^ a * 2 ^ (a - 4) = 2 ^ (2 * a - 4) := by
    rw [← pow_add]; congr 1; omega
  have hmul1 : 2 ^ (a - 1) * 2 ^ (a - 2) = 2 * 2 ^ (2 * a - 4) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  calc
    (2 ^ (a - 1) * (3 * x)) * (2 ^ (a - 2) * (5 * x))
        = (2 ^ (a - 1) * 2 ^ (a - 2)) * (15 * x * x) := by ring
    _ = (2 * 2 ^ (2 * a - 4)) * (15 * x * x) := by rw [hmul1]
    _ = 2 * ((2 ^ a * 2 ^ (a - 4)) * (15 * x * x)) := by rw [hmul0]; ring
    _ = 2 * ((2 ^ a * x) * (2 ^ (a - 4) * (15 * x))) := by ring

lemma formB_oddParts_disjoint_three_five {j₁ k₁ j₂ k₂ : ℕ}
    (hne : (j₁, k₁) ≠ (j₂, k₂)) :
    Disjoint (gadgetOddParts (3 ^ (2 * j₁) * 5 ^ (2 * k₁)))
      (gadgetOddParts (3 ^ (2 * j₂) * 5 ^ (2 * k₂))) := by
  have hrecover : ∀ (j k y : ℕ), y ∈ gadgetOddParts (3 ^ (2 * j) * 5 ^ (2 * k)) →
      y.factorization 3 / 2 = j ∧ y.factorization 5 / 2 = k := by
    intro j k y hy
    have hfac_jk : ∀ a b : ℕ,
        (3 ^ (2 * j + a) * 5 ^ (2 * k + b)).factorization 3 = 2 * j + a ∧
        (3 ^ (2 * j + a) * 5 ^ (2 * k + b)).factorization 5 = 2 * k + b := by
      intro a b
      constructor
      · rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
        simp
      · rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow (by decide), Nat.Prime.factorization_pow (by decide)]
        simp
    simp only [gadgetOddParts, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · have h0 := hfac_jk 0 0
      simp only [add_zero] at h0
      rw [h0.1, h0.2]; omega
    · have hEq : 3 * (3 ^ (2 * j) * 5 ^ (2 * k)) = 3 ^ (2 * j + 1) * 5 ^ (2 * k + 0) := by
        rw [add_zero, pow_succ]; ring
      have h1 := hfac_jk 1 0
      rw [hEq, h1.1, h1.2]; omega
    · have hEq : 5 * (3 ^ (2 * j) * 5 ^ (2 * k)) = 3 ^ (2 * j + 0) * 5 ^ (2 * k + 1) := by
        rw [add_zero, pow_succ]; ring
      have h2 := hfac_jk 0 1
      rw [hEq, h2.1, h2.2]; omega
    · have hEq : 15 * (3 ^ (2 * j) * 5 ^ (2 * k)) = 3 ^ (2 * j + 1) * 5 ^ (2 * k + 1) := by
        rw [pow_succ, pow_succ]; ring
      have h3 := hfac_jk 1 1
      rw [hEq, h3.1, h3.2]; omega
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨hj₁, hk₁⟩ := hrecover j₁ k₁ y hy₁
  obtain ⟨hj₂, hk₂⟩ := hrecover j₂ k₂ y hy₂
  exact hne (Prod.ext (hj₁.symm.trans hj₂) (hk₁.symm.trans hk₂))

/-- Package a valid Form B parameter `x` as a `BinarySwitchGadget n`. -/
def formBGadget (n x : ℕ) (hn : 1 ≤ n) (hx : Odd x) (h15 : 15 * x ≤ 2 * n)
    (hlo : 16 * n < 15 * lift2 n x) (hhi : 3 * lift2 n x ≤ 4 * n) :
    BinarySwitchGadget n where
  state0 := formB0 n x
  state1 := formB1 n x
  oddParts := gadgetOddParts x
  state0_subset := by
    intro b hb
    simp only [formB0, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact lift2_mem_Ioc hn hx (by omega)
    · exact lift2_mem_Ioc hn (Odd.mul (by decide) hx) h15
  state1_subset := by
    intro b hb
    simp only [formB1, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact lift2_mem_Ioc hn (Odd.mul (by decide) hx) (by omega)
    · exact lift2_mem_Ioc hn (Odd.mul (by decide) hx) (by omega)
  oddParts_odd := by
    intro u hu
    simp only [gadgetOddParts, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hx
    · exact Odd.mul (by decide) hx
    · exact Odd.mul (by decide) hx
    · exact Odd.mul (by decide) hx
  state0_oddPart := by
    intro b hb
    simp only [formB0, mem_insert, mem_singleton] at hb
    simp only [gadgetOddParts, mem_insert, mem_singleton]
    rcases hb with rfl | rfl
    · left; exact oddPart_lift2 n hx
    · right; right; right; exact oddPart_lift2 n (Odd.mul (by decide) hx)
  state1_oddPart := by
    intro b hb
    simp only [formB1, mem_insert, mem_singleton] at hb
    simp only [gadgetOddParts, mem_insert, mem_singleton]
    rcases hb with rfl | rfl
    · right; left; exact oddPart_lift2 n (Odd.mul (by decide) hx)
    · right; right; left; exact oddPart_lift2 n (Odd.mul (by decide) hx)
  prod_ratio := formB_prod_ratio hx h15 hlo hhi

/-- In any block of 6 consecutive powers `9^i * u` (with `9^5 * u ≤ 2 * n`), at least one
lands in `(16n/15, 4n/3]` after `lift2`, guaranteeing `Θ((log n)^2)` Form B gadgets. -/
lemma exists_formB_in_six_steps {n u : ℕ} (hu_pos : 0 < u) (hbound : 9 ^ 5 * u ≤ 2 * n) :
    ∃ i < 6, 16 * n < 15 * lift2 n (9 ^ i * u) ∧ 3 * lift2 n (9 ^ i * u) ≤ 4 * n := by
  have step_rel : ∀ i < 5,
      (9 * lift2 n (9 ^ i * u) ≤ 16 * n →
        8 * lift2 n (9 ^ (i + 1) * u) = 9 * lift2 n (9 ^ i * u)) ∧
      (16 * n < 9 * lift2 n (9 ^ i * u) →
        16 * lift2 n (9 ^ (i + 1) * u) = 9 * lift2 n (9 ^ i * u)) := by
    intro i hi
    have h9i_le : 9 ^ i * u ≤ 2 * n := by
      calc
        9 ^ i * u ≤ 9 ^ 5 * u := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ 2 * n := hbound
    have h9i1_le : 9 ^ (i + 1) * u ≤ 2 * n := by
      calc
        9 ^ (i + 1) * u ≤ 9 ^ 5 * u :=
          Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ 2 * n := hbound
    have hbi := lift2_bounds (by positivity : 0 < 9 ^ i * u) h9i_le
    set a := lift2_exp n (9 ^ i * u)
    have h9eq : 9 ^ (i + 1) * u = 9 * (9 ^ i * u) := by rw [pow_succ']; ring
    constructor
    · intro hle16
      have ha3 : 3 ≤ a := by
        have hmul : 8 * n < 2 ^ a * (9 ^ (i + 1) * u) := by
          rw [h9eq]; unfold lift2 at hbi; linarith
        have : 8 * n < 2 ^ a * (2 * n) := lt_of_lt_of_le hmul (Nat.mul_le_mul_left _ h9i1_le)
        have hn_pos : 0 < n := by omega
        have h4 : 4 < 2 ^ a := by
          have : 4 * (2 * n) < 2 ^ a * (2 * n) := by linarith
          exact Nat.lt_of_mul_lt_mul_right this
        by_contra hlt; push Not at hlt
        have : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hpow3 : 2 ^ a = 8 * 2 ^ (a - 3) := by
        have : a = 3 + (a - 3) := by omega
        conv_lhs => rw [this, pow_add]; norm_num
      have hexp : lift2_exp n (9 ^ (i + 1) * u) = a - 3 := by
        apply lift2_exp_unique (by positivity)
        · have : 8 * (2 ^ (a - 3) * (9 ^ (i + 1) * u)) = 9 * lift2 n (9 ^ i * u) := by
            rw [h9eq]; unfold lift2; rw [hpow3]; ring
          omega
        · have : 8 * (2 ^ (a - 3) * (9 ^ (i + 1) * u)) = 9 * lift2 n (9 ^ i * u) := by
            rw [h9eq]; unfold lift2; rw [hpow3]; ring
          omega
      unfold lift2
      rw [hexp, h9eq, hpow3]
      ring
    · intro hgt16
      have ha4 : 4 ≤ a := by
        have hmul : 16 * n < 2 ^ a * (9 ^ (i + 1) * u) := by
          rw [h9eq]; unfold lift2 at hgt16; linarith
        have : 16 * n < 2 ^ a * (2 * n) := lt_of_lt_of_le hmul (Nat.mul_le_mul_left _ h9i1_le)
        have hn_pos : 0 < n := by omega
        have h8 : 8 < 2 ^ a := by
          have : 8 * (2 * n) < 2 ^ a * (2 * n) := by linarith
          exact Nat.lt_of_mul_lt_mul_right this
        by_contra hlt; push Not at hlt
        have : 2 ^ a ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hpow4 : 2 ^ a = 16 * 2 ^ (a - 4) := by
        have : a = 4 + (a - 4) := by omega
        conv_lhs => rw [this, pow_add]; norm_num
      have hexp : lift2_exp n (9 ^ (i + 1) * u) = a - 4 := by
        apply lift2_exp_unique (by positivity)
        · have : 16 * (2 ^ (a - 4) * (9 ^ (i + 1) * u)) = 9 * lift2 n (9 ^ i * u) := by
            rw [h9eq]; unfold lift2; rw [hpow4]; ring
          omega
        · have : 16 * (2 ^ (a - 4) * (9 ^ (i + 1) * u)) = 9 * lift2 n (9 ^ i * u) := by
            rw [h9eq]; unfold lift2; rw [hpow4]; ring
          omega
      unfold lift2
      rw [hexp, h9eq, hpow4]
      ring
  have hb_all : ∀ i < 6, n < lift2 n (9 ^ i * u) ∧ lift2 n (9 ^ i * u) ≤ 2 * n := by
    intro i hi
    exact lift2_bounds (by positivity) (by
      calc 9 ^ i * u ≤ 9 ^ 5 * u := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ 2 * n := hbound)
  by_contra hnone
  push Not at hnone
  -- Any b_i ≤ 16n/15 jumps in one step directly into (16n/15, 4n/3], so 4n < 3 b_i for i < 5.
  have hgt43 : ∀ i < 5, 4 * n < 3 * lift2 n (9 ^ i * u) := by
    intro i hi
    by_contra hle
    have h15 : 15 * lift2 n (9 ^ i * u) ≤ 16 * n := by
      by_contra h15'
      have := hnone i (by omega) (by omega)
      omega
    have hbi := hb_all i (by omega)
    have hstep := (step_rel i hi).1 (by omega)
    have hnext := hnone (i + 1) (by omega) (by omega)
    omega
  -- Any b_i > 16n/9 (i < 4) wraps to b_{i+1} ≤ 9n/8 < 4n/3, contradicting hgt43 (i+1).
  have hle169 : ∀ i < 4, 9 * lift2 n (9 ^ i * u) ≤ 16 * n := by
    intro i hi
    by_contra hgt
    have hbi := hb_all i (by omega)
    have hstep := (step_rel i (by omega)).2 (by omega)
    have hnext := hgt43 (i + 1) (by omega)
    omega
  have e0 := (step_rel 0 (by omega)).1 (hle169 0 (by omega))
  have e1 := (step_rel 1 (by omega)).1 (hle169 1 (by omega))
  have e2 := (step_rel 2 (by omega)).1 (hle169 2 (by omega))
  have h0_lo := hgt43 0 (by omega)
  have h3_hi := hle169 3 (by omega)
  norm_num at e0 e1 e2 h0_lo h3_hi
  omega

/-! ### Section 5: Composite Odd Split and Exact Zero-Remainder Theorem -/

/-- Replacing `lift2 n (u₁ * u₂)` by `{lift2 n u₁, lift2 n u₂}` burns
`Δ₂ ∈ [Nat.log 2 n, Nat.log 2 (2 * n) + 1]` copies of `2`. -/
lemma composite_odd_split {n u₁ u₂ : ℕ} (hu₁ : 1 < u₁) (hu₂ : 1 < u₂)
    (hprod : u₁ * u₂ ≤ 2 * n) :
    let Δ₂ := lift2_exp n u₁ + lift2_exp n u₂ - lift2_exp n (u₁ * u₂)
    lift2_exp n (u₁ * u₂) ≤ lift2_exp n u₁ + lift2_exp n u₂ ∧
    lift2 n u₁ * lift2 n u₂ = 2 ^ Δ₂ * lift2 n (u₁ * u₂) ∧
    Nat.log 2 n ≤ Δ₂ ∧
    Δ₂ ≤ Nat.log 2 (2 * n) + 1 := by
  have hn2 : 2 ≤ n := by nlinarith
  have hu₁_le : u₁ ≤ 2 * n := le_trans (Nat.le_mul_of_pos_right u₁ (by omega)) hprod
  have hu₂_le : u₂ ≤ 2 * n := le_trans (Nat.le_mul_of_pos_left u₂ (by omega)) hprod
  have hb₁ := lift2_bounds (by omega : 0 < u₁) hu₁_le
  have hb₂ := lift2_bounds (by omega : 0 < u₂) hu₂_le
  have hbp := lift2_bounds (by positivity : 0 < u₁ * u₂) hprod
  have hmul_gt : n * n < lift2 n u₁ * lift2 n u₂ := Nat.mul_lt_mul'' hb₁.1 hb₂.1
  have hmul_le : lift2 n u₁ * lift2 n u₂ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hb₁.2 hb₂.2
  have hexp_le : lift2_exp n (u₁ * u₂) ≤ lift2_exp n u₁ + lift2_exp n u₂ := by
    by_contra hlt
    push Not at hlt
    have hpow : 2 ^ (lift2_exp n u₁ + lift2_exp n u₂) < 2 ^ lift2_exp n (u₁ * u₂) :=
      Nat.pow_lt_pow_right (by decide) hlt
    have hlt_prod : lift2 n u₁ * lift2 n u₂ < lift2 n (u₁ * u₂) := by
      unfold lift2
      have : (2 ^ lift2_exp n u₁ * u₁) * (2 ^ lift2_exp n u₂ * u₂) =
          2 ^ (lift2_exp n u₁ + lift2_exp n u₂) * (u₁ * u₂) := by rw [pow_add]; ring
      rw [this]
      exact Nat.mul_lt_mul_of_pos_right hpow (by positivity)
    nlinarith
  set Δ₂ := lift2_exp n u₁ + lift2_exp n u₂ - lift2_exp n (u₁ * u₂)
  have hprod_eq : lift2 n u₁ * lift2 n u₂ = 2 ^ Δ₂ * lift2 n (u₁ * u₂) := by
    unfold lift2
    have hsum : Δ₂ + lift2_exp n (u₁ * u₂) = lift2_exp n u₁ + lift2_exp n u₂ :=
      Nat.sub_add_cancel hexp_le
    calc
      (2 ^ lift2_exp n u₁ * u₁) * (2 ^ lift2_exp n u₂ * u₂)
          = 2 ^ (lift2_exp n u₁ + lift2_exp n u₂) * (u₁ * u₂) := by rw [pow_add]; ring
      _ = 2 ^ (Δ₂ + lift2_exp n (u₁ * u₂)) * (u₁ * u₂) := by rw [hsum]
      _ = 2 ^ Δ₂ * (2 ^ lift2_exp n (u₁ * u₂) * (u₁ * u₂)) := by rw [pow_add]; ring
  have hlo : Nat.log 2 n ≤ Δ₂ := by
    have h1 : n * n < 2 ^ Δ₂ * (2 * n) := by
      calc
        n * n < lift2 n u₁ * lift2 n u₂ := hmul_gt
        _ = 2 ^ Δ₂ * lift2 n (u₁ * u₂) := hprod_eq
        _ ≤ 2 ^ Δ₂ * (2 * n) := Nat.mul_le_mul_left _ hbp.2
    have h2 : n < 2 ^ (Δ₂ + 1) := by
      have : n * n < 2 ^ (Δ₂ + 1) * n := by
        rw [pow_succ]; linarith
      exact Nat.lt_of_mul_lt_mul_right this
    by_contra hlt
    push Not at hlt
    have h3 : 2 ^ (Δ₂ + 1) ≤ 2 ^ Nat.log 2 n :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    omega
  have hhi : Δ₂ ≤ Nat.log 2 (2 * n) + 1 := by
    have h1 : 2 ^ Δ₂ * n < 4 * n * n := by
      calc
        2 ^ Δ₂ * n < 2 ^ Δ₂ * lift2 n (u₁ * u₂) :=
          Nat.mul_lt_mul_of_pos_left hbp.1 (by positivity)
        _ = lift2 n u₁ * lift2 n u₂ := hprod_eq.symm
        _ ≤ (2 * n) * (2 * n) := hmul_le
        _ = 4 * n * n := by ring
    have h2 : 2 ^ Δ₂ < 4 * n := Nat.lt_of_mul_lt_mul_right (by linarith : 2 ^ Δ₂ * n < (4 * n) * n)
    by_contra hgt
    push Not at hgt
    have h3 : 2 ^ (Nat.log 2 (2 * n) + 2) ≤ 2 ^ Δ₂ :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 * n < 2 ^ (Nat.log 2 (2 * n) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (2 * n)
    rw [pow_succ] at h3
    omega
  exact ⟨hexp_le, hprod_eq, hlo, hhi⟩

/-- Flipping `d ≤ G.card` disjoint binary switch gadgets yields exact `2^d` multiplication with
full disjointness from both `U_odd` and a forbidden set `F`. -/
theorem exact_prod_of_odd_packing_base {ι : Type*} [DecidableEq ι]
    {n d : ℕ} (hn : 1 ≤ n)
    (G : Finset ι) (g : ι → BinarySwitchGadget n)
    (hg_disj : Set.Pairwise (G : Set ι) (fun i j => Disjoint (g i).oddParts (g j).oddParts))
    (U_odd F_odd : Finset ℕ)
    (hU_odd : ∀ u ∈ U_odd, Odd u)
    (hU_le : ∀ u ∈ U_odd, u ≤ 2 * n)
    (hU_disj_G : ∀ i ∈ G, Disjoint U_odd (g i).oddParts)
    (hU_disj_F : Disjoint U_odd F_odd)
    (hG_disj_F : ∀ i ∈ G, Disjoint (g i).oddParts F_odd)
    (hd : d ≤ G.card) :
    ∃ T₂ : Finset ℕ,
      T₂ ⊆ Finset.Ioc n (2 * n) ∧
      Disjoint (T₂.image oddPart) F_odd ∧
      ∏ b ∈ T₂, b =
        2 ^ (d + ∑ u ∈ U_odd, lift2_exp n u) *
          (∏ u ∈ U_odd, u) *
          (∏ i ∈ G, ∏ b ∈ (g i).state0, b) := by
  obtain ⟨S, hSG, hScard⟩ := Finset.exists_subset_card_eq hd
  let stateSet : ι → Finset ℕ := fun i => (g i).state (decide (i ∈ S))
  let T_G : Finset ℕ := G.biUnion stateSet
  let T_U : Finset ℕ := U_odd.image (lift2 n)
  refine ⟨T_U ∪ T_G, ?_, ?_, ?_⟩
  · refine Finset.union_subset ?_ ?_
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨u, hu, rfl⟩
      exact lift2_mem_Ioc hn (hU_odd u hu) (hU_le u hu)
    · intro b hb
      rcases Finset.mem_biUnion.mp hb with ⟨i, hi, hbi⟩
      exact (g i).state_subset _ hbi
  · rw [Finset.image_union, Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_left]
      intro v hv hvF
      rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨u, hu, rfl⟩
      rw [oddPart_lift2 n (hU_odd u hu)] at hvF
      exact Finset.disjoint_left.mp hU_disj_F hu hvF
    · rw [Finset.disjoint_left]
      intro v hv hvF
      rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
      rcases Finset.mem_biUnion.mp hb with ⟨i, hi, hbi⟩
      have hmem : oddPart b ∈ (g i).oddParts := (g i).state_oddPart _ hbi
      exact Finset.disjoint_left.mp (hG_disj_F i hi) hmem hvF
  · have hUG_disj : Disjoint T_U T_G := by
      rw [Finset.disjoint_left]
      intro b hbU hbG
      rcases Finset.mem_image.mp hbU with ⟨u, hu, rfl⟩
      rcases Finset.mem_biUnion.mp hbG with ⟨i, hi, hbi⟩
      have hmem : oddPart (lift2 n u) ∈ (g i).oddParts := (g i).state_oddPart _ hbi
      rw [oddPart_lift2 n (hU_odd u hu)] at hmem
      exact Finset.disjoint_left.mp (hU_disj_G i hi) hu hmem
    have hG_pair : Set.Pairwise (G : Set ι) (fun i j => Disjoint (stateSet i) (stateSet j)) := by
      intro i hi j hj hij
      rw [Finset.disjoint_left]
      intro b hbi hbj
      exact Finset.disjoint_left.mp (hg_disj hi hj hij)
        ((g i).state_oddPart _ hbi) ((g j).state_oddPart _ hbj)
    rw [Finset.prod_union hUG_disj, Finset.prod_biUnion hG_pair]
    have hprod_U : ∏ b ∈ T_U, b = 2 ^ (∑ u ∈ U_odd, lift2_exp n u) * ∏ u ∈ U_odd, u := by
      rw [Finset.prod_image (fun u₁ hu₁ u₂ hu₂ h => lift2_injOn (hU_odd u₁ hu₁) (hU_odd u₂ hu₂) h)]
      unfold lift2
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hprod_G : ∏ i ∈ G, ∏ b ∈ stateSet i, b =
        2 ^ d * ∏ i ∈ G, ∏ b ∈ (g i).state0, b := by
      have hterm : ∀ i ∈ G, ∏ b ∈ stateSet i, b =
          (if i ∈ S then 2 else 1) * ∏ b ∈ (g i).state0, b := by
        intro i _
        simpa [stateSet] using (g i).prod_state (decide (i ∈ S))
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hfilter : G.filter (fun i => i ∈ S) = S := by
        ext i
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hi => hSG hi
      rw [hfilter, hScard]
    rw [hprod_U, hprod_G, pow_add]
    ring

/-- **Theorem 2.2 (Exact Zero-Remainder Packing with Composite Odd Splits):**
Given an odd packing `U_odd` with an excess `e₂` of copies of `2`, a pool `G` of at least
`M = Nat.log 2 (2 * n) + 1` pairwise-disjoint binary switch gadgets, and a subset `S_split ⊆ U_odd`
of composite odd integers whose split halves `(u₁ u, u₂ u)` are pairwise distinct, odd, `> 1`,
and disjoint from `U_odd`, `G`, and `F_odd`, with `S_split.card * Nat.log 2 n ≥ e₂ - M`,
we obtain `T₂ ⊆ Finset.Ioc n (2 * n)` disjoint in odd parts from `F_odd` with **exact** product
`2 ^ (e₂ + ∑ u ∈ U_odd, lift2_exp n u) * (∏ u ∈ U_odd, u) * (∏ i ∈ G, ∏ b ∈ (g i).state0, b)`. -/
theorem exact_prod_of_odd_packing {ι : Type*} [DecidableEq ι]
    {n : ℕ} (hn : 1 ≤ n)
    (G : Finset ι) (g : ι → BinarySwitchGadget n)
    (hg_disj : Set.Pairwise (G : Set ι) (fun i j => Disjoint (g i).oddParts (g j).oddParts))
    (hG_card : Nat.log 2 (2 * n) + 1 ≤ G.card)
    (F_odd : Finset ℕ)
    (hG_disj_F : ∀ i ∈ G, Disjoint (g i).oddParts F_odd)
    (u₁ u₂ : ℕ → ℕ)
    (U_odd S_split : Finset ℕ) (e₂ : ℕ)
    (hSU : S_split ⊆ U_odd)
    (hU_odd : ∀ u ∈ U_odd, Odd u)
    (hU_le : ∀ u ∈ U_odd, u ≤ 2 * n)
    (hU_disj_G : ∀ i ∈ G, Disjoint U_odd (g i).oddParts)
    (hU_disj_F : Disjoint U_odd F_odd)
    (hsplit_prod : ∀ u ∈ S_split, u₁ u * u₂ u = u)
    (hsplit_gt : ∀ u ∈ S_split, 1 < u₁ u ∧ 1 < u₂ u)
    (hsplit_odd : ∀ u ∈ S_split, Odd (u₁ u) ∧ Odd (u₂ u))
    (hsplit_ne : ∀ u ∈ S_split, u₁ u ≠ u₂ u)
    (hsplit_disj_U : ∀ u ∈ S_split, u₁ u ∉ U_odd ∧ u₂ u ∉ U_odd)
    (hsplit_disj_G : ∀ u ∈ S_split, ∀ i ∈ G, u₁ u ∉ (g i).oddParts ∧ u₂ u ∉ (g i).oddParts)
    (hsplit_disj_F : ∀ u ∈ S_split, u₁ u ∉ F_odd ∧ u₂ u ∉ F_odd)
    (hsplit_pair : Set.Pairwise (S_split : Set ℕ)
      (fun x y => Disjoint ({u₁ x, u₂ x} : Finset ℕ) ({u₁ y, u₂ y} : Finset ℕ)))
    (hcap : e₂ - (Nat.log 2 (2 * n) + 1) ≤ S_split.card * Nat.log 2 n) :
    ∃ T₂ : Finset ℕ,
      T₂ ⊆ Finset.Ioc n (2 * n) ∧
      Disjoint (T₂.image oddPart) F_odd ∧
      ∏ b ∈ T₂, b =
        2 ^ (e₂ + ∑ u ∈ U_odd, lift2_exp n u) *
          (∏ u ∈ U_odd, u) *
          (∏ i ∈ G, ∏ b ∈ (g i).state0, b) := by
  induction hcard : S_split.card generalizing S_split U_odd e₂ with
  | zero =>
    have he₂ : e₂ ≤ G.card := by
      rw [hcard, zero_mul] at hcap
      omega
    exact exact_prod_of_odd_packing_base hn G g hg_disj U_odd F_odd
      hU_odd hU_le hU_disj_G hU_disj_F hG_disj_F he₂
  | succ k ih =>
    by_cases he_small : e₂ ≤ Nat.log 2 (2 * n) + 1
    · exact exact_prod_of_odd_packing_base hn G g hg_disj U_odd F_odd
        hU_odd hU_le hU_disj_G hU_disj_F hG_disj_F (le_trans he_small hG_card)
    · have hne : S_split.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hwS⟩ := hne
      have hwU : w ∈ U_odd := hSU hwS
      obtain ⟨hgt1, hgt2⟩ := hsplit_gt w hwS
      obtain ⟨hodd1, hodd2⟩ := hsplit_odd w hwS
      have hprod_w : u₁ w * u₂ w = w := hsplit_prod w hwS
      have hprod_le : u₁ w * u₂ w ≤ 2 * n := by rw [hprod_w]; exact hU_le w hwU
      have hsp := composite_odd_split hgt1 hgt2 hprod_le
      set Δ₂ := lift2_exp n (u₁ w) + lift2_exp n (u₂ w) - lift2_exp n (u₁ w * u₂ w)
      have hexp_le : lift2_exp n w ≤ lift2_exp n (u₁ w) + lift2_exp n (u₂ w) := by
        simpa [hprod_w] using hsp.1
      have hΔ_lo : Nat.log 2 n ≤ Δ₂ := hsp.2.2.1
      have hΔ_hi : Δ₂ ≤ Nat.log 2 (2 * n) + 1 := hsp.2.2.2
      have hΔ_le_e₂ : Δ₂ ≤ e₂ := by omega
      let U' : Finset ℕ := insert (u₁ w) (insert (u₂ w) (U_odd.erase w))
      let S' : Finset ℕ := S_split.erase w
      have hS'_card : S'.card = k := by
        rw [Finset.card_erase_of_mem hwS, hcard]; omega
      have hS'U' : S' ⊆ U' := by
        intro x hx
        have hxS : x ∈ S_split := Finset.mem_of_mem_erase hx
        have hxw : x ≠ w := Finset.ne_of_mem_erase hx
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxw, hSU hxS⟩))
      have hU'_odd : ∀ u ∈ U', Odd u := by
        intro u hu
        simp only [U', mem_insert, mem_erase] at hu
        rcases hu with rfl | rfl | ⟨_, huU⟩
        · exact hodd1
        · exact hodd2
        · exact hU_odd u huU
      have hU'_le : ∀ u ∈ U', u ≤ 2 * n := by
        intro u hu
        simp only [U', mem_insert, mem_erase] at hu
        rcases hu with rfl | rfl | ⟨_, huU⟩
        · exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) hprod_le
        · exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) hprod_le
        · exact hU_le u huU
      have hU'_disj_G : ∀ i ∈ G, Disjoint U' (g i).oddParts := by
        intro i hi
        rw [Finset.disjoint_left]
        intro u hu hgi
        simp only [U', mem_insert, mem_erase] at hu
        rcases hu with rfl | rfl | ⟨_, huU⟩
        · exact (hsplit_disj_G w hwS i hi).1 hgi
        · exact (hsplit_disj_G w hwS i hi).2 hgi
        · exact Finset.disjoint_left.mp (hU_disj_G i hi) huU hgi
      have hU'_disj_F : Disjoint U' F_odd := by
        rw [Finset.disjoint_left]
        intro u hu hF
        simp only [U', mem_insert, mem_erase] at hu
        rcases hu with rfl | rfl | ⟨_, huU⟩
        · exact (hsplit_disj_F w hwS).1 hF
        · exact (hsplit_disj_F w hwS).2 hF
        · exact Finset.disjoint_left.mp hU_disj_F huU hF
      have hS'_disj_U' : ∀ u ∈ S', u₁ u ∉ U' ∧ u₂ u ∉ U' := by
        intro u hu
        have huS : u ∈ S_split := Finset.mem_of_mem_erase hu
        have huw : u ≠ w := Finset.ne_of_mem_erase hu
        have hdisj := hsplit_pair huS hwS huw
        have hnotU := hsplit_disj_U u huS
        constructor
        · intro hmem
          simp only [U', mem_insert, mem_erase] at hmem
          rcases hmem with h1 | h2 | ⟨_, h3⟩
          · exact (Finset.disjoint_left.mp hdisj) (show u₁ u ∈ ({u₁ u, u₂ u} : Finset ℕ) by simp)
              (show u₁ u ∈ ({u₁ w, u₂ w} : Finset ℕ) by simp [h1])
          · exact (Finset.disjoint_left.mp hdisj) (show u₁ u ∈ ({u₁ u, u₂ u} : Finset ℕ) by simp)
              (show u₁ u ∈ ({u₁ w, u₂ w} : Finset ℕ) by simp [h2])
          · exact hnotU.1 h3
        · intro hmem
          simp only [U', mem_insert, mem_erase] at hmem
          rcases hmem with h1 | h2 | ⟨_, h3⟩
          · exact (Finset.disjoint_left.mp hdisj) (show u₂ u ∈ ({u₁ u, u₂ u} : Finset ℕ) by simp)
              (show u₂ u ∈ ({u₁ w, u₂ w} : Finset ℕ) by simp [h1])
          · exact (Finset.disjoint_left.mp hdisj) (show u₂ u ∈ ({u₁ u, u₂ u} : Finset ℕ) by simp)
              (show u₂ u ∈ ({u₁ w, u₂ w} : Finset ℕ) by simp [h2])
          · exact hnotU.2 h3
      have hcap' : (e₂ - Δ₂) - (Nat.log 2 (2 * n) + 1) ≤ S'.card * Nat.log 2 n := by
        rw [hS'_card]
        rw [hcard, add_mul, one_mul] at hcap
        omega
      obtain ⟨T₂, hsub, hdisjF, hprodT₂⟩ := ih U' S' (e₂ - Δ₂) hS'U' hU'_odd hU'_le hU'_disj_G
        hU'_disj_F
        (fun u hu => hsplit_prod u (Finset.mem_of_mem_erase hu))
        (fun u hu => hsplit_gt u (Finset.mem_of_mem_erase hu))
        (fun u hu => hsplit_odd u (Finset.mem_of_mem_erase hu))
        (fun u hu => hsplit_ne u (Finset.mem_of_mem_erase hu))
        hS'_disj_U'
        (fun u hu => hsplit_disj_G u (Finset.mem_of_mem_erase hu))
        (fun u hu => hsplit_disj_F u (Finset.mem_of_mem_erase hu))
        (hsplit_pair.mono (Finset.erase_subset w S_split))
        hcap' hS'_card
      refine ⟨T₂, hsub, hdisjF, ?_⟩
      rw [hprodT₂]
      have hu2_not : u₂ w ∉ U_odd.erase w :=
        fun h => (hsplit_disj_U w hwS).2 (Finset.mem_of_mem_erase h)
      have hu1_not : u₁ w ∉ insert (u₂ w) (U_odd.erase w) := by
        simp only [mem_insert, mem_erase, not_or]
        exact ⟨hsplit_ne w hwS, fun h => (hsplit_disj_U w hwS).1 h.2⟩
      have hprod_U' : ∏ u ∈ U', u = ∏ u ∈ U_odd, u := by
        unfold U'
        rw [Finset.prod_insert hu1_not, Finset.prod_insert hu2_not, ← mul_assoc, hprod_w,
          Finset.mul_prod_erase U_odd (fun x => x) hwU]
      have hsum_U' : (e₂ - Δ₂) + ∑ u ∈ U', lift2_exp n u =
          e₂ + ∑ u ∈ U_odd, lift2_exp n u := by
        unfold U'
        rw [Finset.sum_insert hu1_not, Finset.sum_insert hu2_not]
        have herase := Finset.add_sum_erase U_odd (lift2_exp n) hwU
        have hΔ_eq : Δ₂ + lift2_exp n w = lift2_exp n (u₁ w) + lift2_exp n (u₂ w) := by
          dsimp only [Δ₂]
          rw [hprod_w]
          exact Nat.sub_add_cancel hexp_le
        omega
      rw [hprod_U', hsum_U']

/-! ### Section 6: Column-Stride Distinct-Tuple Pairing (Lemma 3.5) -/

/-- A function `f : Fin M → α` has contiguous fibers if equal outputs only occur on intervals. -/
def ContiguousFibers {M : ℕ} {α : Type*} (f : Fin M → α) : Prop :=
  ∀ i j k : Fin M, i ≤ j → j ≤ k → f i = f k → f i = f j

lemma card_fiber_bound_of_contiguous {M : ℕ} {α : Type*} [DecidableEq α]
    {f : Fin M → α} (hcont : ContiguousFibers f) {Δ : ℕ}
    (hmult : ∀ x, (Finset.univ.filter (fun i => f i = x)).card ≤ Δ)
    {i j : Fin M} (hij : i ≤ j) (heq : f i = f j) :
    j.val - i.val < Δ := by
  have hsub : Finset.Icc i j ⊆ Finset.univ.filter (fun k => f k = f i) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ k, (hcont i k j hk.1 hk.2 heq).symm⟩
  have hcard_le : (Finset.Icc i j).card ≤ Δ :=
    le_trans (Finset.card_le_card hsub) (hmult (f i))
  have hcard_Icc : (Finset.Icc i j).card = j.val + 1 - i.val := by
    rw [Fin.card_Icc]
  omega

/-- Every `f : Fin M → α` can be reordered by a permutation of `Fin M` to have contiguous fibers. -/
lemma exists_perm_contiguous_fibers {M : ℕ} {α : Type*} [DecidableEq α] (f : Fin M → α) :
    ∃ σ : Equiv.Perm (Fin M), ContiguousFibers (f ∘ σ) := by
  let key : Fin M → ℕ := fun i =>
    ((Finset.univ.filter (fun j => f j = f i)).min' ⟨i, by simp⟩).val
  have hkey_iff : ∀ i j : Fin M, key i = key j ↔ f i = f j := by
    intro i j
    constructor
    · intro h
      have hi : ((Finset.univ.filter (fun k => f k = f i)).min' ⟨i, by simp⟩) ∈
          Finset.univ.filter (fun k => f k = f i) := Finset.min'_mem _ _
      have hj : ((Finset.univ.filter (fun k => f k = f j)).min' ⟨j, by simp⟩) ∈
          Finset.univ.filter (fun k => f k = f j) := Finset.min'_mem _ _
      have hmin_eq :
          (Finset.univ.filter (fun k => f k = f i)).min' ⟨i, by simp⟩ =
          (Finset.univ.filter (fun k => f k = f j)).min' ⟨j, by simp⟩ :=
        Fin.ext h
      rw [Finset.mem_filter] at hi hj
      rw [← hi.2, hmin_eq, hj.2]
    · intro h
      simp only [key, h]
  refine ⟨Tuple.sort key, ?_⟩
  intro i j k hij hjk hik
  have hmono : Monotone (key ∘ Tuple.sort key) := Tuple.monotone_sort key
  have h1 : key (Tuple.sort key i) ≤ key (Tuple.sort key j) := hmono hij
  have h2 : key (Tuple.sort key j) ≤ key (Tuple.sort key k) := hmono hjk
  have h3 : key (Tuple.sort key i) = key (Tuple.sort key k) := (hkey_iff _ _).mpr hik
  exact (hkey_iff _ _).mp (le_antisymm h1 (by omega))

/-- **Lemma 3.5 (Column-Stride Distinct-Tuple Pairing):**
Given two `M`-tuples `a : Fin M → α` and `b : Fin M → β` with maximum fiber multiplicities
`Δ_A` and `Δ_B`, if `M ≥ Δ_A * (Δ_B + 1)`, then there exists a bijection `π : Fin M ≃ Fin M`
such that `i ↦ (a i, b (π i))` is injective (all `M` pairs are pairwise distinct). -/
theorem column_stride_pairing {M Δ_A Δ_B : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a : Fin M → α) (b : Fin M → β)
    (hA : ∀ x, (Finset.univ.filter (fun i => a i = x)).card ≤ Δ_A)
    (hB : ∀ y, (Finset.univ.filter (fun j => b j = y)).card ≤ Δ_B)
    (hM : Δ_A * (Δ_B + 1) ≤ M) :
    ∃ π : Fin M ≃ Fin M, Function.Injective (fun i => (a i, b (π i))) := by
  by_cases hM0 : M = 0
  · subst hM0
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
  have hΔA_pos : 0 < Δ_A := by
    have h1 : 1 ≤ (Finset.univ.filter (fun i => a i = a ⟨0, hMpos⟩)).card :=
      Finset.card_pos.mpr ⟨⟨0, hMpos⟩, by simp⟩
    exact lt_of_lt_of_le Nat.zero_lt_one (le_trans h1 (hA _))
  obtain ⟨σA, hcontA⟩ := exists_perm_contiguous_fibers a
  obtain ⟨σB, hcontB⟩ := exists_perm_contiguous_fibers b
  let a' : Fin M → α := a ∘ σA
  let b' : Fin M → β := b ∘ σB
  have hA' : ∀ x, (Finset.univ.filter (fun i => a' i = x)).card ≤ Δ_A := by
    intro x
    have : (Finset.univ.filter (fun i => a (σA i) = x)).card =
        (Finset.univ.filter (fun i => a i = x)).card := by
      refine Finset.card_bij (fun i _ => σA i) ?_ ?_ ?_
      · intro i hi; simpa using hi
      · intro i₁ _ i₂ _ h; exact σA.injective h
      · intro j hj; exact ⟨σA.symm j, by simpa using hj, by simp⟩
    simpa [a'] using le_trans (le_of_eq this) (hA x)
  have hB' : ∀ y, (Finset.univ.filter (fun j => b' j = y)).card ≤ Δ_B := by
    intro y
    have : (Finset.univ.filter (fun j => b (σB j) = y)).card =
        (Finset.univ.filter (fun j => b j = y)).card := by
      refine Finset.card_bij (fun j _ => σB j) ?_ ?_ ?_
      · intro j hj; simpa using hj
      · intro j₁ _ j₂ _ h; exact σB.injective h
      · intro j hj; exact ⟨σB.symm j, by simpa using hj, by simp⟩
    simpa [b'] using le_trans (le_of_eq this) (hB y)
  set q := M / Δ_A
  set r := M % Δ_A
  have hMq : M = Δ_A * q + r := (Nat.div_add_mod M Δ_A).symm
  have hr : r < Δ_A := Nat.mod_lt M hΔA_pos
  have hq : Δ_B + 1 ≤ q := (Nat.le_div_iff_mul_le hΔA_pos).mpr (by rw [mul_comm]; exact hM)
  let offset : ℕ → ℕ := fun row => row * q + min row r
  have hstep : ∀ row, offset (row + 1) = offset row + q + if row < r then 1 else 0 := by
    intro row
    dsimp only [offset]
    rw [add_mul, one_mul]
    split_ifs <;> omega
  have hmono_off : ∀ r₁ r₂, r₁ < r₂ → offset r₁ + q ≤ offset r₂ := by
    intro r₁ r₂ hlt
    have : offset r₁ + (r₂ - r₁) * q ≤ offset r₂ := by
      dsimp only [offset]
      have hmin : min r₁ r ≤ min r₂ r := min_le_min (by omega) (le_refl r)
      have hmul : r₁ * q + (r₂ - r₁) * q = r₂ * q := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
      omega
    have hge1 : 1 * q ≤ (r₂ - r₁) * q := Nat.mul_le_mul_right q (by omega)
    omega
  have hlt_M : ∀ i : Fin M, offset (i.val % Δ_A) + i.val / Δ_A < M := by
    intro i
    set row := i.val % Δ_A
    set col := i.val / Δ_A
    have hrow_lt : row < Δ_A := Nat.mod_lt i.val hΔA_pos
    have hi_eq : i.val = Δ_A * col + row := (Nat.div_add_mod i.val Δ_A).symm
    have hcol_bound : col < q + if row < r then 1 else 0 := by
      split_ifs with hrr
      · by_contra hge; push Not at hge
        have : Δ_A * (q + 1) ≤ Δ_A * col := Nat.mul_le_mul_left Δ_A hge
        have : M < i.val := by
          have : Δ_A * q + r < Δ_A * (q + 1) := by rw [mul_add, mul_one]; omega
          omega
        omega
      · by_contra hge; push Not at hge
        have : Δ_A * q ≤ Δ_A * col := Nat.mul_le_mul_left Δ_A hge
        omega
    have hoff_le : offset (row + 1) ≤ M := by
      dsimp only [offset]
      have h1 : (row + 1) * q ≤ Δ_A * q := Nat.mul_le_mul_right q (by omega)
      have h2 : min (row + 1) r ≤ r := min_le_right _ _
      omega
    rw [hstep row] at hoff_le
    omega
  let raw : Fin M → Fin M := fun i => ⟨offset (i.val % Δ_A) + i.val / Δ_A, hlt_M i⟩
  have hraw_inj : Function.Injective raw := by
    intro i₁ i₂ h
    have hval : offset (i₁.val % Δ_A) + i₁.val / Δ_A = offset (i₂.val % Δ_A) + i₂.val / Δ_A :=
      congrArg Fin.val h
    have hrow_eq : i₁.val % Δ_A = i₂.val % Δ_A := by
      have hcol_lt : ∀ i : Fin M,
          offset (i.val % Δ_A) + i.val / Δ_A < offset (i.val % Δ_A + 1) := by
        intro i
        set row := i.val % Δ_A
        set col := i.val / Δ_A
        have hi_eq : i.val = Δ_A * col + row := (Nat.div_add_mod i.val Δ_A).symm
        rw [hstep row]
        split_ifs with hrr
        · by_contra hge; push Not at hge
          have : Δ_A * (q + 1) ≤ Δ_A * col := Nat.mul_le_mul_left Δ_A (by omega)
          have : Δ_A * q + r < Δ_A * (q + 1) := by rw [mul_add, mul_one]; omega
          omega
        · by_contra hge; push Not at hge
          have : Δ_A * q ≤ Δ_A * col := Nat.mul_le_mul_left Δ_A (by omega)
          omega
      have hoff_mono : ∀ x y, x ≤ y → offset x ≤ offset y := by
        intro x y hxy
        dsimp only [offset]
        have := Nat.mul_le_mul_right q hxy
        have := min_le_min hxy (le_refl r)
        omega
      rcases lt_trichotomy (i₁.val % Δ_A) (i₂.val % Δ_A) with hlt | heq | hgt
      · have h1 := hcol_lt i₁
        have h2 := hoff_mono (i₁.val % Δ_A + 1) (i₂.val % Δ_A) (by omega)
        rw [hval] at h1
        exact absurd h1 (not_lt.mpr (le_trans h2 (Nat.le_add_right _ _)))
      · exact heq
      · have h1 := hcol_lt i₂
        have h2 := hoff_mono (i₂.val % Δ_A + 1) (i₁.val % Δ_A) (by omega)
        rw [← hval] at h1
        exact absurd h1 (not_lt.mpr (le_trans h2 (Nat.le_add_right _ _)))
    have hcol_eq : i₁.val / Δ_A = i₂.val / Δ_A := by
      rw [hrow_eq] at hval; omega
    apply Fin.ext
    rw [← Nat.div_add_mod i₁.val Δ_A, ← Nat.div_add_mod i₂.val Δ_A, hcol_eq, hrow_eq]
  let π_raw : Fin M ≃ Fin M := Equiv.ofBijective raw (Finite.injective_iff_bijective.mp hraw_inj)
  have hpair_raw_lt : ∀ i₁ i₂ : Fin M, i₁ < i₂ →
      (a' i₁, b' (π_raw i₁)) = (a' i₂, b' (π_raw i₂)) → False := by
    intro i₁ i₂ hlt hpair
    have ha_eq : a' i₁ = a' i₂ := congrArg Prod.fst hpair
    have hb_eq : b' (π_raw i₁) = b' (π_raw i₂) := congrArg Prod.snd hpair
    have hdiffA : i₂.val - i₁.val < Δ_A :=
      card_fiber_bound_of_contiguous hcontA hA' (le_of_lt hlt) ha_eq
    have hdiffB : ∀ x y : Fin M, x ≤ y → b' x = b' y → y.val - x.val < Δ_B :=
      fun x y hxy h => card_fiber_bound_of_contiguous hcontB hB' hxy h
    set r₁ := i₁.val % Δ_A
    set c₁ := i₁.val / Δ_A
    set r₂ := i₂.val % Δ_A
    set c₂ := i₂.val / Δ_A
    have hi₁ : i₁.val = Δ_A * c₁ + r₁ := (Nat.div_add_mod i₁.val Δ_A).symm
    have hi₂ : i₂.val = Δ_A * c₂ + r₂ := (Nat.div_add_mod i₂.val Δ_A).symm
    have hr₁ : r₁ < Δ_A := Nat.mod_lt i₁.val hΔA_pos
    have hr₂ : r₂ < Δ_A := Nat.mod_lt i₂.val hΔA_pos
    have hcases : (c₂ = c₁ ∧ r₁ < r₂) ∨ (c₂ = c₁ + 1 ∧ r₂ < r₁) := by
      have hc_le : c₁ ≤ c₂ := Nat.div_le_div_right (le_of_lt hlt)
      have hc_lt2 : c₂ ≤ c₁ + 1 := by
        by_contra hgt; push Not at hgt
        have : Δ_A * (c₁ + 2) ≤ Δ_A * c₂ := Nat.mul_le_mul_left Δ_A hgt
        have : Δ_A * (c₁ + 2) = Δ_A * c₁ + Δ_A + Δ_A := by ring
        omega
      rcases eq_or_lt_of_le hc_le with hceq | hclt
      · left
        refine ⟨hceq.symm, ?_⟩
        rw [hceq] at hi₁
        have : i₁.val < i₂.val := hlt
        omega
      · right
        have hc1 : c₂ = c₁ + 1 := by omega
        refine ⟨hc1, ?_⟩
        rw [hc1, mul_add, mul_one] at hi₂
        omega
    rcases hcases with ⟨hc, hr12⟩ | ⟨hc, hr21⟩
    · have hgap : offset r₁ + q ≤ offset r₂ := hmono_off r₁ r₂ hr12
      have hle_raw : π_raw i₁ ≤ π_raw i₂ := by
        change offset r₁ + c₁ ≤ offset r₂ + c₂
        omega
      have hBbound := hdiffB (π_raw i₁) (π_raw i₂) hle_raw hb_eq
      have hraw_diff : (π_raw i₂).val - (π_raw i₁).val ≥ q := by
        change offset r₂ + c₂ - (offset r₁ + c₁) ≥ q
        omega
      omega
    · have hgap : offset r₂ + q ≤ offset r₁ := hmono_off r₂ r₁ hr21
      have hle_raw : π_raw i₂ ≤ π_raw i₁ := by
        change offset r₂ + c₂ ≤ offset r₁ + c₁
        omega
      have hBbound := hdiffB (π_raw i₂) (π_raw i₁) hle_raw hb_eq.symm
      have hraw_diff : (π_raw i₁).val - (π_raw i₂).val ≥ q - 1 := by
        change offset r₁ + c₁ - (offset r₂ + c₂) ≥ q - 1
        omega
      omega
  have hpair_raw : Function.Injective (fun i => (a' i, b' (π_raw i))) := by
    intro i₁ i₂ hpair
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpair_raw_lt i₁ i₂ hlt hpair
    · exact hpair_raw_lt i₂ i₁ hgt hpair.symm
  refine ⟨σA.symm.trans (π_raw.trans σB), ?_⟩
  intro i₁ i₂ h
  have h' : (a' (σA.symm i₁), b' (π_raw (σA.symm i₁))) =
      (a' (σA.symm i₂), b' (π_raw (σA.symm i₂))) := by
    simpa [a', b', Equiv.trans_apply] using h
  exact σA.symm.injective (hpair_raw h')

end Erdos390Absorber
