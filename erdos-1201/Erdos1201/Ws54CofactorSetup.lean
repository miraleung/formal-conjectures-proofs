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
public import Erdos1201.Ws54Primes

/-! # WS54 Cofactor Setup, Scale Ladder, and Density Bounds -/

@[expose] public section

open Finset

namespace Erdos1201.Ws54

/-! ### Scale Ladder Structure and Analytic Bounds -/

/-- A disjoint sequence of prime intervals `(P j, Q j]` (`j : Fin J`) with exponents `α j`
and Ramaré slice resolutions `H j`, satisfying all Matomäki–Radziwiłł ladder inequalities. -/
structure ScaleLadder (X : ℕ) (ε αTop : ℝ) where
  J : ℕ
  hJ : 1 ≤ J
  P : Fin J → ℕ
  Q : Fin J → ℕ
  α : Fin J → ℝ
  H : Fin J → ℕ
  hP_ge : ∀ j, 4 ≤ P j
  hPQ : ∀ j, P j < Q j
  hQ_top : ∀ j, (Q j : ℝ) ≤ (X : ℝ) ^ (ε / 8)
  hdisj : ∀ (i j : Fin J), i < j → Q i < P j
  hα_pos : ∀ j, 0 < α j
  hα_le : ∀ j, α j ≤ αTop
  hα_mono : ∀ (i j : Fin J), i < j → α i < α j
  hH_pos : ∀ j, 1 ≤ H j

/-- The bottom scale index `0 : Fin L.J`. -/
def ScaleLadder.jZero {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) : Fin L.J :=
  ⟨0, L.hJ⟩

/-- The top scale index `L.J - 1 : Fin L.J`. -/
def ScaleLadder.jLast {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) : Fin L.J :=
  ⟨L.J - 1, Nat.sub_lt L.hJ zero_lt_one⟩

/-- The exponent gap `α j - α (j - 1)` for `j > 0`, and `α 0` for `j = 0`. -/
def ScaleLadder.αGap {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (j : Fin L.J) : ℝ :=
  if _h : 0 < j.val then L.α j - L.α ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  else L.α j

/-- The reciprocal prime sum `S_j = ∑_{p ∈ (P j, Q j]} 1/p`. -/
noncomputable def ScaleLadder.primeSum {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) : ℝ :=
  ∑ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

/-- The Ramaré slice count proxy `V j = H j * (log (Q j) + 1)`. -/
noncomputable def ScaleLadder.sliceFactor {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) : ℝ :=
  (L.H j : ℝ) * (Real.log (L.Q j : ℝ) + 1)

/-- Maximum prime multiplicity between consecutive scales `j - 1` and `j`. -/
noncomputable def ScaleLadder.stepKMax {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (_hj : 0 < j.val) : ℕ :=
  let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  ⌊Real.log (L.P j : ℝ) / Real.log (L.P j' : ℝ)⌋₊ + 1

/-- Maximum prime multiplicity between consecutive scales `j - 1` (lower endpoint `P j'`) and
`j` (upper endpoint `Q j`), covering all Ramaré slices `q_v ∈ [P j, Q j]`. -/
noncomputable def ScaleLadder.stepKMaxQ {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (j : Fin L.J) (_hj : 0 < j.val) : ℕ :=
  let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  ⌊Real.log (L.Q j : ℝ) / Real.log (L.P j' : ℝ)⌋₊ + 1

/-- Maximum prime multiplicity between the top scale `P jLast` and `X`. -/
noncomputable def ScaleLadder.topK {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) : ℕ :=
  ⌈Real.log (X : ℝ) / Real.log (L.P L.jLast : ℝ)⌉₊

/-- Full analytic ladder inequalities (L1)–(L4) required by the Ramaré ladder and top-scale
`U` estimates. -/
structure ScaleLadder.Bounds {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (h : ℕ) (ρ K_cut : ℝ) : Prop where
  hQ0_le : (L.Q L.jZero : ℝ) ≤ (h : ℝ) / K_cut
  hP0_inv : 1 / (L.P L.jZero : ℝ) ≤ ρ
  hH0_inv : 1 / (L.H L.jZero : ℝ) ≤ ρ
  hL1_slice :
    (L.H L.jZero : ℝ) ^ 2 * (Real.log (L.Q L.jZero : ℝ) + 1) ^ 2 *
      (L.P L.jZero : ℝ) ^ (-(2 * L.α L.jZero)) ≤ ρ
  hS_pos : ∀ j : Fin L.J, 0 < L.primeSum j
  hS_inv_sum : ∑ j : Fin L.J, (1 / L.primeSum j) ≤ ρ
  hHP_inv_sum : ∑ j : Fin L.J, (1 / (L.H j : ℝ) + 1 / (L.P j : ℝ)) ≤ ρ
  hstep_Q : ∀ (j : Fin L.J) (_hj : 0 < j.val),
    let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    (L.Q j' : ℝ) ≤ (L.P j : ℝ) ^ ((L.α j - L.α j') / 4)
  hstep_k : ∀ (j : Fin L.J) (hj : 0 < j.val),
    let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    L.stepKMax j hj ≤ L.H j'
  hstep_bound : ∀ (j : Fin L.J) (hj : 0 < j.val),
    let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    (L.sliceFactor j) ^ 2 * (L.sliceFactor j') *
      ((Nat.factorial (2 * L.stepKMax j hj) : ℝ)) * (L.Q j' : ℝ) *
      (L.P j : ℝ) ^ (-2 * (L.α j - L.α j')) ≤ ρ / (2 : ℝ) ^ (j.val + 1)
  htop_log : (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) ≤ Real.log (L.P L.jLast : ℝ)
  htop_k : L.topK ≤ L.H L.jLast
  htop_slice : L.sliceFactor L.jLast ≤ (X : ℝ) ^ (αTop / 2)
  hstep_kQ : ∀ (j : Fin L.J) (hj : 0 < j.val),
    let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    L.stepKMaxQ j hj ≤ L.H j'
  hstep_log_kQ : ∀ (j : Fin L.J) (hj : 0 < j.val),
    let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    Real.log ((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) ≤ (L.α j - L.α j') * Real.log (L.P j' : ℝ)
  hstep_boundQ : ∀ (j : Fin L.J) (hj : 0 < j.val),
    let j' : Fin L.J := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    (L.sliceFactor j) ^ 2 * (L.sliceFactor j') *
      ((L.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (L.Q j' : ℝ) ^ 2 *
      (L.P j : ℝ) ^ (-(L.α j - L.α j')) ≤ ρ / (2 : ℝ) ^ (j.val + 1)
  hQ_last_le : (L.Q L.jLast : ℝ) ≤ (X : ℝ) ^ (αTop / 4)

/-! ### Cofactor Sets and Indicator Functions -/

open scoped Classical in
/-- All cofactors `a ∈ (⌊X^(ε/4)⌋, ⌊X^(ε/2)⌋]`. -/
noncomputable def allCofactors (X : ℕ) (ε : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊(X : ℝ) ^ (ε / 4)⌋₊ ⌊(X : ℝ) ^ (ε / 2)⌋₊

open scoped Classical in
/-- Good cofactors: `a ∈ allCofactors X ε` having a prime factor in `(L.P j, L.Q j]` for every `j`
and no prime-square factor `q^2 ∣ a` with `q > L.P ⟨0, L.hJ⟩`. -/
noncomputable def goodCofactors {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) : Finset ℕ :=
  (allCofactors X ε).filter fun a ↦
    (∀ j : Fin L.J, ∃ q : ℕ, q.Prime ∧ L.P j < q ∧ q ≤ L.Q j ∧ q ∣ a) ∧
    (∀ q : ℕ, q.Prime → L.P ⟨0, L.hJ⟩ < q → ¬ (q ^ 2 ∣ a))

open scoped Classical in
/-- Indicator of integers `n ∈ [X, 4X]` having a cofactor `a ∈ allCofactors X ε` with `n / a`
prime. -/
noncomputable def gAll (X : ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  if n ∈ Finset.Icc X (4 * X) ∧ ∃ a ∈ allCofactors X ε, a ∣ n ∧ (n / a).Prime then 1 else 0

open scoped Classical in
/-- Indicator of integers `n ∈ [X, 4X]` having a good cofactor `a ∈ goodCofactors L` with `n / a`
prime. -/
noncomputable def gGood {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (n : ℕ) : ℝ :=
  if n ∈ Finset.Icc X (4 * X) ∧ ∃ a ∈ goodCofactors L, a ∣ n ∧ (n / a).Prime then 1 else 0

open scoped Classical in
/-- Difference `gAll X ε n - gGood L n`, supported on integers with a bad cofactor. -/
noncomputable def gBad {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (n : ℕ) : ℝ :=
  gAll X ε n - gGood L n

/-! ### Basic Indicator Inequalities -/

theorem gAll_nonneg (X : ℕ) (ε : ℝ) (n : ℕ) : 0 ≤ gAll X ε n := by
  unfold gAll
  split_ifs <;> norm_num

theorem gAll_le_one (X : ℕ) (ε : ℝ) (n : ℕ) : gAll X ε n ≤ 1 := by
  unfold gAll
  split_ifs <;> norm_num

theorem gGood_nonneg {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (n : ℕ) :
    0 ≤ gGood L n := by
  unfold gGood
  split_ifs <;> norm_num

theorem gGood_le_one {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (n : ℕ) :
    gGood L n ≤ 1 := by
  unfold gGood
  split_ifs <;> norm_num

open scoped Classical in
theorem gGood_le_gAll {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (n : ℕ) :
    gGood L n ≤ gAll X ε n := by
  unfold gGood gAll
  split_ifs with h1 h2
  · rfl
  · exfalso
    apply h2
    refine ⟨h1.1, ?_⟩
    obtain ⟨a, ha, hdvd, hp⟩ := h1.2
    exact ⟨a, (Finset.mem_filter.mp ha).1, hdvd, hp⟩
  · norm_num
  · rfl

theorem gBad_nonneg {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (n : ℕ) :
    0 ≤ gBad L n := by
  unfold gBad
  linarith [gGood_le_gAll L n]

theorem gBad_le_one {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop) (n : ℕ) :
    gBad L n ≤ 1 := by
  unfold gBad
  linarith [gAll_le_one X ε n, gGood_nonneg L n]

/-! ### Uniqueness and Size of the Large Prime Factor -/

private lemma real_ge_one_of_rpow_ge_four {X : ℕ} {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hX : 4 ≤ (X : ℝ) ^ θ) : 4 ≤ (X : ℝ) := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_ne X 0 with rfl | hX0
  · simp [Real.zero_rpow hθ_pos.ne'] at hX
    linarith
  · have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX0
    have hpow : (X : ℝ) ^ θ ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 hθ_le
    rw [Real.rpow_one] at hpow
    linarith

theorem unique_large_prime_factor {X : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hX : 4 ≤ (X : ℝ) ^ (ε / 2)) {n : ℕ} (hn : n ∈ Finset.Icc X (4 * X)) :
    (∀ a ∈ allCofactors X ε, a ∣ n → (n / a).Prime →
      ((2 * X : ℕ) : ℝ) ^ (1 - ε) < ((n / a : ℕ) : ℝ)) ∧
    (∀ a₁ ∈ allCofactors X ε, ∀ a₂ ∈ allCofactors X ε,
      a₁ ∣ n → a₂ ∣ n → (n / a₁).Prime → (n / a₂).Prime → a₁ = a₂) := by
  have hX_ge4 : (4 : ℝ) ≤ (X : ℝ) :=
    real_ge_one_of_rpow_ge_four (by linarith) (by linarith) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hn_lo : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hn_hi : (n : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hdiv_ge : ∀ a ∈ allCofactors X ε, a ∣ n →
      (X : ℝ) ^ (1 - ε / 2) ≤ ((n / a : ℕ) : ℝ) := by
    intro a ha hdvd
    have ha_mem := Finset.mem_Ioc.mp ha
    have ha_pos_nat : 0 < a := Nat.pos_of_ne_zero (by omega)
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos_nat
    have ha_le : (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) :=
      (Nat.cast_le.mpr ha_mem.2).trans (Nat.floor_le (by positivity))
    have hcast : ((n / a : ℕ) : ℝ) = (n : ℝ) / (a : ℝ) := by
      exact_mod_cast Nat.cast_div hdvd ha_pos.ne'
    rw [hcast]
    calc
      (X : ℝ) ^ (1 - ε / 2) = (X : ℝ) / (X : ℝ) ^ (ε / 2) := by
        rw [Real.rpow_sub hX_pos, Real.rpow_one]
      _ ≤ (n : ℝ) / (a : ℝ) := by
        exact div_le_div₀ (by linarith) hn_lo ha_pos ha_le
  constructor
  · intro a ha hdvd _
    have h2_le : (2 : ℝ) ^ (1 - ε) ≤ 2 := by
      calc
        (2 : ℝ) ^ (1 - ε) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hpow_lt : ((2 * X : ℕ) : ℝ) ^ (1 - ε) < (X : ℝ) ^ (1 - ε / 2) := by
      have hmul : ((2 * X : ℕ) : ℝ) ^ (1 - ε) = (2 : ℝ) ^ (1 - ε) * (X : ℝ) ^ (1 - ε) := by
        push_cast
        exact Real.mul_rpow (by norm_num) hX_pos.le
      rw [hmul]
      have hsplit : (X : ℝ) ^ (1 - ε / 2) = (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (1 - ε) := by
        rw [← Real.rpow_add hX_pos]
        congr 1
        ring
      rw [hsplit]
      have hXp : 0 < (X : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hX_pos _
      have h2lt : (2 : ℝ) ^ (1 - ε) < (X : ℝ) ^ (ε / 2) := by linarith
      exact mul_lt_mul_of_pos_right h2lt hXp
    exact hpow_lt.trans_le (hdiv_ge a ha hdvd)
  · intro a₁ ha₁ a₂ ha₂ hdvd₁ hdvd₂ hp₁ hp₂
    by_cases hpeq : n / a₁ = n / a₂
    · have h1 : a₁ * (n / a₁) = n := Nat.mul_div_cancel' hdvd₁
      have h2 : a₂ * (n / a₂) = n := Nat.mul_div_cancel' hdvd₂
      rw [hpeq] at h1
      exact Nat.eq_of_mul_eq_mul_right hp₂.pos (h1.trans h2.symm)
    · exfalso
      have hcop : Nat.Coprime (n / a₁) (n / a₂) := (Nat.coprime_primes hp₁ hp₂).mpr hpeq
      have hprod_dvd : (n / a₁) * (n / a₂) ∣ n :=
        hcop.mul_dvd_of_dvd_of_dvd (Nat.div_dvd_of_dvd hdvd₁) (Nat.div_dvd_of_dvd hdvd₂)
      have hn_pos : 0 < n := by
        have hX_nat : 4 ≤ X := by exact_mod_cast hX_ge4
        have := (Finset.mem_Icc.mp hn).1
        omega
      have hprod_le : (((n / a₁ : ℕ) : ℝ)) * (((n / a₂ : ℕ) : ℝ)) ≤ (n : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hn_pos hprod_dvd
      have h1 := hdiv_ge a₁ ha₁ hdvd₁
      have h2 := hdiv_ge a₂ ha₂ hdvd₂
      have hprod_ge : (X : ℝ) ^ (2 - ε) ≤ (((n / a₁ : ℕ) : ℝ)) * (((n / a₂ : ℕ) : ℝ)) := by
        have hmul : (X : ℝ) ^ (2 - ε) = (X : ℝ) ^ (1 - ε / 2) * (X : ℝ) ^ (1 - ε / 2) := by
          rw [← Real.rpow_add hX_pos]
          congr 1
          ring
        rw [hmul]
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hX_gt : 4 * (X : ℝ) < (X : ℝ) ^ (2 - ε) := by
        have hsplit : (X : ℝ) ^ (2 - ε) = (X : ℝ) ^ (1 - ε) * (X : ℝ) := by
          rw [← Real.rpow_add_one hX_pos.ne']
          congr 1
          ring
        rw [hsplit]
        have h4lt : (4 : ℝ) < (X : ℝ) ^ (1 - ε) := by
          have h1e : ε / 2 < 1 - ε := by linarith
          have hX_gt1 : (1 : ℝ) < (X : ℝ) := by linarith
          have hlt := Real.rpow_lt_rpow_of_exponent_lt hX_gt1 h1e
          linarith
        exact mul_lt_mul_of_pos_right h4lt hX_pos
      linarith

open scoped Classical in
theorem gGood_eq_one_imp_large_prime {X : ℕ} {ε αTop : ℝ} (L : ScaleLadder X ε αTop)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hX : 4 ≤ (X : ℝ) ^ (ε / 2)) {n : ℕ}
    (hg : gGood L n = 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ((2 * X : ℕ) : ℝ) ^ (1 - ε) < (p : ℝ) := by
  unfold gGood at hg
  split_ifs at hg with h
  · obtain ⟨hn, a, ha, hdvd, hp⟩ := h
    have ha_all : a ∈ allCofactors X ε := (Finset.mem_filter.mp ha).1
    exact ⟨n / a, hp, Nat.div_dvd_of_dvd hdvd,
      (unique_large_prime_factor hε0 hε1 hX hn).1 a ha_all hdvd hp⟩
  · norm_num at hg

/-! ### Upper Bound on `∑ gBad L n` via Dyadic Turán–Kubilius -/

private lemma card_multiples_prime_quot_le {X a : ℕ} (ha : 1 ≤ a) :
    #((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) ≤
      Nat.primeCounting (4 * X / a) := by
  have ha_pos : 0 < a := by omega
  have hcard :
      #((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) ≤
        #((Finset.Icc 1 (4 * X / a)).filter Nat.Prime) := by
    refine Finset.card_le_card_of_injOn (fun n ↦ n / a) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨hn.2.2.one_le, Nat.div_le_div_right hn.1.2⟩, hn.2.2⟩
    · intro n₁ hn₁ n₂ hn₂ hdiv
      simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      dsimp only at hdiv
      have h1 : a * (n₁ / a) = n₁ := Nat.mul_div_cancel' hn₁.2.1
      have h2 : a * (n₂ / a) = n₂ := Nat.mul_div_cancel' hn₂.2.1
      rw [hdiv] at h1
      exact h1.symm.trans h2
  refine hcard.trans ?_
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
  exact ⟨Nat.lt_succ_of_le hp.1.2, hp.2⟩

open scoped Classical in
theorem gBad_sum_le :
    ∃ C_bad : ℝ, 0 < C_bad ∧ ∀ {X : ℕ} {ε αTop ρ : ℝ} (L : ScaleLadder X ε αTop),
      0 < ε → ε < 1 / 4 → 0 < ρ → ρ ≤ 1 →
      4 ≤ (X : ℝ) ^ (ε / 4) →
      (∀ j : Fin L.J, 0 < L.primeSum j) →
      (∑ j : Fin L.J, (1 / L.primeSum j)) ≤ ρ →
      1 / (L.P L.jZero : ℝ) ≤ ρ →
      (1 / (X : ℝ)) * ∑ n ∈ Finset.Icc X (4 * X), gBad L n ≤ C_bad * ρ := by
  obtain ⟨C_pi, hC_pi, hpi⟩ := chebyshev_pi_le
  refine ⟨312 * C_pi, by positivity, fun {X ε αTop ρ} L hε0 hε1 hρ0 hρ1 hX4 hS_pos hS_sum hP0 ↦ ?_⟩
  have hX_ge4 : (4 : ℝ) ≤ (X : ℝ) :=
    real_ge_one_of_rpow_ge_four (by linarith) (by linarith) hX4
  have hX_ge16 : (16 : ℝ) ≤ (X : ℝ) := by
    have h1 : (4 : ℝ) ^ (4 : ℝ) ≤ ((X : ℝ) ^ (ε / 4)) ^ (4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hX4 (by norm_num)
    rw [← Real.rpow_mul (by linarith)] at h1
    have h2 : (X : ℝ) ^ (ε / 4 * 4) ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at h2
    have h44 : (4 : ℝ) ^ (4 : ℝ) = 256 := by norm_num
    linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  let badCof : Finset ℕ := allCofactors X ε \ goodCofactors L
  -- Step 1: Bound ∑ gBad L n by sum over badCof
  have hsum_bad_le :
      ∑ n ∈ Finset.Icc X (4 * X), gBad L n ≤
        ∑ a ∈ badCof, (#((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) : ℝ) := by
    have hsub :
        (Finset.Icc X (4 * X)).filter (fun n ↦ gBad L n ≠ 0) ⊆
          badCof.biUnion fun a ↦ (Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_biUnion, badCof, Finset.mem_sdiff] at hn ⊢
      have hg_all : gAll X ε n = 1 := by
        have hle := gGood_le_gAll L n
        have hne : gAll X ε n - gGood L n ≠ 0 := hn.2
        unfold gAll at hle hne ⊢
        unfold gGood at hle hne
        split_ifs at hle hne ⊢ <;> first | rfl | linarith | norm_num at hne
      have hg_good : gGood L n = 0 := by
        have hne : gAll X ε n - gGood L n ≠ 0 := hn.2
        rw [hg_all] at hne
        unfold gGood at hne ⊢
        split_ifs at hne ⊢ <;> first | rfl | linarith | norm_num at hne
      unfold gAll at hg_all
      split_ifs at hg_all with hall
      · obtain ⟨a, ha_all, hdvd, hp⟩ := hall.2
        have ha_not_good : a ∉ goodCofactors L := by
          intro ha_good
          unfold gGood at hg_good
          rw [ite_eq_left ⟨hn.1, a, ha_good, hdvd, hp⟩] at hg_good
          norm_num at hg_good
        exact ⟨a, ⟨ha_all, ha_not_good⟩, hn.1, hdvd, hp⟩
      · norm_num at hg_all
    have hle_card :
        ∑ n ∈ Finset.Icc X (4 * X), gBad L n ≤
          (#((Finset.Icc X (4 * X)).filter fun n ↦ gBad L n ≠ 0) : ℝ) := by
      calc
        ∑ n ∈ Finset.Icc X (4 * X), gBad L n
          = ∑ n ∈ (Finset.Icc X (4 * X)).filter (fun n ↦ gBad L n ≠ 0), gBad L n := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            split_ifs with h
            · rfl
            · push Not at h; exact h
        _ ≤ ∑ _n ∈ (Finset.Icc X (4 * X)).filter (fun n ↦ gBad L n ≠ 0), (1 : ℝ) :=
            Finset.sum_le_sum fun n _ ↦ gBad_le_one L n
        _ = (#((Finset.Icc X (4 * X)).filter fun n ↦ gBad L n ≠ 0) : ℝ) := by simp
    have hnat :
        #((Finset.Icc X (4 * X)).filter fun n ↦ gBad L n ≠ 0) ≤
          ∑ a ∈ badCof, #((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact hle_card.trans (by exact_mod_cast hnat)
  -- Step 2: Bound each cofactor's prime multiples via Chebyshev
  have hterm_cheb : ∀ a ∈ badCof,
      (#((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) : ℝ) ≤
        (8 * C_pi * (X : ℝ) / Real.log (X : ℝ)) * (1 / (a : ℝ)) := by
    intro a ha
    have ha_all : a ∈ allCofactors X ε := (Finset.mem_sdiff.mp ha).1
    have ha_mem := Finset.mem_Ioc.mp ha_all
    have ha1 : 1 ≤ a := by omega
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have ha_le : (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) :=
      (Nat.cast_le.mpr ha_mem.2).trans (Nat.floor_le (by positivity))
    have hq_ge : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ 4 * (X : ℝ) / (a : ℝ) := by
      calc
        (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ (1 - ε / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (X : ℝ) / (X : ℝ) ^ (ε / 2) := by
          rw [Real.rpow_sub hX_pos, Real.rpow_one]
        _ ≤ 4 * (X : ℝ) / (a : ℝ) :=
          div_le_div₀ (by linarith) (by linarith) ha_pos ha_le
    have hq_ge2 : (2 : ℝ) ≤ 4 * (X : ℝ) / (a : ℝ) := by
      have hsq : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
        have h4 : (2 : ℝ) ^ (2 : ℝ) ≤ (X : ℝ) := by
          have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
          linarith
        have := Real.rpow_le_rpow (by norm_num) h4 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        rwa [← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
          Real.rpow_one] at this
      linarith
    have hlog_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (4 * (X : ℝ) / (a : ℝ)) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hq_ge
      rwa [Real.log_rpow hX_pos] at h1
    have hfl_eq : ⌊4 * (X : ℝ) / (a : ℝ)⌋₊ = 4 * X / a := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor
      · exact_mod_cast (Nat.cast_div_le (m := 4 * X) (n := a) (α := ℝ))
      · have hmod := Nat.div_add_mod (4 * X) a
        have hlt : (((4 * X) % a : ℕ) : ℝ) < (a : ℝ) := by
          exact_mod_cast Nat.mod_lt (4 * X) (by omega)
        have hcast : (4 * (X : ℝ)) = (a : ℝ) * ((4 * X / a : ℕ) : ℝ) + (((4 * X) % a : ℕ) : ℝ) := by
          exact_mod_cast hmod.symm
        rw [div_lt_iff₀ ha_pos]
        linarith
    have hcard_le : (#((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) : ℝ) ≤
        (Nat.primeCounting ⌊4 * (X : ℝ) / (a : ℝ)⌋₊ : ℝ) := by
      rw [hfl_eq]
      exact_mod_cast card_multiples_prime_quot_le ha1
    calc
      (#((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) : ℝ)
        ≤ (Nat.primeCounting ⌊4 * (X : ℝ) / (a : ℝ)⌋₊ : ℝ) := hcard_le
      _ ≤ C_pi * (4 * (X : ℝ) / (a : ℝ)) / Real.log (4 * (X : ℝ) / (a : ℝ)) := hpi _ hq_ge2
      _ ≤ C_pi * (4 * (X : ℝ) / (a : ℝ)) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) := by
          gcongr
      _ = (8 * C_pi * (X : ℝ) / Real.log (X : ℝ)) * (1 / (a : ℝ)) := by ring
  -- Step 3: Dyadic decomposition of badCof
  let A0 : ℕ := ⌊(X : ℝ) ^ (ε / 4)⌋₊
  let B0 : ℕ := ⌊(X : ℝ) ^ (ε / 2)⌋₊
  let K : ℕ := ⌊Real.log (X : ℝ) / Real.log 2⌋₊ + 1
  have hA0_ge2 : 2 ≤ A0 := by
    have : 4 ≤ A0 := Nat.le_floor hX4
    omega
  have hA0_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4) ≤ (A0 : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (ε / 4))
    change (X : ℝ) ^ (ε / 4) < (A0 : ℝ) + 1 at hlt
    linarith
  have hcover : badCof ⊆ (Finset.range K).biUnion fun k ↦
      badCof ∩ Finset.Ioc (2 ^ k * A0) (2 * (2 ^ k * A0)) := by
    intro a ha
    have ha_mem := Finset.mem_Ioc.mp (Finset.mem_sdiff.mp ha).1
    have ha_gt : A0 < a := ha_mem.1
    have ha_le_B0 : a ≤ B0 := ha_mem.2
    have hB0_le_X : (B0 : ℝ) ≤ (X : ℝ) := by
      calc
        (B0 : ℝ) ≤ (X : ℝ) ^ (ε / 2) := Nat.floor_le (by positivity)
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (X : ℝ) := Real.rpow_one _
    have h2K_gt : (X : ℝ) < (2 : ℝ) ^ K := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hK_gt : Real.log (X : ℝ) / Real.log 2 < (K : ℝ) := by
        simpa [K] using Nat.lt_floor_add_one (Real.log (X : ℝ) / Real.log 2)
      have hmul : Real.log (X : ℝ) < (K : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hK_gt
      have hexp := Real.exp_lt_exp.mpr hmul
      rw [Real.exp_log hX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at hexp
      exact hexp
    have ha_lt_2K : a ≤ 2 ^ K * A0 := by
      have hX_lt : X < 2 ^ K := by exact_mod_cast h2K_gt
      have hB0_le : B0 ≤ X := by exact_mod_cast hB0_le_X
      calc
        a ≤ B0 := ha_le_B0
        _ ≤ X := hB0_le
        _ ≤ 2 ^ K := hX_lt.le
        _ = 2 ^ K * 1 := (mul_one _).symm
        _ ≤ 2 ^ K * A0 := Nat.mul_le_mul_left _ (by omega)
    -- Find largest k < K with 2^k * A0 < a
    have hex : ∃ k : ℕ, k < K ∧ 2 ^ k * A0 < a ∧ a ≤ 2 * (2 ^ k * A0) := by
      let S := (Finset.range K).filter fun k ↦ 2 ^ k * A0 < a
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using ha_gt⟩⟩
      let k := S.max' hS_ne
      have hk_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
      have hk_lt : k < K := Finset.mem_range.mp hk_mem.1
      refine ⟨k, hk_lt, hk_mem.2, ?_⟩
      by_contra hgt
      push Not at hgt
      have hpow : 2 * (2 ^ k * A0) = 2 ^ (k + 1) * A0 := by ring
      rw [hpow] at hgt
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_lt) with hk1_eq | hk1_lt
      · rw [Nat.succ_eq_add_one] at hk1_eq
        rw [hk1_eq] at hgt
        omega
      · have hk1_mem : k + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt, hgt⟩
        have hle := S.le_max' (k + 1) hk1_mem
        omega
    obtain ⟨k, hk_lt, hlo, hhi⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt,
      Finset.mem_inter.mpr ⟨ha, Finset.mem_Ioc.mpr ⟨hlo, hhi⟩⟩⟩
  -- Step 4: Bound ∑_{a ∈ badCof ∩ I_k} 1/a ≤ 13 * ρ on each dyadic block
  have hS_ge1 : ∀ j : Fin L.J, (1 : ℝ) ≤ L.primeSum j := by
    intro j
    have hle : 1 / L.primeSum j ≤ ∑ i : Fin L.J, (1 / L.primeSum i) :=
      Finset.single_le_sum (f := fun i : Fin L.J ↦ 1 / L.primeSum i)
        (fun i _ ↦ by have := hS_pos i; positivity) (Finset.mem_univ j)
    have h1 : 1 / L.primeSum j ≤ 1 := hle.trans (hS_sum.trans hρ1)
    exact (div_le_one (hS_pos j)).mp h1
  have hblock_sum : ∀ k ∈ Finset.range K,
      ∑ a ∈ badCof ∩ Finset.Ioc (2 ^ k * A0) (2 * (2 ^ k * A0)), (1 : ℝ) / (a : ℝ) ≤ 13 * ρ := by
    intro k _
    let A := 2 ^ k * A0
    have hA_ge_A0 : A0 ≤ A := Nat.le_mul_of_pos_left A0 (by positivity)
    have hA_ge1 : 1 ≤ A := by omega
    have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
    have hA_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 4) ≤ (A : ℝ) :=
      hA0_ge_half.trans (by exact_mod_cast hA_ge_A0)
    -- Every element of badCof ∩ I_k either misses primes in some (P j, Q j] or has q^2 ∣ a
    have hbad_sub :
        badCof ∩ Finset.Ioc A (2 * A) ⊆
          (Finset.univ.biUnion fun j : Fin L.J ↦
            (Finset.Ioc A (2 * A)).filter fun a ↦
              ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a)) ∪
          ((Finset.Ioc A (2 * A)).filter fun a ↦
            ∃ q : ℕ, q.Prime ∧ L.P L.jZero < q ∧ q ^ 2 ∣ a) := by
      intro a ha
      obtain ⟨ha_bad, ha_I⟩ := Finset.mem_inter.mp ha
      obtain ⟨ha_all, ha_not_good⟩ := Finset.mem_sdiff.mp ha_bad
      simp only [goodCofactors, Finset.mem_filter, ha_all, true_and, not_and_or] at ha_not_good
      rw [Finset.mem_union]
      rcases ha_not_good with hmiss | hsq
      · left
        push Not at hmiss
        obtain ⟨j, hj⟩ := hmiss
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨ha_I, ?_⟩⟩
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
        exact hj p hp.2 hp.1.1 hp.1.2
      · right
        push Not at hsq
        exact Finset.mem_filter.mpr ⟨ha_I, hsq⟩
    have hcard_bad :
        (#(badCof ∩ Finset.Ioc A (2 * A)) : ℝ) ≤ 13 * ρ * (A : ℝ) := by
      have hcard_union :
          (#(badCof ∩ Finset.Ioc A (2 * A)) : ℝ) ≤
            (∑ j : Fin L.J,
              (#((Finset.Ioc A (2 * A)).filter fun a ↦
                ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a)) : ℝ)) +
            (#((Finset.Ioc A (2 * A)).filter fun a ↦
              ∃ q : ℕ, q.Prime ∧ L.P L.jZero < q ∧ q ^ 2 ∣ a) : ℝ) := by
        have h1 : #(badCof ∩ Finset.Ioc A (2 * A)) ≤
            (∑ j : Fin L.J,
              #((Finset.Ioc A (2 * A)).filter fun a ↦
                ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a))) +
            #((Finset.Ioc A (2 * A)).filter fun a ↦
              ∃ q : ℕ, q.Prime ∧ L.P L.jZero < q ∧ q ^ 2 ∣ a) := by
          calc
            #(badCof ∩ Finset.Ioc A (2 * A))
              ≤ #(Finset.univ.biUnion fun j : Fin L.J ↦
                  (Finset.Ioc A (2 * A)).filter fun a ↦
                    ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a)) +
                #((Finset.Ioc A (2 * A)).filter fun a ↦
                  ∃ q : ℕ, q.Prime ∧ L.P L.jZero < q ∧ q ^ 2 ∣ a) :=
                (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
            _ ≤ _ := Nat.add_le_add_right Finset.card_biUnion_le _
        exact_mod_cast h1
      have htk_sum :
          ∑ j : Fin L.J,
            (#((Finset.Ioc A (2 * A)).filter fun a ↦
              ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a)) : ℝ) ≤
            9 * (A : ℝ) * ρ := by
        have hterm : ∀ j : Fin L.J,
            (#((Finset.Ioc A (2 * A)).filter fun a ↦
              ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a)) : ℝ) ≤
              9 * (A : ℝ) * (1 / L.primeSum j) := by
          intro j
          have hP2 : 2 ≤ L.P j := by have := L.hP_ge j; omega
          have htk := turan_kubilius_missing_primes (L.P j) (L.Q j) A hP2 (L.hPQ j) hA_ge1
            (hS_pos j)
          have hQ2 : (L.Q j : ℝ) ^ 2 ≤ 2 * (A : ℝ) := by
            have h1 : (L.Q j : ℝ) ^ 2 ≤ ((X : ℝ) ^ (ε / 8)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (L.hQ_top j) 2
            have h2 : ((X : ℝ) ^ (ε / 8)) ^ 2 = (X : ℝ) ^ (ε / 4) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
              congr 1
              ring
            linarith
          have hS_inv_sq : 1 / (L.primeSum j) ^ 2 ≤ 1 / L.primeSum j := by
            have hSj1 := hS_ge1 j
            have hSj0 := hS_pos j
            rw [div_le_div_iff₀ (sq_pos_of_pos hSj0) hSj0]
            nlinarith
          have h4Q : 4 * (L.Q j : ℝ) ^ 2 / (L.primeSum j) ^ 2 ≤
              8 * (A : ℝ) * (1 / L.primeSum j) := by
            calc
              4 * (L.Q j : ℝ) ^ 2 / (L.primeSum j) ^ 2
                = 4 * (L.Q j : ℝ) ^ 2 * (1 / (L.primeSum j) ^ 2) := by ring
              _ ≤ 4 * (2 * (A : ℝ)) * (1 / L.primeSum j) :=
                  mul_le_mul (by linarith) hS_inv_sq (by positivity) (by positivity)
              _ = 8 * (A : ℝ) * (1 / L.primeSum j) := by ring
          calc
            (#((Finset.Ioc A (2 * A)).filter fun a ↦
                ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a)) : ℝ)
              ≤ (A : ℝ) / L.primeSum j + 4 * (L.Q j : ℝ) ^ 2 / (L.primeSum j) ^ 2 := htk
            _ ≤ (A : ℝ) * (1 / L.primeSum j) + 8 * (A : ℝ) * (1 / L.primeSum j) := by
                have : (A : ℝ) / L.primeSum j = (A : ℝ) * (1 / L.primeSum j) := by ring
                linarith
            _ = 9 * (A : ℝ) * (1 / L.primeSum j) := by ring
        calc
          ∑ j : Fin L.J,
              (#((Finset.Ioc A (2 * A)).filter fun a ↦
                ∀ p ∈ (Finset.Ioc (L.P j) (L.Q j)).filter Nat.Prime, ¬ (p ∣ a)) : ℝ)
            ≤ ∑ j : Fin L.J, 9 * (A : ℝ) * (1 / L.primeSum j) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = 9 * (A : ℝ) * ∑ j : Fin L.J, (1 / L.primeSum j) := (Finset.mul_sum ..).symm
          _ ≤ 9 * (A : ℝ) * ρ := by gcongr
      have hsq_bd :
          (#((Finset.Ioc A (2 * A)).filter fun a ↦
            ∃ q : ℕ, q.Prime ∧ L.P L.jZero < q ∧ q ^ 2 ∣ a) : ℝ) ≤ 4 * (A : ℝ) * ρ := by
        have hP0_ge2 : 2 ≤ L.P L.jZero := by have := L.hP_ge L.jZero; omega
        have hcard_sq := card_div_prime_sq_le (L.P L.jZero) A hP0_ge2 hA_ge1
        have hP0_le_sqrt : (L.P L.jZero : ℝ) ≤ Real.sqrt (2 * (A : ℝ)) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
          have hP0_le_Q0 : (L.P L.jZero : ℝ) ≤ (L.Q L.jZero : ℝ) := by
            exact_mod_cast (L.hPQ L.jZero).le
          have h1 : (L.P L.jZero : ℝ) ^ 2 ≤ ((X : ℝ) ^ (ε / 8)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hP0_le_Q0.trans (L.hQ_top L.jZero)) 2
          have h2 : ((X : ℝ) ^ (ε / 8)) ^ 2 = (X : ℝ) ^ (ε / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
            congr 1
            ring
          linarith
        have hP0_pos : (0 : ℝ) < (L.P L.jZero : ℝ) := by positivity
        have hsqrt_le : Real.sqrt (2 * (A : ℝ)) ≤ 2 * (A : ℝ) / (L.P L.jZero : ℝ) := by
          rw [le_div_iff₀ hP0_pos]
          have hsq_eq : Real.sqrt (2 * (A : ℝ)) * Real.sqrt (2 * (A : ℝ)) = 2 * (A : ℝ) :=
            Real.mul_self_sqrt (by positivity)
          have := mul_le_mul_of_nonneg_left hP0_le_sqrt (Real.sqrt_nonneg (2 * (A : ℝ)))
          linarith
        have h4 : 4 * (A : ℝ) / (L.P L.jZero : ℝ) ≤ 4 * (A : ℝ) * ρ := by
          calc
            4 * (A : ℝ) / (L.P L.jZero : ℝ) = 4 * (A : ℝ) * (1 / (L.P L.jZero : ℝ)) := by ring
            _ ≤ 4 * (A : ℝ) * ρ := by gcongr
        have hsum2 :
            2 * (A : ℝ) / (L.P L.jZero : ℝ) + 2 * (A : ℝ) / (L.P L.jZero : ℝ) =
              4 * (A : ℝ) / (L.P L.jZero : ℝ) := by ring
        linarith
      linarith
    calc
      ∑ a ∈ badCof ∩ Finset.Ioc A (2 * A), (1 : ℝ) / (a : ℝ)
        ≤ ∑ _a ∈ badCof ∩ Finset.Ioc A (2 * A), (1 : ℝ) / (A : ℝ) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha_gt : A < a := (Finset.mem_Ioc.mp (Finset.mem_inter.mp ha).2).1
          exact one_div_le_one_div_of_le hA_pos (by exact_mod_cast ha_gt.le)
      _ = (#(badCof ∩ Finset.Ioc A (2 * A)) : ℝ) * (1 / (A : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (13 * ρ * (A : ℝ)) * (1 / (A : ℝ)) := by gcongr
      _ = 13 * ρ := by field_simp
  -- Step 5: Combine over all K dyadic blocks
  have hsum_biUnion :
      ∀ (S : Finset ℕ) (f : ℕ → Finset ℕ),
        ∑ a ∈ S.biUnion f, (1 : ℝ) / (a : ℝ) ≤ ∑ k ∈ S, ∑ a ∈ f k, (1 : ℝ) / (a : ℝ) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | insert k s hks ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hks]
      have hunion := Finset.sum_union_inter (s₁ := f k) (s₂ := s.biUnion f)
        (f := fun a : ℕ ↦ (1 : ℝ) / (a : ℝ))
      have hnonneg : (0 : ℝ) ≤ ∑ a ∈ f k ∩ s.biUnion f, (1 : ℝ) / (a : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
  have hbad_recip : ∑ a ∈ badCof, (1 : ℝ) / (a : ℝ) ≤ (K : ℝ) * (13 * ρ) := by
    calc
      ∑ a ∈ badCof, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ (Finset.range K).biUnion (fun k ↦
            badCof ∩ Finset.Ioc (2 ^ k * A0) (2 * (2 ^ k * A0))), (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity
      _ ≤ ∑ k ∈ Finset.range K,
            ∑ a ∈ badCof ∩ Finset.Ioc (2 ^ k * A0) (2 * (2 ^ k * A0)), (1 : ℝ) / (a : ℝ) :=
          hsum_biUnion _ _
      _ ≤ ∑ _k ∈ Finset.range K, (13 * ρ) := Finset.sum_le_sum hblock_sum
      _ = (K : ℝ) * (13 * ρ) := by simp
  have hK_le : (K : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hexp1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have hfl : (⌊Real.log (X : ℝ) / Real.log 2⌋₊ : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 :=
      Nat.floor_le (by positivity)
    have hdiv : Real.log (X : ℝ) / Real.log 2 ≤ 2 * Real.log (X : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hK_cast : (K : ℝ) = (⌊Real.log (X : ℝ) / Real.log 2⌋₊ : ℝ) + 1 := by
      simp [K]
    linarith
  calc
    (1 / (X : ℝ)) * ∑ n ∈ Finset.Icc X (4 * X), gBad L n
      ≤ (1 / (X : ℝ)) * ∑ a ∈ badCof,
          (#((Finset.Icc X (4 * X)).filter fun n ↦ a ∣ n ∧ (n / a).Prime) : ℝ) := by
        gcongr
    _ ≤ (1 / (X : ℝ)) * ∑ a ∈ badCof,
          (8 * C_pi * (X : ℝ) / Real.log (X : ℝ)) * (1 / (a : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_cheb) (by positivity)
    _ = (8 * C_pi / Real.log (X : ℝ)) * ∑ a ∈ badCof, (1 : ℝ) / (a : ℝ) := by
        rw [← Finset.mul_sum]
        field_simp
    _ ≤ (8 * C_pi / Real.log (X : ℝ)) * ((K : ℝ) * (13 * ρ)) := by gcongr
    _ ≤ (8 * C_pi / Real.log (X : ℝ)) * ((3 * Real.log (X : ℝ)) * (13 * ρ)) := by gcongr
    _ = 312 * C_pi * ρ := by field_simp; ring

/-! ### Multiplicative Average Lower Bound for `gAll` -/

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hexp1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

theorem multAvg_gAll_ge {ε δ₂ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hδ0 : 0 < δ₂) (hδ1 : δ₂ ≤ 1 / 2) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ x : ℝ, (X : ℝ) ≤ x → x ≤ 2 * (X : ℝ) →
      (1 / δ₂) * ∑ n ∈ (Finset.Icc X (4 * X)).filter
        (fun n : ℕ ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ₂),
        gAll X ε n / (n : ℝ) ≥ ε / 16 := by
  obtain ⟨C_M, hC_M, hMert⟩ := mertens_prime_recip_Ioc
  -- Choose X₀ large enough for all asymptotic bounds simultaneously
  have h1 : Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (ε / 4)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 4)).comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun X : ℕ ↦ Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      64 ≤ (X : ℝ) ^ (ε / 4) ∧
      20 / (δ₂ * ε) ≤ (X : ℝ) ^ (ε / 4) ∧
      4 ≤ (X : ℝ) ^ (ε / 2) ∧
      (80 * C_M / ε + 100 / ε ^ 2 + 100) ≤ Real.log (X : ℝ) := by
    have h1a := h1.eventually_ge_atTop 64
    have h1b := h1.eventually_ge_atTop (20 / (δ₂ * ε))
    have h1c := ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
    have h2a := h2.eventually_ge_atTop (80 * C_M / ε + 100 / ε ^ 2 + 100)
    filter_upwards [h1a, h1b, h1c, h2a] with X ha hb hc hd
    exact ⟨ha, hb, hc, hd⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨X₀, fun X hX x hx_lo hx_hi ↦ ?_⟩
  obtain ⟨hX_64, hX_de, hX_4, hlogX_big⟩ := hX₀ X hX
  have hX_ge4 : (4 : ℝ) ≤ (X : ℝ) :=
    real_ge_one_of_rpow_ge_four (by linarith) (by linarith) hX_4
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hx_pos : 0 < x := by linarith
  have hexp_le2 : Real.exp δ₂ ≤ 2 := (Real.exp_le_exp.mpr hδ1).trans exp_half_le_two
  let y : ℝ := 8 * (X : ℝ) ^ (1 - ε / 2)
  let z : ℝ := (1 / 4) * (X : ℝ) ^ (1 - ε / 4)
  have hy_ge2 : (2 : ℝ) ≤ y := by
    have : (1 : ℝ) ≤ (X : ℝ) ^ (1 - ε / 2) := Real.one_le_rpow (by linarith) (by linarith)
    dsimp [y]; linarith
  have hy_le_z : y ≤ z := by
    dsimp [y, z]
    have hsplit : (X : ℝ) ^ (1 - ε / 4) = (X : ℝ) ^ (ε / 4) * (X : ℝ) ^ (1 - ε / 2) := by
      rw [← Real.rpow_add hX_pos]
      congr 1
      ring
    rw [hsplit]
    have hXp : 0 < (X : ℝ) ^ (1 - ε / 2) := Real.rpow_pos_of_pos hX_pos _
    nlinarith
  let Ps : Finset ℕ := (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime
  let Ap : ℕ → Finset ℕ := fun p ↦ Finset.Ioc ⌊x / (p : ℝ)⌋₊ ⌊x * Real.exp δ₂ / (p : ℝ)⌋₊
  let Sx : Finset ℕ := (Finset.Icc X (4 * X)).filter
    fun n ↦ x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp δ₂
  -- Every (p, a) ∈ Ps.sigma Ap produces a distinct element a * p ∈ Sx with gAll = 1
  have hmem_all : ∀ p ∈ Ps, ∀ a ∈ Ap p,
      a * p ∈ Sx ∧ a ∈ allCofactors X ε := by
    intro p hp a ha
    have hp_mem := Finset.mem_filter.mp hp
    have hp_Ioc := Finset.mem_Ioc.mp hp_mem.1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
    have hp_gt_y : y < (p : ℝ) := by
      have h1 := Nat.lt_floor_add_one y
      have h2 : (⌊y⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_Ioc.1
      linarith
    have hp_le_z : (p : ℝ) ≤ z := (Nat.cast_le.mpr hp_Ioc.2).trans (Nat.floor_le (by positivity))
    have ha_Ioc := Finset.mem_Ioc.mp ha
    have ha_gt : x / (p : ℝ) < (a : ℝ) := by
      have h1 := Nat.lt_floor_add_one (x / (p : ℝ))
      have h2 : (⌊x / (p : ℝ)⌋₊ : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast ha_Ioc.1
      linarith
    have ha_le : (a : ℝ) ≤ x * Real.exp δ₂ / (p : ℝ) :=
      (Nat.cast_le.mpr ha_Ioc.2).trans (Nat.floor_le (by positivity))
    have hap_gt_x : x < ((a * p : ℕ) : ℝ) := by
      push_cast
      exact (div_lt_iff₀ hp_pos).mp ha_gt
    have hap_le_xexp : ((a * p : ℕ) : ℝ) ≤ x * Real.exp δ₂ := by
      push_cast
      exact (le_div_iff₀ hp_pos).mp ha_le
    have ha_lo_cof : ⌊(X : ℝ) ^ (ε / 4)⌋₊ < a := by
      have h1 : (X : ℝ) ^ (ε / 4) < (a : ℝ) := by
        calc
          (X : ℝ) ^ (ε / 4) < 4 * (X : ℝ) ^ (ε / 4) := by
            have : (0 : ℝ) < (X : ℝ) ^ (ε / 4) := Real.rpow_pos_of_pos hX_pos _
            linarith
          _ = (X : ℝ) / z := by
            dsimp [z]
            rw [Real.rpow_sub hX_pos, Real.rpow_one]
            field_simp
          _ ≤ x / (p : ℝ) :=
            div_le_div₀ (by linarith) hx_lo hp_pos hp_le_z
          _ < (a : ℝ) := ha_gt
      have h2 : (⌊(X : ℝ) ^ (ε / 4)⌋₊ : ℝ) ≤ (X : ℝ) ^ (ε / 4) := Nat.floor_le (by positivity)
      exact_mod_cast h2.trans_lt h1
    have ha_hi_cof : a ≤ ⌊(X : ℝ) ^ (ε / 2)⌋₊ := by
      have h1 : (a : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 2) := by
        calc
          (a : ℝ) ≤ x * Real.exp δ₂ / (p : ℝ) := ha_le
          _ ≤ (2 * (X : ℝ) * 2) / y :=
            div_le_div₀ (by positivity) (by nlinarith) (by linarith) hp_gt_y.le
          _ = (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 2) := by
            dsimp [y]
            rw [Real.rpow_sub hX_pos, Real.rpow_one]
            field_simp
            ring
      have h2 : (a : ℝ) ≤ (X : ℝ) ^ (ε / 2) := by
        have : (0 : ℝ) ≤ (X : ℝ) ^ (ε / 2) := by positivity
        linarith
      exact Nat.le_floor h2
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hap_gt_x, hap_le_xexp⟩,
      Finset.mem_Ioc.mpr ⟨ha_lo_cof, ha_hi_cof⟩⟩
    · exact_mod_cast (hx_lo.trans_lt hap_gt_x).le
    · have : ((a * p : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by nlinarith
      exact_mod_cast this
  -- Sum over Sx is at least sum over Ps.sigma Ap
  have hsum_ge_sigma :
      ∑ p ∈ Ps, ∑ a ∈ Ap p, (1 : ℝ) / (x * Real.exp δ₂) ≤
        ∑ n ∈ Sx, gAll X ε n / (n : ℝ) := by
    let f : (Σ _ : ℕ, ℕ) → ℕ := fun pa ↦ pa.2 * pa.1
    have hmap : ∀ pa ∈ Ps.sigma Ap, f pa ∈ Sx := fun pa hpa ↦ by
      obtain ⟨hp, ha⟩ := Finset.mem_sigma.mp hpa
      exact (hmem_all pa.1 hp pa.2 ha).1
    have hinj : Set.InjOn f (Ps.sigma Ap : Set (Σ _ : ℕ, ℕ)) := by
      intro pa₁ hpa₁ pa₂ hpa₂ heq
      obtain ⟨hp₁, ha₁⟩ := Finset.mem_sigma.mp hpa₁
      obtain ⟨hp₂, ha₂⟩ := Finset.mem_sigma.mp hpa₂
      have hm₁ := hmem_all pa₁.1 hp₁ pa₁.2 ha₁
      have hm₂ := hmem_all pa₂.1 hp₂ pa₂.2 ha₂
      have hprime₁ : pa₁.1.Prime := (Finset.mem_filter.mp hp₁).2
      have hprime₂ : pa₂.1.Prime := (Finset.mem_filter.mp hp₂).2
      have hn : f pa₁ ∈ Finset.Icc X (4 * X) := (Finset.mem_filter.mp hm₁.1).1
      have hdiv₁ : pa₁.2 ∣ f pa₁ := dvd_mul_right pa₁.2 pa₁.1
      have hdiv₂ : pa₂.2 ∣ f pa₁ := heq ▸ dvd_mul_right pa₂.2 pa₂.1
      have ha₁_pos : 0 < pa₁.2 := by
        have := (Finset.mem_Ioc.mp hm₁.2).1; omega
      have ha₂_pos : 0 < pa₂.2 := by
        have := (Finset.mem_Ioc.mp hm₂.2).1; omega
      have hq₁ : f pa₁ / pa₁.2 = pa₁.1 := Nat.mul_div_right pa₁.1 ha₁_pos
      have hq₂ : f pa₁ / pa₂.2 = pa₂.1 := by
        dsimp [f] at heq ⊢
        rw [heq, Nat.mul_div_right pa₂.1 ha₂_pos]
      have ha_eq : pa₁.2 = pa₂.2 :=
        (unique_large_prime_factor hε0 hε1 hX_4 hn).2 pa₁.2 hm₁.2 pa₂.2 hm₂.2 hdiv₁ hdiv₂
          (hq₁ ▸ hprime₁) (hq₂ ▸ hprime₂)
      have hp_eq : pa₁.1 = pa₂.1 := by
        dsimp [f] at heq
        rw [ha_eq] at heq
        exact Nat.eq_of_mul_eq_mul_left ha₂_pos heq
      cases pa₁; cases pa₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hp_eq ha_eq ⊢
      exact ⟨hp_eq, ha_eq⟩
    calc
      ∑ p ∈ Ps, ∑ a ∈ Ap p, (1 : ℝ) / (x * Real.exp δ₂)
        = ∑ pa ∈ Ps.sigma Ap, (1 : ℝ) / (x * Real.exp δ₂) :=
          (Finset.sum_sigma Ps Ap (fun _ ↦ (1 : ℝ) / (x * Real.exp δ₂))).symm
      _ ≤ ∑ pa ∈ Ps.sigma Ap, gAll X ε (f pa) / ((f pa : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun pa hpa ↦ ?_
          obtain ⟨hp, ha⟩ := Finset.mem_sigma.mp hpa
          have hm := hmem_all pa.1 hp pa.2 ha
          have ha_pos : 0 < pa.2 := by have := (Finset.mem_Ioc.mp hm.2).1; omega
          have hprime : pa.1.Prime := (Finset.mem_filter.mp hp).2
          have hg1 : gAll X ε (f pa) = 1 := by
            unfold gAll
            rw [ite_eq_left ⟨(Finset.mem_filter.mp hm.1).1, pa.2, hm.2, dvd_mul_right pa.2 pa.1,
              by simpa [f, Nat.mul_div_right pa.1 ha_pos] using hprime⟩]
          rw [hg1]
          have hfp_pos : (0 : ℝ) < ((f pa : ℕ) : ℝ) := by
            have := (Finset.mem_filter.mp hm.1).2.1
            linarith
          have hfp_le : ((f pa : ℕ) : ℝ) ≤ x * Real.exp δ₂ := (Finset.mem_filter.mp hm.1).2.2
          exact one_div_le_one_div_of_le hfp_pos hfp_le
      _ = ∑ n ∈ (Ps.sigma Ap).image f, gAll X ε n / (n : ℝ) :=
          (Finset.sum_image (f := fun n : ℕ ↦ gAll X ε n / (n : ℝ))
            fun a ha b hb h ↦ hinj ha hb h).symm
      _ ≤ ∑ n ∈ Sx, gAll X ε n / (n : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦ ?_
          · intro n hn
            obtain ⟨pa, hpa, rfl⟩ := Finset.mem_image.mp hn
            exact hmap pa hpa
          · exact div_nonneg (gAll_nonneg X ε n) (Nat.cast_nonneg n)
  -- Lower bound each #Ap p
  have hAp_lo : ∀ p ∈ Ps,
      x * (Real.exp δ₂ - 1) / (p : ℝ) - 1 ≤ (#(Ap p) : ℝ) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp δ₂ := Real.one_le_exp hδ0.le
    have hle : ⌊x / (p : ℝ)⌋₊ ≤ ⌊x * Real.exp δ₂ / (p : ℝ)⌋₊ :=
      Nat.floor_le_floor (div_le_div_of_nonneg_right (by nlinarith) hp_pos.le)
    simp only [Ap, Nat.card_Ioc, Nat.cast_sub hle]
    have hhi := Nat.lt_floor_add_one (x * Real.exp δ₂ / (p : ℝ))
    have hlo : (⌊x / (p : ℝ)⌋₊ : ℝ) ≤ x / (p : ℝ) := Nat.floor_le (by positivity)
    have hdiff : x * Real.exp δ₂ / (p : ℝ) - x / (p : ℝ) = x * (Real.exp δ₂ - 1) / (p : ℝ) := by
      ring
    linarith
  have hsum_lo :
      ((Real.exp δ₂ - 1) / Real.exp δ₂) * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) -
        (#Ps : ℝ) / (x * Real.exp δ₂) ≤
        ∑ p ∈ Ps, ∑ _a ∈ Ap p, (1 : ℝ) / (x * Real.exp δ₂) := by
    have hterm : ∀ p ∈ Ps,
        ((Real.exp δ₂ - 1) / Real.exp δ₂) * ((1 : ℝ) / (p : ℝ)) - 1 / (x * Real.exp δ₂) ≤
          ∑ _a ∈ Ap p, (1 : ℝ) / (x * Real.exp δ₂) := by
      intro p hp
      rw [Finset.sum_const, nsmul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_right (hAp_lo p hp)
        (show (0 : ℝ) ≤ 1 / (x * Real.exp δ₂) by positivity)
      calc
        ((Real.exp δ₂ - 1) / Real.exp δ₂) * ((1 : ℝ) / (p : ℝ)) - 1 / (x * Real.exp δ₂)
          = (x * (Real.exp δ₂ - 1) / (p : ℝ) - 1) * (1 / (x * Real.exp δ₂)) := by
            field_simp
        _ ≤ (#(Ap p) : ℝ) * (1 / (x * Real.exp δ₂)) := h1
    calc
      ((Real.exp δ₂ - 1) / Real.exp δ₂) * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) -
          (#Ps : ℝ) / (x * Real.exp δ₂)
        = ∑ p ∈ Ps, (((Real.exp δ₂ - 1) / Real.exp δ₂) * ((1 : ℝ) / (p : ℝ)) -
            1 / (x * Real.exp δ₂)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ p ∈ Ps, ∑ _a ∈ Ap p, (1 : ℝ) / (x * Real.exp δ₂) := Finset.sum_le_sum hterm
  -- Bound the Mertens prime reciprocal sum
  have hlog_y_lo : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log y := by
    have h1 : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ y := by
      dsimp [y]
      calc
        (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ (1 - ε / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ 8 * (X : ℝ) ^ (1 - ε / 2) := by
          have : (0 : ℝ) ≤ (X : ℝ) ^ (1 - ε / 2) := by positivity
          linarith
    have h2 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) h1
    rwa [Real.log_rpow hX_pos] at h2
  have hlog_y_pos : 0 < Real.log y := by
    have : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
    linarith
  have hlog_ratio : 1 + ε / 4 ≤ Real.log z / Real.log y := by
    have hlogz : Real.log z = (1 - ε / 4) * Real.log (X : ℝ) - Real.log 4 := by
      dsimp [z]
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hX_pos _).ne',
        Real.log_rpow hX_pos, Real.log_div (by norm_num) (by norm_num), Real.log_one]
      ring
    have hlogy : Real.log y = (1 - ε / 2) * Real.log (X : ℝ) + Real.log 8 := by
      dsimp [y]
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hX_pos _).ne', Real.log_rpow hX_pos]
      ring
    rw [le_div_iff₀ hlog_y_pos, hlogz, hlogy]
    have hlog4 : Real.log 4 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
    have hlog8 : Real.log 8 ≤ 8 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num); linarith
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlog8_nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    have hquad : (100 / ε ^ 2 : ℝ) ≤ Real.log (X : ℝ) := by
      have : (0 : ℝ) ≤ 80 * C_M / ε := by positivity
      linarith
    have hmul_eps : (100 : ℝ) ≤ ε ^ 2 * Real.log (X : ℝ) := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos hε0)).mp hquad
      linarith
    nlinarith only [hε0, hε1, hlog4, hlog8, hlog4_nn, hlog8_nn, hmul_eps]
  have hlog_log_ratio : ε / 5 ≤ Real.log (Real.log z / Real.log y) := by
    have h1 : Real.log (1 + ε / 4) ≤ Real.log (Real.log z / Real.log y) :=
      Real.log_le_log (by linarith) hlog_ratio
    have h2 : (ε / 4) / (1 + ε / 4) ≤ Real.log (1 + ε / 4) := by
      have hpos : 0 < 1 + ε / 4 := by linarith
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hinv
      have hident : 1 - (1 + ε / 4)⁻¹ = (ε / 4) / (1 + ε / 4) := by field_simp; ring
      linarith
    have h3 : ε / 5 ≤ (ε / 4) / (1 + ε / 4) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith only [hε0, hε1]
    linarith
  have hmert_lo : 7 * ε / 40 ≤ ∑ p ∈ Ps, (1 : ℝ) / (p : ℝ) := by
    have hm := hMert y z hy_ge2 hy_le_z
    have herr : C_M / Real.log y ≤ ε / 40 := by
      have hlogX_C : 80 * C_M / ε ≤ Real.log (X : ℝ) := by
        have : (0 : ℝ) ≤ 100 / ε ^ 2 := by positivity
        linarith
      rw [div_le_iff₀ hlog_y_pos]
      have h2 : 80 * C_M ≤ Real.log (X : ℝ) * ε := (div_le_iff₀ hε0).mp hlogX_C
      nlinarith only [hε0, hlog_y_lo, h2]
    change |∑ p ∈ Ps, (1 : ℝ) / (p : ℝ) - Real.log (Real.log z / Real.log y)| ≤ C_M / Real.log y at hm
    rw [abs_le] at hm
    linarith
  -- Bound the error term #Ps / (δ₂ * x * exp δ₂) ≤ ε / 80
  have hPs_err : (#Ps : ℝ) / (δ₂ * x * Real.exp δ₂) ≤ ε / 80 := by
    have hPs_le : (#Ps : ℝ) ≤ z := by
      have h1 : #Ps ≤ ⌊z⌋₊ := by
        calc
          #Ps ≤ #(Finset.Ioc ⌊y⌋₊ ⌊z⌋₊) := Finset.card_le_card (Finset.filter_subset _ _)
          _ = ⌊z⌋₊ - ⌊y⌋₊ := Nat.card_Ioc _ _
          _ ≤ ⌊z⌋₊ := Nat.sub_le _ _
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp δ₂ := Real.one_le_exp hδ0.le
    calc
      (#Ps : ℝ) / (δ₂ * x * Real.exp δ₂)
        ≤ z / (δ₂ * (X : ℝ) * 1) := by
          refine div_le_div₀ (by positivity) hPs_le (by positivity) ?_
          exact mul_le_mul (mul_le_mul_of_nonneg_left hx_lo hδ0.le) hexp_ge1 (by norm_num)
            (by positivity)
      _ = 1 / (4 * δ₂ * (X : ℝ) ^ (ε / 4)) := by
          dsimp [z]
          rw [Real.rpow_sub hX_pos, Real.rpow_one]
          field_simp
      _ ≤ ε / 80 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have h1 : 20 ≤ (X : ℝ) ^ (ε / 4) * (δ₂ * ε) :=
            (div_le_iff₀ (mul_pos hδ0 hε0)).mp hX_de
          nlinarith only [h1]
  -- Bound (exp δ₂ - 1) / (δ₂ * exp δ₂) ≥ 1 / 2
  have hfac_ge : (1 / 2 : ℝ) ≤ (Real.exp δ₂ - 1) / (δ₂ * Real.exp δ₂) := by
    rw [le_div_iff₀ (mul_pos hδ0 (Real.exp_pos δ₂))]
    have h1 : δ₂ + 1 ≤ Real.exp δ₂ := Real.add_one_le_exp δ₂
    nlinarith only [hδ0, h1, hexp_le2]
  -- Combine all bounds
  have hcomb :
      (1 / δ₂) * ∑ n ∈ Sx, gAll X ε n / (n : ℝ) ≥
        ((Real.exp δ₂ - 1) / (δ₂ * Real.exp δ₂)) * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) -
          (#Ps : ℝ) / (δ₂ * x * Real.exp δ₂) := by
    have h1 := mul_le_mul_of_nonneg_left (hsum_lo.trans hsum_ge_sigma)
      (show (0 : ℝ) ≤ 1 / δ₂ by positivity)
    have heq :
        (1 / δ₂) * (((Real.exp δ₂ - 1) / Real.exp δ₂) * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) -
          (#Ps : ℝ) / (x * Real.exp δ₂)) =
        ((Real.exp δ₂ - 1) / (δ₂ * Real.exp δ₂)) * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) -
          (#Ps : ℝ) / (δ₂ * x * Real.exp δ₂) := by ring
    linarith
  have hprod_ge : (1 / 2 : ℝ) * (7 * ε / 40) ≤
      ((Real.exp δ₂ - 1) / (δ₂ * Real.exp δ₂)) * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) :=
    mul_le_mul hfac_ge hmert_lo (by positivity) (by positivity)
  linarith

/-! ### Construction of the Scale Ladder (`exists_scaleLadder`) -/

private lemma sum_range_inv_mul_succ (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
      1 - 1 / ((J : ℝ) + 1) := by
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma sum_fin_inv_mul_succ_le (J : ℕ) :
    ∑ j : Fin J, (1 : ℝ) / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)))]
  rw [sum_range_inv_mul_succ]
  have : (0 : ℝ) ≤ 1 / ((J : ℝ) + 1) := by positivity
  linarith

private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]

private lemma log_add_one_le_self {x : ℝ} (hx : 1 ≤ x) : Real.log x + 1 ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (show 0 < x by linarith)]

private lemma log_le_mul_add_log_inv {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ c * x + Real.log (1 / c) := by
  have h1 : x = (c * x) * (1 / c) := by field_simp
  have h2 : Real.log x = Real.log (c * x) + Real.log (1 / c) := by
    conv_lhs => rw [h1]
    exact Real.log_mul (mul_pos hc hx).ne' (one_div_pos.mpr hc).ne'
  linarith [log_le_self_of_pos (mul_pos hc hx)]

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

private lemma floor_exp_bounds {u : ℝ} (hu : 2 ≤ u) :
    4 ≤ ⌊Real.exp u⌋₊ ∧
    u - 1 ≤ Real.log (⌊Real.exp u⌋₊ : ℝ) ∧
    Real.log (⌊Real.exp u⌋₊ : ℝ) ≤ u := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith only [hexp1, hsq]
  have hexp_ge4 : (4 : ℝ) ≤ Real.exp u := hexp2.trans (Real.exp_le_exp.mpr hu)
  have hfl_ge4 : 4 ≤ ⌊Real.exp u⌋₊ := Nat.le_floor hexp_ge4
  have hfl_pos : (0 : ℝ) < (⌊Real.exp u⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊Real.exp u⌋₊ by omega)
  have hfl_le : (⌊Real.exp u⌋₊ : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hfl_lo : Real.exp u / 2 ≤ (⌊Real.exp u⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp u)
    linarith
  refine ⟨hfl_ge4, ?_, ?_⟩
  · have hlog := Real.log_le_log (by positivity) hfl_lo
    rw [Real.log_div (Real.exp_pos u).ne' (by norm_num), Real.log_exp] at hlog
    linarith [log_two_le_one]
  · have hlog := Real.log_le_log hfl_pos hfl_le
    rwa [Real.log_exp] at hlog

private lemma log_factorial_le_mul_log {n : ℕ} (_hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac_le : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc
    Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hfac_pos hfac_le
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

/-! #### Inductive Tower Sequence for `exists_scaleLadder` -/

private noncomputable def towerC0 (αTop ρ C_M : ℝ) : ℝ :=
  max 100 (Real.log (64 / αTop) + 10 / ρ + C_M + 10)

private noncomputable def towerAlpha (αTop : ℝ) (j : ℕ) : ℝ :=
  αTop * (1 - 1 / (2 : ℝ) ^ (j + 1))

private noncomputable def towerGap (αTop : ℝ) (j : ℕ) : ℝ :=
  αTop / (2 : ℝ) ^ (j + 2)

private noncomputable def towerM (ρ : ℝ) (j : ℕ) : ℝ :=
  (2 / ρ) * (((j : ℝ) + 1) * ((j : ℝ) + 2)) + 2

private noncomputable def towerB (αTop ρ : ℝ) (j : ℕ) : ℝ :=
  (16 / towerGap αTop j) * Real.exp (towerM ρ j)

private noncomputable def towerL (αTop ρ C_M : ℝ) : ℕ → ℝ
  | 0 => 40000 * towerC0 αTop ρ C_M / towerGap αTop 0
  | j + 1 => Real.exp ((towerGap αTop j / 32) * towerL αTop ρ C_M j)

private noncomputable def towerU (αTop ρ C_M : ℝ) (j : ℕ) : ℝ :=
  Real.exp (towerM ρ j) * towerL αTop ρ C_M j

private lemma towerGap_pos {αTop : ℝ} (hα : 0 < αTop) (j : ℕ) : 0 < towerGap αTop j := by
  unfold towerGap
  positivity

private lemma towerGap_eq_sub (αTop : ℝ) (j : ℕ) :
    towerAlpha αTop (j + 1) - towerAlpha αTop j = towerGap αTop j := by
  unfold towerAlpha towerGap
  rw [pow_succ (2 : ℝ) (j + 1)]
  field_simp
  ring

private lemma towerC0_bounds {αTop ρ C_M : ℝ} (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hCM : 0 < C_M) :
    100 ≤ towerC0 αTop ρ C_M ∧
    Real.log (64 / αTop) ≤ towerC0 αTop ρ C_M ∧
    10 / ρ ≤ towerC0 αTop ρ C_M ∧
    C_M + 10 ≤ towerC0 αTop ρ C_M ∧
    Real.log (1 / ρ) ≤ towerC0 αTop ρ C_M := by
  have hlog64_nn : 0 ≤ Real.log (64 / αTop) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hα0]
    linarith
  have h1 : 100 ≤ towerC0 αTop ρ C_M := le_max_left _ _
  have h2 : Real.log (64 / αTop) + 10 / ρ + C_M + 10 ≤ towerC0 αTop ρ C_M := le_max_right _ _
  have h10rho_pos : 0 < 10 / ρ := by positivity
  have h1le10 : 1 / ρ ≤ 10 / ρ := by
    rw [div_le_div_iff_of_pos_right hρ0]
    norm_num
  have hlog_rho : Real.log (1 / ρ) ≤ 10 / ρ :=
    (log_le_self_of_pos (one_div_pos.mpr hρ0)).trans h1le10
  refine ⟨h1, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma towerL_inv {αTop ρ C_M : ℝ} (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hCM : 0 < C_M) (j : ℕ) :
    towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 ≤
      (towerGap αTop j / 10000) * towerL αTop ρ C_M j := by
  obtain ⟨hC100, hClog, _, _, _⟩ := towerC0_bounds hα0 hα1 hρ0 hCM
  induction j with
  | zero =>
    unfold towerL
    have hg0 : towerGap αTop 0 ≠ 0 := (towerGap_pos hα0 0).ne'
    simp only [Nat.cast_zero]
    field_simp
    ring_nf
    rfl
  | succ k ih =>
    let C0 := towerC0 αTop ρ C_M
    let A := (towerGap αTop k / 32) * towerL αTop ρ C_M k
    have hA_ge : 300 * C0 * ((k : ℝ) + 2) ^ 2 ≤ A := by
      have hscale : A = (10000 / 32 : ℝ) * ((towerGap αTop k / 10000) * towerL αTop ρ C_M k) := by
        dsimp [A]; ring
      have hnn : 0 ≤ C0 * ((k : ℝ) + 2) ^ 2 := by positivity
      dsimp [C0] at hnn ⊢
      linarith
    have hg1_pos : 0 < towerGap αTop (k + 1) := towerGap_pos hα0 (k + 1)
    have hrhs_pos : 0 < (10000 / towerGap αTop (k + 1)) * C0 * (((k + 1 : ℕ) : ℝ) + 2) ^ 2 := by
      positivity
    -- Show log of RHS ≤ A
    have hlog_rhs :
        Real.log ((10000 / towerGap αTop (k + 1)) * C0 * (((k + 1 : ℕ) : ℝ) + 2) ^ 2) ≤ A := by
      have hrewrite :
          (10000 / towerGap αTop (k + 1)) * C0 * (((k + 1 : ℕ) : ℝ) + 2) ^ 2 =
            ((10000 / 64) * (64 / αTop)) * ((2 : ℝ) ^ (k + 3) * (C0 * ((k : ℝ) + 3) ^ 2)) := by
        unfold towerGap
        push_cast
        field_simp
        ring
      rw [hrewrite]
      have hpos1 : 0 < (10000 / 64 : ℝ) * (64 / αTop) := by positivity
      have hpos2 : 0 < (2 : ℝ) ^ (k + 3) * (C0 * ((k : ℝ) + 3) ^ 2) := by positivity
      have hpos3 : 0 < C0 * ((k : ℝ) + 3) ^ 2 := by positivity
      rw [Real.log_mul hpos1.ne' hpos2.ne',
        Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) hpos3.ne',
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      have hl1 : Real.log (10000 / 64 : ℝ) ≤ 200 := by
        linarith [log_le_self_of_pos (show (0 : ℝ) < 10000 / 64 by norm_num)]
      have hl2 : Real.log C0 ≤ C0 := log_le_self_of_pos (by linarith)
      have hl3 : Real.log ((k : ℝ) + 3) ≤ (k : ℝ) + 3 := log_le_self_of_pos (by positivity)
      have h2l : ((k + 3 : ℕ) : ℝ) * Real.log 2 ≤ ((k : ℝ) + 3) := by
        push_cast
        nlinarith only [log_two_le_one]
      have hk_sq : (k : ℝ) + 3 ≤ ((k : ℝ) + 2) ^ 2 := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith only [hk_nn]
      have hC_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith only [hk_nn]
      have hsum_le :
          Real.log (10000 / 64 : ℝ) + Real.log (64 / αTop) +
            (((k + 3 : ℕ) : ℝ) * Real.log 2 +
              (Real.log C0 + (2 : ℝ) * Real.log ((k : ℝ) + 3))) ≤
          300 * C0 * ((k : ℝ) + 2) ^ 2 := by
        nlinarith only [hC100, hClog, hl1, hl2, hl3, h2l, hk_sq, hC_ge1]
      exact hsum_le.trans hA_ge
    have hexp := Real.exp_le_exp.mpr hlog_rhs
    rw [Real.exp_log hrhs_pos] at hexp
    change C0 * (((k + 1 : ℕ) : ℝ) + 2) ^ 2 ≤ (towerGap αTop (k + 1) / 10000) * Real.exp A
    have hmul := mul_le_mul_of_nonneg_left hexp
      (show (0 : ℝ) ≤ towerGap αTop (k + 1) / 10000 by positivity)
    calc
      C0 * (((k + 1 : ℕ) : ℝ) + 2) ^ 2
        = (towerGap αTop (k + 1) / 10000) *
            ((10000 / towerGap αTop (k + 1)) * C0 * (((k + 1 : ℕ) : ℝ) + 2) ^ 2) := by
          field_simp
      _ ≤ (towerGap αTop (k + 1) / 10000) * Real.exp A := hmul

private lemma towerL_ge_two_pow {αTop ρ C_M : ℝ} (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hCM : 0 < C_M) (j : ℕ) :
    (2 : ℝ) ^ (j + 2) ≤ towerL αTop ρ C_M j ∧
    10000 * towerC0 αTop ρ C_M ≤ towerL αTop ρ C_M j := by
  have hinv := towerL_inv hα0 hα1 hρ0 hCM j
  obtain ⟨hC100, _, _, _, _⟩ := towerC0_bounds hα0 hα1 hρ0 hCM
  have hg_pos : 0 < towerGap αTop j := towerGap_pos hα0 j
  have hL_ge :
      (10000 / towerGap αTop j) * towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 ≤
        towerL αTop ρ C_M j := by
    have h1 := mul_le_mul_of_nonneg_left hinv (show (0 : ℝ) ≤ 10000 / towerGap αTop j by positivity)
    have h2 : (10000 / towerGap αTop j) * ((towerGap αTop j / 10000) * towerL αTop ρ C_M j) =
        towerL αTop ρ C_M j := by field_simp
    linarith
  have hdiv_ge : (2 : ℝ) ^ (j + 2) ≤ 10000 / towerGap αTop j := by
    unfold towerGap
    rw [le_div_iff₀ (by positivity)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j + 2) := by positivity
    have : (2 : ℝ) ^ (j + 2) * (αTop / (2 : ℝ) ^ (j + 2)) = αTop := by field_simp
    linarith
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 2) := one_le_pow₀ (by norm_num)
  have hsq_ge1 : (1 : ℝ) ≤ ((j : ℝ) + 2) ^ 2 := by
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith only [this]
  constructor
  · have hC1 : (1 : ℝ) ≤ towerC0 αTop ρ C_M := by linarith
    calc
      (2 : ℝ) ^ (j + 2) ≤ (10000 / towerGap αTop j) * 1 * 1 := by linarith
      _ ≤ (10000 / towerGap αTop j) * towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 := by gcongr
      _ ≤ towerL αTop ρ C_M j := hL_ge
  · have hinv_ge : (10000 : ℝ) ≤ 10000 / towerGap αTop j := by
      rw [le_div_iff₀ hg_pos]
      have hg_le1 : towerGap αTop j ≤ 1 := by
        unfold towerGap
        rw [div_le_one (by positivity)]
        linarith
      nlinarith only [hg_le1]
    calc
      10000 * towerC0 αTop ρ C_M
        = 10000 * towerC0 αTop ρ C_M * 1 := by ring
      _ ≤ (10000 / towerGap αTop j) * towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 := by gcongr
      _ ≤ towerL αTop ρ C_M j := hL_ge

private lemma log_towerB_le {αTop ρ C_M : ℝ} (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hCM : 0 < C_M) (j : ℕ) :
    Real.log (towerB αTop ρ j) ≤ 3 * towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 := by
  obtain ⟨hC100, hClog, hCrho, _, _⟩ := towerC0_bounds hα0 hα1 hρ0 hCM
  unfold towerB towerM towerGap
  have hrew :
      16 / (αTop / (2 : ℝ) ^ (j + 2)) *
          Real.exp (2 / ρ * (((j : ℝ) + 1) * ((j : ℝ) + 2)) + 2) =
        ((16 / αTop) * (2 : ℝ) ^ (j + 2)) *
          Real.exp (2 / ρ * (((j : ℝ) + 1) * ((j : ℝ) + 2)) + 2) := by
    field_simp
  rw [hrew, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have h1 : Real.log (16 / αTop) ≤ Real.log (64 / αTop) :=
    Real.log_le_log (by positivity) (by gcongr; norm_num)
  have h2 : ((j + 2 : ℕ) : ℝ) * Real.log 2 ≤ (j : ℝ) + 2 := by
    push_cast
    nlinarith only [log_two_le_one]
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h3 : (2 / ρ) * (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤ towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 := by
    have : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith only [hj_nn]
    have h2rho : 2 / ρ ≤ towerC0 αTop ρ C_M := by
      have h2le10 : 2 / ρ ≤ 10 / ρ := by
        rw [div_le_div_iff_of_pos_right hρ0]; norm_num
      linarith
    exact mul_le_mul h2rho this (by positivity) (by linarith)
  have hsq1 : (1 : ℝ) ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith only [hj_nn]
  have hj2_sq : (j : ℝ) + 2 ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith only [hj_nn]
  nlinarith only [hC100, hClog, h1, h2, h3, hsq1, hj2_sq]

private lemma towerB_mul_L_lt_next {αTop ρ C_M : ℝ} (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hCM : 0 < C_M) (j : ℕ) :
    towerB αTop ρ j * towerL αTop ρ C_M j < towerL αTop ρ C_M (j + 1) := by
  obtain ⟨hC100, hClog, _, _, _⟩ := towerC0_bounds hα0 hα1 hρ0 hCM
  have hinv := towerL_inv hα0 hα1 hρ0 hCM j
  have hL_pos : 0 < towerL αTop ρ C_M j := by
    have := (towerL_ge_two_pow hα0 hα1 hρ0 hCM j).1
    have : (0 : ℝ) < (2 : ℝ) ^ (j + 2) := by positivity
    linarith
  have hg_pos : 0 < towerGap αTop j := towerGap_pos hα0 j
  have hB_pos : 0 < towerB αTop ρ j := by unfold towerB; positivity
  have hlogB := log_towerB_le hα0 hα1 hρ0 hCM j
  have hlogL :
      Real.log (towerL αTop ρ C_M j) ≤
        (towerGap αTop j / 64) * towerL αTop ρ C_M j +
          2 * towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 := by
    have h1 := log_le_mul_add_log_inv hL_pos (show 0 < towerGap αTop j / 64 by positivity)
    have h2 : Real.log (1 / (towerGap αTop j / 64)) =
        Real.log (64 / αTop) + ((j + 2 : ℕ) : ℝ) * Real.log 2 := by
      have heq : 1 / (towerGap αTop j / 64) = (64 / αTop) * (2 : ℝ) ^ (j + 2) := by
        unfold towerGap; field_simp
      rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have h3 : ((j + 2 : ℕ) : ℝ) * Real.log 2 ≤ (j : ℝ) + 2 := by
      push_cast; nlinarith only [log_two_le_one]
    have h4 : Real.log (1 / (towerGap αTop j / 64)) ≤
        2 * towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 := by
      rw [h2]
      have hsq1 : (1 : ℝ) ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith only [hj_nn]
      have hj2_sq : (j : ℝ) + 2 ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith only [hj_nn]
      nlinarith only [hC100, hClog, h3, hsq1, hj2_sq]
    linarith
  have hlog_lt :
      Real.log (towerB αTop ρ j * towerL αTop ρ C_M j) <
        (towerGap αTop j / 32) * towerL αTop ρ C_M j := by
    rw [Real.log_mul hB_pos.ne' hL_pos.ne']
    have hC_pos : 0 < towerC0 αTop ρ C_M * ((j : ℝ) + 2) ^ 2 := by positivity
    have hscale1 : (towerGap αTop j / 64) * towerL αTop ρ C_M j =
        (10000 / 64 : ℝ) * ((towerGap αTop j / 10000) * towerL αTop ρ C_M j) := by ring
    have hscale2 : (towerGap αTop j / 32) * towerL αTop ρ C_M j =
        (10000 / 32 : ℝ) * ((towerGap αTop j / 10000) * towerL αTop ρ C_M j) := by ring
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rw [Real.exp_log (mul_pos hB_pos hL_pos)] at hexp
  exact hexp

private lemma towerB_le_rpow {αTop ρ C_M : ℝ} (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hCM : 0 < C_M) {j : ℕ} (hj : 1 ≤ j) :
    towerB αTop ρ j ≤ (towerL αTop ρ C_M j) ^ ((1 : ℝ) / 20) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hinv := towerL_inv hα0 hα1 hρ0 hCM i
  have hlogB := log_towerB_le hα0 hα1 hρ0 hCM (i + 1)
  have hB_pos : 0 < towerB αTop ρ (i + 1) := by
    unfold towerB
    have := towerGap_pos hα0 (i + 1)
    positivity
  have hlog_le :
      Real.log (towerB αTop ρ (i + 1)) ≤
        (1 / 20 : ℝ) * ((towerGap αTop i / 32) * towerL αTop ρ C_M i) := by
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hquad : (((i + 1 : ℕ) : ℝ) + 2) ^ 2 ≤ (9 / 4 : ℝ) * ((i : ℝ) + 2) ^ 2 := by
      push_cast; nlinarith only [hi_nn]
    have hC_pos : 0 < towerC0 αTop ρ C_M := by
      linarith [(towerC0_bounds hα0 hα1 hρ0 hCM).1]
    have h1 : 3 * towerC0 αTop ρ C_M * (((i + 1 : ℕ) : ℝ) + 2) ^ 2 ≤
        7 * towerC0 αTop ρ C_M * ((i : ℝ) + 2) ^ 2 := by
      nlinarith only [hC_pos, hquad]
    have hscale : (1 / 20 : ℝ) * ((towerGap αTop i / 32) * towerL αTop ρ C_M i) =
        (10000 / 640 : ℝ) * ((towerGap αTop i / 10000) * towerL αTop ρ C_M i) := by ring
    have hnn : 0 ≤ towerC0 αTop ρ C_M * ((i : ℝ) + 2) ^ 2 := by positivity
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hB_pos] at hexp
  calc
    towerB αTop ρ (i + 1)
      ≤ Real.exp ((1 / 20 : ℝ) * ((towerGap αTop i / 32) * towerL αTop ρ C_M i)) := hexp
    _ = (Real.exp ((towerGap αTop i / 32) * towerL αTop ρ C_M i)) ^ ((1 : ℝ) / 20) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        ring_nf
    _ = (towerL αTop ρ C_M (i + 1)) ^ ((1 : ℝ) / 20) := rfl

private lemma log_towerL_ge_quad {αTop ρ C_M : ℝ} (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hCM : 0 < C_M) {j : ℕ} (hj : 1 ≤ j) :
    300 * towerC0 αTop ρ C_M * ((j : ℝ) + 1) ^ 2 ≤ Real.log (towerL αTop ρ C_M j) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hinv := towerL_inv hα0 hα1 hρ0 hCM i
  change 300 * towerC0 αTop ρ C_M * (((i + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
    Real.log (Real.exp ((towerGap αTop i / 32) * towerL αTop ρ C_M i))
  rw [Real.log_exp]
  push_cast
  have hscale : (towerGap αTop i / 32) * towerL αTop ρ C_M i =
      (10000 / 32 : ℝ) * ((towerGap αTop i / 10000) * towerL αTop ρ C_M i) := by ring
  have hnn : 0 ≤ towerC0 αTop ρ C_M * ((i : ℝ) + 2) ^ 2 := by
    have : 0 ≤ towerC0 αTop ρ C_M := by linarith [(towerC0_bounds hα0 hα1 hρ0 hCM).1]
    positivity
  have hsq : ((i : ℝ) + 1 + 1) ^ 2 = ((i : ℝ) + 2) ^ 2 := by ring
  rw [hsq]
  linarith

/-! #### Finite Truncated Log-Ladder (Unifying Case 1 and Case 2) -/

open scoped Classical in
private lemma exists_truncated_log_ladder {ε αTop ρ C_M : ℝ}
    (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20) (hρ0 : 0 < ρ) (hCM : 0 < C_M)
    {X : ℕ} (hX_log : 2 ≤ Real.log (X : ℝ))
    (hT_gt1 : towerL αTop ρ C_M 1 < (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20)) :
    ∃ (J : ℕ) (hJ : 2 ≤ J) (L_fin U_fin : Fin J → ℝ),
      (∀ j : Fin J, j.val + 1 < J →
        L_fin j = towerL αTop ρ C_M j.val ∧ U_fin j = towerU αTop ρ C_M j.val) ∧
      (Real.log (X : ℝ)) ^ ((19 : ℝ) / 21) ≤ L_fin ⟨J - 1, by omega⟩ ∧
      L_fin ⟨J - 1, by omega⟩ ≤ (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) ∧
      U_fin ⟨J - 1, by omega⟩ = min (ε / 8) (αTop / 4) * Real.log (X : ℝ) ∧
      (∀ (j : Fin J) (_hj : 0 < j.val),
        let j' : Fin J := ⟨j.val - 1, by omega⟩
        towerB αTop ρ j'.val * L_fin j' ≤ L_fin j ∧
        L_fin j ≤ Real.exp ((towerGap αTop j'.val / 32) * L_fin j')) ∧
      100 * towerC0 αTop ρ C_M * (J : ℝ) ^ 2 ≤ Real.log (Real.log (X : ℝ)) := by
  let T : ℝ := (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hex : ∃ m : ℕ, T ≤ towerL αTop ρ C_M (m + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_gt T
    refine ⟨m, ?_⟩
    have hpow := (towerL_ge_two_pow hα0 hα1 hρ0 hCM (m + 1)).1
    have hnat : (m : ℝ) ≤ (2 : ℝ) ^ (m + 3) := by
      have : m ≤ 2 ^ (m + 3) := (Nat.lt_two_pow_self (n := m)).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    linarith
  let m : ℕ := Nat.find hex
  have hm_spec : T ≤ towerL αTop ρ C_M (m + 1) := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0] at hm_spec
    linarith
  have hm_lt : towerL αTop ρ C_M m < T := by
    have hmin := Nat.find_min hex (show m - 1 < m by omega)
    push Not at hmin
    have : m - 1 + 1 = m := by omega
    rwa [this] at hmin
  have hlog_Lm_lt : Real.log (towerL αTop ρ C_M m) ≤ Real.log (Real.log (X : ℝ)) := by
    have hT_le_logX : T ≤ Real.log (X : ℝ) := by
      dsimp [T]
      calc
        (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = Real.log (X : ℝ) := Real.rpow_one _
    have hLm_pos : 0 < towerL αTop ρ C_M m := by
      have := (towerL_ge_two_pow hα0 hα1 hρ0 hCM m).1
      have : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
      linarith
    exact Real.log_le_log hLm_pos (hm_lt.le.trans hT_le_logX)
  have hquad_m := log_towerL_ge_quad hα0 hα1 hρ0 hCM hm_pos
  have hC_pos : 0 < towerC0 αTop ρ C_M := by linarith [(towerC0_bounds hα0 hα1 hρ0 hCM).1]
  by_cases hcase : towerB αTop ρ m * towerL αTop ρ C_M m ≤ T
  · -- Case 1: J = m + 2, add final scale at L = T
    let J : ℕ := m + 2
    let L_fin : Fin J → ℝ := fun j ↦ if j.val ≤ m then towerL αTop ρ C_M j.val else T
    let U_fin : Fin J → ℝ := fun j ↦
      if j.val ≤ m then towerU αTop ρ C_M j.val else min (ε / 8) (αTop / 4) * Real.log (X : ℝ)
    refine ⟨J, by omega, L_fin, U_fin, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hjm : j.val ≤ m := by omega
      simp [L_fin, U_fin, hjm]
    · have hnot : ¬ (J - 1 ≤ m) := by omega
      simp only [L_fin, hnot, ↓reduceIte, T]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    · have hnot : ¬ (J - 1 ≤ m) := by omega
      simp only [L_fin, hnot, ↓reduceIte, T, le_refl]
    · have hnot : ¬ (J - 1 ≤ m) := by omega
      simp only [U_fin, hnot, ↓reduceIte]
    · intro j hj
      dsimp only
      have hj'm : j.val - 1 ≤ m := by omega
      by_cases hjm : j.val ≤ m
      · simp only [L_fin, hj'm, hjm, ↓reduceIte]
        have hsucc : j.val = (j.val - 1) + 1 := by omega
        rw [hsucc]
        exact ⟨(towerB_mul_L_lt_next hα0 hα1 hρ0 hCM (j.val - 1)).le, le_refl _⟩
      · have hjeq : j.val - 1 = m := by omega
        simp only [L_fin, hj'm, hjm, ↓reduceIte]
        rw [hjeq]
        exact ⟨hcase, hm_spec⟩
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hsq : ((J : ℝ)) ^ 2 ≤ 3 * ((m : ℝ) + 1) ^ 2 := by
        have hJc : (J : ℝ) = (m : ℝ) + 2 := by exact_mod_cast (rfl : J = m + 2)
        rw [hJc]
        nlinarith only [hm1]
      nlinarith only [hC_pos, hquad_m, hlog_Lm_lt, hsq]
  · -- Case 2: J = m + 1, keep P_m and stretch U_m to (ε / 8) log X
    push Not at hcase
    let J : ℕ := m + 1
    let L_fin : Fin J → ℝ := fun j ↦ towerL αTop ρ C_M j.val
    let U_fin : Fin J → ℝ := fun j ↦
      if j.val < m then towerU αTop ρ C_M j.val else min (ε / 8) (αTop / 4) * Real.log (X : ℝ)
    refine ⟨J, by omega, L_fin, U_fin, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hjm : j.val < m := by omega
      simp [L_fin, U_fin, hjm]
    · have hjeq : J - 1 = m := by omega
      simp only [L_fin, hjeq]
      have hB_le := towerB_le_rpow hα0 hα1 hρ0 hCM hm_pos
      have hLm_pos : 0 < towerL αTop ρ C_M m := by
        have := (towerL_ge_two_pow hα0 hα1 hρ0 hCM m).1
        have : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
        linarith
      have hprod_le : T ≤ (towerL αTop ρ C_M m) ^ ((21 : ℝ) / 20) := by
        calc
          T ≤ towerB αTop ρ m * towerL αTop ρ C_M m := hcase.le
          _ ≤ (towerL αTop ρ C_M m) ^ ((1 : ℝ) / 20) * towerL αTop ρ C_M m :=
              mul_le_mul_of_nonneg_right hB_le hLm_pos.le
          _ = (towerL αTop ρ C_M m) ^ ((21 : ℝ) / 20) := by
              rw [← Real.rpow_add_one hLm_pos.ne']
              congr 1; norm_num
      have hrpow := Real.rpow_le_rpow (by positivity) hprod_le (show (0 : ℝ) ≤ 20 / 21 by norm_num)
      rw [← Real.rpow_mul hLm_pos.le, show ((21 : ℝ) / 20) * (20 / 21) = 1 by norm_num,
        Real.rpow_one] at hrpow
      dsimp [T] at hrpow
      rw [← Real.rpow_mul hlogX_pos.le, show ((19 : ℝ) / 20) * (20 / 21) = 19 / 21 by norm_num]
        at hrpow
      exact hrpow
    · have hjeq : J - 1 = m := by omega
      simp only [L_fin, hjeq]
      exact hm_lt.le
    · have hnot : ¬ (J - 1 < m) := by omega
      simp only [U_fin, hnot, ↓reduceIte]
    · intro j hj
      dsimp only [L_fin]
      have hsucc : j.val = (j.val - 1) + 1 := by omega
      rw [hsucc]
      exact ⟨(towerB_mul_L_lt_next hα0 hα1 hρ0 hCM (j.val - 1)).le, le_refl _⟩
    · have hJc : (J : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (rfl : J = m + 1)
      rw [hJc]
      nlinarith only [hC_pos, hquad_m, hlog_Lm_lt]

/-! #### Main Scale Ladder Existence Theorem -/

private structure LogLadderCtx (X : ℕ) (ε αTop ρ C_M : ℝ) where
  hε0 : 0 < ε
  hε1 : ε < 1 / 4
  hα0 : 0 < αTop
  hα1 : αTop < 1 / 20
  hρ0 : 0 < ρ
  hρ1 : ρ < 1 / 4
  hC_M : 0 < C_M
  hlogX16 : 16 ≤ Real.log (X : ℝ)
  hlogX_top : 4 / min (ε / 8) (αTop / 4) ≤ Real.log (X : ℝ)
  hpow210 : 2 ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 210)
  hpow20 : 2 / min (ε / 8) (αTop / 4) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20)
  hpow79 : 16 / αTop ≤ (Real.log (X : ℝ)) ^ ((79 : ℝ) / 100)
  hloglog_big : 40 * (|Real.log (min (ε / 8) (αTop / 4) / 2)| + 10) ≤ Real.log (Real.log (X : ℝ))
  hXa_big : 16 / αTop + 2 ≤ (X : ℝ) ^ (αTop / 8)
  hlogX_pos : 0 < Real.log (X : ℝ)
  hX_gt1 : (1 : ℝ) < (X : ℝ)
  hX_pos : (0 : ℝ) < (X : ℝ)
  J : ℕ
  hJ2 : 2 ≤ J
  L_fin : Fin J → ℝ
  U_fin : Fin J → ℝ
  hLU_eq : ∀ (j : Fin J), j.val + 1 < J →
    L_fin j = towerL αTop ρ C_M j.val ∧ U_fin j = towerU αTop ρ C_M j.val
  hL_last_lo : (Real.log (X : ℝ)) ^ ((19 : ℝ) / 21) ≤ L_fin ⟨J - 1, by omega⟩
  hL_last_hi : L_fin ⟨J - 1, by omega⟩ ≤ (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20)
  hU_last : U_fin ⟨J - 1, by omega⟩ = min (ε / 8) (αTop / 4) * Real.log (X : ℝ)
  hstep : ∀ (j : Fin J) (hj : 0 < j.val),
    towerB αTop ρ (j.val - 1) * L_fin ⟨j.val - 1, by omega⟩ ≤ L_fin j ∧
    L_fin j ≤ Real.exp ((towerGap αTop (j.val - 1) / 32) * L_fin ⟨j.val - 1, by omega⟩)
  hJ_loglog : 100 * towerC0 αTop ρ C_M * (J : ℝ) ^ 2 ≤ Real.log (Real.log (X : ℝ))

private noncomputable def LogLadderCtx.P_fn {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) : ℕ :=
  ⌊Real.exp (d.L_fin j)⌋₊

private noncomputable def LogLadderCtx.Q_fn {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) : ℕ :=
  ⌊Real.exp (d.U_fin j)⌋₊

private noncomputable def LogLadderCtx.α_fn {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) : ℝ :=
  towerAlpha αTop j.val

private noncomputable def LogLadderCtx.gap_fn {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) : ℝ :=
  if 0 < j.val then towerGap αTop (j.val - 1) else αTop / 2

private noncomputable def LogLadderCtx.H_fn {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) : ℕ :=
  max 1 ⌊(d.P_fn j : ℝ) ^ (d.gap_fn j / 4)⌋₊

private lemma LogLadderCtx.gap_pos_le {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    0 < d.gap_fn j ∧ d.gap_fn j ≤ αTop := by
  dsimp [LogLadderCtx.gap_fn]
  split_ifs
  · refine ⟨towerGap_pos d.hα0 _, ?_⟩
    unfold towerGap
    exact div_le_self d.hα0.le (one_le_pow₀ (by norm_num))
  · exact ⟨by linarith [d.hα0], by linarith [d.hα0]⟩

private lemma LogLadderCtx.L_ge_base {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    10000 * towerC0 αTop ρ C_M ≤ d.L_fin j := by
  have hC100 := (towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M).1
  by_cases hj : j.val + 1 < d.J
  · rw [(d.hLU_eq j hj).1]
    exact (towerL_ge_two_pow d.hα0 d.hα1 d.hρ0 d.hC_M j.val).2
  · have hj_gt : 0 < j.val := by have := d.hJ2; have := j.isLt; omega
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    have hj'_lt : j'.val + 1 < d.J := by dsimp [j']; have := j.isLt; omega
    have hL' : 10000 * towerC0 αTop ρ C_M ≤ d.L_fin j' := by
      rw [(d.hLU_eq j' hj'_lt).1]
      exact (towerL_ge_two_pow d.hα0 d.hα1 d.hρ0 d.hC_M j'.val).2
    have hB_ge1 : (1 : ℝ) ≤ towerB αTop ρ j'.val := by
      unfold towerB towerGap towerM
      have h1 : (1 : ℝ) ≤ 16 / (αTop / (2 : ℝ) ^ (j'.val + 2)) := by
        have hα0 := d.hα0
        rw [one_le_div (by positivity)]
        have : αTop / (2 : ℝ) ^ (j'.val + 2) ≤ αTop :=
          div_le_self hα0.le (one_le_pow₀ (by norm_num))
        linarith [d.hα1]
      have hρ0 := d.hρ0
      have h2 : (1 : ℝ) ≤ Real.exp (2 / ρ * (((j'.val : ℝ) + 1) * ((j'.val : ℝ) + 2)) + 2) :=
        Real.one_le_exp (by positivity)
      nlinarith only [h1, h2]
    have hst := (d.hstep j hj_gt).1
    have hL'_nn : 0 ≤ d.L_fin j' := by linarith
    nlinarith only [hL', hB_ge1, hst, hL'_nn]

private lemma LogLadderCtx.L_ge100 {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    100 ≤ d.L_fin j := by
  have hC100 := (towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M).1
  linarith [d.L_ge_base j]

private lemma LogLadderCtx.U_ge_L_add2 {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    d.L_fin j + 2 ≤ d.U_fin j := by
  by_cases hj : j.val + 1 < d.J
  · rw [(d.hLU_eq j hj).1, (d.hLU_eq j hj).2]
    unfold towerU towerM
    have hρ0 := d.hρ0
    have hexp : (2 : ℝ) ≤ Real.exp (2 / ρ * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) + 2) := by
      have h1 : (0 : ℝ) ≤ 2 / ρ * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) := by positivity
      linarith [Real.add_one_le_exp (2 / ρ * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) + 2)]
    have hL := d.L_ge100 j
    rw [(d.hLU_eq j hj).1] at hL
    nlinarith only [hexp, hL]
  · have hjeq : j = ⟨d.J - 1, by have := d.hJ2; omega⟩ :=
      Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [hjeq, d.hU_last]
    have hlogX_pos := d.hlogX_pos
    let cTop : ℝ := min (ε / 8) (αTop / 4)
    have hcTop_pos : 0 < cTop := lt_min (by linarith [d.hε0]) (by linarith [d.hα0])
    have h1 : (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) ≤ (cTop / 2) * Real.log (X : ℝ) := by
      have hsplit : Real.log (X : ℝ) =
          (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20) * (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) := by
        rw [← Real.rpow_add hlogX_pos]; norm_num
      have h2 := mul_le_mul_of_nonneg_right d.hpow20
        (show (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) by positivity)
      rw [← hsplit] at h2
      have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ cTop / 2 by positivity)
      have h5 : (cTop / 2) * ((2 / cTop) * (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20)) =
          (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) := by field_simp
      linarith
    have h2 : (2 : ℝ) ≤ (cTop / 2) * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hcTop_pos).mp d.hlogX_top
      linarith
    linarith [d.hL_last_hi]

private lemma LogLadderCtx.P_bds {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    4 ≤ d.P_fn j ∧ d.L_fin j - 1 ≤ Real.log (d.P_fn j : ℝ) ∧ Real.log (d.P_fn j : ℝ) ≤ d.L_fin j :=
  floor_exp_bounds (by linarith [d.L_ge100 j])

private lemma LogLadderCtx.Q_bds {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    4 ≤ d.Q_fn j ∧ d.U_fin j - 1 ≤ Real.log (d.Q_fn j : ℝ) ∧ Real.log (d.Q_fn j : ℝ) ≤ d.U_fin j :=
  floor_exp_bounds (by linarith [d.L_ge100 j, d.U_ge_L_add2 j])

private lemma LogLadderCtx.PQ_lt {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    d.P_fn j < d.Q_fn j := by
  have hlt : Real.log (d.P_fn j : ℝ) < Real.log (d.Q_fn j : ℝ) := by
    linarith [(d.P_bds j).2.2, (d.Q_bds j).2.1, d.U_ge_L_add2 j]
  have hPpos : (0 : ℝ) < (d.P_fn j : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j by have := (d.P_bds j).1; omega)
  have hQpos : (0 : ℝ) < (d.Q_fn j : ℝ) := by
    exact_mod_cast (show 0 < d.Q_fn j by have := (d.Q_bds j).1; omega)
  exact_mod_cast (Real.log_lt_log_iff hPpos hQpos).mp hlt

private lemma LogLadderCtx.step_U_le_L {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    (16 / d.gap_fn j) * d.U_fin ⟨j.val - 1, by omega⟩ ≤ d.L_fin j := by
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hj'_lt : j'.val + 1 < d.J := by dsimp [j']; have := j.isLt; omega
  have hgap_eq : d.gap_fn j = towerGap αTop j'.val := by simp [LogLadderCtx.gap_fn, hj, j']
  rw [hgap_eq, (d.hLU_eq j' hj'_lt).2]
  unfold towerU
  have h1 := (d.hstep j hj).1
  rw [(d.hLU_eq j' hj'_lt).1] at h1
  unfold towerB at h1
  have heq : 16 / towerGap αTop j'.val * (Real.exp (towerM ρ j'.val) * towerL αTop ρ C_M j'.val) =
      16 / towerGap αTop j'.val * Real.exp (towerM ρ j'.val) * towerL αTop ρ C_M j'.val := by ring
  linarith

private lemma LogLadderCtx.step_QP_lt {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    d.Q_fn ⟨j.val - 1, by omega⟩ < d.P_fn j := by
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have h1 := d.step_U_le_L j hj
  have h16 : (16 : ℝ) ≤ 16 / d.gap_fn j := by
    rw [le_div_iff₀ (d.gap_pos_le j).1]
    linarith [(d.gap_pos_le j).2, d.hα1]
  have hU' : 100 ≤ d.U_fin j' := by linarith [d.L_ge100 j', d.U_ge_L_add2 j']
  have hU_lt : d.U_fin j' + 2 ≤ d.L_fin j := by nlinarith only [h1, h16, hU']
  have hlog_lt : Real.log (d.Q_fn j' : ℝ) < Real.log (d.P_fn j : ℝ) := by
    linarith [(d.Q_bds j').2.2, (d.P_bds j).2.1]
  have hQpos : (0 : ℝ) < (d.Q_fn j' : ℝ) := by
    exact_mod_cast (show 0 < d.Q_fn j' by have := (d.Q_bds j').1; omega)
  have hPpos : (0 : ℝ) < (d.P_fn j : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j by have := (d.P_bds j).1; omega)
  exact_mod_cast (Real.log_lt_log_iff hQpos hPpos).mp hlog_lt

private lemma LogLadderCtx.disj {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (i j : Fin d.J) (hij : i < j) :
    d.Q_fn i < d.P_fn j := by
  have hmono : ∀ (a b : Fin d.J), a.val < b.val → d.Q_fn a < d.P_fn b := by
    intro a b
    induction hb : b.val generalizing b with
    | zero => intro h; omega
    | succ k ih =>
      intro hab
      let b' : Fin d.J := ⟨k, by have := b.isLt; omega⟩
      have hstep1 : d.Q_fn b' < d.P_fn b := by
        have hb_pos : 0 < b.val := by omega
        have h := d.step_QP_lt b hb_pos
        have heq : (⟨b.val - 1, by omega⟩ : Fin d.J) = b' := Fin.ext (by dsimp [b']; omega)
        rwa [heq] at h
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · have heq : a = b' := Fin.ext rfl
        rwa [heq]
      · exact (ih b' rfl hlt).trans ((d.PQ_lt b').trans hstep1)
  exact hmono i j hij

private lemma LogLadderCtx.Q_top {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    (d.Q_fn j : ℝ) ≤ (X : ℝ) ^ (ε / 8) := by
  let jL : Fin d.J := ⟨d.J - 1, by have := d.hJ2; omega⟩
  have hlast : (d.Q_fn jL : ℝ) ≤ (X : ℝ) ^ (ε / 8) := by
    have h1 : (d.Q_fn jL : ℝ) ≤ Real.exp (d.U_fin jL) := Nat.floor_le (Real.exp_pos _).le
    rw [d.hU_last] at h1
    have h2 : Real.exp (min (ε / 8) (αTop / 4) * Real.log (X : ℝ)) =
        (X : ℝ) ^ (min (ε / 8) (αTop / 4)) := by
      rw [Real.rpow_def_of_pos d.hX_pos]; ring_nf
    have h3 : (X : ℝ) ^ (min (ε / 8) (αTop / 4)) ≤ (X : ℝ) ^ (ε / 8) :=
      Real.rpow_le_rpow_of_exponent_le d.hX_gt1.le (min_le_left _ _)
    linarith
  by_cases hjeq : j = jL
  · rwa [hjeq]
  · have hjlt : j < jL := Fin.lt_def.mpr (by
      have hne : j.val ≠ d.J - 1 := fun h ↦ hjeq (Fin.ext h)
      dsimp [jL]; have := j.isLt; omega)
    have hle : d.Q_fn j ≤ d.Q_fn jL := ((d.disj j jL hjlt).trans (d.PQ_lt jL)).le
    exact (Nat.cast_le.mpr hle).trans hlast

private noncomputable def LogLadderCtx.toScaleLadder {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) : ScaleLadder X ε αTop where
  J := d.J
  hJ := by have := d.hJ2; omega
  P := d.P_fn
  Q := d.Q_fn
  α := d.α_fn
  H := d.H_fn
  hP_ge := fun j ↦ (d.P_bds j).1
  hPQ := d.PQ_lt
  hQ_top := d.Q_top
  hdisj := d.disj
  hα_pos := fun j ↦ by
    dsimp [LogLadderCtx.α_fn, towerAlpha]
    have h2 : (1 : ℝ) / (2 : ℝ) ^ (j.val + 1) ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (j.val + 1) := by
        calc
          (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (j.val + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact one_div_le_one_div_of_le (by norm_num) this
    nlinarith only [d.hα0, h2]
  hα_le := fun j ↦ by
    dsimp [LogLadderCtx.α_fn, towerAlpha]
    have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (j.val + 1) := by positivity
    nlinarith only [d.hα0, this]
  hα_mono := fun i j hij ↦ by
    dsimp [LogLadderCtx.α_fn, towerAlpha]
    have hlt : (2 : ℝ) ^ (i.val + 1) < (2 : ℝ) ^ (j.val + 1) :=
      pow_lt_pow_right₀ (by norm_num) (Nat.add_lt_add_right hij 1)
    have hdiv : 1 / (2 : ℝ) ^ (j.val + 1) < 1 / (2 : ℝ) ^ (i.val + 1) :=
      one_div_lt_one_div_of_lt (by positivity) hlt
    nlinarith only [d.hα0, hdiv]
  hH_pos := fun j ↦ le_max_left _ _

private lemma LogLadderCtx.gap_L_ge {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    10000 * towerC0 αTop ρ C_M * ((j.val : ℝ) + 1) ^ 2 ≤ d.gap_fn j * d.L_fin j := by
  have hC100 := (towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M).1
  by_cases hj0 : j.val = 0
  · have hj_lt : j.val + 1 < d.J := by have := d.hJ2; omega
    have hgap0 : d.gap_fn j = 2 * towerGap αTop 0 := by
      dsimp [LogLadderCtx.gap_fn, towerGap]; rw [ite_eq_right (by omega)]; ring
    have hL0 : d.L_fin j = towerL αTop ρ C_M 0 := by
      rw [(d.hLU_eq j hj_lt).1, hj0]
    have hinv := towerL_inv d.hα0 d.hα1 d.hρ0 d.hC_M 0
    rw [hgap0, hL0, hj0]
    simp only [Nat.cast_zero] at hinv ⊢
    linarith
  · have hj_pos : 0 < j.val := by omega
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    have hj'_lt : j'.val + 1 < d.J := by dsimp [j']; have := j.isLt; omega
    have hgap_eq : d.gap_fn j = towerGap αTop j'.val := by simp [LogLadderCtx.gap_fn, hj_pos, j']
    have hinv := towerL_inv d.hα0 d.hα1 d.hρ0 d.hC_M j'.val
    have hL_ge : towerL αTop ρ C_M j'.val ≤ d.L_fin j := by
      have h1 := (d.hstep j hj_pos).1
      rw [(d.hLU_eq j' hj'_lt).1] at h1
      have hB_ge1 : (1 : ℝ) ≤ towerB αTop ρ j'.val := by
        unfold towerB towerGap towerM
        have hb1 : (1 : ℝ) ≤ 16 / (αTop / (2 : ℝ) ^ (j'.val + 2)) := by
          have hα0 := d.hα0
          rw [one_le_div (by positivity)]
          have : αTop / (2 : ℝ) ^ (j'.val + 2) ≤ αTop :=
            div_le_self hα0.le (one_le_pow₀ (by norm_num))
          linarith [d.hα1]
        have hρ0 := d.hρ0
        have hb2 : (1 : ℝ) ≤ Real.exp (2 / ρ * (((j'.val : ℝ) + 1) * ((j'.val : ℝ) + 2)) + 2) :=
          Real.one_le_exp (by positivity)
        nlinarith only [hb1, hb2]
      have hL'_nn : 0 ≤ towerL αTop ρ C_M j'.val := by
        linarith [(towerL_ge_two_pow d.hα0 d.hα1 d.hρ0 d.hC_M j'.val).2]
      nlinarith only [h1, hB_ge1, hL'_nn]
    have hj'c : (j'.val : ℝ) + 2 = (j.val : ℝ) + 1 := by
      have : j'.val + 1 = j.val := by dsimp [j']; omega
      have : ((j'.val + 1 : ℕ) : ℝ) = (j.val : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    rw [hgap_eq]
    have hmul := mul_le_mul_of_nonneg_left hL_ge (towerGap_pos d.hα0 j'.val).le
    rw [← hj'c]
    linarith

private lemma LogLadderCtx.H_bounds {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) :
    (1 / 2 : ℝ) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) ≤ (d.H_fn j : ℝ) ∧
    (d.H_fn j : ℝ) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) ∧
    (4 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) ≤ (d.H_fn j : ℝ) ∧
    (d.H_fn j : ℝ) ≤ (d.P_fn j : ℝ) := by
  obtain ⟨hC100, _, hCrho, _, _⟩ := towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M
  have hρ0 := d.hρ0
  have hPpos : (0 : ℝ) < (d.P_fn j : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j by have := (d.P_bds j).1; omega)
  have hPge1 : (1 : ℝ) ≤ (d.P_fn j : ℝ) := by
    exact_mod_cast (show 1 ≤ d.P_fn j by have := (d.P_bds j).1; omega)
  have hlogP_ge : (1 / 2 : ℝ) * d.L_fin j ≤ Real.log (d.P_fn j : ℝ) := by
    linarith [(d.P_bds j).2.1, d.L_ge100 j]
  have hexp_arg :
      1000 * towerC0 αTop ρ C_M * ((j.val : ℝ) + 1) ^ 2 ≤
        (d.gap_fn j / 4) * Real.log (d.P_fn j : ℝ) := by
    have h1 := d.gap_L_ge j
    have hg_nn : 0 ≤ d.gap_fn j := (d.gap_pos_le j).1.le
    have hC_nn : 0 ≤ towerC0 αTop ρ C_M * ((j.val : ℝ) + 1) ^ 2 := by positivity
    nlinarith only [h1, hlogP_ge, hg_nn, hC_nn]
  have hPrpow_ge :
      Real.exp (1000 * towerC0 αTop ρ C_M * ((j.val : ℝ) + 1) ^ 2) ≤
        (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
    rw [Real.rpow_def_of_pos hPpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
  have hPrpow_big :
      (8 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) + 2 ≤
        (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
    have hlin := Real.add_one_le_exp (1000 * towerC0 αTop ρ C_M * ((j.val : ℝ) + 1) ^ 2)
    have hsq : ((j.val : ℝ) + 1) * ((j.val : ℝ) + 2) ≤ 2 * ((j.val : ℝ) + 1) ^ 2 := by
      nlinarith only [hj_nn]
    have h16rho : 16 / ρ ≤ 100 * towerC0 αTop ρ C_M := by
      have hrew : 16 / ρ = (16 / 10 : ℝ) * (10 / ρ) := by ring
      have hpos : 0 < 10 / ρ := by positivity
      linarith
    have h1 : (8 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) ≤
        100 * towerC0 αTop ρ C_M * ((j.val : ℝ) + 1) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 8 / ρ by positivity)
      have h3 := mul_le_mul_of_nonneg_right h16rho (sq_nonneg ((j.val : ℝ) + 1))
      have hrew : (8 / ρ) * (2 * ((j.val : ℝ) + 1) ^ 2) = (16 / ρ) * ((j.val : ℝ) + 1) ^ 2 := by
        ring
      linarith
    have hC_ge : (100 : ℝ) ≤ towerC0 αTop ρ C_M * ((j.val : ℝ) + 1) ^ 2 := by
      nlinarith only [hC100, hj_nn]
    linarith
  have hPrpow_ge2 : (2 : ℝ) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
    have : (0 : ℝ) ≤ (8 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) := by positivity
    linarith
  have hfl_ge1 : 1 ≤ ⌊(d.P_fn j : ℝ) ^ (d.gap_fn j / 4)⌋₊ := Nat.le_floor (by linarith)
  have hH_eq : d.H_fn j = ⌊(d.P_fn j : ℝ) ^ (d.gap_fn j / 4)⌋₊ := max_eq_right hfl_ge1
  have hH_le : (d.H_fn j : ℝ) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
    rw [hH_eq]; exact Nat.floor_le (by positivity)
  have hH_lo : (1 / 2 : ℝ) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) ≤ (d.H_fn j : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((d.P_fn j : ℝ) ^ (d.gap_fn j / 4))
    rw [hH_eq]; linarith
  have hH_le_P : (d.H_fn j : ℝ) ≤ (d.P_fn j : ℝ) := by
    calc
      (d.H_fn j : ℝ) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := hH_le
      _ ≤ (d.P_fn j : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hPge1 (by linarith [(d.gap_pos_le j).2, d.hα1])
      _ = (d.P_fn j : ℝ) := Real.rpow_one _
  have hH_big : (4 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) ≤ (d.H_fn j : ℝ) := by
    have hrew : (4 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) =
        (1 / 2 : ℝ) * ((8 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) := by ring
    linarith
  exact ⟨hH_lo, hH_le, hH_big, hH_le_P⟩

private lemma LogLadderCtx.primeSum_ge {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M)
    (hMert : ∀ x y : ℝ, 2 ≤ x → x ≤ y →
      |(∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log y / Real.log x)| ≤ C_M / Real.log x)
    (j : Fin d.J) :
    (2 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) ≤ d.toScaleLadder.primeSum j := by
  obtain ⟨_, _, hCrho, hCCM, _⟩ := towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M
  have hρ0 := d.hρ0
  have hlogX_pos := d.hlogX_pos
  have hP2 : (2 : ℝ) ≤ (d.P_fn j : ℝ) := by
    exact_mod_cast (show 2 ≤ d.P_fn j by have := (d.P_bds j).1; omega)
  have hPQ_r : (d.P_fn j : ℝ) ≤ (d.Q_fn j : ℝ) := by exact_mod_cast (d.PQ_lt j).le
  have hm := hMert (d.P_fn j : ℝ) (d.Q_fn j : ℝ) hP2 hPQ_r
  rw [Nat.floor_natCast, Nat.floor_natCast, abs_le] at hm
  have hlogP_ge : (1 / 2 : ℝ) * d.L_fin j ≤ Real.log (d.P_fn j : ℝ) := by
    linarith [(d.P_bds j).2.1, d.L_ge100 j]
  have hlogP_pos : 0 < Real.log (d.P_fn j : ℝ) := by linarith [d.L_ge100 j]
  have hCM_err : C_M / Real.log (d.P_fn j : ℝ) ≤ 1 := by
    rw [div_le_one hlogP_pos]
    linarith [d.L_ge_base j, hCCM]
  have hlog_ratio :
      (2 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) + 1 ≤
        Real.log (Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j : ℝ)) := by
    by_cases hj : j.val + 1 < d.J
    · have hU := (d.hLU_eq j hj).2
      have hL := (d.hLU_eq j hj).1
      have hdiv_ge : (1 / 2 : ℝ) * Real.exp (towerM ρ j.val) ≤
          Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j : ℝ) := by
        rw [le_div_iff₀ hlogP_pos]
        have hlogQ := (d.Q_bds j).2.1
        have hlogP := (d.P_bds j).2.2
        rw [hU] at hlogQ
        unfold towerU at hlogQ
        rw [← hL] at hlogQ
        have hexp2 : (2 : ℝ) ≤ Real.exp (towerM ρ j.val) := by
          unfold towerM
          have h0 : (0 : ℝ) ≤ 2 / ρ * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) := by positivity
          linarith [Real.add_one_le_exp (2 / ρ * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) + 2)]
        have hL100 := d.L_ge100 j
        nlinarith only [hlogQ, hlogP, hexp2, hL100]
      have hlog1 := Real.log_le_log (by positivity) hdiv_ge
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
        Real.log_div (by norm_num) (by norm_num), Real.log_one] at hlog1
      unfold towerM at hlog1
      linarith [log_two_le_one]
    · let jL : Fin d.J := ⟨d.J - 1, by have := d.hJ2; omega⟩
      have hjeq : j = jL := Fin.ext (by dsimp [jL]; have := j.isLt; omega)
      rw [hjeq]
      let cTop : ℝ := min (ε / 8) (αTop / 4)
      have hcTop_pos : 0 < cTop := lt_min (by linarith [d.hε0]) (by linarith [d.hα0])
      have hlogQ_ge : (cTop / 2) * Real.log (X : ℝ) ≤ Real.log (d.Q_fn jL : ℝ) := by
        have hlogQ := (d.Q_bds jL).2.1
        rw [d.hU_last] at hlogQ
        have : (2 : ℝ) ≤ (cTop / 2) * Real.log (X : ℝ) := by
          have := (div_le_iff₀ hcTop_pos).mp d.hlogX_top; linarith
        linarith
      have hlogP_le : Real.log (d.P_fn jL : ℝ) ≤ (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) :=
        (d.P_bds jL).2.2.trans d.hL_last_hi
      have hdiv_ge : (cTop / 2) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20) ≤
          Real.log (d.Q_fn jL : ℝ) / Real.log (d.P_fn jL : ℝ) := by
        have hlogP_pos' : 0 < Real.log (d.P_fn jL : ℝ) := by rw [← hjeq]; exact hlogP_pos
        rw [le_div_iff₀ hlogP_pos']
        have hsplit : Real.log (X : ℝ) =
            (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20) * (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) := by
          rw [← Real.rpow_add hlogX_pos]; norm_num
        have h1 := mul_le_mul_of_nonneg_left hlogP_le
          (show (0 : ℝ) ≤ (cTop / 2) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20) by positivity)
        have h2 : (cTop / 2) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20) *
            (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) = (cTop / 2) * Real.log (X : ℝ) := by
          rw [mul_assoc, ← hsplit]
        linarith
      have hlog1 := Real.log_le_log (by positivity) hdiv_ge
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hlogX_pos _).ne',
        Real.log_rpow hlogX_pos] at hlog1
      have hJ_quad :
          (2 / ρ) * (((jL.val : ℝ) + 1) * ((jL.val : ℝ) + 2)) ≤
            (1 / 40 : ℝ) * Real.log (Real.log (X : ℝ)) := by
        have hJ1 : (jL.val : ℝ) + 1 = (d.J : ℝ) := by
          have : jL.val + 1 = d.J := by dsimp [jL]; have := d.hJ2; omega
          exact_mod_cast this
        have hJ2r : (2 : ℝ) ≤ (d.J : ℝ) := by exact_mod_cast d.hJ2
        have hprod_le : (d.J : ℝ) * ((d.J : ℝ) + 1) ≤ 2 * (d.J : ℝ) ^ 2 := by nlinarith only [hJ2r]
        have hrho_le : (2 / ρ) * (2 * (d.J : ℝ) ^ 2) ≤
            (4 / 10 : ℝ) * towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right hCrho (sq_nonneg (d.J : ℝ))
          have hrew : (2 / ρ) * (2 * (d.J : ℝ) ^ 2) = (4 / 10 : ℝ) * ((10 / ρ) * (d.J : ℝ) ^ 2) := by
            ring
          have hrew2 : (4 / 10 : ℝ) * (towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2) =
              (4 / 10 : ℝ) * towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2 := by ring
          linarith
        have h2 := mul_le_mul_of_nonneg_left hprod_le (show (0 : ℝ) ≤ 2 / ρ by positivity)
        have hJ2eq : (jL.val : ℝ) + 2 = (d.J : ℝ) + 1 := by linarith
        rw [hJ1, hJ2eq]
        have hC_nn : 0 ≤ towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2 := by
          have := (towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M).1; positivity
        have hsc : (4 / 10 : ℝ) * towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2 =
            (4 / 1000 : ℝ) * (100 * towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2) := by ring
        have hsc2 : 100 * towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2 =
            100 * (towerC0 αTop ρ C_M * (d.J : ℝ) ^ 2) := by ring
        linarith [d.hJ_loglog]
      have hlog_eps : -|Real.log (cTop / 2)| ≤ Real.log (cTop / 2) := neg_abs_le _
      linarith [d.hloglog_big]
  change (2 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) ≤
    ∑ p ∈ (Finset.Ioc (d.P_fn j) (d.Q_fn j)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  linarith

private lemma LogLadderCtx.bounds_L1_slice {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) :
    (d.toScaleLadder.H d.toScaleLadder.jZero : ℝ) ^ 2 *
      (Real.log (d.toScaleLadder.Q d.toScaleLadder.jZero : ℝ) + 1) ^ 2 *
      (d.toScaleLadder.P d.toScaleLadder.jZero : ℝ) ^
        (-(2 * d.toScaleLadder.α d.toScaleLadder.jZero)) ≤ ρ := by
  obtain ⟨hC100, hClog, hCrho, _, hClogrho⟩ := towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M
  let C0 := towerC0 αTop ρ C_M
  change 100 ≤ C0 at hC100
  let j0 : Fin d.J := ⟨0, by have := d.hJ2; omega⟩
  have hα0 := d.hα0
  have hρ0 := d.hρ0
  have hα_j0 : d.toScaleLadder.α d.toScaleLadder.jZero = αTop / 2 := by
    dsimp [LogLadderCtx.toScaleLadder, ScaleLadder.jZero, LogLadderCtx.α_fn, towerAlpha]; ring
  change (d.H_fn j0 : ℝ) ^ 2 * (Real.log (d.Q_fn j0 : ℝ) + 1) ^ 2 *
      (d.P_fn j0 : ℝ) ^ (-(2 * d.toScaleLadder.α d.toScaleLadder.jZero)) ≤ ρ
  rw [hα_j0]
  have hP0_pos : (0 : ℝ) < (d.P_fn j0 : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j0 by have := (d.P_bds j0).1; omega)
  have hgap0 : d.gap_fn j0 = αTop / 2 := by simp [LogLadderCtx.gap_fn, j0]
  have hH0_le : (d.H_fn j0 : ℝ) ≤ (d.P_fn j0 : ℝ) ^ (αTop / 8) := by
    have h := (d.H_bounds j0).2.1
    rw [hgap0] at h
    simpa [show αTop / 2 / 4 = αTop / 8 by ring] using h
  have hH0_sq : (d.H_fn j0 : ℝ) ^ 2 ≤ (d.P_fn j0 : ℝ) ^ (αTop / 4) := by
    calc
      (d.H_fn j0 : ℝ) ^ 2 ≤ ((d.P_fn j0 : ℝ) ^ (αTop / 8)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hH0_le 2
      _ = (d.P_fn j0 : ℝ) ^ (αTop / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP0_pos.le]; congr 1; ring
  have hQ0_pos : 0 < Real.log (d.Q_fn j0 : ℝ) + 1 := by
    have : 0 ≤ Real.log (d.Q_fn j0 : ℝ) := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ d.Q_fn j0 by have := (d.Q_bds j0).1; omega))
    linarith
  have hgapL0 : 10000 * C0 ≤ (αTop / 2) * d.L_fin j0 := by
    have h := d.gap_L_ge j0
    rw [hgap0] at h
    simp only [j0, Nat.cast_zero] at h
    linarith
  have hlogQ0_le : Real.log (Real.log (d.Q_fn j0 : ℝ) + 1) ≤ (αTop / 16) * d.L_fin j0 := by
    have hj0_lt : j0.val + 1 < d.J := by dsimp [j0]; have := d.hJ2; omega
    have hU0 : d.U_fin j0 = towerU αTop ρ C_M 0 := (d.hLU_eq j0 hj0_lt).2
    have hL0 : d.L_fin j0 = towerL αTop ρ C_M 0 := (d.hLU_eq j0 hj0_lt).1
    have hU0_le : Real.log (d.Q_fn j0 : ℝ) + 1 ≤ 2 * Real.exp (towerM ρ 0) * d.L_fin j0 := by
      have h1 := (d.Q_bds j0).2.2
      rw [hU0] at h1
      unfold towerU at h1
      rw [← hL0] at h1
      have h2 : (1 : ℝ) ≤ Real.exp (towerM ρ 0) := Real.one_le_exp (by unfold towerM; positivity)
      have h3 := d.L_ge100 j0
      nlinarith only [h1, h2, h3]
    have hL0_pos : 0 < d.L_fin j0 := by linarith [d.L_ge100 j0]
    have hlog1 := Real.log_le_log hQ0_pos hU0_le
    rw [Real.log_mul (by positivity) hL0_pos.ne',
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog1
    have hM0_le : towerM ρ 0 ≤ 2 * C0 := by
      unfold towerM
      simp only [Nat.cast_zero]
      have hrew : 2 / ρ * ((0 + 1 : ℝ) * (0 + 2)) = (4 / 10 : ℝ) * (10 / ρ) := by ring
      have hpos : 0 < 10 / ρ := by positivity
      linarith
    have hlogL0 : Real.log (d.L_fin j0) ≤ (αTop / 32) * d.L_fin j0 + Real.log (32 / αTop) := by
      have h := log_le_mul_add_log_inv hL0_pos (show 0 < αTop / 32 by positivity)
      simpa [one_div_div] using h
    have hlog32 : Real.log (32 / αTop) ≤ C0 :=
      (Real.log_le_log (by positivity) (by gcongr; norm_num)).trans hClog
    have hsc1 : (αTop / 2) * d.L_fin j0 = 16 * ((αTop / 32) * d.L_fin j0) := by ring
    have hsc2 : (αTop / 16) * d.L_fin j0 = 2 * ((αTop / 32) * d.L_fin j0) := by ring
    linarith [log_two_le_one]
  have hQ0_sq_le : (Real.log (d.Q_fn j0 : ℝ) + 1) ^ 2 ≤ ρ * (d.P_fn j0 : ℝ) ^ (3 * αTop / 4) := by
    have hlog_lhs :
        Real.log ((Real.log (d.Q_fn j0 : ℝ) + 1) ^ 2) ≤
          Real.log (ρ * (d.P_fn j0 : ℝ) ^ (3 * αTop / 4)) := by
      rw [Real.log_pow, Real.log_mul hρ0.ne' (Real.rpow_pos_of_pos hP0_pos _).ne',
        Real.log_rpow hP0_pos]
      push_cast
      have hlogP0_lo : (1 / 2 : ℝ) * d.L_fin j0 ≤ Real.log (d.P_fn j0 : ℝ) := by
        linarith [(d.P_bds j0).2.1, d.L_ge100 j0]
      have hneg_rho : -C0 ≤ Real.log ρ := by
        have h := hClogrho
        rw [Real.log_div (by norm_num) hρ0.ne', Real.log_one, zero_sub] at h
        linarith
      have hP_lo : (3 / 4 : ℝ) * ((αTop / 2) * d.L_fin j0) ≤
          (3 * αTop / 4) * Real.log (d.P_fn j0 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hlogP0_lo (show (0 : ℝ) ≤ 3 * αTop / 4 by positivity)
        have hrew : (3 * αTop / 4) * ((1 / 2 : ℝ) * d.L_fin j0) =
            (3 / 4 : ℝ) * ((αTop / 2) * d.L_fin j0) := by ring
        linarith
      have hsc2 : (αTop / 16) * d.L_fin j0 = (1 / 8 : ℝ) * ((αTop / 2) * d.L_fin j0) := by ring
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_lhs
    rw [Real.exp_log (sq_pos_of_pos hQ0_pos),
      Real.exp_log (mul_pos hρ0 (Real.rpow_pos_of_pos hP0_pos _))] at hexp
    exact hexp
  have hrpow_comb :
      (d.P_fn j0 : ℝ) ^ (αTop / 4) * (d.P_fn j0 : ℝ) ^ (3 * αTop / 4) *
        (d.P_fn j0 : ℝ) ^ (-(2 * (αTop / 2))) = 1 := by
    rw [← Real.rpow_add hP0_pos, ← Real.rpow_add hP0_pos]
    have : αTop / 4 + 3 * αTop / 4 + -(2 * (αTop / 2)) = 0 := by ring
    rw [this, Real.rpow_zero]
  calc
    (d.H_fn j0 : ℝ) ^ 2 * (Real.log (d.Q_fn j0 : ℝ) + 1) ^ 2 *
        (d.P_fn j0 : ℝ) ^ (-(2 * (αTop / 2)))
      ≤ (d.P_fn j0 : ℝ) ^ (αTop / 4) * (ρ * (d.P_fn j0 : ℝ) ^ (3 * αTop / 4)) *
          (d.P_fn j0 : ℝ) ^ (-(2 * (αTop / 2))) := by gcongr
    _ = ρ * ((d.P_fn j0 : ℝ) ^ (αTop / 4) * (d.P_fn j0 : ℝ) ^ (3 * αTop / 4) *
          (d.P_fn j0 : ℝ) ^ (-(2 * (αTop / 2)))) := by ring
    _ = ρ := by rw [hrpow_comb, mul_one]

private lemma LogLadderCtx.bounds_step_Q {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    (d.toScaleLadder.Q j' : ℝ) ≤
      (d.toScaleLadder.P j : ℝ) ^ ((d.toScaleLadder.α j - d.toScaleLadder.α j') / 4) := by
  dsimp only
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hα_diff : d.toScaleLadder.α j - d.toScaleLadder.α j' = d.gap_fn j := by
    dsimp [LogLadderCtx.toScaleLadder, LogLadderCtx.α_fn, LogLadderCtx.gap_fn, j']
    rw [ite_eq_left hj]
    have hsucc : j.val = (j.val - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    exact towerGap_eq_sub αTop (j.val - 1)
  rw [hα_diff]
  have hPpos : (0 : ℝ) < (d.P_fn j : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j by have := (d.P_bds j).1; omega)
  have hQpos : (0 : ℝ) < (d.Q_fn j' : ℝ) := by
    exact_mod_cast (show 0 < d.Q_fn j' by have := (d.Q_bds j').1; omega)
  have hg_pos := (d.gap_pos_le j).1
  have h1 := d.step_U_le_L j hj
  have h2 : d.U_fin j' ≤ (d.gap_fn j / 16) * d.L_fin j := by
    have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ d.gap_fn j / 16 by positivity)
    have hcancel : (d.gap_fn j / 16) * ((16 / d.gap_fn j) * d.U_fin j') = d.U_fin j' := by
      have := hg_pos.ne'; field_simp
    linarith
  have hlogP_lo : (1 / 2 : ℝ) * d.L_fin j ≤ Real.log (d.P_fn j : ℝ) := by
    linarith [(d.P_bds j).2.1, d.L_ge100 j]
  have hlog_le : Real.log (d.Q_fn j' : ℝ) ≤ (d.gap_fn j / 4) * Real.log (d.P_fn j : ℝ) := by
    have hlogQ := (d.Q_bds j').2.2
    have h1' := mul_le_mul_of_nonneg_left hlogP_lo (show (0 : ℝ) ≤ d.gap_fn j / 4 by positivity)
    have hrew : (d.gap_fn j / 4) * ((1 / 2 : ℝ) * d.L_fin j) =
        2 * ((d.gap_fn j / 16) * d.L_fin j) := by ring
    have hnn : 0 ≤ (d.gap_fn j / 16) * d.L_fin j := by
      have := d.L_ge100 j; positivity
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hQpos] at hexp
  change (d.Q_fn j' : ℝ) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 4)
  rwa [Real.rpow_def_of_pos hPpos, mul_comm]

private lemma LogLadderCtx.bounds_step_k {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    d.toScaleLadder.stepKMax j hj ≤ d.toScaleLadder.H ⟨j.val - 1, by change j.val - 1 < d.J; omega⟩ := by
  have hC100 := (towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M).1
  dsimp only [ScaleLadder.stepKMax, LogLadderCtx.toScaleLadder]
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hgap_eq : d.gap_fn j = towerGap αTop j'.val := by simp [LogLadderCtx.gap_fn, hj, j']
  have hgap_prev : d.gap_fn j' = 2 * d.gap_fn j := by
    rw [hgap_eq]
    dsimp [LogLadderCtx.gap_fn, j']
    split_ifs with h0
    · unfold towerGap
      have hsub : j.val - 1 - 1 + 2 = j.val := by omega
      have hadd : j.val - 1 + 2 = j.val + 1 := by omega
      rw [hsub, hadd, pow_succ]; field_simp
    · have h0' : j.val - 1 = 0 := by omega
      rw [h0']; unfold towerGap; norm_num; ring
  have hlogP'_lo : (1 / 2 : ℝ) * d.L_fin j' ≤ Real.log (d.P_fn j' : ℝ) := by
    linarith [(d.P_bds j').2.1, d.L_ge100 j']
  have hlogP'_ge2 : (2 : ℝ) ≤ Real.log (d.P_fn j' : ℝ) := by linarith [d.L_ge100 j']
  have hk_le_L :
      ((⌊Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ d.L_fin j := by
    have hfl : (⌊Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)⌋₊ : ℝ) ≤
        Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) := Nat.floor_le
      (div_nonneg (by linarith [(d.P_bds j).2.1, d.L_ge100 j]) (by linarith))
    have hdiv : Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) ≤ d.L_fin j / 2 :=
      div_le_div₀ (by linarith [d.L_ge100 j]) (d.P_bds j).2.2 (by norm_num) hlogP'_ge2
    push_cast
    linarith [d.L_ge100 j]
  have hL_le_exp : d.L_fin j ≤ Real.exp ((d.gap_fn j / 32) * d.L_fin j') := by
    rw [hgap_eq]; exact (d.hstep j hj).2
  have hP'_pos : (0 : ℝ) < (d.P_fn j' : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j' by have := (d.P_bds j').1; omega)
  have hH'_ge : Real.exp ((d.gap_fn j / 32) * d.L_fin j') ≤ (d.H_fn j' : ℝ) := by
    have hH' := (d.H_bounds j').1
    have hg_pos := (d.gap_pos_le j).1
    have h1 : (d.gap_fn j / 32) * d.L_fin j' + 1 ≤
        (d.gap_fn j' / 4) * Real.log (d.P_fn j' : ℝ) := by
      rw [hgap_prev]
      have hinv := d.gap_L_ge j'
      rw [hgap_prev] at hinv
      have h100 : (100 : ℝ) ≤ towerC0 αTop ρ C_M * ((j'.val : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ (j'.val : ℝ) := Nat.cast_nonneg _
        nlinarith only [hC100, this]
      have hmul := mul_le_mul_of_nonneg_left hlogP'_lo
        (show (0 : ℝ) ≤ 2 * d.gap_fn j / 4 by positivity)
      have hsc1 : (2 * d.gap_fn j / 4) * ((1 / 2 : ℝ) * d.L_fin j') =
          (1 / 8 : ℝ) * (2 * d.gap_fn j * d.L_fin j') := by ring
      have hsc2 : (d.gap_fn j / 32) * d.L_fin j' =
          (1 / 64 : ℝ) * (2 * d.gap_fn j * d.L_fin j') := by ring
      linarith
    have hexp1 : Real.exp 1 * Real.exp ((d.gap_fn j / 32) * d.L_fin j') ≤
        (d.P_fn j' : ℝ) ^ (d.gap_fn j' / 4) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos hP'_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hepos : 0 < Real.exp ((d.gap_fn j / 32) * d.L_fin j') := Real.exp_pos _
    nlinarith only [hH', hexp1, he2, hepos]
  exact_mod_cast (hk_le_L.trans (hL_le_exp.trans hH'_ge))

private lemma LogLadderCtx.bounds_step_bound {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    (d.toScaleLadder.sliceFactor j) ^ 2 * (d.toScaleLadder.sliceFactor j') *
      ((Nat.factorial (2 * d.toScaleLadder.stepKMax j hj) : ℝ)) * (d.toScaleLadder.Q j' : ℝ) *
      (d.toScaleLadder.P j : ℝ) ^ (-2 * (d.toScaleLadder.α j - d.toScaleLadder.α j')) ≤
      ρ / (2 : ℝ) ^ (j.val + 1) := by
  obtain ⟨hC100, hClog, hCrho, _, hClogrho⟩ := towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M
  let C0 := towerC0 αTop ρ C_M
  change 100 ≤ C0 at hC100
  dsimp only [ScaleLadder.sliceFactor, ScaleLadder.stepKMax]
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  let k_max : ℕ := ⌊Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)⌋₊ + 1
  have hα_diff : d.toScaleLadder.α j - d.toScaleLadder.α j' = d.gap_fn j := by
    dsimp [LogLadderCtx.toScaleLadder, LogLadderCtx.α_fn, LogLadderCtx.gap_fn, j']
    rw [ite_eq_left hj]
    have hsucc : j.val = (j.val - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    exact towerGap_eq_sub αTop (j.val - 1)
  rw [hα_diff]
  change ((d.H_fn j : ℝ) * (Real.log (d.Q_fn j : ℝ) + 1)) ^ 2 *
      ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1)) *
      ((Nat.factorial (2 * k_max) : ℝ)) * (d.Q_fn j' : ℝ) *
      (d.P_fn j : ℝ) ^ (-2 * d.gap_fn j) ≤ ρ / (2 : ℝ) ^ (j.val + 1)
  have hα0 := d.hα0
  have hρ0 := d.hρ0
  have hgap_eq : d.gap_fn j = towerGap αTop j'.val := by simp [LogLadderCtx.gap_fn, hj, j']
  have hg_pos : 0 < d.gap_fn j := (d.gap_pos_le j).1
  have hPpos : (0 : ℝ) < (d.P_fn j : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j by have := (d.P_bds j).1; omega)
  have hlogP_lo : (1 / 2 : ℝ) * d.L_fin j ≤ Real.log (d.P_fn j : ℝ) := by
    linarith [(d.P_bds j).2.1, d.L_ge100 j]
  have hlogP'_lo : (1 / 2 : ℝ) * d.L_fin j' ≤ Real.log (d.P_fn j' : ℝ) := by
    linarith [(d.P_bds j').2.1, d.L_ge100 j']
  have hL_ge_L' : d.L_fin j' ≤ d.L_fin j := by
    have h1 := d.step_U_le_L j hj
    have h16 : (16 : ℝ) ≤ 16 / d.gap_fn j := by
      rw [le_div_iff₀ hg_pos]; linarith [(d.gap_pos_le j).2, d.hα1]
    have hU' := d.U_ge_L_add2 j'
    have hL' := d.L_ge100 j'
    nlinarith only [h1, h16, hU', hL']
  -- Factor 1: H_j^2 ≤ P_j^{g / 2}
  have hH_sq : (d.H_fn j : ℝ) ^ 2 ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) := by
    calc
      (d.H_fn j : ℝ) ^ 2 ≤ ((d.P_fn j : ℝ) ^ (d.gap_fn j / 4)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (d.H_bounds j).2.1 2
      _ = (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hPpos.le]; congr 1; ring
  -- Factor 2: V j' * Q j' ≤ Q j'^3 ≤ P_j^{3 g / 8}
  have hQ'_le : (d.Q_fn j' : ℝ) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 8) := by
    have hQpos : (0 : ℝ) < (d.Q_fn j' : ℝ) := by
      exact_mod_cast (show 0 < d.Q_fn j' by have := (d.Q_bds j').1; omega)
    have h1 := d.step_U_le_L j hj
    have h2 : d.U_fin j' ≤ (d.gap_fn j / 16) * d.L_fin j := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ d.gap_fn j / 16 by positivity)
      have hcancel : (d.gap_fn j / 16) * ((16 / d.gap_fn j) * d.U_fin j') = d.U_fin j' := by
        have := hg_pos.ne'; field_simp
      linarith
    have hlog_le : Real.log (d.Q_fn j' : ℝ) ≤ (d.gap_fn j / 8) * Real.log (d.P_fn j : ℝ) := by
      have hlogQ := (d.Q_bds j').2.2
      have h1' := mul_le_mul_of_nonneg_left hlogP_lo (show (0 : ℝ) ≤ d.gap_fn j / 8 by positivity)
      have hrew : (d.gap_fn j / 8) * ((1 / 2 : ℝ) * d.L_fin j) =
          (d.gap_fn j / 16) * d.L_fin j := by ring
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log hQpos] at hexp
    rwa [Real.rpow_def_of_pos hPpos, mul_comm]
  have hVQ' : (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ) ≤
      (d.P_fn j : ℝ) ^ (3 * d.gap_fn j / 8) := by
    have hH'Q' : (d.H_fn j' : ℝ) ≤ (d.Q_fn j' : ℝ) :=
      (d.H_bounds j').2.2.2.trans (by exact_mod_cast (d.PQ_lt j').le)
    have hlogQ' : Real.log (d.Q_fn j' : ℝ) + 1 ≤ (d.Q_fn j' : ℝ) :=
      log_add_one_le_self (by exact_mod_cast (show 1 ≤ d.Q_fn j' by have := (d.Q_bds j').1; omega))
    have hlogQ'_nn : 0 ≤ Real.log (d.Q_fn j' : ℝ) + 1 := by
      have : 0 ≤ Real.log (d.Q_fn j' : ℝ) := Real.log_nonneg
        (by exact_mod_cast (show 1 ≤ d.Q_fn j' by have := (d.Q_bds j').1; omega))
      linarith
    calc
      (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ)
        ≤ (d.Q_fn j' : ℝ) * (d.Q_fn j' : ℝ) * (d.Q_fn j' : ℝ) := by gcongr
      _ = (d.Q_fn j' : ℝ) ^ 3 := by ring
      _ ≤ ((d.P_fn j : ℝ) ^ (d.gap_fn j / 8)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hQ'_le 3
      _ = (d.P_fn j : ℝ) ^ (3 * d.gap_fn j / 8) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hPpos.le]; congr 1; ring
  -- Factor 3: (2 * k_max)! ≤ P_j^{g / 3}
  have hfac_le : ((Nat.factorial (2 * k_max) : ℝ)) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 3) := by
    have hk_ge1 : 1 ≤ 2 * k_max := by omega
    have hfac_pos : (0 : ℝ) < ((Nat.factorial (2 * k_max) : ℝ)) := by
      exact_mod_cast Nat.factorial_pos _
    have h2k_le : ((2 * k_max : ℕ) : ℝ) ≤ 6 * (d.L_fin j / d.L_fin j') := by
      have hL'_pos : 0 < d.L_fin j' := by linarith [d.L_ge100 j']
      have hfl : (⌊Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)⌋₊ : ℝ) ≤
          Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) :=
        Nat.floor_le (div_nonneg (by linarith [d.L_ge100 j]) (by linarith [d.L_ge100 j']))
      have hdiv : Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) ≤
          2 * (d.L_fin j / d.L_fin j') := by
        calc
          Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)
            ≤ d.L_fin j / ((1 / 2 : ℝ) * d.L_fin j') :=
              div_le_div₀ (by linarith [d.L_ge100 j]) (d.P_bds j).2.2 (by positivity) hlogP'_lo
          _ = 2 * (d.L_fin j / d.L_fin j') := by ring
      have h1_le : (1 : ℝ) ≤ d.L_fin j / d.L_fin j' := (one_le_div hL'_pos).mpr hL_ge_L'
      have hcast : ((2 * k_max : ℕ) : ℝ) =
          2 * ((⌊Real.log (d.P_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)⌋₊ : ℝ) + 1) := by
        dsimp [k_max]; push_cast; ring
      linarith
    have hlog_2k : Real.log ((2 * k_max : ℕ) : ℝ) ≤ (d.gap_fn j / 24) * d.L_fin j' := by
      have hL'_ge1 : (1 : ℝ) ≤ d.L_fin j' := by linarith [d.L_ge100 j']
      have h2k_exp : ((2 * k_max : ℕ) : ℝ) ≤ 6 * Real.exp ((d.gap_fn j / 32) * d.L_fin j') := by
        calc
          ((2 * k_max : ℕ) : ℝ) ≤ 6 * (d.L_fin j / d.L_fin j') := h2k_le
          _ ≤ 6 * d.L_fin j := by
              gcongr; exact div_le_self (by linarith [d.L_ge100 j]) hL'_ge1
          _ ≤ 6 * Real.exp ((d.gap_fn j / 32) * d.L_fin j') := by
              gcongr; rw [hgap_eq]; exact (d.hstep j hj).2
      have hlog1 := Real.log_le_log (by exact_mod_cast (show 0 < 2 * k_max by omega)) h2k_exp
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog1
      have hlog6 : Real.log 6 ≤ 6 := log_le_self_of_pos (by norm_num)
      have hj'_lt : j'.val + 1 < d.J := by dsimp [j']; have := j.isLt; omega
      have hinv := towerL_inv d.hα0 d.hα1 d.hρ0 d.hC_M j'.val
      rw [← (d.hLU_eq j' hj'_lt).1, ← hgap_eq] at hinv
      have hC_ge : (100 : ℝ) ≤ C0 * ((j'.val : ℝ) + 2) ^ 2 := by
        have : (0 : ℝ) ≤ (j'.val : ℝ) := Nat.cast_nonneg _
        nlinarith only [hC100, this]
      have hsc1 : (d.gap_fn j / 32) * d.L_fin j' = (1 / 32 : ℝ) * (d.gap_fn j * d.L_fin j') := by ring
      have hsc2 : (d.gap_fn j / 24) * d.L_fin j' = (1 / 24 : ℝ) * (d.gap_fn j * d.L_fin j') := by ring
      dsimp [C0] at hC_ge
      linarith
    have hlog_fac : Real.log ((Nat.factorial (2 * k_max) : ℝ)) ≤
        (d.gap_fn j / 3) * Real.log (d.P_fn j : ℝ) := by
      have h1 := log_factorial_le_mul_log hk_ge1
      have h2 : ((2 * k_max : ℕ) : ℝ) * Real.log ((2 * k_max : ℕ) : ℝ) ≤
          (6 * (d.L_fin j / d.L_fin j')) * ((d.gap_fn j / 24) * d.L_fin j') :=
        mul_le_mul h2k_le hlog_2k
          (Real.log_nonneg (by exact_mod_cast hk_ge1))
          (by have := d.L_ge100 j; have := d.L_ge100 j'; positivity)
      have h3 : (6 * (d.L_fin j / d.L_fin j')) * ((d.gap_fn j / 24) * d.L_fin j') =
          (d.gap_fn j / 4) * d.L_fin j := by
        have hL'_ne : d.L_fin j' ≠ 0 := by linarith [d.L_ge100 j']
        field_simp; ring
      have h4 : (d.gap_fn j / 4) * d.L_fin j ≤ (d.gap_fn j / 3) * Real.log (d.P_fn j : ℝ) := by
        have hlogP_lo' : (3 / 4 : ℝ) * d.L_fin j ≤ Real.log (d.P_fn j : ℝ) := by
          linarith [(d.P_bds j).2.1, d.L_ge100 j]
        have hmul := mul_le_mul_of_nonneg_left hlogP_lo' (show (0 : ℝ) ≤ d.gap_fn j / 3 by positivity)
        have hrew : (d.gap_fn j / 3) * ((3 / 4 : ℝ) * d.L_fin j) = (d.gap_fn j / 4) * d.L_fin j := by
          ring
        linarith
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_fac
    rw [Real.exp_log hfac_pos] at hexp
    rwa [Real.rpow_def_of_pos hPpos, mul_comm (Real.log _)]
  -- Factor 4: (log Q_j + 1)^2 ≤ (ρ / 2^(j + 1)) * P_j^{g / 2}
  have hlogQ_sq : (Real.log (d.Q_fn j : ℝ) + 1) ^ 2 ≤
      (ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) := by
    have hQpos : 0 < Real.log (d.Q_fn j : ℝ) + 1 := by
      have : 0 ≤ Real.log (d.Q_fn j : ℝ) := Real.log_nonneg
        (by exact_mod_cast (show 1 ≤ d.Q_fn j by have := (d.Q_bds j).1; omega))
      linarith
    have hL_pos : 0 < d.L_fin j := by linarith [d.L_ge100 j]
    have hgapL : 10000 * C0 * ((j.val : ℝ) + 1) ^ 2 ≤ d.gap_fn j * d.L_fin j := d.gap_L_ge j
    have hlogL : Real.log (d.L_fin j) ≤ (d.gap_fn j / 30) * d.L_fin j := by
      have h1 := log_le_mul_add_log_inv hL_pos (show 0 < d.gap_fn j / 40 by positivity)
      have h2 : Real.log (1 / (d.gap_fn j / 40)) =
          Real.log (40 / αTop) + ((j'.val + 2 : ℕ) : ℝ) * Real.log 2 := by
        have heq : 1 / (d.gap_fn j / 40) = (40 / αTop) * (2 : ℝ) ^ (j'.val + 2) := by
          rw [hgap_eq]; unfold towerGap; field_simp
        rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h3 : Real.log (40 / αTop) ≤ C0 :=
        (Real.log_le_log (by positivity) (by gcongr; norm_num)).trans hClog
      have hj'c : ((j'.val + 2 : ℕ) : ℝ) = (j.val : ℝ) + 1 := by
        have h1 : j'.val + 2 = j.val + 1 := by dsimp [j']; omega
        rw [h1]; push_cast; rfl
      have h4 : ((j'.val + 2 : ℕ) : ℝ) * Real.log 2 ≤ (j.val : ℝ) + 1 := by
        rw [hj'c]; nlinarith only [log_two_le_one]
      have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      have h1le : (1 : ℝ) ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have hle_sq : (j.val : ℝ) + 1 ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have h5 : Real.log (1 / (d.gap_fn j / 40)) ≤ 2 * C0 * ((j.val : ℝ) + 1) ^ 2 := by
        rw [h2]; nlinarith only [hC100, h3, h4, h1le, hle_sq]
      have hsc1 : (d.gap_fn j / 40) * d.L_fin j = (1 / 40 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc2 : (d.gap_fn j / 30) * d.L_fin j = (1 / 30 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc3 : 10000 * C0 * ((j.val : ℝ) + 1) ^ 2 =
          5000 * (2 * C0 * ((j.val : ℝ) + 1) ^ 2) := by ring
      have hgl_nn : 0 ≤ d.gap_fn j * d.L_fin j := by positivity
      linarith
    have hlog_U : Real.log (Real.log (d.Q_fn j : ℝ) + 1) ≤ (d.gap_fn j / 12) * d.L_fin j := by
      have hsc_30 : (d.gap_fn j / 30) * d.L_fin j = (1 / 30 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc_12 : (d.gap_fn j / 12) * d.L_fin j = (1 / 12 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      by_cases hj_lt : j.val + 1 < d.J
      · have hU_le : Real.log (d.Q_fn j : ℝ) + 1 ≤ 2 * Real.exp (towerM ρ j.val) * d.L_fin j := by
          have h1 := (d.Q_bds j).2.2
          rw [(d.hLU_eq j hj_lt).2] at h1
          unfold towerU at h1
          rw [← (d.hLU_eq j hj_lt).1] at h1
          have h2 : (1 : ℝ) ≤ Real.exp (towerM ρ j.val) :=
            Real.one_le_exp (by unfold towerM; positivity)
          have h3 := d.L_ge100 j
          nlinarith only [h1, h2, h3]
        have hlog1 := Real.log_le_log hQpos hU_le
        rw [Real.log_mul (by positivity) hL_pos.ne',
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog1
        have hM_le : towerM ρ j.val ≤ 2 * C0 * ((j.val : ℝ) + 1) ^ 2 := by
          unfold towerM
          have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          have hsq : ((j.val : ℝ) + 1) * ((j.val : ℝ) + 2) ≤ 2 * ((j.val : ℝ) + 1) ^ 2 := by
            nlinarith only [hj_nn]
          have h2rho : 4 / ρ ≤ C0 := by
            have hrew : 4 / ρ = (4 / 10 : ℝ) * (10 / ρ) := by ring
            have : 0 < 10 / ρ := by positivity
            linarith
          have h1 := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 / ρ by positivity)
          have h2 := mul_le_mul_of_nonneg_right h2rho (sq_nonneg ((j.val : ℝ) + 1))
          have hrew : (2 / ρ) * (2 * ((j.val : ℝ) + 1) ^ 2) =
              (4 / ρ) * ((j.val : ℝ) + 1) ^ 2 := by ring
          have hC_ge : (2 : ℝ) ≤ C0 * ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hC100, hj_nn]
          linarith
        have h1_le : (1 : ℝ) ≤ C0 * ((j.val : ℝ) + 1) ^ 2 := by
          have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          nlinarith only [hC100, this]
        linarith [log_two_le_one]
      · have hjeq : j = ⟨d.J - 1, by have := d.hJ2; omega⟩ :=
          Fin.ext (by dsimp only; have := j.isLt; omega)
        have hU_le : Real.log (d.Q_fn j : ℝ) + 1 ≤ 2 * (d.L_fin j) ^ 2 := by
          have h1 : Real.log (d.Q_fn j : ℝ) ≤ (ε / 8) * Real.log (X : ℝ) := by
            have h := (d.Q_bds j).2.2
            have hU : d.U_fin j = min (ε / 8) (αTop / 4) * Real.log (X : ℝ) := by rw [hjeq, d.hU_last]
            have hmin : min (ε / 8) (αTop / 4) ≤ ε / 8 := min_le_left _ _
            nlinarith only [h, hU, hmin, d.hlogX_pos]
          have hlogX_pos := d.hlogX_pos
          have hlogX_le : Real.log (X : ℝ) ≤ (d.L_fin j) ^ 2 := by
            have hr := Real.rpow_le_rpow (by positivity) d.hL_last_lo
              (show (0 : ℝ) ≤ 21 / 19 by norm_num)
            rw [← Real.rpow_mul hlogX_pos.le,
              show ((19 : ℝ) / 21) * (21 / 19) = 1 by norm_num, Real.rpow_one] at hr
            rw [← hjeq] at hr
            have hLge1 : (1 : ℝ) ≤ d.L_fin j := by linarith [d.L_ge100 j]
            have h2 : (d.L_fin j) ^ ((21 : ℝ) / 19) ≤ (d.L_fin j) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hLge1 (by norm_num)
            rw [Real.rpow_two] at h2
            exact hr.trans h2
          have hL100 := d.L_ge100 j
          have hε_le : (ε / 8) * Real.log (X : ℝ) ≤ Real.log (X : ℝ) := by
            nlinarith only [d.hε0, d.hε1, hlogX_pos]
          nlinarith only [h1, hlogX_le, hL100, hε_le]
        have hlog1 := Real.log_le_log hQpos hU_le
        rw [Real.log_mul (by norm_num) (sq_pos_of_pos hL_pos).ne', Real.log_pow] at hlog1
        have h1_le : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (d.gap_fn j * d.L_fin j) := by
          have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          have hC_ge : (100 : ℝ) ≤ C0 * ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hC100, this]
          linarith
        push_cast at hlog1
        linarith [log_two_le_one]
    have hlog_ineq :
        Real.log ((Real.log (d.Q_fn j : ℝ) + 1) ^ 2) ≤
          Real.log ((ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 2)) := by
      rw [Real.log_pow,
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hPpos _).ne',
        Real.log_div hρ0.ne' (by positivity), Real.log_pow, Real.log_rpow hPpos]
      have hneg_rho : -C0 ≤ Real.log ρ := by
        have h := hClogrho
        rw [Real.log_div (by norm_num) hρ0.ne', Real.log_one, zero_sub] at h
        linarith
      have h2j : ((j.val : ℝ) + 1) * Real.log 2 ≤ (j.val : ℝ) + 1 := by
        nlinarith only [log_two_le_one]
      have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      have h1le : (1 : ℝ) ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have hle_sq : (j.val : ℝ) + 1 ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have hpen : C0 + ((j.val : ℝ) + 1) ≤ 2 * C0 * ((j.val : ℝ) + 1) ^ 2 := by
        nlinarith only [hC100, h1le, hle_sq]
      have hlogP_hi : (d.gap_fn j / 4) * d.L_fin j ≤ (d.gap_fn j / 2) * Real.log (d.P_fn j : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlogP_lo (show (0 : ℝ) ≤ d.gap_fn j / 2 by positivity)
        have hrew : (d.gap_fn j / 2) * ((1 / 2 : ℝ) * d.L_fin j) = (d.gap_fn j / 4) * d.L_fin j := by
          ring
        linarith
      have hsc_12 : (d.gap_fn j / 12) * d.L_fin j = (1 / 12 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc_4 : (d.gap_fn j / 4) * d.L_fin j = (1 / 4 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc_gap : 10000 * C0 * ((j.val : ℝ) + 1) ^ 2 =
          5000 * (2 * C0 * ((j.val : ℝ) + 1) ^ 2) := by ring
      push_cast
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_ineq
    rw [Real.exp_log (sq_pos_of_pos hQpos),
      Real.exp_log (mul_pos (by positivity) (Real.rpow_pos_of_pos hPpos _))] at hexp
    exact hexp
  -- Combine all four factors
  have hP_ge1 : (1 : ℝ) ≤ (d.P_fn j : ℝ) := by
    exact_mod_cast (show 1 ≤ d.P_fn j by have := (d.P_bds j).1; omega)
  have hrpow_le1 :
      (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) *
        (d.P_fn j : ℝ) ^ (3 * d.gap_fn j / 8) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 3) *
        (d.P_fn j : ℝ) ^ (-2 * d.gap_fn j) ≤ 1 := by
    rw [← Real.rpow_add hPpos, ← Real.rpow_add hPpos, ← Real.rpow_add hPpos,
      ← Real.rpow_add hPpos]
    have hexp_neg :
        d.gap_fn j / 2 + d.gap_fn j / 2 + 3 * d.gap_fn j / 8 + d.gap_fn j / 3 +
          -2 * d.gap_fn j ≤ 0 := by linarith
    calc
      (d.P_fn j : ℝ) ^ (d.gap_fn j / 2 + d.gap_fn j / 2 + 3 * d.gap_fn j / 8 +
          d.gap_fn j / 3 + -2 * d.gap_fn j)
        ≤ (d.P_fn j : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP_ge1 hexp_neg
      _ = 1 := Real.rpow_zero _
  have hrew :
      ((d.H_fn j : ℝ) * (Real.log (d.Q_fn j : ℝ) + 1)) ^ 2 *
        ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1)) *
        ((Nat.factorial (2 * k_max) : ℝ)) * (d.Q_fn j' : ℝ) *
        (d.P_fn j : ℝ) ^ (-2 * d.gap_fn j) =
      (d.H_fn j : ℝ) ^ 2 * (Real.log (d.Q_fn j : ℝ) + 1) ^ 2 *
        ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ)) *
        ((Nat.factorial (2 * k_max) : ℝ)) * (d.P_fn j : ℝ) ^ (-2 * d.gap_fn j) := by ring
  rw [hrew]
  calc
    (d.H_fn j : ℝ) ^ 2 * (Real.log (d.Q_fn j : ℝ) + 1) ^ 2 *
        ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ)) *
        ((Nat.factorial (2 * k_max) : ℝ)) * (d.P_fn j : ℝ) ^ (-2 * d.gap_fn j)
      ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) *
          ((ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 2)) *
          (d.P_fn j : ℝ) ^ (3 * d.gap_fn j / 8) *
          (d.P_fn j : ℝ) ^ (d.gap_fn j / 3) *
          (d.P_fn j : ℝ) ^ (-2 * d.gap_fn j) := by
        have hnn1 : 0 ≤ (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ) := by
          have : 0 ≤ Real.log (d.Q_fn j' : ℝ) := Real.log_nonneg
            (by exact_mod_cast (show 1 ≤ d.Q_fn j' by have := (d.Q_bds j').1; omega))
          positivity
        gcongr
    _ = (ρ / (2 : ℝ) ^ (j.val + 1)) *
          ((d.P_fn j : ℝ) ^ (d.gap_fn j / 2) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) *
            (d.P_fn j : ℝ) ^ (3 * d.gap_fn j / 8) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 3) *
            (d.P_fn j : ℝ) ^ (-2 * d.gap_fn j)) := by ring
    _ ≤ (ρ / (2 : ℝ) ^ (j.val + 1)) * 1 :=
        mul_le_mul_of_nonneg_left hrpow_le1 (by positivity)
    _ = ρ / (2 : ℝ) ^ (j.val + 1) := mul_one _

private lemma LogLadderCtx.bounds_top_log {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) :
    (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) ≤
      Real.log (d.toScaleLadder.P d.toScaleLadder.jLast : ℝ) := by
  let jL : Fin d.J := ⟨d.J - 1, by have := d.hJ2; omega⟩
  have hjL : d.toScaleLadder.jLast = jL := Fin.ext rfl
  rw [hjL]
  change (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) ≤ Real.log (d.P_fn jL : ℝ)
  have hlogP := (d.P_bds jL).2.1
  have hsplit : (Real.log (X : ℝ)) ^ ((19 : ℝ) / 21) =
      (Real.log (X : ℝ)) ^ ((1 : ℝ) / 210) * (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) := by
    rw [← Real.rpow_add d.hlogX_pos]; congr 1; norm_num
  have hge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) :=
    Real.one_le_rpow (by linarith [d.hlogX16]) (by norm_num)
  nlinarith only [hlogP, d.hL_last_lo, hsplit, d.hpow210, hge1]

private lemma LogLadderCtx.bounds_top_k {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) :
    d.toScaleLadder.topK ≤ d.toScaleLadder.H d.toScaleLadder.jLast := by
  have hC100 := (towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M).1
  have hlogX_pos := d.hlogX_pos
  have hα0 := d.hα0
  let jL : Fin d.J := ⟨d.J - 1, by have := d.hJ2; omega⟩
  have hjL : d.toScaleLadder.jLast = jL := Fin.ext rfl
  dsimp only [ScaleLadder.topK]
  rw [hjL]
  change ⌈Real.log (X : ℝ) / Real.log (d.P_fn jL : ℝ)⌉₊ ≤ d.H_fn jL
  have hlogP_ge : (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) ≤ Real.log (d.P_fn jL : ℝ) := by
    have h := d.bounds_top_log
    rw [hjL] at h
    exact h
  have hk_le : (⌈Real.log (X : ℝ) / Real.log (d.P_fn jL : ℝ)⌉₊ : ℝ) ≤
      2 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) := by
    have hceil : (⌈Real.log (X : ℝ) / Real.log (d.P_fn jL : ℝ)⌉₊ : ℝ) <
        Real.log (X : ℝ) / Real.log (d.P_fn jL : ℝ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlogX_pos.le (by positivity))
    have hdiv : Real.log (X : ℝ) / Real.log (d.P_fn jL : ℝ) ≤
        (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) := by
      calc
        Real.log (X : ℝ) / Real.log (d.P_fn jL : ℝ)
          ≤ Real.log (X : ℝ) / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) :=
            div_le_div_of_nonneg_left hlogX_pos.le (by positivity) hlogP_ge
        _ = (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) := by
            have h1 : Real.log (X : ℝ) / (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) =
                (Real.log (X : ℝ)) ^ ((1 : ℝ) - (9 : ℝ) / 10) := by
              rw [Real.rpow_sub hlogX_pos, Real.rpow_one]
            rw [h1]; congr 1; norm_num
    have hge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) :=
      Real.one_le_rpow (by linarith [d.hlogX16]) (by norm_num)
    linarith
  have h2J_le : (2 : ℝ) ^ d.J ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 100) := by
    have hJ_le : (d.J : ℝ) ≤ (1 / 100 : ℝ) * Real.log (Real.log (X : ℝ)) := by
      have hJ_ge1 : (1 : ℝ) ≤ (d.J : ℝ) := by exact_mod_cast (show 1 ≤ d.J by have := d.hJ2; omega)
      have hJ_le_sq : (d.J : ℝ) ≤ (d.J : ℝ) ^ 2 := by nlinarith only [hJ_ge1]
      nlinarith only [d.hJ_loglog, hC100, hJ_le_sq]
    have hlog_le : Real.log ((2 : ℝ) ^ d.J) ≤ (1 / 100 : ℝ) * Real.log (Real.log (X : ℝ)) := by
      rw [Real.log_pow]; nlinarith only [hJ_le, log_two_le_one]
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (by positivity)] at hexp
    rwa [Real.rpow_def_of_pos hlogX_pos, mul_comm]
  have hgapL_ge : αTop / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 100) ≤ d.gap_fn jL := by
    have hgap_eq : d.gap_fn jL = αTop / (2 : ℝ) ^ d.J := by
      dsimp [LogLadderCtx.gap_fn, jL]
      rw [ite_eq_left (by have := d.hJ2; omega)]
      unfold towerGap
      congr 2
      have := d.hJ2; omega
    rw [hgap_eq]
    exact div_le_div_of_nonneg_left hα0.le (by positivity) h2J_le
  have harg_ge : 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) ≤
      (d.gap_fn jL / 4) * Real.log (d.P_fn jL : ℝ) := by
    calc
      4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10)
        ≤ ((αTop / 4) * (Real.log (X : ℝ)) ^ ((79 : ℝ) / 100)) *
            (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) := by
          have h1 := mul_le_mul_of_nonneg_left d.hpow79 (show (0 : ℝ) ≤ αTop / 4 by positivity)
          have h2 : (αTop / 4) * (16 / αTop) = 4 := by field_simp; norm_num
          have h3 : (4 : ℝ) ≤ (αTop / 4) * (Real.log (X : ℝ)) ^ ((79 : ℝ) / 100) := by linarith
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (αTop / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 100) / 4) *
            (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) := by
          have hsub : (Real.log (X : ℝ)) ^ ((79 : ℝ) / 100) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) =
              (Real.log (X : ℝ)) ^ ((9 : ℝ) / 10) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 100) := by
            rw [← Real.rpow_add hlogX_pos, ← Real.rpow_sub hlogX_pos]; congr 1; norm_num
          rw [mul_assoc, hsub]; ring
      _ ≤ (d.gap_fn jL / 4) * Real.log (d.P_fn jL : ℝ) := by
          have : 0 ≤ d.gap_fn jL := (d.gap_pos_le jL).1.le
          gcongr
  have hPpos : (0 : ℝ) < (d.P_fn jL : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn jL by have := (d.P_bds jL).1; omega)
  have hH_ge : 2 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) ≤ (d.H_fn jL : ℝ) := by
    have hH := (d.H_bounds jL).1
    have hexp : 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10) ≤ (d.P_fn jL : ℝ) ^ (d.gap_fn jL / 4) := by
      rw [Real.rpow_def_of_pos hPpos]
      have hlin := Real.add_one_le_exp (4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10))
      have hmono : Real.exp (4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 10)) ≤
          Real.exp (Real.log (d.P_fn jL : ℝ) * (d.gap_fn jL / 4)) :=
        Real.exp_le_exp.mpr (by linarith [harg_ge])
      linarith
    linarith
  exact_mod_cast (hk_le.trans hH_ge)

private lemma LogLadderCtx.bounds_top_slice {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) :
    d.toScaleLadder.sliceFactor d.toScaleLadder.jLast ≤ (X : ℝ) ^ (αTop / 2) := by
  have hα0 := d.hα0
  have hX_pos := d.hX_pos
  have hX_gt1 := d.hX_gt1
  let jL : Fin d.J := ⟨d.J - 1, by have := d.hJ2; omega⟩
  have hjL : d.toScaleLadder.jLast = jL := Fin.ext rfl
  dsimp only [ScaleLadder.sliceFactor]
  rw [hjL]
  change (d.H_fn jL : ℝ) * (Real.log (d.Q_fn jL : ℝ) + 1) ≤ (X : ℝ) ^ (αTop / 2)
  have hPpos : (0 : ℝ) < (d.P_fn jL : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn jL by have := (d.P_bds jL).1; omega)
  have hPge1 : (1 : ℝ) ≤ (d.P_fn jL : ℝ) := by
    exact_mod_cast (show 1 ≤ d.P_fn jL by have := (d.P_bds jL).1; omega)
  have hH_le : (d.H_fn jL : ℝ) ≤ (X : ℝ) ^ (αTop / 4) := by
    calc
      (d.H_fn jL : ℝ) ≤ (d.P_fn jL : ℝ) ^ (d.gap_fn jL / 4) := (d.H_bounds jL).2.1
      _ ≤ (d.P_fn jL : ℝ) ^ (αTop / 4) :=
          Real.rpow_le_rpow_of_exponent_le hPge1 (by linarith [(d.gap_pos_le jL).2])
      _ ≤ ((X : ℝ) ^ (ε / 8)) ^ (αTop / 4) :=
          Real.rpow_le_rpow hPpos.le
            ((by exact_mod_cast (d.PQ_lt jL).le : (d.P_fn jL : ℝ) ≤ (d.Q_fn jL : ℝ)).trans (d.Q_top jL))
            (by positivity)
      _ = (X : ℝ) ^ ((ε / 8) * (αTop / 4)) := (Real.rpow_mul hX_pos.le _ _).symm
      _ ≤ (X : ℝ) ^ (αTop / 4) :=
          Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by nlinarith only [d.hε0, d.hε1, hα0])
  have hlogQ_le : Real.log (d.Q_fn jL : ℝ) + 1 ≤ (X : ℝ) ^ (αTop / 4) := by
    have h1 : Real.log (d.Q_fn jL : ℝ) ≤ Real.log (X : ℝ) := by
      have h := (d.Q_bds jL).2.2
      rw [d.hU_last] at h
      have hmin : min (ε / 8) (αTop / 4) ≤ ε / 8 := min_le_left _ _
      nlinarith only [h, hmin, d.hε0, d.hε1, d.hlogX_pos]
    have hlogX_le : Real.log (X : ℝ) + 1 ≤ (X : ℝ) ^ (αTop / 4) := by
      have h2 := log_le_self_of_pos (Real.rpow_pos_of_pos hX_pos (αTop / 8))
      rw [Real.log_rpow hX_pos] at h2
      have h3 : Real.log (X : ℝ) ≤ (8 / αTop) * (X : ℝ) ^ (αTop / 8) := by
        have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 8 / αTop by positivity)
        have hcancel : (8 / αTop) * ((αTop / 8) * Real.log (X : ℝ)) = Real.log (X : ℝ) := by
          field_simp
        linarith
      have hsq : (X : ℝ) ^ (αTop / 4) = (X : ℝ) ^ (αTop / 8) * (X : ℝ) ^ (αTop / 8) := by
        rw [← Real.rpow_add hX_pos]; congr 1; ring
      have hXp : (1 : ℝ) ≤ (X : ℝ) ^ (αTop / 8) := Real.one_le_rpow hX_gt1.le (by positivity)
      have hrew : 16 / αTop = 2 * (8 / αTop) := by ring
      have h8pos : (0 : ℝ) < 8 / αTop := by positivity
      nlinarith only [h3, hsq, d.hXa_big, hXp, hrew, h8pos]
    linarith
  have hprod_eq : (X : ℝ) ^ (αTop / 4) * (X : ℝ) ^ (αTop / 4) = (X : ℝ) ^ (αTop / 2) := by
    rw [← Real.rpow_add hX_pos]; congr 1; ring
  have hlogQ_nn : 0 ≤ Real.log (d.Q_fn jL : ℝ) + 1 := by
    have : 0 ≤ Real.log (d.Q_fn jL : ℝ) := Real.log_nonneg
      (by exact_mod_cast (show 1 ≤ d.Q_fn jL by have := (d.Q_bds jL).1; omega))
    linarith
  calc
    (d.H_fn jL : ℝ) * (Real.log (d.Q_fn jL : ℝ) + 1)
      ≤ (X : ℝ) ^ (αTop / 4) * (X : ℝ) ^ (αTop / 4) :=
        mul_le_mul hH_le hlogQ_le hlogQ_nn (by positivity)
    _ = (X : ℝ) ^ (αTop / 2) := hprod_eq

private lemma LogLadderCtx.bounds_Q_last_le {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) :
    (d.toScaleLadder.Q d.toScaleLadder.jLast : ℝ) ≤ (X : ℝ) ^ (αTop / 4) := by
  let jL : Fin d.J := ⟨d.J - 1, by have := d.hJ2; omega⟩
  have hjL : d.toScaleLadder.jLast = jL := Fin.ext rfl
  rw [hjL]
  change (d.Q_fn jL : ℝ) ≤ (X : ℝ) ^ (αTop / 4)
  have h1 : (d.Q_fn jL : ℝ) ≤ Real.exp (d.U_fin jL) := Nat.floor_le (Real.exp_pos _).le
  rw [d.hU_last] at h1
  have h2 : Real.exp (min (ε / 8) (αTop / 4) * Real.log (X : ℝ)) =
      (X : ℝ) ^ (min (ε / 8) (αTop / 4)) := by
    rw [Real.rpow_def_of_pos d.hX_pos]; ring_nf
  have h3 : (X : ℝ) ^ (min (ε / 8) (αTop / 4)) ≤ (X : ℝ) ^ (αTop / 4) :=
    Real.rpow_le_rpow_of_exponent_le d.hX_gt1.le (min_le_right _ _)
  linarith

private lemma LogLadderCtx.stepKMaxQ_add_one_le_U {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) ≤ d.U_fin j := by
  dsimp only [ScaleLadder.stepKMaxQ, LogLadderCtx.toScaleLadder]
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hlogP'_ge2 : (2 : ℝ) ≤ Real.log (d.P_fn j' : ℝ) := by
    linarith [(d.P_bds j').2.1, d.L_ge100 j']
  have hU_ge100 : (100 : ℝ) ≤ d.U_fin j := by linarith [d.L_ge100 j, d.U_ge_L_add2 j]
  have hlogQ_nn : 0 ≤ Real.log (d.Q_fn j : ℝ) := by linarith [(d.Q_bds j).2.1]
  have hfl : (⌊Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)⌋₊ : ℝ) ≤
      Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) :=
    Nat.floor_le (div_nonneg hlogQ_nn (by linarith))
  have hdiv : Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) ≤ d.U_fin j / 2 :=
    div_le_div₀ (by linarith) (d.Q_bds j).2.2 (by norm_num) hlogP'_ge2
  push_cast
  linarith

private lemma LogLadderCtx.log_U_le_gap_L_prev {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    Real.log (d.U_fin j) + 1 ≤ (d.gap_fn j / 4) * d.L_fin j' := by
  dsimp only
  obtain ⟨hC100, _, hCrho, _, _⟩ := towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M
  let C0 := towerC0 αTop ρ C_M
  change 100 ≤ C0 at hC100
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hgap_eq : d.gap_fn j = towerGap αTop j'.val := by simp [LogLadderCtx.gap_fn, hj, j']
  have hU_pos : 0 < d.U_fin j := by linarith [d.L_ge100 j, d.U_ge_L_add2 j]
  by_cases hj_lt : j.val + 1 < d.J
  · have hj'_lt : j'.val + 1 < d.J := by dsimp [j']; have := j.isLt; omega
    have hU_eq : d.U_fin j = Real.exp (towerM ρ j.val) * d.L_fin j := by
      rw [(d.hLU_eq j hj_lt).2, (d.hLU_eq j hj_lt).1]; rfl
    have hL_pos : 0 < d.L_fin j := by linarith [d.L_ge100 j]
    have hL_le : d.L_fin j ≤ Real.exp ((d.gap_fn j / 32) * d.L_fin j') := by
      rw [hgap_eq]; exact (d.hstep j hj).2
    have hlogU : Real.log (d.U_fin j) ≤ towerM ρ j.val + (d.gap_fn j / 32) * d.L_fin j' := by
      rw [hU_eq, Real.log_mul (Real.exp_pos _).ne' hL_pos.ne', Real.log_exp]
      have hlogL := Real.log_le_log hL_pos hL_le
      rw [Real.log_exp] at hlogL
      linarith
    have hinv := towerL_inv d.hα0 d.hα1 d.hρ0 d.hC_M j'.val
    rw [← (d.hLU_eq j' hj'_lt).1, ← hgap_eq] at hinv
    have hM_le : towerM ρ j.val ≤ 2 * C0 * ((j'.val : ℝ) + 2) ^ 2 := by
      unfold towerM
      have hρ0 := d.hρ0
      have hj'_nn : (0 : ℝ) ≤ (j'.val : ℝ) := Nat.cast_nonneg _
      have hj_eq : (j.val : ℝ) = (j'.val : ℝ) + 1 := by
        have : j.val = j'.val + 1 := by dsimp [j']; omega
        exact_mod_cast this
      have hprod : ((j.val : ℝ) + 1) * ((j.val : ℝ) + 2) ≤ 2 * ((j'.val : ℝ) + 2) ^ 2 := by
        rw [hj_eq]; nlinarith only [hj'_nn]
      have h4rho : 4 / ρ ≤ C0 := by
        have hrew : 4 / ρ = (4 / 10 : ℝ) * (10 / ρ) := by ring
        have : 0 < 10 / ρ := by positivity
        linarith
      have h1 := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 2 / ρ by positivity)
      have h2 := mul_le_mul_of_nonneg_right h4rho (sq_nonneg ((j'.val : ℝ) + 2))
      have hrew : (2 / ρ) * (2 * ((j'.val : ℝ) + 2) ^ 2) =
          (4 / ρ) * ((j'.val : ℝ) + 2) ^ 2 := by ring
      have hC_ge : (2 : ℝ) ≤ C0 * ((j'.val : ℝ) + 2) ^ 2 := by nlinarith only [hC100, hj'_nn]
      linarith
    have h1_le : (1 : ℝ) ≤ C0 * ((j'.val : ℝ) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ (j'.val : ℝ) := Nat.cast_nonneg _
      nlinarith only [hC100, this]
    have hsc1 : (d.gap_fn j / 32) * d.L_fin j' = (1 / 32 : ℝ) * (d.gap_fn j * d.L_fin j') := by ring
    have hsc2 : (d.gap_fn j / 4) * d.L_fin j' = (1 / 4 : ℝ) * (d.gap_fn j * d.L_fin j') := by ring
    dsimp [C0] at hM_le h1_le
    linarith
  · have hjeq : j = ⟨d.J - 1, by have := d.hJ2; omega⟩ :=
      Fin.ext (by dsimp only; have := j.isLt; omega)
    have hU_le : d.U_fin j ≤ Real.log (X : ℝ) := by
      rw [hjeq, d.hU_last]
      have hmin : min (ε / 8) (αTop / 4) ≤ ε / 8 := min_le_left _ _
      nlinarith only [hmin, d.hε0, d.hε1, d.hlogX_pos]
    have hlogU : Real.log (d.U_fin j) ≤ Real.log (Real.log (X : ℝ)) :=
      Real.log_le_log hU_pos hU_le
    have hpow_le : (Real.log (X : ℝ)) ^ ((19 : ℝ) / 21) ≤
        Real.exp ((d.gap_fn j / 32) * d.L_fin j') := by
      have h1 : (Real.log (X : ℝ)) ^ ((19 : ℝ) / 21) ≤ d.L_fin j := by
        rw [hjeq]; exact d.hL_last_lo
      have h2 : d.L_fin j ≤ Real.exp ((d.gap_fn j / 32) * d.L_fin j') := by
        rw [hgap_eq]; exact (d.hstep j hj).2
      exact h1.trans h2
    have hlog_pow := Real.log_le_log (Real.rpow_pos_of_pos d.hlogX_pos _) hpow_le
    rw [Real.log_rpow d.hlogX_pos, Real.log_exp] at hlog_pow
    have hll_big : (400 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have : 0 ≤ |Real.log (min (ε / 8) (αTop / 4) / 2)| := abs_nonneg _
      linarith [d.hloglog_big]
    have hsc : (d.gap_fn j / 4) * d.L_fin j' = 8 * ((d.gap_fn j / 32) * d.L_fin j') := by ring
    linarith

private lemma LogLadderCtx.bounds_step_kQ {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    d.toScaleLadder.stepKMaxQ j hj ≤ d.toScaleLadder.H j' := by
  dsimp only
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hgap_eq : d.gap_fn j = towerGap αTop j'.val := by simp [LogLadderCtx.gap_fn, hj, j']
  have hgap_prev : d.gap_fn j' = 2 * d.gap_fn j := by
    rw [hgap_eq]
    dsimp [LogLadderCtx.gap_fn, j']
    split_ifs with h0
    · unfold towerGap
      have hsub : j.val - 1 - 1 + 2 = j.val := by omega
      have hadd : j.val - 1 + 2 = j.val + 1 := by omega
      rw [hsub, hadd, pow_succ]; field_simp
    · have h0' : j.val - 1 = 0 := by omega
      rw [h0']; unfold towerGap; norm_num; ring
  have hk_le_U : (d.toScaleLadder.stepKMaxQ j hj : ℝ) ≤ d.U_fin j := by
    have h := d.stepKMaxQ_add_one_le_U j hj
    push_cast at h
    linarith
  have hlogU := d.log_U_le_gap_L_prev j hj
  have hlogP'_lo : (1 / 2 : ℝ) * d.L_fin j' ≤ Real.log (d.P_fn j' : ℝ) := by
    linarith [(d.P_bds j').2.1, d.L_ge100 j']
  have hg_pos : 0 < d.gap_fn j := (d.gap_pos_le j).1
  have h1 : Real.log (d.U_fin j) + 1 ≤ (d.gap_fn j' / 4) * Real.log (d.P_fn j' : ℝ) := by
    rw [hgap_prev]
    have hmul := mul_le_mul_of_nonneg_left hlogP'_lo
      (show (0 : ℝ) ≤ 2 * d.gap_fn j / 4 by positivity)
    have hrew : (2 * d.gap_fn j / 4) * ((1 / 2 : ℝ) * d.L_fin j') =
        (d.gap_fn j / 4) * d.L_fin j' := by ring
    linarith
  have hU_pos : 0 < d.U_fin j := by linarith [d.L_ge100 j, d.U_ge_L_add2 j]
  have hP'_pos : (0 : ℝ) < (d.P_fn j' : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j' by have := (d.P_bds j').1; omega)
  have hexp1 : Real.exp 1 * d.U_fin j ≤ (d.P_fn j' : ℝ) ^ (d.gap_fn j' / 4) := by
    have h := Real.exp_le_exp.mpr h1
    rw [Real.exp_add, Real.exp_log hU_pos, mul_comm (d.U_fin j)] at h
    rwa [Real.rpow_def_of_pos hP'_pos, mul_comm (Real.log _)]
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hU_le_H' : d.U_fin j ≤ (d.H_fn j' : ℝ) := by
    have hH' := (d.H_bounds j').1
    nlinarith only [hH', hexp1, he2, hU_pos]
  change d.toScaleLadder.stepKMaxQ j hj ≤ d.H_fn j'
  exact_mod_cast (hk_le_U.trans hU_le_H')

private lemma LogLadderCtx.bounds_step_log_kQ {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    Real.log ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) ≤
      (d.toScaleLadder.α j - d.toScaleLadder.α j') * Real.log (d.toScaleLadder.P j' : ℝ) := by
  dsimp only
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hα_diff : d.toScaleLadder.α j - d.toScaleLadder.α j' = d.gap_fn j := by
    dsimp [LogLadderCtx.toScaleLadder, LogLadderCtx.α_fn, LogLadderCtx.gap_fn, j']
    rw [ite_eq_left hj]
    have hsucc : j.val = (j.val - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    exact towerGap_eq_sub αTop (j.val - 1)
  rw [hα_diff]
  change Real.log ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) ≤
    d.gap_fn j * Real.log (d.P_fn j' : ℝ)
  have hk_pos : (0 : ℝ) < ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) := by positivity
  have hlog_k_le : Real.log ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) ≤
      Real.log (d.U_fin j) := Real.log_le_log hk_pos (d.stepKMaxQ_add_one_le_U j hj)
  have hlogU := d.log_U_le_gap_L_prev j hj
  have hlogP'_lo : (1 / 2 : ℝ) * d.L_fin j' ≤ Real.log (d.P_fn j' : ℝ) := by
    linarith [(d.P_bds j').2.1, d.L_ge100 j']
  have hg_pos : 0 < d.gap_fn j := (d.gap_pos_le j).1
  have hL'_pos : 0 < d.L_fin j' := by linarith [d.L_ge100 j']
  have hmul := mul_le_mul_of_nonneg_left hlogP'_lo hg_pos.le
  nlinarith only [hlog_k_le, hlogU, hmul, hg_pos, hL'_pos]

private lemma LogLadderCtx.bounds_step_boundQ {X : ℕ} {ε αTop ρ C_M : ℝ}
    (d : LogLadderCtx X ε αTop ρ C_M) (j : Fin d.J) (hj : 0 < j.val) :
    let j' : Fin d.J := ⟨j.val - 1, by omega⟩
    (d.toScaleLadder.sliceFactor j) ^ 2 * (d.toScaleLadder.sliceFactor j') *
      ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (d.toScaleLadder.Q j' : ℝ) ^ 2 *
      (d.toScaleLadder.P j : ℝ) ^ (-(d.toScaleLadder.α j - d.toScaleLadder.α j')) ≤
      ρ / (2 : ℝ) ^ (j.val + 1) := by
  obtain ⟨hC100, hClog, hCrho, _, hClogrho⟩ := towerC0_bounds d.hα0 d.hα1 d.hρ0 d.hC_M
  let C0 := towerC0 αTop ρ C_M
  change 100 ≤ C0 at hC100
  dsimp only [ScaleLadder.sliceFactor]
  let j' : Fin d.J := ⟨j.val - 1, by omega⟩
  have hα_diff : d.toScaleLadder.α j - d.toScaleLadder.α j' = d.gap_fn j := by
    dsimp [LogLadderCtx.toScaleLadder, LogLadderCtx.α_fn, LogLadderCtx.gap_fn, j']
    rw [ite_eq_left hj]
    have hsucc : j.val = (j.val - 1) + 1 := by omega
    conv_lhs => rw [hsucc]
    exact towerGap_eq_sub αTop (j.val - 1)
  rw [hα_diff]
  change ((d.H_fn j : ℝ) * (Real.log (d.Q_fn j : ℝ) + 1)) ^ 2 *
      ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1)) *
      ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (d.Q_fn j' : ℝ) ^ 2 *
      (d.P_fn j : ℝ) ^ (-d.gap_fn j) ≤ ρ / (2 : ℝ) ^ (j.val + 1)
  have hα0 := d.hα0
  have hρ0 := d.hρ0
  have hgap_eq : d.gap_fn j = towerGap αTop j'.val := by simp [LogLadderCtx.gap_fn, hj, j']
  have hg_pos : 0 < d.gap_fn j := (d.gap_pos_le j).1
  have hPpos : (0 : ℝ) < (d.P_fn j : ℝ) := by
    exact_mod_cast (show 0 < d.P_fn j by have := (d.P_bds j).1; omega)
  have hlogP_lo : (1 / 2 : ℝ) * d.L_fin j ≤ Real.log (d.P_fn j : ℝ) := by
    linarith [(d.P_bds j).2.1, d.L_ge100 j]
  -- Factor 1: H_j^2 ≤ P_j^{g / 2}
  have hH_sq : (d.H_fn j : ℝ) ^ 2 ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) := by
    calc
      (d.H_fn j : ℝ) ^ 2 ≤ ((d.P_fn j : ℝ) ^ (d.gap_fn j / 4)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (d.H_bounds j).2.1 2
      _ = (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hPpos.le]; congr 1; ring
  -- Factor 2: V j' * Q j'^2 ≤ Q j'^3 ≤ P_j^{g / 4}
  have hQ'_le : (d.Q_fn j' : ℝ) ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 12) := by
    have hQpos : (0 : ℝ) < (d.Q_fn j' : ℝ) := by
      exact_mod_cast (show 0 < d.Q_fn j' by have := (d.Q_bds j').1; omega)
    have h1 := d.step_U_le_L j hj
    have h2 : d.U_fin j' ≤ (d.gap_fn j / 16) * d.L_fin j := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ d.gap_fn j / 16 by positivity)
      have hcancel : (d.gap_fn j / 16) * ((16 / d.gap_fn j) * d.U_fin j') = d.U_fin j' := by
        have := hg_pos.ne'; field_simp
      linarith
    have hlogP_34 : (3 / 4 : ℝ) * d.L_fin j ≤ Real.log (d.P_fn j : ℝ) := by
      linarith [(d.P_bds j).2.1, d.L_ge100 j]
    have hlog_le : Real.log (d.Q_fn j' : ℝ) ≤ (d.gap_fn j / 12) * Real.log (d.P_fn j : ℝ) := by
      have hlogQ := (d.Q_bds j').2.2
      have h1' := mul_le_mul_of_nonneg_left hlogP_34 (show (0 : ℝ) ≤ d.gap_fn j / 12 by positivity)
      have hrew : (d.gap_fn j / 12) * ((3 / 4 : ℝ) * d.L_fin j) =
          (d.gap_fn j / 16) * d.L_fin j := by ring
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log hQpos] at hexp
    rwa [Real.rpow_def_of_pos hPpos, mul_comm]
  have hVQ'_sq : (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ) ^ 2 ≤
      (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
    have hQ'pos : (0 : ℝ) < (d.Q_fn j' : ℝ) := by
      exact_mod_cast (show 0 < d.Q_fn j' by have := (d.Q_bds j').1; omega)
    have hQ'ge1 : (1 : ℝ) ≤ (d.Q_fn j' : ℝ) := by
      exact_mod_cast (show 1 ≤ d.Q_fn j' by have := (d.Q_bds j').1; omega)
    have hP'pos : (0 : ℝ) < (d.P_fn j' : ℝ) := by
      exact_mod_cast (show 0 < d.P_fn j' by have := (d.P_bds j').1; omega)
    have hP'ge1 : (1 : ℝ) ≤ (d.P_fn j' : ℝ) := by
      exact_mod_cast (show 1 ≤ d.P_fn j' by have := (d.P_bds j').1; omega)
    have hH'_le : (d.H_fn j' : ℝ) ≤ (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 4) := by
      calc
        (d.H_fn j' : ℝ) ≤ (d.P_fn j' : ℝ) ^ (d.gap_fn j' / 4) := (d.H_bounds j').2.1
        _ ≤ (d.P_fn j' : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le hP'ge1 (by linarith [(d.gap_pos_le j').2, d.hα1])
        _ ≤ (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow hP'pos.le (by exact_mod_cast (d.PQ_lt j').le) (by norm_num)
    have hlogQ'_le : Real.log (d.Q_fn j' : ℝ) + 1 ≤ (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 2) := by
      have hlogQ'_ge100 : (100 : ℝ) ≤ Real.log (d.Q_fn j' : ℝ) := by
        linarith [(d.Q_bds j').2.1, d.U_ge_L_add2 j', d.L_ge100 j']
      have hQ'4_ge : (26 : ℝ) ≤ (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos hQ'pos]
        have hlin := Real.add_one_le_exp (25 : ℝ)
        have hmono : Real.exp (25 : ℝ) ≤ Real.exp (Real.log (d.Q_fn j' : ℝ) * ((1 : ℝ) / 4)) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have hlog_le_4 : Real.log (d.Q_fn j' : ℝ) ≤ 4 * (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 4) := by
        have h := log_le_self_of_pos (Real.rpow_pos_of_pos hQ'pos ((1 : ℝ) / 4))
        rw [Real.log_rpow hQ'pos] at h
        linarith
      have hsq : (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 2) =
          (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 4) * (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hQ'pos]; congr 1; norm_num
      nlinarith only [hQ'4_ge, hlog_le_4, hsq]
    have hlogQ'_nn : 0 ≤ Real.log (d.Q_fn j' : ℝ) + 1 := by
      have : 0 ≤ Real.log (d.Q_fn j' : ℝ) := Real.log_nonneg hQ'ge1
      linarith
    have hV'_le : (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) ≤ (d.Q_fn j' : ℝ) := by
      calc
        (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1)
          ≤ (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 4) * (d.Q_fn j' : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul hH'_le hlogQ'_le hlogQ'_nn (by positivity)
        _ = (d.Q_fn j' : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_add hQ'pos]; congr 1; norm_num
        _ ≤ (d.Q_fn j' : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hQ'ge1 (by norm_num)
        _ = (d.Q_fn j' : ℝ) := Real.rpow_one _
    calc
      (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ) ^ 2
        ≤ (d.Q_fn j' : ℝ) * (d.Q_fn j' : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hV'_le (sq_nonneg _)
      _ = (d.Q_fn j' : ℝ) ^ 3 := by ring
      _ ≤ ((d.P_fn j : ℝ) ^ (d.gap_fn j / 12)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hQ'_le 3
      _ = (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hPpos.le]; congr 1; ring
  -- Factor 3: (log Q_j + 1)^2 * (stepKMaxQ + 1) ≤ (ρ / 2^(j + 1)) * P_j^{g / 4}
  have hlogQ_kQ :
      (Real.log (d.Q_fn j : ℝ) + 1) ^ 2 * ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) ≤
        (ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
    have hQpos : 0 < Real.log (d.Q_fn j : ℝ) + 1 := by
      have : 0 ≤ Real.log (d.Q_fn j : ℝ) := Real.log_nonneg
        (by exact_mod_cast (show 1 ≤ d.Q_fn j by have := (d.Q_bds j).1; omega))
      linarith
    have hkQ_le : ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) ≤
        2 * (Real.log (d.Q_fn j : ℝ) + 1) := by
      dsimp only [ScaleLadder.stepKMaxQ, LogLadderCtx.toScaleLadder]
      have hlogP'_ge1 : (1 : ℝ) ≤ Real.log (d.P_fn j' : ℝ) := by
        linarith [(d.P_bds j').2.1, d.L_ge100 j']
      have hlogQ_nn : 0 ≤ Real.log (d.Q_fn j : ℝ) := Real.log_nonneg
        (by exact_mod_cast (show 1 ≤ d.Q_fn j by have := (d.Q_bds j).1; omega))
      have hfl : (⌊Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j' : ℝ)⌋₊ : ℝ) ≤
          Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) :=
        Nat.floor_le (div_nonneg hlogQ_nn (by linarith))
      have hdiv : Real.log (d.Q_fn j : ℝ) / Real.log (d.P_fn j' : ℝ) ≤ Real.log (d.Q_fn j : ℝ) :=
        div_le_self hlogQ_nn hlogP'_ge1
      push_cast
      linarith
    have hL_pos : 0 < d.L_fin j := by linarith [d.L_ge100 j]
    have hgapL : 10000 * C0 * ((j.val : ℝ) + 1) ^ 2 ≤ d.gap_fn j * d.L_fin j := d.gap_L_ge j
    have hlogL : Real.log (d.L_fin j) ≤ (d.gap_fn j / 100) * d.L_fin j := by
      have h1 := log_le_mul_add_log_inv hL_pos (show 0 < d.gap_fn j / 120 by positivity)
      have h2 : Real.log (1 / (d.gap_fn j / 120)) =
          Real.log 2 + Real.log (60 / αTop) + ((j'.val + 2 : ℕ) : ℝ) * Real.log 2 := by
        have heq : 1 / (d.gap_fn j / 120) = (2 * (60 / αTop)) * (2 : ℝ) ^ (j'.val + 2) := by
          rw [hgap_eq]; unfold towerGap; field_simp; ring
        rw [heq, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h3 : Real.log (60 / αTop) ≤ C0 :=
        (Real.log_le_log (by positivity) (by gcongr; norm_num)).trans hClog
      have hj'c : ((j'.val + 2 : ℕ) : ℝ) = (j.val : ℝ) + 1 := by
        have h1 : j'.val + 2 = j.val + 1 := by dsimp [j']; omega
        rw [h1]; push_cast; rfl
      have h4 : ((j'.val + 2 : ℕ) : ℝ) * Real.log 2 ≤ (j.val : ℝ) + 1 := by
        rw [hj'c]; nlinarith only [log_two_le_one]
      have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      have h1le : (1 : ℝ) ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have hle_sq : (j.val : ℝ) + 1 ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have h5 : Real.log (1 / (d.gap_fn j / 120)) ≤ 2 * C0 * ((j.val : ℝ) + 1) ^ 2 := by
        rw [h2]; nlinarith only [hC100, h3, h4, h1le, hle_sq, log_two_le_one]
      have hsc1 : (d.gap_fn j / 120) * d.L_fin j = (1 / 120 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc2 : (d.gap_fn j / 100) * d.L_fin j = (1 / 100 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc3 : 10000 * C0 * ((j.val : ℝ) + 1) ^ 2 =
          5000 * (2 * C0 * ((j.val : ℝ) + 1) ^ 2) := by ring
      have hgl_nn : 0 ≤ d.gap_fn j * d.L_fin j := by positivity
      linarith
    have hlog_U : Real.log (Real.log (d.Q_fn j : ℝ) + 1) ≤ (d.gap_fn j / 40) * d.L_fin j := by
      have hsc_100 : (d.gap_fn j / 100) * d.L_fin j = (1 / 100 : ℝ) * (d.gap_fn j * d.L_fin j) := by
        ring
      have hsc_40 : (d.gap_fn j / 40) * d.L_fin j = (1 / 40 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      by_cases hj_lt : j.val + 1 < d.J
      · have hU_le : Real.log (d.Q_fn j : ℝ) + 1 ≤ 2 * Real.exp (towerM ρ j.val) * d.L_fin j := by
          have h1 := (d.Q_bds j).2.2
          rw [(d.hLU_eq j hj_lt).2] at h1
          unfold towerU at h1
          rw [← (d.hLU_eq j hj_lt).1] at h1
          have h2 : (1 : ℝ) ≤ Real.exp (towerM ρ j.val) :=
            Real.one_le_exp (by unfold towerM; positivity)
          have h3 := d.L_ge100 j
          nlinarith only [h1, h2, h3]
        have hlog1 := Real.log_le_log hQpos hU_le
        rw [Real.log_mul (by positivity) hL_pos.ne',
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog1
        have hM_le : towerM ρ j.val ≤ 2 * C0 * ((j.val : ℝ) + 1) ^ 2 := by
          unfold towerM
          have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          have hsq : ((j.val : ℝ) + 1) * ((j.val : ℝ) + 2) ≤ 2 * ((j.val : ℝ) + 1) ^ 2 := by
            nlinarith only [hj_nn]
          have h2rho : 4 / ρ ≤ C0 := by
            have hrew : 4 / ρ = (4 / 10 : ℝ) * (10 / ρ) := by ring
            have : 0 < 10 / ρ := by positivity
            linarith
          have h1 := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 / ρ by positivity)
          have h2 := mul_le_mul_of_nonneg_right h2rho (sq_nonneg ((j.val : ℝ) + 1))
          have hrew : (2 / ρ) * (2 * ((j.val : ℝ) + 1) ^ 2) =
              (4 / ρ) * ((j.val : ℝ) + 1) ^ 2 := by ring
          have hC_ge : (2 : ℝ) ≤ C0 * ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hC100, hj_nn]
          linarith
        have h1_le : (1 : ℝ) ≤ C0 * ((j.val : ℝ) + 1) ^ 2 := by
          have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          nlinarith only [hC100, this]
        linarith [log_two_le_one]
      · have hjeq : j = ⟨d.J - 1, by have := d.hJ2; omega⟩ :=
          Fin.ext (by dsimp only; have := j.isLt; omega)
        have hU_le : Real.log (d.Q_fn j : ℝ) + 1 ≤ 2 * (d.L_fin j) ^ 2 := by
          have h1 : Real.log (d.Q_fn j : ℝ) ≤ (ε / 8) * Real.log (X : ℝ) := by
            have h := (d.Q_bds j).2.2
            have hU : d.U_fin j = min (ε / 8) (αTop / 4) * Real.log (X : ℝ) := by rw [hjeq, d.hU_last]
            have hmin : min (ε / 8) (αTop / 4) ≤ ε / 8 := min_le_left _ _
            nlinarith only [h, hU, hmin, d.hlogX_pos]
          have hlogX_pos := d.hlogX_pos
          have hlogX_le : Real.log (X : ℝ) ≤ (d.L_fin j) ^ 2 := by
            have hr := Real.rpow_le_rpow (by positivity) d.hL_last_lo
              (show (0 : ℝ) ≤ 21 / 19 by norm_num)
            rw [← Real.rpow_mul hlogX_pos.le,
              show ((19 : ℝ) / 21) * (21 / 19) = 1 by norm_num, Real.rpow_one] at hr
            rw [← hjeq] at hr
            have hLge1 : (1 : ℝ) ≤ d.L_fin j := by linarith [d.L_ge100 j]
            have h2 : (d.L_fin j) ^ ((21 : ℝ) / 19) ≤ (d.L_fin j) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hLge1 (by norm_num)
            rw [Real.rpow_two] at h2
            exact hr.trans h2
          have hL100 := d.L_ge100 j
          have hε_le : (ε / 8) * Real.log (X : ℝ) ≤ Real.log (X : ℝ) := by
            nlinarith only [d.hε0, d.hε1, hlogX_pos]
          nlinarith only [h1, hlogX_le, hL100, hε_le]
        have hlog1 := Real.log_le_log hQpos hU_le
        rw [Real.log_mul (by norm_num) (sq_pos_of_pos hL_pos).ne', Real.log_pow] at hlog1
        have h1_le : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (d.gap_fn j * d.L_fin j) := by
          have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
          have hC_ge : (100 : ℝ) ≤ C0 * ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hC100, this]
          linarith
        push_cast at hlog1
        linarith [log_two_le_one]
    have hlog_ineq :
        Real.log (2 * (Real.log (d.Q_fn j : ℝ) + 1) ^ 3) ≤
          Real.log ((ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4)) := by
      rw [Real.log_mul (by norm_num) (pow_pos hQpos 3).ne', Real.log_pow,
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hPpos _).ne',
        Real.log_div hρ0.ne' (by positivity), Real.log_pow, Real.log_rpow hPpos]
      have hneg_rho : -C0 ≤ Real.log ρ := by
        have h := hClogrho
        rw [Real.log_div (by norm_num) hρ0.ne', Real.log_one, zero_sub] at h
        linarith
      have h2j : ((j.val : ℝ) + 1) * Real.log 2 ≤ (j.val : ℝ) + 1 := by
        nlinarith only [log_two_le_one]
      have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      have h1le : (1 : ℝ) ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have hle_sq : (j.val : ℝ) + 1 ≤ ((j.val : ℝ) + 1) ^ 2 := by nlinarith only [hj_nn]
      have hpen : C0 + ((j.val : ℝ) + 1) + 1 ≤ 2 * C0 * ((j.val : ℝ) + 1) ^ 2 := by
        nlinarith only [hC100, h1le, hle_sq]
      have hlogP_hi : (d.gap_fn j / 8) * d.L_fin j ≤ (d.gap_fn j / 4) * Real.log (d.P_fn j : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlogP_lo (show (0 : ℝ) ≤ d.gap_fn j / 4 by positivity)
        have hrew : (d.gap_fn j / 4) * ((1 / 2 : ℝ) * d.L_fin j) = (d.gap_fn j / 8) * d.L_fin j := by
          ring
        linarith
      have hsc_40 : (d.gap_fn j / 40) * d.L_fin j = (1 / 40 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc_8 : (d.gap_fn j / 8) * d.L_fin j = (1 / 8 : ℝ) * (d.gap_fn j * d.L_fin j) := by ring
      have hsc_gap : 10000 * C0 * ((j.val : ℝ) + 1) ^ 2 =
          5000 * (2 * C0 * ((j.val : ℝ) + 1) ^ 2) := by ring
      push_cast
      linarith [log_two_le_one]
    have h2cube : 2 * (Real.log (d.Q_fn j : ℝ) + 1) ^ 3 ≤
        (ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := by
      have hexp := Real.exp_le_exp.mpr hlog_ineq
      rw [Real.exp_log (mul_pos (by norm_num) (pow_pos hQpos 3)),
        Real.exp_log (mul_pos (by positivity) (Real.rpow_pos_of_pos hPpos _))] at hexp
      exact hexp
    calc
      (Real.log (d.Q_fn j : ℝ) + 1) ^ 2 * ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ)
        ≤ (Real.log (d.Q_fn j : ℝ) + 1) ^ 2 * (2 * (Real.log (d.Q_fn j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hkQ_le (sq_nonneg _)
      _ = 2 * (Real.log (d.Q_fn j : ℝ) + 1) ^ 3 := by ring
      _ ≤ (ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) := h2cube
  -- Combine all three factors
  have hrpow_eq1 :
      (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) *
        (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) * (d.P_fn j : ℝ) ^ (-d.gap_fn j) = 1 := by
    rw [← Real.rpow_add hPpos, ← Real.rpow_add hPpos, ← Real.rpow_add hPpos]
    have hexp0 : d.gap_fn j / 2 + d.gap_fn j / 4 + d.gap_fn j / 4 + -d.gap_fn j = 0 := by ring
    rw [hexp0, Real.rpow_zero]
  have hrew :
      ((d.H_fn j : ℝ) * (Real.log (d.Q_fn j : ℝ) + 1)) ^ 2 *
        ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1)) *
        ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ) * (d.Q_fn j' : ℝ) ^ 2 *
        (d.P_fn j : ℝ) ^ (-d.gap_fn j) =
      (d.H_fn j : ℝ) ^ 2 *
        ((Real.log (d.Q_fn j : ℝ) + 1) ^ 2 * ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ)) *
        ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ) ^ 2) *
        (d.P_fn j : ℝ) ^ (-d.gap_fn j) := by ring
  rw [hrew]
  calc
    (d.H_fn j : ℝ) ^ 2 *
        ((Real.log (d.Q_fn j : ℝ) + 1) ^ 2 * ((d.toScaleLadder.stepKMaxQ j hj + 1 : ℕ) : ℝ)) *
        ((d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ) ^ 2) *
        (d.P_fn j : ℝ) ^ (-d.gap_fn j)
      ≤ (d.P_fn j : ℝ) ^ (d.gap_fn j / 2) *
          ((ρ / (2 : ℝ) ^ (j.val + 1)) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4)) *
          (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) *
          (d.P_fn j : ℝ) ^ (-d.gap_fn j) := by
        have hnn1 : 0 ≤ (d.H_fn j' : ℝ) * (Real.log (d.Q_fn j' : ℝ) + 1) * (d.Q_fn j' : ℝ) ^ 2 := by
          have : 0 ≤ Real.log (d.Q_fn j' : ℝ) := Real.log_nonneg
            (by exact_mod_cast (show 1 ≤ d.Q_fn j' by have := (d.Q_bds j').1; omega))
          positivity
        gcongr
    _ = (ρ / (2 : ℝ) ^ (j.val + 1)) *
          ((d.P_fn j : ℝ) ^ (d.gap_fn j / 2) * (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) *
            (d.P_fn j : ℝ) ^ (d.gap_fn j / 4) * (d.P_fn j : ℝ) ^ (-d.gap_fn j)) := by ring
    _ = ρ / (2 : ℝ) ^ (j.val + 1) := by rw [hrpow_eq1, mul_one]

open scoped Classical in
/-- Existence of a complete Matomäki–Radziwiłł prime-interval scale ladder satisfying all analytic
bounds `(L1)`–`(L4)` for sufficiently large `h` and `X ≥ X₀`. -/
theorem exists_scaleLadder {ε αTop ρ K_cut : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hα0 : 0 < αTop) (hα1 : αTop < 1 / 20)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4)
    (hK : 1 ≤ K_cut) :
    ∃ h₀ : ℕ, 100 ≤ h₀ ∧ ∀ h ≥ h₀, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∃ L : ScaleLadder X ε αTop, L.Bounds h ρ K_cut := by
  obtain ⟨C_M, hC_M, hMert⟩ := mertens_prime_recip_Ioc
  let Q0_target : ℕ := ⌊Real.exp (towerU αTop ρ C_M 0)⌋₊
  let h₀ : ℕ := max 100 ⌈K_cut * (Q0_target : ℝ)⌉₊
  refine ⟨h₀, le_max_left _ _, fun h hh ↦ ?_⟩
  have hlogX_top : Filter.Tendsto (fun X : ℕ ↦ Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogX_top :
      Filter.Tendsto (fun X : ℕ ↦ Real.log (Real.log (X : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlogX_top
  have hT_top :
      Filter.Tendsto (fun X : ℕ ↦ (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 20)).comp hlogX_top
  have hpow210_top :
      Filter.Tendsto (fun X : ℕ ↦ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 210)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 210)).comp hlogX_top
  have hpow20_top :
      Filter.Tendsto (fun X : ℕ ↦ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp hlogX_top
  have hpow79_top :
      Filter.Tendsto (fun X : ℕ ↦ (Real.log (X : ℝ)) ^ ((79 : ℝ) / 100)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 79 / 100)).comp hlogX_top
  have hXa_top :
      Filter.Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (αTop / 8)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < αTop / 8)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      16 ≤ Real.log (X : ℝ) ∧
      4 / min (ε / 8) (αTop / 4) ≤ Real.log (X : ℝ) ∧
      towerL αTop ρ C_M 1 + 1 ≤ (Real.log (X : ℝ)) ^ ((19 : ℝ) / 20) ∧
      2 ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 210) ∧
      2 / min (ε / 8) (αTop / 4) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 20) ∧
      16 / αTop ≤ (Real.log (X : ℝ)) ^ ((79 : ℝ) / 100) ∧
      40 * (|Real.log (min (ε / 8) (αTop / 4) / 2)| + 10) ≤ Real.log (Real.log (X : ℝ)) ∧
      16 / αTop + 2 ≤ (X : ℝ) ^ (αTop / 8) := by
    filter_upwards
      [hlogX_top.eventually_ge_atTop 16,
       hlogX_top.eventually_ge_atTop (4 / min (ε / 8) (αTop / 4)),
       hT_top.eventually_ge_atTop (towerL αTop ρ C_M 1 + 1),
       hpow210_top.eventually_ge_atTop 2,
       hpow20_top.eventually_ge_atTop (2 / min (ε / 8) (αTop / 4)),
       hpow79_top.eventually_ge_atTop (16 / αTop),
       hloglogX_top.eventually_ge_atTop (40 * (|Real.log (min (ε / 8) (αTop / 4) / 2)| + 10)),
       hXa_top.eventually_ge_atTop (16 / αTop + 2)]
      with X h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨X₀, fun X hX ↦ ?_⟩
  obtain ⟨hlogX16, hlogX_top, hT_gt1, hpow210, hpow20, hpow79, hloglog_big, hXa_big⟩ := hX₀ X hX
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by
    by_contra hle; push Not at hle
    have : Real.log (X : ℝ) ≤ 0 := Real.log_nonpos (Nat.cast_nonneg X) hle
    linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  obtain ⟨J, hJ2, L_fin, U_fin, hLU_eq, hL_last_lo, hL_last_hi, hU_last, hstep, hJ_loglog⟩ :=
    exists_truncated_log_ladder (ε := ε) hα0 hα1 hρ0 hC_M (by linarith) (by linarith)
  let d : LogLadderCtx X ε αTop ρ C_M :=
    { hε0, hε1, hα0, hα1, hρ0, hρ1, hC_M, hlogX16, hlogX_top, hpow210, hpow20, hpow79,
      hloglog_big, hXa_big, hlogX_pos, hX_gt1, hX_pos, J, hJ2, L_fin, U_fin, hLU_eq,
      hL_last_lo, hL_last_hi, hU_last, hstep, hJ_loglog }
  refine ⟨d.toScaleLadder, ?_⟩
  have hS_ge : ∀ j : Fin d.J,
      (2 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) ≤ d.toScaleLadder.primeSum j :=
    fun j ↦ d.primeSum_ge hMert j
  refine
    { hQ0_le := ?_
      hP0_inv := ?_
      hH0_inv := ?_
      hL1_slice := d.bounds_L1_slice
      hS_pos := fun j ↦ by
        have h1 := hS_ge j
        have h2 : (0 : ℝ) < (2 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) := by positivity
        linarith
      hS_inv_sum := ?_
      hHP_inv_sum := ?_
      hstep_Q := fun j hj ↦ d.bounds_step_Q j hj
      hstep_k := fun j hj ↦ d.bounds_step_k j hj
      hstep_bound := fun j hj ↦ d.bounds_step_bound j hj
      htop_log := d.bounds_top_log
      htop_k := d.bounds_top_k
      htop_slice := d.bounds_top_slice
      hstep_kQ := fun j hj ↦ d.bounds_step_kQ j hj
      hstep_log_kQ := fun j hj ↦ d.bounds_step_log_kQ j hj
      hstep_boundQ := fun j hj ↦ d.bounds_step_boundQ j hj
      hQ_last_le := d.bounds_Q_last_le }
  · -- hQ0_le
    let j0 : Fin d.J := ⟨0, by have := d.hJ2; omega⟩
    have hQ0_eq : d.Q_fn j0 = Q0_target := by
      dsimp [LogLadderCtx.Q_fn, Q0_target]
      rw [(d.hLU_eq j0 (by dsimp [j0]; have := d.hJ2; omega)).2]
    change (d.Q_fn j0 : ℝ) ≤ (h : ℝ) / K_cut
    rw [hQ0_eq, le_div_iff₀ (by linarith)]
    have h1 : K_cut * (Q0_target : ℝ) ≤ (⌈K_cut * (Q0_target : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈K_cut * (Q0_target : ℝ)⌉₊ : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast (le_max_right 100 _).trans hh
    linarith
  · -- hP0_inv
    let j0 : Fin d.J := ⟨0, by have := d.hJ2; omega⟩
    change 1 / (d.P_fn j0 : ℝ) ≤ ρ
    have hH := d.H_bounds j0
    have hP_ge : 1 / ρ ≤ (d.P_fn j0 : ℝ) := by
      have h1 : (0 : ℝ) < 1 / ρ := one_div_pos.mpr hρ0
      have hj0 : (j0.val : ℝ) = 0 := by simp [j0]
      rw [hj0] at hH
      have hrew : 4 / ρ * ((0 + 1 : ℝ) * (0 + 2)) = 8 * (1 / ρ) := by ring
      linarith
    have hP_pos : (0 : ℝ) < (d.P_fn j0 : ℝ) := by
      have : (0 : ℝ) < 1 / ρ := one_div_pos.mpr hρ0
      linarith
    rw [div_le_iff₀ hP_pos]
    have := mul_le_mul_of_nonneg_left hP_ge hρ0.le
    have hcancel : ρ * (1 / ρ) = 1 := by field_simp
    linarith
  · -- hH0_inv
    let j0 : Fin d.J := ⟨0, by have := d.hJ2; omega⟩
    change 1 / (d.H_fn j0 : ℝ) ≤ ρ
    have hH := d.H_bounds j0
    have hH_ge : 1 / ρ ≤ (d.H_fn j0 : ℝ) := by
      have h1 : (0 : ℝ) < 1 / ρ := one_div_pos.mpr hρ0
      have hj0 : (j0.val : ℝ) = 0 := by simp [j0]
      rw [hj0] at hH
      have hrew : 4 / ρ * ((0 + 1 : ℝ) * (0 + 2)) = 8 * (1 / ρ) := by ring
      linarith
    have hH_pos : (0 : ℝ) < (d.H_fn j0 : ℝ) := by
      have : (0 : ℝ) < 1 / ρ := one_div_pos.mpr hρ0
      linarith
    rw [div_le_iff₀ hH_pos]
    have := mul_le_mul_of_nonneg_left hH_ge hρ0.le
    have hcancel : ρ * (1 / ρ) = 1 := by field_simp
    linarith
  · -- hS_inv_sum
    have hterm : ∀ j : Fin d.J,
        1 / d.toScaleLadder.primeSum j ≤
          (ρ / 2) * (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) := by
      intro j
      have h1 := hS_ge j
      have h2 : (0 : ℝ) < (2 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) := by positivity
      calc
        1 / d.toScaleLadder.primeSum j
          ≤ 1 / ((2 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) :=
            one_div_le_one_div_of_le h2 h1
        _ = (ρ / 2) * (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) := by field_simp
    calc
      ∑ j : Fin d.J, (1 / d.toScaleLadder.primeSum j)
        ≤ ∑ j : Fin d.J, (ρ / 2) * (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (ρ / 2) * ∑ j : Fin d.J, (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) :=
          (Finset.mul_sum ..).symm
      _ ≤ (ρ / 2) * 1 := mul_le_mul_of_nonneg_left (sum_fin_inv_mul_succ_le d.J) (by positivity)
      _ ≤ ρ := by linarith
  · -- hHP_inv_sum
    have hterm : ∀ j : Fin d.J,
        1 / (d.H_fn j : ℝ) + 1 / (d.P_fn j : ℝ) ≤
          (ρ / 2) * (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) := by
      intro j
      have hH := d.H_bounds j
      have hHpos : (0 : ℝ) < (d.H_fn j : ℝ) := by
        exact_mod_cast (show 0 < d.H_fn j by have : 1 ≤ d.H_fn j := d.toScaleLadder.hH_pos j; omega)
      have hinv_P : 1 / (d.P_fn j : ℝ) ≤ 1 / (d.H_fn j : ℝ) :=
        one_div_le_one_div_of_le hHpos hH.2.2.2
      have hinv_H : 1 / (d.H_fn j : ℝ) ≤
          (ρ / 4) * (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) := by
        have hpos : (0 : ℝ) < (4 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2)) := by positivity
        calc
          1 / (d.H_fn j : ℝ)
            ≤ 1 / ((4 / ρ) * (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) :=
              one_div_le_one_div_of_le hpos hH.2.2.1
          _ = (ρ / 4) * (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) := by field_simp
      linarith
    calc
      ∑ j : Fin d.J, (1 / (d.H_fn j : ℝ) + 1 / (d.P_fn j : ℝ))
        ≤ ∑ j : Fin d.J, (ρ / 2) * (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (ρ / 2) * ∑ j : Fin d.J, (1 / (((j.val : ℝ) + 1) * ((j.val : ℝ) + 2))) :=
          (Finset.mul_sum ..).symm
      _ ≤ (ρ / 2) * 1 := mul_le_mul_of_nonneg_left (sum_fin_inv_mul_succ_le d.J) (by positivity)
      _ ≤ ρ := by linarith

end Erdos1201.Ws54
