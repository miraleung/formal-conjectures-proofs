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
# An elliptic curve over ℚ with 32 linearly independent rational points

Constructs a reduced short Weierstrass elliptic curve $E : y^2 = x^3 + A x + B$ over $\mathbb{Q}$
(obtained from ICARM curve #4239 of Elkies, Klagsbrun, and Li via the integral isomorphism
$X = 36x + 3$, $Y = 216y + 108x$) together with 32 explicit integral points on $E(\mathbb{Q})$,
proves irreducibility of $x^3 + A x + B$ over $\mathbb{Q}$ (and triviality of $E(\mathbb{Q})[2]$)
by reduction modulo 7, and certifies $\mathbb{Z}$-linear independence of the 32 points via 32
unramified $p$-adic 2-descent homomorphisms $E(\mathbb{Q}) \to \mathbb{Z}/2\mathbb{Z}$.
-/

@[expose] public section

namespace EllipticCurveRank32

open Polynomial WeierstrassCurve

/- ### Section 1: Pure-field 2-descent homomorphism -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_eq_add_of_sum_zero {a b c : ZMod 2} (h : a + b + c = 0) : c = a + b := by
  calc c = (a + b) + (a + b) + c := by rw [zmod2_add_self, zero_add]
    _ = (a + b) + (a + b + c) := by ring
    _ = a + b := by rw [h, add_zero]

section TwoDescent

variable {F : Type*} [Field F]

private lemma addPolynomial_eval_short (W : WeierstrassCurve.Affine F)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (α : F) (hα : α ^ 3 + W.a₄ * α + W.a₆ = 0) (x₁ y₁ ℓ : F) :
    (W.addPolynomial x₁ y₁ ℓ).eval α = (ℓ * (α - x₁) + y₁) ^ 2 := by
  rw [WeierstrassCurve.Affine.addPolynomial_eq, Cubic.toPoly, ha₁, ha₂, ha₃]
  simp only [eval_neg, eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_mul,
    add_zero, sub_zero]
  linear_combination -hα

private lemma derivative_addPolynomial_eval_short (W : WeierstrassCurve.Affine F)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (α x₁ y₁ ℓ : F) :
    (W.addPolynomial x₁ y₁ ℓ).derivative.eval α =
      2 * ℓ * (ℓ * (α - x₁) + y₁) - (3 * α ^ 2 + W.a₄) := by
  rw [WeierstrassCurve.Affine.addPolynomial_eq, Cubic.toPoly, ha₁, ha₂, ha₃]
  simp only [derivative_neg, derivative_add, derivative_mul, derivative_C, derivative_pow,
    derivative_X, eval_neg, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero,
    Nat.cast_ofNat, zero_mul, add_zero, sub_zero, one_mul, mul_one]
  ring

variable [DecidableEq F]

private def extChar (χ : Fˣ → ZMod 2) (x : F) : ZMod 2 :=
  if hx : x = 0 then 0 else χ (Units.mk0 x hx)

private lemma extChar_mul (χ : Fˣ → ZMod 2) (hχ : ∀ u v : Fˣ, χ (u * v) = χ u + χ v)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    extChar χ (x * y) = extChar χ x + extChar χ y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [extChar, dite_eq_right hx, dite_eq_right hy, dite_eq_right hxy]
  have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := by
    ext; rfl
  rw [hu, hχ]

private lemma extChar_sq (χ : Fˣ → ZMod 2) (hχ : ∀ u v : Fˣ, χ (u * v) = χ u + χ v)
    {x : F} (hx : x ≠ 0) : extChar χ (x ^ 2) = 0 := by
  rw [sq, extChar_mul χ hχ hx hx, zmod2_add_self]

private def twoDescentFun (W : WeierstrassCurve.Affine F) (α : F) (χ : Fˣ → ZMod 2) :
    W.Point → ZMod 2
  | 0 => 0
  | .some x _ _ => if x = α then extChar χ (3 * α ^ 2 + W.a₄) else extChar χ (x - α)

private def twoDescentHom (W : WeierstrassCurve.Affine F)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (α : F) (hα : α ^ 3 + W.a₄ * α + W.a₆ = 0) (hα' : 3 * α ^ 2 + W.a₄ ≠ 0)
    (χ : Fˣ → ZMod 2) (hχ : ∀ u v : Fˣ, χ (u * v) = χ u + χ v) : W.Point →+ ZMod 2 where
  toFun := twoDescentFun W α χ
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · simp only [← WeierstrassCurve.Affine.Point.zero_def, add_zero, twoDescentFun]
    · simp only [← WeierstrassCurve.Affine.Point.zero_def, zero_add, twoDescentFun]
    · simp only [← WeierstrassCurve.Affine.Point.zero_def, add_zero, twoDescentFun]
    · by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        simp only [twoDescentFun, hxy.1, zmod2_add_self]
      · rw [WeierstrassCurve.Affine.Point.add_some hxy]
        set ℓ := W.slope x₁ x₂ y₁ y₂
        set x₃ := W.addX x₁ x₂ ℓ
        have hpoly := congrArg (Polynomial.eval α) (W.addPolynomial_slope h₁.1 h₂.1 hxy)
        rw [addPolynomial_eval_short W ha₁ ha₂ ha₃ α hα x₁ y₁ ℓ] at hpoly
        simp only [eval_neg, eval_mul, eval_sub, eval_X, eval_C] at hpoly
        have hprod : (x₁ - α) * (x₂ - α) * (x₃ - α) = (ℓ * (α - x₁) + y₁) ^ 2 := by
          linear_combination -hpoly
        have hdpoly := congrArg (Polynomial.eval α)
          (W.derivative_addPolynomial_slope h₁.1 h₂.1 hxy)
        rw [derivative_addPolynomial_eval_short W ha₁ ha₂ ha₃ α x₁ y₁ ℓ] at hdpoly
        simp only [eval_neg, eval_add, eval_mul, eval_sub, eval_X, eval_C] at hdpoly
        have hderiv : (x₁ - α) * (x₂ - α) + (x₁ - α) * (x₃ - α) + (x₂ - α) * (x₃ - α) =
            3 * α ^ 2 + W.a₄ - 2 * ℓ * (ℓ * (α - x₁) + y₁) := by
          linear_combination hdpoly
        simp only [twoDescentFun]
        by_cases hx₁ : x₁ = α
        · have hL : ℓ * (α - x₁) + y₁ = 0 :=
            sq_eq_zero_iff.mp (by rw [← hprod, hx₁]; ring)
          have h23 : (x₂ - α) * (x₃ - α) = 3 * α ^ 2 + W.a₄ := by
            rw [hL, hx₁] at hderiv
            linear_combination hderiv
          have h23_ne : (x₂ - α) * (x₃ - α) ≠ 0 := h23.symm ▸ hα'
          have hx₂ : x₂ ≠ α := fun h => h23_ne (by rw [h]; ring)
          have hx₃ : x₃ ≠ α := fun h => h23_ne (by rw [h]; ring)
          rw [ite_eq_left hx₁, ite_eq_right hx₂, ite_eq_right hx₃]
          have hsum : extChar χ (3 * α ^ 2 + W.a₄) =
              extChar χ (x₂ - α) + extChar χ (x₃ - α) := by
            rw [← h23, extChar_mul χ hχ (sub_ne_zero.mpr hx₂) (sub_ne_zero.mpr hx₃)]
          apply zmod2_eq_add_of_sum_zero
          rw [hsum]
          have : extChar χ (x₂ - α) + extChar χ (x₃ - α) + extChar χ (x₂ - α) +
              extChar χ (x₃ - α) =
              (extChar χ (x₂ - α) + extChar χ (x₂ - α)) +
              (extChar χ (x₃ - α) + extChar χ (x₃ - α)) := by ring
          rw [this, zmod2_add_self, zmod2_add_self, add_zero]
        · by_cases hx₂ : x₂ = α
          · have hL : ℓ * (α - x₁) + y₁ = 0 :=
              sq_eq_zero_iff.mp (by rw [← hprod, hx₂]; ring)
            have h13 : (x₁ - α) * (x₃ - α) = 3 * α ^ 2 + W.a₄ := by
              rw [hL, hx₂] at hderiv
              linear_combination hderiv
            have h13_ne : (x₁ - α) * (x₃ - α) ≠ 0 := h13.symm ▸ hα'
            have hx₃ : x₃ ≠ α := fun h => h13_ne (by rw [h]; ring)
            rw [ite_eq_right hx₁, ite_eq_left hx₂, ite_eq_right hx₃]
            have hsum : extChar χ (3 * α ^ 2 + W.a₄) =
                extChar χ (x₁ - α) + extChar χ (x₃ - α) := by
              rw [← h13, extChar_mul χ hχ (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₃)]
            apply zmod2_eq_add_of_sum_zero
            rw [hsum]
            have : extChar χ (x₁ - α) + (extChar χ (x₁ - α) + extChar χ (x₃ - α)) +
                extChar χ (x₃ - α) =
                (extChar χ (x₁ - α) + extChar χ (x₁ - α)) +
                (extChar χ (x₃ - α) + extChar χ (x₃ - α)) := by ring
            rw [this, zmod2_add_self, zmod2_add_self, add_zero]
          · by_cases hx₃ : x₃ = α
            · have hL : ℓ * (α - x₁) + y₁ = 0 :=
                sq_eq_zero_iff.mp (by rw [← hprod, hx₃]; ring)
              have h12 : (x₁ - α) * (x₂ - α) = 3 * α ^ 2 + W.a₄ := by
                rw [hL, hx₃] at hderiv
                linear_combination hderiv
              rw [ite_eq_right hx₁, ite_eq_right hx₂, ite_eq_left hx₃, ← h12,
                extChar_mul χ hχ (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂)]
            · rw [ite_eq_right hx₁, ite_eq_right hx₂, ite_eq_right hx₃]
              have h1 : x₁ - α ≠ 0 := sub_ne_zero.mpr hx₁
              have h2 : x₂ - α ≠ 0 := sub_ne_zero.mpr hx₂
              have h3 : x₃ - α ≠ 0 := sub_ne_zero.mpr hx₃
              have hLne : ℓ * (α - x₁) + y₁ ≠ 0 := by
                intro hL0
                have : (x₁ - α) * (x₂ - α) * (x₃ - α) = 0 := by rw [hprod, hL0]; ring
                exact mul_ne_zero (mul_ne_zero h1 h2) h3 this
              apply zmod2_eq_add_of_sum_zero
              rw [← extChar_mul χ hχ h1 h2, ← extChar_mul χ hχ (mul_ne_zero h1 h2) h3,
                hprod, extChar_sq χ hχ hLne]

private def pointEqHom {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) :
    W₁.Point →+ W₂.Point :=
  h ▸ AddMonoidHom.id W₁.Point

private lemma pointEqHom_some {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂)
    {x y : F} (hns : W₁.Nonsingular x y) :
    pointEqHom h (.some x y hns) = .some x y (h ▸ hns) := by
  subst h
  rfl

end TwoDescent

/- ### Section 2: Unramified p-adic quadratic character and Hensel lift -/

section PadicDescent

variable (p : ℕ) [Fact p.Prime]

private lemma padicInt_toZMod_eq_zero_iff (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    PadicInt.not_isUnit_iff]

private lemma padicInt_toZMod_ne_zero_iff (x : ℤ_[p]) :
    PadicInt.toZMod x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [← PadicInt.isUnit_iff, ← not_iff_not, PadicInt.not_isUnit_iff,
    ← padicInt_toZMod_eq_zero_iff, not_not]

private noncomputable def unitPart (u : ℚ_[p]ˣ) : ℤ_[p] :=
  ⟨u.1 * (p : ℚ_[p]) ^ (-u.1.valuation), by
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation u.ne_zero, Padic.norm_p_zpow, neg_neg,
      ← zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), neg_add_cancel,
      zpow_zero]⟩

private lemma unitPart_norm (u : ℚ_[p]ˣ) : ‖unitPart p u‖ = 1 := by
  change ‖u.1 * (p : ℚ_[p]) ^ (-u.1.valuation)‖ = 1
  rw [norm_mul, Padic.norm_eq_zpow_neg_valuation u.ne_zero, Padic.norm_p_zpow, neg_neg,
    ← zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), neg_add_cancel, zpow_zero]

private lemma unitPart_mul (u v : ℚ_[p]ˣ) : unitPart p (u * v) = unitPart p u * unitPart p v := by
  apply Subtype.ext
  change (u.1 * v.1) * (p : ℚ_[p]) ^ (-(u.1 * v.1).valuation) =
    (u.1 * (p : ℚ_[p]) ^ (-u.1.valuation)) * (v.1 * (p : ℚ_[p]) ^ (-v.1.valuation))
  have hpne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [Padic.valuation_mul u.ne_zero v.ne_zero, neg_add, zpow_add₀ hpne]
  ring

private lemma unitPart_of_padicInt (x : ℤ_[p]) (hx : ‖x‖ = 1) :
    unitPart p (Units.mk0 (x : ℚ_[p]) (by
      intro h0
      have : ‖x‖ = 0 := by change ‖(x : ℚ_[p])‖ = 0; simp [h0]
      linarith)) = x := by
  apply Subtype.ext
  have hxne : (x : ℚ_[p]) ≠ 0 := by
    intro h0
    have : ‖x‖ = 0 := by change ‖(x : ℚ_[p])‖ = 0; simp [h0]
    linarith
  have hv : (x : ℚ_[p]).valuation = 0 := by
    have h1 : (p : ℝ) ^ (-(x : ℚ_[p]).valuation) = (p : ℝ) ^ (0 : ℤ) := by
      rw [← Padic.norm_eq_zpow_neg_valuation hxne, zpow_zero]
      exact hx
    have hlt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have := (zpow_right_injective₀ (by positivity : (0 : ℝ) < p) hlt.ne') h1
    omega
  change (x : ℚ_[p]) * (p : ℚ_[p]) ^ (-(x : ℚ_[p]).valuation) = (x : ℚ_[p])
  rw [hv, neg_zero, zpow_zero, mul_one]

private def zmodQuadChar (x : ZMod p) : ZMod 2 :=
  if x ^ (p / 2) = 1 then 0 else 1

private lemma zmod_neg_one_ne_one (hp2 : p ≠ 2) : (-1 : ZMod p) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod p) = 0 := by
    calc (2 : ZMod p) = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := by rw [h]
      _ = 0 := neg_add_cancel 1
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have hp : p.Prime := Fact.out
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
  · exact hp.ne_one h1
  · exact hp2 h2'

private lemma zmod_pow_half_sq (hp2 : p ≠ 2) {x : ZMod p} (hx : x ≠ 0) :
    x ^ (p / 2) = 1 ∨ x ^ (p / 2) = -1 := by
  have hp : p.Prime := Fact.out
  have hodd : 2 * (p / 2) = p - 1 := by
    rcases hp.eq_two_or_odd with rfl | hmod
    · exact absurd rfl hp2
    · omega
  have hsq : (x ^ (p / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, hodd]
    exact ZMod.pow_card_sub_one_eq_one hx
  exact sq_eq_one_iff.mp hsq

private lemma zmodQuadChar_mul (hp2 : p ≠ 2) {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) :
    zmodQuadChar p (x * y) = zmodQuadChar p x + zmodQuadChar p y := by
  have hne := zmod_neg_one_ne_one p hp2
  rcases zmod_pow_half_sq p hp2 hx with hx1 | hx1 <;>
    rcases zmod_pow_half_sq p hp2 hy with hy1 | hy1
  · simp [zmodQuadChar, mul_pow, hx1, hy1]
  · simp [zmodQuadChar, mul_pow, hx1, hy1, hne]
  · simp [zmodQuadChar, mul_pow, hx1, hy1, hne]
  · simp only [zmodQuadChar, mul_pow, hx1, hy1]
    have h11 : (-1 : ZMod p) * (-1 : ZMod p) = 1 := by
      rw [← sq]
      exact neg_one_sq
    rw [h11, ite_eq_left rfl, ite_eq_right hne]
    rfl

private noncomputable def padicQuadChar (u : ℚ_[p]ˣ) : ZMod 2 :=
  zmodQuadChar p (PadicInt.toZMod (unitPart p u))

private lemma padicQuadChar_mul (hp2 : p ≠ 2) (u v : ℚ_[p]ˣ) :
    padicQuadChar p (u * v) = padicQuadChar p u + padicQuadChar p v := by
  simp only [padicQuadChar, unitPart_mul, map_mul]
  exact zmodQuadChar_mul p hp2
    ((padicInt_toZMod_ne_zero_iff p _).mpr (unitPart_norm p u))
    ((padicInt_toZMod_ne_zero_iff p _).mpr (unitPart_norm p v))

private lemma exists_hensel_root (A B r : ℤ)
    (hroot : (r ^ 3 + A * r + B : ZMod p) = 0)
    (hderiv : (3 * r ^ 2 + A : ZMod p) ≠ 0) :
    ∃ α : ℤ_[p],
      (α : ℚ_[p]) ^ 3 + (A : ℚ_[p]) * (α : ℚ_[p]) + (B : ℚ_[p]) = 0 ∧
      3 * (α : ℚ_[p]) ^ 2 + (A : ℚ_[p]) ≠ 0 ∧
      PadicInt.toZMod α = (r : ZMod p) := by
  let F : ℤ[X] := X ^ 3 + C A * X + C B
  have hF_eval : ∀ z : ℤ_[p], F.aeval z = z ^ 3 + (A : ℤ_[p]) * z + (B : ℤ_[p]) := by
    intro z
    simp [F, map_add, map_mul, map_pow, eq_intCast]
  have hFd : F.derivative = 3 * X ^ 2 + C A := by
    simp [F, derivative_add, derivative_mul, derivative_pow, derivative_X]
  have hFd_eval : ∀ z : ℤ_[p], F.derivative.aeval z = 3 * z ^ 2 + (A : ℤ_[p]) := by
    intro z
    simp [hFd, map_add, map_mul, map_pow, map_ofNat, eq_intCast]
  have hnorm_a : ‖F.aeval (r : ℤ_[p])‖ < 1 := by
    rw [hF_eval, ← padicInt_toZMod_eq_zero_iff]
    simpa [map_add, map_mul, map_pow, map_intCast] using hroot
  have hnorm_da : ‖F.derivative.aeval (r : ℤ_[p])‖ = 1 := by
    rw [hFd_eval, ← padicInt_toZMod_ne_zero_iff]
    simpa [map_add, map_mul, map_pow, map_ofNat, map_intCast] using hderiv
  have hcond : ‖F.aeval (r : ℤ_[p])‖ < ‖F.derivative.aeval (r : ℤ_[p])‖ ^ 2 := by
    rw [hnorm_da, one_pow]
    exact hnorm_a
  obtain ⟨α, hα0, hαdist, hαdnorm, _⟩ := hensels_lemma hcond
  refine ⟨α, ?_, ?_, ?_⟩
  · have h0 : α ^ 3 + (A : ℤ_[p]) * α + (B : ℤ_[p]) = 0 := hF_eval α ▸ hα0
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) h0
    simpa using this
  · intro h0
    have h1 : ‖F.derivative.aeval α‖ = 0 := by
      rw [hFd_eval]
      have hcast : ((3 * α ^ 2 + (A : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) =
          3 * (α : ℚ_[p]) ^ 2 + (A : ℚ_[p]) := by
        change PadicInt.Coe.ringHom (3 * α ^ 2 + (A : ℤ_[p])) = _
        simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast]
        rfl
      change ‖((3 * α ^ 2 + (A : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ = 0
      rw [hcast, h0, norm_zero]
    rw [hαdnorm, hnorm_da] at h1
    norm_num at h1
  · rw [hnorm_da] at hαdist
    have hsub := (padicInt_toZMod_eq_zero_iff p (α - (r : ℤ_[p]))).mpr hαdist
    rw [map_sub, map_intCast] at hsub
    exact sub_eq_zero.mp hsub

private lemma modPTwoDescent_exists (hp2 : p ≠ 2) (W : WeierstrassCurve.Affine ℚ)
    (A B r : ℤ) (hW : W = { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := A, a₆ := B })
    (hroot : (r ^ 3 + A * r + B : ZMod p) = 0)
    (hderiv : (3 * r ^ 2 + A : ZMod p) ≠ 0) :
    ∃ φ : W.Point →+ ZMod 2,
      ∀ (X Y : ℤ) (h : W.Nonsingular (X : ℚ) (Y : ℚ)),
        ((X - r : ℤ) : ZMod p) ≠ 0 →
        φ (.some (X : ℚ) (Y : ℚ) h) = zmodQuadChar p ((X - r : ℤ) : ZMod p) := by
  let _ : DecidableEq ℚ_[p] := Classical.decEq ℚ_[p]
  obtain ⟨α, hα0, hα', hαr⟩ := exists_hensel_root p A B r hroot hderiv
  let Wp : WeierstrassCurve.Affine ℚ_[p] := W.baseChange ℚ_[p]
  have ha₁ : Wp.a₁ = 0 := by simp [Wp, hW]
  have ha₂ : Wp.a₂ = 0 := by simp [Wp, hW]
  have ha₃ : Wp.a₃ = 0 := by simp [Wp, hW]
  have ha₄ : Wp.a₄ = (A : ℚ_[p]) := by simp [Wp, hW]
  have ha₆ : Wp.a₆ = (B : ℚ_[p]) := by simp [Wp, hW]
  have hαW : (α : ℚ_[p]) ^ 3 + Wp.a₄ * (α : ℚ_[p]) + Wp.a₆ = 0 := by
    rw [ha₄, ha₆]; exact hα0
  have hα'W : 3 * (α : ℚ_[p]) ^ 2 + Wp.a₄ ≠ 0 := by
    rw [ha₄]; exact hα'
  let bc : (W.baseChange ℚ).Point →+ Wp.Point :=
    WeierstrassCurve.Affine.Point.baseChange (W' := W) ℚ ℚ_[p]
  have hWself : W = W.baseChange ℚ := (WeierstrassCurve.map_id W).symm
  let ψ : Wp.Point →+ ZMod 2 :=
    twoDescentHom Wp ha₁ ha₂ ha₃ (α : ℚ_[p]) hαW hα'W (padicQuadChar p) (padicQuadChar_mul p hp2)
  let φ : W.Point →+ ZMod 2 := ψ.comp (bc.comp (pointEqHom hWself))
  refine ⟨φ, fun X Y h hXr => ?_⟩
  change ψ (bc (pointEqHom hWself (.some (X : ℚ) (Y : ℚ) h))) =
    zmodQuadChar p ((X - r : ℤ) : ZMod p)
  rw [pointEqHom_some hWself h, WeierstrassCurve.Affine.Point.map_some]
  change (if (Algebra.ofId ℚ ℚ_[p]) (X : ℚ) = (α : ℚ_[p]) then
    extChar (padicQuadChar p) (3 * (α : ℚ_[p]) ^ 2 + Wp.a₄)
    else extChar (padicQuadChar p) ((Algebra.ofId ℚ ℚ_[p]) (X : ℚ) - (α : ℚ_[p]))) =
    zmodQuadChar p ((X - r : ℤ) : ZMod p)
  have hXmap : (Algebra.ofId ℚ ℚ_[p]) (X : ℚ) = ((X : ℤ_[p]) : ℚ_[p]) := by simp
  rw [hXmap]
  have hsub_zmod : PadicInt.toZMod ((X : ℤ_[p]) - α) = ((X - r : ℤ) : ZMod p) := by
    apply add_right_cancel (b := (r : ZMod p))
    calc PadicInt.toZMod ((X : ℤ_[p]) - α) + (r : ZMod p)
        = PadicInt.toZMod ((X : ℤ_[p]) - α) + PadicInt.toZMod α := by rw [hαr]
      _ = PadicInt.toZMod ((X : ℤ_[p]) - α + α) := (map_add _ _ _).symm
      _ = PadicInt.toZMod (X : ℤ_[p]) := by rw [sub_add_cancel]
      _ = (X : ZMod p) := map_intCast _ X
      _ = ((X - r + r : ℤ) : ZMod p) := by rw [sub_add_cancel]
      _ = ((X - r : ℤ) : ZMod p) + (r : ZMod p) := Int.cast_add (X - r) r
  have hsub_norm : ‖(X : ℤ_[p]) - α‖ = 1 :=
    (padicInt_toZMod_ne_zero_iff p _).mp (hsub_zmod.symm ▸ hXr)
  have hsub_ne : ((X : ℤ_[p]) : ℚ_[p]) - (α : ℚ_[p]) ≠ 0 := by
    intro h0
    have : ‖(X : ℤ_[p]) - α‖ = 0 := by
      change ‖(((X : ℤ_[p]) - α : ℤ_[p]) : ℚ_[p])‖ = 0
      simpa using congrArg norm h0
    linarith
  have hne_α : ((X : ℤ_[p]) : ℚ_[p]) ≠ (α : ℚ_[p]) := sub_ne_zero.mp hsub_ne
  rw [ite_eq_right hne_α, extChar, dite_eq_right hsub_ne, padicQuadChar]
  have hup : unitPart p (Units.mk0 (((X : ℤ_[p]) : ℚ_[p]) - (α : ℚ_[p])) hsub_ne) =
      (X : ℤ_[p]) - α := by
    convert unitPart_of_padicInt p ((X : ℤ_[p]) - α) hsub_norm using 2
    ext
    simp
  rw [hup, hsub_zmod]

end PadicDescent

/- ### Section 3: Curve data, reduction, discriminant, and irreducibility mod 7 -/

/-- The short Weierstrass coefficient $A$ of the rank $\ge 32$ curve (ICARM #4239). -/
def curveA : ℤ := -37096611972852999238488605234523963178103092609105165894413531630061639275

/-- The short Weierstrass coefficient $B$ of the rank $\ge 32$ curve (ICARM #4239). -/
def curveB : ℤ := 76358987054659736642898417989682546776692102018928001307426168848663338020996943087257548997707433748641083750

/-- The affine short Weierstrass model $y^2 = x^3 + A x + B$ over $\mathbb{Q}$. -/
def curveW : WeierstrassCurve.Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := curveA, a₆ := curveB }

/-- The model $(A, B)$ is minimal (reduced): no prime $p$ satisfies $p^4 \mid A$ and
$p^6 \mid B$. -/
theorem curve_reduced (p : ℕ) : p.Prime → ¬ ((p ^ 4 : ℤ) ∣ curveA ∧ (p ^ 6 : ℤ) ∣ curveB) := by
  intro hp ⟨hA, hB⟩
  have hgcd : Int.gcd curveA curveB = 81675 := by decide
  have hp4B : (p ^ 4 : ℤ) ∣ curveB := dvd_trans ⟨(p ^ 2 : ℤ), by ring⟩ hB
  have hp4_natA : p ^ 4 ∣ curveA.natAbs := Int.natCast_dvd.mp (by simpa using hA)
  have hp4_natB : p ^ 4 ∣ curveB.natAbs := Int.natCast_dvd.mp (by simpa using hp4B)
  have hp4_gcd : p ^ 4 ∣ 81675 := hgcd ▸ Nat.dvd_gcd hp4_natA hp4_natB
  have hp4_le : p ^ 4 ≤ 81675 := Nat.le_of_dvd (by decide) hp4_gcd
  have hp_le : p ≤ 16 := by
    by_contra h
    have h17 : 17 ≤ p := by omega
    have : 17 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left h17 4
    omega
  have hcheck : ∀ q : Fin 17, q.val.Prime → ¬ (q.val ^ 4 ∣ 81675) := by decide
  exact hcheck ⟨p, by omega⟩ hp hp4_gcd

/-- The discriminant $4 A^3 + 27 B^2$ is nonzero (certified modulo 7). -/
theorem curve_Δ_ne_zero : 4 * curveA ^ 3 + 27 * curveB ^ 2 ≠ 0 := by
  intro h
  have hmod : (4 * curveA ^ 3 + 27 * curveB ^ 2) % 7 = 5 := by decide
  rw [h] at hmod
  omega

/-- The cubic $X^3 + A X + B$ is irreducible over $\mathbb{Q}$ (certified modulo 7). -/
theorem curve_cubic_irreducible :
    Irreducible (X ^ 3 + C (curveA : ℚ) * X + C (curveB : ℚ)) := by
  have hno7 : ∀ y : ZMod 7, y ^ 3 + 3 ≠ 0 := by decide
  let fZ : ℤ[X] := X ^ 3 + C curveA * X + C curveB
  have hfZ_monic : fZ.Monic := by
    have hlt : (C curveA * X + C curveB).natDegree < (X ^ 3 : ℤ[X]).natDegree := by
      compute_degree!
    simpa [fZ, add_assoc] using (monic_X_pow (R := ℤ) 3).add_of_left
      (degree_lt_degree hlt)
  have hA7 : (curveA : ZMod 7) = 0 := by
    have h : curveA % ((7 : ℕ) : ℤ) = 0 := by decide
    rw [← ZMod.intCast_mod curveA 7, h, Int.cast_zero]
  have hB7 : (curveB : ZMod 7) = 3 := by
    have h : curveB % ((7 : ℕ) : ℤ) = 3 := by decide
    rw [← ZMod.intCast_mod curveB 7, h]
    rfl
  have hmap7 : fZ.map (Int.castRingHom (ZMod 7)) = X ^ 3 + C (3 : ZMod 7) := by
    simp only [fZ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Int.coe_castRingHom, hA7, hB7, map_zero, zero_mul, add_zero]
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hirr7 : Irreducible (X ^ 3 + C (3 : ZMod 7)) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have hdeg : (X ^ 3 + C (3 : ZMod 7)).natDegree = 3 := by compute_degree!
      rw [hdeg]
      decide
    · intro x hx
      have hval : x ^ 3 + 3 = 0 := by simpa [IsRoot] using hx
      exact hno7 x hval
  have hirrZ : Irreducible fZ :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 7)) fZ hfZ_monic
      (hmap7.symm ▸ hirr7)
  have hirrQ : Irreducible (fZ.map (algebraMap ℤ ℚ)) :=
    (hfZ_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirrZ
  have hmapQ : fZ.map (algebraMap ℤ ℚ) = X ^ 3 + C (curveA : ℚ) * X + C (curveB : ℚ) := by
    simp [fZ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  rwa [hmapQ] at hirrQ

/-- The curve has trivial 2-torsion over $\mathbb{Q}$. -/
theorem curve_trivial_two_torsion (Q : curveW.Point) (hQ : 2 • Q = 0) : Q = 0 := by
  cases Q with
  | zero => rfl
  | some x y h =>
    exfalso
    rw [two_nsmul] at hQ
    by_cases hy : y = curveW.negY x y
    · have hy0 : y = 0 := by
        simp only [curveW, WeierstrassCurve.Affine.negY, zero_mul, sub_zero] at hy
        linarith
      have heq := h.1
      rw [WeierstrassCurve.Affine.equation_iff] at heq
      simp only [curveW, hy0, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero] at heq
      have hroot : (X ^ 3 + C (curveA : ℚ) * X + C (curveB : ℚ)).IsRoot x := by
        simp [IsRoot, ← heq]
      have hdvd : X - C x ∣ X ^ 3 + C (curveA : ℚ) * X + C (curveB : ℚ) :=
        dvd_iff_isRoot.mpr hroot
      rcases hdvd with ⟨q, hq⟩
      rcases curve_cubic_irreducible.isUnit_or_isUnit hq with hu | hu
      · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h1 : (X - C x).natDegree = 1 := by compute_degree!
        omega
      · have hq0 : q ≠ 0 := hu.ne_zero
        have hdegq := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hdeg3 : (X ^ 3 + C (curveA : ℚ) * X + C (curveB : ℚ)).natDegree = 3 := by
          compute_degree!
        have hdeg1 : (X - C x).natDegree = 1 := by compute_degree!
        rw [hq, Polynomial.natDegree_mul (X_sub_C_ne_zero x) hq0, hdeg1, hdegq] at hdeg3
        omega
    · have hadd := WeierstrassCurve.Affine.Point.add_some (W := curveW) (h₁ := h) (h₂ := h)
        (fun hxy => hy hxy.2)
      rw [hadd] at hQ
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ hQ

/- ### Section 4: 32 integral rational points and 2-descent linear independence -/

/-- Integral $x$-coordinates of the 32 rational points on `curveW`. -/
def pointX (i : Fin 32) : ℤ :=
  match i.val with
  | 0 => -622263097714291135209933379892833605
  | 1 => 2455746536128168486328837018894343075
  | 2 => -5549377822717393480225754196740331125
  | 3 => -546232022600667017181436613439276405
  | 4 => 2301400730129659888083144580948021131
  | 5 => -6333129234603861379811561221367543925
  | 6 => -3360592825273734906303596783859437301
  | 7 => 20655148475247921258694139057891915595
  | 8 => 6480250300000731204567851252444376555
  | 9 => 5771570270876880554349983733212416395
  | 10 => 6767959237990840641331252882052020875
  | 11 => 2398212457227366368751520548198494475
  | 12 => 184264473050407273617365108886060330
  | 13 => -5192729874693662299782463793465570445
  | 14 => 4576606625462341892481126606726852555
  | 15 => 4618697628016892888072903056926383931
  | 16 => 2111571390729290589237456110905670955
  | 17 => 9528065596868348121741543819650414475
  | 18 => 1759533783681386294053250870681305419
  | 19 => -1683053601185156140174299846818973045
  | 20 => 2275644806531114474411111899424243595
  | 21 => 5398746489590382949417710465521548875
  | 22 => -6582766833477261960481808085392916405
  | 23 => 982067153040806002421293186313159595
  | 24 => 5495272624295561455301641970816484555
  | 25 => -5594832279849870607932815722472605389
  | 26 => -4914409510067381052735873532315360821
  | 27 => -805709001373712663214213204712067301
  | 28 => 2194878514321320716433406030513214475
  | 29 => 274765918366395770571037637441430411
  | 30 => 837285163810136215935333133055359755
  | 31 => -5452922540273510923043344000962160245
  | _ => 0

/-- Integral $y$-coordinates of the 32 rational points on `curveW`. -/
def pointY (i : Fin 32) : ℤ :=
  match i.val with
  | 0 => 9960014678378768625880405456993269778666431947647086000
  | 1 => 262601134819836647108208695337740555745233312910449400
  | 2 => 10551100190831044652683709726616383362822070762708268800
  | 3 => 9821372893393321747985142388956630499720896070883097600
  | 4 => 1781589263274490725307959718239164434275076580470543104
  | 5 => 7568629129283524293485682501338088761320630322402630400
  | 6 => 12769982665188721613236439793356314708367668868582141568
  | 7 => 90124000705242266912246294350876133915456796795326865600
  | 8 => 10396777385226343299018544354647762697719303335722255200
  | 9 => 7383102094765584186494418182802477533310710822187936000
  | 10 => 11631803162378187577381744557859225486101545999829580800
  | 11 => 1089295351058162688670629378481159445438119921621488000
  | 12 => 8338444447386695929576413263026581370361527353579096600
  | 13 => 11356610441124584963683677467725792054220429358371926200
  | 14 => 1562342711903548780864753304696058918525109048841092800
  | 15 => 1883801950645964625608278722720649201340633129511234096
  | 16 => 2727962081874882542034508261340794078605157724522498400
  | 17 => 24246572253201716587100246900648369070836375676397344000
  | 18 => 4066164005650406106028036100796270936844224189893604672
  | 19 => 11577004748704647613262213883416424733974408702007065600
  | 20 => 1929983477152142141706323069165248275851903361919622400
  | 21 => 5782573108296282691553250799001565973375670323667851200
  | 22 => 5942010523291067562121253343147443718479770476580862400
  | 23 => 6393338986802800636153229920390106457187722644444378400
  | 24 => 6200753995978025970111708444111027801551815118686411200
  | 25 => 10429671125860234954186527040644565969321932754817768184
  | 26 => 11831185802942957081567593023423538002579377278475136192
  | 27 => 10282267335100460071439235763325380769436831179392151568
  | 28 => 2347389931477784842959504174071788425661904627809296000
  | 29 => 8135529866614633936662316317646411145274125869595894016
  | 30 => 6773885148875647322208504791861126081600996720751696000
  | 31 => 10793736781927057595733445813547979144906079971731040000
  | _ => 0

private lemma point_on_curve (i : Fin 32) :
    pointY i ^ 2 = pointX i ^ 3 + curveA * pointX i + curveB := by
  revert i; decide

private lemma pointY_ne_zero (i : Fin 32) : pointY i ≠ 0 := by
  revert i; decide

/-- The 32 explicit integral rational points on `curveW`. -/
def curvePoints (i : Fin 32) : curveW.Point :=
  .some (pointX i : ℚ) (pointY i : ℚ) (by
    rw [WeierstrassCurve.Affine.nonsingular_iff]
    refine ⟨?_, Or.inr ?_⟩
    · rw [WeierstrassCurve.Affine.equation_iff]
      simp only [curveW, zero_mul, add_zero]
      exact_mod_cast point_on_curve i
    · simp only [curveW, zero_mul, sub_zero]
      have hy : (pointY i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (pointY_ne_zero i)
      intro h0
      apply hy
      linarith)

private def primeP (j : Fin 32) : ℕ :=
  match j.val with
  | 0 => 29
  | 1 => 61
  | 2 => 61
  | 3 => 67
  | 4 => 67
  | 5 => 71
  | 6 => 97
  | 7 => 101
  | 8 => 113
  | 9 => 127
  | 10 => 137
  | 11 => 137
  | 12 => 151
  | 13 => 151
  | 14 => 167
  | 15 => 173
  | 16 => 181
  | 17 => 181
  | 18 => 191
  | 19 => 191
  | 20 => 193
  | 21 => 197
  | 22 => 199
  | 23 => 211
  | 24 => 223
  | 25 => 239
  | 26 => 239
  | 27 => 241
  | 28 => 251
  | 29 => 263
  | 30 => 269
  | 31 => 269
  | _ => 0

private def primeR (j : Fin 32) : ℤ :=
  match j.val with
  | 0 => 25
  | 1 => 15
  | 2 => 21
  | 3 => 5
  | 4 => 54
  | 5 => 27
  | 6 => 49
  | 7 => 49
  | 8 => 37
  | 9 => 113
  | 10 => 13
  | 11 => 42
  | 12 => 47
  | 13 => 114
  | 14 => 45
  | 15 => 107
  | 16 => 17
  | 17 => 36
  | 18 => 0
  | 19 => 2
  | 20 => 10
  | 21 => 31
  | 22 => 98
  | 23 => 32
  | 24 => 184
  | 25 => 52
  | 26 => 198
  | 27 => 204
  | 28 => 246
  | 29 => 260
  | 30 => 0
  | 31 => 131
  | _ => 0

private def colVal (i : Fin 32) : ℕ :=
  match i.val with
  | 0 => 3154238229
  | 1 => 552138712
  | 2 => 501286696
  | 3 => 4083524678
  | 4 => 2705560935
  | 5 => 679021473
  | 6 => 224694191
  | 7 => 2756253434
  | 8 => 3870722210
  | 9 => 3154591860
  | 10 => 4102527990
  | 11 => 1243845010
  | 12 => 1740588944
  | 13 => 1991429849
  | 14 => 3720844397
  | 15 => 192558194
  | 16 => 1247737855
  | 17 => 3434691045
  | 18 => 924417259
  | 19 => 3488463441
  | 20 => 2844713478
  | 21 => 2822744094
  | 22 => 2634641333
  | 23 => 3771549272
  | 24 => 2236401476
  | 25 => 2514865752
  | 26 => 3821999340
  | 27 => 356018876
  | 28 => 4028458798
  | 29 => 2507218383
  | 30 => 4134965565
  | 31 => 2285950041
  | _ => 0

private def rowInv (k : Fin 32) : ℕ :=
  match k.val with
  | 0 => 313299455
  | 1 => 3982184030
  | 2 => 2530375487
  | 3 => 3680194945
  | 4 => 3556476081
  | 5 => 3025058093
  | 6 => 390672613
  | 7 => 1004359947
  | 8 => 524982300
  | 9 => 1149186447
  | 10 => 1448914507
  | 11 => 3701402409
  | 12 => 310853573
  | 13 => 725815768
  | 14 => 3968197508
  | 15 => 1217143622
  | 16 => 1180789854
  | 17 => 94261050
  | 18 => 1021125501
  | 19 => 3552385583
  | 20 => 2368673115
  | 21 => 2521531769
  | 22 => 1811715951
  | 23 => 3052806959
  | 24 => 79815490
  | 25 => 4275357633
  | 26 => 4151338511
  | 27 => 2657820675
  | 28 => 1021321697
  | 29 => 2752033796
  | 30 => 901127404
  | 31 => 4081797994
  | _ => 0

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | k + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel k a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

private lemma powModFuel_lt (k a e m : ℕ) (hm : 0 < m) : powModFuel k a e m < m := by
  cases k with
  | zero => exact Nat.mod_lt _ hm
  | succ k =>
    unfold powModFuel
    split_ifs <;> exact Nat.mod_lt _ hm

private lemma powModFuel_cast (k a e m : ℕ) (he : e < 2 ^ k) :
    (powModFuel k a e m : ZMod m) = (a : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel, ZMod.natCast_mod]
  | succ k ih =>
    unfold powModFuel
    split_ifs with he0 he2
    · subst he0
      simp [ZMod.natCast_mod]
    · have hlt : e / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hhalf := ih (e / 2) hlt
      simp only [ZMod.natCast_mod, Nat.cast_mul, hhalf]
      rw [← pow_add, ← two_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero he2)]
    · have hlt : e / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hhalf := ih (e / 2) hlt
      simp only [ZMod.natCast_mod, Nat.cast_mul, hhalf]
      rw [← pow_add, ← two_mul, ← pow_succ]
      congr 1
      omega

private def bitZ2 (m : ℕ) (i : ℕ) : ZMod 2 :=
  if m.testBit i then 1 else 0

private def parity32 (x : ℕ) : Bool :=
  let x1 := (x ^^^ (x >>> 16)) % 2 ^ 16
  let x2 := (x1 ^^^ (x1 >>> 8)) % 2 ^ 8
  let x3 := (x2 ^^^ (x2 >>> 4)) % 2 ^ 4
  let x4 := (x3 ^^^ (x3 >>> 2)) % 2 ^ 2
  ((x4 ^^^ (x4 >>> 1)) % 2) == 1

private lemma sum_bitZ2_fold (w x : ℕ) :
    (∑ i : Fin (w + w), bitZ2 x i.val) =
      ∑ i : Fin w, bitZ2 ((x ^^^ (x >>> w)) % 2 ^ w) i.val := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_castAdd, Fin.val_natAdd, bitZ2, Nat.testBit_mod_two_pow,
    Nat.testBit_xor, Nat.testBit_shiftRight, i.isLt, decide_true, Bool.true_and,
    Nat.add_comm w i.val]
  have hxor : ∀ b₁ b₂ : Bool,
      ((if b₁ = true then (1 : ZMod 2) else 0) + if b₂ = true then 1 else 0) =
        if (b₁ ^^ b₂) = true then 1 else 0 := by decide
  exact hxor _ _

private lemma parity32_eq_sum (a b : ℕ) :
    (if parity32 (a &&& b) then (1 : ZMod 2) else 0) =
      ∑ i : Fin 32, bitZ2 a i.val * bitZ2 b i.val := by
  have hand : (∑ i : Fin 32, bitZ2 a i.val * bitZ2 b i.val) =
      ∑ i : Fin 32, bitZ2 (a &&& b) i.val := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [bitZ2, Nat.testBit_and]
    have hmul : ∀ b₁ b₂ : Bool,
        ((if b₁ = true then (1 : ZMod 2) else 0) * if b₂ = true then 1 else 0) =
          if (b₁ && b₂) = true then 1 else 0 := by decide
    exact hmul _ _
  rw [hand]
  let x := a &&& b
  let x1 := (x ^^^ (x >>> 16)) % 2 ^ 16
  let x2 := (x1 ^^^ (x1 >>> 8)) % 2 ^ 8
  let x3 := (x2 ^^^ (x2 >>> 4)) % 2 ^ 4
  let x4 := (x3 ^^^ (x3 >>> 2)) % 2 ^ 2
  let x5 := (x4 ^^^ (x4 >>> 1)) % 2 ^ 1
  have hsum : (∑ i : Fin 32, bitZ2 x i.val) = ∑ i : Fin 1, bitZ2 x5 i.val :=
    calc (∑ i : Fin 32, bitZ2 x i.val)
        = ∑ i : Fin 16, bitZ2 x1 i.val := sum_bitZ2_fold 16 x
      _ = ∑ i : Fin 8, bitZ2 x2 i.val := sum_bitZ2_fold 8 x1
      _ = ∑ i : Fin 4, bitZ2 x3 i.val := sum_bitZ2_fold 4 x2
      _ = ∑ i : Fin 2, bitZ2 x4 i.val := sum_bitZ2_fold 2 x3
      _ = ∑ i : Fin 1, bitZ2 x5 i.val := sum_bitZ2_fold 1 x4
  change (if parity32 x then (1 : ZMod 2) else 0) = ∑ i : Fin 32, bitZ2 x i.val
  rw [hsum]
  simp only [Fin.sum_univ_one, Fin.val_zero, bitZ2, parity32, x5, pow_one, Nat.testBit_zero]
  have hmod : (x4 ^^^ (x4 >>> 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hmod2 : ((x4 ^^^ (x4 >>> 1)) % 2) % 2 = (x4 ^^^ (x4 >>> 1)) % 2 := Nat.mod_eq_of_lt hmod
  change (if ((x4 ^^^ (x4 >>> 1)) % 2 == 1) = true then (1 : ZMod 2) else 0) =
    if decide (((x4 ^^^ (x4 >>> 1)) % 2) % 2 = 1) = true then 1 else 0
  rw [hmod2]
  simp only [beq_iff_eq, decide_eq_true_eq]

private lemma primeP_prime (j : Fin 32) :
    (primeP j).Prime ∧ primeP j ≠ 2 ∧ primeP j / 2 < 2 ^ 10 := by
  fin_cases j <;> norm_num [primeP]

private lemma prime_root_ok (j : Fin 32) :
    (primeR j ^ 3 + curveA * primeR j + curveB) % (primeP j : ℤ) = 0 ∧
    (3 * primeR j ^ 2 + curveA) % (primeP j : ℤ) ≠ 0 := by
  revert j; decide

private lemma residue_check (j i : Fin 32) :
    let d := ((pointX i - primeR j) % (primeP j : ℤ)).toNat
    0 < d ∧ d < primeP j ∧
    (decide (powModFuel 10 d (primeP j / 2) (primeP j) ≠ 1) = (colVal i).testBit j.val) := by
  revert j i; decide

private lemma inv_check (k i : Fin 32) :
    parity32 (rowInv k &&& colVal i) = decide (k = i) := by
  revert k i; decide

private lemma exists_descent_hom (j : Fin 32) :
    ∃ φ : curveW.Point →+ ZMod 2,
      ∀ i : Fin 32, φ (curvePoints i) = bitZ2 (colVal i) j.val := by
  have ⟨hp, hp2, hpow_lt⟩ := primeP_prime j
  have : Fact (primeP j).Prime := ⟨hp⟩
  have ⟨hroot_mod, hderiv_mod⟩ := prime_root_ok j
  have hroot : ((primeR j : ZMod (primeP j)) ^ 3 + (curveA : ZMod (primeP j)) * primeR j +
      (curveB : ZMod (primeP j))) = 0 := by
    have : ((primeR j ^ 3 + curveA * primeR j + curveB : ℤ) : ZMod (primeP j)) = 0 := by
      rw [← ZMod.intCast_mod _ (primeP j), hroot_mod, Int.cast_zero]
    simpa using this
  have hderiv : (3 * (primeR j : ZMod (primeP j)) ^ 2 + (curveA : ZMod (primeP j))) ≠ 0 := by
    intro h0
    have h1 : ((3 * primeR j ^ 2 + curveA : ℤ) : ZMod (primeP j)) = 0 := by simpa using h0
    have hdvd : (primeP j : ℤ) ∣ (3 * primeR j ^ 2 + curveA) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
    exact hderiv_mod (Int.emod_eq_zero_of_dvd hdvd)
  obtain ⟨φ, hφ⟩ :=
    modPTwoDescent_exists (primeP j) hp2 curveW curveA curveB (primeR j) rfl hroot hderiv
  refine ⟨φ, fun i => ?_⟩
  obtain ⟨hd_pos, hd_lt, hpow_eq⟩ := residue_check j i
  set d := ((pointX i - primeR j) % (primeP j : ℤ)).toNat
  have hmod_nonneg : 0 ≤ (pointX i - primeR j) % (primeP j : ℤ) :=
    Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hd_cast : ((pointX i - primeR j : ℤ) : ZMod (primeP j)) = (d : ZMod (primeP j)) := by
    rw [← ZMod.intCast_mod _ (primeP j)]
    have : ((d : ℕ) : ℤ) = (pointX i - primeR j) % (primeP j : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    rw [← this, Int.cast_natCast]
  have hd_ne : ((pointX i - primeR j : ℤ) : ZMod (primeP j)) ≠ 0 := by
    rw [hd_cast]
    intro h0
    have hdvd : primeP j ∣ d := (ZMod.natCast_eq_zero_iff d (primeP j)).mp h0
    have := Nat.le_of_dvd hd_pos hdvd
    omega
  rw [curvePoints, hφ (pointX i) (pointY i) _ hd_ne, hd_cast]
  simp only [zmodQuadChar, bitZ2, ← powModFuel_cast 10 d (primeP j / 2) (primeP j) hpow_lt]
  have hlt_pow : powModFuel 10 d (primeP j / 2) (primeP j) < primeP j :=
    powModFuel_lt 10 d (primeP j / 2) (primeP j) hp.pos
  have hiff : ((powModFuel 10 d (primeP j / 2) (primeP j) : ℕ) : ZMod (primeP j)) = 1 ↔
      powModFuel 10 d (primeP j / 2) (primeP j) = 1 := by
    constructor
    · intro h1
      have hv := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt hlt_pow, ZMod.val_one] at hv
      exact hv
    · intro h1; rw [h1, Nat.cast_one]
  by_cases h1 : powModFuel 10 d (primeP j / 2) (primeP j) = 1
  · have hb : (colVal i).testBit j.val = false := by
      rw [← hpow_eq]; simp [h1]
    rw [ite_eq_left (hiff.mpr h1), hb]; rfl
  · have hb : (colVal i).testBit j.val = true := by
      rw [← hpow_eq]; simp [h1]
    rw [ite_eq_right (fun h => h1 (hiff.mp h)), hb]; rfl

/-- The 32 explicit rational points on `curveW` are $\mathbb{Z}$-linearly independent. -/
theorem curvePoints_linearIndependent : LinearIndependent ℤ curvePoints := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  suffices hzero : ∀ n : ℕ, ∀ c : Fin 32 → ℤ,
      (∑ i : Fin 32, (c i).natAbs) = n → (∑ i : Fin 32, c i • curvePoints i) = 0 →
      ∀ i, c i = 0 from hzero _ c rfl hc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hsum hrel
    by_cases hall : ∀ i : Fin 32, c i = 0
    · exact hall
    · by_cases heven : ∀ i : Fin 32, (c i : ZMod 2) = 0
      · let c' : Fin 32 → ℤ := fun i => c i / 2
        have hc_eq : ∀ i, c i = 2 * c' i := fun i => by
          have hdvd : (2 : ℤ) ∣ c i := (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) 2).mp (heven i)
          exact (Int.mul_ediv_cancel' hdvd).symm
        have h2rel : 2 • (∑ i : Fin 32, c' i • curvePoints i) = 0 := by
          rw [two_nsmul, ← Finset.sum_add_distrib]
          convert hrel using 2 with i
          rw [← two_zsmul, ← mul_smul, ← hc_eq i]
        have hrel' : (∑ i : Fin 32, c' i • curvePoints i) = 0 :=
          curve_trivial_two_torsion _ h2rel
        have hlt : (∑ i : Fin 32, (c' i).natAbs) < n := by
          rw [← hsum]
          apply Finset.sum_lt_sum
          · intro i _
            have h := hc_eq i
            have : (c i).natAbs = 2 * (c' i).natAbs := by
              rw [h, Int.natAbs_mul]; rfl
            omega
          · push Not at hall
            obtain ⟨i₀, hi₀⟩ := hall
            refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
            have h := hc_eq i₀
            have : (c i₀).natAbs = 2 * (c' i₀).natAbs := by
              rw [h, Int.natAbs_mul]; rfl
            have hpos : 0 < (c i₀).natAbs := Int.natAbs_pos.mpr hi₀
            omega
        have hc'0 := ih _ hlt c' rfl hrel'
        intro i
        rw [hc_eq i, hc'0 i, mul_zero]
      · exfalso
        push Not at heven
        obtain ⟨k, hk⟩ := heven
        have hrow : ∀ j : Fin 32,
            (∑ i : Fin 32, bitZ2 (colVal i) j.val * (c i : ZMod 2)) = 0 := by
          intro j
          obtain ⟨φ, hφ⟩ := exists_descent_hom j
          have h0 := congrArg φ hrel
          rw [map_sum, map_zero] at h0
          convert h0 using 1
          apply Finset.sum_congr rfl
          intro i _
          rw [map_zsmul, hφ i, mul_comm]
          exact (zsmul_eq_mul _ _).symm
        have hcomb : (∑ j : Fin 32, bitZ2 (rowInv k) j.val *
            (∑ i : Fin 32, bitZ2 (colVal i) j.val * (c i : ZMod 2))) = 0 := by
          simp [hrow]
        have hswap : (∑ j : Fin 32, bitZ2 (rowInv k) j.val *
            (∑ i : Fin 32, bitZ2 (colVal i) j.val * (c i : ZMod 2))) = (c k : ZMod 2) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have hinner : ∀ i : Fin 32,
              (∑ j : Fin 32, bitZ2 (rowInv k) j.val * (bitZ2 (colVal i) j.val * (c i : ZMod 2))) =
              if k = i then (c i : ZMod 2) else 0 := by
            intro i
            simp_rw [← mul_assoc, ← Finset.sum_mul, ← parity32_eq_sum (rowInv k) (colVal i),
              inv_check k i]
            by_cases hki : k = i
            · simp [hki]
            · simp [hki]
          simp [hinner]
        exact hk (hswap.symm.trans hcomb)

end EllipticCurveRank32
