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
# Mordell's theorem for short Weierstrass elliptic curves over ℚ with irreducible cubic

Proves that for any short Weierstrass elliptic curve $E : y^2 = x^3 + A x + B$ over $\mathbb{Q}$
with $A, B \in \mathbb{Z}$, $4 A^3 + 27 B^2 \neq 0$, and $X^3 + A X + B$ irreducible over
$\mathbb{Q}$, the Mordell–Weil group $E(\mathbb{Q})$ is a finitely generated abelian group
(`Module.Finite ℤ E.Point`).

The proof is completely self-contained over Mathlib:
1. Integral coordinate normalization $x = a / d^2$, $y = b / d^3$ with $\gcd(|a|, d) = 1$.
2. Weak Mordell–Weil via the 2-descent homomorphism
   $\delta : E(\mathbb{Q}) \to K^\times / (K^\times)^2$ into the cubic number field
   $K = \mathbb{Q}[X] / (X^3 + A X + B)$, explicit kernel $\ker \delta = 2 E(\mathbb{Q})$, ideal
   squarefree factorization in $\mathcal{O}_K$ supported on prime ideals dividing
   $4 A^3 + 27 B^2$, finiteness of $\mathrm{Cl}(\mathcal{O}_K)$, and Dirichlet's unit theorem.
3. Elementary naive height descent over $\mathbb{Q}$
   ($H(x, y) = \max(|x.\mathrm{num}|, x.\mathrm{den})$): Northcott finiteness, quadratic addition
   bound $H(P + Q) \le C_Q H(P)^2$, and quartic duplication lower bound $H(P)^4 \le C_2 H(2 P)$
   via explicit homogeneous degree-3 resultant identities.
-/

@[expose] public section

namespace EllipticCurveRankMordell

open Polynomial WeierstrassCurve NumberField

/- ### Section 1: Short Weierstrass curves and integral rational coordinates -/

private def shortW (A B : ℤ) : WeierstrassCurve.Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := (A : ℚ), a₆ := (B : ℚ) }

private noncomputable def cubicPoly (A B : ℤ) : ℚ[X] :=
  X ^ 3 + C (A : ℚ) * X + C (B : ℚ)

private lemma cubicPoly_monic (A B : ℤ) : (cubicPoly A B).Monic := by
  unfold cubicPoly
  have hdeg : (C (A : ℚ) * X + C (B : ℚ)).degree < (X ^ 3 : ℚ[X]).degree := by
    rw [degree_X_pow]
    calc (C (A : ℚ) * X + C (B : ℚ)).degree
        ≤ max (C (A : ℚ) * X).degree (C (B : ℚ)).degree := degree_add_le _ _
      _ < (3 : WithBot ℕ) := max_lt
          (lt_of_le_of_lt (degree_C_mul_X_le _) (by decide))
          (lt_of_le_of_lt degree_C_le (by decide))
  rw [add_assoc]
  exact (monic_X_pow 3).add_of_left hdeg

private lemma cubicPoly_natDegree (A B : ℤ) : (cubicPoly A B).natDegree = 3 := by
  unfold cubicPoly
  have hdeg : (C (A : ℚ) * X + C (B : ℚ)).natDegree < (X ^ 3 : ℚ[X]).natDegree := by
    rw [natDegree_X_pow]
    calc (C (A : ℚ) * X + C (B : ℚ)).natDegree
        ≤ max (C (A : ℚ) * X).natDegree (C (B : ℚ)).natDegree := natDegree_add_le _ _
      _ ≤ 1 := max_le (le_trans natDegree_mul_le (by simp)) (by simp)
      _ < 3 := by decide
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hdeg, natDegree_X_pow]

private lemma cubicPoly_ne_zero (A B : ℤ) : cubicPoly A B ≠ 0 :=
  (cubicPoly_monic A B).ne_zero

private lemma shortW_equation_iff (A B : ℤ) (x y : ℚ) :
    (shortW A B).Equation x y ↔ y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ) := by
  simp only [shortW, WeierstrassCurve.Affine.equation_iff]
  constructor <;> intro h <;> linarith

private lemma shortW_negY (A B : ℤ) (x y : ℚ) :
    (shortW A B).negY x y = -y := by
  simp [shortW, WeierstrassCurve.Affine.negY]

private lemma shortW_isElliptic {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (shortW A B).IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr <| by
    convert mul_ne_zero (show (-16 : ℚ) ≠ 0 by norm_num) (Int.cast_ne_zero.mpr hΔ)
    simp_rw [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, Int.cast_add, Int.cast_mul, Int.cast_pow]
    ring

private lemma cubicPoly_eval_ne_zero {A B : ℤ} (hirr : Irreducible (cubicPoly A B)) (x : ℚ) :
    x ^ 3 + (A : ℚ) * x + (B : ℚ) ≠ 0 := by
  intro hx
  have hroot : (cubicPoly A B).IsRoot x := by
    simp [Polynomial.IsRoot, cubicPoly, hx]
  have hdvd : X - C x ∣ cubicPoly A B := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hirr.dvd_iff.mp hdvd with hunit | hasso
  · have hdeg : (X - C x : ℚ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    simp at hdeg
  · obtain ⟨u, hu⟩ := hasso
    have hdeg1 : (cubicPoly A B).natDegree = (X - C x : ℚ[X]).natDegree := by
      rw [← hu, natDegree_mul (cubicPoly_ne_zero A B) u.ne_zero,
        natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
    rw [cubicPoly_natDegree, Polynomial.natDegree_X_sub_C] at hdeg1
    omega

private lemma shortW_y_ne_zero {A B : ℤ} (hirr : Irreducible (cubicPoly A B))
    {x y : ℚ} (heq : (shortW A B).Equation x y) : y ≠ 0 := by
  intro hy
  rw [shortW_equation_iff, hy] at heq
  exact cubicPoly_eval_ne_zero hirr x (by linarith)

private lemma shortW_nonsingular_of_y_ne_zero {A B : ℤ} {x y : ℚ}
    (heq : (shortW A B).Equation x y) (hy : y ≠ 0) :
    (shortW A B).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨heq, Or.inr ?_⟩
  simp only [shortW, zero_mul]
  intro h
  exact hy (by linarith)

private lemma rat_coords_square_cube {A B : ℤ} {x y : ℚ} (heq : (shortW A B).Equation x y) :
    ∃ (a b : ℤ) (d : ℕ), 0 < d ∧ Nat.Coprime a.natAbs d ∧
      x = (a : ℚ) / (d : ℚ) ^ 2 ∧ y = (b : ℚ) / (d : ℚ) ^ 3 ∧
      x.num = a ∧ x.den = d ^ 2 ∧
      b ^ 2 = a ^ 3 + A * a * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 6 := by
  rw [shortW_equation_iff] at heq
  set p : ℤ := x.num
  set q : ℕ := x.den
  set r : ℤ := y.num
  set s : ℕ := y.den
  have hq : 0 < q := x.den_pos
  have hs : 0 < s := y.den_pos
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hx : x = (p : ℚ) / (q : ℚ) := (Rat.num_div_den x).symm
  have hy : y = (r : ℚ) / (s : ℚ) := (Rat.num_div_den y).symm
  have hmain_q : ((r ^ 2 * (q : ℤ) ^ 3 : ℤ) : ℚ) =
      (((s : ℤ) ^ 2 * (p ^ 3 + A * p * (q : ℤ) ^ 2 + B * (q : ℤ) ^ 3) : ℤ) : ℚ) := by
    push_cast
    have h1 : ((r : ℚ) / s) ^ 2 = ((p : ℚ) / q) ^ 3 + (A : ℚ) * ((p : ℚ) / q) + (B : ℚ) := by
      rwa [← hx, ← hy]
    field_simp [hq0, hs0] at h1
    linarith
  have hmain : r ^ 2 * (q : ℤ) ^ 3 =
      (s : ℤ) ^ 2 * (p ^ 3 + A * p * (q : ℤ) ^ 2 + B * (q : ℤ) ^ 3) := by
    exact_mod_cast hmain_q
  set N : ℤ := p ^ 3 + A * p * (q : ℤ) ^ 2 + B * (q : ℤ) ^ 3
  have habs : r.natAbs ^ 2 * q ^ 3 = s ^ 2 * N.natAbs := by
    have h := congrArg Int.natAbs hmain
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using h
  have hcop_rs : Nat.Coprime (r.natAbs ^ 2) (s ^ 2) := (y.reduced.pow_left 2).pow_right 2
  have hs2_dvd : s ^ 2 ∣ q ^ 3 :=
    hcop_rs.symm.dvd_of_dvd_mul_left ⟨N.natAbs, habs⟩
  have hcop_Nq : Nat.Coprime N.natAbs q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hgcd_z : Int.gcd N (q : ℤ) = Int.gcd (p ^ 3) (q : ℤ) := by
      have hN : N = p ^ 3 + (A * p * (q : ℤ) + B * (q : ℤ) ^ 2) * (q : ℤ) := by
        dsimp [N]; ring
      rw [hN, Int.gcd_add_mul_right_left]
    have h1 : Int.gcd N (q : ℤ) = N.natAbs.gcd q := by
      simp [Int.gcd]
    have h2 : Int.gcd (p ^ 3) (q : ℤ) = (p.natAbs ^ 3).gcd q := by
      simp [Int.gcd, Int.natAbs_pow]
    rw [← h1, hgcd_z, h2]
    exact (x.reduced.pow_left 3).gcd_eq_one
  have hq3_dvd : q ^ 3 ∣ s ^ 2 :=
    (hcop_Nq.pow_right 3).symm.dvd_of_dvd_mul_right ⟨r.natAbs ^ 2, by rw [← habs, mul_comm]⟩
  have hqs_eq : q ^ 3 = s ^ 2 := Nat.dvd_antisymm hq3_dvd hs2_dvd
  have hq2_dvd_s2 : q ^ 2 ∣ s ^ 2 := ⟨q, by rw [← hqs_eq]; ring⟩
  have hq_dvd_s : q ∣ s := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hq2_dvd_s2
  obtain ⟨d, hd_eq⟩ := hq_dvd_s
  have hq_d2 : q = d ^ 2 := by
    have h1 : q ^ 2 * q = q ^ 2 * d ^ 2 := by
      calc q ^ 2 * q = q ^ 3 := by ring
        _ = s ^ 2 := hqs_eq
        _ = (q * d) ^ 2 := by rw [hd_eq]
        _ = q ^ 2 * d ^ 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hq.ne') h1
  have hs_d3 : s = d ^ 3 := by rw [hd_eq, hq_d2]; ring
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0] at hq_d2
    omega
  have hcop_pd : Nat.Coprime p.natAbs d := by
    have h := x.reduced
    rw [show x.den = d ^ 2 from hq_d2] at h
    exact h.coprime_dvd_right ⟨d, by ring⟩
  have hb_eq : r ^ 2 = p ^ 3 + A * p * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 6 := by
    have hmul : (d : ℤ) ^ 6 * r ^ 2 =
        (d : ℤ) ^ 6 * (p ^ 3 + A * p * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 6) := by
      have h1 := hmain
      dsimp [N] at h1
      rw [hq_d2, hs_d3] at h1
      push_cast at h1
      linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 6 (Nat.cast_ne_zero.mpr hd_pos.ne')) hmul
  refine ⟨p, r, d, hd_pos, hcop_pd, ?_, ?_, rfl, hq_d2, hb_eq⟩
  · rw [hx, hq_d2]; push_cast; rfl
  · rw [hy, hs_d3]; push_cast; rfl

/- ### Section 2: Cubic number field, 2-descent homomorphism δ, and ker δ = 2 E(ℚ) -/

private def sqSubgroup (K : Type*) [Field K] : Subgroup Kˣ :=
  (powMonoidHom (α := Kˣ) 2).range

private lemma mem_sqSubgroup {K : Type*} [Field K] {u : Kˣ} :
    u ∈ sqSubgroup K ↔ ∃ v : Kˣ, v ^ 2 = u := Iff.rfl

private lemma quotient_sq_mul_self {K : Type*} [Field K] (q : Kˣ ⧸ sqSubgroup K) :
    q * q = 1 := by
  induction q using QuotientGroup.induction_on with
  | H u =>
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact ⟨u, sq u⟩

private lemma quotient_sq_one_mul {K : Type*} [Field K] (q : Kˣ ⧸ sqSubgroup K) :
    1 * q = q := by
  induction q using QuotientGroup.induction_on with
  | H u => rw [← QuotientGroup.mk_one, ← QuotientGroup.mk_mul, one_mul]

private lemma quotient_sq_mul_one {K : Type*} [Field K] (q : Kˣ ⧸ sqSubgroup K) :
    q * 1 = q := by
  induction q using QuotientGroup.induction_on with
  | H u => rw [← QuotientGroup.mk_one, ← QuotientGroup.mk_mul, mul_one]

private lemma quotient_sq_mul_assoc {K : Type*} [Field K]
    (a b c : Kˣ ⧸ sqSubgroup K) : a * b * c = a * (b * c) := by
  induction a using QuotientGroup.induction_on with
  | H u =>
    induction b using QuotientGroup.induction_on with
    | H v =>
      induction c using QuotientGroup.induction_on with
      | H w => simp only [← QuotientGroup.mk_mul, mul_assoc]

private lemma quotient_sq_eq_of_mul_mul_eq_one {K : Type*} [Field K]
    {a b c : Kˣ ⧸ sqSubgroup K} (h : a * b * c = 1) : c = a * b := by
  have h1 : (a * b) * (a * b * c) = (a * b) * 1 := congrArg ((a * b) * ·) h
  rw [← quotient_sq_mul_assoc, quotient_sq_mul_self, quotient_sq_one_mul,
    quotient_sq_mul_one] at h1
  exact h1

section CubicDescent

variable (A B : ℤ)

private lemma adjoinRoot_root_cube_eq [Fact (Irreducible (cubicPoly A B))] :
    (AdjoinRoot.root (cubicPoly A B)) ^ 3 +
      algebraMap ℚ (AdjoinRoot (cubicPoly A B)) (A : ℚ) * AdjoinRoot.root (cubicPoly A B) +
      algebraMap ℚ (AdjoinRoot (cubicPoly A B)) (B : ℚ) = 0 := by
  have h : eval₂ (AdjoinRoot.of (cubicPoly A B)) (AdjoinRoot.root (cubicPoly A B))
      (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) = 0 := AdjoinRoot.eval₂_root (cubicPoly A B)
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C] at h
  have hmap : AdjoinRoot.of (cubicPoly A B) = algebraMap ℚ (AdjoinRoot (cubicPoly A B)) :=
    Subsingleton.elim _ _
  rwa [hmap] at h

private lemma adjoinRoot_sub_root_ne_zero [Fact (Irreducible (cubicPoly A B))] (x : ℚ) :
    algebraMap ℚ (AdjoinRoot (cubicPoly A B)) x - AdjoinRoot.root (cubicPoly A B) ≠ 0 := by
  intro h
  have hx : AdjoinRoot.root (cubicPoly A B) =
      algebraMap ℚ (AdjoinRoot (cubicPoly A B)) x := (sub_eq_zero.mp h).symm
  have hcube := adjoinRoot_root_cube_eq A B
  rw [hx] at hcube
  have h0 : algebraMap ℚ (AdjoinRoot (cubicPoly A B))
      (x ^ 3 + (A : ℚ) * x + (B : ℚ)) = 0 := by
    simpa only [map_add, map_pow, map_mul] using hcube
  have h1 : x ^ 3 + (A : ℚ) * x + (B : ℚ) = 0 :=
    (algebraMap ℚ (AdjoinRoot (cubicPoly A B))).injective (by rwa [map_zero])
  exact cubicPoly_eval_ne_zero (Fact.out : Irreducible (cubicPoly A B)) x h1

private noncomputable def deltaFun [Fact (Irreducible (cubicPoly A B))] :
    (shortW A B).Point → (AdjoinRoot (cubicPoly A B))ˣ ⧸ sqSubgroup (AdjoinRoot (cubicPoly A B))
  | 0 => 1
  | .some x _ _ =>
    QuotientGroup.mk (Units.mk0 _ (adjoinRoot_sub_root_ne_zero A B x))

private lemma deltaFun_add [Fact (Irreducible (cubicPoly A B))]
    (P Q : (shortW A B).Point) :
    deltaFun A B (P + Q) = deltaFun A B P * deltaFun A B Q := by
  set K := AdjoinRoot (cubicPoly A B)
  set θ : K := AdjoinRoot.root (cubicPoly A B)
  have hθ : θ ^ 3 + algebraMap ℚ K (A : ℚ) * θ + algebraMap ℚ K (B : ℚ) = 0 :=
    adjoinRoot_root_cube_eq A B
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
    change deltaFun A B Q = 1 * deltaFun A B Q
    exact (quotient_sq_one_mul (deltaFun A B Q)).symm
  · rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
      change deltaFun A B (.some x₁ y₁ h₁) = deltaFun A B (.some x₁ y₁ h₁) * 1
      exact (quotient_sq_mul_one (deltaFun A B (.some x₁ y₁ h₁))).symm
    · by_cases hxy : x₁ = x₂ ∧ y₁ = (shortW A B).negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        simp only [deltaFun, hxy.1, quotient_sq_mul_self]
      · rw [WeierstrassCurve.Affine.Point.add_some hxy]
        set ℓ := (shortW A B).slope x₁ x₂ y₁ y₂
        set x₃ := (shortW A B).addX x₁ x₂ ℓ
        have hpoly_q := (shortW A B).addPolynomial_slope h₁.1 h₂.1 hxy
        have hpoly_k := congrArg (Polynomial.eval₂ (algebraMap ℚ K) θ) hpoly_q
        have hlhs : Polynomial.eval₂ (algebraMap ℚ K) θ
            ((shortW A B).addPolynomial x₁ y₁ ℓ) =
            (algebraMap ℚ K ℓ * (θ - algebraMap ℚ K x₁) + algebraMap ℚ K y₁) ^ 2 := by
          rw [WeierstrassCurve.Affine.addPolynomial_eq, Cubic.toPoly]
          simp only [shortW, eval₂_neg, eval₂_add, eval₂_sub, eval₂_mul, eval₂_C, eval₂_pow,
            eval₂_X, eval₂_one, eval₂_zero, eval₂_ofNat, map_add, map_sub, map_mul, map_pow,
            map_neg, map_one, map_ofNat, map_zero, zero_mul, add_zero, sub_zero]
          linear_combination -hθ
        rw [hlhs] at hpoly_k
        simp only [eval₂_neg, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at hpoly_k
        have hprod : (algebraMap ℚ K x₁ - θ) * (algebraMap ℚ K x₂ - θ) *
            (algebraMap ℚ K x₃ - θ) =
            (algebraMap ℚ K ℓ * (θ - algebraMap ℚ K x₁) + algebraMap ℚ K y₁) ^ 2 := by
          linear_combination -hpoly_k
        have hne1 := adjoinRoot_sub_root_ne_zero A B x₁
        have hne2 := adjoinRoot_sub_root_ne_zero A B x₂
        have hne3 := adjoinRoot_sub_root_ne_zero A B x₃
        set L : K := algebraMap ℚ K ℓ * (θ - algebraMap ℚ K x₁) + algebraMap ℚ K y₁
        have hLne : L ≠ 0 := by
          intro hL
          have h0 : (algebraMap ℚ K x₁ - θ) * (algebraMap ℚ K x₂ - θ) *
              (algebraMap ℚ K x₃ - θ) = 0 := by rw [hprod, hL]; ring
          exact mul_ne_zero (mul_ne_zero hne1 hne2) hne3 h0
        have hu : Units.mk0 (algebraMap ℚ K x₁ - θ) hne1 *
            Units.mk0 (algebraMap ℚ K x₂ - θ) hne2 *
            Units.mk0 (algebraMap ℚ K x₃ - θ) hne3 = (Units.mk0 L hLne) ^ 2 := by
          ext; simpa [sq] using hprod
        have hq1 : deltaFun A B (.some x₁ y₁ h₁) * deltaFun A B (.some x₂ y₂ h₂) *
            deltaFun A B (.some x₃ ((shortW A B).addY x₁ x₂ y₁ ℓ)
              (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy)) = 1 := by
          simp only [deltaFun]
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
          exact ⟨Units.mk0 L hLne, hu.symm⟩
        exact quotient_sq_eq_of_mul_mul_eq_one hq1

private lemma ker_deltaFun [Fact (Irreducible (cubicPoly A B))]
    {P : (shortW A B).Point} (hP : deltaFun A B P = 1) :
    ∃ R : (shortW A B).Point, R + R = P := by
  set K := AdjoinRoot (cubicPoly A B)
  set θ : K := AdjoinRoot.root (cubicPoly A B)
  have hθ : θ ^ 3 + algebraMap ℚ K (A : ℚ) * θ + algebraMap ℚ K (B : ℚ) = 0 :=
    adjoinRoot_root_cube_eq A B
  rcases P with _ | ⟨x, y, hxy⟩
  · exact ⟨0, add_zero 0⟩
  · simp only [deltaFun, QuotientGroup.eq_one_iff, mem_sqSubgroup] at hP
    obtain ⟨v, hv⟩ := hP
    have hval : (v : K) ^ 2 = algebraMap ℚ K x - θ := by
      have h := congrArg Units.val hv
      simpa [Units.val_pow_eq_pow_val] using h
    set pb := AdjoinRoot.powerBasis (cubicPoly_ne_zero A B)
    have hdim : pb.dim = 3 := cubicPoly_natDegree A B
    let i0 : Fin pb.dim := ⟨0, by omega⟩
    let i1 : Fin pb.dim := ⟨1, by omega⟩
    let i2 : Fin pb.dim := ⟨2, by omega⟩
    set u : ℚ := pb.basis.repr (v : K) i0
    set s : ℚ := pb.basis.repr (v : K) i1
    set w : ℚ := pb.basis.repr (v : K) i2
    have hgen : pb.gen = θ := rfl
    have hsum : (v : K) = algebraMap ℚ K u + algebraMap ℚ K s * θ +
        algebraMap ℚ K w * θ ^ 2 := by
      have hr := (pb.basis.sum_repr (v : K)).symm
      rw [hr]
      have hfin : (Finset.univ : Finset (Fin pb.dim)) = {i0, i1, i2} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hj : j.val < 3 := hdim ▸ j.isLt
        rcases j with ⟨val, hlt⟩
        match val with
        | 0 => left; rfl
        | 1 => right; left; rfl
        | 2 => right; right; rfl
      have h0_not : i0 ∉ ({i1, i2} : Finset (Fin pb.dim)) := by simp [i0, i1, i2, Fin.ext_iff]
      have h1_not : i1 ∉ ({i2} : Finset (Fin pb.dim)) := by simp [i1, i2, Fin.ext_iff]
      rw [hfin, Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_singleton]
      simp only [pb.basis_eq_pow, hgen, i0, i1, i2, pow_zero, pow_one,
        Algebra.smul_def, mul_one, add_assoc]
      rfl
    have hv2_expand : (v : K) ^ 2 =
        algebraMap ℚ K (u ^ 2 - 2 * (B : ℚ) * s * w) +
        algebraMap ℚ K (2 * u * s - 2 * (A : ℚ) * s * w - (B : ℚ) * w ^ 2) * θ +
        algebraMap ℚ K (s ^ 2 + 2 * u * w - (A : ℚ) * w ^ 2) * θ ^ 2 := by
      rw [hsum]
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
      linear_combination (2 * algebraMap ℚ K s * algebraMap ℚ K w +
        algebraMap ℚ K w ^ 2 * θ) * hθ
    have hrepr_eq : ∀ c₀ c₁ c₂ : ℚ,
        algebraMap ℚ K c₀ + algebraMap ℚ K c₁ * θ + algebraMap ℚ K c₂ * θ ^ 2 = 0 →
        c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
      intro c₀ c₁ c₂ hc
      have hlin : c₀ • pb.basis i0 + c₁ • pb.basis i1 + c₂ • pb.basis i2 = 0 := by
        simp only [pb.basis_eq_pow, hgen, i0, i1, i2, pow_zero, pow_one,
          Algebra.smul_def, mul_one]
        have hmap : ∀ q : ℚ,
            (@algebraMap ℚ (AdjoinRoot (cubicPoly A B)) _ _ (AdjoinRoot.instAlgebra _)) q =
            algebraMap ℚ K q := fun q =>
          congrFun (congrArg DFunLike.coe (Subsingleton.elim _ _)) q
        simpa only [hmap] using hc
      have h0 := congrArg (fun z => pb.basis.repr z i0) hlin
      have h1 := congrArg (fun z => pb.basis.repr z i1) hlin
      have h2 := congrArg (fun z => pb.basis.repr z i2) hlin
      simp only [map_add, map_smul, map_zero, pb.basis.repr_self, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.single_apply, Finsupp.zero_apply, smul_eq_mul] at h0 h1 h2
      have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
      have h02 : i2 ≠ i0 := by simp [i0, i2, Fin.ext_iff]
      have h10 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have h12 : i2 ≠ i1 := by simp [i1, i2, Fin.ext_iff]
      have h20 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
      have h21 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
      simp only [ite_true, ite_eq_right h01, ite_eq_right h02, ite_eq_right h10, ite_eq_right h12,
        ite_eq_right h20, ite_eq_right h21, mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2
      exact ⟨h0, h1, h2⟩
    have hdiff : algebraMap ℚ K (u ^ 2 - 2 * (B : ℚ) * s * w - x) +
        algebraMap ℚ K (2 * u * s - 2 * (A : ℚ) * s * w - (B : ℚ) * w ^ 2 + 1) * θ +
        algebraMap ℚ K (s ^ 2 + 2 * u * w - (A : ℚ) * w ^ 2) * θ ^ 2 = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at hv2_expand ⊢
      linear_combination -hv2_expand + hval
    obtain ⟨hc0, hc1, hc2⟩ := hrepr_eq _ _ _ hdiff
    have hw : w ≠ 0 := by
      intro hw0
      rw [hw0] at hc2 hc1
      have hs0 : s = 0 := by nlinarith
      rw [hs0] at hc1
      norm_num at hc1
    set x₀ : ℚ := s / w
    set y₀ : ℚ := 1 / w
    have hy0_ne : y₀ ≠ 0 := one_div_ne_zero hw
    have heq0 : (shortW A B).Equation x₀ y₀ := by
      rw [shortW_equation_iff]
      dsimp [x₀, y₀]
      field_simp [hw]
      linear_combination w * hc1 - s * hc2
    have hns0 : (shortW A B).Nonsingular x₀ y₀ := shortW_nonsingular_of_y_ne_zero heq0 hy0_ne
    have hneg_ne : y₀ ≠ (shortW A B).negY x₀ y₀ := by
      rw [shortW_negY]
      intro h; exact hy0_ne (by linarith)
    set R : (shortW A B).Point := .some x₀ y₀ hns0
    have hRR : R + R = .some _ _ (WeierstrassCurve.Affine.nonsingular_add hns0 hns0
        (fun h => hneg_ne h.2)) :=
      WeierstrassCurve.Affine.Point.add_self_of_Y_ne hneg_ne
    have hx_eq : (shortW A B).addX x₀ x₀ ((shortW A B).slope x₀ x₀ y₀ y₀) = x := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hneg_ne]
      simp only [shortW, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
        zero_mul, add_zero, sub_zero]
      dsimp [x₀, y₀]
      field_simp [hw]
      linear_combination 4 * w ^ 2 * hc0 - 8 * s * w * hc1 +
        (9 * s ^ 2 - (A : ℚ) * w ^ 2 - 2 * u * w) * hc2
    set y₂ := (shortW A B).addY x₀ x₀ y₀ ((shortW A B).slope x₀ x₀ y₀ y₀)
    have hns2 := WeierstrassCurve.Affine.nonsingular_add hns0 hns0 (fun h => hneg_ne h.2)
    have hy_cases : y₂ = y ∨ y₂ = -y := by
      have h1 := (shortW_equation_iff A B _ _).mp hns2.1
      have h2 := (shortW_equation_iff A B _ _).mp hxy.1
      rw [hx_eq] at h1
      have hsq : (y₂ - y) * (y₂ + y) = 0 := by nlinarith
      rcases mul_eq_zero.mp hsq with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rcases hy_cases with h | h
    · refine ⟨R, ?_⟩
      rw [hRR]
      congr 1
    · refine ⟨-R, ?_⟩
      have hneg : (-R) + (-R) = -(R + R) := by rw [neg_add]
      rw [hneg, hRR, WeierstrassCurve.Affine.Point.neg_some]
      congr 1
      rw [shortW_negY]
      change -y₂ = y
      rw [h, neg_neg]

/- ### Section 3: Finiteness of im δ via 𝓞 K, ClassGroup (𝓞 K), and Dirichlet's unit theorem -/

private lemma multiset_split_odd_even {α : Type*} [DecidableEq α] (s : Multiset α) :
    s = (s.toFinset.filter (fun p => Odd (s.count p))).val +
      2 • (s.toFinset.sum (fun p => Multiset.replicate (s.count p / 2) p)) := by
  ext p
  rw [Multiset.count_add, Multiset.count_nsmul]
  have h1 : Multiset.count p (s.toFinset.filter (fun q => Odd (s.count q))).val =
      if p ∈ s.toFinset ∧ Odd (s.count p) then 1 else 0 := by
    by_cases hp : p ∈ s.toFinset.filter (fun q => Odd (s.count q))
    · have hnd := (s.toFinset.filter (fun q => Odd (s.count q))).nodup
      rw [Multiset.count_eq_one_of_mem hnd hp]
      rw [Finset.mem_filter] at hp
      simp [hp]
    · rw [Multiset.count_eq_zero_of_notMem hp]
      rw [Finset.mem_filter] at hp
      rw [ite_eq_right hp]
  have hcount_sum : ∀ (t : Finset α) (g : α → Multiset α),
      Multiset.count p (t.sum g) = t.sum (fun q => Multiset.count p (g q)) := by
    intro t g
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]
  have h2 : Multiset.count p (s.toFinset.sum (fun q => Multiset.replicate (s.count q / 2) q)) =
      s.count p / 2 := by
    rw [hcount_sum]
    simp only [Multiset.count_replicate]
    rw [Finset.sum_ite_eq']
    split_ifs with hp
    · rfl
    · have h0 : s.count p = 0 := Multiset.count_eq_zero.mpr (by simpa using hp)
      simp [h0]
  rw [h1, h2]
  by_cases hmem : p ∈ s.toFinset
  · simp only [hmem, true_and]
    rcases Nat.even_or_odd (s.count p) with hev | hodd
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hev)]
      obtain ⟨k, hk⟩ := hev
      omega
    · rw [ite_eq_left hodd]
      obtain ⟨k, hk⟩ := hodd
      omega
  · have h0 : s.count p = 0 := Multiset.count_eq_zero.mpr (by simpa using hmem)
    simp [hmem, h0]

private lemma finite_unit_image_mod_sq (K : Type*) [Field K] [NumberField K] :
    (Set.range (fun u : (𝓞 K)ˣ =>
      (QuotientGroup.mk (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u) :
        Kˣ ⧸ sqSubgroup K))).Finite := by
  let f : NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → Bool) →
      Kˣ ⧸ sqSubgroup K :=
    fun ⟨ζ, b⟩ =>
      QuotientGroup.mk (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)
        (ζ.1 * ∏ i, if b i then NumberField.Units.fundSystem K i else 1))
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨⟨ζ, e⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  dsimp only at hu
  let b : Fin (NumberField.Units.rank K) → Bool := fun i => decide (e i % 2 = 1)
  refine ⟨⟨ζ, b⟩, ?_⟩
  dsimp [f]
  let g : (𝓞 K)ˣ := ∏ i, (NumberField.Units.fundSystem K i) ^ (e i / 2)
  have hu_split : u = (ζ.1 * ∏ i, if b i then NumberField.Units.fundSystem K i else 1) * g ^ 2 := by
    rw [hu, mul_assoc]
    congr 1
    rw [sq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hdiv : 2 * (e i / 2) + e i % 2 = e i := by omega
    have hmod : e i % 2 = 0 ∨ e i % 2 = 1 := Int.emod_two_eq_zero_or_one (e i)
    rcases hmod with h0 | h1
    · have hbi : b i = false := by simp [b, h0]
      rw [ite_eq_right (by simp [hbi]), one_mul, ← zpow_add]
      congr 1; omega
    · have hbi : b i = true := by simp [b, h1]
      rw [ite_eq_left (by simp [hbi]), ← zpow_add, ← zpow_one_add]
      congr 1; omega
  rw [hu_split]
  simp only [map_mul, map_pow, QuotientGroup.mk_mul]
  have hsq : QuotientGroup.mk ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) g) ^ 2) =
      (1 : Kˣ ⧸ sqSubgroup K) := by
    rw [QuotientGroup.eq_one_iff]
    exact ⟨Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) g, rfl⟩
  rw [hsq, quotient_sq_mul_one]

private lemma finite_range_deltaFun {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    [Fact (Irreducible (cubicPoly A B))] :
    (Set.range (deltaFun A B)).Finite := by
  let K := AdjoinRoot (cubicPoly A B)
  have hfin_dim : FiniteDimensional ℚ K :=
    (AdjoinRoot.powerBasis (cubicPoly_ne_zero A B)).finite
  let : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := hfin_dim }
  let θ : K := AdjoinRoot.root (cubicPoly A B)
  have hθ_int : IsIntegral ℤ θ := by
    refine ⟨Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B, ?_, ?_⟩
    · have hdeg : (Polynomial.C A * Polynomial.X + Polynomial.C B : ℤ[X]).degree <
          (Polynomial.X ^ 3 : ℤ[X]).degree := by
        rw [degree_X_pow]
        calc (Polynomial.C A * Polynomial.X + Polynomial.C B : ℤ[X]).degree
            ≤ max (Polynomial.C A * Polynomial.X).degree (Polynomial.C B).degree :=
              degree_add_le _ _
          _ < (3 : WithBot ℕ) := max_lt
              (lt_of_le_of_lt (degree_C_mul_X_le _) (by decide))
              (lt_of_le_of_lt degree_C_le (by decide))
      rw [add_assoc]
      exact (monic_X_pow 3).add_of_left hdeg
    · simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
      have h := adjoinRoot_root_cube_eq A B
      simpa only [eq_intCast, map_intCast] using h
  let θO : 𝓞 K := ⟨θ, hθ_int⟩
  have hθO_cube : θO ^ 3 + (A : 𝓞 K) * θO + (B : 𝓞 K) = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    simp only [map_add, map_mul, map_pow, map_intCast, map_zero]
    change θ ^ 3 + (A : K) * θ + (B : K) = 0
    have h := adjoinRoot_root_cube_eq A B
    simpa only [map_intCast] using h
  let D_int : ℤ := 4 * A ^ 3 + 27 * B ^ 2
  let DO : 𝓞 K := (D_int : 𝓞 K)
  have hDO_ne : DO ≠ 0 := Int.cast_ne_zero.mpr hΔ
  let ID : Ideal (𝓞 K) := Ideal.span {DO}
  have hID_ne : ID ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hDO_ne
  let badPrimes : Finset (Ideal (𝓞 K)) :=
    (UniqueFactorizationMonoid.normalizedFactors ID).toFinset
  have hpoint_decomp : ∀ P : (shortW A B).Point,
      ∃ (γ : 𝓞 K) (hγ : γ ≠ 0) (S : Finset (Ideal (𝓞 K))) (_hS : S ⊆ badPrimes)
        (𝔟 : Ideal (𝓞 K)) (_h𝔟 : 𝔟 ≠ ⊥),
        deltaFun A B P = QuotientGroup.mk (Units.mk0 (algebraMap (𝓞 K) K γ)
          (map_ne_zero_of_mem_nonZeroDivisors _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)
            (mem_nonZeroDivisors_of_ne_zero hγ))) ∧
        Ideal.span {γ} = (∏ 𝔭 ∈ S, 𝔭) * 𝔟 ^ 2 := by
    intro P
    rcases P with _ | ⟨x, y, hxy⟩
    · refine ⟨1, one_ne_zero, ∅, Finset.empty_subset _, ⊤, top_ne_bot, ?_, ?_⟩
      · simp only [deltaFun, map_one]
        have h1 : Units.mk0 (1 : K) one_ne_zero = 1 := by ext; rfl
        rw [h1, QuotientGroup.mk_one]
      · simp [Ideal.span_singleton_one, sq]
    · obtain ⟨a, b, d, hd_pos, hcop, hx_eq, hy_eq, _, _, hb_eq⟩ :=
        rat_coords_square_cube hxy.1
      have hy_ne : y ≠ 0 := shortW_y_ne_zero (Fact.out : Irreducible (cubicPoly A B)) hxy.1
      have hb_ne : b ≠ 0 := by
        intro hb0
        rw [hb0, Int.cast_zero, zero_div] at hy_eq
        exact hy_ne hy_eq
      let γ : 𝓞 K := (a : 𝓞 K) - (d : 𝓞 K) ^ 2 * θO
      let β : 𝓞 K := (a : 𝓞 K) ^ 2 + (a : 𝓞 K) * (d : 𝓞 K) ^ 2 * θO +
        (d : 𝓞 K) ^ 4 * θO ^ 2 + (A : 𝓞 K) * (d : 𝓞 K) ^ 4
      have hγ_coe : algebraMap (𝓞 K) K γ =
          (algebraMap ℚ K (d : ℚ)) ^ 2 * (algebraMap ℚ K x - θ) := by
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have hx_mul : (d : ℚ) ^ 2 * x = (a : ℚ) := by
          rw [hx_eq]; field_simp [hd0]
        change (a : K) - (d : K) ^ 2 * θ = _
        have h1 : algebraMap ℚ K ((d : ℚ) ^ 2 * x) = algebraMap ℚ K (a : ℚ) := by
          rw [hx_mul]
        simp only [map_mul, map_pow, map_natCast, map_intCast] at h1 ⊢
        linear_combination -h1
      have hd_K_ne : (algebraMap ℚ K (d : ℚ)) ≠ 0 :=
        (map_ne_zero (algebraMap ℚ K)).mpr (Nat.cast_ne_zero.mpr hd_pos.ne')
      have hγ_K_ne : algebraMap (𝓞 K) K γ ≠ 0 := by
        rw [hγ_coe]
        exact mul_ne_zero (pow_ne_zero 2 hd_K_ne) (adjoinRoot_sub_root_ne_zero A B x)
      have hγ_ne : γ ≠ 0 := fun h => hγ_K_ne (by rw [h, map_zero])
      have hγβ : γ * β = (b : 𝓞 K) ^ 2 := by
        have hb_O : (b : 𝓞 K) ^ 2 = (a : 𝓞 K) ^ 3 + (A : 𝓞 K) * (a : 𝓞 K) * (d : 𝓞 K) ^ 4 +
            (B : 𝓞 K) * (d : 𝓞 K) ^ 6 := by
          exact_mod_cast hb_eq
        rw [hb_O]
        dsimp [γ, β]
        linear_combination -(d : 𝓞 K) ^ 6 * hθO_cube
      have hβ_ne : β ≠ 0 := by
        intro hβ0
        rw [hβ0, mul_zero] at hγβ
        have : (b : 𝓞 K) = 0 := eq_zero_of_pow_eq_zero hγβ.symm
        exact hb_ne (Int.cast_eq_zero.mp this)
      have hcomb : β - ((a : 𝓞 K) + 2 * (d : 𝓞 K) ^ 2 * θO) * γ =
          (d : 𝓞 K) ^ 4 * (3 * θO ^ 2 + (A : 𝓞 K)) := by
        dsimp [γ, β]; ring
      have hres : (3 * θO ^ 2 + (A : 𝓞 K)) *
          (6 * (A : 𝓞 K) * θO ^ 2 - 9 * (B : 𝓞 K) * θO + 4 * (A : 𝓞 K) ^ 2) = DO := by
        dsimp [DO, D_int]
        push_cast
        linear_combination (18 * (A : 𝓞 K) * θO - 27 * (B : 𝓞 K)) * hθO_cube
      have hcommon_prime : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → γ ∈ 𝔭 → β ∈ 𝔭 → DO ∈ 𝔭 := by
        intro 𝔭 hprime hγp hβp
        have h1 : (d : 𝓞 K) ^ 4 * (3 * θO ^ 2 + (A : 𝓞 K)) ∈ 𝔭 := by
          rw [← hcomb]
          exact 𝔭.sub_mem hβp (𝔭.mul_mem_left _ hγp)
        rcases hprime.mem_or_mem h1 with hd4 | h3
        · exfalso
          have hd_mem : (d : 𝓞 K) ∈ 𝔭 := hprime.mem_of_pow_mem 4 hd4
          have ha_mem : (a : 𝓞 K) ∈ 𝔭 := by
            have : (a : 𝓞 K) = γ + (d : 𝓞 K) ^ 2 * θO := by dsimp [γ]; ring
            rw [this]
            exact 𝔭.add_mem hγp (𝔭.mul_mem_right _ (by rw [sq]; exact 𝔭.mul_mem_left _ hd_mem))
          have hbez := Int.gcd_eq_gcd_ab a (d : ℤ)
          have hgcd1 : (Int.gcd a (d : ℤ) : ℤ) = 1 := by
            have : Int.gcd a (d : ℤ) = Nat.gcd a.natAbs d := by simp [Int.gcd]
            rw [this, hcop.gcd_eq_one]; rfl
          rw [hgcd1] at hbez
          have h1_mem : (1 : 𝓞 K) ∈ 𝔭 := by
            have hcast : (1 : 𝓞 K) = (a : 𝓞 K) * (Int.gcdA a (d : ℤ) : 𝓞 K) +
                (d : 𝓞 K) * (Int.gcdB a (d : ℤ) : 𝓞 K) := by
              exact_mod_cast hbez
            rw [hcast]
            exact 𝔭.add_mem (𝔭.mul_mem_right _ ha_mem) (𝔭.mul_mem_right _ hd_mem)
          exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 h1_mem isUnit_one)
        · rw [← hres]
          exact 𝔭.mul_mem_right _ h3
      let Iγ : Ideal (𝓞 K) := Ideal.span {γ}
      let Iβ : Ideal (𝓞 K) := Ideal.span {β}
      let Ib : Ideal (𝓞 K) := Ideal.span {(b : 𝓞 K)}
      have hIγ_ne : Iγ ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hγ_ne
      have hIβ_ne : Iβ ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hβ_ne
      have hIb_ne : Ib ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]; exact Int.cast_ne_zero.mpr hb_ne
      have hI_prod : Iγ * Iβ = Ib ^ 2 := by
        dsimp [Iγ, Iβ, Ib]
        rw [sq, Ideal.span_singleton_mul_span_singleton,
          Ideal.span_singleton_mul_span_singleton, ← sq, hγβ]
      set sγ := UniqueFactorizationMonoid.normalizedFactors Iγ
      let S : Finset (Ideal (𝓞 K)) := sγ.toFinset.filter (fun 𝔭 => Odd (sγ.count 𝔭))
      let 𝔟 : Ideal (𝓞 K) := (sγ.toFinset.sum (fun 𝔭 => Multiset.replicate (sγ.count 𝔭 / 2) 𝔭)).prod
      have hS_sub : S ⊆ badPrimes := by
        intro 𝔭 h𝔭
        rw [Finset.mem_filter] at h𝔭
        have hmem_sγ : 𝔭 ∈ sγ := Multiset.mem_toFinset.mp h𝔭.1
        have hprime_ufm : Prime 𝔭 := UniqueFactorizationMonoid.prime_of_normalized_factor 𝔭 hmem_sγ
        have h𝔭_ne : 𝔭 ≠ ⊥ := hprime_ufm.ne_zero
        have h𝔭_prime : 𝔭.IsPrime := Ideal.isPrime_of_prime hprime_ufm
        have hγ_mem : γ ∈ 𝔭 := by
          have hdvd : 𝔭 ∣ Iγ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem_sγ
          exact Ideal.span_le.mp (Ideal.dvd_iff_le.mp hdvd) (Set.mem_singleton _)
        have hβ_mem : β ∈ 𝔭 := by
          have hfac_eq : UniqueFactorizationMonoid.normalizedFactors (Iγ * Iβ) =
              UniqueFactorizationMonoid.normalizedFactors (Ib ^ 2) := by rw [hI_prod]
          rw [UniqueFactorizationMonoid.normalizedFactors_mul hIγ_ne hIβ_ne,
            UniqueFactorizationMonoid.normalizedFactors_pow] at hfac_eq
          have hcnt := congrArg (Multiset.count 𝔭) hfac_eq
          rw [Multiset.count_add, Multiset.count_nsmul] at hcnt
          change sγ.count 𝔭 + (UniqueFactorizationMonoid.normalizedFactors Iβ).count 𝔭 = _ at hcnt
          have hcnt_β_pos : 0 < (UniqueFactorizationMonoid.normalizedFactors Iβ).count 𝔭 := by
            obtain ⟨k, hk⟩ := h𝔭.2
            omega
          have hmem_sβ : 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors Iβ :=
            Multiset.count_pos.mp hcnt_β_pos
          have hdvd : 𝔭 ∣ Iβ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem_sβ
          exact Ideal.span_le.mp (Ideal.dvd_iff_le.mp hdvd) (Set.mem_singleton _)
        have hDO_mem : DO ∈ 𝔭 := hcommon_prime 𝔭 h𝔭_prime hγ_mem hβ_mem
        have hdvd_ID : 𝔭 ∣ ID :=
          Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hDO_mem))
        have hnorm : normalize 𝔭 = 𝔭 :=
          UniqueFactorizationMonoid.normalize_normalized_factor 𝔭 hmem_sγ
        have hmem_ID : 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors ID := by
          rw [← hnorm]
          exact (UniqueFactorizationMonoid.mem_normalizedFactors_iff hID_ne).mpr
            ⟨by rw [hnorm]; exact hprime_ufm, by rw [hnorm]; exact hdvd_ID⟩
        exact Multiset.mem_toFinset.mpr hmem_ID
      have hIγ_eq : Iγ = (∏ 𝔭 ∈ S, 𝔭) * 𝔟 ^ 2 := by
        have hprod_self : sγ.prod = Iγ := Ideal.prod_normalizedFactors_eq_self hIγ_ne
        rw [← hprod_self]
        nth_rw 1 [multiset_split_odd_even sγ]
        rw [Multiset.prod_add, Multiset.prod_nsmul]
        simp only [S, 𝔟, Finset.prod_eq_multiset_prod, Multiset.map_id']
      have h𝔟_ne : 𝔟 ≠ ⊥ := by
        intro h0
        rw [h0, sq, Ideal.mul_bot, Ideal.mul_bot] at hIγ_eq
        exact hIγ_ne hIγ_eq
      have hdelta_eq : deltaFun A B (.some x y hxy) =
          QuotientGroup.mk (Units.mk0 (algebraMap (𝓞 K) K γ)
            (map_ne_zero_of_mem_nonZeroDivisors _
              (FaithfulSMul.algebraMap_injective (𝓞 K) K)
              (mem_nonZeroDivisors_of_ne_zero hγ_ne))) := by
        simp only [deltaFun]
        have hu : Units.mk0 (algebraMap (𝓞 K) K γ) hγ_K_ne =
            (Units.mk0 (algebraMap ℚ K (d : ℚ)) hd_K_ne) ^ 2 *
              Units.mk0 (algebraMap ℚ K x - θ) (adjoinRoot_sub_root_ne_zero A B x) := by
          ext
          simpa [Units.val_pow_eq_pow_val] using hγ_coe
        rw [hu, QuotientGroup.mk_mul]
        have hsq : QuotientGroup.mk ((Units.mk0 (algebraMap ℚ K (d : ℚ)) hd_K_ne) ^ 2) =
            (1 : Kˣ ⧸ sqSubgroup K) := by
          rw [QuotientGroup.eq_one_iff]
          exact ⟨Units.mk0 (algebraMap ℚ K (d : ℚ)) hd_K_ne, rfl⟩
        rw [hsq, quotient_sq_one_mul]
      exact ⟨γ, hγ_ne, S, hS_sub, 𝔟, h𝔟_ne, hdelta_eq, hIγ_eq⟩
  -- Assemble finiteness from finite badPrimes.powerset × ClassGroup (𝓞 K) × unit image
  let unitImg : Set (Kˣ ⧸ sqSubgroup K) :=
    Set.range (fun u : (𝓞 K)ˣ =>
      QuotientGroup.mk (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u))
  have hunit_fin : unitImg.Finite := finite_unit_image_mod_sq K
  let Index := {S : Finset (Ideal (𝓞 K)) // S ⊆ badPrimes} × ClassGroup (𝓞 K)
  have : Finite Index := by
    have : Finite {S : Finset (Ideal (𝓞 K)) // S ⊆ badPrimes} := by
      refine Finite.of_injective (fun s : {S : Finset (Ideal (𝓞 K)) // S ⊆ badPrimes} =>
        (⟨s.1, Finset.mem_powerset.mpr s.2⟩ : badPrimes.powerset)) ?_
      intro a b h
      dsimp only at h
      exact Subtype.ext (congrArg (Subtype.val : badPrimes.powerset → Finset (Ideal (𝓞 K))) h)
    exact inferInstance
  let fiber : Index → Set (Kˣ ⧸ sqSubgroup K) := fun idx =>
    {q | ∃ (γ : 𝓞 K) (hγ : γ ≠ 0) (𝔟 : Ideal (𝓞 K)) (h𝔟 : 𝔟 ≠ ⊥),
      q = QuotientGroup.mk (Units.mk0 (algebraMap (𝓞 K) K γ)
        (map_ne_zero_of_mem_nonZeroDivisors _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)
          (mem_nonZeroDivisors_of_ne_zero hγ))) ∧
      Ideal.span {γ} = (∏ 𝔭 ∈ idx.1.1, 𝔭) * 𝔟 ^ 2 ∧
      ClassGroup.mk0 ⟨𝔟, mem_nonZeroDivisors_of_ne_zero h𝔟⟩ = idx.2}
  have hsub : Set.range (deltaFun A B) ⊆ ⋃ idx : Index, fiber idx := by
    rintro q ⟨P, rfl⟩
    obtain ⟨γ, hγ, S, hS, 𝔟, h𝔟, hq, hspan⟩ := hpoint_decomp P
    exact Set.mem_iUnion.mpr ⟨(⟨S, hS⟩, ClassGroup.mk0 ⟨𝔟, mem_nonZeroDivisors_of_ne_zero h𝔟⟩),
      γ, hγ, 𝔟, h𝔟, hq, hspan, rfl⟩
  refine (Set.finite_iUnion fun idx => ?_).subset hsub
  by_cases hne : (fiber idx).Nonempty
  · obtain ⟨q₀, γ₀, hγ₀, 𝔟₀, h𝔟₀, hq₀, hspan₀, hcl₀⟩ := hne
    refine (hunit_fin.image (fun t => q₀ * t)).subset ?_
    rintro q ⟨γ, hγ, 𝔟, h𝔟, hq, hspan, hcl⟩
    have hcl_eq : ClassGroup.mk0 ⟨𝔟, mem_nonZeroDivisors_of_ne_zero h𝔟⟩ =
        ClassGroup.mk0 ⟨𝔟₀, mem_nonZeroDivisors_of_ne_zero h𝔟₀⟩ := hcl.trans hcl₀.symm
    obtain ⟨s₁, s₂, hs₁, hs₂, hs_eq⟩ := ClassGroup.mk0_eq_mk0_iff.mp hcl_eq
    have hsq_eq : Ideal.span {s₁ ^ 2 * γ} = Ideal.span {s₂ ^ 2 * γ₀} := by
      have h1 : Ideal.span {s₁ ^ 2} * Ideal.span {γ} = Ideal.span {s₂ ^ 2} * Ideal.span {γ₀} := by
        rw [hspan, hspan₀]
        calc Ideal.span {s₁ ^ 2} * ((∏ 𝔭 ∈ idx.1.1, 𝔭) * 𝔟 ^ 2)
            = (∏ 𝔭 ∈ idx.1.1, 𝔭) * (Ideal.span {s₁} * 𝔟) ^ 2 := by
                rw [mul_pow, sq (Ideal.span {s₁}), Ideal.span_singleton_mul_span_singleton, ← sq]
                ring
          _ = (∏ 𝔭 ∈ idx.1.1, 𝔭) * (Ideal.span {s₂} * 𝔟₀) ^ 2 := by rw [hs_eq]
          _ = Ideal.span {s₂ ^ 2} * ((∏ 𝔭 ∈ idx.1.1, 𝔭) * 𝔟₀ ^ 2) := by
                rw [mul_pow, sq (Ideal.span {s₂}), Ideal.span_singleton_mul_span_singleton, ← sq]
                ring
      rwa [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton] at h1
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hsq_eq
    refine ⟨QuotientGroup.mk (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u), ⟨u, rfl⟩, ?_⟩
    dsimp only
    rw [hq, hq₀, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have hs₁K : algebraMap (𝓞 K) K s₁ ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)
        (mem_nonZeroDivisors_of_ne_zero hs₁)
    have hs₂K : algebraMap (𝓞 K) K s₂ ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)
        (mem_nonZeroDivisors_of_ne_zero hs₂)
    have hγ₀K : algebraMap (𝓞 K) K γ₀ ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)
        (mem_nonZeroDivisors_of_ne_zero hγ₀)
    have hγK : algebraMap (𝓞 K) K γ ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)
        (mem_nonZeroDivisors_of_ne_zero hγ)
    have hu_K : algebraMap (𝓞 K) K s₁ ^ 2 * algebraMap (𝓞 K) K γ *
        algebraMap (𝓞 K) K (u : 𝓞 K) =
        algebraMap (𝓞 K) K s₂ ^ 2 * algebraMap (𝓞 K) K γ₀ := by
      have h := congrArg (algebraMap (𝓞 K) K) hu
      simpa only [map_mul, map_pow] using h
    have huK_ne : algebraMap (𝓞 K) K (u : 𝓞 K) ≠ 0 :=
      (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u).ne_zero
    refine ⟨Units.mk0 (algebraMap (𝓞 K) K s₂ /
        (algebraMap (𝓞 K) K s₁ * algebraMap (𝓞 K) K (u : 𝓞 K)))
        (div_ne_zero hs₂K (mul_ne_zero hs₁K huK_ne)), ?_⟩
    ext
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0, Units.coe_map, MonoidHom.coe_ofClass]
    have h1 : (algebraMap (𝓞 K) K s₂ /
        (algebraMap (𝓞 K) K s₁ * algebraMap (𝓞 K) K (u : 𝓞 K))) ^ 2 *
        (algebraMap (𝓞 K) K γ₀ * algebraMap (𝓞 K) K (u : 𝓞 K)) =
        algebraMap (𝓞 K) K γ := by
      rw [div_pow, mul_pow, div_mul_eq_mul_div,
        div_eq_iff (mul_ne_zero (pow_ne_zero 2 hs₁K) (pow_ne_zero 2 huK_ne))]
      linear_combination -algebraMap (𝓞 K) K (u : 𝓞 K) * hu_K
    rw [← h1, mul_comm ((algebraMap (𝓞 K) K s₂ / _) ^ 2),
      inv_mul_cancel_left₀ (mul_ne_zero hγ₀K huK_ne)]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

private lemma weak_mordell_weil {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hirr : Irreducible (cubicPoly A B)) :
    ∃ reps : Finset (shortW A B).Point,
      ∀ P : (shortW A B).Point, ∃ Q ∈ reps, ∃ R : (shortW A B).Point, P = Q + (R + R) := by
  have : Fact (Irreducible (cubicPoly A B)) := ⟨hirr⟩
  have hfin := finite_range_deltaFun (A := A) (B := B) hΔ
  have hchoose : ∀ q : Set.range (deltaFun A B), ∃ P : (shortW A B).Point, deltaFun A B P = q.1 :=
    fun q => q.2
  choose rep hrep using hchoose
  have : Fintype (Set.range (deltaFun A B)) := hfin.fintype
  refine ⟨Finset.univ.image rep, fun P => ?_⟩
  let q : Set.range (deltaFun A B) := ⟨deltaFun A B P, P, rfl⟩
  refine ⟨rep q, Finset.mem_image_of_mem rep (Finset.mem_univ q), ?_⟩
  have hdelta_sub : deltaFun A B (P - rep q) = 1 := by
    have hadd := deltaFun_add A B (P - rep q) (rep q)
    rw [sub_add_cancel, hrep q] at hadd
    have h1 : deltaFun A B P * deltaFun A B P = deltaFun A B (P - rep q) *
        (deltaFun A B P * deltaFun A B P) := by
      calc deltaFun A B P * deltaFun A B P
          = (deltaFun A B (P - rep q) * deltaFun A B P) * deltaFun A B P := by
              rw [← hadd]
        _ = deltaFun A B (P - rep q) * (deltaFun A B P * deltaFun A B P) := by
              rw [quotient_sq_mul_assoc]
    rw [quotient_sq_mul_self, quotient_sq_mul_one] at h1
    exact h1.symm
  obtain ⟨R, hR⟩ := ker_deltaFun A B hdelta_sub
  exact ⟨R, by rw [hR, add_sub_cancel]⟩

end CubicDescent

/- ### Section 4: Elementary naive height descent over ℚ -/

private def ptHeight {A B : ℤ} : (shortW A B).Point → ℕ
  | 0 => 1
  | .some x _ _ => max x.num.natAbs x.den

private lemma ptHeight_pos {A B : ℤ} (P : (shortW A B).Point) : 0 < ptHeight P := by
  rcases P with _ | ⟨x, _, _⟩
  · exact Nat.zero_lt_one
  · exact lt_of_lt_of_le x.den_pos (le_max_right _ _)

private lemma ptHeight_neg {A B : ℤ} (P : (shortW A B).Point) : ptHeight (-P) = ptHeight P := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [ptHeight, ← WeierstrassCurve.Affine.Point.zero_def]
  · rw [WeierstrassCurve.Affine.Point.neg_some]; rfl

private lemma rat_height_div_le (m : ℤ) (n : ℕ) (hn : 0 < n) :
    max ((m : ℚ) / (n : ℚ)).num.natAbs ((m : ℚ) / (n : ℚ)).den ≤ max m.natAbs n := by
  set q : ℚ := (m : ℚ) / (n : ℚ)
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hq : q * (n : ℚ) = (m : ℚ) := div_mul_cancel₀ _ hn0
  have hnum_den : (q.num : ℚ) / (q.den : ℚ) * (n : ℚ) = (m : ℚ) := by
    rwa [Rat.num_div_den]
  have hqden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hz_q : ((q.num * (n : ℤ) : ℤ) : ℚ) = ((m * (q.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    field_simp [hqden0] at hnum_den
    linarith
  have hz : q.num * (n : ℤ) = m * (q.den : ℤ) := by exact_mod_cast hz_q
  have habs : q.num.natAbs * n = m.natAbs * q.den := by
    have h := congrArg Int.natAbs hz
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hdvd_den : q.den ∣ n :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨m.natAbs, by rw [habs, mul_comm]⟩
  have hden_le : q.den ≤ n := Nat.le_of_dvd hn hdvd_den
  have hnum_le : q.num.natAbs ≤ m.natAbs := by
    by_cases hm : m.natAbs = 0
    · have hm0 : m = 0 := Int.natAbs_eq_zero.mp hm
      have hq0 : q = 0 := by simp [q, hm0]
      simp [hq0]
    · have hdvd_num : q.num.natAbs ∣ m.natAbs :=
        q.reduced.dvd_of_dvd_mul_right ⟨n, habs.symm⟩
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd_num
  exact max_le (le_trans hnum_le (le_max_left _ _)) (le_trans hden_le (le_max_right _ _))

private lemma finite_ptHeight_le (A B : ℤ) (bound : ℕ) :
    {P : (shortW A B).Point | ptHeight P ≤ bound}.Finite := by
  let S : Set (Option (ℤ × ℕ × Bool)) :=
    {none} ∪ Set.image Option.some
      ((Set.Icc (-(bound : ℤ)) (bound : ℤ)) ×ˢ ((Set.Icc 0 bound) ×ˢ (Set.univ : Set Bool)))
  have hS_fin : S.Finite :=
    (Set.finite_singleton none).union
      (((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod Set.finite_univ)).image _)
  let encode : (shortW A B).Point → Option (ℤ × ℕ × Bool)
    | 0 => none
    | .some x y _ => some (x.num, x.den, decide (0 ≤ y))
  have hinj : Set.InjOn encode {P : (shortW A B).Point | ptHeight P ≤ bound} := by
    intro P _ Q _ hPQ
    rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · rfl
    · simp [encode] at hPQ
    · simp [encode] at hPQ
    · simp only [encode, Option.some.injEq, Prod.mk.injEq] at hPQ
      obtain ⟨hnum, hden, hsign⟩ := hPQ
      have hx : x₁ = x₂ := by
        rw [← Rat.num_div_den x₁, ← Rat.num_div_den x₂, hnum, hden]
      have hy_sq : y₁ ^ 2 = y₂ ^ 2 := by
        have e1 := (shortW_equation_iff A B x₁ y₁).mp h₁.1
        have e2 := (shortW_equation_iff A B x₂ y₂).mp h₂.1
        rw [hx] at e1; linarith
      have hy_eq : y₁ = y₂ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with h | h
        · exact h
        · by_cases hs : 0 ≤ y₁
          · have hs2 : 0 ≤ y₂ := by
              have : decide (0 ≤ y₂) = true := by rw [← hsign]; exact decide_eq_true hs
              exact of_decide_eq_true this
            linarith
          · have hs2 : ¬ 0 ≤ y₂ := by
              have : decide (0 ≤ y₂) = false := by rw [← hsign]; exact decide_eq_false hs
              exact of_decide_eq_false this
            linarith
      congr 1
  refine Set.Finite.of_finite_image (hS_fin.subset ?_) hinj
  rintro _ ⟨P, hP, rfl⟩
  rcases P with _ | ⟨x, y, h⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨(x.num, x.den, decide (0 ≤ y)), ?_, rfl⟩
    have hnum_le : x.num.natAbs ≤ bound := le_trans (le_max_left _ _) hP
    have hden_le : x.den ≤ bound := le_trans (le_max_right _ _) hP
    refine ⟨⟨?_, ?_⟩, ⟨Nat.zero_le _, hden_le⟩, trivial⟩
    · rcases Int.natAbs_eq x.num with h1 | h1 <;> omega
    · rcases Int.natAbs_eq x.num with h1 | h1 <;> omega

private lemma exists_height_add_bound {A B : ℤ} (Q : (shortW A B).Point) :
    ∃ C : ℕ, 0 < C ∧ ∀ P : (shortW A B).Point, ptHeight (P + Q) ≤ C * ptHeight P ^ 2 := by
  rcases Q with _ | ⟨x₀, y₀, h₀⟩
  · refine ⟨1, Nat.zero_lt_one, fun P => ?_⟩
    rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero, one_mul]
    exact Nat.le_self_pow (by decide : 2 ≠ 0) _
  · obtain ⟨a₀, b₀, d₀, hd₀_pos, _, hx₀_eq, hy₀_eq, _, _, _⟩ := rat_coords_square_cube h₀.1
    set K0 : ℕ := max (ptHeight (.some x₀ y₀ h₀)) (ptHeight (.some x₀ y₀ h₀ + .some x₀ y₀ h₀))
    set M : ℕ := (a₀.natAbs + A.natAbs * d₀ ^ 2) * (d₀ ^ 2 + a₀.natAbs) +
      2 * B.natAbs * d₀ ^ 4 + 2 * b₀.natAbs * d₀ * (1 + A.natAbs + B.natAbs) +
      (d₀ ^ 2 + a₀.natAbs) ^ 2 + K0 + 1
    refine ⟨M, by omega, fun P => ?_⟩
    rcases P with _ | ⟨x, y, hxy⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
      have h1 : ptHeight (.some x₀ y₀ h₀) ≤ K0 := le_max_left _ _
      have h2 : K0 ≤ M := by dsimp [M]; omega
      simp only [ptHeight, one_pow, mul_one]
      exact le_trans h1 h2
    · by_cases hx_eq : x = x₀
      · by_cases hy_eq : y = (shortW A B).negY x₀ y₀
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx_eq hy_eq]
          simp only [ptHeight]
          have hpos := ptHeight_pos (.some x y hxy)
          have hM : 1 ≤ M := by dsimp [M]; omega
          exact le_trans hM (Nat.le_mul_of_pos_right M (pow_pos hpos 2))
        · have hy_same : y = y₀ := by
            have e1 := (shortW_equation_iff A B x y).mp hxy.1
            have e2 := (shortW_equation_iff A B x₀ y₀).mp h₀.1
            rw [hx_eq] at e1
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : y ^ 2 = y₀ ^ 2) with h | h
            · exact h
            · exfalso; apply hy_eq; rw [shortW_negY]; exact h
          have hP_eq : (.some x y hxy : (shortW A B).Point) = .some x₀ y₀ h₀ := by
            congr 1
          rw [hP_eq]
          have hle : ptHeight (.some x₀ y₀ h₀ + .some x₀ y₀ h₀) ≤ K0 := le_max_right _ _
          have hK0M : K0 ≤ M := by dsimp [M]; omega
          have hpos := ptHeight_pos (.some x₀ y₀ h₀)
          exact le_trans (le_trans hle hK0M) (Nat.le_mul_of_pos_right M (pow_pos hpos 2))
      · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx_eq]
        obtain ⟨a, b, d, hd_pos, _, hx_rat, hy_rat, hnum, hden, hb_eq⟩ :=
          rat_coords_square_cube hxy.1
        set H : ℕ := ptHeight (.some x y hxy)
        have ha_le : a.natAbs ≤ H := by
          dsimp [H, ptHeight]; rw [hnum]; exact le_max_left _ _
        have hd2_le : d ^ 2 ≤ H := by
          dsimp [H, ptHeight]; rw [hden]; exact le_max_right _ _
        have hH_pos : 0 < H := ptHeight_pos _
        have hb_bound : b.natAbs * d ≤ (1 + A.natAbs + B.natAbs) * H ^ 2 := by
          have hb2 : b.natAbs ^ 2 ≤ (1 + A.natAbs + B.natAbs) * H ^ 3 := by
            have h1 : b.natAbs ^ 2 = (a ^ 3 + A * a * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 6).natAbs := by
              rw [← hb_eq, Int.natAbs_pow]
            rw [h1]
            calc (a ^ 3 + A * a * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 6).natAbs
                ≤ (a ^ 3 + A * a * (d : ℤ) ^ 4).natAbs + (B * (d : ℤ) ^ 6).natAbs :=
                  Int.natAbs_add_le _ _
              _ ≤ (a ^ 3).natAbs + (A * a * (d : ℤ) ^ 4).natAbs + (B * (d : ℤ) ^ 6).natAbs :=
                  Nat.add_le_add_right (Int.natAbs_add_le _ _) _
              _ = a.natAbs ^ 3 + A.natAbs * a.natAbs * (d ^ 2) ^ 2 + B.natAbs * (d ^ 2) ^ 3 := by
                  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; ring
              _ ≤ H ^ 3 + A.natAbs * H * H ^ 2 + B.natAbs * H ^ 3 := by
                  gcongr
              _ = (1 + A.natAbs + B.natAbs) * H ^ 3 := by ring
          have hsq : (b.natAbs * d) ^ 2 ≤ ((1 + A.natAbs + B.natAbs) * H ^ 2) ^ 2 := by
            calc (b.natAbs * d) ^ 2 = b.natAbs ^ 2 * d ^ 2 := by ring
              _ ≤ ((1 + A.natAbs + B.natAbs) * H ^ 3) * H := Nat.mul_le_mul hb2 hd2_le
              _ = (1 + A.natAbs + B.natAbs) * H ^ 4 := by ring
              _ ≤ (1 + A.natAbs + B.natAbs) ^ 2 * H ^ 4 := by
                  have h1 : 1 ≤ 1 + A.natAbs + B.natAbs := by omega
                  exact Nat.mul_le_mul_right (H ^ 4) (by nlinarith)
              _ = ((1 + A.natAbs + B.natAbs) * H ^ 2) ^ 2 := by ring
          exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
        -- Exact integer numerator & denominator for addX
        let numZ : ℤ := (a * a₀ + A * (d : ℤ) ^ 2 * (d₀ : ℤ) ^ 2) *
            (a * (d₀ : ℤ) ^ 2 + a₀ * (d : ℤ) ^ 2) +
            2 * B * (d : ℤ) ^ 4 * (d₀ : ℤ) ^ 4 - 2 * b * b₀ * (d : ℤ) * (d₀ : ℤ)
        let denZ : ℤ := (a * (d₀ : ℤ) ^ 2 - a₀ * (d : ℤ) ^ 2) ^ 2
        have hdenZ_pos : 0 < denZ := by
          apply sq_pos_of_ne_zero
          intro h0
          apply hx_eq
          rw [hx_rat, hx₀_eq]
          have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          have hd₀0 : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_pos.ne'
          field_simp [hd0, hd₀0]
          have h0q : (a : ℚ) * (d₀ : ℚ) ^ 2 = (a₀ : ℚ) * (d : ℚ) ^ 2 := by
            exact_mod_cast sub_eq_zero.mp h0
          linarith
        have hx_add_eq : (shortW A B).addX x x₀ ((shortW A B).slope x x₀ y y₀) =
            (numZ : ℚ) / ((denZ.natAbs : ℕ) : ℚ) := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx_eq]
          simp only [shortW, WeierstrassCurve.Affine.addX, zero_mul, add_zero, sub_zero]
          have hden_cast : ((denZ.natAbs : ℕ) : ℚ) = (denZ : ℚ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg hdenZ_pos.le]
          rw [hden_cast]
          have hxx0 : x - x₀ ≠ 0 := sub_ne_zero.mpr hx_eq
          have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          have hd₀0 : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_pos.ne'
          have hden_q_ne : (denZ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenZ_pos.ne'
          have e1 := (shortW_equation_iff A B x y).mp hxy.1
          have e2 := (shortW_equation_iff A B x₀ y₀).mp h₀.1
          have hstep1 : ((y - y₀) / (x - x₀)) ^ 2 - x - x₀ =
              ((x * x₀ + (A : ℚ)) * (x + x₀) + 2 * (B : ℚ) - 2 * y * y₀) / (x - x₀) ^ 2 := by
            field_simp [hxx0]
            linear_combination e1 + e2
          rw [hstep1, hx_rat, hx₀_eq, hy_rat, hy₀_eq]
          dsimp [numZ, denZ]
          push_cast
          field_simp [hd0, hd₀0, hden_q_ne]
        have hpt_le : max ((shortW A B).addX x x₀ ((shortW A B).slope x x₀ y y₀)).num.natAbs
            ((shortW A B).addX x x₀ ((shortW A B).slope x x₀ y y₀)).den ≤
            max numZ.natAbs denZ.natAbs := by
          rw [hx_add_eq]
          exact rat_height_div_le numZ denZ.natAbs (Int.natAbs_pos.mpr hdenZ_pos.ne')
        have hden_bound : denZ.natAbs ≤ (d₀ ^ 2 + a₀.natAbs) ^ 2 * H ^ 2 := by
          dsimp [denZ]
          rw [Int.natAbs_pow]
          have h1 : (a * (d₀ : ℤ) ^ 2 - a₀ * (d : ℤ) ^ 2).natAbs ≤ (d₀ ^ 2 + a₀.natAbs) * H := by
            calc (a * (d₀ : ℤ) ^ 2 - a₀ * (d : ℤ) ^ 2).natAbs
                ≤ (a * (d₀ : ℤ) ^ 2).natAbs + (a₀ * (d : ℤ) ^ 2).natAbs :=
                  Int.natAbs_sub_le _ _
              _ = a.natAbs * d₀ ^ 2 + a₀.natAbs * d ^ 2 := by
                  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              _ ≤ H * d₀ ^ 2 + a₀.natAbs * H := by gcongr
              _ = (d₀ ^ 2 + a₀.natAbs) * H := by ring
          calc (a * (d₀ : ℤ) ^ 2 - a₀ * (d : ℤ) ^ 2).natAbs ^ 2
              ≤ ((d₀ ^ 2 + a₀.natAbs) * H) ^ 2 := Nat.pow_le_pow_left h1 2
            _ = (d₀ ^ 2 + a₀.natAbs) ^ 2 * H ^ 2 := by ring
        have hnum_bound : numZ.natAbs ≤
            ((a₀.natAbs + A.natAbs * d₀ ^ 2) * (d₀ ^ 2 + a₀.natAbs) +
              2 * B.natAbs * d₀ ^ 4 + 2 * b₀.natAbs * d₀ * (1 + A.natAbs + B.natAbs)) * H ^ 2 := by
          dsimp [numZ]
          have h1 : (a * a₀ + A * (d : ℤ) ^ 2 * (d₀ : ℤ) ^ 2).natAbs ≤
              (a₀.natAbs + A.natAbs * d₀ ^ 2) * H := by
            calc (a * a₀ + A * (d : ℤ) ^ 2 * (d₀ : ℤ) ^ 2).natAbs
                ≤ (a * a₀).natAbs + (A * (d : ℤ) ^ 2 * (d₀ : ℤ) ^ 2).natAbs :=
                  Int.natAbs_add_le _ _
              _ = a.natAbs * a₀.natAbs + A.natAbs * d ^ 2 * d₀ ^ 2 := by
                  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              _ ≤ H * a₀.natAbs + A.natAbs * H * d₀ ^ 2 := by gcongr
              _ = (a₀.natAbs + A.natAbs * d₀ ^ 2) * H := by ring
          have h2 : (a * (d₀ : ℤ) ^ 2 + a₀ * (d : ℤ) ^ 2).natAbs ≤ (d₀ ^ 2 + a₀.natAbs) * H := by
            calc (a * (d₀ : ℤ) ^ 2 + a₀ * (d : ℤ) ^ 2).natAbs
                ≤ (a * (d₀ : ℤ) ^ 2).natAbs + (a₀ * (d : ℤ) ^ 2).natAbs :=
                  Int.natAbs_add_le _ _
              _ = a.natAbs * d₀ ^ 2 + a₀.natAbs * d ^ 2 := by
                  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              _ ≤ H * d₀ ^ 2 + a₀.natAbs * H := by gcongr
              _ = (d₀ ^ 2 + a₀.natAbs) * H := by ring
          have h3 : (2 * B * (d : ℤ) ^ 4 * (d₀ : ℤ) ^ 4).natAbs ≤
              2 * B.natAbs * d₀ ^ 4 * H ^ 2 := by
            have h3' : (2 * B * (d : ℤ) ^ 4 * (d₀ : ℤ) ^ 4).natAbs =
                2 * B.natAbs * d₀ ^ 4 * (d ^ 2) ^ 2 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              norm_num; ring
            rw [h3']
            gcongr
          have h4 : (2 * b * b₀ * (d : ℤ) * (d₀ : ℤ)).natAbs ≤
              2 * b₀.natAbs * d₀ * (1 + A.natAbs + B.natAbs) * H ^ 2 := by
            have h4' : (2 * b * b₀ * (d : ℤ) * (d₀ : ℤ)).natAbs =
                2 * b₀.natAbs * d₀ * (b.natAbs * d) := by
              simp only [Int.natAbs_mul, Int.natAbs_natCast]; norm_num; ring
            rw [h4']
            calc 2 * b₀.natAbs * d₀ * (b.natAbs * d)
                ≤ 2 * b₀.natAbs * d₀ * ((1 + A.natAbs + B.natAbs) * H ^ 2) :=
                  Nat.mul_le_mul_left _ hb_bound
              _ = 2 * b₀.natAbs * d₀ * (1 + A.natAbs + B.natAbs) * H ^ 2 := by ring
          calc ((a * a₀ + A * (d : ℤ) ^ 2 * (d₀ : ℤ) ^ 2) *
                (a * (d₀ : ℤ) ^ 2 + a₀ * (d : ℤ) ^ 2) +
                2 * B * (d : ℤ) ^ 4 * (d₀ : ℤ) ^ 4 -
                2 * b * b₀ * (d : ℤ) * (d₀ : ℤ)).natAbs
              ≤ ((a * a₀ + A * (d : ℤ) ^ 2 * (d₀ : ℤ) ^ 2) *
                  (a * (d₀ : ℤ) ^ 2 + a₀ * (d : ℤ) ^ 2) +
                  2 * B * (d : ℤ) ^ 4 * (d₀ : ℤ) ^ 4).natAbs +
                (2 * b * b₀ * (d : ℤ) * (d₀ : ℤ)).natAbs := Int.natAbs_sub_le _ _
            _ ≤ ((a * a₀ + A * (d : ℤ) ^ 2 * (d₀ : ℤ) ^ 2).natAbs *
                  (a * (d₀ : ℤ) ^ 2 + a₀ * (d : ℤ) ^ 2).natAbs +
                (2 * B * (d : ℤ) ^ 4 * (d₀ : ℤ) ^ 4).natAbs) +
                (2 * b * b₀ * (d : ℤ) * (d₀ : ℤ)).natAbs := by
                  gcongr
                  rw [← Int.natAbs_mul]
                  exact Int.natAbs_add_le _ _
            _ ≤ ((a₀.natAbs + A.natAbs * d₀ ^ 2) * H * ((d₀ ^ 2 + a₀.natAbs) * H) +
                2 * B.natAbs * d₀ ^ 4 * H ^ 2) +
                2 * b₀.natAbs * d₀ * (1 + A.natAbs + B.natAbs) * H ^ 2 := by
                  gcongr
            _ = _ := by ring
        dsimp only [ptHeight]
        calc max ((shortW A B).addX x x₀ ((shortW A B).slope x x₀ y y₀)).num.natAbs
              ((shortW A B).addX x x₀ ((shortW A B).slope x x₀ y y₀)).den
            ≤ max numZ.natAbs denZ.natAbs := hpt_le
          _ ≤ M * H ^ 2 := by
              refine max_le ?_ ?_
              · exact le_trans hnum_bound (Nat.mul_le_mul_right _ (by dsimp [M]; omega))
              · exact le_trans hden_bound (Nat.mul_le_mul_right _ (by dsimp [M]; omega))

private lemma exists_height_double_bound {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hirr : Irreducible (cubicPoly A B)) :
    ∃ C : ℕ, 0 < C ∧ ∀ P : (shortW A B).Point, ptHeight P ^ 4 ≤ C * ptHeight (P + P) := by
  let Δ₀ : ℤ := 4 * A ^ 3 + 27 * B ^ 2
  let K1 : ℕ := 12 + 16 * A.natAbs + 3 + 5 * A.natAbs + 27 * B.natAbs
  let K2 : ℕ := (108 * B.natAbs ^ 2 + 16 * A.natAbs ^ 3) + 4 * A.natAbs ^ 2 * B.natAbs +
      (88 * A.natAbs * B.natAbs ^ 2 + 12 * A.natAbs ^ 4) +
      (96 * B.natAbs ^ 3 + 12 * A.natAbs ^ 3 * B.natAbs) +
      A.natAbs ^ 2 * B.natAbs + (32 * A.natAbs * B.natAbs ^ 2 + 5 * A.natAbs ^ 4) +
      (192 * B.natAbs ^ 3 + 26 * A.natAbs ^ 3 * B.natAbs) +
      (24 * A.natAbs ^ 2 * B.natAbs ^ 2 + 3 * A.natAbs ^ 5)
  let C : ℕ := max K1 K2 + 1
  refine ⟨C, by omega, fun P => ?_⟩
  rcases P with _ | ⟨x, y, hxy⟩
  · simp only [← WeierstrassCurve.Affine.Point.zero_def, add_zero, ptHeight, one_pow, mul_one]
    dsimp [C]; omega
  · have hy_ne : y ≠ 0 := shortW_y_ne_zero hirr hxy.1
    have hneg_ne : y ≠ (shortW A B).negY x y := by
      rw [shortW_negY]; intro h; exact hy_ne (by linarith)
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hneg_ne]
    set p : ℤ := x.num
    set q : ℕ := x.den
    have hq_pos : 0 < q := x.den_pos
    have hcop : Nat.Coprime p.natAbs q := x.reduced
    set H : ℕ := max p.natAbs q
    have hH_pos : 0 < H := lt_of_lt_of_le hq_pos (le_max_right _ _)
    have hp_le : p.natAbs ≤ H := le_max_left _ _
    have hq_le : q ≤ H := le_max_right _ _
    let Φ : ℤ := p ^ 4 - 2 * A * p ^ 2 * (q : ℤ) ^ 2 - 8 * B * p * (q : ℤ) ^ 3 +
        A ^ 2 * (q : ℤ) ^ 4
    let Ψ : ℤ := 4 * (q : ℤ) * (p ^ 3 + A * p * (q : ℤ) ^ 2 + B * (q : ℤ) ^ 3)
    have hΨ_ne : Ψ ≠ 0 := by
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have hx : x = (p : ℚ) / (q : ℚ) := (Rat.num_div_den x).symm
      have hcub : x ^ 3 + (A : ℚ) * x + (B : ℚ) ≠ 0 := cubicPoly_eval_ne_zero hirr x
      intro h0
      apply hcub
      rw [hx]
      have h0_q : (Ψ : ℚ) = 0 := by exact_mod_cast h0
      dsimp [Ψ] at h0_q; push_cast at h0_q
      have h0_cub : (p : ℚ) ^ 3 + (A : ℚ) * (p : ℚ) * (q : ℚ) ^ 2 + (B : ℚ) * (q : ℚ) ^ 3 = 0 := by
        rcases mul_eq_zero.mp h0_q with h4q | hcub_p
        · exfalso; exact mul_ne_zero (by norm_num) hq0 h4q
        · exact hcub_p
      field_simp [hq0]
      linear_combination h0_cub
    have hx2_eq : (shortW A B).addX x x ((shortW A B).slope x x y y) =
        (Φ : ℚ) / (Ψ : ℚ) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hneg_ne]
      simp only [shortW, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
        zero_mul, mul_zero, add_zero, sub_zero]
      have e1 := (shortW_equation_iff A B x y).mp hxy.1
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have hΨ0 : (Ψ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΨ_ne
      have hx : x = (p : ℚ) / (q : ℚ) := (Rat.num_div_den x).symm
      have h2y : y - -y = 2 * y := by ring
      rw [h2y]
      have hstep : ((3 * x ^ 2 + (A : ℚ)) / (2 * y)) ^ 2 - x - x =
          (x ^ 4 - 2 * (A : ℚ) * x ^ 2 - 8 * (B : ℚ) * x + (A : ℚ) ^ 2) /
          (4 * (x ^ 3 + (A : ℚ) * x + (B : ℚ))) := by
        have hden : (4 : ℚ) * (x ^ 3 + (A : ℚ) * x + (B : ℚ)) ≠ 0 :=
          mul_ne_zero (by norm_num) (cubicPoly_eval_ne_zero hirr x)
        rw [div_pow, mul_pow, e1, show (2 : ℚ) ^ 2 = 4 by norm_num]
        apply mul_right_cancel₀ hden
        rw [sub_mul, sub_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
        ring
      rw [hstep, hx]
      dsimp [Φ, Ψ]; push_cast
      field_simp [hq0, hΨ0]
    -- Exact homogeneous degree-3 resultant identities
    let R1 : ℤ := 12 * p ^ 2 * (q : ℤ) + 16 * A * (q : ℤ) ^ 3
    let S1 : ℤ := -3 * p ^ 3 + 5 * A * p * (q : ℤ) ^ 2 + 27 * B * (q : ℤ) ^ 3
    have hid1 : R1 * Φ + S1 * Ψ = 4 * Δ₀ * (q : ℤ) ^ 7 := by
      dsimp [R1, S1, Φ, Ψ, Δ₀]; ring
    let R2 : ℤ := (108 * B ^ 2 + 16 * A ^ 3) * p ^ 3 - 4 * A ^ 2 * B * p ^ 2 * (q : ℤ) +
        (88 * A * B ^ 2 + 12 * A ^ 4) * p * (q : ℤ) ^ 2 +
        (96 * B ^ 3 + 12 * A ^ 3 * B) * (q : ℤ) ^ 3
    let S2 : ℤ := A ^ 2 * B * p ^ 3 + (32 * A * B ^ 2 + 5 * A ^ 4) * p ^ 2 * (q : ℤ) +
        (192 * B ^ 3 + 26 * A ^ 3 * B) * p * (q : ℤ) ^ 2 -
        (24 * A ^ 2 * B ^ 2 + 3 * A ^ 5) * (q : ℤ) ^ 3
    have hid2 : R2 * Φ + S2 * Ψ = 4 * Δ₀ * p ^ 7 := by
      dsimp [R2, S2, Φ, Ψ, Δ₀]; ring
    -- Bound gcd(|Φ|, |Ψ|) ≤ 4 * |Δ₀|
    set g : ℕ := Nat.gcd Φ.natAbs Ψ.natAbs
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hΨ_ne)
    have hg_dvd_q7 : g ∣ 4 * Δ₀.natAbs * q ^ 7 := by
      have h1 : (g : ℤ) ∣ Φ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      have h2 : (g : ℤ) ∣ Ψ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have h3 : (g : ℤ) ∣ 4 * Δ₀ * (q : ℤ) ^ 7 := by
        rw [← hid1]; exact dvd_add (dvd_mul_of_dvd_right h1 R1) (dvd_mul_of_dvd_right h2 S1)
      have h4 := Int.natCast_dvd.mp h3
      have h4_nat : (4 : ℤ).natAbs = 4 := rfl
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, h4_nat] using h4
    have hg_dvd_p7 : g ∣ 4 * Δ₀.natAbs * p.natAbs ^ 7 := by
      have h1 : (g : ℤ) ∣ Φ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      have h2 : (g : ℤ) ∣ Ψ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have h3 : (g : ℤ) ∣ 4 * Δ₀ * p ^ 7 := by
        rw [← hid2]; exact dvd_add (dvd_mul_of_dvd_right h1 R2) (dvd_mul_of_dvd_right h2 S2)
      have h4 := Int.natCast_dvd.mp h3
      have h4_nat : (4 : ℤ).natAbs = 4 := rfl
      simpa only [Int.natAbs_mul, Int.natAbs_pow, h4_nat] using h4
    have hg_dvd_Δ : g ∣ 4 * Δ₀.natAbs := by
      have hcop7 : Nat.Coprime (p.natAbs ^ 7) (q ^ 7) := (hcop.pow_left 7).pow_right 7
      have hgcd_eq : Nat.gcd (4 * Δ₀.natAbs * p.natAbs ^ 7) (4 * Δ₀.natAbs * q ^ 7) =
          4 * Δ₀.natAbs := by
        rw [Nat.gcd_mul_left, hcop7.gcd_eq_one, mul_one]
      rw [← hgcd_eq]
      exact Nat.dvd_gcd hg_dvd_p7 hg_dvd_q7
    have h4Δ_pos : 0 < 4 * Δ₀.natAbs :=
      Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hΔ)
    have hg_le : g ≤ 4 * Δ₀.natAbs := Nat.le_of_dvd h4Δ_pos hg_dvd_Δ
    -- Relate ptHeight (P + P) to max(|Φ|, |Ψ|) / g
    set x₂ : ℚ := (shortW A B).addX x x ((shortW A B).slope x x y y)
    have hmax_le : max Φ.natAbs Ψ.natAbs ≤ g * max x₂.num.natAbs x₂.den := by
      have hq_eq : (x₂.num : ℚ) / (x₂.den : ℚ) = (Φ : ℚ) / (Ψ : ℚ) := by
        rw [Rat.num_div_den, hx2_eq]
      have hx2d0 : (x₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₂.den_pos.ne'
      have hΨ0 : (Ψ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΨ_ne
      have hz : x₂.num * Ψ = Φ * (x₂.den : ℤ) := by
        have h1 : ((x₂.num * Ψ : ℤ) : ℚ) = ((Φ * (x₂.den : ℤ) : ℤ) : ℚ) := by
          push_cast; field_simp [hx2d0, hΨ0] at hq_eq; linarith
        exact_mod_cast h1
      have habs : x₂.num.natAbs * Ψ.natAbs = Φ.natAbs * x₂.den := by
        have h := congrArg Int.natAbs hz
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
      have hdvd_den : Ψ.natAbs / g ∣ x₂.den := by
        have hcop_fg : Nat.Coprime (Φ.natAbs / g) (Ψ.natAbs / g) :=
          Nat.coprime_div_gcd_div_gcd hg_pos
        have habs_div : x₂.num.natAbs * (Ψ.natAbs / g) = (Φ.natAbs / g) * x₂.den := by
          have h1 : g * (x₂.num.natAbs * (Ψ.natAbs / g)) = g * ((Φ.natAbs / g) * x₂.den) := by
            calc g * (x₂.num.natAbs * (Ψ.natAbs / g))
                = x₂.num.natAbs * (g * (Ψ.natAbs / g)) := by ring
              _ = x₂.num.natAbs * Ψ.natAbs := by
                  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
              _ = Φ.natAbs * x₂.den := habs
              _ = (g * (Φ.natAbs / g)) * x₂.den := by
                  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
              _ = g * ((Φ.natAbs / g) * x₂.den) := by ring
          exact mul_left_cancel₀ hg_pos.ne' h1
        exact hcop_fg.symm.dvd_of_dvd_mul_left ⟨x₂.num.natAbs, by rw [← habs_div, mul_comm]⟩
      have hΨ_le : Ψ.natAbs ≤ g * x₂.den := by
        calc Ψ.natAbs = g * (Ψ.natAbs / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
          _ ≤ g * x₂.den := Nat.mul_le_mul_left g (Nat.le_of_dvd x₂.den_pos hdvd_den)
      have hΦ_le : Φ.natAbs ≤ g * x₂.num.natAbs := by
        by_cases hΦ0 : Φ.natAbs = 0
        · simp [hΦ0]
        · have hcop_fg : Nat.Coprime (Φ.natAbs / g) (Ψ.natAbs / g) :=
            Nat.coprime_div_gcd_div_gcd hg_pos
          have habs_div : x₂.num.natAbs * (Ψ.natAbs / g) = (Φ.natAbs / g) * x₂.den := by
            have h1 : g * (x₂.num.natAbs * (Ψ.natAbs / g)) = g * ((Φ.natAbs / g) * x₂.den) := by
              calc g * (x₂.num.natAbs * (Ψ.natAbs / g))
                  = x₂.num.natAbs * (g * (Ψ.natAbs / g)) := by ring
                _ = x₂.num.natAbs * Ψ.natAbs := by
                    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
                _ = Φ.natAbs * x₂.den := habs
                _ = (g * (Φ.natAbs / g)) * x₂.den := by
                    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
                _ = g * ((Φ.natAbs / g) * x₂.den) := by ring
            exact mul_left_cancel₀ hg_pos.ne' h1
          have hdvd_num : Φ.natAbs / g ∣ x₂.num.natAbs :=
            hcop_fg.dvd_of_dvd_mul_right ⟨x₂.den, habs_div⟩
          have hx2n_pos : 0 < x₂.num.natAbs := by
            by_contra h0
            have hn0 : x₂.num.natAbs = 0 := by omega
            rw [hn0, zero_mul] at habs
            exact mul_ne_zero hΦ0 x₂.den_pos.ne' habs.symm
          calc Φ.natAbs = g * (Φ.natAbs / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
            _ ≤ g * x₂.num.natAbs := Nat.mul_le_mul_left g (Nat.le_of_dvd hx2n_pos hdvd_num)
      exact max_le (le_trans hΦ_le (Nat.mul_le_mul_left g (le_max_left _ _)))
        (le_trans hΨ_le (Nat.mul_le_mul_left g (le_max_right _ _)))
    -- Bound |R1| + |S1| ≤ K1 * H^3 and |R2| + |S2| ≤ K2 * H^3
    have hRS1 : R1.natAbs + S1.natAbs ≤ K1 * H ^ 3 := by
      have hR1 : R1.natAbs ≤ (12 + 16 * A.natAbs) * H ^ 3 := by
        dsimp [R1]
        calc (12 * p ^ 2 * (q : ℤ) + 16 * A * (q : ℤ) ^ 3).natAbs
            ≤ (12 * p ^ 2 * (q : ℤ)).natAbs + (16 * A * (q : ℤ) ^ 3).natAbs :=
              Int.natAbs_add_le _ _
          _ = 12 * p.natAbs ^ 2 * q + 16 * A.natAbs * q ^ 3 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; norm_num
          _ ≤ 12 * H ^ 2 * H + 16 * A.natAbs * H ^ 3 := by gcongr
          _ = (12 + 16 * A.natAbs) * H ^ 3 := by ring
      have hS1 : S1.natAbs ≤ (3 + 5 * A.natAbs + 27 * B.natAbs) * H ^ 3 := by
        dsimp [S1]
        have h1 : (-3 * p ^ 3 + 5 * A * p * (q : ℤ) ^ 2 + 27 * B * (q : ℤ) ^ 3).natAbs ≤
            (-3 * p ^ 3).natAbs + (5 * A * p * (q : ℤ) ^ 2).natAbs +
              (27 * B * (q : ℤ) ^ 3).natAbs :=
          le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
        have h2 : (-3 * p ^ 3).natAbs + (5 * A * p * (q : ℤ) ^ 2).natAbs +
            (27 * B * (q : ℤ) ^ 3).natAbs =
            3 * p.natAbs ^ 3 + 5 * A.natAbs * p.natAbs * q ^ 2 + 27 * B.natAbs * q ^ 3 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_neg]
          norm_num
        have h3 : 3 * p.natAbs ^ 3 + 5 * A.natAbs * p.natAbs * q ^ 2 + 27 * B.natAbs * q ^ 3 ≤
            3 * H ^ 3 + 5 * A.natAbs * H * H ^ 2 + 27 * B.natAbs * H ^ 3 := by gcongr
        calc (-3 * p ^ 3 + 5 * A * p * (q : ℤ) ^ 2 + 27 * B * (q : ℤ) ^ 3).natAbs
            ≤ 3 * H ^ 3 + 5 * A.natAbs * H * H ^ 2 + 27 * B.natAbs * H ^ 3 := by omega
          _ = (3 + 5 * A.natAbs + 27 * B.natAbs) * H ^ 3 := by ring
      calc R1.natAbs + S1.natAbs
          ≤ (12 + 16 * A.natAbs) * H ^ 3 + (3 + 5 * A.natAbs + 27 * B.natAbs) * H ^ 3 :=
            Nat.add_le_add hR1 hS1
        _ = K1 * H ^ 3 := by dsimp [K1]; ring
    have hRS2 : R2.natAbs + S2.natAbs ≤ K2 * H ^ 3 := by
      have hR2 : R2.natAbs ≤ ((108 * B.natAbs ^ 2 + 16 * A.natAbs ^ 3) +
          4 * A.natAbs ^ 2 * B.natAbs + (88 * A.natAbs * B.natAbs ^ 2 + 12 * A.natAbs ^ 4) +
          (96 * B.natAbs ^ 3 + 12 * A.natAbs ^ 3 * B.natAbs)) * H ^ 3 := by
        dsimp [R2]
        have t1 : ((108 * B ^ 2 + 16 * A ^ 3) * p ^ 3).natAbs ≤
            (108 * B.natAbs ^ 2 + 16 * A.natAbs ^ 3) * H ^ 3 := by
          rw [Int.natAbs_mul, Int.natAbs_pow]
          have c1 : (108 * B ^ 2 + 16 * A ^ 3).natAbs ≤
              108 * B.natAbs ^ 2 + 16 * A.natAbs ^ 3 := by
            calc (108 * B ^ 2 + 16 * A ^ 3).natAbs
                ≤ (108 * B ^ 2).natAbs + (16 * A ^ 3).natAbs := Int.natAbs_add_le _ _
              _ = 108 * B.natAbs ^ 2 + 16 * A.natAbs ^ 3 := by
                  simp only [Int.natAbs_mul, Int.natAbs_pow]; norm_num
          gcongr
        have t2 : (4 * A ^ 2 * B * p ^ 2 * (q : ℤ)).natAbs ≤
            4 * A.natAbs ^ 2 * B.natAbs * H ^ 3 := by
          have : (4 * A ^ 2 * B * p ^ 2 * (q : ℤ)).natAbs =
              4 * A.natAbs ^ 2 * B.natAbs * (p.natAbs ^ 2 * q) := by
            simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; norm_num; ring
          rw [this]
          have : p.natAbs ^ 2 * q ≤ H ^ 3 := by
            calc p.natAbs ^ 2 * q ≤ H ^ 2 * H := by gcongr
              _ = H ^ 3 := by ring
          exact Nat.mul_le_mul_left _ this
        have t3 : ((88 * A * B ^ 2 + 12 * A ^ 4) * p * (q : ℤ) ^ 2).natAbs ≤
            (88 * A.natAbs * B.natAbs ^ 2 + 12 * A.natAbs ^ 4) * H ^ 3 := by
          have : ((88 * A * B ^ 2 + 12 * A ^ 4) * p * (q : ℤ) ^ 2).natAbs =
              (88 * A * B ^ 2 + 12 * A ^ 4).natAbs * (p.natAbs * q ^ 2) := by
            simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; ring
          rw [this]
          have c3 : (88 * A * B ^ 2 + 12 * A ^ 4).natAbs ≤
              88 * A.natAbs * B.natAbs ^ 2 + 12 * A.natAbs ^ 4 := by
            calc (88 * A * B ^ 2 + 12 * A ^ 4).natAbs
                ≤ (88 * A * B ^ 2).natAbs + (12 * A ^ 4).natAbs := Int.natAbs_add_le _ _
              _ = 88 * A.natAbs * B.natAbs ^ 2 + 12 * A.natAbs ^ 4 := by
                  simp only [Int.natAbs_mul, Int.natAbs_pow]; norm_num
          have pq3 : p.natAbs * q ^ 2 ≤ H ^ 3 := by
            calc p.natAbs * q ^ 2 ≤ H * H ^ 2 := by gcongr
              _ = H ^ 3 := by ring
          exact Nat.mul_le_mul c3 pq3
        have t4 : ((96 * B ^ 3 + 12 * A ^ 3 * B) * (q : ℤ) ^ 3).natAbs ≤
            (96 * B.natAbs ^ 3 + 12 * A.natAbs ^ 3 * B.natAbs) * H ^ 3 := by
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          have c4 : (96 * B ^ 3 + 12 * A ^ 3 * B).natAbs ≤
              96 * B.natAbs ^ 3 + 12 * A.natAbs ^ 3 * B.natAbs := by
            calc (96 * B ^ 3 + 12 * A ^ 3 * B).natAbs
                ≤ (96 * B ^ 3).natAbs + (12 * A ^ 3 * B).natAbs := Int.natAbs_add_le _ _
              _ = 96 * B.natAbs ^ 3 + 12 * A.natAbs ^ 3 * B.natAbs := by
                  simp only [Int.natAbs_mul, Int.natAbs_pow]; norm_num
          gcongr
        have htri : ((108 * B ^ 2 + 16 * A ^ 3) * p ^ 3 - 4 * A ^ 2 * B * p ^ 2 * (q : ℤ) +
            (88 * A * B ^ 2 + 12 * A ^ 4) * p * (q : ℤ) ^ 2 +
            (96 * B ^ 3 + 12 * A ^ 3 * B) * (q : ℤ) ^ 3).natAbs ≤
            ((108 * B ^ 2 + 16 * A ^ 3) * p ^ 3).natAbs +
            (4 * A ^ 2 * B * p ^ 2 * (q : ℤ)).natAbs +
            ((88 * A * B ^ 2 + 12 * A ^ 4) * p * (q : ℤ) ^ 2).natAbs +
            ((96 * B ^ 3 + 12 * A ^ 3 * B) * (q : ℤ) ^ 3).natAbs :=
          le_trans (Int.natAbs_add_le _ _)
            (Nat.add_le_add_right
              (le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _)) _)
        linarith
      have hS2 : S2.natAbs ≤ (A.natAbs ^ 2 * B.natAbs +
          (32 * A.natAbs * B.natAbs ^ 2 + 5 * A.natAbs ^ 4) +
          (192 * B.natAbs ^ 3 + 26 * A.natAbs ^ 3 * B.natAbs) +
          (24 * A.natAbs ^ 2 * B.natAbs ^ 2 + 3 * A.natAbs ^ 5)) * H ^ 3 := by
        dsimp [S2]
        have t1 : (A ^ 2 * B * p ^ 3).natAbs ≤ A.natAbs ^ 2 * B.natAbs * H ^ 3 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow]; gcongr
        have t2 : ((32 * A * B ^ 2 + 5 * A ^ 4) * p ^ 2 * (q : ℤ)).natAbs ≤
            (32 * A.natAbs * B.natAbs ^ 2 + 5 * A.natAbs ^ 4) * H ^ 3 := by
          have : ((32 * A * B ^ 2 + 5 * A ^ 4) * p ^ 2 * (q : ℤ)).natAbs =
              (32 * A * B ^ 2 + 5 * A ^ 4).natAbs * (p.natAbs ^ 2 * q) := by
            simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; ring
          rw [this]
          have c2 : (32 * A * B ^ 2 + 5 * A ^ 4).natAbs ≤
              32 * A.natAbs * B.natAbs ^ 2 + 5 * A.natAbs ^ 4 := by
            calc (32 * A * B ^ 2 + 5 * A ^ 4).natAbs
                ≤ (32 * A * B ^ 2).natAbs + (5 * A ^ 4).natAbs := Int.natAbs_add_le _ _
              _ = 32 * A.natAbs * B.natAbs ^ 2 + 5 * A.natAbs ^ 4 := by
                  simp only [Int.natAbs_mul, Int.natAbs_pow]; norm_num
          have pq3 : p.natAbs ^ 2 * q ≤ H ^ 3 := by
            calc p.natAbs ^ 2 * q ≤ H ^ 2 * H := by gcongr
              _ = H ^ 3 := by ring
          exact Nat.mul_le_mul c2 pq3
        have t3 : ((192 * B ^ 3 + 26 * A ^ 3 * B) * p * (q : ℤ) ^ 2).natAbs ≤
            (192 * B.natAbs ^ 3 + 26 * A.natAbs ^ 3 * B.natAbs) * H ^ 3 := by
          have : ((192 * B ^ 3 + 26 * A ^ 3 * B) * p * (q : ℤ) ^ 2).natAbs =
              (192 * B ^ 3 + 26 * A ^ 3 * B).natAbs * (p.natAbs * q ^ 2) := by
            simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; ring
          rw [this]
          have c3 : (192 * B ^ 3 + 26 * A ^ 3 * B).natAbs ≤
              192 * B.natAbs ^ 3 + 26 * A.natAbs ^ 3 * B.natAbs := by
            calc (192 * B ^ 3 + 26 * A ^ 3 * B).natAbs
                ≤ (192 * B ^ 3).natAbs + (26 * A ^ 3 * B).natAbs := Int.natAbs_add_le _ _
              _ = 192 * B.natAbs ^ 3 + 26 * A.natAbs ^ 3 * B.natAbs := by
                  simp only [Int.natAbs_mul, Int.natAbs_pow]; norm_num
          have pq3 : p.natAbs * q ^ 2 ≤ H ^ 3 := by
            calc p.natAbs * q ^ 2 ≤ H * H ^ 2 := by gcongr
              _ = H ^ 3 := by ring
          exact Nat.mul_le_mul c3 pq3
        have t4 : ((24 * A ^ 2 * B ^ 2 + 3 * A ^ 5) * (q : ℤ) ^ 3).natAbs ≤
            (24 * A.natAbs ^ 2 * B.natAbs ^ 2 + 3 * A.natAbs ^ 5) * H ^ 3 := by
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          have c4 : (24 * A ^ 2 * B ^ 2 + 3 * A ^ 5).natAbs ≤
              24 * A.natAbs ^ 2 * B.natAbs ^ 2 + 3 * A.natAbs ^ 5 := by
            calc (24 * A ^ 2 * B ^ 2 + 3 * A ^ 5).natAbs
                ≤ (24 * A ^ 2 * B ^ 2).natAbs + (3 * A ^ 5).natAbs := Int.natAbs_add_le _ _
              _ = 24 * A.natAbs ^ 2 * B.natAbs ^ 2 + 3 * A.natAbs ^ 5 := by
                  simp only [Int.natAbs_mul, Int.natAbs_pow]; norm_num
          gcongr
        have htri : (A ^ 2 * B * p ^ 3 + (32 * A * B ^ 2 + 5 * A ^ 4) * p ^ 2 * (q : ℤ) +
            (192 * B ^ 3 + 26 * A ^ 3 * B) * p * (q : ℤ) ^ 2 -
            (24 * A ^ 2 * B ^ 2 + 3 * A ^ 5) * (q : ℤ) ^ 3).natAbs ≤
            (A ^ 2 * B * p ^ 3).natAbs +
            ((32 * A * B ^ 2 + 5 * A ^ 4) * p ^ 2 * (q : ℤ)).natAbs +
            ((192 * B ^ 3 + 26 * A ^ 3 * B) * p * (q : ℤ) ^ 2).natAbs +
            ((24 * A ^ 2 * B ^ 2 + 3 * A ^ 5) * (q : ℤ) ^ 3).natAbs :=
          le_trans (Int.natAbs_sub_le _ _)
            (Nat.add_le_add_right
              (le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)) _)
        linarith
      calc R2.natAbs + S2.natAbs ≤ _ := Nat.add_le_add hR2 hS2
        _ = K2 * H ^ 3 := by dsimp [K2]; ring
    -- Combine: 4 |Δ₀| * H^7 ≤ C * H^3 * max(|Φ|, |Ψ|) ≤ C * H^3 * (4 |Δ₀|) * ptHeight(P+P)
    have h4ΔH7 : 4 * Δ₀.natAbs * H ^ 7 ≤ C * H ^ 3 * max Φ.natAbs Ψ.natAbs := by
      rcases le_total p.natAbs q with hpq | hqp
      · have hHq : H = q := max_eq_right hpq
        rw [hHq]
        have h1 : 4 * Δ₀.natAbs * q ^ 7 = (R1 * Φ + S1 * Ψ).natAbs := by
          rw [hid1]; simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; norm_num
        rw [h1, ← hHq]
        calc (R1 * Φ + S1 * Ψ).natAbs
            ≤ (R1 * Φ).natAbs + (S1 * Ψ).natAbs := Int.natAbs_add_le _ _
          _ = R1.natAbs * Φ.natAbs + S1.natAbs * Ψ.natAbs := by simp only [Int.natAbs_mul]
          _ ≤ R1.natAbs * max Φ.natAbs Ψ.natAbs + S1.natAbs * max Φ.natAbs Ψ.natAbs :=
              Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
                (Nat.mul_le_mul_left _ (le_max_right _ _))
          _ = (R1.natAbs + S1.natAbs) * max Φ.natAbs Ψ.natAbs := by ring
          _ ≤ (K1 * H ^ 3) * max Φ.natAbs Ψ.natAbs := Nat.mul_le_mul_right _ hRS1
          _ ≤ (C * H ^ 3) * max Φ.natAbs Ψ.natAbs := by
              gcongr; exact le_trans (le_max_left K1 K2) (Nat.le_succ _)
      · have hHp : H = p.natAbs := max_eq_left hqp
        rw [hHp]
        have h1 : 4 * Δ₀.natAbs * p.natAbs ^ 7 = (R2 * Φ + S2 * Ψ).natAbs := by
          rw [hid2]; simp only [Int.natAbs_mul, Int.natAbs_pow]; norm_num
        rw [h1, ← hHp]
        calc (R2 * Φ + S2 * Ψ).natAbs
            ≤ (R2 * Φ).natAbs + (S2 * Ψ).natAbs := Int.natAbs_add_le _ _
          _ = R2.natAbs * Φ.natAbs + S2.natAbs * Ψ.natAbs := by simp only [Int.natAbs_mul]
          _ ≤ R2.natAbs * max Φ.natAbs Ψ.natAbs + S2.natAbs * max Φ.natAbs Ψ.natAbs :=
              Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
                (Nat.mul_le_mul_left _ (le_max_right _ _))
          _ = (R2.natAbs + S2.natAbs) * max Φ.natAbs Ψ.natAbs := by ring
          _ ≤ (K2 * H ^ 3) * max Φ.natAbs Ψ.natAbs := Nat.mul_le_mul_right _ hRS2
          _ ≤ (C * H ^ 3) * max Φ.natAbs Ψ.natAbs := by
              gcongr; exact le_trans (le_max_right K1 K2) (Nat.le_succ _)
    have hfinal : (4 * Δ₀.natAbs * H ^ 3) * H ^ 4 ≤
        (4 * Δ₀.natAbs * H ^ 3) * (C * max x₂.num.natAbs x₂.den) := by
      calc (4 * Δ₀.natAbs * H ^ 3) * H ^ 4
          = 4 * Δ₀.natAbs * H ^ 7 := by ring
        _ ≤ C * H ^ 3 * max Φ.natAbs Ψ.natAbs := h4ΔH7
        _ ≤ C * H ^ 3 * (g * max x₂.num.natAbs x₂.den) := Nat.mul_le_mul_left _ hmax_le
        _ ≤ C * H ^ 3 * (4 * Δ₀.natAbs * max x₂.num.natAbs x₂.den) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg_le)
        _ = (4 * Δ₀.natAbs * H ^ 3) * (C * max x₂.num.natAbs x₂.den) := by ring
    exact Nat.le_of_mul_le_mul_left hfinal (Nat.mul_pos h4Δ_pos (pow_pos hH_pos 3))

/- ### Section 5: Main Theorem (Mordell's Theorem for Short Weierstrass Curves over ℚ) -/

/-- **Mordell's theorem** for a short Weierstrass elliptic curve $y^2 = x^3 + A x + B$ over
$\mathbb{Q}$ ($A, B \in \mathbb{Z}$, $4 A^3 + 27 B^2 \neq 0$) whose cubic $X^3 + A X + B$ is
irreducible over $\mathbb{Q}$: the group of rational points $E(\mathbb{Q})$ is finitely
generated as a $\mathbb{Z}$-module. -/
theorem mordell_short_weierstrass {A B : ℤ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hirr : Irreducible (Polynomial.X ^ 3 + Polynomial.C (A : ℚ) * Polynomial.X +
      Polynomial.C (B : ℚ))) :
    Module.Finite ℤ
      (WeierstrassCurve.Affine.Point
        { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := (A : ℚ), a₆ := (B : ℚ) }) := by
  change Module.Finite ℤ (shortW A B).Point
  obtain ⟨reps, hreps⟩ := weak_mordell_weil hΔ hirr
  obtain ⟨C₂, hC₂_pos, hdouble⟩ := exists_height_double_bound hΔ hirr
  have hadd_each : ∀ Q ∈ reps, ∃ C : ℕ, 0 < C ∧
      ∀ P : (shortW A B).Point, ptHeight (P + (-Q)) ≤ C * ptHeight P ^ 2 :=
    fun Q _ => exists_height_add_bound (-Q)
  choose CQ hCQ_pos hCQ_le using hadd_each
  let C₁ : ℕ := reps.attach.sup (fun q => CQ q.1 q.2) + 1
  have hC₁ : ∀ Q ∈ reps, ∀ P : (shortW A B).Point, ptHeight (P - Q) ≤ C₁ * ptHeight P ^ 2 := by
    intro Q hQ P
    rw [sub_eq_add_neg]
    refine le_trans (hCQ_le Q hQ P) (Nat.mul_le_mul_right _ ?_)
    have hle : CQ Q hQ ≤ reps.attach.sup (fun q => CQ q.1 q.2) :=
      Finset.le_sup (f := fun q : {x // x ∈ reps} => CQ q.1 q.2) (Finset.mem_attach reps ⟨Q, hQ⟩)
    omega
  let bound : ℕ := C₁ * C₂ + 1
  have hfin_small : {P : (shortW A B).Point | ptHeight P ≤ bound}.Finite :=
    finite_ptHeight_le A B bound
  let gens : Finset (shortW A B).Point := reps ∪ hfin_small.toFinset
  rw [Module.finite_def]
  refine ⟨gens, ?_⟩
  rw [eq_top_iff]
  intro P _
  suffices ∀ n : ℕ, ∀ P : (shortW A B).Point, ptHeight P = n →
      P ∈ Submodule.span ℤ (gens : Set (shortW A B).Point) from this (ptHeight P) P rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hn
    by_cases hle : ptHeight P ≤ bound
    · refine Submodule.subset_span ?_
      simp only [gens, Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset]
      exact Or.inr hle
    · obtain ⟨Q, hQ, R, hP_eq⟩ := hreps P
      have hRR : R + R = P - Q := by rw [hP_eq]; abel
      have hR4 : ptHeight R ^ 4 ≤ bound * ptHeight P ^ 2 := by
        calc ptHeight R ^ 4 ≤ C₂ * ptHeight (R + R) := hdouble R
          _ = C₂ * ptHeight (P - Q) := by rw [hRR]
          _ ≤ C₂ * (C₁ * ptHeight P ^ 2) := Nat.mul_le_mul_left C₂ (hC₁ Q hQ P)
          _ = (C₁ * C₂) * ptHeight P ^ 2 := by ring
          _ ≤ bound * ptHeight P ^ 2 := Nat.mul_le_mul_right _ (Nat.le_succ _)
      have hH_pos : 0 < ptHeight P := ptHeight_pos P
      have hlt : ptHeight R < ptHeight P := by
        by_contra hge
        have hPR : ptHeight P ≤ ptHeight R := Nat.le_of_not_lt hge
        have h1 : ptHeight P ^ 4 ≤ ptHeight R ^ 4 := Nat.pow_le_pow_left hPR 4
        have h2 : bound * ptHeight P ^ 2 < ptHeight P * ptHeight P ^ 2 :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hle) (pow_pos hH_pos 2)
        have h3 : ptHeight P * ptHeight P ^ 2 ≤ ptHeight P ^ 4 := by
          calc ptHeight P * ptHeight P ^ 2 = 1 * ptHeight P ^ 3 := by ring
            _ ≤ ptHeight P * ptHeight P ^ 3 := Nat.mul_le_mul_right _ hH_pos
            _ = ptHeight P ^ 4 := by ring
        omega
      have hR_mem : R ∈ Submodule.span ℤ (gens : Set (shortW A B).Point) :=
        ih (ptHeight R) (hn ▸ hlt) R rfl
      have hQ_mem : Q ∈ Submodule.span ℤ (gens : Set (shortW A B).Point) := by
        refine Submodule.subset_span ?_
        simp only [gens, Finset.coe_union, Set.mem_union, Finset.mem_coe]
        exact Or.inl hQ
      rw [hP_eq]
      exact Submodule.add_mem _ hQ_mem (Submodule.add_mem _ hR_mem hR_mem)

end EllipticCurveRankMordell
