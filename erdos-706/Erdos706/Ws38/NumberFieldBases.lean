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
public import Erdos706.Defs
public import Erdos706.Ws38.AlgebraicPlane

/-!
# Number Field Bases and Integer-Combination Bounds for Erdős Problem 706

Implements Sections 4.3, 4.4, and the uniform interval bound setup of Section 4.5:
- `lemma_4_2`: Finite subsets of `KAlg ∩ N` of arbitrary size in general `ℚ`-linear position.
- `lemma_4_3`: Modulo-`p` subadditive weight bound `w(z) ≤ 4 M H` for bounded `ℤ`-combinations.
- `uniform_interval_bound`: Uniform `D₀, M₀, c₀` giving
  `w(2 r D₀ |Re v|) ≤ 4 M₀ H` for small `|Re v|`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Complex Real
open scoped ENNReal BigOperators

namespace Erdos706.Ws38

/-! ### 1. Algebraic real/imaginary parts and polynomial nonvanishing -/

lemma re_mem_FAlg {z : ℂ} (hz : z ∈ EAlg) : z.re ∈ FAlg := by
  change (z.re : ℂ) ∈ EAlg
  have hstar : star z ∈ EAlg := star_mem_EAlg hz
  have h2 : (2 : ℂ) ∈ EAlg := by exact_mod_cast rat_mem_EAlg 2
  have hsum : (z + star z) / 2 ∈ EAlg := EAlg.div_mem (EAlg.add_mem hz hstar) h2
  convert hsum using 1
  apply Complex.ext <;> simp

lemma im_mem_FAlg {z : ℂ} (hz : z ∈ EAlg) : z.im ∈ FAlg := by
  change (z.im : ℂ) ∈ EAlg
  have hstar : star z ∈ EAlg := star_mem_EAlg hz
  have h2i : (2 : ℂ) * Complex.I ∈ EAlg :=
    EAlg.mul_mem (by exact_mod_cast rat_mem_EAlg 2) i_mem_EAlg
  have hdiff : (z - star z) / (2 * Complex.I) ∈ EAlg :=
    EAlg.div_mem (EAlg.sub_mem hz hstar) h2i
  convert hdiff using 1
  rw [eq_div_iff (by norm_num [Complex.I_ne_zero])]
  apply Complex.ext <;> simp
  ring

lemma mvPolynomial_exists_eval_ne_zero :
    ∀ {m : ℕ} (P : MvPolynomial (Fin m) ℚ), P ≠ 0 →
      ∃ x : Fin m → ℚ, MvPolynomial.eval x P ≠ 0
  | 0, P, hP => by
    refine ⟨Fin.elim0, ?_⟩
    have h1 : P = MvPolynomial.C (P.coeff 0) := by
      ext d
      rw [Subsingleton.elim d 0]
      simp
    intro h0
    apply hP
    rw [h1, MvPolynomial.eval_C] at h0
    rw [h1, h0, map_zero]
  | m + 1, P, hP => by
    let Q : Polynomial (MvPolynomial (Fin m) ℚ) := MvPolynomial.finSuccEquiv ℚ m P
    have hQ : Q ≠ 0 := by
      intro h0
      apply hP
      exact (MvPolynomial.finSuccEquiv ℚ m).injective (by simpa [Q] using h0)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Q.coeff k ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hQ (Polynomial.ext fun k => by simp [hno k])
    obtain ⟨y, hy⟩ := mvPolynomial_exists_eval_ne_zero (Q.coeff k) hk
    let f : Polynomial ℚ := Q.map (MvPolynomial.eval y)
    have hf : f ≠ 0 := by
      intro h0
      apply hy
      have := congrArg (fun p : Polynomial ℚ => p.coeff k) h0
      simpa [f] using this
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℚ, f.eval x₀ ≠ 0 := by
      by_contra hno
      push Not at hno
      have hsub : (Set.univ : Set ℚ) ⊆ (f.roots.toFinset : Set ℚ) := by
        intro q _
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf]
        exact hno q
      exact Set.infinite_univ.not_finite ((Finset.finite_toSet _).subset hsub)
    refine ⟨Fin.cons x₀ y, ?_⟩
    have heval : ∀ R : MvPolynomial (Fin (m + 1)) ℚ,
        MvPolynomial.eval (Fin.cons x₀ y) R =
          ((MvPolynomial.finSuccEquiv ℚ m R).map (MvPolynomial.eval y)).eval x₀ := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C a =>
        change MvPolynomial.eval (Fin.cons x₀ y) (algebraMap ℚ _ a) =
          Polynomial.eval x₀ (Polynomial.map (MvPolynomial.eval y)
            (MvPolynomial.finSuccEquiv ℚ m (algebraMap ℚ _ a)))
        rw [AlgEquiv.commutes]
        simp [Polynomial.algebraMap_eq]
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, MvPolynomial.eval_X, Polynomial.map_mul, Polynomial.eval_mul, hp]
        cases i using Fin.cases with
        | zero => simp [MvPolynomial.finSuccEquiv_X_zero]
        | succ j => simp [MvPolynomial.finSuccEquiv_X_succ]
    rwa [heval P]

/-! ### 2. Unit directions `u(t) = (1 + i t) / (1 - i t)` -/

noncomputable def unitDirC (t : ℝ) : ℂ :=
  (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))

lemma one_sub_I_mul_real_ne_zero (t : ℝ) : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

lemma norm_unitDirC (t : ℝ) : ‖unitDirC t‖ = 1 := by
  have hne := one_sub_I_mul_real_ne_zero t
  rw [unitDirC, norm_div]
  have hnorm :
      ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ = ‖(1 : ℂ) - Complex.I * (t : ℂ)‖ := by
    have hconj : star ((1 : ℂ) - Complex.I * (t : ℂ)) = (1 : ℂ) + Complex.I * (t : ℂ) := by
      apply Complex.ext <;> simp
    rw [← hconj, norm_star]
  rw [hnorm, div_self (norm_ne_zero_iff.mpr hne)]

noncomputable def unitDirCircle (t : ℝ) : Circle :=
  ⟨unitDirC t, mem_sphere_zero_iff_norm.mpr (norm_unitDirC t)⟩

lemma unitDirCircle_mem_KAlg {t : ℝ} (ht : t ∈ FAlg) : unitDirCircle t ∈ KAlg := by
  change unitDirC t ∈ EAlg
  have htE : (t : ℂ) ∈ EAlg := ht
  have hit : Complex.I * (t : ℂ) ∈ EAlg := EAlg.mul_mem i_mem_EAlg htE
  exact EAlg.div_mem (EAlg.add_mem EAlg.one_mem hit) (EAlg.sub_mem EAlg.one_mem hit)

noncomputable def unitDirKAlg {t : ℝ} (ht : t ∈ FAlg) : KAlg :=
  ⟨unitDirCircle t, unitDirCircle_mem_KAlg ht⟩

/-! ### 3. Section 4.3: Bases of unit directions in a number field (Lemma 4.2) -/

section Lemma42

variable (N₀ : IntermediateField ℚ ℝ)

/-- The complex number field `N = N₀(i) ⊆ ℂ`. -/
noncomputable def complexificationField (N₀ : IntermediateField ℚ ℝ) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ((Complex.ofReal '' (N₀ : Set ℝ)) ∪ {Complex.I})

lemma mem_FAlg_of_mem_finiteDimensional (N₀ : IntermediateField ℚ ℝ)
    [FiniteDimensional ℚ N₀] {x : ℝ} (hx : x ∈ N₀) : x ∈ FAlg := by
  change (x : ℂ) ∈ EAlg
  rw [mem_EAlg_iff_isAlgebraic]
  have halg : IsAlgebraic ℚ (⟨x, hx⟩ : N₀) := Algebra.IsAlgebraic.isAlgebraic _
  have halgR : IsAlgebraic ℚ x := by
    obtain ⟨p, hp0, hp⟩ := halg
    refine ⟨p, hp0, ?_⟩
    rw [Polynomial.aeval_def] at hp ⊢
    have hcomp : N₀.val.toRingHom.comp (algebraMap ℚ N₀) = algebraMap ℚ ℝ := by
      ext q; simp
    rw [← hcomp]
    change Polynomial.eval₂ (N₀.val.toRingHom.comp (algebraMap ℚ N₀))
      (N₀.val.toRingHom ⟨x, hx⟩) p = 0
    rw [← Polynomial.hom_eval₂, hp, map_zero]
  obtain ⟨p, hp0, hp⟩ := halgR
  refine ⟨p, hp0, ?_⟩
  rw [Polynomial.aeval_def] at hp ⊢
  have hcomp : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ := by ext q; simp
  rw [← hcomp]
  change Polynomial.eval₂ (Complex.ofRealHom.comp (algebraMap ℚ ℝ))
    (Complex.ofRealHom x) p = 0
  rw [← Polynomial.hom_eval₂, hp, map_zero]

lemma ofReal_mem_complexification (N₀ : IntermediateField ℚ ℝ) {x : ℝ} (hx : x ∈ N₀) :
    (x : ℂ) ∈ complexificationField N₀ :=
  IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, hx, rfl⟩)

lemma i_mem_complexification (N₀ : IntermediateField ℚ ℝ) :
    Complex.I ∈ complexificationField N₀ :=
  IntermediateField.subset_adjoin _ _ (Or.inr rfl)

lemma unitDirC_mem_complexification {t : ℝ} (ht : t ∈ N₀) :
    unitDirC t ∈ complexificationField N₀ := by
  let N := complexificationField N₀
  have htN : (t : ℂ) ∈ N := ofReal_mem_complexification N₀ ht
  have hiN : Complex.I ∈ N := i_mem_complexification N₀
  exact N.div_mem (N.add_mem N.one_mem (N.mul_mem hiN htN))
    (N.sub_mem N.one_mem (N.mul_mem hiN htN))

instance finiteDimensional_complexification [FiniteDimensional ℚ N₀] :
    FiniteDimensional ℚ (complexificationField N₀) := by
  let B₀ := Module.finBasis ℚ N₀
  have hEq : complexificationField N₀ =
      IntermediateField.adjoin ℚ
        (Set.range (fun k => (((B₀ k : N₀) : ℝ) : ℂ)) ∪ {Complex.I}) := by
    apply le_antisymm
    · refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro z (⟨x, hx, rfl⟩ | rfl)
      · let xN : N₀ := ⟨x, hx⟩
        have hsum : xN = ∑ k, B₀.repr xN k • B₀ k := (B₀.sum_repr xN).symm
        have hC : (x : ℂ) = ∑ k, (B₀.repr xN k : ℂ) * ((B₀ k : N₀) : ℝ) := by
          have := congrArg (fun y : N₀ => ((y : ℝ) : ℂ)) hsum
          simpa [xN, Algebra.smul_def] using this
        rw [hC]
        refine Subalgebra.sum_mem _ fun k _ => ?_
        refine Subalgebra.mul_mem _ ?_ ?_
        · exact IntermediateField.algebraMap_mem _ _
        · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨k, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ (Or.inr rfl)
    · refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro z (⟨k, rfl⟩ | rfl)
      · exact ofReal_mem_complexification N₀ (B₀ k).2
      · exact i_mem_complexification N₀
  rw [hEq]
  refine IntermediateField.finiteDimensional_adjoin fun z hz => ?_
  rcases hz with ⟨k, rfl⟩ | rfl
  · exact (mem_EAlg_iff_isIntegral _).mp (mem_FAlg_of_mem_finiteDimensional N₀ (B₀ k).2)
  · exact (mem_EAlg_iff_isIntegral _).mp i_mem_EAlg

lemma two_le_finrank_complexification (N₀ : IntermediateField ℚ ℝ)
    [FiniteDimensional ℚ N₀] :
    2 ≤ Module.finrank ℚ (complexificationField N₀) := by
  let N := complexificationField N₀
  let v : Fin 2 → N := ![1, ⟨Complex.I, i_mem_complexification N₀⟩]
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hC : (c 0 : ℂ) + (c 1 : ℂ) * Complex.I = 0 := by
      have := congrArg (fun x : N => (x : ℂ)) hc
      simpa [Fin.sum_univ_two, v, Algebra.smul_def] using this
    have him := congrArg Complex.im hC
    simp only [Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, zero_add, Complex.zero_im,
      Complex.ratCast_re] at him
    have hc1 : c 1 = 0 :=
      Rat.cast_injective (by simpa using him : ((c 1 : ℚ) : ℝ) = ((0 : ℚ) : ℝ))
    have hre := congrArg Complex.re hC
    simp only [Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ratCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
    have hc0 : c 0 = 0 :=
      Rat.cast_injective (by simpa using hre : ((c 0 : ℚ) : ℝ) = ((0 : ℚ) : ℝ))
    fin_cases i <;> assumption
  have hle := hli.fintype_card_le_finrank
  simpa using hle

/-- Every element of `complexificationField N₀` has the form `a + i b` with `a, b ∈ N₀`. -/
lemma complexification_decomp (N₀ : IntermediateField ℚ ℝ) (z : complexificationField N₀) :
    ∃ a b : N₀, (z : ℂ) = (a : ℝ) + Complex.I * (b : ℝ) := by
  let S : Subfield ℂ :=
    { carrier := {w : ℂ | ∃ a b : N₀, w = (a : ℝ) + Complex.I * (b : ℝ)}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
        push_cast
        ring
      neg_mem' := by
        rintro _ ⟨a, b, rfl⟩
        refine ⟨-a, -b, ?_⟩
        push_cast
        ring
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
        push_cast
        ring_nf
        simp [Complex.I_sq]
        ring
      inv_mem' := by
        rintro _ ⟨a, b, rfl⟩
        by_cases h0 : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 0
        · have ha : (a : ℝ) = 0 := by nlinarith
          have hb : (b : ℝ) = 0 := by nlinarith
          refine ⟨0, 0, ?_⟩
          simp [ha, hb]
        · let denom : N₀ := a * a + b * b
          have hdenom : (denom : ℝ) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
            simp [denom, sq]
          refine ⟨a / denom, -b / denom, ?_⟩
          have hc : ((a : ℝ) : ℂ) + Complex.I * (b : ℝ) ≠ 0 := by
            intro h
            have hre := congrArg Complex.re h
            have him := congrArg Complex.im h
            simp at hre him
            exact h0 (by simp [hre, him])
          have h1 : (((a / denom : N₀) : ℝ) : ℂ) = (a : ℂ) / (denom : ℂ) := by simp
          have h2 : (((-b / denom : N₀) : ℝ) : ℂ) = -(b : ℂ) / (denom : ℂ) := by simp
          rw [h1, h2, inv_eq_one_div, div_eq_iff hc]
          have hc' : ((denom : ℝ) : ℂ) = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
            exact_mod_cast hdenom
          have h0' : ((denom : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdenom ▸ h0
          rw [hc'] at h0' ⊢
          field_simp [h0']
          linear_combination (b : ℂ) ^ 2 * Complex.I_sq }
  have hle : (complexificationField N₀).toSubfield ≤ S := by
    change (IntermediateField.adjoin ℚ _).toSubfield ≤ S
    intro w hw
    let S_if : IntermediateField ℚ ℂ :=
      { S with
        algebraMap_mem' := fun q => ⟨algebraMap ℚ N₀ q, 0, by simp⟩ }
    have hsub : complexificationField N₀ ≤ S_if := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro u (⟨x, hx, rfl⟩ | rfl)
      · exact ⟨⟨x, hx⟩, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    exact hsub hw
  exact hle z.2

/-- In `N`, `u(t)` as an element of `N` for `t : N₀`. -/
noncomputable def unitDirN (t : N₀) : complexificationField N₀ :=
  ⟨unitDirC (t : ℝ), unitDirC_mem_complexification N₀ t.2⟩

lemma unitDirN_mul_denom (t : N₀) :
    (1 - ⟨Complex.I, i_mem_complexification N₀⟩ *
      ⟨(t : ℝ), ofReal_mem_complexification N₀ t.2⟩) * unitDirN N₀ t =
    1 + ⟨Complex.I, i_mem_complexification N₀⟩ *
      ⟨(t : ℝ), ofReal_mem_complexification N₀ t.2⟩ := by
  apply Subtype.ext
  have hne : (1 : ℂ) - Complex.I * (t : ℝ) ≠ 0 := one_sub_I_mul_real_ne_zero (t : ℝ)
  change (1 - Complex.I * (t : ℝ)) * unitDirC (t : ℝ) = 1 + Complex.I * (t : ℝ)
  rw [unitDirC, mul_div_cancel₀ _ hne]

/-- For any `ℚ`-linear functional `ℓ : N →ₗ[ℚ] ℚ` and `ℚ`-basis `B₀` of `N₀`,
`ℓ (unitDirN t)` is a ratio of multivariate polynomials in the `B₀`-coordinates of `t`
with everywhere nonzero denominator. -/
lemma linearFunctional_unitDirN_poly [FiniteDimensional ℚ N₀]
    (ℓ : complexificationField N₀ →ₗ[ℚ] ℚ) :
    let m := Module.finrank ℚ N₀
    let B₀ := Module.finBasis ℚ N₀
    ∃ (D Q : MvPolynomial (Fin m) ℚ),
      (∀ x : Fin m → ℚ, D.eval x ≠ 0) ∧
      (∀ x : Fin m → ℚ,
        D.eval x * ℓ (unitDirN N₀ (∑ r, x r • B₀ r)) = Q.eval x) := by
  intro m B₀
  let N := complexificationField N₀
  let B := Module.finBasis ℚ N
  let d := Module.finrank ℚ N
  let iN : N := ⟨Complex.I, i_mem_complexification N₀⟩
  let eN : Fin m → N :=
    fun r => ⟨((B₀ r : N₀) : ℝ), ofReal_mem_complexification N₀ (B₀ r).2⟩
  let A_id : Matrix (Fin d) (Fin d) ℚ := LinearMap.toMatrix B B (LinearMap.id)
  let A_r : Fin m → Matrix (Fin d) (Fin d) ℚ := fun r =>
    LinearMap.toMatrix B B (LinearMap.mulLeft ℚ (iN * eN r))
  let M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin m) ℚ) :=
    Matrix.of fun i j =>
      MvPolynomial.C (A_id i j) - ∑ r : Fin m, MvPolynomial.X r * MvPolynomial.C (A_r r i j)
  let D : MvPolynomial (Fin m) ℚ := M.det
  let v_rhs : Fin d → MvPolynomial (Fin m) ℚ := fun i =>
    MvPolynomial.C (B.repr 1 i) +
      ∑ r : Fin m, MvPolynomial.X r * MvPolynomial.C (B.repr (iN * eN r) i)
  let adjv : Fin d → MvPolynomial (Fin m) ℚ := M.adjugate.mulVec v_rhs
  let Q : MvPolynomial (Fin m) ℚ := ∑ j : Fin d, adjv j * MvPolynomial.C (ℓ (B j))
  have hM_eq : ∀ x : Fin m → ℚ,
      let t : N₀ := ∑ r, x r • B₀ r
      let tN : N := ⟨(t : ℝ), ofReal_mem_complexification N₀ t.2⟩
      M.map (MvPolynomial.eval x) =
        LinearMap.toMatrix B B (LinearMap.mulLeft ℚ (1 - iN * tN)) := by
    intro x t tN
    have htN : tN = ∑ r, x r • eN r := by
      apply Subtype.ext
      change ((∑ r, x r • B₀ r : N₀) : ℝ) = ((∑ r, x r • eN r : N) : ℂ)
      simp only [AddSubmonoidClass.coe_finsetSum, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_ratCast, Algebra.smul_def, eN]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp
    have hlin : LinearMap.mulLeft ℚ (1 - iN * tN) =
        LinearMap.id - ∑ r : Fin m, x r • LinearMap.mulLeft ℚ (iN * eN r) := by
      ext y
      simp only [LinearMap.mulLeft_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, htN, Finset.mul_sum]
      rw [sub_mul, one_mul, Finset.sum_mul]
      simp only [mul_smul_comm, smul_mul_assoc]
    rw [hlin, map_sub, map_sum]
    ext i j
    simp [M, A_id, A_r, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨D, Q, ?_, ?_⟩
  · intro x
    let t : N₀ := ∑ r, x r • B₀ r
    let tN : N := ⟨(t : ℝ), ofReal_mem_complexification N₀ t.2⟩
    let z : N := 1 - iN * tN
    have hz0 : z ≠ 0 := by
      intro h0
      have := congrArg (fun w : N => (w : ℂ)) h0
      exact one_sub_I_mul_real_ne_zero (t : ℝ) this
    let f : N →ₗ[ℚ] N := LinearMap.mulLeft ℚ z
    have hf_bij : Function.Bijective f := by
      refine ⟨fun a b hab => mul_left_cancel₀ hz0 hab, fun b => ⟨z⁻¹ * b, ?_⟩⟩
      change z * (z⁻¹ * b) = b
      rw [← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
    have hdet_ne : (LinearMap.toMatrix B B f).det ≠ 0 := by
      rw [LinearMap.det_toMatrix]
      have hmul : LinearMap.det f *
          LinearMap.det (LinearEquiv.ofBijective f hf_bij).symm.toLinearMap = 1 := by
        rw [← LinearMap.det_comp]
        have hcomp : f.comp (LinearEquiv.ofBijective f hf_bij).symm.toLinearMap = LinearMap.id := by
          ext y
          simp
        rw [hcomp, LinearMap.det_id]
      exact left_ne_zero_of_mul_eq_one hmul
    have hDeval : D.eval x = (M.map (MvPolynomial.eval x)).det := by
      simp [D, RingHom.map_det]
    rw [hDeval, hM_eq x]
    exact hdet_ne
  · intro x
    let t : N₀ := ∑ r, x r • B₀ r
    let tN : N := ⟨(t : ℝ), ofReal_mem_complexification N₀ t.2⟩
    let M_eval := M.map (MvPolynomial.eval x)
    have htN : tN = ∑ r, x r • eN r := by
      apply Subtype.ext
      change ((∑ r, x r • B₀ r : N₀) : ℝ) = ((∑ r, x r • eN r : N) : ℂ)
      simp only [AddSubmonoidClass.coe_finsetSum, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_ratCast, Algebra.smul_def, eN]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp
    have hmul : M_eval.mulVec (B.repr (unitDirN N₀ t)) =
        fun i => (v_rhs i).eval x := by
      dsimp only [M_eval]
      rw [hM_eq x, LinearMap.toMatrix_mulVec_repr]
      simp only [LinearMap.mulLeft_apply]
      rw [unitDirN_mul_denom N₀ t]
      change ⇑(B.repr (1 + iN * tN)) = _
      rw [htN, Finset.mul_sum]
      ext i
      simp only [map_add, map_sum, map_smul, Finsupp.coe_add, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        v_rhs, MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.eval_sum,
        MvPolynomial.eval_mul, MvPolynomial.eval_X]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Algebra.mul_smul_comm]
      simp [mul_comm]
    have hadj : M_eval.adjugate.mulVec (fun i => (v_rhs i).eval x) =
        D.eval x • B.repr (unitDirN N₀ t) := by
      rw [← hmul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      congr 1
      simp [D, M_eval, RingHom.map_det]
    have hQeval : Q.eval x =
        ∑ j : Fin d, (M_eval.adjugate.mulVec (fun i => (v_rhs i).eval x)) j * ℓ (B j) := by
      simp only [Q, adjv, map_sum, map_mul, MvPolynomial.eval_C]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hadj_map : M_eval.adjugate = M.adjugate.map (MvPolynomial.eval x) := by
        simpa [M_eval] using (RingHom.map_adjugate (MvPolynomial.eval x) M).symm
      simp only [Matrix.mulVec, dotProduct, hadj_map, Matrix.map_apply, map_sum, map_mul]
    rw [hQeval, hadj]
    have hsum : ℓ (unitDirN N₀ t) = ∑ j : Fin d, B.repr (unitDirN N₀ t) j * ℓ (B j) := by
      conv_lhs => rw [← B.sum_repr (unitDirN N₀ t)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Any nonzero `ℚ`-linear functional on `N` is nonzero on some `unitDirN N₀ t`. -/
lemma exists_linearFunctional_ne_zero_of_unitDir [FiniteDimensional ℚ N₀]
    (ℓ : complexificationField N₀ →ₗ[ℚ] ℚ) (hℓ : ℓ ≠ 0) :
    ∃ t : N₀, ℓ (unitDirN N₀ t) ≠ 0 := by
  by_contra hzero
  push Not at hzero
  let N := complexificationField N₀
  let B := Module.finBasis ℚ N
  let d := Module.finrank ℚ N
  let iN : N := ⟨Complex.I, i_mem_complexification N₀⟩
  have hiN_sq : iN * iN = -1 := by
    apply Subtype.ext
    change Complex.I * Complex.I = (-1 : ℂ)
    exact Complex.I_mul_I
  have hsq : ∀ a : N₀,
      let aN : N := ⟨(a : ℝ), ofReal_mem_complexification N₀ a.2⟩
      ℓ 1 = 0 ∧ ℓ (iN * aN) = 0 ∧ ℓ (aN * aN) = 0 := by
    intro a aN
    let A_id : Matrix (Fin d) (Fin d) ℚ := LinearMap.toMatrix B B LinearMap.id
    let A_ia : Matrix (Fin d) (Fin d) ℚ :=
      LinearMap.toMatrix B B (LinearMap.mulLeft ℚ (iN * aN))
    let M₁ : Matrix (Fin d) (Fin d) (Polynomial ℚ) :=
      Matrix.of fun i j => Polynomial.C (A_id i j) - Polynomial.X * Polynomial.C (A_ia i j)
    let D₁ : Polynomial ℚ := M₁.det
    let c_rhs : Fin d → ℚ := fun i => B.repr (-2 • (iN * (aN * (aN * aN)))) i
    let adj_c : Fin d → Polynomial ℚ := M₁.adjugate.mulVec (fun i => Polynomial.C (c_rhs i))
    let R₁ : Polynomial ℚ := ∑ j : Fin d, adj_c j * Polynomial.C (ℓ (B j))
    let P₁ : Polynomial ℚ :=
      Polynomial.C (ℓ 1) +
        Polynomial.C (2 * ℓ (iN * aN)) * Polynomial.X -
        Polynomial.C (2 * ℓ (aN * aN)) * Polynomial.X ^ 2
    have hD₁_zero : D₁.coeff 0 = 1 := by
      have hev : D₁.eval 0 = 1 := by
        have hmap : M₁.map (Polynomial.evalRingHom 0) = A_id := by
          ext i j
          simp [M₁]
        have hdet : D₁.eval 0 = (M₁.map (Polynomial.evalRingHom 0)).det := by
          simpa [D₁] using RingHom.map_det (Polynomial.evalRingHom 0) M₁
        rw [hdet, hmap]
        simp [A_id]
      simpa [Polynomial.coeff_zero_eq_eval_zero] using hev
    have hpoly_eval : ∀ h : ℚ,
        (- D₁ * P₁).eval h = (Polynomial.X ^ 3 * R₁).eval h := by
      intro h
      let w : N := unitDirN N₀ (h • a)
      let p : N := 1 + (2 * h) • (iN * aN) - (2 * h ^ 2) • (aN * aN)
      let haN : N := ⟨((h • a : N₀) : ℝ), ofReal_mem_complexification N₀ (h • a).2⟩
      have hhaN : haN = h • aN := by
        apply Subtype.ext
        change ((h • a : N₀) : ℝ) = ((h • aN : N) : ℂ)
        simp [IntermediateField.coe_smul, Algebra.smul_def, aN]
      have hmul_w : (1 - h • (iN * aN)) * w = 1 + h • (iN * aN) := by
        have h1 := unitDirN_mul_denom N₀ (h • a)
        change (1 - iN * haN) * w = 1 + iN * haN at h1
        rwa [hhaN, mul_smul_comm] at h1
      have hdiff_mul : (1 - h • (iN * aN)) * (w - p) =
          h ^ 3 • (-2 • (iN * (aN * (aN * aN)))) := by
        rw [mul_sub, hmul_w]
        simp only [p, mul_add, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc,
          mul_smul_comm]
        have h_ia_sq : (iN * aN) * (iN * aN) = -(aN * aN) := by
          calc (iN * aN) * (iN * aN) = (iN * iN) * (aN * aN) := by ring
            _ = (-1) * (aN * aN) := by rw [hiN_sq]
            _ = -(aN * aN) := by ring
        have h_ia_a2 : (iN * aN) * (aN * aN) = iN * (aN * (aN * aN)) := by ring
        rw [h_ia_sq, h_ia_a2]
        module
      let Mh := M₁.map (Polynomial.evalRingHom h)
      have hMh : Mh = LinearMap.toMatrix B B (LinearMap.mulLeft ℚ (1 - h • (iN * aN))) := by
        have hlin : LinearMap.mulLeft ℚ (1 - h • (iN * aN)) =
            LinearMap.id - h • LinearMap.mulLeft ℚ (iN * aN) := by
          ext y
          simp only [LinearMap.mulLeft_apply, LinearMap.sub_apply, LinearMap.id_apply,
            LinearMap.smul_apply, sub_mul, one_mul, smul_mul_assoc]
        rw [hlin, map_sub, map_smul]
        ext i j
        simp only [Mh, M₁, A_id, A_ia, Matrix.map_apply, Matrix.of_apply,
          Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hvec : Mh.mulVec (B.repr (w - p)) = h ^ 3 • c_rhs := by
        rw [hMh, LinearMap.toMatrix_mulVec_repr]
        simp only [LinearMap.mulLeft_apply]
        rw [hdiff_mul, map_smul]
        rfl
      have hadj : Mh.adjugate.mulVec (h ^ 3 • c_rhs) = D₁.eval h • B.repr (w - p) := by
        dsimp only [Mh] at *
        rw [← hvec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec]
        congr 1
        simpa [D₁] using (RingHom.map_det (Polynomial.evalRingHom h) M₁).symm
      have hR_eval : (Polynomial.X ^ 3 * R₁).eval h =
          D₁.eval h * ℓ (w - p) := by
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, R₁,
          Polynomial.eval_finsetSum, Polynomial.eval_C]
        have hadj_map : Mh.adjugate = M₁.adjugate.map (Polynomial.evalRingHom h) :=
          (RingHom.map_adjugate (Polynomial.evalRingHom h) M₁).symm
        have hsum_adj : ∑ j : Fin d, (adj_c j).eval h * ℓ (B j) =
            ∑ j : Fin d, (Mh.adjugate.mulVec c_rhs) j * ℓ (B j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          simp only [adj_c, Matrix.mulVec, dotProduct, hadj_map, Matrix.map_apply,
            Polynomial.coe_evalRingHom, Polynomial.eval_finsetSum, Polynomial.eval_mul,
            Polynomial.eval_C]
        rw [hsum_adj]
        have hpull : h ^ 3 * ∑ j : Fin d, (Mh.adjugate.mulVec c_rhs) j * ℓ (B j) =
            ∑ j : Fin d, (Mh.adjugate.mulVec (h ^ 3 • c_rhs)) j * ℓ (B j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [hpull, hadj]
        have hℓ_wp : ℓ (w - p) = ∑ j : Fin d, B.repr (w - p) j * ℓ (B j) := by
          conv_lhs => rw [← B.sum_repr (w - p)]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul]
        rw [hℓ_wp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
      have hw0 : ℓ w = 0 := hzero (h • a)
      have hp_eval : ℓ p = P₁.eval h := by
        simp only [p, map_sub, map_add, map_smul, smul_eq_mul, P₁, Polynomial.eval_sub,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_pow]
        ring
      rw [hR_eval, map_sub, hw0, zero_sub, mul_neg, hp_eval]
      simp [Polynomial.eval_neg, Polynomial.eval_mul]
    have hpoly : - D₁ * P₁ = Polynomial.X ^ 3 * R₁ := by
      apply Polynomial.funext
      intro h
      exact hpoly_eval h

    have hc0 : P₁.coeff 0 = 0 := by
      have := congrArg (fun q : Polynomial ℚ => q.coeff 0) hpoly
      simp [Polynomial.coeff_mul, hD₁_zero] at this
      exact this
    have hc1 : P₁.coeff 1 = 0 := by
      have := congrArg (fun q : Polynomial ℚ => q.coeff 1) hpoly
      simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, hD₁_zero, hc0] at this
      exact this
    have hc2 : P₁.coeff 2 = 0 := by
      have := congrArg (fun q : Polynomial ℚ => q.coeff 2) hpoly
      simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, hD₁_zero, hc0, hc1] at this
      exact this
    have hℓ1 : ℓ 1 = 0 := by simpa [P₁] using hc0
    have hℓia : ℓ (iN * aN) = 0 := by
      simp [P₁, mul_assoc, Polynomial.coeff_C_mul_X_pow] at hc1
      linarith
    have hℓa2 : ℓ (aN * aN) = 0 := by
      simp [P₁, mul_assoc, Polynomial.coeff_C_mul_X_pow] at hc2
      linarith
    exact ⟨hℓ1, hℓia, hℓa2⟩
  apply hℓ
  ext z
  obtain ⟨a, b, hz⟩ := complexification_decomp N₀ z
  let aN : N := ⟨(a : ℝ), ofReal_mem_complexification N₀ a.2⟩
  let bN : N := ⟨(b : ℝ), ofReal_mem_complexification N₀ b.2⟩
  have hzN : z = aN + iN * bN := Subtype.ext hz
  have hℓ_real : ∀ c : N₀, ℓ ⟨(c : ℝ), ofReal_mem_complexification N₀ c.2⟩ = 0 := by
    intro c
    let cN : N := ⟨(c : ℝ), ofReal_mem_complexification N₀ c.2⟩
    have h4 : (4 : ℚ) • cN = (cN + 1) * (cN + 1) - (cN - 1) * (cN - 1) := by
      rw [Rat.smul_def]
      ring
    have hc1_sq := (hsq (c + 1)).2.2
    have hcm1_sq := (hsq (c - 1)).2.2
    have hc1_eq : (⟨((c + 1 : N₀) : ℝ), ofReal_mem_complexification N₀ (c + 1).2⟩ : N) =
        cN + 1 := Subtype.ext (by simp [cN])
    have hcm1_eq : (⟨((c - 1 : N₀) : ℝ), ofReal_mem_complexification N₀ (c - 1).2⟩ : N) =
        cN - 1 := Subtype.ext (by simp [cN])
    rw [hc1_eq] at hc1_sq
    rw [hcm1_eq] at hcm1_sq
    have h4ℓ : (4 : ℚ) * ℓ cN = 0 := by
      rw [← smul_eq_mul, ← map_smul, h4, map_sub, hc1_sq, hcm1_sq, sub_zero]
    linarith
  rw [hzN, map_add, hℓ_real a, (hsq b).2.1, add_zero, LinearMap.zero_apply]

lemma exists_unitDir_not_mem_subspaces [FiniteDimensional ℚ N₀]
    (W : Finset (Submodule ℚ (complexificationField N₀)))
    (hW : ∀ w ∈ W, w ≠ ⊤) :
    ∃ t : N₀, ∀ w ∈ W, unitDirN N₀ t ∉ w := by
  classical
  let N := complexificationField N₀
  let m := Module.finrank ℚ N₀
  let B₀ := Module.finBasis ℚ N₀
  have hfunc : ∀ w : Submodule ℚ N, w ≠ ⊤ →
      ∃ ℓ : N →ₗ[ℚ] ℚ, ℓ ≠ 0 ∧ ∀ z ∈ w, ℓ z = 0 := by
    intro w hw
    have hnt : Nontrivial (N ⧸ w) := Submodule.Quotient.nontrivial_iff.mpr hw
    have hpos : 0 < Module.finrank ℚ (N ⧸ w) := Module.finrank_pos
    let Bq := Module.finBasis ℚ (N ⧸ w)
    let φ : (N ⧸ w) →ₗ[ℚ] ℚ := Bq.coord ⟨0, hpos⟩
    let ℓ : N →ₗ[ℚ] ℚ := φ.comp w.mkQ
    refine ⟨ℓ, ?_, fun z hz => ?_⟩
    · intro h0
      obtain ⟨z₀, hz₀⟩ := Submodule.Quotient.mk_surjective w (Bq ⟨0, hpos⟩)
      have h1 : ℓ z₀ = 0 := by simp [h0]
      have h2 : ℓ z₀ = 1 := by
        simp [ℓ, φ, LinearMap.comp_apply, Submodule.mkQ_apply, hz₀, Module.Basis.coord_apply,
          Bq.repr_self]
      linarith
    · simp [ℓ, (Submodule.Quotient.mk_eq_zero w).mpr hz]
  choose ℓ hℓ_ne hℓ_vanish using fun w (hw : w ∈ W) => hfunc w (hW w hw)
  have hpoly_w : ∀ w (hw : w ∈ W),
      ∃ Q : MvPolynomial (Fin m) ℚ, Q ≠ 0 ∧
        ∀ x : Fin m → ℚ,
          ℓ w hw (unitDirN N₀ (∑ r, x r • B₀ r)) = 0 → Q.eval x = 0 := by
    intro w hw
    obtain ⟨D, Q, hD, hDQ⟩ := linearFunctional_unitDirN_poly N₀ (ℓ w hw)
    refine ⟨Q, ?_, fun x hx => ?_⟩
    · obtain ⟨t, ht⟩ :=
        exists_linearFunctional_ne_zero_of_unitDir N₀ (ℓ w hw) (hℓ_ne w hw)
      let x : Fin m → ℚ := fun r => B₀.repr t r
      have htx : ∑ r, x r • B₀ r = t := B₀.sum_repr t
      intro hQ0
      have h0 : Q.eval x = 0 := by simp [hQ0]
      rw [← hDQ x, htx] at h0
      exact (mul_ne_zero (hD x) ht) h0
    · rw [← hDQ x, hx, mul_zero]
  choose Qw hQw_ne hQw_vanish using hpoly_w
  let P : MvPolynomial (Fin m) ℚ := ∏ w ∈ W.attach, Qw w.1 w.2
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ => hQw_ne w.1 w.2
  obtain ⟨x, hx⟩ := mvPolynomial_exists_eval_ne_zero P hP_ne
  refine ⟨∑ r, x r • B₀ r, fun w hw hmem => ?_⟩
  have hQ_ne : (Qw w hw).eval x ≠ 0 := by
    intro h0
    apply hx
    simp only [P, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_attach W ⟨w, hw⟩) h0
  exact hQ_ne (hQw_vanish w hw x (hℓ_vanish w hw _ hmem))

/-- **Lemma 4.2**: For any finite-dimensional `N₀ ⊆ ℝ` over `ℚ` and `N = N₀(i) ⊆ ℂ` of
degree `d₀ = [N : ℚ]`, for every `L : ℕ` there exists `S : Finset KAlg` of size `L` contained
in `N` such that every subset of `S` of size at most `d₀` is `ℚ`-linearly independent. -/
theorem lemma_4_2 [FiniteDimensional ℚ N₀] (L : ℕ) :
    ∃ S : Finset KAlg,
      S.card = L ∧
      (∀ u ∈ S, (u : ℂ) ∈ complexificationField N₀) ∧
      (∀ T ⊆ S, T.card ≤ Module.finrank ℚ (complexificationField N₀) →
        LinearIndependent ℚ (fun u : T => (u : ℂ))) := by
  classical
  let N := complexificationField N₀
  let d₀ := Module.finrank ℚ N
  have hd₀ : 2 ≤ d₀ := two_le_finrank_complexification N₀
  induction L with
  | zero =>
    refine ⟨∅, rfl, by simp, fun T hT _ => ?_⟩
    rw [Finset.subset_empty.mp hT]
    exact linearIndependent_empty_type
  | succ L ih =>
    obtain ⟨S, hScard, hSN, hSli⟩ := ih
    let toN : KAlg → N := fun u =>
      if hu : (u : ℂ) ∈ N then ⟨(u : ℂ), hu⟩ else 0
    let bad : Finset (Submodule ℚ N) :=
      (S.powerset.filter (fun T => T.card < d₀)).image
        (fun (T : Finset KAlg) => Submodule.span ℚ (toN '' (T : Set KAlg)))
    have hbad : ∀ w ∈ bad, w ≠ ⊤ := by
      intro w hw
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_filter] at hT
      intro htop
      have hrank : Module.finrank ℚ (Submodule.span ℚ (toN '' (T : Set KAlg))) ≤ T.card := by
        have hset : (toN '' (T : Set KAlg)).toFinset = T.image toN := by
          ext x
          simp
        calc Module.finrank ℚ (Submodule.span ℚ (toN '' (T : Set KAlg)))
            ≤ (toN '' (T : Set KAlg)).toFinset.card := finrank_span_le_card _
          _ = (T.image toN).card := by rw [hset]
          _ ≤ T.card := Finset.card_image_le
      have htop_rank : Module.finrank ℚ (Submodule.span ℚ (toN '' (T : Set KAlg))) = d₀ := by
        rw [htop]
        exact finrank_top ℚ N
      omega
    obtain ⟨t, ht⟩ := exists_unitDir_not_mem_subspaces N₀ bad hbad
    let u : KAlg := unitDirKAlg (mem_FAlg_of_mem_finiteDimensional N₀ t.2)
    have huN : (u : ℂ) ∈ N := unitDirC_mem_complexification N₀ t.2
    have hu_not_mem : u ∉ S := by
      intro huS
      let T : Finset KAlg := {u}
      have hT_mem : T ∈ S.powerset.filter (fun T => T.card < d₀) := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        have hT1 : T.card = 1 := Finset.card_singleton u
        exact ⟨Finset.singleton_subset_iff.mpr huS, by omega⟩
      have hspan_mem : Submodule.span ℚ (toN '' (T : Set KAlg)) ∈ bad :=
        Finset.mem_image_of_mem _ hT_mem
      apply ht _ hspan_mem
      apply Submodule.subset_span
      refine ⟨u, Finset.mem_singleton_self u, ?_⟩
      change toN u = unitDirN N₀ t
      apply Subtype.ext
      dsimp [toN]
      rw [dite_eq_left huN]
      rfl
    refine ⟨insert u S, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hu_not_mem, hScard]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact huN
      · exact hSN x hxS
    · intro T hT hTcard
      by_cases huT : u ∈ T
      · let T' := T.erase u
        have hT'_sub : T' ⊆ S := by
          intro x hx
          have hxT := Finset.mem_of_mem_erase hx
          rcases Finset.mem_insert.mp (hT hxT) with rfl | hxS
          · exact absurd hx (Finset.notMem_erase u T)
          · exact hxS
        have hT'_card : T'.card < d₀ := by
          have h1 : T'.card + 1 = T.card := Finset.card_erase_add_one huT
          change T.card ≤ d₀ at hTcard
          omega
        have hT'_li : LinearIndependent ℚ (fun x : T' => (x : ℂ)) :=
          hSli T' hT'_sub (le_of_lt hT'_card)
        have hT'_mem_bad : Submodule.span ℚ (toN '' (T' : Set KAlg)) ∈ bad := by
          refine Finset.mem_image_of_mem _ ?_
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨hT'_sub, hT'_card⟩
        have hu_notin_span :
            (u : ℂ) ∉ Submodule.span ℚ (Set.range (fun x : T' => (x : ℂ))) := by
          intro hmem
          apply ht _ hT'_mem_bad
          have hu_eq : unitDirN N₀ t = toN u := by
            apply Subtype.ext
            dsimp [toN]
            rw [dite_eq_left huN]
            rfl
          rw [hu_eq]
          have hspan_img : Submodule.map (Submodule.subtype (N.toSubmodule))
              (Submodule.span ℚ (toN '' (T' : Set KAlg))) =
              Submodule.span ℚ (Set.range (fun x : T' => (x : ℂ))) := by
            rw [Submodule.map_span]
            congr 1
            ext z
            simp only [Set.mem_image, SetLike.mem_coe, Set.mem_range]
            constructor
            · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
              exact ⟨⟨x, hx⟩, by dsimp [toN]; rw [dite_eq_left (hSN x (hT'_sub hx))]; rfl⟩
            · rintro ⟨⟨x, hx⟩, rfl⟩
              exact ⟨toN x, ⟨x, hx, rfl⟩, by dsimp [toN]; rw [dite_eq_left (hSN x (hT'_sub hx))]; rfl⟩
          have hmem' : Submodule.subtype (N.toSubmodule) (toN u) ∈
              Submodule.span ℚ (Set.range (fun x : T' => (x : ℂ))) := by
            dsimp [toN]
            rw [dite_eq_left huN]
            exact hmem
          rw [← hspan_img] at hmem'
          obtain ⟨y, hy, hy_eq⟩ := hmem'
          have : y = toN u := Subtype.ext hy_eq
          rwa [← this]
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hc_split : c ⟨u, huT⟩ • (u : ℂ) +
            ∑ x : T', c ⟨x.1, Finset.mem_of_mem_erase x.2⟩ • (x : ℂ) = 0 := by
          have hT_eq : T = insert u T' := (Finset.insert_erase huT).symm
          let g : KAlg → ℂ := fun y => if hy : y ∈ T then c ⟨y, hy⟩ • (y : ℂ) else 0
          have hsum := Finset.sum_insert (s := T') (a := u) (f := g) (Finset.notMem_erase u T)
          have hlhs : ∑ x : T, c x • (x : ℂ) = ∑ y ∈ T, g y := by
            rw [← Finset.sum_coe_sort T]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [g, x.2]
          have hrhs : ∑ x : T', c ⟨x.1, Finset.mem_of_mem_erase x.2⟩ • (x : ℂ) =
              ∑ y ∈ T', g y := by
            rw [← Finset.sum_coe_sort T']
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [g, Finset.mem_of_mem_erase x.2]
          rw [hrhs]
          have heq_sum :
              c ⟨u, huT⟩ • (u : ℂ) + ∑ y ∈ T', g y = ∑ x : T, c x • (x : ℂ) := by
            rw [hlhs]
            conv_rhs => rw [hT_eq]
            rw [hsum]
            simp [g, huT]
          rw [heq_sum, hc]
        have hcu : c ⟨u, huT⟩ = 0 := by
          by_contra h0
          have hmem : (u : ℂ) ∈ Submodule.span ℚ (Set.range (fun x : T' => (x : ℂ))) := by
            have hu_eq : (u : ℂ) = (-(c ⟨u, huT⟩)⁻¹) •
                ∑ x : T', c ⟨x.1, Finset.mem_of_mem_erase x.2⟩ • (x : ℂ) := by
              have h1 : (c ⟨u, huT⟩) • (u : ℂ) =
                  -∑ x : T', c ⟨x.1, Finset.mem_of_mem_erase x.2⟩ • (x : ℂ) :=
                eq_neg_of_add_eq_zero_left hc_split
              have h2 := congrArg (fun z : ℂ => (c ⟨u, huT⟩)⁻¹ • z) h1
              simpa [smul_smul, inv_mul_cancel₀ h0, neg_smul, smul_neg] using h2
            rw [hu_eq]
            refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => ?_)
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
          exact hu_notin_span (by simpa using hmem)
        rw [hcu, zero_smul, zero_add] at hc_split
        have hli' := Fintype.linearIndependent_iff.mp hT'_li _ hc_split
        by_cases hi : i.1 = u
        · have : i = ⟨u, huT⟩ := Subtype.ext hi
          rwa [this]
        · exact hli' ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩
      · have hT_sub : T ⊆ S := by
          intro x hx
          rcases Finset.mem_insert.mp (hT hx) with rfl | hxS
          · exact absurd hx huT
          · exact hxS
        exact hSli T hT_sub hTcard

end Lemma42

/-! ### 4. Section 4.4: Integer combinations below a fixed cap (Lemma 4.3) -/

section Lemma43

/-- Unique representative of `x` modulo `p ℤ` in `[0, p)`. -/
noncomputable def rho (p x : ℝ) : ℝ := x - p * ⌊x / p⌋

lemma rho_nonneg {p : ℝ} (hp : 0 < p) (x : ℝ) : 0 ≤ rho p x := by
  have h1 : (⌊x / p⌋ : ℝ) ≤ x / p := Int.floor_le (x / p)
  have h2 : p * ⌊x / p⌋ ≤ x := (le_div_iff₀ hp).mp h1 |> fun h => by linarith
  unfold rho
  linarith

lemma rho_lt {p : ℝ} (hp : 0 < p) (x : ℝ) : rho p x < p := by
  have h1 : x / p < (⌊x / p⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / p)
  have h2 : x < p * (⌊x / p⌋ + 1) := (div_lt_iff₀ hp).mp h1 |> fun h => by linarith
  unfold rho
  linarith

lemma rho_eq_self {p x : ℝ} (hp : 0 < p) (hx0 : 0 ≤ x) (hxp : x < p) : rho p x = x := by
  have hfl : ⌊x / p⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hx0 hp.le, (div_lt_one hp).mpr hxp⟩
  simp [rho, hfl]

lemma rho_mem_FAlg {p x : ℝ} (hp : p ∈ FAlg) (hx : x ∈ FAlg) : rho p x ∈ FAlg :=
  FAlg.sub_mem hx (FAlg.mul_mem hp (rat_mem_FAlg ⌊x / p⌋))

lemma rho_add_rho {p : ℝ} (hp : 0 < p) (x y : ℝ) :
    rho p (x + y) = rho p (rho p x + rho p y) := by
  have hdiff : (x + y) - (rho p x + rho p y) = p * ((⌊x / p⌋ + ⌊y / p⌋ : ℤ) : ℝ) := by
    simp only [rho, Int.cast_add]
    ring
  have hdiv :
      (x + y) / p = (rho p x + rho p y) / p + ((⌊x / p⌋ + ⌊y / p⌋ : ℤ) : ℝ) := by
    rw [← sub_eq_iff_eq_add', ← sub_div, hdiff, mul_div_cancel_left₀ _ hp.ne']
  have hfl : ⌊(x + y) / p⌋ = ⌊(rho p x + rho p y) / p⌋ + (⌊x / p⌋ + ⌊y / p⌋) := by
    rw [hdiv, Int.floor_add_intCast]
  conv_lhs => unfold rho; rw [hfl]
  simp only [rho]
  push_cast
  ring

private lemma w_rho_add_le
    (w : ℝ → ℝ≥0∞)
    (hw0 : w 0 = 0)
    (hw_sub :
      ∀ A B : ℝ, A ∈ FAlg → B ∈ FAlg → 0 ≤ A → 0 ≤ B → w |A - B| ≤ w A + w B)
    {p : ℝ} (hp_mem : p ∈ FAlg) (hp_pos : 0 < p) {H : ℝ≥0∞} (hw_p : w p ≤ H)
    {a b : ℝ} (ha_mem : a ∈ FAlg) (ha0 : 0 ≤ a) (hap : a < p)
    (hb_mem : b ∈ FAlg) (hb0 : 0 ≤ b) (hbp : b < p) :
    w (rho p (a + b)) ≤ w a + w b + 2 * H := by
  rcases lt_trichotomy (a + b) p with hlt | heq | hgt
  · rw [rho_eq_self hp_pos (add_nonneg ha0 hb0) hlt]
    have hpa_mem : p - a ∈ FAlg := FAlg.sub_mem hp_mem ha_mem
    have hpa0 : 0 ≤ p - a := by linarith
    have hpab_mem : (p - a) - b ∈ FAlg := FAlg.sub_mem hpa_mem hb_mem
    have hpab0 : 0 ≤ (p - a) - b := by linarith
    have h1 : w (a + b) = w |p - ((p - a) - b)| := by
      rw [abs_of_nonneg (by linarith)]
      ring_nf
    have h2 : w ((p - a) - b) = w |(p - a) - b| := by rw [abs_of_nonneg hpab0]
    have h3 : w (p - a) = w |p - a| := by rw [abs_of_nonneg hpa0]
    calc w (a + b)
        = w |p - ((p - a) - b)| := h1
      _ ≤ w p + w ((p - a) - b) := hw_sub p ((p - a) - b) hp_mem hpab_mem hp_pos.le hpab0
      _ = w p + w |(p - a) - b| := by rw [h2]
      _ ≤ w p + (w (p - a) + w b) := by
        gcongr; exact hw_sub (p - a) b hpa_mem hb_mem hpa0 hb0
      _ = w p + (w |p - a| + w b) := by rw [h3]
      _ ≤ w p + (w p + w a + w b) := by
        gcongr; exact hw_sub p a hp_mem ha_mem hp_pos.le ha0
      _ ≤ H + (H + w a + w b) := by gcongr
      _ = w a + w b + 2 * H := by ring
  · have hrho0 : rho p (a + b) = 0 := by simp [rho, heq, hp_pos.ne']
    rw [hrho0, hw0]
    exact zero_le
  · have hfl : ⌊(a + b) / p⌋ = 1 := by
      apply Int.floor_eq_iff.mpr
      constructor
      · norm_num; exact (one_le_div hp_pos).mpr hgt.le
      · norm_num; exact (div_lt_iff₀ hp_pos).mpr (by linarith)
    have hrho : rho p (a + b) = a - (p - b) := by
      simp [rho, hfl]
      ring
    have hpb_mem : p - b ∈ FAlg := FAlg.sub_mem hp_mem hb_mem
    have hpb0 : 0 ≤ p - b := by linarith
    have hpos : 0 ≤ a - (p - b) := by linarith
    rw [hrho, ← abs_of_nonneg hpos]
    calc w |a - (p - b)|
        ≤ w a + w (p - b) := hw_sub a (p - b) ha_mem hpb_mem ha0 hpb0
      _ = w a + w |p - b| := by rw [abs_of_nonneg hpb0]
      _ ≤ w a + (w p + w b) := by
        gcongr; exact hw_sub p b hp_mem hb_mem hp_pos.le hb0
      _ ≤ w a + (H + w b) := by gcongr
      _ ≤ w a + w b + 2 * H := by
        calc w a + (H + w b) = w a + w b + 1 * H := by ring
          _ ≤ w a + w b + 2 * H := by gcongr; norm_num

private lemma w_rho_signed_le
    (w : ℝ → ℝ≥0∞)
    (hw0 : w 0 = 0)
    (hw_sub :
      ∀ A B : ℝ, A ∈ FAlg → B ∈ FAlg → 0 ≤ A → 0 ≤ B → w |A - B| ≤ w A + w B)
    {p : ℝ} (hp_mem : p ∈ FAlg) (hp_pos : 0 < p) {H : ℝ≥0∞} (hw_p : w p ≤ H)
    {x : ℝ} (hx_mem : x ∈ FAlg) (hx0 : 0 ≤ x) (hxp : x ≤ p) (hw_x : w x ≤ H)
    (sgn : Bool) :
    w (rho p (if sgn then x else -x)) ≤ 2 * H := by
  cases sgn
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases eq_or_lt_of_le hx0 with hx_zero | hx_pos
    · have h0 : rho p (-x) = 0 := by simp [← hx_zero, rho]
      rw [h0, hw0]
      exact zero_le
    · rcases eq_or_lt_of_le hxp with hx_eq | hx_lt
      · have hfl : ⌊-x / p⌋ = -1 := by
          rw [hx_eq, neg_div, div_self hp_pos.ne']
          norm_num
        have h0 : rho p (-x) = 0 := by
          simp only [rho, hx_eq, neg_div, div_self hp_pos.ne']
          norm_num
        rw [h0, hw0]
        exact zero_le
      · have hfl : ⌊-x / p⌋ = -1 := by
          apply Int.floor_eq_iff.mpr
          constructor
          · norm_num; exact (le_div_iff₀ hp_pos).mpr (by linarith)
          · norm_num; exact (div_lt_iff₀ hp_pos).mpr (by linarith)
        have hrho : rho p (-x) = p - x := by simp [rho, hfl]; ring
        rw [hrho, ← abs_of_nonneg (by linarith : 0 ≤ p - x)]
        calc w |p - x| ≤ w p + w x := hw_sub p x hp_mem hx_mem hp_pos.le hx0
          _ ≤ H + H := add_le_add hw_p hw_x
          _ = 2 * H := (two_mul H).symm
  · simp only [↓reduceIte]
    rcases eq_or_lt_of_le hxp with hx_eq | hx_lt
    · have h0 : rho p x = 0 := by simp [rho, hx_eq, hp_pos.ne']
      rw [h0, hw0]
      exact zero_le
    · rw [rho_eq_self hp_pos hx0 hx_lt]
      calc w x ≤ H := hw_x
        _ = 1 * H := (one_mul H).symm
        _ ≤ 2 * H := by gcongr; norm_num

/-- **Lemma 4.3**: If `w : ℝ → ℝ≥0∞` satisfies `w 0 = 0` and `w |A - B| ≤ w A + w B` on
`FAlg≥0`, and `p₁, ..., p_q ∈ FAlg≥0` satisfy `p = max_j p_j > 0` and `w(p_j) ≤ H`,
then any integer combination `z = ∑ j, a_j p_j ∈ [0, p)` with `∑ j, |a_j| ≤ M` satisfies
`w(z) ≤ 4 M H`. -/
theorem lemma_4_3
    (w : ℝ → ℝ≥0∞)
    (hw0 : w 0 = 0)
    (hw_sub :
      ∀ A B : ℝ, A ∈ FAlg → B ∈ FAlg → 0 ≤ A → 0 ≤ B → w |A - B| ≤ w A + w B)
    {q : ℕ} (p_seq : Fin q → ℝ)
    (hp_mem : ∀ j, p_seq j ∈ FAlg)
    (hp_nonneg : ∀ j, 0 ≤ p_seq j)
    {p : ℝ} (hp_max : (∃ j, p_seq j = p) ∧ ∀ j, p_seq j ≤ p) (hp_pos : 0 < p)
    {H : ℝ≥0∞} (hw_le : ∀ j, w (p_seq j) ≤ H)
    (a : Fin q → ℤ) (M : ℕ) (ha_sum : ∑ j, (a j).natAbs ≤ M)
    (hz_nonneg : 0 ≤ ∑ j, (a j : ℝ) * p_seq j)
    (hz_lt : ∑ j, (a j : ℝ) * p_seq j < p) :
    w (∑ j, (a j : ℝ) * p_seq j) ≤ 4 * (M : ℝ≥0∞) * H := by
  obtain ⟨j₀, hj₀⟩ := hp_max.1
  have hp_mem' : p ∈ FAlg := hj₀ ▸ hp_mem j₀
  have hw_p : w p ≤ H := hj₀ ▸ hw_le j₀
  let evalList : List (Bool × Fin q) → ℝ := fun L =>
    (L.map fun bj => if bj.1 then p_seq bj.2 else -p_seq bj.2).sum
  have heval_mem : ∀ L, evalList L ∈ FAlg := by
    intro L
    induction L with
    | nil => simp [evalList, FAlg.zero_mem]
    | cons bj L ih =>
      simp only [evalList, List.map_cons, List.sum_cons]
      refine FAlg.add_mem ?_ ih
      cases bj.1 <;> simp [hp_mem, FAlg.neg_mem]
  have hlist_bound : ∀ L : List (Bool × Fin q),
      w (rho p (evalList L)) ≤ 4 * (L.length : ℝ≥0∞) * H := by
    intro L
    induction L with
    | nil =>
      simp only [evalList, List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero,
        mul_zero, zero_mul]
      have h0 : rho p 0 = 0 := by simp [rho]
      rw [h0, hw0]
    | cons bj L ih =>
      simp only [evalList, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      rw [rho_add_rho hp_pos]
      have h1 := w_rho_signed_le w hw0 hw_sub hp_mem' hp_pos hw_p
        (hp_mem bj.2) (hp_nonneg bj.2) (hp_max.2 bj.2) (hw_le bj.2) bj.1
      have ha_mem : rho p (if bj.1 then p_seq bj.2 else -p_seq bj.2) ∈ FAlg :=
        rho_mem_FAlg hp_mem' (by cases hbj : bj.1 <;> simp [hbj, hp_mem, FAlg.neg_mem])
      have h2 := w_rho_add_le w hw0 hw_sub hp_mem' hp_pos hw_p
        ha_mem
        (rho_nonneg hp_pos _) (rho_lt hp_pos _)
        (rho_mem_FAlg hp_mem' (heval_mem L))
        (rho_nonneg hp_pos _) (rho_lt hp_pos _)
      calc w (rho p (rho p (if bj.1 then p_seq bj.2 else -p_seq bj.2) + rho p (evalList L)))
          ≤ w (rho p (if bj.1 then p_seq bj.2 else -p_seq bj.2)) +
            w (rho p (evalList L)) + 2 * H := h2
        _ ≤ 2 * H + 4 * (L.length : ℝ≥0∞) * H + 2 * H := by gcongr
        _ = 4 * ((L.length : ℝ≥0∞) + 1) * H := by ring
  let L : List (Bool × Fin q) :=
    (List.finRange q).flatMap fun j => List.replicate (a j).natAbs (decide (0 ≤ a j), j)
  have hL_len : L.length = ∑ j, (a j).natAbs := by
    rw [Fin.sum_univ_def]
    simp [L, List.length_flatMap]
  have hL_eval : evalList L = ∑ j, (a j : ℝ) * p_seq j := by
    rw [Fin.sum_univ_def]
    have hflat : ∀ (xs : List (Fin q)) (f : Fin q → List ℝ),
        (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
      intro xs f
      induction xs with
      | nil => simp
      | cons x xs ih => simp [ih]
    simp only [evalList, L, List.map_flatMap]
    rw [hflat (List.finRange q)]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    by_cases ha : 0 ≤ a j
    · simp only [ha, decide_true, ↓reduceIte]
      have h1 : ((a j).natAbs : ℤ) = a j := Int.natAbs_of_nonneg ha
      rw [← Int.cast_natCast (a j).natAbs, h1]
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
      have ha' : a j < 0 := not_le.mp ha
      have h1 : ((a j).natAbs : ℤ) = -a j := Int.ofNat_natAbs_of_nonpos ha'.le
      rw [← Int.cast_natCast (a j).natAbs, h1]
      push_cast
      ring
  have hbound := hlist_bound L
  rw [hL_eval, rho_eq_self hp_pos hz_nonneg hz_lt, hL_len] at hbound
  exact hbound.trans (by gcongr)

end Lemma43

/-! ### 5. Section 4.5: Uniform interval bound -/

section Section45

/-- Uniform interval bound from Section 4.5: given a finite cover `Q` of `KAlg` by translates of
`A₀` on which `w(2 r |Re u|) ≤ H`, there exist uniform `D₀ ≥ 1`, `M₀ ≥ 0`, and
`c₀ ∈ (0, 1]` such that `w(2 r D₀ |Re v|) ≤ 4 M₀ H` for all `v ∈ KAlg` with
`|Re v| < c₀ / D₀`. -/
theorem uniform_interval_bound
    (Q : Finset KAlg) (A₀ : Set KAlg)
    (hcover : ∀ v : KAlg, ∃ q ∈ Q, q * v ∈ A₀)
    (r : ℝ) (hr_mem : r ∈ FAlg) (hr_pos : 0 < r)
    (H : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (hw0 : w 0 = 0)
    (hw_sub :
      ∀ A B : ℝ, A ∈ FAlg → B ∈ FAlg → 0 ≤ A → 0 ≤ B → w |A - B| ≤ w A + w B)
    (hA₀ : ∀ u ∈ A₀, w (2 * r * |(u : ℂ).re|) ≤ H) :
    ∃ (D₀ : ℕ) (M₀ : ℕ) (c₀ : ℝ),
      0 < D₀ ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
      ∀ v : KAlg, |(v : ℂ).re| < c₀ / D₀ →
        w (2 * r * D₀ * |(v : ℂ).re|) ≤ 4 * (M₀ : ℝ≥0∞) * H := by
  classical
  have hQ_ne : Q.Nonempty := by
    obtain ⟨q, hq, _⟩ := hcover 1
    exact ⟨q, hq⟩
  let N₀ : IntermediateField ℚ ℝ :=
    IntermediateField.adjoin ℚ
      ((Q.image (fun q : KAlg => (q : ℂ).re) : Finset ℝ) ∪
       (Q.image (fun q : KAlg => (q : ℂ).im) : Finset ℝ) : Set ℝ)
  have : FiniteDimensional ℚ N₀ := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rw [Finset.coe_image, Finset.coe_image] at hx
    rcases hx with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩
    · exact (isIntegral_algebraMap_iff (A := ℝ) (B := ℂ)).mp
        ((mem_EAlg_iff_isIntegral _).mp (re_mem_FAlg q.2))
    · exact (isIntegral_algebraMap_iff (A := ℝ) (B := ℂ)).mp
        ((mem_EAlg_iff_isIntegral _).mp (im_mem_FAlg q.2))
  let N := complexificationField N₀
  let d₀ := Module.finrank ℚ N
  have hd₀_pos : 0 < d₀ := by
    have := two_le_finrank_complexification N₀
    dsimp [d₀, N]
    omega
  have hq_mem_N : ∀ q ∈ Q, (q : ℂ) ∈ N := by
    intro q hq
    have hre : (q : ℂ).re ∈ N₀ :=
      IntermediateField.subset_adjoin _ _ (Or.inl (Finset.mem_image_of_mem _ hq))
    have him : (q : ℂ).im ∈ N₀ :=
      IntermediateField.subset_adjoin _ _ (Or.inr (Finset.mem_image_of_mem _ hq))
    have hsum : (q : ℂ) = ((q : ℂ).re : ℂ) + Complex.I * ((q : ℂ).im : ℂ) := by
      apply Complex.ext <;> simp
    rw [hsum]
    exact N.add_mem (ofReal_mem_complexification N₀ hre)
      (N.mul_mem (i_mem_complexification N₀) (ofReal_mem_complexification N₀ him))
  obtain ⟨S, hScard, hSN, hSli⟩ := lemma_4_2 N₀ (Q.card * (d₀ - 1) + 1)
  let cand : Finset (Finset KAlg) :=
    (Q ×ˢ S.powersetCard d₀).image (fun p => p.2.image (fun s => p.1 * s))
  have hcand_ne : cand.Nonempty := by
    obtain ⟨q, hq⟩ := hQ_ne
    have hd₀_le : d₀ ≤ S.card := by
      rw [hScard]
      have hQ1 : 1 ≤ Q.card := Nat.succ_le_of_lt (Finset.Nonempty.card_pos ⟨q, hq⟩)
      have hd1 : 1 ≤ d₀ - 1 := Nat.le_sub_one_of_lt (two_le_finrank_complexification N₀)
      have hsub : d₀ - 1 + 1 = d₀ := Nat.sub_add_cancel hd₀_pos
      nlinarith
    obtain ⟨T, hT⟩ := Finset.exists_subset_card_eq hd₀_le
    refine ⟨T.image (fun s => q * s), Finset.mem_image.mpr ⟨(q, T), ?_, rfl⟩⟩
    exact Finset.mem_product.mpr ⟨hq, Finset.mem_powersetCard.mpr hT⟩
  have hcand_basis : ∀ B ∈ cand,
      B.card = d₀ ∧ (∀ k ∈ B, (k : ℂ) ∈ N) ∧
      LinearIndependent ℚ (fun k : B => (k : ℂ)) := by
    intro B hB
    obtain ⟨⟨q, T⟩, hqT, rfl⟩ := Finset.mem_image.mp hB
    rw [Finset.mem_product, Finset.mem_powersetCard] at hqT
    rcases hqT with ⟨hqQ, hTS, hTcard⟩
    have hmul_inj : Function.Injective (fun s : KAlg => q * s) :=
      fun s₁ s₂ h => mul_left_cancel h
    have hBcard : (T.image (fun s => q * s)).card = d₀ := by
      rw [Finset.card_image_of_injective T hmul_inj, hTcard]
    have hBN : ∀ k ∈ T.image (fun s => q * s), (k : ℂ) ∈ N := by
      intro k hk
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
      change (q : ℂ) * (s : ℂ) ∈ N
      exact N.mul_mem (hq_mem_N q hqQ) (hSN s (hTS hs))
    refine ⟨hBcard, hBN, ?_⟩
    have hTli : LinearIndependent ℚ (fun s : T => (s : ℂ)) := hSli T hTS hTcard.le
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    dsimp only at c hc k
    have hcC : ∑ s : T, c ⟨q * s.1, Finset.mem_image_of_mem _ s.2⟩ • (s : ℂ) = 0 := by
      have hc' : ∑ x ∈ T.image (fun s => q * s),
          (if hx : x ∈ T.image (fun s => q * s) then c ⟨x, hx⟩ • (x : ℂ) else 0) = 0 := by
        rw [← Finset.sum_coe_sort (T.image (fun s => q * s))]
        convert hc using 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [dite_eq_left x.2]
      rw [Finset.sum_image (fun s₁ _ s₂ _ h => hmul_inj h)] at hc'
      have hq0 : (q : ℂ) ≠ 0 := Circle.coe_ne_zero (q : Circle)
      have hc'' : (q : ℂ) * ∑ s : T,
          c ⟨q * s.1, Finset.mem_image_of_mem _ s.2⟩ • (s : ℂ) = 0 := by
        calc (q : ℂ) * ∑ s : T, c ⟨q * s.1, Finset.mem_image_of_mem _ s.2⟩ • (s : ℂ)
            = ∑ s : T,
                (q : ℂ) * (c ⟨q * s.1, Finset.mem_image_of_mem _ s.2⟩ • (s : ℂ)) :=
              Finset.mul_sum _ _ _
          _ = ∑ x ∈ T, (if hx : q * x ∈ T.image (fun s => q * s) then
                c ⟨q * x, hx⟩ • ((q * x : KAlg) : ℂ) else 0) := by
              rw [← Finset.sum_coe_sort T]
              refine Finset.sum_congr rfl fun s _ => ?_
              have hs' : q * s.1 ∈ T.image (fun s => q * s) :=
                Finset.mem_image_of_mem _ s.2
              simp only [hs', ↓reduceDIte, Algebra.smul_def, Subgroup.coe_mul, Circle.coe_mul]
              ring
          _ = 0 := hc'
      exact (mul_eq_zero.mp hc'').resolve_left hq0
    have h0 := Fintype.linearIndependent_iff.mp hTli _ hcC
    obtain ⟨s, hs, hsk⟩ := Finset.mem_image.mp k.2
    have := h0 ⟨s, hs⟩
    have hk_eq : k = ⟨q * s, Finset.mem_image_of_mem _ hs⟩ := Subtype.ext hsk.symm
    rwa [hk_eq]
  have hgood_B : ∀ v : KAlg, ∃ B ∈ cand, ∀ k ∈ B, k * v ∈ A₀ := by
    intro v
    have hassign : ∀ s ∈ S, ∃ q ∈ Q, q * (s * v) ∈ A₀ := fun s _ => hcover (s * v)
    choose f hfQ hfA using hassign
    have hpig : ∃ q ∈ Q, d₀ ≤ (S.filter (fun s => ∃ hs : s ∈ S, f s hs = q)).card := by
      by_contra hno
      push Not at hno
      have hsum_le : ∑ q ∈ Q, (S.filter (fun s => ∃ hs : s ∈ S, f s hs = q)).card ≤
          Q.card * (d₀ - 1) := by
        calc ∑ q ∈ Q, (S.filter (fun s => ∃ hs : s ∈ S, f s hs = q)).card
            ≤ ∑ _q ∈ Q, (d₀ - 1) :=
              Finset.sum_le_sum fun q hq => Nat.le_pred_of_lt (hno q hq)
          _ = Q.card * (d₀ - 1) := by simp
      have hsum_eq :
          ∑ q ∈ Q, (S.filter (fun s => ∃ hs : s ∈ S, f s hs = q)).card = S.card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext s
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨q, _, hs, _⟩; exact hs
          · intro hs; exact ⟨f s hs, hfQ s hs, hs, hs, rfl⟩
        · intro q₁ _ q₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro s h1 h2
          rw [Finset.mem_filter] at h1 h2
          obtain ⟨hs₁, rfl⟩ := h1.2
          obtain ⟨hs₂, hq⟩ := h2.2
          exact hne hq
      omega
    obtain ⟨q, hqQ, hcard_ge⟩ := hpig
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_ge
    refine ⟨T.image (fun s => q * s), Finset.mem_image.mpr ⟨(q, T), ?_, rfl⟩, ?_⟩
    · refine Finset.mem_product.mpr ⟨hqQ, Finset.mem_powersetCard.mpr ⟨?_, hTcard⟩⟩
      exact hTsub.trans (Finset.filter_subset _ _)
    · intro k hk
      obtain ⟨s, hsT, rfl⟩ := Finset.mem_image.mp hk
      have hsF := hTsub hsT
      rw [Finset.mem_filter] at hsF
      obtain ⟨hsS, hfs⟩ := hsF.2
      rw [mul_assoc, ← hfs]
      exact hfA s hsS
  let basisOf : ∀ B ∈ cand, Module.Basis B ℚ N := fun B hB =>
    letI : Nonempty B := by
      have hpos : 0 < B.card := by rw [(hcand_basis B hB).1]; exact hd₀_pos
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      exact ⟨⟨k, hk⟩⟩
    basisOfLinearIndependentOfCardEqFinrank
      (b := fun k : B => (⟨(k : ℂ), (hcand_basis B hB).2.1 k.1 k.2⟩ : N))
      (by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        apply Fintype.linearIndependent_iff.mp (hcand_basis B hB).2.2 c
        have h := congrArg (fun z : N => (z : ℂ)) hc
        simpa [Algebra.smul_def] using h)
      (by simp [(hcand_basis B hB).1, d₀])
  let bCoeff (B : Finset KAlg) (hB : B ∈ cand) (k : B) : ℚ := (basisOf B hB).repr 1 k
  let cCoeff (B : Finset KAlg) (hB : B ∈ cand) (k : B) : ℚ :=
    (basisOf B hB).repr ⟨Complex.I, i_mem_complexification N₀⟩ k
  let D₀ : ℕ := ∏ B ∈ cand.attach, ∏ k : (B : Finset KAlg), (bCoeff B.1 B.2 k).den
  have hD₀_pos : 0 < D₀ := Finset.prod_pos fun B _ => Finset.prod_pos fun k _ =>
    (bCoeff B.1 B.2 k).pos
  let aCoeff (B : Finset KAlg) (hB : B ∈ cand) (k : B) : ℤ :=
    (bCoeff B hB k).num * ((D₀ / (bCoeff B hB k).den : ℕ) : ℤ)
  have haCoeff_eq : ∀ B (hB : B ∈ cand) (k : B),
      (aCoeff B hB k : ℚ) = (D₀ : ℚ) * bCoeff B hB k := by
    intro B hB k
    have hdvd : (bCoeff B hB k).den ∣ D₀ := by
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_attach cand ⟨B, hB⟩))
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    have hden_ne : ((bCoeff B hB k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bCoeff B hB k).pos.ne'
    simp only [aCoeff, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hdvd hden_ne]
    conv_rhs => rw [← Rat.num_div_den (bCoeff B hB k)]
    field_simp [hden_ne]
  let M₀ : ℕ := cand.attach.sup fun B => ∑ k : (B : Finset KAlg), (aCoeff B.1 B.2 k).natAbs
  let β (B : Finset KAlg) (hB : B ∈ cand) : ℝ := ∑ k : B, |(bCoeff B hB k : ℝ)|
  let γ (B : Finset KAlg) (hB : B ∈ cand) : ℝ := ∑ k : B, |(cCoeff B hB k : ℝ)|
  have hβγ_pos : ∀ B (hB : B ∈ cand), 0 < β B hB ^ 2 + γ B hB ^ 2 := by
    intro B hB
    have hβ_pos : 0 < β B hB := by
      have hne : (1 : N) ≠ 0 := one_ne_zero
      have hsum : ∑ k : B, bCoeff B hB k • basisOf B hB k = (1 : N) :=
        (basisOf B hB).sum_repr 1
      have hex : ∃ k : B, bCoeff B hB k ≠ 0 := by
        by_contra hno
        push Not at hno
        apply hne
        rw [← hsum]
        simp [hno]
      obtain ⟨k₀, hk₀⟩ := hex
      have hpos_k : 0 < |(bCoeff B hB k₀ : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hk₀)
      exact lt_of_lt_of_le hpos_k
        (Finset.single_le_sum (f := fun k : B => |(bCoeff B hB k : ℝ)|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ k₀))
    positivity
  let c_vals : Finset ℝ := cand.attach.image fun B =>
    (Real.sqrt (β B.1 B.2 ^ 2 + γ B.1 B.2 ^ 2))⁻¹
  have hc_vals_ne : c_vals.Nonempty := by
    obtain ⟨B, hB⟩ := hcand_ne
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach cand ⟨B, hB⟩)⟩
  let c₀ : ℝ := min 1 (c_vals.min' hc_vals_ne)
  have hc₀_pos : 0 < c₀ := by
    refine lt_min one_pos ?_
    rw [Finset.lt_min'_iff]
    intro y hy
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hy
    exact inv_pos.mpr (Real.sqrt_pos.mpr (hβγ_pos B.1 B.2))
  have hc₀_le : c₀ ≤ 1 := min_le_left _ _
  refine ⟨D₀, M₀, c₀, hD₀_pos, hc₀_pos, hc₀_le, fun v hv => ?_⟩
  obtain ⟨B, hB, hBv⟩ := hgood_B v
  have h1_sum : (1 : ℂ) = ∑ k : B, (bCoeff B hB k : ℂ) * (k : ℂ) := by
    have h := congrArg (fun z : N => (z : ℂ)) ((basisOf B hB).sum_repr 1)
    simpa [basisOf, Algebra.smul_def, bCoeff] using h.symm
  have hI_sum : Complex.I = ∑ k : B, (cCoeff B hB k : ℂ) * (k : ℂ) := by
    have h := congrArg (fun z : N => (z : ℂ))
      ((basisOf B hB).sum_repr ⟨Complex.I, i_mem_complexification N₀⟩)
    simpa [basisOf, Algebra.smul_def, cCoeff] using h.symm
  let f : ℝ := (B.attach.image fun k => |(k.1 * v : ℂ).re|).max' (by
    have hB_ne : B.Nonempty := by
      rw [← Finset.card_pos, (hcand_basis B hB).1]
      exact hd₀_pos
    obtain ⟨k, hk⟩ := hB_ne
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach B ⟨k, hk⟩)⟩)
  have hf_ge : ∀ k : B, |(k.1 * v : ℂ).re| ≤ f := fun k =>
    Finset.le_max' (B.attach.image fun k : B => |(k.1 * v : ℂ).re|) _
      (Finset.mem_image_of_mem _ (Finset.mem_attach B k))
  have hf_nonneg : 0 ≤ f := by
    have hB_ne : B.Nonempty := by
      rw [← Finset.card_pos, (hcand_basis B hB).1]
      exact hd₀_pos
    obtain ⟨k, hk⟩ := hB_ne
    exact le_trans (abs_nonneg _) (hf_ge ⟨k, hk⟩)
  have hre_le : |(v : ℂ).re| ≤ β B hB * f := by
    have hv_sum : (v : ℂ) = ∑ k : B, (bCoeff B hB k : ℂ) * (k.1 * v : ℂ) := by
      calc (v : ℂ) = 1 * (v : ℂ) := (one_mul _).symm
        _ = (∑ k : B, (bCoeff B hB k : ℂ) * (k : ℂ)) * (v : ℂ) := by rw [h1_sum]
        _ = ∑ k : B, (bCoeff B hB k : ℂ) * (k.1 * v : ℂ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [mul_assoc]
    have hre_eq : (v : ℂ).re = ∑ k : B, (bCoeff B hB k : ℝ) * (k.1 * v : ℂ).re := by
      conv_lhs => rw [hv_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.ofReal_ratCast, Complex.re_ofReal_mul]
    rw [hre_eq]
    calc |∑ k : B, (bCoeff B hB k : ℝ) * (k.1 * v : ℂ).re|
        ≤ ∑ k : B, |(bCoeff B hB k : ℝ) * (k.1 * v : ℂ).re| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : B, |(bCoeff B hB k : ℝ)| * |(k.1 * v : ℂ).re| := by
        refine Finset.sum_congr rfl fun k _ => abs_mul _ _
      _ ≤ ∑ k : B, |(bCoeff B hB k : ℝ)| * f :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hf_ge k) (abs_nonneg _)
      _ = β B hB * f := (Finset.sum_mul _ _ _).symm
  have him_le : |(v : ℂ).im| ≤ γ B hB * f := by
    have hiv_sum : Complex.I * (v : ℂ) = ∑ k : B, (cCoeff B hB k : ℂ) * (k.1 * v : ℂ) := by
      calc Complex.I * (v : ℂ) = (∑ k : B, (cCoeff B hB k : ℂ) * (k : ℂ)) * (v : ℂ) := by
            rw [hI_sum]
        _ = ∑ k : B, (cCoeff B hB k : ℂ) * (k.1 * v : ℂ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [mul_assoc]
    have him_eq : -(v : ℂ).im = ∑ k : B, (cCoeff B hB k : ℝ) * (k.1 * v : ℂ).re := by
      have hre := congrArg Complex.re hiv_sum
      simp only [Complex.I_mul_re, Complex.re_sum] at hre
      rw [hre]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.ofReal_ratCast, Complex.re_ofReal_mul]
    rw [← abs_neg, him_eq]
    calc |∑ k : B, (cCoeff B hB k : ℝ) * (k.1 * v : ℂ).re|
        ≤ ∑ k : B, |(cCoeff B hB k : ℝ) * (k.1 * v : ℂ).re| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : B, |(cCoeff B hB k : ℝ)| * |(k.1 * v : ℂ).re| := by
        refine Finset.sum_congr rfl fun k _ => abs_mul _ _
      _ ≤ ∑ k : B, |(cCoeff B hB k : ℝ)| * f :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hf_ge k) (abs_nonneg _)
      _ = γ B hB * f := (Finset.sum_mul _ _ _).symm
  have hf_lb : c₀ ≤ f := by
    have hnorm : |(v : ℂ).re| ^ 2 + |(v : ℂ).im| ^ 2 = 1 := by
      have h1 : ‖(v : ℂ)‖ = 1 := Circle.norm_coe (v : Circle)
      have h2 := congrArg (· ^ 2) h1
      rw [Complex.sq_norm, Complex.normSq_apply] at h2
      simpa [sq, sq_abs] using h2
    have hle1 : 1 ≤ (β B hB ^ 2 + γ B hB ^ 2) * f ^ 2 := by
      have hβ0 : 0 ≤ β B hB := Finset.sum_nonneg fun k _ => abs_nonneg _
      have hγ0 : 0 ≤ γ B hB := Finset.sum_nonneg fun k _ => abs_nonneg _
      have hre2 : |(v : ℂ).re| ^ 2 ≤ (β B hB * f) ^ 2 :=
        sq_le_sq' (by nlinarith [abs_nonneg (v : ℂ).re]) hre_le
      have him2 : |(v : ℂ).im| ^ 2 ≤ (γ B hB * f) ^ 2 :=
        sq_le_sq' (by nlinarith [abs_nonneg (v : ℂ).im]) him_le
      nlinarith
    have hsqrt_le : (Real.sqrt (β B hB ^ 2 + γ B hB ^ 2))⁻¹ ≤ f := by
      have hpos_s : 0 < Real.sqrt (β B hB ^ 2 + γ B hB ^ 2) :=
        Real.sqrt_pos.mpr (hβγ_pos B hB)
      rw [inv_le_iff_one_le_mul₀' hpos_s]
      have hsq : Real.sqrt (β B hB ^ 2 + γ B hB ^ 2) ^ 2 = β B hB ^ 2 + γ B hB ^ 2 :=
        Real.sq_sqrt (hβγ_pos B hB).le
      rw [← Real.sqrt_sq (mul_nonneg hpos_s.le hf_nonneg), mul_pow, hsq]
      exact Real.one_le_sqrt.mpr hle1
    have hc_le : c₀ ≤ (Real.sqrt (β B hB ^ 2 + γ B hB ^ 2))⁻¹ :=
      le_trans (min_le_right _ _)
        (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_attach cand ⟨B, hB⟩)))
    exact le_trans hc_le hsqrt_le
  let eB : B ≃ Fin B.card :=
    (Fintype.equivFin B).trans (Fin.castOrderIso (Fintype.card_coe B)).toEquiv
  let p_seq : Fin B.card → ℝ := fun j => 2 * r * |(((eB.symm j).1 : ℂ) * (v : ℂ)).re|
  let p : ℝ := 2 * r * f
  have hp_pos : 0 < p := mul_pos (mul_pos two_pos hr_pos) (lt_of_lt_of_le hc₀_pos hf_lb)
  have hp_mem : ∀ j, p_seq j ∈ FAlg := fun j =>
    FAlg.mul_mem (FAlg.mul_mem (rat_mem_FAlg 2) hr_mem)
      (by
        have hre := re_mem_FAlg (((eB.symm j).1 * v : KAlg).2)
        have hre' : (((eB.symm j).1 : ℂ) * (v : ℂ)).re ∈ FAlg := by
          simpa [Subgroup.coe_mul, Circle.coe_mul] using hre
        by_cases h0 : 0 ≤ (((eB.symm j).1 : ℂ) * (v : ℂ)).re
        · rwa [abs_of_nonneg h0]
        · rw [abs_of_neg (not_le.mp h0)]; exact FAlg.neg_mem hre')
  have hp_nonneg : ∀ j, 0 ≤ p_seq j := fun j => by positivity
  have hp_max : (∃ j, p_seq j = p) ∧ ∀ j, p_seq j ≤ p := by
    constructor
    · have hf_mem : f ∈ B.attach.image fun k => |(k.1 * v : ℂ).re| := Finset.max'_mem _ _
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hf_mem
      refine ⟨eB k, ?_⟩
      simp only [p_seq, eB.symm_apply_apply, p, hk]
    · intro j
      exact mul_le_mul_of_nonneg_left (hf_ge (eB.symm j)) (by positivity)
  have hw_le : ∀ j, w (p_seq j) ≤ H := fun j => by
    simpa [p_seq, Subgroup.coe_mul, Circle.coe_mul] using hA₀ _ (hBv (eB.symm j).1 (eB.symm j).2)
  let ε₀ : ℤ := if 0 ≤ (v : ℂ).re then 1 else -1
  let εk : B → ℤ := fun k => if 0 ≤ (k.1 * v : ℂ).re then 1 else -1
  let a : Fin B.card → ℤ := fun j => ε₀ * aCoeff B hB (eB.symm j) * εk (eB.symm j)
  have ha_sum : ∑ j, (a j).natAbs ≤ M₀ := by
    have h1 : ∑ j, (a j).natAbs = ∑ k : B, (aCoeff B hB k).natAbs := by
      rw [Fintype.sum_equiv eB.symm _ (fun k => (ε₀ * aCoeff B hB k * εk k).natAbs)
        (fun _ => rfl)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hε0 : ε₀.natAbs = 1 := by by_cases h : 0 ≤ (v : ℂ).re <;> simp [ε₀, h]
      have hεk : (εk k).natAbs = 1 := by
        dsimp [εk]
        split_ifs <;> simp
      simp [Int.natAbs_mul, hε0, hεk]
    rw [h1]
    exact Finset.le_sup
      (f := fun B' : {x // x ∈ cand} => ∑ k : (B' : Finset KAlg), (aCoeff B'.1 B'.2 k).natAbs)
      (Finset.mem_attach cand ⟨B, hB⟩)
  have hz_eq : ∑ j, (a j : ℝ) * p_seq j = 2 * r * D₀ * |(v : ℂ).re| := by
    have hD_sum : (D₀ : ℝ) * (v : ℂ).re =
        ∑ k : B, (aCoeff B hB k : ℝ) * (k.1 * v : ℂ).re := by
      have hv_sum :
          (D₀ : ℂ) * (v : ℂ) = ∑ k : B, (aCoeff B hB k : ℂ) * (k.1 * v : ℂ) := by
        calc (D₀ : ℂ) * (v : ℂ) = (D₀ : ℂ) * 1 * (v : ℂ) := by ring
          _ = (D₀ : ℂ) * (∑ k : B, (bCoeff B hB k : ℂ) * (k : ℂ)) * (v : ℂ) := by
            rw [← h1_sum]
          _ = ∑ k : B, ((D₀ : ℂ) * (bCoeff B hB k : ℂ)) * (k.1 * v : ℂ) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
          _ = ∑ k : B, (aCoeff B hB k : ℂ) * (k.1 * v : ℂ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have := congrArg (fun q : ℚ => (q : ℂ)) (haCoeff_eq B hB k)
            push_cast at this
            rw [this]
      have hre := congrArg Complex.re hv_sum
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum] at hre
      rw [hre]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.ofReal_intCast, Complex.re_ofReal_mul]
    have hε0_re : (ε₀ : ℝ) * (v : ℂ).re = |(v : ℂ).re| := by
      by_cases h : 0 ≤ (v : ℂ).re
      · rw [abs_of_nonneg h]; simp [ε₀, h]
      · rw [abs_of_neg (not_le.mp h)]; simp [ε₀, h]
    have hεk_re : ∀ k : B, (k.1 * v : ℂ).re = (εk k : ℝ) * |(k.1 * v : ℂ).re| := by
      intro k
      by_cases h : 0 ≤ (k.1 * v : ℂ).re
      · rw [abs_of_nonneg h]; dsimp [εk]; rw [ite_eq_left h]; simp
      · rw [abs_of_neg (not_le.mp h)]; dsimp [εk]; rw [ite_eq_right h]; simp
    dsimp only [a, p_seq]
    push_cast
    rw [Fintype.sum_equiv eB.symm _
      (fun k =>
        (ε₀ : ℝ) * (aCoeff B hB k : ℝ) * (εk k : ℝ) * (2 * r * |(k.1 * v : ℂ).re|))
      (fun _ => rfl)]
    calc ∑ k : B,
          (ε₀ : ℝ) * (aCoeff B hB k : ℝ) * (εk k : ℝ) * (2 * r * |(k.1 * v : ℂ).re|)
        = 2 * r * (ε₀ : ℝ) * ∑ k : B, (aCoeff B hB k : ℝ) * (k.1 * v : ℂ).re := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          conv_rhs => rw [hεk_re k]
          ring
      _ = 2 * r * ((ε₀ : ℝ) * ((D₀ : ℝ) * (v : ℂ).re)) := by rw [← hD_sum]; ring
      _ = 2 * r * D₀ * |(v : ℂ).re| := by rw [← hε0_re]; ring
  have hz_nonneg : 0 ≤ ∑ j, (a j : ℝ) * p_seq j := by
    rw [hz_eq]
    positivity
  have hz_lt : ∑ j, (a j : ℝ) * p_seq j < p := by
    rw [hz_eq]
    have h1 : (D₀ : ℝ) * |(v : ℂ).re| < c₀ := by
      rw [mul_comm]
      exact (lt_div_iff₀ (Nat.cast_pos.mpr hD₀_pos)).mp hv
    have h2 : (D₀ : ℝ) * |(v : ℂ).re| < f := lt_of_lt_of_le h1 hf_lb
    calc 2 * r * D₀ * |(v : ℂ).re| = 2 * r * ((D₀ : ℝ) * |(v : ℂ).re|) := by ring
      _ < 2 * r * f := mul_lt_mul_of_pos_left h2 (mul_pos two_pos hr_pos)
  rw [← hz_eq]
  exact lemma_4_3 w hw0 hw_sub p_seq hp_mem hp_nonneg hp_max hp_pos hw_le a M₀ ha_sum
    hz_nonneg hz_lt

end Section45

end Erdos706.Ws38
