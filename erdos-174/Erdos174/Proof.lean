/-
Copyright 2026 Mira Leung.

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

public import Erdos174.Defs
import Mathlib

/-!
# Proof of Erdős Problem 174 (Disproof of Graham's Cospherical Conjecture)
-/

namespace Erdos174

open scoped Differential

private lemma exists_transcendental_gt_two : ∃ r : ℝ, 2 < r ∧ Transcendental ℚ r := by
  refine ⟨2 + liouvilleNumber 2, ?_, ?_⟩
  · have h1 : (1 : ℝ) < 2 := by norm_num
    have hpos := LiouvilleNumber.remainder_pos h1 0
    have hsum := LiouvilleNumber.partialSum_add_remainder h1 0
    have hps : LiouvilleNumber.partialSum (2 : ℝ) 0 = 1 / 2 := by
      simp [LiouvilleNumber.partialSum]
    linarith
  · have hZ : Transcendental ℤ (liouvilleNumber 2) := transcendental_liouvilleNumber le_rfl
    have hQ : Transcendental ℚ (liouvilleNumber 2) := by
      have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
      intro h
      exact hZ ((Algebra.IsAlgebraic.isAlgebraic_iff ℤ ℚ).mpr h)
    intro h
    have h2 : IsAlgebraic ℚ (2 : ℝ) := by
      simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)
    have hsub := h.sub h2
    rw [add_sub_cancel_left] at hsub
    exact hQ hsub

private lemma exists_derivation_real_eq_one {r : ℝ} (hr : Transcendental ℚ r) :
    ∃ D : Derivation ℤ ℝ ℝ, D r = 1 := by
  classical
  have hind : AlgebraicIndepOn ℚ id ({r} : Set ℝ) := by
    rw [AlgebraicIndepOn,
      algebraicIndependent_singleton_iff (⟨r, Set.mem_singleton r⟩ : ({r} : Set ℝ))]
    exact hr
  obtain ⟨t, hrt, htb⟩ := exists_isTranscendenceBasis_superset hind
  let rIdx : t := ⟨r, hrt (Set.mem_singleton r)⟩
  let A : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range ((↑) : t → ℝ))
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range ((↑) : t → ℝ))
  let eA : MvPolynomial t ℚ ≃ₐ[ℚ] A := htb.1.aevalEquiv
  let dA : A → A := fun a ↦ eA (MvPolynomial.pderiv rIdx (eA.symm a))
  have hdA_add : ∀ a b : A, dA (a + b) = dA a + dA b := fun a b ↦ by
    simp [dA]
  have hdA_mul : ∀ a b : A, dA (a * b) = a * dA b + b * dA a := fun a b ↦ by
    simp [dA, Derivation.leibniz, smul_eq_mul]
  have hrA_mem : r ∈ A := Algebra.subset_adjoin ⟨rIdx, rfl⟩
  let rA : A := ⟨r, hrA_mem⟩
  have hdA_r : dA rA = 1 := by
    have heX : eA (MvPolynomial.X rIdx) = rA := by
      apply Subtype.ext
      change MvPolynomial.aeval ((↑) : t → ℝ) (MvPolynomial.X rIdx) = r
      simp [rIdx]
    have hsymm : eA.symm rA = MvPolynomial.X rIdx := by
      rw [← heX, AlgEquiv.symm_apply_apply]
    simp [dA, hsymm, MvPolynomial.pderiv_X]
  let inc : A →+* K :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ _)).toRingHom
  have hinc_inj : Function.Injective inc := Subalgebra.inclusion_injective _
  have hdiv_rep : ∀ x : K, ∃ a b : A, b ≠ 0 ∧ x = inc a / inc b := by
    intro x
    obtain ⟨a, ha, b, hb, hEq⟩ := IntermediateField.mem_adjoin_iff_div.mp x.2
    by_cases hb0 : b = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      apply Subtype.ext
      simpa [hb0] using hEq
    · refine ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hb0 (congr_arg Subtype.val h), ?_⟩
      apply Subtype.ext
      exact hEq
  let dK : K → K := fun x ↦
    let a := (hdiv_rep x).choose
    let b := (hdiv_rep x).choose_spec.choose
    (inc (dA a) * inc b - inc a * inc (dA b)) / (inc b) ^ 2
  have hdK_div : ∀ a b : A, b ≠ 0 →
      dK (inc a / inc b) = (inc (dA a) * inc b - inc a * inc (dA b)) / (inc b) ^ 2 := by
    intro a b hb
    set x : K := inc a / inc b
    let a' : A := (hdiv_rep x).choose
    let b' : A := (hdiv_rep x).choose_spec.choose
    have hb' : b' ≠ 0 := (hdiv_rep x).choose_spec.choose_spec.1
    have hx' : x = inc a' / inc b' := (hdiv_rep x).choose_spec.choose_spec.2
    have hib : inc b ≠ 0 := fun h ↦ hb (hinc_inj (by simpa using h))
    have hib' : inc b' ≠ 0 := fun h ↦ hb' (hinc_inj (by simpa using h))
    have hcrossK : inc a' * inc b = inc a * inc b' := by
      have hEq : inc a' / inc b' = inc a / inc b := hx'.symm
      rw [div_eq_div_iff hib' hib] at hEq
      exact hEq
    have hcross : a' * b = a * b' := hinc_inj (by simpa [map_mul] using hcrossK)
    have hdcross : dA a' * b + a' * dA b = dA a * b' + a * dA b' := by
      have h1 := congr_arg dA hcross
      rw [hdA_mul, hdA_mul] at h1
      linear_combination h1
    have hdcrossK : inc (dA a') * inc b + inc a' * inc (dA b) =
        inc (dA a) * inc b' + inc a * inc (dA b') := by
      simpa [map_add, map_mul] using congr_arg inc hdcross
    change (inc (dA a') * inc b' - inc a' * inc (dA b')) / (inc b') ^ 2 =
      (inc (dA a) * inc b - inc a * inc (dA b)) / (inc b) ^ 2
    field_simp [hib, hib']
    linear_combination
      inc b * inc b' * hdcrossK -
      (inc b' * inc (dA b) + inc b * inc (dA b')) * hcrossK
  have hdK_add : ∀ x y : K, dK (x + y) = dK x + dK y := by
    intro x y
    obtain ⟨a₁, b₁, hb₁, rfl⟩ := hdiv_rep x
    obtain ⟨a₂, b₂, hb₂, rfl⟩ := hdiv_rep y
    have hib₁ : inc b₁ ≠ 0 := fun h ↦ hb₁ (hinc_inj (by simpa using h))
    have hib₂ : inc b₂ ≠ 0 := fun h ↦ hb₂ (hinc_inj (by simpa using h))
    have hsum : inc a₁ / inc b₁ + inc a₂ / inc b₂ =
        inc (a₁ * b₂ + a₂ * b₁) / inc (b₁ * b₂) := by
      simp only [map_add, map_mul]
      field_simp [hib₁, hib₂]
    rw [hsum, hdK_div _ _ (mul_ne_zero hb₁ hb₂), hdK_div _ _ hb₁, hdK_div _ _ hb₂]
    simp only [hdA_add, hdA_mul, map_add, map_mul]
    field_simp [hib₁, hib₂]
    ring
  have hdK_mul : ∀ x y : K, dK (x * y) = x * dK y + y * dK x := by
    intro x y
    obtain ⟨a₁, b₁, hb₁, rfl⟩ := hdiv_rep x
    obtain ⟨a₂, b₂, hb₂, rfl⟩ := hdiv_rep y
    have hib₁ : inc b₁ ≠ 0 := fun h ↦ hb₁ (hinc_inj (by simpa using h))
    have hib₂ : inc b₂ ≠ 0 := fun h ↦ hb₂ (hinc_inj (by simpa using h))
    have hprod : (inc a₁ / inc b₁) * (inc a₂ / inc b₂) = inc (a₁ * a₂) / inc (b₁ * b₂) := by
      simp only [map_mul]
      field_simp [hib₁, hib₂]
    rw [hprod, hdK_div _ _ (mul_ne_zero hb₁ hb₂), hdK_div _ _ hb₁, hdK_div _ _ hb₂]
    simp only [hdA_mul, map_add, map_mul]
    field_simp [hib₁, hib₂]
    ring
  have hdK_zero : dK 0 = 0 := by
    have h0 := hdK_add 0 0
    rw [add_zero] at h0
    exact (add_left_cancel (a := dK 0) (by rw [← h0, add_zero])).symm
  have hdK_one : dK 1 = 0 := by
    have h1 := hdK_mul 1 1
    simp only [mul_one, one_mul] at h1
    exact (add_left_cancel (a := dK 1) (by rw [← h1, add_zero])).symm
  let dK_hom : K →+ K := ⟨⟨dK, hdK_zero⟩, hdK_add⟩
  let dK_der : Derivation ℤ K K :=
    { toFun := dK
      map_add' := hdK_add
      map_smul' := fun n x ↦ by
        change dK_hom (n • x) = n • dK_hom x
        exact map_zsmul dK_hom n x
      map_one_eq_zero' := hdK_one
      leibniz' := fun x y ↦ by simpa [smul_eq_mul] using hdK_mul x y }
  let _instDiffK : Differential K := ⟨dK_der⟩
  let rK : K := inc rA
  have hrK_deriv : rK′ = 1 := by
    have hrK_div : rK = inc rA / inc 1 := by simp [rK]
    change dK rK = 1
    rw [hrK_div, hdK_div rA 1 one_ne_zero]
    have hdA1 : dA 1 = 0 := by
      have h1 := hdA_mul 1 1
      simp only [mul_one, one_mul] at h1
      exact (add_left_cancel (a := dA 1) (by rw [← h1, add_zero])).symm
    simp [hdA_r, hdA1]
  have halgA : Algebra.IsAlgebraic A ℝ := htb.isAlgebraic
  have halgK : Algebra.IsAlgebraic K ℝ := by
    constructor
    intro x
    obtain ⟨p, hp0, hpx⟩ := halgA.isAlgebraic x
    refine ⟨p.map inc, ?_, ?_⟩
    · intro h0
      exact hp0 (Polynomial.map_injective inc hinc_inj (by simpa using h0))
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpx
  let Dfun : ℝ → ℝ := fun x ↦
    have : FiniteDimensional K (IntermediateField.adjoin K ({x} : Set ℝ)) :=
      IntermediateField.adjoin.finiteDimensional (halgK.isAlgebraic x).isIntegral
    let bx : IntermediateField.adjoin K ({x} : Set ℝ) :=
      ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
    (bx′).1
  have hcompat : ∀ (B : IntermediateField K ℝ) [FiniteDimensional K B] (x : B),
      Dfun (x : ℝ) = (x′).1 := by
    intro B _ x
    have : FiniteDimensional K (IntermediateField.adjoin K ({(x : ℝ)} : Set ℝ)) :=
      IntermediateField.adjoin.finiteDimensional (halgK.isAlgebraic (x : ℝ)).isIntegral
    have hle : IntermediateField.adjoin K ({(x : ℝ)} : Set ℝ) ≤ B :=
      IntermediateField.adjoin_simple_le_iff.mpr x.2
    let ι : IntermediateField.adjoin K ({(x : ℝ)} : Set ℝ) →ₐ[K] B :=
      IntermediateField.inclusion hle
    have hderiv := Differential.algHom_deriv' ι ι.injective
      ⟨(x : ℝ), IntermediateField.mem_adjoin_simple_self K (x : ℝ)⟩
    have hx_eq : ι ⟨(x : ℝ), IntermediateField.mem_adjoin_simple_self K (x : ℝ)⟩ = x :=
      Subtype.ext rfl
    rw [hx_eq] at hderiv
    exact congr_arg Subtype.val hderiv
  have hadd : ∀ x y : ℝ, Dfun (x + y) = Dfun x + Dfun y := by
    intro x y
    let B : IntermediateField K ℝ := IntermediateField.adjoin K ({x, y} : Set ℝ)
    have : FiniteDimensional K B :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦ (halgK.isAlgebraic z).isIntegral
    have hxB : x ∈ B := IntermediateField.subset_adjoin K _ (by simp)
    have hyB : y ∈ B := IntermediateField.subset_adjoin K _ (by simp)
    let xB : B := ⟨x, hxB⟩
    let yB : B := ⟨y, hyB⟩
    calc Dfun (x + y)
        = Dfun ((xB + yB : B) : ℝ) := rfl
      _ = ((xB + yB)′).1 := hcompat B (xB + yB)
      _ = (xB′).1 + (yB′).1 := by simp
      _ = Dfun x + Dfun y := by rw [← hcompat B xB, ← hcompat B yB]
  have hmul : ∀ x y : ℝ, Dfun (x * y) = x * Dfun y + y * Dfun x := by
    intro x y
    let B : IntermediateField K ℝ := IntermediateField.adjoin K ({x, y} : Set ℝ)
    have : FiniteDimensional K B :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦ (halgK.isAlgebraic z).isIntegral
    have hxB : x ∈ B := IntermediateField.subset_adjoin K _ (by simp)
    have hyB : y ∈ B := IntermediateField.subset_adjoin K _ (by simp)
    let xB : B := ⟨x, hxB⟩
    let yB : B := ⟨y, hyB⟩
    calc Dfun (x * y)
        = Dfun ((xB * yB : B) : ℝ) := rfl
      _ = ((xB * yB)′).1 := hcompat B (xB * yB)
      _ = x * (yB′).1 + y * (xB′).1 := by
          rw [Derivation.leibniz]
          simp [smul_eq_mul, xB, yB]
      _ = x * Dfun y + y * Dfun x := by rw [← hcompat B xB, ← hcompat B yB]
  have hzero : Dfun 0 = 0 := by
    have h0 := hadd 0 0
    rw [add_zero] at h0
    linarith
  have hone : Dfun 1 = 0 := by
    have h1 := hmul 1 1
    rw [mul_one, one_mul] at h1
    linarith
  let D_hom : ℝ →+ ℝ := ⟨⟨Dfun, hzero⟩, hadd⟩
  let D : Derivation ℤ ℝ ℝ :=
    { toFun := Dfun
      map_add' := hadd
      map_smul' := fun n x ↦ by
        change D_hom (n • x) = n • D_hom x
        exact map_zsmul D_hom n x
      map_one_eq_zero' := hone
      leibniz' := fun x y ↦ by simpa [smul_eq_mul] using hmul x y }
  refine ⟨D, ?_⟩
  change Dfun r = 1
  have : FiniteDimensional K (⊥ : IntermediateField K ℝ) :=
    Module.Finite.equiv (IntermediateField.botEquiv K ℝ).symm.toLinearEquiv
  let rBot : (⊥ : IntermediateField K ℝ) := algebraMap K (⊥ : IntermediateField K ℝ) rK
  calc Dfun r
      = Dfun (rBot : ℝ) := rfl
    _ = (rBot′).1 := hcompat ⊥ rBot
    _ = (algebraMap K (⊥ : IntermediateField K ℝ) (rK′)).1 := by
        rw [deriv_algebraMap]
    _ = 1 := by simp [hrK_deriv]

private noncomputable def heptX : Fin 7 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 4
  | ⟨6, _⟩ => 4

private noncomputable def heptY (r : ℝ) : Fin 7 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => Real.sqrt (1 * (2 * r - 1))
  | ⟨2, _⟩ => -Real.sqrt (1 * (2 * r - 1))
  | ⟨3, _⟩ => Real.sqrt (3 * (2 * r - 3))
  | ⟨4, _⟩ => -Real.sqrt (3 * (2 * r - 3))
  | ⟨5, _⟩ => Real.sqrt (4 * (2 * r - 4))
  | ⟨6, _⟩ => -Real.sqrt (4 * (2 * r - 4))

private noncomputable def heptPts (r : ℝ) (k : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  !₂[heptX k, heptY r k]

private def heptWeight : Fin 7 → ℤ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => -2
  | ⟨2, _⟩ => -2
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => -1
  | ⟨6, _⟩ => -1

private lemma heptY_sq (r : ℝ) (hr : 2 < r) (k : Fin 7) :
    (heptY r k) ^ 2 = heptX k * (2 * r - heptX k) := by
  fin_cases k <;> simp only [heptY, heptX, neg_sq]
  · ring
  · rw [Real.sq_sqrt (by linarith)]
  · rw [Real.sq_sqrt (by linarith)]
  · rw [Real.sq_sqrt (by linarith)]
  · rw [Real.sq_sqrt (by linarith)]
  · rw [Real.sq_sqrt (by linarith)]
  · rw [Real.sq_sqrt (by linarith)]

private lemma heptPts_cospherical (r : ℝ) (hr : 2 < r) :
    EuclideanGeometry.Cospherical (Set.range (heptPts r)) := by
  refine ⟨!₂[r, 0], r, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hsq : dist (heptPts r k) !₂[r, 0] ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [heptPts, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hy := heptY_sq r hr k
    nlinarith
  nlinarith [dist_nonneg (x := heptPts r k) (y := !₂[r, 0])]

private lemma hept_frame {r : ℝ} (hr : 2 < r) {d : ℕ}
    (q : Fin 7 → EuclideanSpace ℝ (Fin d))
    (hdist : ∀ k₁ k₂ : Fin 7, dist (q k₁) (q k₂) = dist (heptPts r k₁) (heptPts r k₂)) :
    ∃ e₁ e₂ : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d, (e₂ i) ^ 2 = 1) ∧
      ∀ k : Fin 7, ∀ i : Fin d, q k i = q 0 i + heptX k * e₁ i + heptY r k * e₂ i := by
  let u : Fin 7 → EuclideanSpace ℝ (Fin d) := fun k ↦ q k - q 0
  have hnorm_sq : ∀ k : Fin 7, ‖u k‖ ^ 2 = (heptX k) ^ 2 + (heptY r k) ^ 2 := by
    intro k
    have h1 : ‖u k‖ = dist (q k) (q 0) := by simp [u, dist_eq_norm]
    rw [h1, hdist k 0, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [heptPts, heptX, heptY]
  have hsub_norm_sq : ∀ k₁ k₂ : Fin 7,
      ‖u k₁ - u k₂‖ ^ 2 = (heptX k₁ - heptX k₂) ^ 2 + (heptY r k₁ - heptY r k₂) ^ 2 := by
    intro k₁ k₂
    have h1 : u k₁ - u k₂ = q k₁ - q k₂ := by simp [u]
    rw [h1, ← dist_eq_norm, hdist k₁ k₂, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [heptPts, Real.dist_eq]
  have hinner : ∀ k₁ k₂ : Fin 7,
      inner ℝ (u k₁) (u k₂) = heptX k₁ * heptX k₂ + heptY r k₁ * heptY r k₂ := by
    intro k₁ k₂
    have hpol := norm_sub_sq_real (u k₁) (u k₂)
    rw [hnorm_sq k₁, hnorm_sq k₂, hsub_norm_sq k₁ k₂] at hpol
    linarith
  let y1 : ℝ := Real.sqrt (1 * (2 * r - 1))
  have hy1_pos : 0 < y1 := Real.sqrt_pos.mpr (by linarith)
  have hy1_ne : y1 ≠ 0 := hy1_pos.ne'
  let e₁ : EuclideanSpace ℝ (Fin d) := (2 : ℝ)⁻¹ • (u 1 + u 2)
  let e₂ : EuclideanSpace ℝ (Fin d) := (2 * y1)⁻¹ • (u 1 - u 2)
  have hu1 : heptX 1 = 1 ∧ heptY r 1 = y1 := ⟨rfl, rfl⟩
  have hu2 : heptX 2 = 1 ∧ heptY r 2 = -y1 := ⟨rfl, rfl⟩
  have he1_inner : ∀ k : Fin 7, inner ℝ (u k) e₁ = heptX k := by
    intro k
    simp only [e₁, inner_smul_right, inner_add_right, hinner, hu1.1, hu1.2, hu2.1, hu2.2]
    ring
  have he2_inner : ∀ k : Fin 7, inner ℝ (u k) e₂ = heptY r k := by
    intro k
    simp only [e₂, inner_smul_right, inner_sub_right, hinner, hu1.1, hu1.2, hu2.1, hu2.2]
    field_simp [hy1_ne]
    ring
  have he11 : inner ℝ e₁ e₁ = 1 := by
    simp only [e₁, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      hinner, hu1.1, hu1.2, hu2.1, hu2.2, RCLike.conj_to_real]
    ring
  have he22 : inner ℝ e₂ e₂ = 1 := by
    simp only [e₂, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      hinner, hu1.1, hu1.2, hu2.1, hu2.2, RCLike.conj_to_real]
    field_simp [hy1_ne]
    ring
  have he12 : inner ℝ e₁ e₂ = 0 := by
    simp only [e₁, e₂, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      hinner, hu1.1, hu1.2, hu2.1, hu2.2, RCLike.conj_to_real]
    field_simp [hy1_ne]
    ring
  refine ⟨e₁, e₂, ?_, ?_⟩
  · have hsum : inner ℝ e₂ e₂ = ∑ i : Fin d, (e₂ i) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, sq]
    linarith
  · intro k i
    have hzero : ‖u k - (heptX k • e₁ + heptY r k • e₂)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [real_inner_comm (u k) e₁, real_inner_comm (u k) e₂, real_inner_comm e₁ e₂,
        he1_inner, he2_inner, he11, he22, he12, hinner]
      ring
    have hu_eq : u k = heptX k • e₁ + heptY r k • e₂ :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hu_eq
    simp only [u, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
    linarith

private lemma hept_deriv_energy {r : ℝ} (hr : 2 < r) (D : Derivation ℤ ℝ ℝ) (hDr : D r = 1)
    {d : ℕ} (q : Fin 7 → EuclideanSpace ℝ (Fin d))
    (hdist : ∀ k₁ k₂ : Fin 7, dist (q k₁) (q k₂) = dist (heptPts r k₁) (heptPts r k₂)) :
    ∑ k : Fin 7, (heptWeight k : ℝ) *
        ((2 * r - 1) * (2 * r - 3) * (2 * r - 4) * ∑ i : Fin d, (D (q k i)) ^ 2) = -24 := by
  obtain ⟨e₁, e₂, he2_sq, hframe⟩ := hept_frame hr q hdist
  have hDnat : ∀ n : ℕ, D (n : ℝ) = 0 := by
    intro n
    have h : (n : ℝ) = (n : ℤ) • (1 : ℝ) := by simp
    rw [h, D.map_smul, Derivation.map_one_eq_zero, smul_zero]
  have hDx : ∀ k : Fin 7, D (heptX k) = 0 := by
    intro k
    fin_cases k
    · exact map_zero D
    · exact Derivation.map_one_eq_zero D
    · exact Derivation.map_one_eq_zero D
    · change D (3 : ℝ) = 0; simpa using hDnat 3
    · change D (3 : ℝ) = 0; simpa using hDnat 3
    · change D (4 : ℝ) = 0; simpa using hDnat 4
    · change D (4 : ℝ) = 0; simpa using hDnat 4
  have hD2 : D (2 : ℝ) = 0 := by simpa using hDnat 2
  have hyDy : ∀ k : Fin 7, heptY r k * D (heptY r k) = heptX k := by
    intro k
    have h1 := congr_arg D (heptY_sq r hr k)
    simp only [sq, Derivation.leibniz, smul_eq_mul, map_sub, hDx, hDr, hD2, sub_zero, mul_one] at h1
    linarith
  have hDy_symm1 : D (heptY r 2) = -D (heptY r 1) := by
    change D (-heptY r 1) = -D (heptY r 1)
    exact map_neg D _
  have hDy_symm3 : D (heptY r 4) = -D (heptY r 3) := by
    change D (-heptY r 3) = -D (heptY r 3)
    exact map_neg D _
  have hDy_symm5 : D (heptY r 6) = -D (heptY r 5) := by
    change D (-heptY r 5) = -D (heptY r 5)
    exact map_neg D _
  have hDy0 : D (heptY r 0) = 0 := map_zero D
  have hDy1_sq : (D (heptY r 1)) ^ 2 = 1 / (2 * r - 1) := by
    have h1 : heptY r 1 * D (heptY r 1) = 1 := hyDy 1
    have hsq : (heptY r 1) ^ 2 = 1 * (2 * r - 1) := heptY_sq r hr 1
    have hne : 2 * r - 1 ≠ 0 := by linarith
    have hsq' : (heptY r 1) ^ 2 * (D (heptY r 1)) ^ 2 = 1 := by
      calc (heptY r 1) ^ 2 * (D (heptY r 1)) ^ 2
          = (heptY r 1 * D (heptY r 1)) ^ 2 := by ring
        _ = 1 := by rw [h1]; ring
    rw [hsq] at hsq'
    field_simp [hne]
    linarith
  have hDy3_sq : (D (heptY r 3)) ^ 2 = 3 / (2 * r - 3) := by
    have h3 : heptY r 3 * D (heptY r 3) = 3 := hyDy 3
    have hsq : (heptY r 3) ^ 2 = 3 * (2 * r - 3) := heptY_sq r hr 3
    have hne : 2 * r - 3 ≠ 0 := by linarith
    have hsq' : (heptY r 3) ^ 2 * (D (heptY r 3)) ^ 2 = 9 := by
      calc (heptY r 3) ^ 2 * (D (heptY r 3)) ^ 2
          = (heptY r 3 * D (heptY r 3)) ^ 2 := by ring
        _ = 9 := by rw [h3]; ring
    rw [hsq] at hsq'
    field_simp [hne]
    linarith
  have hDy5_sq : (D (heptY r 5)) ^ 2 = 4 / (2 * r - 4) := by
    have h5 : heptY r 5 * D (heptY r 5) = 4 := hyDy 5
    have hsq : (heptY r 5) ^ 2 = 4 * (2 * r - 4) := heptY_sq r hr 5
    have hne : 2 * r - 4 ≠ 0 := by linarith
    have hsq' : (heptY r 5) ^ 2 * (D (heptY r 5)) ^ 2 = 16 := by
      calc (heptY r 5) ^ 2 * (D (heptY r 5)) ^ 2
          = (heptY r 5 * D (heptY r 5)) ^ 2 := by ring
        _ = 16 := by rw [h5]; ring
    rw [hsq] at hsq'
    field_simp [hne]
    linarith
  have hDq : ∀ k : Fin 7, ∀ i : Fin d,
      D (q k i) = D (q 0 i) + heptX k * D (e₁ i) + heptY r k * D (e₂ i) +
        D (heptY r k) * e₂ i := by
    intro k i
    rw [hframe k i]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hDx]
    ring
  have hcoord : ∀ i : Fin d,
      ∑ k : Fin 7, (heptWeight k : ℝ) * (D (q k i)) ^ 2 =
        (e₂ i) ^ 2 * ∑ k : Fin 7, (heptWeight k : ℝ) * (D (heptY r k)) ^ 2 := by
    intro i
    have hsum_eq : ∑ k : Fin 7, (heptWeight k : ℝ) * (D (q k i)) ^ 2 =
        ∑ k : Fin 7, (heptWeight k : ℝ) *
          (D (q 0 i) + heptX k * D (e₁ i) + heptY r k * D (e₂ i) + D (heptY r k) * e₂ i) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hDq k i]
    rw [hsum_eq, Fin.sum_univ_seven, Fin.sum_univ_seven]
    have hsq1 : (heptY r 1) ^ 2 = 1 * (2 * r - 1) := heptY_sq r hr 1
    have hsq3 : (heptY r 3) ^ 2 = 3 * (2 * r - 3) := heptY_sq r hr 3
    have hsq5 : (heptY r 5) ^ 2 = 4 * (2 * r - 4) := heptY_sq r hr 5
    have h1 : heptY r 1 * D (heptY r 1) = 1 := hyDy 1
    have h3 : heptY r 3 * D (heptY r 3) = 3 := hyDy 3
    have h5 : heptY r 5 * D (heptY r 5) = 4 := hyDy 5
    have hy0 : heptY r 0 = 0 := rfl
    have hy2 : heptY r 2 = -heptY r 1 := rfl
    have hy4 : heptY r 4 = -heptY r 3 := rfl
    have hy6 : heptY r 6 = -heptY r 5 := rfl
    dsimp only [heptWeight, heptX]
    push_cast
    rw [hy0, hy2, hy4, hy6, map_zero, map_neg, map_neg, map_neg]
    linear_combination
      (D (e₂ i)) ^ 2 * (-4 * hsq1 + 4 * hsq3 - 2 * hsq5) +
      2 * D (e₂ i) * e₂ i * (-4 * h1 + 4 * h3 - 2 * h5)
  have hDy_sum : ((2 * r - 1) * (2 * r - 3) * (2 * r - 4)) *
      ∑ k : Fin 7, (heptWeight k : ℝ) * (D (heptY r k)) ^ 2 = -24 := by
    rw [Fin.sum_univ_seven]
    dsimp only [heptWeight]
    push_cast
    rw [hDy0, hDy_symm1, hDy_symm3, hDy_symm5, neg_sq, neg_sq, neg_sq,
      hDy1_sq, hDy3_sq, hDy5_sq]
    have hne1 : 2 * r - 1 ≠ 0 := by linarith
    have hne3 : 2 * r - 3 ≠ 0 := by linarith
    have hne4 : 2 * r - 4 ≠ 0 := by linarith
    field_simp [hne1, hne3, hne4]
    ring
  calc ∑ k : Fin 7, (heptWeight k : ℝ) *
          ((2 * r - 1) * (2 * r - 3) * (2 * r - 4) * ∑ i : Fin d, (D (q k i)) ^ 2)
      = ((2 * r - 1) * (2 * r - 3) * (2 * r - 4)) *
          ∑ i : Fin d, ∑ k : Fin 7, (heptWeight k : ℝ) * (D (q k i)) ^ 2 := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = ((2 * r - 1) * (2 * r - 3) * (2 * r - 4)) *
          ∑ i : Fin d, (e₂ i) ^ 2 * ∑ k : Fin 7, (heptWeight k : ℝ) * (D (heptY r k)) ^ 2 := by
        simp_rw [hcoord]
    _ = ((2 * r - 1) * (2 * r - 3) * (2 * r - 4)) *
          ((∑ i : Fin d, (e₂ i) ^ 2) * ∑ k : Fin 7, (heptWeight k : ℝ) * (D (heptY r k)) ^ 2) := by
        rw [← Finset.sum_mul]
    _ = -24 := by rw [he2_sq, one_mul, hDy_sum]

end Erdos174

@[expose] public section

namespace Erdos174

theorem erdos_174_graham_proof :
    ¬ ∀ {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))),
      A.Finite → EuclideanGeometry.Cospherical A → IsRamsey A := by
  intro hgraham
  obtain ⟨r, hr2, hrtr⟩ := exists_transcendental_gt_two
  obtain ⟨D, hDr⟩ := exists_derivation_real_eq_one hrtr
  let P : Set (EuclideanSpace ℝ (Fin 2)) := Set.range (heptPts r)
  have hRamsey : IsRamsey P :=
    hgraham P (Set.finite_range (heptPts r)) (heptPts_cospherical r hr2)
  obtain ⟨d, hd⟩ := hRamsey.2 60 (by norm_num)
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    (2 * r - 1) * (2 * r - 3) * (2 * r - 4) * ∑ i : Fin d, (D (v i)) ^ 2
  let col : EuclideanSpace ℝ (Fin d) → Fin 60 := fun v ↦
    ⟨Int.toNat (⌊F v⌋ % 60), by
      have h0 : 0 ≤ ⌊F v⌋ % 60 := Int.emod_nonneg _ (by norm_num)
      have h1 : ⌊F v⌋ % 60 < 60 := Int.emod_lt_of_pos _ (by norm_num)
      omega⟩
  obtain ⟨p, hp_cong, c, hmono⟩ := hd col
  let q : Fin 7 → EuclideanSpace ℝ (Fin d) := fun k ↦ p ⟨heptPts r k, Set.mem_range_self k⟩
  have hdist : ∀ k₁ k₂ : Fin 7, dist (q k₁) (q k₂) = dist (heptPts r k₁) (heptPts r k₂) := by
    intro k₁ k₂
    have he := hp_cong ⟨heptPts r k₁, Set.mem_range_self k₁⟩ ⟨heptPts r k₂, Set.mem_range_self k₂⟩
    have hto := (congr_arg ENNReal.toReal he).symm
    simpa [q, edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hto
  have henergy : ∑ k : Fin 7, (heptWeight k : ℝ) * F (q k) = -24 :=
    hept_deriv_energy hr2 D hDr q hdist
  have hmod : ∀ k : Fin 7, ⌊F (q k)⌋ % 60 = (c : ℤ) := by
    intro k
    have hc : col (q k) = c := hmono ⟨heptPts r k, Set.mem_range_self k⟩
    have hval : Int.toNat (⌊F (q k)⌋ % 60) = (c : ℕ) := congr_arg Fin.val hc
    have h0 : 0 ≤ ⌊F (q k)⌋ % 60 := Int.emod_nonneg _ (by norm_num)
    omega
  let m : Fin 7 → ℤ := fun k ↦ ⌊F (q k)⌋ / 60
  let ε : Fin 7 → ℝ := fun k ↦ F (q k) - (⌊F (q k)⌋ : ℝ)
  have hF_eq : ∀ k : Fin 7, F (q k) = (c : ℝ) + 60 * (m k : ℝ) + ε k := by
    intro k
    have hdiv : 60 * m k + (c : ℤ) = ⌊F (q k)⌋ := by
      have hm := hmod k
      dsimp only [m]
      omega
    have hdivR : (60 : ℝ) * (m k : ℝ) + (c : ℝ) = (⌊F (q k)⌋ : ℝ) := by
      exact_mod_cast hdiv
    dsimp only [ε]
    linarith
  have hε0 : ∀ k : Fin 7, 0 ≤ ε k := fun k ↦ sub_nonneg.mpr (Int.floor_le (F (q k)))
  have hε1 : ∀ k : Fin 7, ε k < 1 := fun k ↦ sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (F (q k)))
  rw [Fin.sum_univ_seven] at henergy
  simp_rw [hF_eq] at henergy
  dsimp only [heptWeight] at henergy
  push_cast at henergy
  let M : ℤ := 2 * m 0 - 2 * m 1 - 2 * m 2 + 2 * m 3 + 2 * m 4 - m 5 - m 6
  have hMR : (60 : ℝ) * (M : ℝ) +
      (2 * ε 0 - 2 * ε 1 - 2 * ε 2 + 2 * ε 3 + 2 * ε 4 - ε 5 - ε 6) = -24 := by
    have hcast : (M : ℝ) =
        2 * (m 0 : ℝ) - 2 * (m 1 : ℝ) - 2 * (m 2 : ℝ) + 2 * (m 3 : ℝ) + 2 * (m 4 : ℝ) -
        (m 5 : ℝ) - (m 6 : ℝ) := by
      dsimp only [M]
      push_cast
      ring
    rw [hcast]
    linarith
  have hM_gt : (-1 : ℝ) < (M : ℝ) := by
    linarith [hε0 0, hε1 0, hε0 1, hε1 1, hε0 2, hε1 2, hε0 3, hε1 3,
      hε0 4, hε1 4, hε0 5, hε1 5, hε0 6, hε1 6]
  have hM_lt : (M : ℝ) < (0 : ℝ) := by
    linarith [hε0 0, hε1 0, hε0 1, hε1 1, hε0 2, hε1 2, hε0 3, hε1 3,
      hε0 4, hε1 4, hε0 5, hε1 5, hε0 6, hε1 6]
  have hM1 : (-1 : ℤ) < M := by exact_mod_cast hM_gt
  have hM2 : M < 0 := by exact_mod_cast hM_lt
  omega


end Erdos174
