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
public import Erdos706.Ws38.LineIntegration
public import Erdos706.Ws38.SpectralTransfer
public import Erdos706.Ws38Cert

/-!
# Bridge from Haar Rigidity on `D` to the Erdős Problem 706 Disproof

Instantiates `SpectralPlaneData` using the algebraic plane `(EAlg, KAlg)` from
`AlgebraicPlane.lean`, transfers wild-measure Fourier vanishing on `D` to
`HaarRigidityHyp algSpectralPlane`, and combines `exists_finite_noncolorable_of_plane`
with `Erdos706.asymptotic_closing` to disprove the polynomial upper bound for
Erdős Problem 706 conditional on Haar rigidity.
-/

@[expose] public section


open Complex MeasureTheory Filter Topology
open scoped EuclideanGeometry InnerProductSpace

namespace Erdos706.Ws38

/- ### 1. Instantiation of `SpectralPlaneData` on `(EAlg, KAlg)` -/

/-- The `ℚ`-submodule of `ℝ²` given by the image of `toR2 : EAlg →+ ℝ²`. -/
noncomputable def EAlgSubmodule : Submodule ℚ ℝ² where
  carrier := Set.range toR2
  add_mem' := by
    rintro _ _ ⟨z, rfl⟩ ⟨w, rfl⟩
    exact ⟨z + w, toR2.map_add z w⟩
  zero_mem' := ⟨0, toR2.map_zero⟩
  smul_mem' := by
    rintro q _ ⟨z, rfl⟩
    refine ⟨⟨(q : ℂ), rat_mem_EAlg q⟩ * z, ?_⟩
    have hq : ((⟨(q : ℂ), rat_mem_EAlg q⟩ * z : EAlg) : ℂ) = (q : ℝ) • (z : ℂ) := by
      simp [Complex.real_smul]
    change cToR2 ((⟨(q : ℂ), rat_mem_EAlg q⟩ * z : EAlg) : ℂ) = q • cToR2 (z : ℂ)
    rw [hq, cToR2.map_smul]
    ext i
    simp [PiLp.smul_apply, Rat.smul_def]

instance : Countable EAlgSubmodule :=
  Function.Injective.countable
    (f := fun x : EAlgSubmodule =>
      (⟨cToR2.symm (x : ℝ²), by
        rcases x.2 with ⟨z, hz⟩
        rw [← hz]
        change cToR2.symm (cToR2 (z : ℂ)) ∈ EAlg
        simp [z.2]⟩ : EAlg))
    (fun _ _ h => Subtype.ext (cToR2.symm.injective (congrArg Subtype.val h)))

private lemma rotKAlg_one (ξ : ℝ²) : rotKAlg 1 ξ = ξ := by
  change cToR2 ((((1 : KAlg) : Circle) : ℂ) * cToR2.symm ξ) = ξ
  simp

private lemma rotKAlg_mul (u v : KAlg) (ξ : ℝ²) :
    rotKAlg (u * v) ξ = rotKAlg u (rotKAlg v ξ) := by
  change cToR2 ((((u * v : KAlg) : Circle) : ℂ) * cToR2.symm ξ) =
    cToR2 (((u : Circle) : ℂ) * cToR2.symm (cToR2 (((v : Circle) : ℂ) * cToR2.symm ξ)))
  rw [cToR2.symm_apply_apply]
  congr 1
  have hmul : (((u * v : KAlg) : Circle) : ℂ) = ((u : Circle) : ℂ) * ((v : Circle) : ℂ) :=
    Circle.coe_mul (u : Circle) (v : Circle)
  rw [hmul, mul_assoc]

/-- The linear isometry equivalence on `ℝ²` corresponding to rotation by `u : KAlg`. -/
noncomputable def rotKAlgEquiv (u : KAlg) : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toLinearEquiv :=
    { toLinearMap := (rotKAlg u).toLinearMap
      invFun := rotKAlg u⁻¹
      left_inv := fun ξ => by
        change rotKAlg u⁻¹ (rotKAlg u ξ) = ξ
        rw [← rotKAlg_mul, inv_mul_cancel, rotKAlg_one]
      right_inv := fun ξ => by
        change rotKAlg u (rotKAlg u⁻¹ ξ) = ξ
        rw [← rotKAlg_mul, mul_inv_cancel, rotKAlg_one] }
  norm_map' := (rotKAlg u).norm_map

/-- Group homomorphism `KAlg →* (ℝ² ≃ₗᵢ[ℝ] ℝ²)` induced by `rotKAlg`. -/
noncomputable def rotKAlgHom : KAlg →* (ℝ² ≃ₗᵢ[ℝ] ℝ²) where
  toFun := rotKAlgEquiv
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro ξ
    exact rotKAlg_one ξ
  map_mul' u v := by
    apply LinearIsometryEquiv.ext
    intro ξ
    exact rotKAlg_mul u v ξ

/-- The algebraic plane `(EAlg, KAlg)` packaged as a `SpectralPlaneData`. -/
noncomputable def algSpectralPlane : SpectralPlaneData where
  E := EAlgSubmodule
  K := KAlg
  act := rotKAlgHom
  act_mem := by
    rintro u ⟨_, z, rfl⟩
    exact ⟨KAlg.toEAlg u * z, (rotKAlg_toR2 u z).symm⟩
  span_E := by
    rw [eq_top_iff]
    intro v _
    let e0 : ℝ² := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let e1 : ℝ² := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    have he0 : e0 ∈ (EAlgSubmodule : Set ℝ²) := by
      refine ⟨⟨(1 : ℚ), rat_mem_EAlg 1⟩, ?_⟩
      simpa [e0] using toR2_rat 1
    have he1 : e1 ∈ (EAlgSubmodule : Set ℝ²) := by
      refine ⟨⟨((1 : ℚ) : ℂ) * Complex.I, EAlg.mul_mem (rat_mem_EAlg 1) i_mem_EAlg⟩, ?_⟩
      simpa [e1] using toR2_rat_mul_I 1
    have hv : v = v 0 • e0 + v 1 • e1 := by
      ext i
      fin_cases i <;> simp [e0, e1]
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ (v 0) (Submodule.subset_span he0))
      (Submodule.smul_mem _ (v 1) (Submodule.subset_span he1))
  dense_K := by
    intro e he v hv
    rw [Metric.mem_sphere, dist_zero_right] at hv
    let z : ℂ := cToR2.symm (e : ℝ²)
    let w : ℂ := cToR2.symm v
    have hz_norm : ‖z‖ = ‖(e : ℝ²)‖ := cToR2.symm.norm_map (e : ℝ²)
    have hw_norm : ‖w‖ = ‖(e : ℝ²)‖ := (cToR2.symm.norm_map v).trans hv
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply he
      have : ‖(e : ℝ²)‖ = 0 := by rw [← hz_norm, hz0, norm_zero]
      exact norm_eq_zero.mp this
    have hdiv_norm : ‖w / z‖ = 1 := by
      rw [norm_div, hw_norm, hz_norm, div_self (norm_ne_zero_iff.mpr he)]
    let u₀ : Circle := ⟨w / z, mem_sphere_zero_iff_norm.mpr hdiv_norm⟩
    let f : Circle → ℝ² := fun u => cToR2 ((u : ℂ) * z)
    have hf_cont : Continuous f :=
      cToR2.continuous.comp (continuous_subtype_val.mul continuous_const)
    have hf_u₀ : f u₀ = v := by
      simp only [f, u₀, div_mul_cancel₀ _ hz_ne, w, cToR2.apply_symm_apply]
    have hu₀_cl : u₀ ∈ closure (KAlg : Set Circle) := by
      rw [dense_KAlg.closure_eq]
      trivial
    have hv_cl : v ∈ closure (f '' (KAlg : Set Circle)) :=
      image_closure_subset_closure_image hf_cont ⟨u₀, hu₀_cl, hf_u₀⟩
    have himg : f '' (KAlg : Set Circle) =
        Set.range (fun u : KAlg => rotKAlgHom u (e : ℝ²)) := by
      ext y
      simp only [Set.mem_image, SetLike.mem_coe, Set.mem_range]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, hu⟩, rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨(u : Circle), u.2, rfl⟩
    rwa [himg] at hv_cl

/- ### 2. Transfer of Haar rigidity from `D` to `DualE algSpectralPlane` -/

/-- Additive group equivalence `EAlg ≃+ algSpectralPlane.E` induced by `toR2`. -/
noncomputable def eAlgEquiv : EAlg ≃+ algSpectralPlane.E where
  toFun z := ⟨toR2 z, z, rfl⟩
  invFun x :=
    ⟨cToR2.symm (x : ℝ²), by
      rcases x.2 with ⟨z, hz⟩
      rw [← hz]
      change cToR2.symm (cToR2 (z : ℂ)) ∈ EAlg
      simp [z.2]⟩
  left_inv z := Subtype.ext (cToR2.symm_apply_apply (z : ℂ))
  right_inv x := Subtype.ext (cToR2.apply_symm_apply (x : ℝ²))
  map_add' z w := Subtype.ext (toR2.map_add z w)

/-- Canonical bijection `DualE algSpectralPlane ≃ D` induced by `eAlgEquiv`. -/
noncomputable def dualEquiv : DualE algSpectralPlane ≃ D where
  toFun χ :=
    { toFun := fun z => χ (eAlgEquiv z)
      map_zero_eq_one' := by rw [map_zero, AddChar.map_zero_eq_one]
      map_add_eq_mul' := fun z w => by rw [map_add, AddChar.map_add_eq_mul] }
  invFun d :=
    { toFun := fun x => d (eAlgEquiv.symm x)
      map_zero_eq_one' := by rw [map_zero, AddChar.map_zero_eq_one]
      map_add_eq_mul' := fun x y => by rw [map_add, AddChar.map_add_eq_mul] }
  left_inv χ := by
    apply AddChar.ext
    intro x
    change χ (eAlgEquiv (eAlgEquiv.symm x)) = χ x
    rw [eAlgEquiv.apply_symm_apply]
  right_inv d := by
    apply AddChar.ext
    intro z
    change d (eAlgEquiv.symm (eAlgEquiv z)) = d z
    rw [eAlgEquiv.symm_apply_apply]

lemma continuous_dualEquiv : Continuous dualEquiv := by
  rw [isInducing_coeFn_D.continuous_iff]
  refine continuous_pi fun z => ?_
  exact (continuous_apply (eAlgEquiv z)).comp
    (isInducing_coe_dualE algSpectralPlane).continuous

lemma dualEquiv_dualKAct (u : KAlg) (χ : DualE algSpectralPlane) :
    dualEquiv (dualKAct algSpectralPlane u χ) = u • dualEquiv χ := by
  apply AddChar.ext
  intro z
  change χ (kAct algSpectralPlane u (eAlgEquiv z)) =
    χ (eAlgEquiv (KAlg.toEAlg u * z))
  congr 1

lemma dualEquiv_jMap (ξ : ℝ²) : dualEquiv (jMap algSpectralPlane ξ) = j ξ := by
  apply AddChar.ext
  intro z
  change Circle.exp (inner ℝ (toR2 z) ξ) = Circle.exp ⟪ξ, toR2 z⟫_ℝ
  rw [real_inner_comm]

lemma dualEquiv_preimage_C_sub :
    dualEquiv ⁻¹' C_sub = Set.range (jMap algSpectralPlane) := by
  ext χ
  simp only [Set.mem_preimage, C_sub, Set.mem_range]
  constructor
  · rintro ⟨ξ, hξ⟩
    exact ⟨ξ, dualEquiv.injective ((dualEquiv_jMap ξ).trans hξ)⟩
  · rintro ⟨ξ, rfl⟩
    exact ⟨ξ, (dualEquiv_jMap ξ).symm⟩

/-- Transfer of Haar rigidity (vanishing of non-trivial Fourier modes for wild measures on `D`)
to `HaarRigidityHyp algSpectralPlane`. -/
theorem haarRigidityHyp_of_wild_zero
    (h_rigid : ∀ (ν : Measure D), Wild ν →
      ∀ z : EAlg, z ≠ 0 → ∫ d : D, ψ z d ∂ν = 0) :
    HaarRigidityHyp algSpectralPlane := by
  constructor
  intro ν hK hrange
  let c : ENNReal := (ν : Measure (DualE algSpectralPlane)) Set.univ
  refine ⟨c, ?_⟩
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact Measure.measure_univ_eq_zero.mp hc
  · have hc_top : c ≠ ⊤ := measure_ne_top (ν : Measure (DualE algSpectralPlane)) Set.univ
    let ν_norm : Measure (DualE algSpectralPlane) :=
      c⁻¹ • (ν : Measure (DualE algSpectralPlane))
    have hν_prob : IsProbabilityMeasure ν_norm :=
      ⟨by simp [ν_norm, c, ENNReal.inv_mul_cancel hc hc_top]⟩
    let μD : Measure D := ν_norm.map dualEquiv
    have hWild : Wild μD := by
      refine ⟨(Measure.isProbabilityMeasure_map_iff continuous_dualEquiv.measurable.aemeasurable).mpr hν_prob,
        fun u => ?_, ?_⟩
      · dsimp only [μD]
        rw [Measure.map_map (continuous_const_smul u).measurable
          continuous_dualEquiv.measurable]
        have hcomp : (fun d : D => u • d) ∘ dualEquiv =
            dualEquiv ∘ dualKAct algSpectralPlane u :=
          funext fun χ => (dualEquiv_dualKAct u χ).symm
        rw [hcomp, ← Measure.map_map continuous_dualEquiv.measurable
          (continuous_dualKAct algSpectralPlane u).measurable]
        have hinv : ν_norm.map (dualKAct algSpectralPlane u) = ν_norm := by
          ext s hs
          rw [Measure.map_apply (continuous_dualKAct algSpectralPlane u).measurable hs]
          simp only [ν_norm, Measure.smul_apply, smul_eq_mul]
          rw [← Measure.map_apply (continuous_dualKAct algSpectralPlane u).measurable hs, hK u]
        rw [hinv]
      · dsimp only [μD]
        rw [Measure.map_apply continuous_dualEquiv.measurable measurableSet_C_sub,
          dualEquiv_preimage_C_sub]
        simp [ν_norm, hrange]
    have hfin_rhs : IsFiniteMeasure (c • haarD algSpectralPlane) :=
      ⟨by simp [hc_top.lt_top]⟩
    let μ_target : FiniteMeasure (DualE algSpectralPlane) :=
      ⟨c • haarD algSpectralPlane, hfin_rhs⟩
    suffices h_eq : ν = μ_target from congrArg FiniteMeasure.toMeasure h_eq
    refine finiteMeasure_dualE_ext algSpectralPlane fun w => ?_
    change ∫ χ : DualE algSpectralPlane, ((χ w : Circle) : ℂ)
        ∂(ν : Measure (DualE algSpectralPlane)) =
      ∫ χ : DualE algSpectralPlane, ((χ w : Circle) : ℂ)
        ∂(c • haarD algSpectralPlane)
    rw [integral_smul_measure, integral_eval_haarD algSpectralPlane w]
    by_cases hw : w = 0
    · subst hw
      simp [c, Measure.real_def]
    · simp only [hw, ↓reduceIte, smul_zero]
      let z : EAlg := eAlgEquiv.symm w
      have hz : z ≠ 0 := by
        intro hz0
        apply hw
        have h1 : eAlgEquiv z = eAlgEquiv 0 := congrArg eAlgEquiv hz0
        rw [eAlgEquiv.apply_symm_apply, map_zero] at h1
        exact h1
      have h0 := h_rigid μD hWild z hz
      dsimp only [μD] at h0
      rw [integral_map continuous_dualEquiv.measurable.aemeasurable
        (ψ z).continuous.aestronglyMeasurable] at h0
      have hfun : (fun χ : DualE algSpectralPlane => ψ z (dualEquiv χ)) =
          fun χ : DualE algSpectralPlane => ((χ w : Circle) : ℂ) := by
        ext χ
        change ((χ (eAlgEquiv z) : Circle) : ℂ) = ((χ w : Circle) : ℂ)
        rw [eAlgEquiv.apply_symm_apply]
      rw [hfun] at h0
      dsimp only [ν_norm] at h0
      rw [integral_smul_measure] at h0
      have hcinv : (c⁻¹).toReal ≠ 0 := by
        rw [ENNReal.toReal_inv]
        exact inv_ne_zero (ENNReal.toReal_ne_zero.mpr ⟨hc, hc_top⟩)
      exact (smul_eq_zero.mp h0).resolve_left hcinv

/- ### 3. Disproof of Erdős Problem 706 from Haar rigidity -/

/-- Disproof of the polynomial chromatic bound in Erdős Problem 706 conditional on Haar rigidity
for wild `KAlg`-invariant probability measures on `D`. -/
theorem not_erdos_706_of_haar_rigidity
    (h_rigid : ∀ (ν : Measure D), Wild ν →
      ∀ z : EAlg, z ≠ 0 → ∫ d : D, ψ z d ∂ν = 0) :
    ¬ (∃ C : ℕ, ∀ᶠ r : ℕ in Filter.atTop,
      ∀ (P : Finset ℝ²) (A : Finset ℝ), A.card = r → (∀ a ∈ A, 0 < a) →
        (SimpleGraph.DistancePlaneGraph (A : Set ℝ) (P : Set ℝ²)).chromaticNumber ≤
          (r ^ C : ℕ)) := by
  have hHaar : HaarRigidityHyp algSpectralPlane := haarRigidityHyp_of_wild_zero h_rigid
  refine Erdos706.asymptotic_closing fun r hr => ?_
  let A : Finset ℝ := (Finset.range r).image (fun i => ((160000 : ℝ) ^ i))
  have hA_rad : ∀ d ∈ A, ∃ z : algSpectralPlane.E, ‖(z : ℝ²)‖ = d := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
    let q : ℚ := (160000 : ℚ) ^ i
    refine ⟨eAlgEquiv ⟨(q : ℂ), rat_mem_EAlg q⟩, ?_⟩
    change ‖toR2 ⟨(q : ℂ), rat_mem_EAlg q⟩‖ = (160000 : ℝ) ^ i
    rw [norm_toR2]
    change ‖(q : ℂ)‖ = (160000 : ℝ) ^ i
    have hqC : (q : ℂ) = (((160000 : ℝ) ^ i : ℝ) : ℂ) := by
      simp [q]
    rw [hqC, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnot := exists_finite_noncolorable_of_plane algSpectralPlane hHaar r hr hA_rad
  dsimp only at hnot
  push Not at hnot
  obtain ⟨S, hS⟩ := hnot
  refine ⟨S.image Subtype.val, A, ?_, ?_, hS⟩
  · have hinj : Function.Injective (fun i : ℕ => ((160000 : ℝ) ^ i)) :=
      (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 160000)).injective
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    positivity

end Erdos706.Ws38
