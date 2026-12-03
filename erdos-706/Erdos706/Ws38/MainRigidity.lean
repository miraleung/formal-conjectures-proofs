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
public import Erdos706.Ws38.CompactTower
public import Erdos706.Ws38.ConditionalAverages
public import Erdos706.Ws38.HaarRigidity
public import Erdos706.Ws38.RelativeSingularity

/-!
# Main Haar Rigidity Theorem for Wild Measures on `D`

Combines the compact tower factor construction (`CompactTower`), relative singularity of the
conditional difference law (`RelativeSingularity`), conditional multiplicative average
equidistribution (`ConditionalAverages`), and the ergodic factor Haar rigidity theorem
(`HaarRigidity`), together with ergodic decomposition, to prove `wild_haar_rigidity`.
-/

@[expose] public section


open Complex MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace Erdos706.Ws38

lemma condDiffPsiProp_condDiffLaw (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor) :
    @CondDiffPsiProp Y.m borelSpaceD μ (condDiffLaw μ Y.m) := by
  intro z
  unfold condDiffLaw
  have hdiff : Measurable (fun p : D × D ↦ p.2 * p.1⁻¹) :=
    (continuous_snd.mul continuous_fst.inv).measurable
  rw [integral_map hdiff.aemeasurable (ψ z).continuous.aestronglyMeasurable]
  have hψ_prod : (fun p : D × D ↦ ψ z (p.2 * p.1⁻¹)) =
      fun p : D × D ↦ ψ z p.2 * star (ψ z p.1) := by
    ext ⟨x, y⟩
    simp only [ψ_apply, AddChar.mul_apply, AddChar.inv_apply, Circle.coe_mul]
    rw [← ψ_apply z y, ← ψ_apply (-z) x, ← star_ψ z]
    rfl
  rw [hψ_prod]
  have hint_prod : Integrable (fun p : D × D ↦ ψ z p.2 * star (ψ z p.1))
      (relProdMeasure μ Y.m) := by
    refine Integrable.of_bound
      (((ψ z).continuous.comp continuous_snd).mul
        ((ψ z).continuous.comp continuous_fst).star).aestronglyMeasurable 1
      (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    simp [ψ_apply, Circle.norm_coe]
  rw [integral_relProdMeasure μ Y hint_prod]
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  have h_inner : ∀ w : D,
      (∫ x, ∫ y, ψ z y * star (ψ z x) ∂(κ w) ∂(κ w)) =
        ((‖∫ y, ψ z y ∂(κ w)‖ ^ 2 : ℝ) : ℂ) := by
    intro w
    have h1 : ∀ x : D,
        (∫ y, ψ z y * star (ψ z x) ∂(κ w)) = (∫ y, ψ z y ∂(κ w)) * star (ψ z x) :=
      fun x ↦ integral_mul_const _ _
    simp_rw [h1]
    rw [integral_const_mul]
    simp_rw [Complex.star_def]
    rw [integral_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h_outer : (fun w ↦ ∫ x, ∫ y, ψ z y * star (ψ z x) ∂(κ w) ∂(κ w)) =
      fun w ↦ ((‖∫ y, ψ z y ∂(κ w)‖ ^ 2 : ℝ) : ℂ) := funext h_inner
  rw [h_outer]
  have hψ_int : Integrable (ψ z) μ :=
    (ψ z).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcond := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hψ_int
  have h_ae : (fun w ↦ (‖∫ y, ψ z y ∂(κ w)‖ ^ 2 : ℝ)) =ᵐ[μ]
      fun w ↦ ‖μ[ψ z | Y.m] w‖ ^ 2 := by
    filter_upwards [hcond] with w hw
    rw [hw]
  rw [integral_complex_ofReal, integral_congr_ae h_ae]

lemma compProd_condExpKernel_eq_relProdMeasure (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) :
    CondAvg.relProdMeasure μ ⟨Y.m, Y.le⟩ = relProdMeasure μ Y.m := by
  unfold CondAvg.relProdMeasure
  let κ := @ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m
  let κ' : @ProbabilityTheory.Kernel D D borelD borelD :=
    κ.comap id ((@measurable_id D Y.m).mono Y.le le_rfl)
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.compProd_apply (hA.prod hB)]
  have h_lhs : (∫⁻ z, κ' z (Prod.mk z ⁻¹' (A ×ˢ B)) ∂μ) =
      ENNReal.ofReal (∫ z, A.indicator (fun _ ↦ (1 : ℝ)) z * (κ z B).toReal ∂μ) := by
    have h_ae : (fun z ↦ κ' z (Prod.mk z ⁻¹' (A ×ˢ B))) =
        fun z ↦ ENNReal.ofReal (A.indicator (fun _ ↦ (1 : ℝ)) z * (κ z B).toReal) := by
      ext z
      by_cases hz : z ∈ A
      · have hpre : Prod.mk z ⁻¹' (A ×ˢ B) = B := by ext y; simp [hz]
        rw [hpre, Set.indicator_of_mem hz, one_mul, ProbabilityTheory.Kernel.comap_apply,
          id_eq, ENNReal.ofReal_toReal (measure_ne_top (κ z) B)]
      · have hpre : Prod.mk z ⁻¹' (A ×ˢ B) = ∅ := by ext y; simp [hz]
        rw [hpre, Set.indicator_of_notMem hz, zero_mul, ENNReal.ofReal_zero, measure_empty]
    rw [h_ae]
    have h_int :
        Integrable (fun z ↦ A.indicator (fun _ ↦ (1 : ℝ)) z * (κ z B).toReal) μ := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z ↦ ?_)
      · exact ((measurable_const.indicator hA).mul
          (((ProbabilityTheory.Kernel.measurable_coe κ hB).ennreal_toReal).mono
            Y.le le_rfl)).aestronglyMeasurable
      · rw [norm_mul, Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
          Real.norm_of_nonneg ENNReal.toReal_nonneg]
        refine (mul_le_of_le_one_left ENNReal.toReal_nonneg (by by_cases hz : z ∈ A <;> simp [hz])).trans ?_
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : κ z B ≤ 1)
    rw [ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ fun z ↦
      mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) ENNReal.toReal_nonneg)]
  have h_rhs : relProdMeasure μ Y.m (A ×ˢ B) =
      ENNReal.ofReal (∫ z, (κ z A).toReal * (κ z B).toReal ∂μ) := by
    unfold relProdMeasure
    rw [Measure.bind_apply (hA.prod hB) (ProbabilityTheory.Kernel.aemeasurable _)]
    have h_ae : (fun z ↦ relProdKernel μ Y.m z (A ×ˢ B)) =
        fun z ↦ ENNReal.ofReal ((κ z A).toReal * (κ z B).toReal) := by
      ext z
      rw [relProdKernel_apply μ Y z, Measure.prod_prod,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top _ A),
        ENNReal.ofReal_toReal (measure_ne_top _ B)]
    rw [h_ae]
    have h_int : Integrable (fun z ↦ (κ z A).toReal * (κ z B).toReal) μ := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z ↦ ?_)
      · exact ((((ProbabilityTheory.Kernel.measurable_coe κ hA).ennreal_toReal).mono
            Y.le le_rfl).mul
          (((ProbabilityTheory.Kernel.measurable_coe κ hB).ennreal_toReal).mono
            Y.le le_rfl)).aestronglyMeasurable
      · rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact (mul_le_mul
          (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : κ z A ≤ 1))
          (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : κ z B ≤ 1))
          ENNReal.toReal_nonneg zero_le_one).trans_eq (one_mul 1)
    rw [ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ fun z ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  rw [h_lhs, h_rhs]
  congr 1
  have hA_int : Integrable (A.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have h_condA := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hA_int
  have h_κA : (fun z ↦ (κ z A).toReal) =ᵐ[μ] μ[A.indicator fun _ ↦ (1 : ℝ) | Y.m] := by
    filter_upwards [h_condA] with z hz
    rw [hz]
    simp [κ, integral_indicator hA, Measure.real_def]
  have h_κB_sm : StronglyMeasurable[Y.m] (fun z ↦ (κ z B).toReal) :=
    ((ProbabilityTheory.Kernel.measurable_coe κ hB).ennreal_toReal).stronglyMeasurable
  have h_mul_int :
      Integrable (fun z ↦ (A.indicator fun _ ↦ (1 : ℝ)) z * (κ z B).toReal) μ := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z ↦ ?_)
    · exact ((measurable_const.indicator hA).mul
        (h_κB_sm.mono Y.le).measurable).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _),
        Real.norm_of_nonneg ENNReal.toReal_nonneg]
      refine (mul_le_of_le_one_left ENNReal.toReal_nonneg (by by_cases hz : z ∈ A <;> simp [hz])).trans ?_
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : κ z B ≤ 1)
  have h_ce_mul : μ[fun z ↦ (κ z B).toReal * (A.indicator fun _ ↦ (1 : ℝ)) z | Y.m] =ᵐ[μ]
      fun z ↦ (κ z B).toReal * μ[A.indicator fun _ ↦ (1 : ℝ) | Y.m] z :=
    condExp_mul_of_stronglyMeasurable_left h_κB_sm
      (h_mul_int.congr (ae_of_all _ fun z ↦ mul_comm _ _)) hA_int
  calc ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) z * (κ z B).toReal ∂μ
      = ∫ z, (κ z B).toReal * A.indicator (fun _ ↦ (1 : ℝ)) z ∂μ := by
          simp_rw [mul_comm]
    _ = ∫ z, μ[fun z ↦ (κ z B).toReal * A.indicator (fun _ ↦ (1 : ℝ)) z | Y.m] z ∂μ :=
          (integral_condExp Y.le).symm
    _ = ∫ z, (κ z B).toReal * μ[A.indicator fun _ ↦ (1 : ℝ) | Y.m] z ∂μ :=
          integral_congr_ae h_ce_mul
    _ = ∫ z, (κ z B).toReal * (κ z A).toReal ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [h_κA] with z hz
          rw [hz]
    _ = ∫ z, (κ z A).toReal * (κ z B).toReal ∂μ := by simp_rw [mul_comm]

lemma condMultAvgProp_of_diagErgodic (μ : Measure D) [IsProbabilityMeasure μ]
    (hμ : Wild μ) (Y : KAlgFactor)
    (h_erg : IsDiagKAlgErgodicTower (relProdMeasure μ Y.m)) :
    @CondMultAvgProp Y.m borelSpaceD μ := by
  intro Φ hΦ l _ v hv_meas hv_bdd n hn_inj hn_ne
  have hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ :=
    fun u ↦ ⟨(continuous_const_smul u).measurable, hμ.kAlg_invariant u⟩
  have h_erg' : CondAvg.IsDiagKAlgErgodic (CondAvg.relProdMeasure μ ⟨Y.m, Y.le⟩) := by
    rw [compProd_condExpKernel_eq_relProdMeasure μ Y]
    exact h_erg
  exact CondAvg.condExp_mult_avg_tendsto_zero ⟨Y.m, Y.le⟩ hmp Y.smul_measurable h_erg'
    ⟨hΦ.1, hΦ.2⟩ l n hn_ne hn_inj v hv_meas hv_bdd

/-- **Theorem 1.1 (Haar Rigidity for Wild Measures on `D`)**:
Every wild `KAlg`-invariant probability measure on `D` has vanishing Fourier coefficients
at all nonzero `z ∈ EAlg`. -/
theorem wild_haar_rigidity :
    ∀ (ν : Measure D), Wild ν → ∀ z : EAlg, z ≠ 0 → ∫ d : D, ψ z d ∂ν = 0 := by
  intro ν hν z hz
  have := hν.isProb
  have hmp_ν : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) ν ν :=
    fun u ↦ ⟨(continuous_const_smul u).measurable, hν.kAlg_invariant u⟩
  refine CondAvg.integral_psi_eq_zero_of_ergodic hmp_ν hν.c_sub_zero ?_ hz
  intro μ hμ_erg hμ_mp hμ_C w hw
  have := hμ_erg.1
  have hWild_μ : Wild μ := ⟨hμ_erg.1, fun u ↦ (hμ_mp u).map_eq, hμ_C⟩
  obtain ⟨Y, hY_tower, hY_diag⟩ := exists_compact_tower_ergodic hμ_erg hμ_mp
  have hνY : Wild (condDiffLaw μ Y.m) :=
    wild_condDiffLaw_of_compactTower hWild_μ hμ_erg hY_tower
  let E : ErgodicFactorData :=
    { μ := μ
      hμ := hWild_μ
      ergodic := hμ_erg.2
      νY := condDiffLaw μ Y.m
      hνY := hνY
      mY := Y.m
      hmY := Y.le
      smul_mY := Y.smul_measurable
      condDiff_psi := condDiffPsiProp_condDiffLaw μ Y
      cond_mult_avg := condMultAvgProp_of_diagErgodic μ hWild_μ Y hY_diag }
  exact haar_rigidity_of_factor E w hw

end Erdos706.Ws38
