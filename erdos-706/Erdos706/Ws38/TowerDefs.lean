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
public import Erdos706.Ws38.LineIntegration

/-!
# Shared Compact Tower Definitions for Erdős Problem 706

Shared foundational definitions for `CompactTower.lean` (Lemma 3.1) and
`RelativeSingularity.lean` (Lemma 2.9):
- `KAlgFactor`, `KAlgFactor.bot`, `KAlgFactor.iSup`
- `relProdKernel`, `relProdMeasure`, `condDiffLaw`, `condDiffLawOf`
- `HasCompactApprox`, `IsCompactTowerFactor`, `IsKAlgErgodic`, `IsDiagKAlgErgodicTower`
-/


@[expose] public section

open Complex MeasureTheory Filter Topology ProbabilityTheory TopologicalSpace
open scoped ENNReal InnerProductSpace Pointwise

namespace Erdos706.Ws38

instance : PolishSpace D := by
  let _ : MetricSpace D := TopologicalSpace.metrizableSpaceMetric D
  exact inferInstance

/-- The canonical Borel σ-algebra on `D`. -/
noncomputable abbrev borelD : MeasurableSpace D := inferInstance

/-- Ergodicity of a `KAlg`-invariant probability measure `μ`. -/
def IsKAlgErgodic {α : Type*} [MeasurableSpace α] [MulAction KAlg α] (μ : Measure α) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ s : Set α, MeasurableSet s → (∀ u : KAlg, (fun a ↦ u • a) ⁻¹' s = s) →
      μ s = 0 ∨ μ s = 1

/-- Ergodicity of a Borel probability measure on `D × D` under the diagonal `KAlg`-action. -/
def IsDiagKAlgErgodicTower (μ₂ : Measure (D × D)) : Prop :=
  IsProbabilityMeasure μ₂ ∧
    ∀ s : Set (D × D), MeasurableSet s →
      (∀ u : KAlg, (fun p : D × D ↦ (u • p.1, u • p.2)) ⁻¹' s = s) →
      μ₂ s = 0 ∨ μ₂ s = 1

/-! ### 1. Conditional products and difference laws (Section 3.1) -/

/-- A `KAlg`-invariant sub-σ-algebra of the Borel σ-algebra on `D`. -/
structure IsKAlgInvSubalgebra (mY : MeasurableSpace D) : Prop where
  le : mY ≤ borelD
  smul_measurable : ∀ u : KAlg, @Measurable D D mY mY (fun d : D ↦ u • d)

/-- Bundled `KAlg`-invariant factor σ-algebra, avoiding `MeasurableSpace D` shadowing. -/
structure KAlgFactor where
  m : MeasurableSpace D
  le : m ≤ borelD
  smul_measurable : ∀ u : KAlg, @Measurable D D m m (fun d : D ↦ u • d)

lemma KAlgFactor.isKAlgInv (Y : KAlgFactor) : IsKAlgInvSubalgebra Y.m :=
  ⟨Y.le, Y.smul_measurable⟩

lemma isKAlgInvSubalgebra_bot : IsKAlgInvSubalgebra (⊥ : MeasurableSpace D) where
  le := bot_le
  smul_measurable _ _ hs := by
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · exact @MeasurableSet.empty D ⊥
    · exact @MeasurableSet.univ D ⊥

lemma isKAlgInvSubalgebra_iSup {ι : Sort*} {m : ι → MeasurableSpace D}
    (hm : ∀ i, IsKAlgInvSubalgebra (m i)) : IsKAlgInvSubalgebra (⨆ i, m i) where
  le := iSup_le fun i ↦ (hm i).le
  smul_measurable u := by
    have hgen : (⨆ i, m i) =
        MeasurableSpace.generateFrom (⋃ i, {s : Set D | @MeasurableSet D (m i) s}) := by
      apply le_antisymm
      · refine iSup_le fun i s hs ↦ MeasurableSpace.measurableSet_generateFrom ?_
        exact Set.mem_iUnion.mpr ⟨i, hs⟩
      · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
        exact le_iSup m i s hi
    have h_meas : @Measurable D D (⨆ i, m i)
        (MeasurableSpace.generateFrom (⋃ i, {s : Set D | @MeasurableSet D (m i) s}))
        (fun d : D ↦ u • d) := by
      refine @measurable_generateFrom D D (⨆ i, m i) _ _ fun s hs ↦ ?_
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
      exact le_iSup m i _ ((hm i).smul_measurable u hi)
    rwa [← hgen] at h_meas

lemma isKAlgInvSubalgebra_generateFrom {S : Set (Set D)}
    (hS_meas : ∀ s ∈ S, MeasurableSet[borelD] s)
    (hS_inv : ∀ u : KAlg, ∀ s ∈ S, @MeasurableSet D (MeasurableSpace.generateFrom S)
      ((fun d : D ↦ u • d) ⁻¹' s)) :
    IsKAlgInvSubalgebra (MeasurableSpace.generateFrom S) where
  le := MeasurableSpace.generateFrom_le hS_meas
  smul_measurable u :=
    @measurable_generateFrom D D (MeasurableSpace.generateFrom S) _ _ (hS_inv u)

structure BoxedMS where
  m : MeasurableSpace D

/-- Conditional product kernel `z ↦ (condExpKernel μ (mY ⊓ borelD) z).prod ...`
viewed as a kernel on `(D, borelD)`. -/
noncomputable def relProdKernelAux (μ : Measure D) [IsFiniteMeasure μ]
    (mY : BoxedMS) :
    @ProbabilityTheory.Kernel D (D × D) borelD
      (@Prod.instMeasurableSpace D D borelD borelD) :=
  let m' := mY.m ⊓ borelD
  let κ : @ProbabilityTheory.Kernel D D m' borelD :=
    @ProbabilityTheory.condExpKernel D borelD _ μ _ m'
  let κ2 : @ProbabilityTheory.Kernel D (D × D) m'
      (@Prod.instMeasurableSpace D D borelD borelD) :=
    @ProbabilityTheory.Kernel.prod D D m' borelD D borelD κ κ
  @ProbabilityTheory.Kernel.comap D (D × D) m'
    (@Prod.instMeasurableSpace D D borelD borelD)
    D borelD κ2 id (measurable_id'' inf_le_right)

noncomputable def relProdKernel (μ : Measure D) [IsFiniteMeasure μ]
    (mY : MeasurableSpace D) :
    @ProbabilityTheory.Kernel D (D × D) borelD
      (@Prod.instMeasurableSpace D D borelD borelD) :=
  relProdKernelAux μ ⟨mY⟩

lemma relProdKernel_apply (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : KAlgFactor) (z : D) :
    relProdKernel μ Y.m z =
      (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z).prod
        (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) := by
  unfold relProdKernel relProdKernelAux
  rw [ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.prod_apply]
  have hm_eq : Y.m ⊓ borelD = Y.m := inf_eq_left.mpr Y.le
  change ((@ProbabilityTheory.condExpKernel D borelD _ μ _ (Y.m ⊓ borelD)) z).prod
    ((@ProbabilityTheory.condExpKernel D borelD _ μ _ (Y.m ⊓ borelD)) z) = _
  rw [hm_eq]

instance isMarkovKernel_relProdKernel (μ : Measure D) [IsProbabilityMeasure μ]
    (mY : MeasurableSpace D) :
    @ProbabilityTheory.IsMarkovKernel D (D × D) borelD
      (@Prod.instMeasurableSpace D D borelD borelD) (relProdKernel μ mY) := by
  unfold relProdKernel relProdKernelAux
  infer_instance

/-- Conditional product measure `μ_R = ∫ (κ z ⊗ κ z) dμ(z)` on `D × D`,
where `κ = condExpKernel μ mY`. -/
noncomputable def relProdMeasure (μ : Measure D) [IsFiniteMeasure μ]
    (mY : MeasurableSpace D) :
    @Measure (D × D) (@Prod.instMeasurableSpace D D borelD borelD) :=
  relProdKernel μ mY ∘ₘ μ

/-- Conditional difference law `(x, y) ↦ y * x⁻¹` under `relProdMeasure μ mY`. -/
noncomputable def condDiffLaw (μ : Measure D) [IsFiniteMeasure μ]
    (mY : MeasurableSpace D) :
    @Measure D borelD :=
  @Measure.map (D × D) D (@Prod.instMeasurableSpace D D borelD borelD) borelD
    (fun p : D × D ↦ p.2 * p.1⁻¹) (relProdMeasure μ mY)

/-- Conditional difference law `(x, y) ↦ d y * (d x)⁻¹` of a measurable map `d : D → D`
under `relProdMeasure μ mY`. -/
noncomputable def condDiffLawOf (μ : Measure D) [IsFiniteMeasure μ]
    (mY : MeasurableSpace D) (d : D → D) :
    @Measure D borelD :=
  @Measure.map (D × D) D (@Prod.instMeasurableSpace D D borelD borelD) borelD
    (fun p : D × D ↦ d p.2 * (d p.1)⁻¹) (relProdMeasure μ mY)

lemma condDiffLawOf_id (μ : Measure D) [IsFiniteMeasure μ] (mY : MeasurableSpace D) :
    condDiffLawOf μ mY id = condDiffLaw μ mY := rfl

instance isProbabilityMeasure_relProdMeasure (μ : Measure D) [IsProbabilityMeasure μ]
    (mY : MeasurableSpace D) : IsProbabilityMeasure (relProdMeasure μ mY) := by
  unfold relProdMeasure
  infer_instance

private lemma isProbabilityMeasure_condDiffLaw_aux (μ : Measure D) [IsProbabilityMeasure μ]
    (mY : BoxedMS) : IsProbabilityMeasure (condDiffLaw μ mY.m) := by
  unfold condDiffLaw
  exact (@Measure.isProbabilityMeasure_map_iff (D × D) D
    (@Prod.instMeasurableSpace D D borelD borelD) borelD _ _
    (continuous_snd.mul continuous_fst.inv).measurable.aemeasurable).mpr inferInstance

instance isProbabilityMeasure_condDiffLaw (μ : Measure D) [IsProbabilityMeasure μ]
    (mY : MeasurableSpace D) : IsProbabilityMeasure (condDiffLaw μ mY) :=
  isProbabilityMeasure_condDiffLaw_aux μ ⟨mY⟩

private lemma isProbabilityMeasure_condDiffLawOf_aux (μ : Measure D) [IsProbabilityMeasure μ]
    (mY : BoxedMS) {d : D → D} (hd : Measurable d) :
    IsProbabilityMeasure (condDiffLawOf μ mY.m d) := by
  unfold condDiffLawOf
  have hm : Measurable (fun p : D × D ↦ d p.2 * (d p.1)⁻¹) :=
    (continuous_snd.mul continuous_fst.inv).measurable.comp
      ((hd.comp measurable_fst).prodMk (hd.comp measurable_snd))
  exact (@Measure.isProbabilityMeasure_map_iff (D × D) D
    (@Prod.instMeasurableSpace D D borelD borelD) borelD _ _ hm.aemeasurable).mpr inferInstance

lemma isProbabilityMeasure_condDiffLawOf (μ : Measure D) [IsProbabilityMeasure μ]
    (mY : BoxedMS) {d : D → D} (hd : Measurable d) :
    IsProbabilityMeasure (condDiffLawOf μ mY.m d) :=
  isProbabilityMeasure_condDiffLawOf_aux μ mY hd

lemma integral_relProdMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure D) [IsProbabilityMeasure μ] (Y : KAlgFactor)
    {f : D × D → E} (hf : Integrable f (relProdMeasure μ Y.m)) :
    ∫ p, f p ∂(relProdMeasure μ Y.m) =
      ∫ z, ∫ x, ∫ y, f (x, y) ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z)
        ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z) ∂μ := by
  unfold relProdMeasure at hf ⊢
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  have h_eq := ProbabilityTheory.Kernel.integral_comp hf
  rw [h_eq]
  simp only [ProbabilityTheory.Kernel.const_apply]
  have hf_ae : ∀ᵐ z ∂μ, Integrable f (relProdKernel μ Y.m z) := by
    rw [← Measure.comp_eq_comp_const_apply] at hf
    exact Measure.ae_integrable_of_integrable_comp hf
  refine integral_congr_ae ?_
  filter_upwards [hf_ae] with z hz
  rw [relProdKernel_apply μ Y z] at hz ⊢
  exact integral_prod f hz

lemma condExp_comp_smul_ae_eq_sub {μ : Measure D} [IsProbabilityMeasure μ]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (Y : KAlgFactor) {f : D → ℂ} (hf : Integrable f μ) (u : KAlg) :
    μ[fun d ↦ f (u • d) | Y.m] =ᵐ[μ] fun d ↦ (μ[f | Y.m]) (u • d) := by
  have hfu : Integrable (fun d ↦ f (u • d)) μ :=
    (hmp u).integrable_comp hf.aestronglyMeasurable |>.mpr hf
  have hsm : StronglyMeasurable[Y.m] (fun d ↦ (μ[f | Y.m]) (u • d)) :=
    (stronglyMeasurable_condExp (m := Y.m) (μ := μ) (f := f)).comp_measurable
      (Y.smul_measurable u)
  have hint_rhs : Integrable (fun d ↦ (μ[f | Y.m]) (u • d)) μ :=
    (hmp u).integrable_comp
      (stronglyMeasurable_condExp.mono Y.le).aestronglyMeasurable |>.mpr
      integrable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq Y.le hfu
    (fun s _ _ ↦ hint_rhs.integrableOn) ?_ hsm.aestronglyMeasurable).symm
  intro s hs _
  let t : Set D := (fun d : D ↦ u⁻¹ • d) ⁻¹' s
  have ht_meas : MeasurableSet[Y.m] t := Y.smul_measurable u⁻¹ hs
  have hs_eq : (fun d : D ↦ u • d) ⁻¹' t = s := by
    ext d; simp [t, ← mul_smul]
  have heq1 : ∫ d in s, f (u • d) ∂μ = ∫ d in t, f d ∂μ := by
    rw [← integral_indicator (Y.le _ hs), ← integral_indicator (Y.le _ ht_meas)]
    have hind : (s.indicator (fun d ↦ f (u • d))) = fun d ↦ t.indicator f (u • d) := by
      ext d
      by_cases hd : d ∈ s
      · have hdt : u • d ∈ t := by simpa [← hs_eq] using hd
        simp [hd, hdt]
      · have hdt : u • d ∉ t := by simpa [← hs_eq] using hd
        simp [hd, hdt]
    rw [hind]
    exact (hmp u).integral_comp (Homeomorph.measurableEmbedding (Homeomorph.smul u))
      (t.indicator f)
  have heq2 : ∫ d in s, (μ[f | Y.m]) (u • d) ∂μ = ∫ d in t, (μ[f | Y.m]) d ∂μ := by
    rw [← integral_indicator (Y.le _ hs), ← integral_indicator (Y.le _ ht_meas)]
    have hind : (s.indicator (fun d ↦ (μ[f | Y.m]) (u • d))) =
        fun d ↦ t.indicator (μ[f | Y.m]) (u • d) := by
      ext d
      by_cases hd : d ∈ s
      · have hdt : u • d ∈ t := by simpa [← hs_eq] using hd
        simp [hd, hdt]
      · have hdt : u • d ∉ t := by simpa [← hs_eq] using hd
        simp [hd, hdt]
    rw [hind]
    exact (hmp u).integral_comp (Homeomorph.measurableEmbedding (Homeomorph.smul u))
      (t.indicator (μ[f | Y.m]))
  rw [heq1, heq2, setIntegral_condExp Y.le hf ht_meas]

lemma condExpKernel_smul_ae {μ : Measure D} [IsProbabilityMeasure μ]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (Y : KAlgFactor) (u : KAlg) :
    ∀ᵐ z ∂μ, Measure.map (fun d : D ↦ u • d) (ProbabilityTheory.condExpKernel μ Y.m z) =
      ProbabilityTheory.condExpKernel μ Y.m (u • z) := by
  have h_each : ∀ a : EAlg,
      ∀ᵐ z ∂μ, ∫ d, ψ a (u • d) ∂(ProbabilityTheory.condExpKernel μ Y.m z) =
        ∫ d, ψ a d ∂(ProbabilityTheory.condExpKernel μ Y.m (u • z)) := by
    intro a
    have hf : Integrable (ψ a) μ :=
      (ψ a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfu : Integrable (fun d ↦ ψ a (u • d)) μ :=
      ((ψ a).continuous.comp (continuous_const_smul u)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hfu
    have h2 := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel Y.le hf
    have h2u := (hmp u).quasiMeasurePreserving.ae h2
    have h3 := condExp_comp_smul_ae_eq_sub hmp Y hf u
    filter_upwards [h1, h2u, h3] with z hz1 hz2 hz3
    rw [← hz1, hz3]
    exact hz2
  have h_all : ∀ᵐ z ∂μ, ∀ a : EAlg,
      ∫ d, ψ a (u • d) ∂(ProbabilityTheory.condExpKernel μ Y.m z) =
        ∫ d, ψ a d ∂(ProbabilityTheory.condExpKernel μ Y.m (u • z)) :=
    ae_all_iff.mpr h_each
  filter_upwards [h_all] with z hz
  refine measure_ext_psi _ _ fun a ↦ ?_
  rw [integral_map (continuous_const_smul u).measurable.aemeasurable
    (ψ a).continuous.aestronglyMeasurable]
  exact hz a

lemma relProdMeasure_diag_smul {μ : Measure D} [IsProbabilityMeasure μ]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (Y : KAlgFactor) (u : KAlg) :
    Measure.map (fun p : D × D ↦ (u • p.1, u • p.2)) (relProdMeasure μ Y.m) =
      relProdMeasure μ Y.m := by
  unfold relProdMeasure
  have hmeas : Measurable (fun p : D × D ↦ (u • p.1, u • p.2)) :=
    ((continuous_const_smul u).comp continuous_fst).prodMk
      ((continuous_const_smul u).comp continuous_snd) |>.measurable
  rw [Measure.map_comp _ _ hmeas]
  have hmap_ae : ∀ᵐ z ∂μ,
      ((relProdKernel μ Y.m).map (fun p : D × D ↦ (u • p.1, u • p.2))) z =
        ((relProdKernel μ Y.m).comap (fun z : D ↦ u • z)
          (continuous_const_smul u).measurable) z := by
    filter_upwards [condExpKernel_smul_ae hmp Y u] with z hz
    rw [ProbabilityTheory.Kernel.map_apply _ hmeas, ProbabilityTheory.Kernel.comap_apply,
      relProdKernel_apply μ Y, relProdKernel_apply μ Y]
    change Measure.map (Prod.map (u • ·) (u • ·))
        ((@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z).prod
          (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m z)) =
      (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m (u • z)).prod
        (@ProbabilityTheory.condExpKernel D borelD _ μ _ Y.m (u • z))
    rw [← Measure.map_prod_map _ _ (continuous_const_smul u).measurable
      (continuous_const_smul u).measurable, hz]
  rw [Measure.comp_congr hmap_ae]
  have hcomp_comap : ((relProdKernel μ Y.m).comap (fun z : D ↦ u • z)
      (continuous_const_smul u).measurable) ∘ₘ μ =
      (relProdKernel μ Y.m) ∘ₘ (Measure.map (fun z : D ↦ u • z) μ) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _),
      Measure.bind_apply hs (ProbabilityTheory.Kernel.aemeasurable _),
      lintegral_map ((relProdKernel μ Y.m).measurable_coe hs)
        (continuous_const_smul u).measurable]
    simp only [ProbabilityTheory.Kernel.comap_apply]
  rw [hcomp_comap, (hmp u).map_eq]

lemma condDiffLawOf_kAlg_invariant {μ : Measure D} [IsProbabilityMeasure μ]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (Y : KAlgFactor) {d : D → D} (hd_meas : Measurable d)
    (hd_eq : ∀ u : KAlg, ∀ x : D, d (u • x) = u • d x) (u : KAlg) :
    Measure.map (u • ·) (condDiffLawOf μ Y.m d) = condDiffLawOf μ Y.m d := by
  unfold condDiffLawOf
  have hf : Measurable (fun p : D × D ↦ d p.2 * (d p.1)⁻¹) :=
    (continuous_snd.mul continuous_fst.inv).measurable.comp
      ((hd_meas.comp measurable_fst).prodMk (hd_meas.comp measurable_snd))
  have hg : Measurable (fun x : D ↦ u • x) := (continuous_const_smul u).measurable
  have hdiag : Measurable (fun p : D × D ↦ (u • p.1, u • p.2)) :=
    ((continuous_const_smul u).comp continuous_fst).prodMk
      ((continuous_const_smul u).comp continuous_snd) |>.measurable
  rw [Measure.map_map hg hf]
  have hcomp : (fun x : D ↦ u • x) ∘ (fun p : D × D ↦ d p.2 * (d p.1)⁻¹) =
      (fun p : D × D ↦ d p.2 * (d p.1)⁻¹) ∘ (fun p : D × D ↦ (u • p.1, u • p.2)) := by
    ext p
    simp [hd_eq, smul_mul_D, smul_inv_D]
  rw [hcomp, ← Measure.map_map hf hdiag, relProdMeasure_diag_smul hmp Y u]

lemma condDiffLaw_kAlg_invariant {μ : Measure D} [IsProbabilityMeasure μ]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    (Y : KAlgFactor) (u : KAlg) :
    Measure.map (u • ·) (condDiffLaw μ Y.m) = condDiffLaw μ Y.m :=
  condDiffLawOf_kAlg_invariant hmp Y measurable_id (fun _ _ ↦ rfl) u

/-- The trivial `KAlg`-invariant factor `⊥`. -/
def KAlgFactor.bot : KAlgFactor where
  m := ⊥
  le := bot_le
  smul_measurable := isKAlgInvSubalgebra_bot.smul_measurable

lemma condExpKernel_bot_ae (μ : Measure D) [IsProbabilityMeasure μ] :
    ∀ᵐ z ∂μ, @ProbabilityTheory.condExpKernel D borelD _ μ _ ⊥ z = μ := by
  have h_each : ∀ a : EAlg,
      ∀ᵐ z ∂μ, ∫ d, ψ a d ∂(@ProbabilityTheory.condExpKernel D borelD _ μ _ ⊥ z) =
        ∫ d, ψ a d ∂μ := by
    intro a
    have hf : Integrable (ψ a) μ :=
      (ψ a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 := ProbabilityTheory.condExp_ae_eq_integral_condExpKernel (m := ⊥) bot_le hf
    have h2 : μ[ψ a | ⊥] = fun _ ↦ ∫ d, ψ a d ∂μ := condExp_bot (μ := μ) (ψ a)
    filter_upwards [h1] with z hz
    rw [← hz, h2]
  filter_upwards [ae_all_iff.mpr h_each] with z hz
  exact measure_ext_psi _ _ hz

lemma relProdMeasure_bot (μ : Measure D) [IsProbabilityMeasure μ] :
    relProdMeasure μ ⊥ = μ.prod μ := by
  unfold relProdMeasure
  have h_ae : ∀ᵐ z ∂μ, relProdKernel μ ⊥ z =
      (ProbabilityTheory.Kernel.const D (μ.prod μ)) z := by
    filter_upwards [condExpKernel_bot_ae μ] with z hz
    change relProdKernel μ KAlgFactor.bot.m z =
      (ProbabilityTheory.Kernel.const D (μ.prod μ)) z
    rw [relProdKernel_apply μ KAlgFactor.bot z, ProbabilityTheory.Kernel.const_apply]
    change (@ProbabilityTheory.condExpKernel D borelD _ μ _ ⊥ z).prod
      (@ProbabilityTheory.condExpKernel D borelD _ μ _ ⊥ z) = μ.prod μ
    rw [hz]
  rw [Measure.comp_congr h_ae, Measure.comp_eq_comp_const_apply,
    ProbabilityTheory.Kernel.comp_const]
  simp

lemma wild_condDiffLawOf_bot {μ : Measure D} [IsProbabilityMeasure μ]
    (hmp : ∀ u : KAlg, MeasurePreserving (fun d : D ↦ u • d) μ μ)
    {d : D → D} (hd_meas : Measurable d)
    (hd_eq : ∀ u : KAlg, ∀ x : D, d (u • x) = u • d x)
    (hWild : Wild (μ.map d)) :
    Wild (condDiffLawOf μ ⊥ d) := by
  refine ⟨isProbabilityMeasure_condDiffLawOf μ ⟨⊥⟩ hd_meas,
    condDiffLawOf_kAlg_invariant hmp KAlgFactor.bot hd_meas hd_eq, ?_⟩
  unfold condDiffLawOf
  have hdiff : Measurable (fun p : D × D ↦ p.2 * p.1⁻¹) :=
    (continuous_snd.mul continuous_fst.inv).measurable
  have hprod : Measurable (Prod.map d d) := hd_meas.prodMap hd_meas
  have hcomp : (fun p : D × D ↦ d p.2 * (d p.1)⁻¹) =
      (fun p : D × D ↦ p.2 * p.1⁻¹) ∘ Prod.map d d := rfl
  rw [relProdMeasure_bot μ, hcomp, ← Measure.map_map hdiff hprod,
    ← Measure.map_prod_map μ μ hd_meas hd_meas,
    Measure.map_apply hdiff measurableSet_C_sub]
  exact wild_diff_zero hWild

lemma wild_condDiffLaw_bot {μ : Measure D} (hμ : Wild μ) :
    letI := hμ.isProb; Wild (condDiffLaw μ ⊥) := by
  have := hμ.isProb
  refine ⟨isProbabilityMeasure_condDiffLaw μ ⊥, ?_, ?_⟩
  · intro u
    exact condDiffLaw_kAlg_invariant
      (fun v ↦ ⟨(continuous_const_smul v).measurable, hμ.kAlg_invariant v⟩) KAlgFactor.bot u
  · unfold condDiffLaw
    rw [relProdMeasure_bot μ, Measure.map_apply (f := fun p : D × D ↦ p.2 * p.1⁻¹)
      (continuous_snd.mul continuous_fst.inv).measurable measurableSet_C_sub]
    exact wild_diff_zero hμ

/-! ### 2. Compact approximation and inductive compact towers -/

/-- The compact approximation property (7)/(18) for a successor step `Y` over `W`. -/
def HasCompactApprox (μ : Measure D) (W Y : KAlgFactor) : Prop :=
  ∀ (H : D → ℂ), StronglyMeasurable[Y.m] H → (∃ M, ∀ d, ‖H d‖ ≤ M) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (q : ℕ) (Hr : Fin q → D → ℂ) (B : ℝ),
        (∀ r, StronglyMeasurable[Y.m] (Hr r) ∧ ∃ M, ∀ d, ‖Hr r d‖ ≤ M) ∧ 0 ≤ B ∧
        ∀ u : KAlg, ∃ b : Fin q → D → ℂ,
          (∀ r, StronglyMeasurable[W.m] (b r) ∧ ∀ d, ‖b r d‖ ≤ B) ∧
          (∫ d, ‖H (u • d) - ∑ r, b r d * Hr r d‖ ^ 2 ∂μ) < ε ^ 2

/-- Join of a family of `KAlg`-invariant factors. -/
def KAlgFactor.iSup {ι : Sort*} (Y : ι → KAlgFactor) : KAlgFactor where
  m := ⨆ i, (Y i).m
  le := iSup_le fun i ↦ (Y i).le
  smul_measurable := (isKAlgInvSubalgebra_iSup fun i ↦ (Y i).isKAlgInv).smul_measurable

lemma KAlgFactor.le_iSup {ι : Sort*} (Y : ι → KAlgFactor) (i : ι) :
    (Y i).m ≤ (KAlgFactor.iSup Y).m :=
  _root_.le_iSup (fun j ↦ (Y j).m) i

/-- Inductive predicate characterizing factors reachable by a countable tower of
compact extensions starting from `KAlgFactor.bot`, with countable increasing joins
at limit stages. Structural induction on `IsCompactTowerFactor` replaces transfinite
ordinal induction cleanly without ordinal arithmetic. -/
inductive IsCompactTowerFactor (μ : Measure D) [IsProbabilityMeasure μ] :
    KAlgFactor → Prop where
  | bot : IsCompactTowerFactor μ KAlgFactor.bot
  | succ {W Y : KAlgFactor} :
      IsCompactTowerFactor μ W → W.m ≤ Y.m → HasCompactApprox μ W Y →
      IsCompactTowerFactor μ Y
  | iSup {Y : ℕ → KAlgFactor} :
      (∀ n, IsCompactTowerFactor μ (Y n)) → (∀ n, (Y n).m ≤ (Y (n + 1)).m) →
      IsCompactTowerFactor μ (KAlgFactor.iSup Y)

end Erdos706.Ws38
