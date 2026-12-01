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

public import FugledeDim2.Defs
public import Mathlib

@[expose] public section

namespace Fuglede

open MeasureTheory

namespace FugledeDim2.Bridge

/-
# Analytic Bridge for Disproving 2D Fuglede's Conjecture

This file provides a self-contained, zero-`sorry` analytic bridge from discrete spectral
non-tiling sets in `ℤ × ℤ` to `¬ FugledeConjectureFor 2`.
-/

open MeasureTheory Set Complex
open scoped InnerProductSpace BigOperators Matrix

/- ## Section 1: Unit squares and square unions -/

/-- The half-open unit square `[a.1, a.1 + 1) × [a.2, a.2 + 1)` in `ℝ²`. -/
def unitSquare (a : ℤ × ℤ) : Set (Fin 2 → ℝ) :=
  {x | (a.1 : ℝ) ≤ x 0 ∧ x 0 < (a.1 : ℝ) + 1 ∧ (a.2 : ℝ) ≤ x 1 ∧ x 1 < (a.2 : ℝ) + 1}

/-- The finite union of unit squares indexed by `A : Finset (ℤ × ℤ)`. -/
def squareUnion (A : Finset (ℤ × ℤ)) : Set (Fin 2 → ℝ) :=
  ⋃ a ∈ A, unitSquare a

def intVec (a : ℤ × ℤ) : Fin 2 → ℝ := ![(a.1 : ℝ), (a.2 : ℝ)]

@[simp]
lemma intVec_zero (a : ℤ × ℤ) : intVec a 0 = (a.1 : ℝ) := rfl

@[simp]
lemma intVec_one (a : ℤ × ℤ) : intVec a 1 = (a.2 : ℝ) := rfl

lemma unitSquare_eq_pi (a : ℤ × ℤ) :
    unitSquare a =
      Set.univ.pi ![Set.Ico (a.1 : ℝ) ((a.1 : ℝ) + 1), Set.Ico (a.2 : ℝ) ((a.2 : ℝ) + 1)] := by
  ext x
  simp only [unitSquare, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ico]
  tauto

lemma measurableSet_unitSquare (a : ℤ × ℤ) : MeasurableSet (unitSquare a) := by
  rw [unitSquare_eq_pi]
  refine MeasurableSet.univ_pi fun i => ?_
  fin_cases i <;> exact measurableSet_Ico

lemma volume_unitSquare (a : ℤ × ℤ) : volume (unitSquare a) = 1 := by
  rw [unitSquare_eq_pi]
  change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) _ = 1
  rw [Measure.pi_pi]
  simp [Fin.prod_univ_two, Real.volume_Ico]

lemma disjoint_unitSquare {a b : ℤ × ℤ} (hab : a ≠ b) :
    Disjoint (unitSquare a) (unitSquare b) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  rcases hxa with ⟨ha1l, ha1r, ha2l, ha2r⟩
  rcases hxb with ⟨hb1l, hb1r, hb2l, hb2r⟩
  apply hab
  ext
  · have h1 : (a.1 : ℝ) < (b.1 : ℝ) + 1 := lt_of_le_of_lt ha1l hb1r
    have h2 : (b.1 : ℝ) < (a.1 : ℝ) + 1 := lt_of_le_of_lt hb1l ha1r
    have h1' : a.1 < b.1 + 1 := by exact_mod_cast h1
    have h2' : b.1 < a.1 + 1 := by exact_mod_cast h2
    omega
  · have h1 : (a.2 : ℝ) < (b.2 : ℝ) + 1 := lt_of_le_of_lt ha2l hb2r
    have h2 : (b.2 : ℝ) < (a.2 : ℝ) + 1 := lt_of_le_of_lt hb2l ha2r
    have h1' : a.2 < b.2 + 1 := by exact_mod_cast h1
    have h2' : b.2 < a.2 + 1 := by exact_mod_cast h2
    omega

lemma isBounded_unitSquare (a : ℤ × ℤ) : Bornology.IsBounded (unitSquare a) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max (|(a.1 : ℝ)| + 1) (|(a.2 : ℝ)| + 1), fun x hx => ?_⟩
  rcases hx with ⟨h0l, h0r, h1l, h1r⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · simp only [Real.norm_eq_abs]
    have : |x 0| ≤ |(a.1 : ℝ)| + 1 := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (a.1 : ℝ), le_abs_self (a.1 : ℝ)]
    exact le_trans this (le_max_left _ _)
  · simp only [Real.norm_eq_abs]
    have : |x 1| ≤ |(a.2 : ℝ)| + 1 := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (a.2 : ℝ), le_abs_self (a.2 : ℝ)]
    exact le_trans this (le_max_right _ _)

lemma isBounded_squareUnion (A : Finset (ℤ × ℤ)) : Bornology.IsBounded (squareUnion A) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp [squareUnion]
  | insert a s _ ih =>
    have h : squareUnion (insert a s) = unitSquare a ∪ squareUnion s := by
      simp [squareUnion]
    rw [h]
    exact (isBounded_unitSquare a).union ih

lemma measurableSet_squareUnion (A : Finset (ℤ × ℤ)) : MeasurableSet (squareUnion A) := by
  unfold squareUnion
  exact Finset.measurableSet_biUnion A fun a _ => measurableSet_unitSquare a

lemma volume_squareUnion (A : Finset (ℤ × ℤ)) : volume (squareUnion A) = A.card := by
  unfold squareUnion
  rw [measure_biUnion_finset (fun a _ b _ hab => disjoint_unitSquare hab)
    (fun a _ => measurableSet_unitSquare a)]
  simp [volume_unitSquare]

lemma pos_volume_squareUnion {A : Finset (ℤ × ℤ)} (hA : A.Nonempty) :
    0 < volume (squareUnion A) := by
  rw [volume_squareUnion]
  exact Nat.cast_pos.mpr hA.card_pos

lemma volume_squareUnion_ne_top (A : Finset (ℤ × ℤ)) : volume (squareUnion A) ≠ ⊤ := by
  rw [volume_squareUnion]
  exact ENNReal.natCast_ne_top A.card

/- ## Section 2: Measure-preserving change of variables & 2D Fourier uniqueness -/

noncomputable abbrev μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure μ₀ := by
  constructor
  simp [μ₀, Real.volume_Ioc]

lemma volume_restrict_Ico_eq_μ₀ :
    volume.restrict (Set.Ico (0 : ℝ) 1) = μ₀ :=
  Measure.restrict_congr_set Ico_ae_eq_Ioc

lemma volume_restrict_Ico_prod_eq :
    volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) = μ₀.prod μ₀ := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, volume_restrict_Ico_eq_μ₀]

def shiftMap (a : ℤ × ℤ) : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.addLeft (intVec a))

lemma shiftMap_apply (a : ℤ × ℤ) (p : ℝ × ℝ) :
    shiftMap a p = ![(a.1 : ℝ) + p.1, (a.2 : ℝ) + p.2] := by
  ext i
  fin_cases i <;> simp [shiftMap, intVec]

lemma measurePreserving_shiftMap (a : ℤ × ℤ) :
    MeasurePreserving (shiftMap a) volume volume := by
  dsimp only [shiftMap]
  exact (measurePreserving_add_left volume (intVec a)).comp (volume_preserving_finTwoArrow ℝ).symm

lemma shiftMap_preimage_unitSquare (a : ℤ × ℤ) :
    shiftMap a ⁻¹' unitSquare a = Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
  ext ⟨u, v⟩
  simp only [Set.mem_preimage, shiftMap_apply, unitSquare, Set.mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_prod, Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma setIntegral_unitSquare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℤ × ℤ) (g : (Fin 2 → ℝ) → E) :
    ∫ x in unitSquare a, g x =
      ∫ p, g ![(a.1 : ℝ) + p.1, (a.2 : ℝ) + p.2] ∂(μ₀.prod μ₀) := by
  have h := (measurePreserving_shiftMap a).setIntegral_preimage_emb
    (shiftMap a).measurableEmbedding g (unitSquare a)
  rw [shiftMap_preimage_unitSquare, volume_restrict_Ico_prod_eq] at h
  rw [← h]
  congr 1 with p
  rw [shiftMap_apply]

lemma memLp_comp_shiftMap {a : ℤ × ℤ} {g : (Fin 2 → ℝ) → ℂ}
    (hg : MemLp g 2 (volume.restrict (unitSquare a))) :
    MemLp (fun p : ℝ × ℝ => g ![(a.1 : ℝ) + p.1, (a.2 : ℝ) + p.2]) 2 (μ₀.prod μ₀) := by
  have hmp : MeasurePreserving (shiftMap a) (μ₀.prod μ₀) (volume.restrict (unitSquare a)) := by
    rw [← volume_restrict_Ico_prod_eq, ← shiftMap_preimage_unitSquare a]
    exact (measurePreserving_shiftMap a).restrict_preimage_emb (shiftMap a).measurableEmbedding
      (unitSquare a)
  have := hg.comp_measurePreserving hmp
  convert this using 1
  ext p
  rw [Function.comp_apply, shiftMap_apply]

lemma exp_two_pi_I_int (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * n) = 1 := by
  have : (2 : ℂ) * Real.pi * Complex.I * n = n * (2 * Real.pi * Complex.I) := by ring
  rw [this]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma norm_exp_I_mul_real (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * r)‖ = 1 := by
  have : (2 : ℂ) * Real.pi * Complex.I * r = Complex.I * ((2 * Real.pi * r : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.norm_exp_I_mul_ofReal]

lemma norm_exp_neg_I_mul_real (r : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * r))‖ = 1 := by
  have : -((2 : ℂ) * Real.pi * Complex.I * r) = Complex.I * ((-(2 * Real.pi * r) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.norm_exp_I_mul_ofReal]

lemma integral_exp_two_pi_I_int_mul {n : ℤ} (hn : n ≠ 0) :
    ∫ u, Complex.exp (2 * Real.pi * Complex.I * n * u) ∂μ₀ = 0 := by
  have hc : (2 : ℂ) * Real.pi * Complex.I * n ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Int.cast_ne_zero.mpr hn
  have h1 : ∫ u, Complex.exp (2 * Real.pi * Complex.I * n * u) ∂μ₀ =
      ∫ u in (0 : ℝ)..1, Complex.exp ((2 * Real.pi * Complex.I * n) * u) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
  rw [h1, integral_exp_mul_complex hc]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    exp_two_pi_I_int n, sub_self, zero_div]

lemma ae_eq_zero_of_fourier_eq_zero {g : ℝ → ℂ}
    (hg : MemLp g 2 μ₀)
    (h0 : ∀ n : ℤ, ∫ u, Complex.exp (-(2 * Real.pi * Complex.I * n * u)) * g u ∂μ₀ = 0) :
    g =ᵐ[μ₀] 0 := by
  have hfc : ∀ n : ℤ, fourierCoeffOn zero_lt_one g n = 0 := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul]
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (integral_congr_ae (ae_of_all _ fun u => ?_)).trans (h0 n)
    rw [smul_eq_mul, fourier_coe_apply]
    congr 2
    push_cast
    ring
  have hparseval := tsum_sq_fourierCoeffOn zero_lt_one hg
  simp only [hfc, norm_zero, zero_pow two_ne_zero, tsum_zero, sub_zero, inv_one, one_smul] at hparseval
  rw [intervalIntegral.integral_of_le zero_le_one] at hparseval
  have hint_sq : Integrable (fun u => ‖g u‖ ^ 2) μ₀ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have h_ae_sq : (fun u => ‖g u‖ ^ 2) =ᵐ[μ₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hint_sq).mp hparseval.symm
  filter_upwards [h_ae_sq] with u hu
  simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hu ⊢
  exact hu

lemma sq_integral_le_integral_sq {f : ℝ → ℝ}
    (hf1 : Integrable f μ₀) (hf2 : Integrable (fun u => f u ^ 2) μ₀) :
    (∫ u, f u ∂μ₀) ^ 2 ≤ ∫ u, f u ^ 2 ∂μ₀ := by
  set c := ∫ u, f u ∂μ₀
  have hnn : 0 ≤ ∫ u, (f u - c) ^ 2 ∂μ₀ := integral_nonneg fun _ => sq_nonneg _
  have h1 : Integrable (fun u => f u ^ 2 - 2 * c * f u) μ₀ := hf2.sub (hf1.const_mul (2 * c))
  have hexp : ∫ u, (f u - c) ^ 2 ∂μ₀ =
      (∫ u, f u ^ 2 ∂μ₀) - 2 * c * (∫ u, f u ∂μ₀) + c ^ 2 := by
    have h_eq : (fun u => (f u - c) ^ 2) = fun u => (f u ^ 2 - 2 * c * f u) + c ^ 2 := by
      ext u; ring
    rw [h_eq, integral_add h1 (integrable_const (c ^ 2)),
      integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const]
    simp
  rw [hexp] at hnn
  dsimp only [c] at hnn
  linarith

lemma ae_eq_zero_of_fourier_prod_eq_zero {h : ℝ × ℝ → ℂ}
    (hh : MemLp h 2 (μ₀.prod μ₀))
    (h0 : ∀ m : ℤ × ℤ,
      ∫ p, Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) * h p
        ∂(μ₀.prod μ₀) = 0) :
    h =ᵐ[μ₀.prod μ₀] 0 := by
  set h' : ℝ × ℝ → ℂ := hh.aestronglyMeasurable.mk h
  have hh_eq : h =ᵐ[μ₀.prod μ₀] h' := hh.aestronglyMeasurable.ae_eq_mk
  have hh'_sm : StronglyMeasurable h' := hh.aestronglyMeasurable.stronglyMeasurable_mk
  have hh'_Lp : MemLp h' 2 (μ₀.prod μ₀) := hh.ae_eq hh_eq
  have hh'_sq : Integrable (fun p => ‖h' p‖ ^ 2) (μ₀.prod μ₀) :=
    (memLp_two_iff_integrable_sq_norm hh'_sm.aestronglyMeasurable).mp hh'_Lp
  have hh'_int : Integrable h' (μ₀.prod μ₀) := hh'_Lp.integrable one_le_two
  have h0' : ∀ m : ℤ × ℤ,
      ∫ p, Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) * h' p
        ∂(μ₀.prod μ₀) = 0 := by
    intro m
    rw [← h0 m]
    refine integral_congr_ae ?_
    filter_upwards [hh_eq] with p hp
    rw [hp]
  have hslice_zero : ∀ m₁ : ℤ,
      (fun u₀ => ∫ u₁, Complex.exp (-(2 * Real.pi * Complex.I * m₁ * u₁)) * h' (u₀, u₁) ∂μ₀)
        =ᵐ[μ₀] 0 := by
    intro m₁
    set g : ℝ → ℂ := fun u₀ =>
      ∫ u₁, Complex.exp (-(2 * Real.pi * Complex.I * m₁ * u₁)) * h' (u₀, u₁) ∂μ₀
    have hcont : Continuous (fun p : ℝ × ℝ => Complex.exp (-(2 * Real.pi * Complex.I * m₁ * p.2))) := by
      continuity
    have hnorm1 : ∀ u₁ : ℝ, ‖Complex.exp (-(2 * Real.pi * Complex.I * m₁ * u₁))‖ = 1 := by
      intro u₁
      rw [← norm_exp_neg_I_mul_real ((m₁ : ℝ) * u₁)]
      congr 2
      push_cast; ring
    have hg_asm : AEStronglyMeasurable g μ₀ := by
      refine AEStronglyMeasurable.integral_prod_right'
        (f := fun p : ℝ × ℝ => Complex.exp (-(2 * Real.pi * Complex.I * m₁ * p.2)) * h' p) ?_
      exact hcont.aestronglyMeasurable.mul hh'_sm.aestronglyMeasurable
    have hg_sq_int : Integrable (fun u₀ => ‖g u₀‖ ^ 2) μ₀ := by
      refine (hh'_sq.integral_prod_left).mono' (hg_asm.norm.pow 2) ?_
      filter_upwards [hh'_int.norm.prod_right_ae, hh'_sq.prod_right_ae] with u₀ hu₀_1 hu₀_2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖g u₀‖ ≤ ∫ u₁, ‖h' (u₀, u₁)‖ ∂μ₀ := by
        calc ‖g u₀‖
            ≤ ∫ u₁, ‖Complex.exp (-(2 * Real.pi * Complex.I * m₁ * u₁)) * h' (u₀, u₁)‖ ∂μ₀ :=
              norm_integral_le_integral_norm _
          _ = ∫ u₁, ‖h' (u₀, u₁)‖ ∂μ₀ := by
              congr 1 with u₁; rw [norm_mul, hnorm1 u₁, one_mul]
      have h2 : ‖g u₀‖ ^ 2 ≤ (∫ u₁, ‖h' (u₀, u₁)‖ ∂μ₀) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact le_trans h2 (sq_integral_le_integral_sq hu₀_1 hu₀_2)
    have hg_Lp : MemLp g 2 μ₀ :=
      (memLp_two_iff_integrable_sq_norm hg_asm).mpr hg_sq_int
    refine ae_eq_zero_of_fourier_eq_zero hg_Lp fun m₀ => ?_
    have hint_prod : Integrable (fun p : ℝ × ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (m₀ * p.1 + m₁ * p.2))) * h' p) (μ₀.prod μ₀) := by
      refine hh'_int.norm.mono' ?_ (ae_of_all _ fun p => ?_)
      · exact (by continuity : Continuous fun p : ℝ × ℝ =>
          Complex.exp (-(2 * Real.pi * Complex.I * (m₀ * p.1 + m₁ * p.2)))).aestronglyMeasurable.mul
          hh'_sm.aestronglyMeasurable
      · rw [norm_mul]
        have := norm_exp_neg_I_mul_real ((m₀ : ℝ) * p.1 + (m₁ : ℝ) * p.2)
        have h'n : ‖Complex.exp (-(2 * Real.pi * Complex.I * (m₀ * p.1 + m₁ * p.2)))‖ = 1 := by
          convert this using 2; push_cast; ring
        rw [h'n, one_mul]
    have hsplit : ∀ u₀ u₁ : ℝ,
        Complex.exp (-(2 * Real.pi * Complex.I * m₀ * u₀)) *
          (Complex.exp (-(2 * Real.pi * Complex.I * m₁ * u₁)) * h' (u₀, u₁)) =
        Complex.exp (-(2 * Real.pi * Complex.I * (m₀ * u₀ + m₁ * u₁))) * h' (u₀, u₁) := by
      intro u₀ u₁
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; ring
    calc ∫ u₀, Complex.exp (-(2 * Real.pi * Complex.I * m₀ * u₀)) * g u₀ ∂μ₀
        = ∫ u₀, ∫ u₁, Complex.exp (-(2 * Real.pi * Complex.I * m₀ * u₀)) *
            (Complex.exp (-(2 * Real.pi * Complex.I * m₁ * u₁)) * h' (u₀, u₁)) ∂μ₀ ∂μ₀ := by
          dsimp only [g]
          congr 1 with u₀
          rw [integral_const_mul]
      _ = ∫ u₀, ∫ u₁,
            Complex.exp (-(2 * Real.pi * Complex.I * (m₀ * u₀ + m₁ * u₁))) * h' (u₀, u₁) ∂μ₀ ∂μ₀ := by
          congr 1 with u₀
          congr 1 with u₁
          exact hsplit u₀ u₁
      _ = ∫ p, Complex.exp (-(2 * Real.pi * Complex.I * (m₀ * p.1 + m₁ * p.2))) * h' p ∂(μ₀.prod μ₀) :=
          (integral_prod _ hint_prod).symm
      _ = 0 := h0' (m₀, m₁)
  have h_ae_u0 : ∀ᵐ u₀ ∂μ₀,
      Integrable (fun u₁ => ‖h' (u₀, u₁)‖ ^ 2) μ₀ ∧
      ∀ m₁ : ℤ, ∫ u₁, Complex.exp (-(2 * Real.pi * Complex.I * m₁ * u₁)) * h' (u₀, u₁) ∂μ₀ = 0 := by
    filter_upwards [hh'_sq.prod_right_ae, ae_all_iff.mpr hslice_zero] with u₀ hu₀_sq hu₀_m1
    exact ⟨hu₀_sq, hu₀_m1⟩
  have h_ae_int_zero : (fun u₀ => ∫ u₁, ‖h' (u₀, u₁)‖ ^ 2 ∂μ₀) =ᵐ[μ₀] fun _ => 0 := by
    filter_upwards [h_ae_u0] with u₀ ⟨hu₀_sq, hu₀_m1⟩
    have hsm_slice : StronglyMeasurable (fun u₁ => h' (u₀, u₁)) :=
      hh'_sm.comp_measurable measurable_prodMk_left
    have hLp_slice : MemLp (fun u₁ => h' (u₀, u₁)) 2 μ₀ :=
      (memLp_two_iff_integrable_sq_norm hsm_slice.aestronglyMeasurable).mpr hu₀_sq
    have hzero_slice : (fun u₁ => h' (u₀, u₁)) =ᵐ[μ₀] 0 :=
      ae_eq_zero_of_fourier_eq_zero hLp_slice hu₀_m1
    have hsq_slice : (fun u₁ => ‖h' (u₀, u₁)‖ ^ 2) =ᵐ[μ₀] fun _ => 0 := by
      filter_upwards [hzero_slice] with u₁ hu₁
      simp [hu₁]
    rw [integral_congr_ae hsq_slice, integral_zero]
  have htotal_zero : ∫ p, ‖h' p‖ ^ 2 ∂(μ₀.prod μ₀) = 0 := by
    rw [integral_prod _ hh'_sq, integral_congr_ae h_ae_int_zero, integral_zero]
  have hh'_sq_zero : (fun p => ‖h' p‖ ^ 2) =ᵐ[μ₀.prod μ₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hh'_sq).mp htotal_zero
  filter_upwards [hh_eq, hh'_sq_zero] with p hp hsq
  rw [hp]
  simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hsq ⊢
  exact hsq

/- ## Section 3: Constructive Spectrality Theorem -/

lemma star_exponentialCharacter (ξ x : Fin 2 → ℝ) :
    starRingEnd ℂ (exponentialCharacter ξ x) =
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ 0 * x 0 + ξ 1 * x 1))) := by
  unfold exponentialCharacter
  rw [← Complex.exp_conj]
  congr 1
  simp [Fin.sum_univ_two, Complex.conj_ofReal, map_ofNat]

lemma star_mul_exponentialCharacter (ξ₁ ξ₂ x : Fin 2 → ℝ) :
    starRingEnd ℂ (exponentialCharacter ξ₁ x) * exponentialCharacter ξ₂ x =
      Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ 0 - ξ₁ 0) * x 0 + (ξ₂ 1 - ξ₁ 1) * x 1)) := by
  rw [star_exponentialCharacter]
  unfold exponentialCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Fin.sum_univ_two]
  push_cast
  ring

lemma spectral_orthogonality {N : ℕ}
    (a : Fin N → ℤ × ℤ) (ha : Function.Injective a)
    (b : Fin N → ℝ × ℝ)
    (h_orth : ∀ i j : Fin N, i ≠ j →
      ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (((b j).1 - (b i).1) * (a k).1 + ((b j).2 - (b i).2) * (a k).2)) = 0)
    (hΩ_fin : volume (squareUnion (Finset.univ.image a)) ≠ ⊤) :
    let Ω := squareUnion (Finset.univ.image a)
    let Λ : Set (Fin 2 → ℝ) :=
      {ξ | ∃ (i : Fin N) (m : ℤ × ℤ), ξ 0 = (b i).1 + m.1 ∧ ξ 1 = (b i).2 + m.2}
    let e : (Fin 2 → ℝ) → Lp ℂ 2 (volume.restrict Ω) := fun ξ =>
      MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_fin ξ)
    ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ → ⟪e ξ₁, e ξ₂⟫_ℂ = 0 := by
  intro Ω Λ e ξ₁ hξ₁ ξ₂ hξ₂ hne
  rcases hξ₁ with ⟨i₁, m₁, hξ₁0, hξ₁1⟩
  rcases hξ₂ with ⟨i₂, m₂, hξ₂0, hξ₂1⟩
  have hinner : ⟪e ξ₁, e ξ₂⟫_ℂ =
      ∫ x in Ω, starRingEnd ℂ (exponentialCharacter ξ₁ x) * exponentialCharacter ξ₂ x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (exponentialCharacter_memLp hΩ_fin ξ₁),
      MemLp.coeFn_toLp (exponentialCharacter_memLp hΩ_fin ξ₂)] with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply']
  rw [hinner]
  set d0 : ℝ := ξ₂ 0 - ξ₁ 0
  set d1 : ℝ := ξ₂ 1 - ξ₁ 1
  set g : (Fin 2 → ℝ) → ℂ := fun x =>
    Complex.exp (2 * Real.pi * Complex.I * (d0 * x 0 + d1 * x 1))
  have hg_eq : ∀ x, starRingEnd ℂ (exponentialCharacter ξ₁ x) * exponentialCharacter ξ₂ x = g x := by
    intro x
    rw [star_mul_exponentialCharacter]
    dsimp only [g, d0, d1]
    push_cast
    rfl
  simp_rw [hg_eq]
  have hg_int : ∀ a' ∈ Finset.univ.image a, IntegrableOn g (unitSquare a') volume := by
    intro a' _
    have hfin : volume (unitSquare a') ≠ ⊤ := by rw [volume_unitSquare]; exact ENNReal.one_ne_top
    have hcont : Continuous g := by continuity
    refine (integrableOn_const hfin (C := (1 : ℝ))).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have := norm_exp_I_mul_real (d0 * x 0 + d1 * x 1)
    have hgx : ‖g x‖ = 1 := by
      convert this using 2; push_cast; ring
    rw [hgx]
  have hsplit_union : ∫ x in Ω, g x = ∑ k : Fin N, ∫ x in unitSquare (a k), g x := by
    change ∫ x in ⋃ a' ∈ Finset.univ.image a, unitSquare a', g x = _
    rw [integral_biUnion_finset (Finset.univ.image a) (fun a' _ => measurableSet_unitSquare a')
      (fun a₁ _ a₂ _ hab => disjoint_unitSquare hab) hg_int]
    exact Finset.sum_image (fun k₁ _ k₂ _ h => ha h)
  have hterm : ∀ k : Fin N, ∫ x in unitSquare (a k), g x =
      Complex.exp (2 * Real.pi * Complex.I * (d0 * (a k).1 + d1 * (a k).2)) *
      ((∫ u₀, Complex.exp (2 * Real.pi * Complex.I * d0 * u₀) ∂μ₀) *
       (∫ u₁, Complex.exp (2 * Real.pi * Complex.I * d1 * u₁) ∂μ₀)) := by
    intro k
    rw [setIntegral_unitSquare]
    have hfac : ∀ p : ℝ × ℝ,
        g ![(a k).1 + p.1, (a k).2 + p.2] =
        Complex.exp (2 * Real.pi * Complex.I * (d0 * (a k).1 + d1 * (a k).2)) *
        (Complex.exp (2 * Real.pi * Complex.I * d0 * p.1) *
         Complex.exp (2 * Real.pi * Complex.I * d1 * p.2)) := by
      intro p
      dsimp only [g]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hfac, integral_const_mul]
    congr 1
    exact integral_prod_mul (μ := μ₀) (ν := μ₀)
      (fun u₀ => Complex.exp (2 * Real.pi * Complex.I * d0 * u₀))
      (fun u₁ => Complex.exp (2 * Real.pi * Complex.I * d1 * u₁))
  rw [hsplit_union]
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases hi : i₁ = i₂
  · subst hi
    have hm_ne : m₁ ≠ m₂ := by
      intro hmeq
      apply hne
      ext r
      fin_cases r <;> simp [hξ₁0, hξ₁1, hξ₂0, hξ₂1, hmeq]
    have hd0 : d0 = ((m₂.1 - m₁.1 : ℤ) : ℝ) := by
      dsimp only [d0]; rw [hξ₁0, hξ₂0]; push_cast; ring
    have hd1 : d1 = ((m₂.2 - m₁.2 : ℤ) : ℝ) := by
      dsimp only [d1]; rw [hξ₁1, hξ₂1]; push_cast; ring
    have hcases : m₂.1 - m₁.1 ≠ 0 ∨ m₂.2 - m₁.2 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hm_ne
      ext <;> omega
    rcases hcases with h0ne | h1ne
    · have hint0 : ∫ u₀, Complex.exp (2 * Real.pi * Complex.I * d0 * u₀) ∂μ₀ = 0 := by
        rw [hd0]
        simpa using integral_exp_two_pi_I_int_mul h0ne
      rw [hint0, zero_mul, mul_zero]
    · have hint1 : ∫ u₁, Complex.exp (2 * Real.pi * Complex.I * d1 * u₁) ∂μ₀ = 0 := by
        rw [hd1]
        simpa using integral_exp_two_pi_I_int_mul h1ne
      rw [hint1, mul_zero, mul_zero]
  · have hsum_zero :
        ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I * (d0 * (a k).1 + d1 * (a k).2)) = 0 := by
      have h_eq : ∀ k : Fin N,
          Complex.exp (2 * Real.pi * Complex.I * (d0 * (a k).1 + d1 * (a k).2)) =
          Complex.exp (2 * Real.pi * Complex.I *
            (((b i₂).1 - (b i₁).1) * (a k).1 + ((b i₂).2 - (b i₁).2) * (a k).2)) := by
        intro k
        set n : ℤ := (m₂.1 - m₁.1) * (a k).1 + (m₂.2 - m₁.2) * (a k).2
        have hexp_eq :
            (2 : ℂ) * Real.pi * Complex.I * (d0 * (a k).1 + d1 * (a k).2) =
            2 * Real.pi * Complex.I *
              (((b i₂).1 - (b i₁).1) * (a k).1 + ((b i₂).2 - (b i₁).2) * (a k).2) +
            2 * Real.pi * Complex.I * n := by
          dsimp only [d0, d1, n]
          rw [hξ₁0, hξ₁1, hξ₂0, hξ₂1]
          push_cast
          ring
        rw [hexp_eq, Complex.exp_add, exp_two_pi_I_int n, mul_one]
      simp_rw [h_eq]
      exact h_orth i₁ i₂ hi
    rw [hsum_zero, zero_mul]

lemma fourier_matrix_left_inv {N : ℕ} (hN : 0 < N)
    (a : Fin N → ℤ × ℤ) (b : Fin N → ℝ × ℝ)
    (h_orth : ∀ i j : Fin N, i ≠ j →
      ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (((b j).1 - (b i).1) * (a k).1 + ((b j).2 - (b i).2) * (a k).2)) = 0) :
    let U : Matrix (Fin N) (Fin N) ℂ := fun i k =>
      Complex.exp (-(2 * Real.pi * Complex.I * ((b i).1 * (a k).1 + (b i).2 * (a k).2)))
    let V : Matrix (Fin N) (Fin N) ℂ := fun k j => (N : ℂ)⁻¹ * starRingEnd ℂ (U j k)
    V * U = 1 := by
  intro U V
  refine mul_eq_one_comm.mp ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin N,
      U i k * V k j =
      (N : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I *
        (((b j).1 - (b i).1) * (a k).1 + ((b j).2 - (b i).2) * (a k).2)) := by
    intro k
    dsimp only [U, V]
    rw [mul_left_comm, ← Complex.exp_conj, ← Complex.exp_add]
    congr 2
    simp only [map_neg, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat, map_intCast]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  split_ifs with hij
  · subst hij
    simp only [sub_self, zero_mul, add_zero, mul_zero, Complex.exp_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')
  · rw [h_orth i j hij, mul_zero]

lemma fourier_branch_ae_zero {N : ℕ}
    (a : Fin N → ℤ × ℤ) (ha : Function.Injective a)
    (b : Fin N → ℝ × ℝ)
    (hΩ_fin : volume (squareUnion (Finset.univ.image a)) ≠ ⊤)
    (f : Lp ℂ 2 (volume.restrict (squareUnion (Finset.univ.image a))))
    (hf_inner : ∀ (i : Fin N) (m : ℤ × ℤ),
      ⟪MemLp.toLp (exponentialCharacter ![(b i).1 + m.1, (b i).2 + m.2])
        (exponentialCharacter_memLp hΩ_fin _), f⟫_ℂ = 0)
    (i : Fin N) :
    (fun p : ℝ × ℝ =>
      ∑ k : Fin N,
        Complex.exp (-(2 * Real.pi * Complex.I * ((b i).1 * (a k).1 + (b i).2 * (a k).2))) *
          (f : (Fin 2 → ℝ) → ℂ) ![(a k).1 + p.1, (a k).2 + p.2]) =ᵐ[μ₀.prod μ₀] 0 := by
  let A : Finset (ℤ × ℤ) := Finset.univ.image a
  let Ω : Set (Fin 2 → ℝ) := squareUnion A
  let F : (Fin 2 → ℝ) → ℂ := ⇑f
  let Fk : Fin N → ℝ × ℝ → ℂ := fun k p => F ![(a k).1 + p.1, (a k).2 + p.2]
  let uik : Fin N → ℂ := fun k =>
    Complex.exp (-(2 * Real.pi * Complex.I * ((b i).1 * (a k).1 + (b i).2 * (a k).2)))
  have hF_Lp : MemLp F 2 (volume.restrict Ω) := Lp.memLp f
  have hFk_Lp : ∀ k : Fin N, MemLp (Fk k) 2 (μ₀.prod μ₀) := by
    intro k
    have hsub : unitSquare (a k) ⊆ Ω :=
      Set.subset_biUnion_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ k))
    exact memLp_comp_shiftMap (hF_Lp.mono_measure (Measure.restrict_mono hsub le_rfl))
  have hsum_Lp : MemLp (fun p : ℝ × ℝ => ∑ k : Fin N, uik k * Fk k p) 2 (μ₀.prod μ₀) :=
    memLp_finsetSum Finset.univ fun k _ => (hFk_Lp k).const_mul (uik k)
  set phase : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (-(2 * Real.pi * Complex.I * ((b i).1 * p.1 + (b i).2 * p.2)))
  have hphase_norm : ∀ p : ℝ × ℝ, ‖phase p‖ = 1 := by
    intro p
    dsimp only [phase]
    convert norm_exp_neg_I_mul_real ((b i).1 * p.1 + (b i).2 * p.2) using 2
    push_cast; ring
  have hphase_cont : Continuous phase := by continuity
  set hi : ℝ × ℝ → ℂ := fun p => phase p * ∑ k : Fin N, uik k * Fk k p
  have hhi_Lp : MemLp hi 2 (μ₀.prod μ₀) := by
    have hasm : AEStronglyMeasurable hi (μ₀.prod μ₀) :=
      hphase_cont.aestronglyMeasurable.mul hsum_Lp.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hasm).mpr ?_
    have hsum_sq : Integrable (fun p => ‖∑ k : Fin N, uik k * Fk k p‖ ^ 2) (μ₀.prod μ₀) :=
      (memLp_two_iff_integrable_sq_norm hsum_Lp.aestronglyMeasurable).mp hsum_Lp
    refine hsum_sq.congr (ae_of_all _ fun p => ?_)
    dsimp only [hi]
    rw [norm_mul, hphase_norm p, one_mul]
  have hhi_fourier : ∀ m : ℤ × ℤ,
      ∫ p, Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) * hi p
        ∂(μ₀.prod μ₀) = 0 := by
    intro m
    set ξ : Fin 2 → ℝ := ![(b i).1 + m.1, (b i).2 + m.2]
    have h0 := hf_inner i m
    have hinner_eq : ⟪MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_fin ξ), f⟫_ℂ =
        ∫ x in Ω, starRingEnd ℂ (exponentialCharacter ξ x) * F x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (exponentialCharacter_memLp hΩ_fin ξ)] with x hx
      rw [hx, RCLike.inner_apply']
    rw [hinner_eq] at h0
    have hint_Ω : IntegrableOn (fun x => starRingEnd ℂ (exponentialCharacter ξ x) * F x) Ω volume := by
      have := L2.integrable_inner (𝕜 := ℂ)
        (MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_fin ξ)) f
      refine this.congr ?_
      filter_upwards [MemLp.coeFn_toLp (exponentialCharacter_memLp hΩ_fin ξ)] with x hx
      rw [hx, RCLike.inner_apply']
    have hsplit : ∫ x in Ω, starRingEnd ℂ (exponentialCharacter ξ x) * F x =
        ∑ k : Fin N, ∫ x in unitSquare (a k), starRingEnd ℂ (exponentialCharacter ξ x) * F x := by
      change ∫ x in ⋃ a' ∈ A, unitSquare a', _ = _
      rw [integral_biUnion_finset A (fun a' _ => measurableSet_unitSquare a')
        (fun a₁ _ a₂ _ hab => disjoint_unitSquare hab)
        (fun a' ha' => hint_Ω.mono_set (Set.subset_biUnion_of_mem ha'))]
      exact Finset.sum_image (fun k₁ _ k₂ _ h => ha h)
    rw [hsplit] at h0
    have hterm_k : ∀ k : Fin N,
        ∫ x in unitSquare (a k), starRingEnd ℂ (exponentialCharacter ξ x) * F x =
        ∫ p, Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) *
          (phase p * (uik k * Fk k p)) ∂(μ₀.prod μ₀) := by
      intro k
      rw [setIntegral_unitSquare]
      congr 1 with p
      rw [star_exponentialCharacter]
      dsimp only [ξ, phase, uik, Fk]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      set n : ℤ := -(m.1 * (a k).1 + m.2 * (a k).2)
      have hadd :
          -((2 : ℂ) * Real.pi * Complex.I *
            ((((b i).1 + (m.1 : ℝ) : ℝ) : ℂ) * (((a k).1 + p.1 : ℝ) : ℂ) +
             (((b i).2 + (m.2 : ℝ) : ℝ) : ℂ) * (((a k).2 + p.2 : ℝ) : ℂ))) =
          (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2)) +
           -(2 * Real.pi * Complex.I * ((b i).1 * p.1 + (b i).2 * p.2)) +
           -(2 * Real.pi * Complex.I * ((b i).1 * (a k).1 + (b i).2 * (a k).2))) +
          2 * Real.pi * Complex.I * n := by
        dsimp only [n]; push_cast; ring
      rw [hadd, Complex.exp_add, exp_two_pi_I_int n, mul_one]
    simp_rw [hterm_k] at h0
    have hint_k : ∀ k : Fin N, Integrable (fun p : ℝ × ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) *
          (phase p * (uik k * Fk k p))) (μ₀.prod μ₀) := by
      intro k
      have hFk_int : Integrable (Fk k) (μ₀.prod μ₀) := (hFk_Lp k).integrable one_le_two
      have hcont_m : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) *
            phase p * uik k) := by
        have : Continuous (fun p : ℝ × ℝ =>
            Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2)))) := by continuity
        exact (this.mul hphase_cont).mul continuous_const
      have hnorm_k : ∀ p : ℝ × ℝ,
          ‖Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) *
            (phase p * (uik k * Fk k p))‖ = ‖Fk k p‖ := by
        intro p
        rw [norm_mul, norm_mul, norm_mul, hphase_norm p]
        have h1 : ‖Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2)))‖ = 1 := by
          convert norm_exp_neg_I_mul_real ((m.1 : ℝ) * p.1 + (m.2 : ℝ) * p.2) using 2
          push_cast; ring
        have h3 : ‖uik k‖ = 1 := by
          dsimp only [uik]
          convert norm_exp_neg_I_mul_real ((b i).1 * (a k).1 + (b i).2 * (a k).2) using 2
          push_cast; ring
        rw [h1, h3, one_mul, one_mul, one_mul]
      refine hFk_int.norm.mono' ?_ (ae_of_all _ fun p => (hnorm_k p).le)
      have hrew : (fun p : ℝ × ℝ =>
          Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) *
            (phase p * (uik k * Fk k p))) =
          fun p => (Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) *
            phase p * uik k) * Fk k p := by
        ext p; ring
      rw [hrew]
      exact hcont_m.aestronglyMeasurable.mul hFk_int.aestronglyMeasurable
    rw [← integral_finsetSum Finset.univ (fun k _ => hint_k k)] at h0
    rw [← h0]
    congr 1 with p
    dsimp only [hi]
    rw [Finset.mul_sum, Finset.mul_sum]
  have hhi_ae : hi =ᵐ[μ₀.prod μ₀] 0 := ae_eq_zero_of_fourier_prod_eq_zero hhi_Lp hhi_fourier
  filter_upwards [hhi_ae] with p hp
  simp only [Pi.zero_apply] at hp ⊢
  exact (mul_eq_zero.mp hp).resolve_left (Complex.exp_ne_zero _)

lemma spectral_completeness {N : ℕ} (hN : 0 < N)
    (a : Fin N → ℤ × ℤ) (ha : Function.Injective a)
    (b : Fin N → ℝ × ℝ)
    (h_orth : ∀ i j : Fin N, i ≠ j →
      ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (((b j).1 - (b i).1) * (a k).1 + ((b j).2 - (b i).2) * (a k).2)) = 0)
    (hΩ_fin : volume (squareUnion (Finset.univ.image a)) ≠ ⊤) :
    let Ω := squareUnion (Finset.univ.image a)
    let Λ : Set (Fin 2 → ℝ) :=
      {ξ | ∃ (i : Fin N) (m : ℤ × ℤ), ξ 0 = (b i).1 + m.1 ∧ ξ 1 = (b i).2 + m.2}
    let e : (Fin 2 → ℝ) → Lp ℂ 2 (volume.restrict Ω) := fun ξ =>
      MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_fin ξ)
    Submodule.topologicalClosure (Submodule.span ℂ (Set.range fun (ξ : Λ) => e ξ.1)) = ⊤ := by
  intro Ω Λ e
  set K : Submodule ℂ (Lp ℂ 2 (volume.restrict Ω)) :=
    (Submodule.span ℂ (Set.range fun (ξ : Λ) => e ξ.1)).topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro f hf_orth
  have hf_inner : ∀ (i : Fin N) (m : ℤ × ℤ),
      ⟪e ![(b i).1 + m.1, (b i).2 + m.2], f⟫_ℂ = 0 := by
    intro i m
    set ξ : Fin 2 → ℝ := ![(b i).1 + m.1, (b i).2 + m.2]
    have hξ : ξ ∈ Λ := ⟨i, m, by simp [ξ], by simp [ξ]⟩
    have hmem : e ξ ∈ K :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨ξ, hξ⟩, rfl⟩)
    exact (Submodule.mem_orthogonal K f).mp hf_orth (e ξ) hmem
  set F : (Fin 2 → ℝ) → ℂ := ⇑f
  set Fk : Fin N → ℝ × ℝ → ℂ := fun k p => F ![(a k).1 + p.1, (a k).2 + p.2]
  set U : Matrix (Fin N) (Fin N) ℂ := fun i k =>
    Complex.exp (-(2 * Real.pi * Complex.I * ((b i).1 * (a k).1 + (b i).2 * (a k).2)))
  set V : Matrix (Fin N) (Fin N) ℂ := fun k j => (N : ℂ)⁻¹ * starRingEnd ℂ (U j k)
  have hVU : V * U = 1 := fourier_matrix_left_inv hN a b h_orth
  have hhi_zero : ∀ i : Fin N,
      (fun p : ℝ × ℝ => ∑ k : Fin N, U i k * Fk k p) =ᵐ[μ₀.prod μ₀] 0 :=
    fun i => fourier_branch_ae_zero a ha b hΩ_fin f hf_inner i
  have hFk_zero : ∀ k : Fin N, Fk k =ᵐ[μ₀.prod μ₀] 0 := by
    have hall : ∀ᵐ p ∂(μ₀.prod μ₀), ∀ i : Fin N, (U.mulVec (fun k => Fk k p)) i = 0 := by
      filter_upwards [ae_all_iff.mpr hhi_zero] with p hp i
      simpa [Matrix.mulVec, dotProduct] using hp i
    intro k
    filter_upwards [hall] with p hp
    have hvec : U.mulVec (fun r => Fk r p) = 0 := funext hp
    have hident : (fun r => Fk r p) = 0 := by
      calc (fun r => Fk r p)
          = (1 : Matrix (Fin N) (Fin N) ℂ).mulVec (fun r => Fk r p) := (Matrix.one_mulVec _).symm
        _ = (V * U).mulVec (fun r => Fk r p) := by rw [hVU]
        _ = V.mulVec (U.mulVec (fun r => Fk r p)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = V.mulVec 0 := by rw [hvec]
        _ = 0 := Matrix.mulVec_zero _
    exact congr_fun hident k
  have hF_Lp : MemLp F 2 (volume.restrict Ω) := Lp.memLp f
  have hF_sq_int : Integrable (fun x => ‖F x‖ ^ 2) (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm hF_Lp.aestronglyMeasurable).mp hF_Lp
  have hF_total_zero : ∫ x in Ω, ‖F x‖ ^ 2 = 0 := by
    change ∫ x in ⋃ a' ∈ Finset.univ.image a, unitSquare a', ‖F x‖ ^ 2 = 0
    rw [integral_biUnion_finset (Finset.univ.image a) (fun a' _ => measurableSet_unitSquare a')
      (fun a₁ _ a₂ _ hab => disjoint_unitSquare hab)
      (fun a' ha' => IntegrableOn.mono_set hF_sq_int (Set.subset_biUnion_of_mem ha'))]
    rw [Finset.sum_image (fun k₁ _ k₂ _ h => ha h)]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [setIntegral_unitSquare]
    have : (fun p : ℝ × ℝ => ‖Fk k p‖ ^ 2) =ᵐ[μ₀.prod μ₀] fun _ => 0 := by
      filter_upwards [hFk_zero k] with p hp
      simp [hp]
    rw [integral_congr_ae this, integral_zero]
  have hF_ae_sq : (fun x => ‖F x‖ ^ 2) =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hF_sq_int).mp
      hF_total_zero
  have hF_ae_zero : F =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hF_ae_sq] with x hx
    simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hx ⊢
    exact hx
  refine Lp.ext ?_
  exact hF_ae_zero.trans (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).symm

lemma isSpectral_squareUnion {N : ℕ} (hN : 0 < N)
    (a : Fin N → ℤ × ℤ) (ha : Function.Injective a)
    (b : Fin N → ℝ × ℝ)
    (hb_mod : ∀ i j : Fin N, i ≠ j →
      ¬ (∃ m : ℤ × ℤ, (b i).1 - (b j).1 = m.1 ∧ (b i).2 - (b j).2 = m.2))
    (h_orth : ∀ i j : Fin N, i ≠ j →
      ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (((b j).1 - (b i).1) * (a k).1 + ((b j).2 - (b i).2) * (a k).2)) = 0) :
    isSpectral (squareUnion (Finset.univ.image a)) := by
  have _ := hb_mod
  set A : Finset (ℤ × ℤ) := Finset.univ.image a
  have hA_nonempty : A.Nonempty := ⟨a ⟨0, hN⟩, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
  have hΩ_meas : MeasurableSet (squareUnion A) := measurableSet_squareUnion A
  have hΩ_pos : 0 < volume (squareUnion A) := pos_volume_squareUnion hA_nonempty
  have hΩ_fin : volume (squareUnion A) ≠ ⊤ := volume_squareUnion_ne_top A
  let Λ : Set (Fin 2 → ℝ) :=
    {ξ | ∃ (i : Fin N) (m : ℤ × ℤ), ξ 0 = (b i).1 + m.1 ∧ ξ 1 = (b i).2 + m.2}
  exact ⟨Λ, hΩ_meas.nullMeasurableSet, hΩ_pos, hΩ_fin,
    spectral_orthogonality a ha b h_orth hΩ_fin,
    spectral_completeness hN a ha b h_orth hΩ_fin⟩

/- ## Section 4: Continuous-to-Discrete Tiling Reduction -/

/-- A finite subset `A ⊆ ℤ × ℤ` tiles `ℤ × ℤ` by translation if there is a translation set
`S ⊆ ℤ × ℤ` such that every `z ∈ ℤ × ℤ` has a unique representation `a + s = z` with
`a ∈ A` and `s ∈ S`. -/
def DiscreteTiles (A : Finset (ℤ × ℤ)) : Prop :=
  ∃ S : Set (ℤ × ℤ), ∀ z : ℤ × ℤ, ∃! p : {a // a ∈ A} × S,
    (p.1.1.1 + p.2.1.1, p.1.1.2 + p.2.1.2) = z

lemma int_mem_Ico_iff_eq_ceil (r : ℝ) (s : ℤ) :
    (r ≤ (s : ℝ) ∧ (s : ℝ) < r + 1) ↔ s = ⌈r⌉ := by
  constructor
  · rintro ⟨h1, h2⟩
    have hle : ⌈r⌉ ≤ s := Int.ceil_le.mpr h1
    have hlt_real : (s : ℝ) < ((⌈r⌉ + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.le_ceil r]
    have hlt : s < ⌈r⌉ + 1 := by exact_mod_cast hlt_real
    omega
  · rintro rfl
    exact ⟨Int.le_ceil r, Int.ceil_lt_add_one r⟩

lemma discreteTiling_of_tilesByTranslation {A : Finset (ℤ × ℤ)} (hA : A.Nonempty)
    (hT : tilesByTranslation (squareUnion A)) :
    DiscreteTiles A := by
  rcases hT with ⟨T, hT_cnt, h_cov, h_ov⟩
  set Ω := squareUnion A
  set E_cov : Set (Fin 2 → ℝ) := Set.univ \ ⋃ t ∈ T, translateSet Ω t
  set P : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := {p | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2}
  have hP_sub : P ⊆ T ×ˢ T := fun p hp => ⟨hp.1, hp.2.1⟩
  have hP_cnt : P.Countable := (hT_cnt.prod hT_cnt).mono hP_sub
  set E_ov : Set (Fin 2 → ℝ) := ⋃ p ∈ P, (translateSet Ω p.1 ∩ translateSet Ω p.2)
  have hE_ov_zero : volume E_ov = 0 := by
    refine (measure_biUnion_null_iff hP_cnt).mpr ?_
    rintro ⟨t₁, t₂⟩ ⟨ht₁, ht₂, hne⟩
    exact h_ov ht₁ ht₂ hne
  set E_raw : Set (Fin 2 → ℝ) := E_cov ∪ E_ov
  have hE_raw_zero : volume E_raw = 0 :=
    measure_union_null h_cov hE_ov_zero
  set E_bad : Set (Fin 2 → ℝ) := ⋃ m : ℤ × ℤ, (fun u => intVec m + u) ⁻¹' E_raw
  have hE_bad_zero : volume E_bad = 0 := by
    refine measure_iUnion_null fun m => ?_
    have hmp := measurePreserving_add_left (volume : Measure (Fin 2 → ℝ)) (intVec m)
    rw [hmp.measure_preimage_emb (MeasurableEquiv.addLeft (intVec m)).measurableEmbedding]
    exact hE_raw_zero
  have hne_good : (unitSquare (0, 0) \ E_bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle : volume (unitSquare (0, 0)) ≤ volume E_bad := measure_mono hemp
    rw [volume_unitSquare, hE_bad_zero] at hle
    exact not_le_of_gt zero_lt_one hle
  rcases hne_good with ⟨u, _, hu_not_bad⟩
  have hu_good : ∀ z : ℤ × ℤ, intVec z + u ∉ E_raw := by
    intro z hz
    apply hu_not_bad
    exact Set.mem_iUnion.mpr ⟨z, hz⟩
  let φ : (Fin 2 → ℝ) → ℤ × ℤ := fun t => (⌈t 0 - u 0⌉, ⌈t 1 - u 1⌉)
  have hmem_iff : ∀ (z a : ℤ × ℤ) (t : Fin 2 → ℝ),
      intVec z + u - t ∈ unitSquare a ↔ (a.1 + (φ t).1, a.2 + (φ t).2) = z := by
    rintro ⟨z1, z2⟩ a t
    simp only [unitSquare, Set.mem_ofPred_eq, Pi.sub_apply, Pi.add_apply, intVec_zero, intVec_one,
      φ, Prod.mk.injEq]
    have h0 : ((a.1 : ℝ) ≤ z1 + u 0 - t 0 ∧ z1 + u 0 - t 0 < (a.1 : ℝ) + 1) ↔
        a.1 + ⌈t 0 - u 0⌉ = z1 := by
      have hrew : ((a.1 : ℝ) ≤ z1 + u 0 - t 0 ∧ z1 + u 0 - t 0 < (a.1 : ℝ) + 1) ↔
          (t 0 - u 0 ≤ ((z1 - a.1 : ℤ) : ℝ) ∧ ((z1 - a.1 : ℤ) : ℝ) < (t 0 - u 0) + 1) := by
        push_cast; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hrew, int_mem_Ico_iff_eq_ceil]
      omega
    have h1 : ((a.2 : ℝ) ≤ z2 + u 1 - t 1 ∧ z2 + u 1 - t 1 < (a.2 : ℝ) + 1) ↔
        a.2 + ⌈t 1 - u 1⌉ = z2 := by
      have hrew : ((a.2 : ℝ) ≤ z2 + u 1 - t 1 ∧ z2 + u 1 - t 1 < (a.2 : ℝ) + 1) ↔
          (t 1 - u 1 ≤ ((z2 - a.2 : ℤ) : ℝ) ∧ ((z2 - a.2 : ℤ) : ℝ) < (t 1 - u 1) + 1) := by
        push_cast; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hrew, int_mem_Ico_iff_eq_ceil]
      omega
    tauto
  have _ := hA
  refine ⟨φ '' T, fun z => ?_⟩
  have hz_cov : intVec z + u ∈ ⋃ t ∈ T, translateSet Ω t := by
    by_contra hncov
    exact hu_good z (Or.inl ⟨Set.mem_univ _, hncov⟩)
  rcases Set.mem_iUnion₂.mp hz_cov with ⟨t, htT, hzt⟩
  rcases Set.mem_iUnion₂.mp hzt with ⟨a, haA, hza⟩
  have hza_eq : (a.1 + (φ t).1, a.2 + (φ t).2) = z := (hmem_iff z a t).mp hza
  refine ⟨⟨⟨a, haA⟩, ⟨φ t, ⟨t, htT, rfl⟩⟩⟩, hza_eq, ?_⟩
  rintro ⟨⟨a', ha'A⟩, ⟨s', ⟨t', ht'T, rfl⟩⟩⟩ hz'_eq
  have hza' : intVec z + u - t' ∈ unitSquare a' := (hmem_iff z a' t').mpr hz'_eq
  have hzt' : intVec z + u ∈ translateSet Ω t' :=
    Set.mem_iUnion₂.mpr ⟨a', ha'A, hza'⟩
  have htt' : t' = t := by
    by_contra hne
    apply hu_good z
    refine Or.inr (Set.mem_iUnion₂.mpr ⟨(t', t), ?_, ⟨hzt', hzt⟩⟩)
    exact ⟨ht'T, htT, hne⟩
  subst htt'
  have haa' : a' = a := by
    have h1 : a'.1 + (φ t').1 = a.1 + (φ t').1 := by
      have := congr_arg Prod.fst (hz'_eq.trans hza_eq.symm); simpa using this
    have h2 : a'.2 + (φ t').2 = a.2 + (φ t').2 := by
      have := congr_arg Prod.snd (hz'_eq.trans hza_eq.symm); simpa using this
    ext <;> omega
  subst haa'
  rfl

/- ## Section 5: Master Refutation Corollary -/

/-- If `a : Fin N → ℤ × ℤ` (`0 < N`, injective) and `b : Fin N → ℝ × ℝ` form a discrete
spectral pair whose image `A = Finset.univ.image a` does not tile `ℤ × ℤ` by translation,
then 2D Fuglede's conjecture (`FugledeConjectureFor 2`) is false. -/
lemma not_fugledeConjectureFor_two_of_discrete {N : ℕ} (hN : 0 < N)
    (a : Fin N → ℤ × ℤ) (ha : Function.Injective a)
    (b : Fin N → ℝ × ℝ)
    (hb_mod : ∀ i j : Fin N, i ≠ j →
      ¬ (∃ m : ℤ × ℤ, (b i).1 - (b j).1 = m.1 ∧ (b i).2 - (b j).2 = m.2))
    (h_orth : ∀ i j : Fin N, i ≠ j →
      ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (((b j).1 - (b i).1) * (a k).1 + ((b j).2 - (b i).2) * (a k).2)) = 0)
    (h_not_tile : ¬ DiscreteTiles (Finset.univ.image a)) :
    ¬ FugledeConjectureFor 2 := by
  intro hFug
  set A : Finset (ℤ × ℤ) := Finset.univ.image a
  have hA : A.Nonempty := ⟨a ⟨0, hN⟩, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
  have h_spec : isSpectral (squareUnion A) := isSpectral_squareUnion hN a ha b hb_mod h_orth
  have h_tile : tilesByTranslation (squareUnion A) :=
    (hFug (squareUnion A) (isBounded_squareUnion A) (measurableSet_squareUnion A)
      (pos_volume_squareUnion hA)).mp h_spec
  exact h_not_tile (discreteTiling_of_tilesByTranslation hA h_tile)

end FugledeDim2.Bridge

end Fuglede
