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
public import Erdos1132II.Defs

@[expose] public section

/-!
# Proof of Erdős Problem 1132 (Part ii)

We prove `Erdos1132.erdos_1132.parts.ii`: for any injective sequence `x : ℕ → ℝ` in `[-1, 1]`,
for Lebesgue almost every `t ∈ (-1, 1)` and every `ε > 0`,
`(2 / π - ε) * log n ≤ lebesgueFunction n x t` holds for infinitely many `n`.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Ws88Proof

/- Part 1: Poisson Kernel and Elementary Calculus -/

/-- The Poisson kernel $p_s(t) = \frac{s}{\pi (t^2 + s^2)}$ on the real line. -/
noncomputable def poissonKernel (s t : ℝ) : ℝ :=
  s / (Real.pi * (t ^ 2 + s ^ 2))

lemma poissonKernel_pos {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 < poissonKernel s t := by
  unfold poissonKernel
  positivity

lemma poissonKernel_nonneg {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 ≤ poissonKernel s t :=
  (poissonKernel_pos hs t).le

lemma poissonKernel_neg (s t : ℝ) : poissonKernel s (-t) = poissonKernel s t := by
  unfold poissonKernel
  ring

lemma poissonKernel_le {s : ℝ} (hs : 0 < s) (t : ℝ) :
    poissonKernel s t ≤ 1 / (Real.pi * s) := by
  unfold poissonKernel
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : s ^ 2 ≤ t ^ 2 + s ^ 2 := by nlinarith
  have h2 : s / (Real.pi * (t ^ 2 + s ^ 2)) ≤ s / (Real.pi * s ^ 2) := by
    gcongr
  have hs0 : s ≠ 0 := hs.ne'
  have h3 : s / (Real.pi * s ^ 2) = 1 / (Real.pi * s) := by
    field_simp [hs0, hpi.ne']
  linarith

lemma poissonKernel_continuous {s : ℝ} (hs : 0 < s) : Continuous (poissonKernel s) := by
  unfold poissonKernel
  apply Continuous.div continuous_const
  · fun_prop
  · intro t
    positivity

lemma hasDerivAt_arctan_div_pi {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (fun y : ℝ => Real.arctan (y / s) / Real.pi) (poissonKernel s t) t := by
  have h1 : HasDerivAt (fun y : ℝ => y / s) (1 / s) t := (hasDerivAt_id t).div_const s
  have h2 : HasDerivAt (fun y : ℝ => Real.arctan (y / s)) (1 / (1 + (t / s) ^ 2) * (1 / s)) t :=
    by simpa [Function.comp_def] using (Real.hasDerivAt_arctan (t / s)).comp t h1
  have h3 := h2.div_const Real.pi
  have heq : 1 / (1 + (t / s) ^ 2) * (1 / s) / Real.pi = poissonKernel s t := by
    unfold poissonKernel
    have hs0 : s ≠ 0 := hs.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hden : t ^ 2 + s ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + (t / s) ^ 2 ≠ 0 := by positivity
    field_simp [hs0, hpi, hden, hden2]
    ring
  rwa [heq] at h3

lemma poissonKernel_integrable {s : ℝ} (hs : 0 < s) : Integrable (poissonKernel s) := by
  have h1 : Integrable (fun t : ℝ => (1 + (t / s) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div hs.ne'
  have h2 : Integrable (fun t : ℝ => (1 / (Real.pi * s)) * (1 + (t / s) ^ 2)⁻¹) :=
    h1.const_mul _
  refine h2.congr (Eventually.of_forall fun t => ?_)
  unfold poissonKernel
  have hs0 : s ≠ 0 := hs.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden : t ^ 2 + s ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + (t / s) ^ 2 ≠ 0 := by positivity
  field_simp [hs0, hpi, hden, hden2]
  ring

lemma integral_poissonKernel {s : ℝ} (hs : 0 < s) : ∫ t, poissonKernel s t = 1 := by
  have h := integral_of_hasDerivAt_of_tendsto (f := fun y : ℝ => Real.arctan (y / s) / Real.pi)
    (m := -(Real.pi / 2) / Real.pi) (n := (Real.pi / 2) / Real.pi)
    (fun y => hasDerivAt_arctan_div_pi hs y)
    (poissonKernel_integrable hs) ?_ ?_
  · rw [h]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  · have hdiv : Tendsto (fun y : ℝ => y / s) atBot atBot :=
      Tendsto.atBot_div_const hs tendsto_id
    exact ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv).div_const Real.pi
  · have hdiv : Tendsto (fun y : ℝ => y / s) atTop atTop :=
      Tendsto.atTop_div_const hs tendsto_id
    exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv).div_const Real.pi

lemma integral_poissonKernel_sub {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∫ y, poissonKernel s (x - y) = 1 := by
  have h1 : (fun y => poissonKernel s (x - y)) = (fun y => poissonKernel s (y - x)) := by
    ext y
    rw [← poissonKernel_neg, neg_sub]
  rw [h1, integral_sub_right_eq_self (poissonKernel s) x, integral_poissonKernel hs]

lemma integral_poissonKernel_Icc {s : ℝ} (hs : 0 < s) (x a b : ℝ) (hab : a ≤ b) :
    ∫ t in Icc a b, poissonKernel s (x - t) =
      (Real.arctan ((b - x) / s) - Real.arctan ((a - x) / s)) / Real.pi := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hsub : ∀ t, poissonKernel s (x - t) = poissonKernel s (t - x) := fun t => by
    rw [← poissonKernel_neg, neg_sub]
  simp_rw [hsub]
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun y : ℝ => Real.arctan ((y - x) / s) / Real.pi) (poissonKernel s (t - x)) t := by
    intro t _
    have h1 : HasDerivAt (fun y : ℝ => y - x) 1 t := (hasDerivAt_id t).sub_const x
    have h2 := (hasDerivAt_arctan_div_pi hs (t - x)).comp t h1
    simpa [Function.comp_def, mul_one] using h2
  have hint : IntervalIntegrable (fun t => poissonKernel s (t - x)) volume a b :=
    ((poissonKernel_continuous hs).comp (continuous_id.sub continuous_const)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

lemma integral_poissonKernel_tail_le {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    ∫ t in {t : ℝ | R < |t|}, poissonKernel s t ≤ 2 * s / (Real.pi * R) := by
  have hset : {t : ℝ | R < |t|} = Iio (-R) ∪ Ioi R := by
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, lt_neg]
    tauto
  rw [hset]
  have hdisj : Disjoint (Iio (-R)) (Ioi R) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    linarith [mem_Iio.mp ht1, mem_Ioi.mp ht2]
  rw [setIntegral_union hdisj measurableSet_Ioi
    (poissonKernel_integrable hs).integrableOn (poissonKernel_integrable hs).integrableOn]
  have hIio : ∫ t in Iio (-R), poissonKernel s t = ∫ t in Ioi R, poissonKernel s t := by
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    simp_rw [poissonKernel_neg]
  have hbound : ∫ t in Ioi R, poissonKernel s t ≤ s / (Real.pi * R) := by
    have hle : ∀ t ∈ Ioi R, poissonKernel s t ≤ (s / Real.pi) * (t ^ 2)⁻¹ := by
      intro t ht
      have ht0 : 0 < t := lt_trans hR ht
      unfold poissonKernel
      have h1 : s / (Real.pi * (t ^ 2 + s ^ 2)) ≤ s / (Real.pi * t ^ 2) := by
        gcongr
        nlinarith
      have h2 : s / (Real.pi * t ^ 2) = (s / Real.pi) * (t ^ 2)⁻¹ := by
        field_simp [Real.pi_ne_zero, ht0.ne']
      linarith
    have hint_rhs : IntegrableOn (fun t : ℝ => (s / Real.pi) * (t ^ 2)⁻¹) (Ioi R) := by
      have h2 : IntegrableOn (fun t : ℝ => (s / Real.pi) * t ^ ((-2 : ℝ))) (Ioi R) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) hR).const_mul (s / Real.pi)
      refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have ht0 : 0 < t := lt_trans hR ht
      simp [Real.rpow_neg ht0.le]
    calc ∫ t in Ioi R, poissonKernel s t
        ≤ ∫ t in Ioi R, (s / Real.pi) * (t ^ 2)⁻¹ :=
          setIntegral_mono_on (poissonKernel_integrable hs).integrableOn hint_rhs
            measurableSet_Ioi hle
      _ = (s / Real.pi) * ∫ t in Ioi R, t ^ (-2 : ℝ) := by
          rw [integral_const_mul]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := lt_trans hR ht
          simp [Real.rpow_neg ht0.le]
      _ = (s / Real.pi) * (-(R ^ ((-2 : ℝ) + 1)) / ((-2 : ℝ) + 1)) := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) hR]
      _ = s / (Real.pi * R) := by
          norm_num [Real.rpow_neg_one]
          ring
  rw [hIio]
  have h2eq : s / (Real.pi * R) + s / (Real.pi * R) = 2 * s / (Real.pi * R) := by ring
  linarith

lemma poissonKernel_conv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    ∫ y, poissonKernel a (x - y) * poissonKernel b y = poissonKernel (a + b) x := by
  have hint_prod : Integrable (fun y => poissonKernel a (x - y) * poissonKernel b y) := by
    have hcont : Continuous (fun y => poissonKernel a (x - y) * poissonKernel b y) :=
      ((poissonKernel_continuous ha).comp (continuous_const.sub continuous_id)).mul
        (poissonKernel_continuous hb)
    refine ((poissonKernel_integrable hb).const_mul (1 / (Real.pi * a))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (poissonKernel_nonneg ha _)
      (poissonKernel_nonneg hb _))]
    exact mul_le_mul_of_nonneg_right (poissonKernel_le ha _) (poissonKernel_nonneg hb _)
  by_cases hxa : x = 0 ∧ a = b
  · rcases hxa with ⟨rfl, rfl⟩
    let F : ℝ → ℝ := fun y =>
      (1 / (2 * Real.pi ^ 2)) * (y / (y ^ 2 + a ^ 2) + (1 / a) * Real.arctan (y / a))
    have hderiv : ∀ y, HasDerivAt F (poissonKernel a (0 - y) * poissonKernel a y) y := by
      intro y
      have h1 : HasDerivAt (fun y : ℝ => y / (y ^ 2 + a ^ 2))
          ((1 * (y ^ 2 + a ^ 2) - y * (2 * y)) / (y ^ 2 + a ^ 2) ^ 2) y := by
        refine (hasDerivAt_id y).div ?_ (by positivity)
        simpa using ((hasDerivAt_pow 2 y).add_const (a ^ 2))
      have h2a : HasDerivAt (fun y : ℝ => Real.arctan (y / a))
          (1 / (1 + (y / a) ^ 2) * (1 / a)) y := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_arctan (y / a)).comp y ((hasDerivAt_id y).div_const a)
      have h2 := h2a.const_mul (1 / a)
      have h3 := (h1.add h2).const_mul (1 / (2 * Real.pi ^ 2))
      have heq : (1 / (2 * Real.pi ^ 2)) *
          ((1 * (y ^ 2 + a ^ 2) - y * (2 * y)) / (y ^ 2 + a ^ 2) ^ 2 +
            (1 / a) * (1 / (1 + (y / a) ^ 2) * (1 / a))) =
          poissonKernel a (0 - y) * poissonKernel a y := by
        unfold poissonKernel
        have ha0 : a ≠ 0 := ha.ne'
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hden : y ^ 2 + a ^ 2 ≠ 0 := by positivity
        have hden2 : 1 + (y / a) ^ 2 ≠ 0 := by positivity
        field_simp [ha0, hpi, hden, hden2]
        ring
      rwa [heq] at h3
    have hrat_top : Tendsto (fun y : ℝ => y / (y ^ 2 + a ^ 2)) atTop (nhds 0) := by
      have h1 : Tendsto (fun y : ℝ => 1 / (y + a ^ 2 / y)) atTop (nhds 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        have ha2 : Tendsto (fun y : ℝ => a ^ 2 / y) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa using tendsto_id.atTop_add ha2
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hy0 : y ≠ 0 := hy.ne'
      field_simp [hy0]
    have hrat_bot : Tendsto (fun y : ℝ => y / (y ^ 2 + a ^ 2)) atBot (nhds 0) := by
      have h := (hrat_top.comp tendsto_neg_atBot_atTop).neg
      simpa [neg_div, neg_sq] using h
    have htop : Tendsto F atTop
        (nhds ((1 / (2 * Real.pi ^ 2)) * (0 + (1 / a) * (Real.pi / 2)))) := by
      refine Tendsto.const_mul _ (hrat_top.add (Tendsto.const_mul _ ?_))
      exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (Tendsto.atTop_div_const ha tendsto_id)
    have hbot : Tendsto F atBot
        (nhds ((1 / (2 * Real.pi ^ 2)) * (0 + (1 / a) * (-(Real.pi / 2))))) := by
      refine Tendsto.const_mul _ (hrat_bot.add (Tendsto.const_mul _ ?_))
      exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        (Tendsto.atBot_div_const ha tendsto_id)
    rw [integral_of_hasDerivAt_of_tendsto hderiv hint_prod hbot htop]
    unfold poissonKernel
    have ha0 : a ≠ 0 := ha.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [ha0, hpi]
    ring
  · have hDelta_pos : 0 < (x ^ 2 + (a + b) ^ 2) * (x ^ 2 + (a - b) ^ 2) := by
      have h1 : 0 < x ^ 2 + (a + b) ^ 2 := by positivity
      have h2 : 0 < x ^ 2 + (a - b) ^ 2 := by
        by_cases hx : x = 0
        · have hab : a ≠ b := fun h => hxa ⟨hx, h⟩
          have : (a - b) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
          nlinarith
        · have : x ^ 2 > 0 := sq_pos_of_ne_zero hx
          nlinarith
      exact mul_pos h1 h2
    set Δ := (x ^ 2 + (a + b) ^ 2) * (x ^ 2 + (a - b) ^ 2)
    set C := -2 * x / Δ
    set D₁ := (x ^ 2 + b ^ 2 - a ^ 2) / Δ
    set D₂ := (x ^ 2 + a ^ 2 - b ^ 2) / Δ
    let G : ℝ → ℝ := fun y =>
      (a * b / Real.pi ^ 2) *
        ((C / 2) * Real.log (((y - x) ^ 2 + a ^ 2) / (y ^ 2 + b ^ 2)) +
          (D₁ / a) * Real.arctan ((y - x) / a) +
          (D₂ / b) * Real.arctan (y / b))
    have hderiv : ∀ y, HasDerivAt G (poissonKernel a (x - y) * poissonKernel b y) y := by
      intro y
      have hu : 0 < (y - x) ^ 2 + a ^ 2 := by positivity
      have hv : 0 < y ^ 2 + b ^ 2 := by positivity
      have hlog : HasDerivAt (fun y : ℝ => Real.log (((y - x) ^ 2 + a ^ 2) / (y ^ 2 + b ^ 2)))
          (((2 * (y - x) * (y ^ 2 + b ^ 2) - ((y - x) ^ 2 + a ^ 2) * (2 * y)) /
            (y ^ 2 + b ^ 2) ^ 2) / (((y - x) ^ 2 + a ^ 2) / (y ^ 2 + b ^ 2))) y := by
        have hnum : HasDerivAt (fun y : ℝ => (y - x) ^ 2 + a ^ 2) (2 * (y - x)) y := by
          have hsub : HasDerivAt (fun y : ℝ => y - x) 1 y := (hasDerivAt_id y).sub_const x
          have hsq : HasDerivAt (fun y : ℝ => (y - x) ^ 2) (2 * (y - x) ^ 1 * 1) y := by
            simpa [Function.comp_def] using (hasDerivAt_pow 2 (y - x)).comp y hsub
          simpa using hsq.add_const (a ^ 2)
        have hden : HasDerivAt (fun y : ℝ => y ^ 2 + b ^ 2) (2 * y) y := by
          simpa using (hasDerivAt_pow 2 y).add_const (b ^ 2)
        exact (hnum.div hden hv.ne').log (div_pos hu hv).ne'
      have hat1 : HasDerivAt (fun y : ℝ => Real.arctan ((y - x) / a))
          (1 / (1 + ((y - x) / a) ^ 2) * (1 / a)) y := by
        have h1 : HasDerivAt (fun y : ℝ => (y - x) / a) (1 / a) y :=
          ((hasDerivAt_id y).sub_const x).div_const a
        simpa [Function.comp_def] using (Real.hasDerivAt_arctan ((y - x) / a)).comp y h1
      have hat2 : HasDerivAt (fun y : ℝ => Real.arctan (y / b))
          (1 / (1 + (y / b) ^ 2) * (1 / b)) y := by
        have h1 : HasDerivAt (fun y : ℝ => y / b) (1 / b) y := (hasDerivAt_id y).div_const b
        simpa [Function.comp_def] using (Real.hasDerivAt_arctan (y / b)).comp y h1
      have hG := (((hlog.const_mul (C / 2)).add (hat1.const_mul (D₁ / a))).add
        (hat2.const_mul (D₂ / b))).const_mul (a * b / Real.pi ^ 2)
      have heq : (a * b / Real.pi ^ 2) *
          ((C / 2) * (((2 * (y - x) * (y ^ 2 + b ^ 2) - ((y - x) ^ 2 + a ^ 2) * (2 * y)) /
              (y ^ 2 + b ^ 2) ^ 2) / (((y - x) ^ 2 + a ^ 2) / (y ^ 2 + b ^ 2))) +
            (D₁ / a) * (1 / (1 + ((y - x) / a) ^ 2) * (1 / a)) +
            (D₂ / b) * (1 / (1 + (y / b) ^ 2) * (1 / b))) =
          poissonKernel a (x - y) * poissonKernel b y := by
        unfold poissonKernel
        have ha0 : a ≠ 0 := ha.ne'
        have hb0 : b ≠ 0 := hb.ne'
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hΔ0 : Δ ≠ 0 := hDelta_pos.ne'
        have hu' : (x - y) ^ 2 + a ^ 2 ≠ 0 := by positivity
        have h1a : 1 + ((y - x) / a) ^ 2 ≠ 0 := by positivity
        have h1b : 1 + (y / b) ^ 2 ≠ 0 := by positivity
        simp only [C, D₁, D₂]
        field_simp [ha0, hb0, hpi, hΔ0, hu.ne', hv.ne', hu', h1a, h1b]
        simp only [Δ]
        ring
      rwa [heq] at hG
    have hlog_top : Tendsto (fun y : ℝ => Real.log (((y - x) ^ 2 + a ^ 2) / (y ^ 2 + b ^ 2)))
        atTop (nhds 0) := by
      have hratio : Tendsto (fun y : ℝ => ((y - x) ^ 2 + a ^ 2) / (y ^ 2 + b ^ 2))
          atTop (nhds 1) := by
        have hnum : Tendsto (fun y : ℝ => (1 - x / y) ^ 2 + a ^ 2 / y ^ 2) atTop (nhds 1) := by
          have h1 : Tendsto (fun y : ℝ => x / y) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have h2 : Tendsto (fun y : ℝ => a ^ 2 / y ^ 2) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
          simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow 2).add h2
        have hden : Tendsto (fun y : ℝ => 1 + b ^ 2 / y ^ 2) atTop (nhds 1) := by
          have h2 : Tendsto (fun y : ℝ => b ^ 2 / y ^ 2) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h2
        have hdiv := hnum.div hden one_ne_zero
        rw [div_one] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        have hy0 : y ≠ 0 := hy.ne'
        dsimp only [Pi.div_apply]
        field_simp [hy0]
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
      simpa [Function.comp_def, Real.log_one] using hcomp
    have hlog_bot : Tendsto (fun y : ℝ => Real.log (((y - x) ^ 2 + a ^ 2) / (y ^ 2 + b ^ 2)))
        atBot (nhds 0) := by
      have hratio : Tendsto (fun y : ℝ => ((y - x) ^ 2 + a ^ 2) / (y ^ 2 + b ^ 2))
          atBot (nhds 1) := by
        have hsq : Tendsto (fun y : ℝ => y ^ 2) atBot atTop := by
          have h : Tendsto (fun y : ℝ => (-y) ^ 2) atBot atTop :=
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
          exact h.congr fun y => by simp
        have hnum : Tendsto (fun y : ℝ => (1 - x / y) ^ 2 + a ^ 2 / y ^ 2) atBot (nhds 1) := by
          have h1 : Tendsto (fun y : ℝ => x / y) atBot (nhds 0) :=
            tendsto_const_nhds.div_atBot tendsto_id
          have h2 : Tendsto (fun y : ℝ => a ^ 2 / y ^ 2) atBot (nhds 0) :=
            tendsto_const_nhds.div_atTop hsq
          simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow 2).add h2
        have hden : Tendsto (fun y : ℝ => 1 + b ^ 2 / y ^ 2) atBot (nhds 1) := by
          have h2 : Tendsto (fun y : ℝ => b ^ 2 / y ^ 2) atBot (nhds 0) :=
            tendsto_const_nhds.div_atTop hsq
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h2
        have hdiv := hnum.div hden one_ne_zero
        rw [div_one] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
        have hy0 : y ≠ 0 := hy.ne
        dsimp only [Pi.div_apply]
        field_simp [hy0]
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
      simpa [Function.comp_def, Real.log_one] using hcomp
    have htop : Tendsto G atTop (nhds ((a * b / Real.pi ^ 2) *
        ((C / 2) * 0 + (D₁ / a) * (Real.pi / 2) + (D₂ / b) * (Real.pi / 2)))) := by
      refine Tendsto.const_mul _ (((hlog_top.const_mul _).add (Tendsto.const_mul _ ?_)).add
        (Tendsto.const_mul _ ?_))
      · exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (Tendsto.atTop_div_const ha (tendsto_id.atTop_add tendsto_const_nhds))
      · exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (Tendsto.atTop_div_const hb tendsto_id)
    have hbot : Tendsto G atBot (nhds ((a * b / Real.pi ^ 2) *
        ((C / 2) * 0 + (D₁ / a) * (-(Real.pi / 2)) + (D₂ / b) * (-(Real.pi / 2))))) := by
      refine Tendsto.const_mul _ (((hlog_bot.const_mul _).add (Tendsto.const_mul _ ?_)).add
        (Tendsto.const_mul _ ?_))
      · exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
          (Tendsto.atBot_div_const ha (tendsto_id.atBot_add tendsto_const_nhds))
      · exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
          (Tendsto.atBot_div_const hb tendsto_id)
    rw [integral_of_hasDerivAt_of_tendsto hderiv hint_prod hbot htop]
    unfold poissonKernel
    have ha0 : a ≠ 0 := ha.ne'
    have hb0 : b ≠ 0 := hb.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hΔ0 : Δ ≠ 0 := hDelta_pos.ne'
    have hden : x ^ 2 + (a + b) ^ 2 ≠ 0 := by positivity
    simp only [D₁, D₂]
    field_simp [ha0, hb0, hpi, hΔ0, hden]
    simp only [Δ]
    ring

/- Part 2: Approximate Identity L¹ Convergence -/

lemma tendsto_integral_indicator_sub {E : Set ℝ} (hE : MeasurableSet E)
    (hE_fin : volume E < ⊤) :
    Tendsto (fun t : ℝ => ∫ x, |E.indicator (1 : ℝ → ℝ) (x - t) - E.indicator 1 x|)
      (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf : Integrable (E.indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const hE_fin.ne).integrable_indicator hE
  obtain ⟨g, hg_supp, hg_dist, hgc, hg_int⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le (show (0 : ℝ) < ε / 4 by linarith)
  obtain ⟨M, hM⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R := max M 1 + 1
  have hR_pos : 0 < R := by positivity
  have huc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hgc
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (4 * (2 * R))) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ_pos one_pos)] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have ht_δ : |t| < δ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_1 : |t| < 1 := lt_of_lt_of_le ht (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => abs_nonneg _)]
  have h1 : ∀ x, |E.indicator (1 : ℝ → ℝ) (x - t) - E.indicator 1 x| ≤
      |E.indicator (1 : ℝ → ℝ) (x - t) - g (x - t)| +
      |g (x - t) - g x| +
      |g x - E.indicator (1 : ℝ → ℝ) x| := fun x => by
    calc |E.indicator (1 : ℝ → ℝ) (x - t) - E.indicator 1 x|
        = |(E.indicator (1 : ℝ → ℝ) (x - t) - g (x - t)) + (g (x - t) - g x) +
            (g x - E.indicator (1 : ℝ → ℝ) x)| := by ring_nf
      _ ≤ |(E.indicator (1 : ℝ → ℝ) (x - t) - g (x - t)) + (g (x - t) - g x)| +
            |g x - E.indicator (1 : ℝ → ℝ) x| := abs_add_le _ _
      _ ≤ _ := by
            linarith [abs_add_le (E.indicator (1 : ℝ → ℝ) (x - t) - g (x - t)) (g (x - t) - g x)]
  have hint1 : Integrable (fun x => |E.indicator (1 : ℝ → ℝ) (x - t) - g (x - t)|) :=
    ((hf.sub hg_int).comp_sub_right t).abs
  have hint2 : Integrable (fun x => |g (x - t) - g x|) :=
    ((hg_int.comp_sub_right t).sub hg_int).abs
  have hint3 : Integrable (fun x => |g x - E.indicator (1 : ℝ → ℝ) x|) :=
    (hg_int.sub hf).abs
  have hint_lhs : Integrable (fun x => |E.indicator (1 : ℝ → ℝ) (x - t) - E.indicator 1 x|) :=
    ((hf.comp_sub_right t).sub hf).abs
  have hsplit : ∫ x, |E.indicator (1 : ℝ → ℝ) (x - t) - E.indicator 1 x| ≤
      (∫ x, |E.indicator (1 : ℝ → ℝ) (x - t) - g (x - t)|) +
      (∫ x, |g (x - t) - g x|) +
      (∫ x, |g x - E.indicator (1 : ℝ → ℝ) x|) := by
    have hadd1 := integral_add (hint1.add hint2) hint3
    have hadd2 := integral_add hint1 hint2
    have hmono := integral_mono hint_lhs ((hint1.add hint2).add hint3) h1
    simp only [Pi.add_apply] at hadd1 hadd2 hmono
    linarith
  have hterm1 : ∫ x, |E.indicator (1 : ℝ → ℝ) (x - t) - g (x - t)| ≤ ε / 4 := by
    rw [integral_sub_right_eq_self (fun y => |E.indicator (1 : ℝ → ℝ) y - g y|) t]
    simpa [Real.norm_eq_abs] using hg_dist
  have hterm3 : ∫ x, |g x - E.indicator (1 : ℝ → ℝ) x| ≤ ε / 4 := by
    simpa [Real.norm_eq_abs, abs_sub_comm] using hg_dist
  have hterm2 : ∫ x, |g (x - t) - g x| ≤ ε / 4 := by
    have hsupp_diff : ∀ x, x ∉ Icc (-R) R → |g (x - t) - g x| = 0 := by
      intro x hx
      have hxR : R < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hx_out : x ∉ tsupport g := fun h => by
        have := hM h
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
        have : M ≤ max M 1 := le_max_left _ _
        linarith
      have hxt_out : x - t ∉ tsupport g := fun h => by
        have := hM h
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
        have : |x| - |t| ≤ |x - t| := abs_sub_abs_le_abs_sub x t
        have : M ≤ max M 1 := le_max_left _ _
        linarith
      rw [image_eq_zero_of_notMem_tsupport hx_out, image_eq_zero_of_notMem_tsupport hxt_out]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_diff]
    have hpt : ∀ x ∈ Icc (-R) R, |g (x - t) - g x| ≤ ε / (4 * (2 * R)) := fun x _ => by
      have hdist : dist (x - t) x < δ := by
        rw [Real.dist_eq]; simpa [abs_neg] using ht_δ
      exact (by simpa [Real.dist_eq] using hδ hdist : |g (x - t) - g x| < _).le
    have hbound := setIntegral_mono_on hint2.integrableOn (integrableOn_const (by simp))
      measurableSet_Icc hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc] at hbound
    have hvol : (ENNReal.ofReal (R - -R)).toReal = 2 * R := by
      rw [ENNReal.toReal_ofReal (by linarith)]; ring
    rw [hvol] at hbound
    have hval : 2 * R * (ε / (4 * (2 * R))) = ε / 4 := by
      have h2R : 2 * R ≠ 0 := by positivity
      field_simp [h2R]
    linarith
  linarith

lemma approx_id_compl_integral_tendsto {E : Set ℝ} (hE : MeasurableSet E)
    (hE_fin : volume E < ⊤)
    {K : ℕ → ℝ → ℝ}
    (hK_meas : ∀ n, Measurable (K n))
    (hK_nonneg : ∀ n t, 0 ≤ K n t)
    (hK_int : ∀ n, Integrable (K n))
    (hK_one : ∀ n, ∫ t, K n t = 1)
    (hK_tail : ∀ δ > 0, Tendsto (fun n => ∫ t in {t : ℝ | δ < |t|}, K n t) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x in E, ∫ y in Eᶜ, K n (x - y)) atTop (nhds 0) := by
  let φ : ℝ → ℝ := fun t => ∫ x in E, Eᶜ.indicator (1 : ℝ → ℝ) (x - t)
  have hφ_nonneg : ∀ t, 0 ≤ φ t := fun t =>
    setIntegral_nonneg hE fun x _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hφ_le_vol : ∀ t, φ t ≤ volume.real E := fun t => by
    have h1_int : IntegrableOn (fun x : ℝ => Eᶜ.indicator (1 : ℝ → ℝ) (x - t)) E := by
      refine (integrableOn_const hE_fin.ne (C := (1 : ℝ))).mono'
        (((measurable_const.indicator hE.compl).comp (measurable_id.sub_const t)).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      by_cases hxt : x - t ∈ Eᶜ <;> simp [hxt]
    calc φ t ≤ ∫ _ in E, (1 : ℝ) :=
          setIntegral_mono_on h1_int (integrableOn_const hE_fin.ne) hE fun x _ => by
            by_cases hxt : x - t ∈ Eᶜ <;> simp [hxt]
      _ = volume.real E := by simp
  have hφ_le_diff : ∀ t, φ t ≤ ∫ x, |E.indicator (1 : ℝ → ℝ) (x - t) - E.indicator 1 x| := fun t => by
    have hint_diff : Integrable (fun x => |E.indicator (1 : ℝ → ℝ) (x - t) - E.indicator 1 x|) := by
      have hf : Integrable (E.indicator (1 : ℝ → ℝ)) :=
        (integrableOn_const hE_fin.ne).integrable_indicator hE
      exact ((hf.comp_sub_right t).sub hf).abs
    calc φ t = ∫ x, E.indicator (fun x => Eᶜ.indicator (1 : ℝ → ℝ) (x - t)) x :=
          (integral_indicator hE).symm
      _ ≤ ∫ x, |E.indicator (1 : ℝ → ℝ) (x - t) - E.indicator 1 x| := by
          refine integral_mono ?_ hint_diff fun x => ?_
          · refine hint_diff.mono' ?_ (Eventually.of_forall fun x => ?_)
            · exact ((measurable_const.indicator hE.compl).comp
                (measurable_id.sub_const t)).indicator hE |>.aestronglyMeasurable
            · rw [Real.norm_eq_abs]
              by_cases hx : x ∈ E <;> by_cases hxt : x - t ∈ E <;> simp [hx, hxt]
          · by_cases hx : x ∈ E <;> by_cases hxt : x - t ∈ E <;> simp [hx, hxt]
  have hφ_zero : Tendsto φ (nhds 0) (nhds 0) :=
    squeeze_zero hφ_nonneg hφ_le_diff (tendsto_integral_indicator_sub hE hE_fin)
  have hswap : ∀ n, ∫ x in E, ∫ y in Eᶜ, K n (x - y) = ∫ t, K n t * φ t := by
    intro n
    have h1 : ∀ x, ∫ y in Eᶜ, K n (x - y) = ∫ t, K n t * Eᶜ.indicator (1 : ℝ → ℝ) (x - t) := by
      intro x
      rw [← integral_indicator hE.compl]
      have hsub : (fun y => Eᶜ.indicator (fun y => K n (x - y)) y) =
          (fun y => K n (x - y) * Eᶜ.indicator (1 : ℝ → ℝ) y) := by
        ext y; by_cases hy : y ∈ Eᶜ <;> simp [hy]
      rw [hsub]
      have hchg := integral_sub_left_eq_self (μ := volume)
        (fun t => K n t * Eᶜ.indicator (1 : ℝ → ℝ) (x - t)) x
      simpa [sub_sub_cancel] using hchg
    simp_rw [h1]
    have hprod_int : Integrable (fun p : ℝ × ℝ => K n p.2 * Eᶜ.indicator (1 : ℝ → ℝ) (p.1 - p.2))
        ((volume.restrict E).prod volume) := by
      have hmeas : AEStronglyMeasurable
          (fun p : ℝ × ℝ => K n p.2 * Eᶜ.indicator (1 : ℝ → ℝ) (p.1 - p.2))
          ((volume.restrict E).prod volume) := by
        exact (((hK_meas n).comp measurable_snd).mul
          ((measurable_const.indicator hE.compl).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
      have hdom : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * K n p.2)
          ((volume.restrict E).prod volume) := by
        have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict E) :=
          integrableOn_const hE_fin.ne
        exact hconst.mul_prod (hK_int n)
      refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg n p.2), one_mul]
      by_cases hp : p.1 - p.2 ∈ Eᶜ <;> simp [hp, hK_nonneg n p.2]
    rw [MeasureTheory.integral_integral_swap hprod_int]
    congr 1; ext t
    rw [integral_const_mul]
  simp_rw [hswap]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hφ_zero (ε / 2) (by linarith)
  have htail := hK_tail (δ / 2) (by linarith)
  have htail_ev : ∀ᶠ n in atTop,
      volume.real E * ∫ t in {t : ℝ | δ / 2 < |t|}, K n t < ε / 2 := by
    have hmul : Tendsto (fun n => volume.real E * ∫ t in {t : ℝ | δ / 2 < |t|}, K n t)
        atTop (nhds 0) := by
      simpa using htail.const_mul (volume.real E)
    exact (Metric.tendsto_nhds.mp hmul (ε / 2) (by linarith)).mono fun n hn => by
      rw [Real.dist_eq, sub_zero] at hn
      exact lt_of_le_of_lt (le_abs_self _) hn
  filter_upwards [htail_ev] with n hn
  have hnonneg : 0 ≤ ∫ t, K n t * φ t :=
    integral_nonneg fun t => mul_nonneg (hK_nonneg n t) (hφ_nonneg t)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hKφ_int : Integrable (fun t => K n t * φ t) := by
    have hsm : StronglyMeasurable φ :=
      ((measurable_const.indicator hE.compl).comp
        (measurable_snd.sub measurable_fst)).stronglyMeasurable.integral_prod_right'
    refine ((hK_int n).mul_const (volume.real E)).mono'
      ((hK_meas n).stronglyMeasurable.mul hsm).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nonneg n t) (hφ_nonneg t))]
    exact mul_le_mul_of_nonneg_left (hφ_le_vol t) (hK_nonneg n t)
  set S_tail : Set ℝ := {t : ℝ | δ / 2 < |t|}
  have hS_meas : MeasurableSet S_tail := measurableSet_lt measurable_const measurable_abs
  rw [← integral_add_compl hS_meas hKφ_int]
  have hpart_tail : ∫ t in S_tail, K n t * φ t ≤ volume.real E * ∫ t in S_tail, K n t := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hKφ_int.integrableOn ((hK_int n).integrableOn.const_mul _) hS_meas
      fun t _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hφ_le_vol t) (hK_nonneg n t)
  have hpart_core : ∫ t in S_tailᶜ, K n t * φ t ≤ ε / 2 := by
    calc ∫ t in S_tailᶜ, K n t * φ t
        ≤ ∫ t in S_tailᶜ, K n t * (ε / 2) := by
          refine setIntegral_mono_on hKφ_int.integrableOn ((hK_int n).integrableOn.mul_const _)
            hS_meas.compl fun t ht => ?_
          have ht' : |t| ≤ δ / 2 := by
            simpa [S_tail, not_lt] using ht
          have hlt : |t| < δ := by linarith
          have hφt := hδ (by simpa [Real.dist_eq] using hlt)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ_nonneg t)] at hφt
          exact mul_le_mul_of_nonneg_left hφt.le (hK_nonneg n t)
      _ = (ε / 2) * ∫ t in S_tailᶜ, K n t := by rw [integral_mul_const, mul_comm]
      _ ≤ (ε / 2) * ∫ t, K n t :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral (hK_int n) (Eventually.of_forall (hK_nonneg n)))
            (by linarith)
      _ = ε / 2 := by rw [hK_one n, mul_one]
  linarith

/- Part 3: Cauchy Transforms and Chebyshev Cancellation (Lemma 1) -/

/-- Derivative of the node polynomial at the `k`-th node: $P'(x_k) = \prod_{i \neq k}(x_k - x_i)$. -/
noncomputable def nodalDeriv (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ (Finset.range n).erase k, (x k - x i)

/-- Normalization constant $S = \sum_{k < n} |P'(x_k)|^{-1}$. -/
noncomputable def weightSum (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, |nodalDeriv n x k|⁻¹

/-- Probability weights $\nu_k = (S |P'(x_k)|)^{-1}$. -/
noncomputable def nu (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (weightSum n x * |nodalDeriv n x k|)⁻¹

/-- Sign $\sigma_k = \operatorname{sgn}(P'(x_k)) \in \{-1, 1\}$. -/
noncomputable def sigma (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  if 0 ≤ nodalDeriv n x k then 1 else -1

/-- Cauchy transform $m(z) = \sum_{k < n} \nu_k / (z - x_k)$. -/
noncomputable def cauchyM (n : ℕ) (x : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, (nu n x k : ℂ) / (z - (x k : ℂ))

/-- Signed Cauchy transform $g(z) = \sum_{k < n} \sigma_k \nu_k / (z - x_k)$. -/
noncomputable def cauchyG (n : ℕ) (x : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, ((sigma n x k * nu n x k : ℝ) : ℂ) / (z - (x k : ℂ))

/-- Real-valued $g(t) = \sum_{k < n} \sigma_k \nu_k / (t - x_k)$. -/
noncomputable def gReal (n : ℕ) (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (sigma n x k * nu n x k) / (t - x k)

/-- Real-valued $m(t) = \sum_{k < n} \nu_k / (t - x_k)$. -/
noncomputable def mReal (n : ℕ) (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, nu n x k / (t - x k)

/-- Potential $H(t) = \sum_{k < n} \nu_k / |t - x_k|$. -/
noncomputable def Hfunc (n : ℕ) (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, nu n x k / |t - x k|

/-- Smoothed density $\gamma_s(t) = -\Im m(t + i s) = \sum_{k < n} \frac{\nu_k s}{(t - x_k)^2 + s^2}$. -/
noncomputable def gammaS (n : ℕ) (x : ℕ → ℝ) (s t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, nu n x k * s / ((t - x k) ^ 2 + s ^ 2)

lemma nodalDeriv_ne_zero {n : ℕ} {x : ℕ → ℝ} (hx : InjOn x (Iio n)) {k : ℕ} (hk : k < n) :
    nodalDeriv n x k ≠ 0 := by
  unfold nodalDeriv
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  rw [Finset.mem_erase, Finset.mem_range] at hi
  exact sub_ne_zero.mpr fun h => hi.1 (hx (mem_Iio.mpr hk) (mem_Iio.mpr hi.2) h).symm

lemma weightSum_pos {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : InjOn x (Iio n)) :
    0 < weightSum n x := by
  unfold weightSum
  refine Finset.sum_pos (fun k hk => ?_) (Finset.nonempty_range_iff.mpr hn.ne')
  rw [Finset.mem_range] at hk
  exact inv_pos.mpr (abs_pos.mpr (nodalDeriv_ne_zero hx hk))

lemma nu_pos {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : InjOn x (Iio n)) {k : ℕ} (hk : k < n) :
    0 < nu n x k := by
  unfold nu
  exact inv_pos.mpr (mul_pos (weightSum_pos hn hx) (abs_pos.mpr (nodalDeriv_ne_zero hx hk)))

lemma nu_nonneg {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : InjOn x (Iio n)) {k : ℕ} (hk : k < n) :
    0 ≤ nu n x k := (nu_pos hn hx hk).le

lemma sum_nu_eq_one {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : InjOn x (Iio n)) :
    ∑ k ∈ Finset.range n, nu n x k = 1 := by
  unfold nu
  have hS : weightSum n x ≠ 0 := (weightSum_pos hn hx).ne'
  simp_rw [mul_inv, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hS

lemma sigma_mul_nu {n : ℕ} {x : ℕ → ℝ} {k : ℕ} :
    sigma n x k * nu n x k = (weightSum n x * nodalDeriv n x k)⁻¹ := by
  unfold sigma nu
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · push Not at h
    rw [abs_of_neg h, mul_neg, inv_neg, neg_one_mul, neg_neg]

lemma abs_sigma (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : |sigma n x k| = 1 := by
  unfold sigma; split_ifs <;> norm_num

lemma sigma_eq_one_or_neg_one (n : ℕ) (x : ℕ → ℝ) (k : ℕ) :
    sigma n x k = 1 ∨ sigma n x k = -1 := by
  unfold sigma; split_ifs <;> simp

lemma gammaS_eq_neg_im_cauchyM (n : ℕ) (x : ℕ → ℝ) (s t : ℝ) :
    gammaS n x s t = -(cauchyM n x (t + s * Complex.I)).im := by
  unfold gammaS cauchyM
  rw [Complex.im_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsub : ((t : ℂ) + (s : ℂ) * Complex.I - (x k : ℂ)) =
      ((t - x k : ℝ) : ℂ) + (s : ℂ) * Complex.I := by push_cast; ring
  rw [hsub, Complex.div_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add, zero_mul]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add]
  ring

lemma gammaS_eq_pi_sum_poisson (n : ℕ) (x : ℕ → ℝ) (s t : ℝ) :
    gammaS n x s t = Real.pi * ∑ k ∈ Finset.range n, nu n x k * poissonKernel s (t - x k) := by
  unfold gammaS poissonKernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

lemma gammaS_pos {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : InjOn x (Iio n))
    {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 < gammaS n x s t := by
  unfold gammaS
  refine Finset.sum_pos (fun k hk => ?_) (Finset.nonempty_range_iff.mpr hn.ne')
  rw [Finset.mem_range] at hk
  have hnu := nu_pos hn hx hk
  positivity

lemma gammaS_continuous {n : ℕ} (x : ℕ → ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (gammaS n x s) := by
  unfold gammaS
  refine continuous_finsetSum _ fun k _ => ?_
  apply Continuous.div continuous_const
  · fun_prop
  · intro t; positivity

lemma gammaS_lower_bound {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ}
    (hx_mem : ∀ k < n, x k ∈ Icc (-1 : ℝ) 1) (hx_inj : InjOn x (Iio n))
    {h : ℝ} (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    h / (4 + h ^ 2) ≤ gammaS n x h t := by
  unfold gammaS
  calc h / (4 + h ^ 2)
      = (∑ k ∈ Finset.range n, nu n x k) * (h / (4 + h ^ 2)) := by
          rw [sum_nu_eq_one hn hx_inj, one_mul]
    _ = ∑ k ∈ Finset.range n, nu n x k * h / (4 + h ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k ∈ Finset.range n, nu n x k * h / ((t - x k) ^ 2 + h ^ 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hnu := nu_nonneg hn hx_inj hk
          have hxk := hx_mem k hk
          have hdiff : (t - x k) ^ 2 ≤ 4 := by
            have h1 : -2 ≤ t - x k := by linarith [ht.1, hxk.2]
            have h2 : t - x k ≤ 2 := by linarith [ht.2, hxk.1]
            nlinarith
          gcongr

lemma gammaS_semigroup {n : ℕ} (x : ℕ → ℝ) {h s : ℝ} (hh : 0 < h) (hhs : h < s) (t : ℝ) :
    gammaS n x s t = ∫ y, poissonKernel (s - h) (t - y) * gammaS n x h y := by
  have hsh : 0 < s - h := sub_pos.mpr hhs
  have h1 : ∀ y, poissonKernel (s - h) (t - y) * gammaS n x h y =
      ∑ k ∈ Finset.range n, (Real.pi * nu n x k) *
        (poissonKernel (s - h) (t - y) * poissonKernel h (y - x k)) := by
    intro y
    rw [gammaS_eq_pi_sum_poisson, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h1]
  rw [integral_finsetSum]
  · rw [gammaS_eq_pi_sum_poisson, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    have hshift : ∫ y, poissonKernel (s - h) (t - y) * poissonKernel h (y - x k) =
        ∫ u, poissonKernel (s - h) ((t - x k) - u) * poissonKernel h u := by
      have := integral_sub_right_eq_self (μ := volume)
        (fun y => poissonKernel (s - h) ((t - x k) - y) * poissonKernel h y) (x k)
      have heq : ∀ y, (t - x k) - (y - x k) = t - y := fun y => by ring
      simpa [heq] using this
    rw [hshift, poissonKernel_conv hsh hh (t - x k), sub_add_cancel]
    ring
  · intro k _
    have hcont : Continuous (fun y => poissonKernel (s - h) (t - y) * poissonKernel h (y - x k)) :=
      ((poissonKernel_continuous hsh).comp (continuous_const.sub continuous_id)).mul
        ((poissonKernel_continuous hh).comp (continuous_id.sub continuous_const))
    have hint : Integrable (fun y => poissonKernel (s - h) (t - y) * poissonKernel h (y - x k)) := by
      refine (((poissonKernel_integrable hh).comp_sub_right (x k)).const_mul
        (1 / (Real.pi * (s - h)))).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (poissonKernel_nonneg hsh _)
        (poissonKernel_nonneg hh _))]
      exact mul_le_mul_of_nonneg_right (poissonKernel_le hsh _) (poissonKernel_nonneg hh _)
    exact hint.const_mul _

lemma sum_sigma_nu_eq_zero {n : ℕ} (hn : 2 ≤ n) {x : ℕ → ℝ} (hx : InjOn x (Iio n)) :
    ∑ k ∈ Finset.range n, sigma n x k * nu n x k = 0 := by
  have hx' : InjOn x (Finset.range n : Set ℕ) := by
    simpa [Finset.coe_range] using hx
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have h1 : Lagrange.interpolate (Finset.range n) x 1 = 1 :=
    Lagrange.interpolate_one hx' hne
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff (n - 1)) h1
  have hrhs : (1 : Polynomial ℝ).coeff (n - 1) = 0 := by
    rw [Polynomial.coeff_one]
    have : n - 1 ≠ 0 := by omega
    simp [this]
  rw [hrhs, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  have hbasis_coeff : ∀ k ∈ Finset.range n,
      (Polynomial.C ((1 : ℕ → ℝ) k) * Lagrange.basis (Finset.range n) x k).coeff (n - 1) =
        (nodalDeriv n x k)⁻¹ := by
    intro k hk
    rw [Pi.one_apply, map_one, one_mul, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hk]
    rw [← Lagrange.nodal_erase_eq_nodal_div hk, Polynomial.coeff_C_mul]
    have hmonic : (Lagrange.nodal ((Finset.range n).erase k) x).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
    have hdeg : (Lagrange.nodal ((Finset.range n).erase k) x).natDegree = n - 1 := by
      rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem hk, Finset.card_range]
    have hlc : (Lagrange.nodal ((Finset.range n).erase k) x).coeff (n - 1) = 1 := by
      rw [← hdeg]; exact hmonic.leadingCoeff
    rw [hlc, mul_one]
    simp [Lagrange.nodalWeight, nodalDeriv]
  have hsum_inv : ∑ k ∈ Finset.range n, (nodalDeriv n x k)⁻¹ = 0 := by
    rw [← Finset.sum_congr rfl hbasis_coeff]
    exact hcoeff
  simp_rw [sigma_mul_nu, mul_inv, ← Finset.mul_sum, hsum_inv, mul_zero]

lemma gReal_eq_inv_prod {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : InjOn x (Iio n))
    {t : ℝ} (ht : ∀ k < n, t ≠ x k) :
    gReal n x t = (weightSum n x * ∏ k ∈ Finset.range n, (t - x k))⁻¹ := by
  have hx' : InjOn x (Finset.range n : Set ℕ) := by simpa [Finset.coe_range] using hx
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
  have ht' : ∀ k ∈ Finset.range n, t ≠ x k := fun k hk => ht k (Finset.mem_range.mp hk)
  have h := Lagrange.eval_interpolate_not_at_node (s := Finset.range n) (v := x) (1 : ℕ → ℝ) ht'
  rw [Lagrange.interpolate_one hx' hne, Polynomial.eval_one, Lagrange.eval_nodal] at h
  have hprod_ne : (∏ k ∈ Finset.range n, (t - x k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr (ht' k hk)
  have hsum : ∑ k ∈ Finset.range n, (nodalDeriv n x k)⁻¹ * (t - x k)⁻¹ =
      (∏ k ∈ Finset.range n, (t - x k))⁻¹ := by
    have h' : (∏ k ∈ Finset.range n, (t - x k)) *
        ∑ k ∈ Finset.range n, (nodalDeriv n x k)⁻¹ * (t - x k)⁻¹ = 1 := by
      simpa [Pi.one_apply, Lagrange.nodalWeight, nodalDeriv] using h.symm
    exact eq_inv_of_mul_eq_one_right h'
  unfold gReal
  simp_rw [sigma_mul_nu, mul_inv, div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, hsum]

lemma lebesgueFunction_mul_abs_gReal {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : InjOn x (Iio n))
    {t : ℝ} (ht : ∀ k < n, t ≠ x k) :
    Erdos1132.lebesgueFunction n x t * |gReal n x t| = Hfunc n x t := by
  rw [gReal_eq_inv_prod hn hx ht]
  unfold Erdos1132.lebesgueFunction Erdos1132.lagrangeBasis Hfunc nu
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hS : 0 < weightSum n x := weightSum_pos hn hx
  have htk : t - x k ≠ 0 := sub_ne_zero.mpr (ht k (Finset.mem_range.mp hk))
  have hprod : ∏ i ∈ Finset.range n, (t - x i) =
      (t - x k) * ∏ i ∈ (Finset.range n).erase k, (t - x i) :=
    (Finset.mul_prod_erase (Finset.range n) (fun i => t - x i) hk).symm
  have hnd : ∏ i ∈ (Finset.range n).erase k, (x k - x i) = nodalDeriv n x k := rfl
  have hprod_erase_ne : (∏ i ∈ (Finset.range n).erase k, (t - x i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi =>
      sub_ne_zero.mpr (ht i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)))
  rw [hnd, hprod, abs_inv, abs_mul, abs_mul, abs_of_pos hS, abs_div]
  have ha1 : |t - x k| ≠ 0 := abs_ne_zero.mpr htk
  have ha2 : |∏ i ∈ (Finset.range n).erase k, (t - x i)| ≠ 0 := abs_ne_zero.mpr hprod_erase_ne
  have ha3 : |nodalDeriv n x k| ≠ 0 := abs_ne_zero.mpr (nodalDeriv_ne_zero hx (Finset.mem_range.mp hk))
  field_simp [hS.ne', ha1, ha2, ha3]

lemma poly_mul_cauchyG {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : InjOn x (Iio n))
    (p : Polynomial ℂ) (hp : p.degree < n) {z : ℂ} (hz : ∀ k < n, z ≠ (x k : ℂ)) :
    p.eval z * cauchyG n x z =
      ∑ k ∈ Finset.range n,
        ((sigma n x k * nu n x k : ℝ) : ℂ) * p.eval (x k : ℂ) / (z - (x k : ℂ)) := by
  let v : ℕ → ℂ := fun k => (x k : ℂ)
  have hv : InjOn v (Finset.range n : Set ℕ) := by
    intro a ha b hb hab
    exact hx (mem_Iio.mpr (Finset.mem_range.mp ha)) (mem_Iio.mpr (Finset.mem_range.mp hb))
      (Complex.ofReal_injective hab)
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
  have hz' : ∀ k ∈ Finset.range n, z ≠ v k := fun k hk => hz k (Finset.mem_range.mp hk)
  have hp_deg : p.degree < (Finset.range n).card := by simpa using hp
  have hp_eq : p = Lagrange.interpolate (Finset.range n) v (fun k => p.eval (v k)) :=
    Lagrange.eq_interpolate hv hp_deg
  have h1 := Lagrange.eval_interpolate_not_at_node (s := Finset.range n) (v := v) (1 : ℕ → ℂ) hz'
  rw [Lagrange.interpolate_one hv hne, Polynomial.eval_one] at h1
  have h2 := Lagrange.eval_interpolate_not_at_node (s := Finset.range n) (v := v)
    (fun k => p.eval (v k)) hz'
  rw [← hp_eq] at h2
  have hnw : ∀ k ∈ Finset.range n,
      Lagrange.nodalWeight (Finset.range n) v k = ((nodalDeriv n x k : ℝ) : ℂ)⁻¹ := by
    intro k _
    simp [Lagrange.nodalWeight, nodalDeriv, v]
  have hG_eq : cauchyG n x z = ((weightSum n x : ℝ) : ℂ)⁻¹ *
      (∑ k ∈ Finset.range n, Lagrange.nodalWeight (Finset.range n) v k * (z - v k)⁻¹) := by
    unfold cauchyG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hnw k hk, sigma_mul_nu]
    push_cast [div_eq_mul_inv]
    ring
  have hnodal_ne : Polynomial.eval z (Lagrange.nodal (Finset.range n) v) ≠ 0 := by
    rw [Lagrange.eval_nodal]
    exact Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr (hz' k hk)
  have hsum1 : ∑ k ∈ Finset.range n, Lagrange.nodalWeight (Finset.range n) v k * (z - v k)⁻¹ =
      (Polynomial.eval z (Lagrange.nodal (Finset.range n) v))⁻¹ := by
    have h1' : Polynomial.eval z (Lagrange.nodal (Finset.range n) v) *
        ∑ k ∈ Finset.range n, Lagrange.nodalWeight (Finset.range n) v k * (z - v k)⁻¹ = 1 := by
      simpa [Pi.one_apply] using h1.symm
    exact eq_inv_of_mul_eq_one_right h1'
  rw [hG_eq, hsum1, h2]
  have hcancel : Polynomial.eval z (Lagrange.nodal (Finset.range n) v) *
      (∑ k ∈ Finset.range n, Lagrange.nodalWeight (Finset.range n) v k * (z - v k)⁻¹ *
        p.eval (v k)) *
      (((weightSum n x : ℝ) : ℂ)⁻¹ *
        (Polynomial.eval z (Lagrange.nodal (Finset.range n) v))⁻¹) =
      ((weightSum n x : ℝ) : ℂ)⁻¹ *
        (∑ k ∈ Finset.range n, Lagrange.nodalWeight (Finset.range n) v k * (z - v k)⁻¹ *
          p.eval (v k)) := by
    field_simp [hnodal_ne]
  rw [hcancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hnw k hk, sigma_mul_nu]
  push_cast [div_eq_mul_inv]
  ring

lemma sinh_half_le {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) : Real.sinh (h / 2) ≤ h := by
  rw [Real.sinh_eq]
  have hbound := Real.exp_bound (x := h / 2) (n := 2) (by rw [abs_of_pos (by linarith)]; linarith)
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, div_one, pow_one, zero_add] at hbound
  have hexp_up : Real.exp (h / 2) ≤ 1 + h / 2 + (h / 2) ^ 2 * 2 := by
    have h1 := le_of_abs_le hbound
    have h2 : |h / 2| = h / 2 := abs_of_pos (by linarith)
    rw [h2] at h1
    norm_num at h1
    nlinarith
  have hexp_lo : 1 - h / 2 ≤ Real.exp (-(h / 2)) := by
    have := Real.add_one_le_exp (-(h / 2))
    linarith
  nlinarith

lemma exists_cos_eq_add_mul_I (x : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    ∃ u v : ℝ, Complex.cos ((u : ℂ) + (v : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I ∧
      h / 2 ≤ |v| := by
  set d := x ^ 2 + h ^ 2 - 1
  set r := Real.sqrt (d ^ 2 + 4 * h ^ 2)
  set a := (d + r) / 2
  have hdisc : d ^ 2 + 4 * h ^ 2 = (1 + h ^ 2 - x ^ 2) ^ 2 + 4 * x ^ 2 * h ^ 2 := by
    simp only [d]; ring
  have hr_ge : |1 + h ^ 2 - x ^ 2| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [hdisc]
    nlinarith [sq_nonneg (x * h)]
  have ha_ge : h ^ 2 ≤ a := by
    have h1 : 1 + h ^ 2 - x ^ 2 ≤ r := le_trans (le_abs_self _) hr_ge
    simp only [a, d]
    linarith
  have ha_pos : 0 < a := lt_of_lt_of_le (sq_pos_of_pos hh0) ha_ge
  have ha_quad : a * (a + 1) = a * (x ^ 2 + h ^ 2) + h ^ 2 := by
    have hr_sq : r ^ 2 = d ^ 2 + 4 * h ^ 2 := Real.sq_sqrt (by positivity)
    have : 4 * (a * (a + 1) - (a * (x ^ 2 + h ^ 2) + h ^ 2)) = r ^ 2 - (d ^ 2 + 4 * h ^ 2) := by
      simp only [a, d]; ring
    linarith
  set v := -Real.arsinh (Real.sqrt a)
  have hsinh_v : Real.sinh v = -Real.sqrt a := by
    simp [v, Real.sinh_neg, Real.sinh_arsinh]
  have hcosh_v : Real.cosh v = Real.sqrt (a + 1) := by
    have hsq : (Real.cosh v) ^ 2 = a + 1 := by
      have := Real.cosh_sq v
      rw [hsinh_v, neg_sq, Real.sq_sqrt ha_pos.le] at this
      linarith
    have hcpos : 0 ≤ Real.cosh v := (Real.cosh_pos v).le
    rw [← Real.sqrt_sq hcpos, hsq]
  have hunit : (x / Real.cosh v) ^ 2 + (h / (-Real.sinh v)) ^ 2 = 1 := by
    have hcv0 : Real.cosh v ≠ 0 := (Real.cosh_pos v).ne'
    have hsv0 : -Real.sinh v ≠ 0 := by rw [hsinh_v, neg_neg]; exact (Real.sqrt_pos.mpr ha_pos).ne'
    have hcv2 : (Real.cosh v) ^ 2 = a + 1 := by rw [hcosh_v, Real.sq_sqrt (by linarith)]
    have hsv2 : (-Real.sinh v) ^ 2 = a := by rw [hsinh_v, neg_neg, Real.sq_sqrt ha_pos.le]
    rw [div_pow, div_pow, hcv2, hsv2]
    have ha1 : a + 1 ≠ 0 := by linarith
    field_simp [ha_pos.ne', ha1]
    linarith
  let w : ℂ := ⟨x / Real.cosh v, h / (-Real.sinh v)⟩
  have hw_norm : ‖w‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [w]
    have : x / Real.cosh v * (x / Real.cosh v) + h / -Real.sinh v * (h / -Real.sinh v) = 1 := by
      linarith [sq (x / Real.cosh v), sq (h / -Real.sinh v)]
    rw [this, Real.sqrt_one]
  set u := Complex.arg w
  have hcos_u : Real.cos u = x / Real.cosh v := by
    have := Complex.cos_arg (show w ≠ 0 by intro h0; simp [h0] at hw_norm)
    simpa [u, hw_norm, w] using this
  have hsin_u : Real.sin u = h / (-Real.sinh v) := by
    have := Complex.sin_arg w
    simpa [u, hw_norm, w] using this
  refine ⟨u, v, ?_, ?_⟩
  · rw [Complex.cos_add]
    have hcos_vI : Complex.cos ((v : ℂ) * Complex.I) = (Real.cosh v : ℂ) := by
      rw [Complex.cos_mul_I, Complex.ofReal_cosh]
    have hsin_vI : Complex.sin ((v : ℂ) * Complex.I) = (Real.sinh v : ℂ) * Complex.I := by
      rw [Complex.sin_mul_I, Complex.ofReal_sinh]
    rw [hcos_vI, hsin_vI, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_u, hsin_u]
    have hcv0 : Real.cosh v ≠ 0 := (Real.cosh_pos v).ne'
    have hsv0 : Real.sinh v ≠ 0 := by rw [hsinh_v]; exact neg_ne_zero.mpr (Real.sqrt_pos.mpr ha_pos).ne'
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_re, mul_zero, sub_zero]
      field_simp [hcv0]
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
      field_simp [hsv0]
      ring
  · have harsinh_pos : 0 ≤ Real.arsinh (Real.sqrt a) :=
      Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg a)
    have habs_v : |v| = Real.arsinh (Real.sqrt a) := by
      rw [abs_neg, abs_of_nonneg harsinh_pos]
    rw [habs_v]
    have hsinh_le : Real.sinh (h / 2) ≤ Real.sinh (Real.arsinh (Real.sqrt a)) := by
      rw [Real.sinh_arsinh]
      exact le_trans (sinh_half_le hh0 hh1) (Real.le_sqrt_of_sq_le ha_ge)
    exact Real.sinh_strictMono.le_iff_le.mp hsinh_le

/-- Lemma 1 (Chebyshev cancellation): for $n \ge 2$, $0 < h \le 1$, and $t \in [-1, 1]$,
$|g(t + i h)| / \gamma_h(t) \le \frac{4 + h^2}{h^2 \sinh((n - 1) h / 2)}$. -/
lemma lem_cancellation {n : ℕ} (hn : 2 ≤ n) {x : ℕ → ℝ}
    (hx_mem : ∀ k < n, x k ∈ Icc (-1 : ℝ) 1) (hx_inj : InjOn x (Iio n))
    {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖cauchyG n x ((t : ℂ) + (h : ℂ) * Complex.I)‖ / gammaS n x h t ≤
      (4 + h ^ 2) / (h ^ 2 * Real.sinh ((n - 1 : ℝ) * h / 2)) := by
  set z : ℂ := (t : ℂ) + (h : ℂ) * Complex.I
  set p : Polynomial ℂ := Polynomial.Chebyshev.T ℂ ((n - 1 : ℕ) : ℤ)
  have hp_deg : p.degree < n := by
    rw [Polynomial.Chebyshev.degree_T]
    simp only [Int.natAbs_natCast]
    exact_mod_cast (show n - 1 < n by omega)
  have hz_ne : ∀ k < n, z ≠ (x k : ℂ) := by
    intro k _ hEq
    have him := congrArg Complex.im hEq
    simp [z] at him
    linarith
  have hid := poly_mul_cauchyG (by omega) hx_inj p hp_deg hz_ne
  have hpg_bound : ‖p.eval z * cauchyG n x z‖ ≤ 1 / h := by
    rw [hid]
    calc ‖∑ k ∈ Finset.range n,
            ((sigma n x k * nu n x k : ℝ) : ℂ) * p.eval (x k : ℂ) / (z - (x k : ℂ))‖
        ≤ ∑ k ∈ Finset.range n,
            ‖((sigma n x k * nu n x k : ℝ) : ℂ) * p.eval (x k : ℂ) / (z - (x k : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, nu n x k / h := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sigma,
            one_mul, abs_of_nonneg (nu_nonneg (by omega) hx_inj hk)]
          have hT_le : ‖p.eval (x k : ℂ)‖ ≤ 1 := by
            have hxk := hx_mem k hk
            have hcos : (x k : ℂ) = Complex.cos (Real.arccos (x k) : ℂ) := by
              rw [← Complex.ofReal_cos, Real.cos_arccos hxk.1 hxk.2]
            rw [hcos]
            dsimp only [p]
            rw [Polynomial.Chebyshev.T_complex_cos]
            have hcast : Complex.cos ((((n - 1 : ℕ) : ℤ) : ℂ) * (Real.arccos (x k) : ℂ)) =
                (Real.cos (((n - 1 : ℕ) : ℝ) * Real.arccos (x k)) : ℂ) := by
              rw [Complex.ofReal_cos]; congr 1; push_cast; ring
            rw [hcast, Complex.norm_real, Real.norm_eq_abs]
            exact Real.abs_cos_le_one _
          have hden_ge : h ≤ ‖z - (x k : ℂ)‖ := by
            have him : (z - (x k : ℂ)).im = h := by simp [z]
            calc h = |(z - (x k : ℂ)).im| := by rw [him, abs_of_pos hh0]
              _ ≤ ‖z - (x k : ℂ)‖ := Complex.abs_im_le_norm _
          have hnum : nu n x k * ‖p.eval (x k : ℂ)‖ ≤ nu n x k :=
            mul_le_of_le_one_right (nu_nonneg (by omega) hx_inj hk) hT_le
          exact div_le_div₀ (nu_nonneg (by omega) hx_inj hk) hnum hh0 hden_ge
      _ = 1 / h := by
          rw [← Finset.sum_div, sum_nu_eq_one (by omega) hx_inj]
  obtain ⟨u, v, hcos_eq, hv_ge⟩ := exists_cos_eq_add_mul_I t hh0 hh1
  have hp_lower : Real.sinh ((n - 1 : ℝ) * h / 2) ≤ ‖p.eval z‖ := by
    have hpeval : p.eval z = Complex.cos ((((n - 1 : ℕ) : ℝ) * u : ℝ) +
        ((((n - 1 : ℕ) : ℝ) * v : ℝ) : ℂ) * Complex.I) := by
      simp only [z, ← hcos_eq, p, Polynomial.Chebyshev.T_complex_cos]
      congr 1
      push_cast
      ring
    rw [hpeval]
    have hnorm_sq : Real.sinh (((n - 1 : ℕ) : ℝ) * v) ^ 2 ≤
        ‖Complex.cos ((((n - 1 : ℕ) : ℝ) * u : ℝ) +
          ((((n - 1 : ℕ) : ℝ) * v : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      set A : ℝ := ((n - 1 : ℕ) : ℝ) * u
      set B : ℝ := ((n - 1 : ℕ) : ℝ) * v
      rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add]
      have hsc : Real.cos A ^ 2 + Real.sin A ^ 2 = 1 := Real.cos_sq_add_sin_sq A
      have hch : Real.cosh B ^ 2 = 1 + Real.sinh B ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq B]
      nlinarith [sq_nonneg (Real.cos A)]
    have habs_le : |Real.sinh (((n - 1 : ℕ) : ℝ) * v)| ≤
        ‖Complex.cos ((((n - 1 : ℕ) : ℝ) * u : ℝ) +
          ((((n - 1 : ℕ) : ℝ) * v : ℝ) : ℂ) * Complex.I)‖ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hnorm_sq
    have hsinh_abs : |Real.sinh (((n - 1 : ℕ) : ℝ) * v)| =
        Real.sinh (((n - 1 : ℕ) : ℝ) * |v|) := by
      by_cases hv0 : 0 ≤ v
      · rw [abs_of_nonneg hv0, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
      · push Not at hv0
        have hle0 : ((n - 1 : ℕ) : ℝ) * v ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hv0.le
        rw [abs_of_neg hv0, mul_neg, Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hle0)]
    rw [hsinh_abs] at habs_le
    have hnm1 : (n - 1 : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have harg_le : (n - 1 : ℝ) * h / 2 ≤ ((n - 1 : ℕ) : ℝ) * |v| := by
      rw [hnm1]
      have hpos : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact le_trans (Real.sinh_strictMono.monotone harg_le) habs_le
  have hsinh_pos : 0 < Real.sinh ((n - 1 : ℝ) * h / 2) := by
    rw [Real.sinh_pos_iff]
    have : (1 : ℝ) ≤ (n - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    positivity
  have hg_bound : ‖cauchyG n x z‖ ≤ 1 / (h * Real.sinh ((n - 1 : ℝ) * h / 2)) := by
    rw [norm_mul] at hpg_bound
    have h1 : Real.sinh ((n - 1 : ℝ) * h / 2) * ‖cauchyG n x z‖ ≤ 1 / h :=
      le_trans (mul_le_mul_of_nonneg_right hp_lower (norm_nonneg _)) hpg_bound
    rw [le_div_iff₀ (mul_pos hh0 hsinh_pos)]
    have := (le_div_iff₀ hh0).mp h1
    linarith
  have hgam_lo : h / (4 + h ^ 2) ≤ gammaS n x h t :=
    gammaS_lower_bound (by omega) hx_mem hx_inj hh0 ht
  have hgam_pos : 0 < gammaS n x h t := gammaS_pos (by omega) hx_inj hh0 t
  calc ‖cauchyG n x z‖ / gammaS n x h t
      ≤ (1 / (h * Real.sinh ((n - 1 : ℝ) * h / 2))) / (h / (4 + h ^ 2)) :=
        div_le_div₀ (by positivity) hg_bound (by positivity) hgam_lo
    _ = (4 + h ^ 2) / (h ^ 2 * Real.sinh ((n - 1 : ℝ) * h / 2)) := by
        have h1 : h ≠ 0 := hh0.ne'
        have h2 : Real.sinh ((n - 1 : ℝ) * h / 2) ≠ 0 := hsinh_pos.ne'
        have h3 : 4 + h ^ 2 ≠ 0 := by positivity
        field_simp [h1, h2, h3]

/- Part 4: Boundary Harmonic Measure Lower Bound (Lemma 2) -/

/-- Cauchy transform of a finite positive measure supported at `y : Fin m → ℝ` with weights `w`. -/
noncomputable def cauchyFin {m : ℕ} (y w : Fin m → ℝ) (z : ℂ) : ℂ :=
  ∑ j : Fin m, (w j : ℂ) / (z - (y j : ℂ))

/-- Real-line restriction of `cauchyFin`. -/
noncomputable def cauchyFinReal {m : ℕ} (y w : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin m, w j / (t - y j)

lemma cauchyFin_im {m : ℕ} (y w : Fin m → ℝ) (x h : ℝ) :
    (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im =
      -∑ j : Fin m, w j * h / ((x - y j) ^ 2 + h ^ 2) := by
  unfold cauchyFin
  rw [Complex.im_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : ((x : ℂ) + (h : ℂ) * Complex.I - (y j : ℂ)) =
      ((x - y j : ℝ) : ℂ) + (h : ℂ) * Complex.I := by push_cast; ring
  rw [hsub, Complex.div_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add, zero_mul]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add]
  ring

lemma neg_im_cauchyFin_pos {m : ℕ} (hm : 0 < m) {y w : Fin m → ℝ}
    (hw_pos : ∀ j, 0 < w j) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    0 < -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im := by
  rw [cauchyFin_im, neg_neg]
  refine Finset.sum_pos (fun j _ => ?_) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
  have hj := hw_pos j
  positivity

lemma exp_angle_sub_real (x r : ℝ) {h : ℝ} (hh : 0 < h) :
    Complex.exp (((Real.pi / 2 + Real.arctan ((r - x) / h) : ℝ) : ℂ) * Complex.I) =
      (((x : ℂ) + (h : ℂ) * Complex.I) - (r : ℂ)) /
        (‖((x : ℂ) + (h : ℂ) * Complex.I) - (r : ℂ)‖ : ℂ) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [zero_mul, one_mul, zero_sub, add_zero, Real.sin_arctan, Real.cos_arctan]
  set z : ℂ := ((x : ℂ) + (h : ℂ) * Complex.I) - (r : ℂ)
  have hz_re : z.re = x - r := by simp [z]
  have hz_im : z.im = h := by simp [z]
  have hz_norm : ‖z‖ = Real.sqrt ((r - x) ^ 2 + h ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, hz_re, hz_im]
    congr 1; ring
  have hsqrt : Real.sqrt (1 + ((r - x) / h) ^ 2) = ‖z‖ / h := by
    calc Real.sqrt (1 + ((r - x) / h) ^ 2)
        = Real.sqrt (((r - x) ^ 2 + h ^ 2) / h ^ 2) := by
            congr 1; field_simp [hh.ne']; ring
      _ = Real.sqrt ((r - x) ^ 2 + h ^ 2) / Real.sqrt (h ^ 2) :=
            Real.sqrt_div (by positivity) _
      _ = ‖z‖ / h := by rw [hz_norm, Real.sqrt_sq hh.le]
  have hnorm_pos : 0 < ‖z‖ := by rw [hz_norm]; positivity
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.div_ofReal_re, mul_zero, hz_re]
    rw [hsqrt]
    field_simp [hh.ne', hnorm_pos.ne']
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.div_ofReal_im, mul_zero, mul_one, add_zero, zero_add,
      hz_im]
    rw [hsqrt]
    field_simp [hh.ne', hnorm_pos.ne']

lemma exp_angle_real_sub (t : ℝ) {w : ℂ} (hw : w.im < 0) :
    Complex.exp (((Real.pi / 2 - Real.arctan ((t - w.re) / (-w.im)) : ℝ) : ℂ) * Complex.I) =
      ((t : ℂ) - w) / (‖(t : ℂ) - w‖ : ℂ) := by
  set h' : ℝ := -w.im
  have hh : 0 < h' := neg_pos.mpr hw
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]
  set z : ℂ := (t : ℂ) - w
  have hz_re : z.re = t - w.re := by simp [z]
  have hz_im : z.im = h' := by simp [z, h']
  have hz_norm : ‖z‖ = Real.sqrt ((t - w.re) ^ 2 + h' ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, hz_re, hz_im]
    congr 1; ring
  have hsqrt : Real.sqrt (1 + ((t - w.re) / h') ^ 2) = ‖z‖ / h' := by
    calc Real.sqrt (1 + ((t - w.re) / h') ^ 2)
        = Real.sqrt (((t - w.re) ^ 2 + h' ^ 2) / h' ^ 2) := by
            congr 1; field_simp [hh.ne']; ring
      _ = Real.sqrt ((t - w.re) ^ 2 + h' ^ 2) / Real.sqrt (h' ^ 2) :=
            Real.sqrt_div (by positivity) _
      _ = ‖z‖ / h' := by rw [hz_norm, Real.sqrt_sq hh.le]
  have hnorm_pos : 0 < ‖z‖ := by rw [hz_norm]; positivity
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.div_ofReal_re, mul_zero, hz_re]
    rw [hsqrt]
    field_simp [hh.ne', hnorm_pos.ne']
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.div_ofReal_im, mul_zero, mul_one, add_zero, zero_add,
      hz_im]
    rw [hsqrt]
    field_simp [hh.ne', hnorm_pos.ne']

lemma cauchyFin_interval_roots {m : ℕ} (_hm : 0 < m) {y w : Fin m → ℝ}
    (hy : StrictMono y) (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1)
    {c : ℝ} (hc : 0 < c) :
    ∃ α : Fin m → ℝ,
      (∀ j : Fin m, y j < α j) ∧
      (∀ (j : Fin m) (hj : j.val + 1 < m), α j < y ⟨j.val + 1, hj⟩) ∧
      (∀ j : Fin m, cauchyFinReal y w (α j) = c) := by
  let J : Fin m → Set ℝ := fun j =>
    if hj : j.val + 1 < m then Ioo (y j) (y ⟨j.val + 1, hj⟩) else Ioi (y j)
  have hmem_ne : ∀ j : Fin m, ∀ t ∈ J j, ∀ i : Fin m, t ≠ y i := by
    intro j t ht i hEq
    subst hEq
    dsimp only [J] at ht
    split_ifs at ht with hj
    · rcases lt_trichotomy i j with hij | rfl | hji
      · exact (hy hij).not_gt ht.1
      · exact lt_irrefl _ ht.1
      · have hle : (⟨j.val + 1, hj⟩ : Fin m) ≤ i := Fin.le_iff_val_le_val.mpr hji
        exact (hy.monotone hle).not_gt ht.2
    · have hle : i ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
      exact (hy.monotone hle).not_gt ht
  have hcont : ∀ j : Fin m, ContinuousOn (cauchyFinReal y w) (J j) := by
    intro j
    unfold cauchyFinReal
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      fun t ht => sub_ne_zero.mpr (hmem_ne j t ht i)
  have hexists : ∀ j : Fin m, ∃ r ∈ J j, cauchyFinReal y w r = c := by
    intro j
    -- Upper bound gap to right neighbor (if any)
    set M_left : ℝ := ∑ i ∈ Finset.univ.erase j, w i / (|y j - y i| / 2)
    have hM_nonneg : 0 ≤ M_left := Finset.sum_nonneg fun i hi => by
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hne : y j - y i ≠ 0 := sub_ne_zero.mpr (hy.injective.ne hij.symm)
      have hpos : 0 < |y j - y i| / 2 := by positivity
      exact div_nonneg (hw_pos i).le hpos.le
    set gap : ℝ := if hj : j.val + 1 < m then (y ⟨j.val + 1, hj⟩ - y j) / 2 else 1
    have hgap_pos : 0 < gap := by
      dsimp only [gap]
      split_ifs with hj
      · exact div_pos (sub_pos.mpr (hy (show j < ⟨j.val + 1, hj⟩ from Nat.lt_succ_self _)))
          two_pos
      · exact one_pos
    set δ₁ : ℝ := min gap (w j / (c + M_left + 1))
    have hδ₁_pos : 0 < δ₁ := lt_min hgap_pos (div_pos (hw_pos j) (by linarith))
    set t_lo : ℝ := y j + δ₁
    have ht_lo_mem : t_lo ∈ J j := by
      dsimp only [J, t_lo]
      split_ifs with hj
      · constructor
        · linarith
        · have h1 : δ₁ ≤ (y ⟨j.val + 1, hj⟩ - y j) / 2 := by
            have hle : δ₁ ≤ gap := min_le_left _ _
            have hgap_eq : gap = (y ⟨j.val + 1, hj⟩ - y j) / 2 := dite_eq_left hj
            linarith
          have h2 : y j < y ⟨j.val + 1, hj⟩ :=
            hy (show j < ⟨j.val + 1, hj⟩ from Nat.lt_succ_self _)
          linarith
      · exact mem_Ioi.mpr (by linarith)
    have ht_lo_gt : c < cauchyFinReal y w t_lo := by
      unfold cauchyFinReal
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hterm_j : c + M_left + 1 ≤ w j / (t_lo - y j) := by
        have hsub : t_lo - y j = δ₁ := by ring
        rw [hsub, le_div_iff₀ hδ₁_pos]
        have hle := min_le_right gap (w j / (c + M_left + 1))
        have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ c + M_left + 1 by linarith)
        have hpos : c + M_left + 1 ≠ 0 := by linarith
        field_simp [hpos] at hmul
        linarith
      have hrest : -M_left ≤ ∑ i ∈ Finset.univ.erase j, w i / (t_lo - y i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hpos : 0 < t_lo - y i := by linarith [hy hlt]
          have h1 : 0 ≤ w i / (t_lo - y i) := div_nonneg (hw_pos i).le hpos.le
          have h2 : 0 ≤ w i / (|y j - y i| / 2) := by
            have : 0 < |y j - y i| / 2 :=
              div_pos (abs_pos.mpr (sub_ne_zero.mpr (hy.injective.ne hij.symm))) two_pos
            exact div_nonneg (hw_pos i).le this.le
          linarith
        · have hj1 : j.val + 1 < m := by omega
          have hle_i : y ⟨j.val + 1, hj1⟩ ≤ y i := hy.monotone (Fin.le_iff_val_le_val.mpr hgt)
          have hδ_le : δ₁ ≤ (y ⟨j.val + 1, hj1⟩ - y j) / 2 := by
            have hle : δ₁ ≤ gap := min_le_left _ _
            have hgap_eq : gap = (y ⟨j.val + 1, hj1⟩ - y j) / 2 := dite_eq_left hj1
            linarith
          have hdist : (y i - y j) / 2 ≤ y i - t_lo := by
            dsimp only [t_lo]; linarith
          have hpos_half : 0 < (y i - y j) / 2 := div_pos (sub_pos.mpr (hy hgt)) two_pos
          have habs_eq : |y j - y i| = y i - y j := by
            rw [abs_of_neg (sub_neg.mpr (hy hgt))]; ring
          rw [habs_eq]
          have hneg_eq : w i / (t_lo - y i) = -(w i / (y i - t_lo)) := by
            rw [← div_neg]; congr 1; ring
          rw [hneg_eq, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (hw_pos i).le hpos_half hdist
      linarith
    -- Now pick t_hi ∈ J j with t_lo ≤ t_hi and cauchyFinReal y w t_hi < c
    have hex_hi : ∃ t_hi ∈ J j, t_lo ≤ t_hi ∧ cauchyFinReal y w t_hi < c := by
      by_cases hj : j.val + 1 < m
      · set j1 : Fin m := ⟨j.val + 1, hj⟩
        have hy_lt : y j < y j1 := hy (show j < j1 from Nat.lt_succ_self _)
        set M_right : ℝ := ∑ i ∈ Finset.univ.erase j1, w i / (|y j1 - y i| / 2)
        have hMr_nonneg : 0 ≤ M_right := Finset.sum_nonneg fun i hi => by
          have hij : i ≠ j1 := Finset.ne_of_mem_erase hi
          have hpos : 0 < |y j1 - y i| / 2 :=
            div_pos (abs_pos.mpr (sub_ne_zero.mpr (hy.injective.ne hij.symm))) two_pos
          exact div_nonneg (hw_pos i).le hpos.le
        set δ₂ : ℝ := min ((y j1 - t_lo) / 2) (w j1 / (M_right + 1))
        have htlo_lt : t_lo < y j1 := by
          dsimp only [J] at ht_lo_mem
          rw [dite_eq_left hj] at ht_lo_mem
          exact ht_lo_mem.2
        have hδ₂_pos : 0 < δ₂ := lt_min (by linarith) (div_pos (hw_pos j1) (by linarith))
        set t_hi : ℝ := y j1 - δ₂
        refine ⟨t_hi, ?_, ?_, ?_⟩
        · dsimp only [J]; rw [dite_eq_left hj]
          have h1 : δ₂ ≤ (y j1 - t_lo) / 2 := min_le_left _ _
          constructor <;> dsimp only [t_hi, t_lo] <;> linarith
        · have h1 : δ₂ ≤ (y j1 - t_lo) / 2 := min_le_left _ _
          dsimp only [t_hi]; linarith
        · unfold cauchyFinReal
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1)]
          have hterm_j1 : w j1 / (t_hi - y j1) ≤ -(M_right + 1) := by
            have hsub : t_hi - y j1 = -δ₂ := by ring
            rw [hsub, div_neg, neg_le_neg_iff, le_div_iff₀ hδ₂_pos]
            have hle := min_le_right ((y j1 - t_lo) / 2) (w j1 / (M_right + 1))
            have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ M_right + 1 by linarith)
            have hpos : M_right + 1 ≠ 0 := by linarith
            field_simp [hpos] at hmul
            linarith
          have hrest : ∑ i ∈ Finset.univ.erase j1, w i / (t_hi - y i) ≤ M_right := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hij : i ≠ j1 := Finset.ne_of_mem_erase hi
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · have hi_le_j : i ≤ j := Fin.le_iff_val_le_val.mpr (by
                have : i.val < j.val + 1 := hlt; omega)
              have hyi_le : y i ≤ y j := hy.monotone hi_le_j
              have hδ₂_le : δ₂ ≤ (y j1 - y j) / 2 := by
                have h1 : δ₂ ≤ (y j1 - t_lo) / 2 := min_le_left _ _
                have htlo_eq : t_lo = y j + δ₁ := rfl
                linarith
              have hdist : (y j1 - y i) / 2 ≤ t_hi - y i := by
                dsimp only [t_hi]; linarith
              have hpos_half : 0 < (y j1 - y i) / 2 := div_pos (sub_pos.mpr (hy hlt)) two_pos
              rw [abs_of_pos (sub_pos.mpr (hy hlt))]
              exact div_le_div_of_nonneg_left (hw_pos i).le hpos_half hdist
            · have hneg : t_hi - y i < 0 := by
                have : y j1 < y i := hy hgt
                dsimp only [t_hi]; linarith
              have h1 : w i / (t_hi - y i) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (hw_pos i).le hneg.le
              have h2 : 0 ≤ w i / (|y j1 - y i| / 2) := by
                have : 0 < |y j1 - y i| / 2 :=
                  div_pos (abs_pos.mpr (sub_ne_zero.mpr (hy.injective.ne hij.symm))) two_pos
                exact div_nonneg (hw_pos i).le this.le
              linarith
          linarith
      · set t_hi : ℝ := max t_lo (y j + 2 / c)
        refine ⟨t_hi, ?_, le_max_left _ _, ?_⟩
        · dsimp only [J]; rw [dite_eq_right hj]
          have : y j < t_lo := by dsimp only [t_lo]; linarith
          exact lt_of_lt_of_le this (le_max_left _ _)
        · unfold cauchyFinReal
          have hgap_hi : 2 / c ≤ t_hi - y j := by
            have : y j + 2 / c ≤ t_hi := le_max_right _ _
            linarith
          calc ∑ i : Fin m, w i / (t_hi - y i)
              ≤ ∑ i : Fin m, w i * (c / 2) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hi_le : i ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
                have hdiff : 2 / c ≤ t_hi - y i := by linarith [hy.monotone hi_le]
                have h1 : w i / (t_hi - y i) ≤ w i / (2 / c) :=
                  div_le_div_of_nonneg_left (hw_pos i).le (by positivity) hdiff
                have h2 : w i / (2 / c) = w i * (c / 2) := by field_simp [hc.ne']
                linarith
            _ = c / 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
            _ < c := by linarith
    obtain ⟨t_hi, ht_hi_mem, hlo_hi, ht_hi_lt⟩ := hex_hi
    have hsub_J : Icc t_lo t_hi ⊆ J j := by
      intro t ht
      dsimp only [J] at ht_lo_mem ht_hi_mem ⊢
      split_ifs at ht_lo_mem ht_hi_mem ⊢ with hj
      · exact ⟨lt_of_lt_of_le ht_lo_mem.1 ht.1, lt_of_le_of_lt ht.2 ht_hi_mem.2⟩
      · exact lt_of_lt_of_le ht_lo_mem ht.1
    have hcont_Icc : ContinuousOn (cauchyFinReal y w) (Icc t_lo t_hi) :=
      (hcont j).mono hsub_J
    have hmem_ivt : c ∈ Icc (cauchyFinReal y w t_hi) (cauchyFinReal y w t_lo) :=
      ⟨ht_hi_lt.le, ht_lo_gt.le⟩
    obtain ⟨r, hr_Icc, hr_eq⟩ := intermediate_value_Icc' hlo_hi hcont_Icc hmem_ivt
    exact ⟨r, hsub_J hr_Icc, hr_eq⟩
  let α : Fin m → ℝ := fun j => (hexists j).choose
  refine ⟨α, ?_, ?_, ?_⟩
  · intro j
    have hm : α j ∈ J j := (hexists j).choose_spec.1
    dsimp only [J] at hm
    split_ifs at hm with hj
    · exact hm.1
    · exact hm
  · intro j hj
    have hm : α j ∈ J j := (hexists j).choose_spec.1
    dsimp only [J] at hm
    rw [dite_eq_left hj] at hm
    exact hm.2
  · intro j
    exact (hexists j).choose_spec.2

lemma cauchyFin_factorization {m : ℕ} {y w : Fin m → ℝ}
    {c : ℝ} (hc : c ≠ 0) {α : Fin m → ℝ} (hα_inj : Function.Injective α)
    (hα_ne : ∀ j i, α j ≠ y i) (hα_root : ∀ j, cauchyFinReal y w (α j) = c)
    {z : ℂ} (hz : ∀ i : Fin m, z ≠ (y i : ℂ)) :
    cauchyFin y w z - (c : ℂ) =
      (-(c : ℂ)) * (∏ j : Fin m, (z - (α j : ℂ))) / (∏ i : Fin m, (z - (y i : ℂ))) := by
  let P : Polynomial ℂ := ∏ i : Fin m, (Polynomial.X - Polynomial.C (y i : ℂ))
  let R : Polynomial ℂ := ∑ j : Fin m, Polynomial.C (w j : ℂ) *
    ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y i : ℂ))
  let Q : Polynomial ℂ := R - Polynomial.C (c : ℂ) * P
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = m := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp
  have hP_degree : P.degree = (m : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_deg]
  have hR_deg_lt : R.degree < (m : WithBot ℕ) := by
    by_cases hm0 : m = 0
    · subst hm0
      simp [R]
    · have hR_le : R.degree ≤ ((m - 1 : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
        by_cases hw0 : (w j : ℂ) = 0
        · rw [hw0, map_zero, zero_mul, Polynomial.degree_zero]
          exact bot_le
        · rw [Polynomial.degree_C_mul hw0]
          have hm_j : (∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y i : ℂ))).Monic :=
            Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
          rw [Polynomial.degree_eq_natDegree hm_j.ne_zero,
            Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
          have hcard : ((Finset.univ : Finset (Fin m)).erase j).card = m - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          have hsum : ∑ i ∈ (Finset.univ : Finset (Fin m)).erase j,
              (Polynomial.X - Polynomial.C (y i : ℂ)).natDegree = m - 1 := by
            simp [hcard]
          rw [hsum]
      exact lt_of_le_of_lt hR_le (by exact_mod_cast (show m - 1 < m by omega))
  have hcP_deg : (Polynomial.C (c : ℂ) * P).degree = (m : WithBot ℕ) := by
    rw [Polynomial.degree_C_mul (Complex.ofReal_ne_zero.mpr hc), hP_degree]
  have hQ_deg : Q.degree = (m : WithBot ℕ) := by
    dsimp only [Q]
    rw [sub_eq_add_neg, Polynomial.degree_add_eq_right_of_degree_lt]
    · rw [Polynomial.degree_neg, hcP_deg]
    · rw [Polynomial.degree_neg, hcP_deg]; exact hR_deg_lt
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, Polynomial.degree_zero] at hQ_deg; exact absurd hQ_deg.symm (WithBot.coe_ne_bot)
  have hQ_natDeg : Q.natDegree = m := by
    have := Polynomial.degree_eq_natDegree hQ_ne
    rw [hQ_deg] at this
    exact_mod_cast this.symm
  have hQ_lc : Q.leadingCoeff = -(c : ℂ) := by
    have h1 : Q.coeff m = -(c : ℂ) := by
      dsimp only [Q]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hR_coeff : R.coeff m = 0 := Polynomial.coeff_eq_zero_of_degree_lt hR_deg_lt
      have hP_coeff : P.coeff m = 1 := by rw [← hP_deg]; exact hP_monic.leadingCoeff
      rw [hR_coeff, hP_coeff, mul_one, zero_sub]
    rw [Polynomial.leadingCoeff, hQ_natDeg, h1]
  have hQ_eval : ∀ w0 : ℂ, (∀ i : Fin m, w0 ≠ (y i : ℂ)) →
      Q.eval w0 = (cauchyFin y w w0 - (c : ℂ)) * ∏ i : Fin m, (w0 - (y i : ℂ)) := by
    intro w0 hw0
    dsimp only [Q, R, P]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_prod]
    simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [sub_mul]
    congr 1
    unfold cauchyFin
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprod := (Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
      (fun i => w0 - (y i : ℂ)) (Finset.mem_univ j)).symm
    rw [hprod]
    have hne : w0 - (y j : ℂ) ≠ 0 := sub_ne_zero.mpr (hw0 j)
    field_simp [hne]
  -- Show Q.roots = Finset.univ.image (fun j => (α j : ℂ))
  let S : Finset ℂ := Finset.univ.image (fun j : Fin m => (α j : ℂ))
  have hS_card : S.card = m := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ (fun a b hab => hα_inj (Complex.ofReal_injective hab)),
      Finset.card_univ, Fintype.card_fin]
  have hS_le : S.val ≤ Q.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro r hr
    rw [Finset.mem_val, Finset.mem_image] at hr
    obtain ⟨j, _, rfl⟩ := hr
    rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    rw [hQ_eval (α j : ℂ) fun i => Complex.ofReal_injective.ne (hα_ne j i)]
    have hF_real : cauchyFin y w (α j : ℂ) = (cauchyFinReal y w (α j) : ℂ) := by
      unfold cauchyFin cauchyFinReal
      push_cast
      rfl
    rw [hF_real, hα_root j, sub_self, zero_mul]
  have hroots_eq : Q.roots = S.val := by
    apply (Multiset.eq_of_le_of_card_le hS_le ?_).symm
    calc Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
      _ = m := hQ_natDeg
      _ = S.val.card := hS_card.symm
  have hQ_fac : Q = Polynomial.C (-(c : ℂ)) * ∏ j : Fin m, (Polynomial.X - Polynomial.C (α j : ℂ)) := by
    have hcard_eq : Q.roots.card = Q.natDegree := by rw [hroots_eq, hQ_natDeg]; exact hS_card
    have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_eq
    rw [hQ_lc, hroots_eq] at hfac
    have hprod_eq : (S.val.map fun a => Polynomial.X - Polynomial.C a).prod =
        ∏ j : Fin m, (Polynomial.X - Polynomial.C (α j : ℂ)) := by
      change ∏ a ∈ S, (Polynomial.X - Polynomial.C a) = _
      rw [Finset.prod_image fun a _ b _ hab => hα_inj (Complex.ofReal_injective hab)]
    rw [hprod_eq] at hfac
    exact hfac.symm
  have hQ_at_z := congrArg (Polynomial.eval z) hQ_fac
  rw [hQ_eval z hz, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hQ_at_z
  simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hQ_at_z
  have hden_ne : (∏ i : Fin m, (z - (y i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hz i)
  exact eq_div_of_mul_eq hden_ne hQ_at_z

lemma lem_boundary_pos {m : ℕ} (hm : 0 < m) {y w : Fin m → ℝ}
    (hy : StrictMono y) (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1)
    {A B : ℝ} (hA : 0 < A) (hAB : A < B) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    (Real.arctan ((B - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
        (-(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im)) -
      Real.arctan ((A - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
        (-(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im))) / Real.pi ≤
    ∫ t in {t : ℝ | (∀ j, t ≠ y j) ∧ cauchyFinReal y w t ∈ Icc A B}, poissonKernel h (x - t) := by
  have hB : 0 < B := lt_trans hA hAB
  obtain ⟨αA, hαA_gt, hαA_lt, hαA_eq⟩ := cauchyFin_interval_roots hm hy hw_pos hw_sum hA
  obtain ⟨αB, hαB_gt, hαB_lt, hαB_eq⟩ := cauchyFin_interval_roots hm hy hw_pos hw_sum hB
  have hαA_mono : StrictMono αA := by
    intro i j hij
    have hi1 : i.val + 1 < m := by omega
    calc αA i < y ⟨i.val + 1, hi1⟩ := hαA_lt i hi1
      _ ≤ y j := hy.monotone (Fin.le_iff_val_le_val.mpr hij)
      _ < αA j := hαA_gt j
  have hαB_mono : StrictMono αB := by
    intro i j hij
    have hi1 : i.val + 1 < m := by omega
    calc αB i < y ⟨i.val + 1, hi1⟩ := hαB_lt i hi1
      _ ≤ y j := hy.monotone (Fin.le_iff_val_le_val.mpr hij)
      _ < αB j := hαB_gt j
  -- StrictAnti on each open interval J_j
  have hanti : ∀ (j : Fin m) {t₁ t₂ : ℝ},
      y j < t₁ → t₁ < t₂ → (∀ hj : j.val + 1 < m, t₂ < y ⟨j.val + 1, hj⟩) →
      cauchyFinReal y w t₂ < cauchyFinReal y w t₁ := by
    intro j t₁ t₂ h1 h12 h2
    unfold cauchyFinReal
    refine Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) fun i _ => ?_
    by_cases hij : i ≤ j
    · have hyi : y i ≤ y j := hy.monotone hij
      exact div_lt_div_of_pos_left (hw_pos i) (by linarith) (by linarith)
    · push Not at hij
      have hj1 : j.val + 1 < m := by omega
      have hyi : y ⟨j.val + 1, hj1⟩ ≤ y i := hy.monotone (Fin.le_iff_val_le_val.mpr hij)
      have ht2 : t₂ < y i := lt_of_lt_of_le (h2 hj1) hyi
      have hneg1 : t₁ - y i < t₂ - y i := by linarith
      have hneg2 : t₂ - y i < 0 := by linarith
      have hpos : 0 < y i - t₂ := by linarith
      have hlt' : w i / (y i - t₁) < w i / (y i - t₂) :=
        div_lt_div_of_pos_left (hw_pos i) hpos (by linarith)
      have heq1 : w i / (t₁ - y i) = -(w i / (y i - t₁)) := by rw [← div_neg]; congr 1; ring
      have heq2 : w i / (t₂ - y i) = -(w i / (y i - t₂)) := by rw [← div_neg]; congr 1; ring
      linarith
  have hαB_lt_αA : ∀ j : Fin m, αB j < αA j := by
    intro j
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with hEq | hlt
    · have : A = B := by rw [← hαA_eq j, ← hαB_eq j, hEq]
      linarith
    · have hgt := hanti j (hαA_gt j) hlt (fun hj => hαB_lt j hj)
      rw [hαA_eq j, hαB_eq j] at hgt
      linarith
  -- Disjoint union of intervals Icc (αB j) (αA j)
  let U : Set ℝ := ⋃ j : Fin m, Icc (αB j) (αA j)
  let Target : Set ℝ := {t : ℝ | (∀ j, t ≠ y j) ∧ cauchyFinReal y w t ∈ Icc A B}
  have hU_sub : U ⊆ Target := by
    intro t ht
    rw [mem_iUnion] at ht
    obtain ⟨j, ht_lo, ht_hi⟩ := ht
    have ht_gt : y j < t := lt_of_lt_of_le (hαB_gt j) ht_lo
    have ht_lt : ∀ hj : j.val + 1 < m, t < y ⟨j.val + 1, hj⟩ :=
      fun hj => lt_of_le_of_lt ht_hi (hαA_lt j hj)
    refine ⟨fun i hEq => ?_, ?_, ?_⟩
    · subst hEq
      by_cases hij : i ≤ j
      · exact (hy.monotone hij).not_gt ht_gt
      · push Not at hij
        have hj1 : j.val + 1 < m := by omega
        have hle : (⟨j.val + 1, hj1⟩ : Fin m) ≤ i := Fin.le_iff_val_le_val.mpr (by dsimp; exact hij)
        exact (hy.monotone hle).not_gt (ht_lt hj1)
    · rcases eq_or_lt_of_le ht_hi with rfl | hlt
      · rw [hαA_eq j]
      · have := hanti j ht_gt hlt (fun hj => hαA_lt j hj)
        rw [hαA_eq j] at this
        linarith
    · rcases eq_or_lt_of_le ht_lo with rfl | hlt
      · rw [hαB_eq j]
      · have := hanti j (hαB_gt j) hlt ht_lt
        rw [hαB_eq j] at this
        linarith
  have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin m => Icc (αB j) (αA j)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro t hti htj
    have hi1 : i.val + 1 < m := by omega
    have h1 : t < y ⟨i.val + 1, hi1⟩ := lt_of_le_of_lt hti.2 (hαA_lt i hi1)
    have h2 : y ⟨i.val + 1, hi1⟩ < t :=
      lt_of_le_of_lt (hy.monotone (Fin.le_iff_val_le_val.mpr hlt)) (lt_of_lt_of_le (hαB_gt j) htj.1)
    linarith
  have hint_shift : Integrable (fun t => poissonKernel h (x - t)) := by
    have heq : (fun t => poissonKernel h (x - t)) = (fun t => poissonKernel h (t - x)) := by
      ext t; rw [← poissonKernel_neg, neg_sub]
    rw [heq]
    exact (poissonKernel_integrable hh).comp_sub_right x
  set Φ₁ : ℝ := ∑ j : Fin m, (Real.arctan ((αA j - x) / h) - Real.arctan ((αB j - x) / h))
  have hU_int : ∫ t in U, poissonKernel h (x - t) = Φ₁ / Real.pi := by
    have hU_fin : U = ⋃ j ∈ (Finset.univ : Finset (Fin m)), Icc (αB j) (αA j) := by
      ext t; simp [U]
    rw [hU_fin, integral_biUnion_finset Finset.univ
      (fun j _ => measurableSet_Icc) (fun i _ j _ hij => hdisj hij)
      (fun j _ => hint_shift.integrableOn)]
    simp_rw [fun j => integral_poissonKernel_Icc hh x (αB j) (αA j) (hαB_lt_αA j).le,
      ← Finset.sum_div]
    rfl
  have hΦ₁_pos : 0 < Φ₁ := by
    refine Finset.sum_pos (fun j _ => ?_) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
    exact sub_pos.mpr (Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith [hαB_lt_αA j]) hh))
  have hΦ₁_lt_pi : Φ₁ < Real.pi := by
    -- U is disjoint from Iio (y ⟨0, hm⟩), which has strictly positive integral
    let y0 : ℝ := y ⟨0, hm⟩
    have hdisj0 : Disjoint U (Iio y0) := by
      rw [Set.disjoint_left]
      intro t htU ht0
      rw [mem_iUnion] at htU
      obtain ⟨j, ht_lo, _⟩ := htU
      have h0j : (⟨0, hm⟩ : Fin m) ≤ j := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
      have : y0 < t := lt_of_le_of_lt (hy.monotone h0j) (lt_of_lt_of_le (hαB_gt j) ht_lo)
      exact not_lt.mpr this.le ht0
    have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun _ => measurableSet_Icc
    have hsum_le : (∫ t in U, poissonKernel h (x - t)) + (∫ t in Iio y0, poissonKernel h (x - t)) ≤ 1 := by
      rw [← setIntegral_union hdisj0 measurableSet_Iio hint_shift.integrableOn hint_shift.integrableOn]
      calc ∫ t in U ∪ Iio y0, poissonKernel h (x - t)
          ≤ ∫ t, poissonKernel h (x - t) :=
            setIntegral_le_integral hint_shift (Eventually.of_forall fun t => poissonKernel_nonneg hh _)
        _ = 1 := integral_poissonKernel_sub hh x
    have hIio_pos : 0 < ∫ t in Iio y0, poissonKernel h (x - t) := by
      have hsub : Icc (y0 - 2) (y0 - 1) ⊆ Iio y0 := fun t ht =>
        mem_Iio.mpr (by linarith [ht.2])
      have hle : (∫ t in Icc (y0 - 2) (y0 - 1), poissonKernel h (x - t)) ≤
          ∫ t in Iio y0, poissonKernel h (x - t) :=
        setIntegral_mono_set hint_shift.integrableOn
          (Eventually.of_forall fun t => poissonKernel_nonneg hh _) (Eventually.of_forall hsub)
      rw [integral_poissonKernel_Icc hh x (y0 - 2) (y0 - 1) (by linarith)] at hle
      have hpos : 0 < (Real.arctan ((y0 - 1 - x) / h) - Real.arctan ((y0 - 2 - x) / h)) / Real.pi := by
        apply div_pos _ Real.pi_pos
        exact sub_pos.mpr (Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) hh))
      linarith
    rw [hU_int] at hsum_le
    have : Φ₁ / Real.pi < 1 := by linarith
    exact (div_lt_one Real.pi_pos).mp this
  -- Angle matching via Complex.exp
  set z : ℂ := (x : ℂ) + (h : ℂ) * Complex.I
  set W : ℂ := cauchyFin y w z
  have hW_im : W.im < 0 := neg_pos.mp (neg_im_cauchyFin_pos hm hw_pos x hh)
  set Φ₂ : ℝ := Real.arctan ((B - W.re) / (-W.im)) - Real.arctan ((A - W.re) / (-W.im))
  have hΦ₂_pos : 0 < Φ₂ :=
    sub_pos.mpr (Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) (neg_pos.mpr hW_im)))
  have hΦ₂_lt_pi : Φ₂ < Real.pi := by
    have h1 := Real.arctan_lt_pi_div_two ((B - W.re) / (-W.im))
    have h2 := Real.neg_pi_div_two_lt_arctan ((A - W.re) / (-W.im))
    dsimp only [Φ₂]
    linarith
  have hz_ne_y : ∀ i : Fin m, z ≠ (y i : ℂ) := by
    intro i hEq
    have := congrArg Complex.im hEq
    simp [z] at this
    linarith
  have hαA_ne_y : ∀ j i, αA j ≠ y i := by
    intro j i hEq
    by_cases hij : i ≤ j
    · exact (hy.monotone hij).not_gt (hEq ▸ hαA_gt j)
    · push Not at hij
      have hj1 : j.val + 1 < m := by omega
      have hle : (⟨j.val + 1, hj1⟩ : Fin m) ≤ i := Fin.le_iff_val_le_val.mpr (by dsimp; exact hij)
      exact (hy.monotone hle).not_gt (hEq ▸ hαA_lt j hj1)
  have hαB_ne_y : ∀ j i, αB j ≠ y i := by
    intro j i hEq
    by_cases hij : i ≤ j
    · exact (hy.monotone hij).not_gt (hEq ▸ hαB_gt j)
    · push Not at hij
      have hj1 : j.val + 1 < m := by omega
      have hle : (⟨j.val + 1, hj1⟩ : Fin m) ≤ i := Fin.le_iff_val_le_val.mpr (by dsimp; exact hij)
      exact (hy.monotone hle).not_gt (hEq ▸ hαB_lt j hj1)
  have hfacA := cauchyFin_factorization hA.ne' hαA_mono.injective hαA_ne_y hαA_eq hz_ne_y
  have hfacB := cauchyFin_factorization hB.ne' hαB_mono.injective hαB_ne_y hαB_eq hz_ne_y
  have hWB_ne : W - (B : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  have hWA_ne : W - (A : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  have hratio : (W - (A : ℂ)) / (W - (B : ℂ)) =
      ((A / B : ℝ) : ℂ) * ∏ j : Fin m, ((z - (αA j : ℂ)) / (z - (αB j : ℂ))) := by
    change (cauchyFin y w z - (A : ℂ)) / (cauchyFin y w z - (B : ℂ)) = _
    rw [hfacA, hfacB, Finset.prod_div_distrib]
    have hden_ne : (∏ i : Fin m, (z - (y i : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hz_ne_y i)
    have hprodB_ne : (∏ j : Fin m, (z - (αB j : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr fun hEq => by
        have := congrArg Complex.im hEq; simp [z] at this; linarith
    have hB_C : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
    push_cast
    field_simp [hden_ne, hprodB_ne, hB_C]
  have hexp1 : Complex.exp ((Φ₁ : ℂ) * Complex.I) =
      (∏ j : Fin m, ((z - (αA j : ℂ)) / (z - (αB j : ℂ)))) /
        (‖∏ j : Fin m, ((z - (αA j : ℂ)) / (z - (αB j : ℂ)))‖ : ℂ) := by
    have hΦ1_cast : (Φ₁ : ℂ) * Complex.I =
        ∑ j : Fin m, (((Real.pi / 2 + Real.arctan ((αA j - x) / h) : ℝ) : ℂ) * Complex.I -
          ((Real.pi / 2 + Real.arctan ((αB j - x) / h) : ℝ) : ℂ) * Complex.I) := by
      simp only [Φ₁, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [hΦ1_cast, Complex.exp_sum]
    simp_rw [Complex.exp_sub, exp_angle_sub_real x _ hh]
    rw [norm_prod]
    simp_rw [norm_div, Complex.ofReal_prod, Complex.ofReal_div, Finset.prod_div_distrib]
    have hnormA_ne : (∏ j : Fin m, (‖z - (αA j : ℂ)‖ : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => Complex.ofReal_ne_zero.mpr <|
        norm_ne_zero_iff.mpr <| sub_ne_zero.mpr fun hEq => by
          have := congrArg Complex.im hEq; simp [z] at this; linarith
    have hnormB_ne : (∏ j : Fin m, (‖z - (αB j : ℂ)‖ : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => Complex.ofReal_ne_zero.mpr <|
        norm_ne_zero_iff.mpr <| sub_ne_zero.mpr fun hEq => by
          have := congrArg Complex.im hEq; simp [z] at this; linarith
    have hprodB_ne : (∏ j : Fin m, (z - (αB j : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr fun hEq => by
        have := congrArg Complex.im hEq; simp [z] at this; linarith
    dsimp only [z] at hnormA_ne hnormB_ne hprodB_ne ⊢
    field_simp [hnormA_ne, hnormB_ne, hprodB_ne]
  have hexp2 : Complex.exp ((Φ₂ : ℂ) * Complex.I) =
      ((W - (A : ℂ)) / (W - (B : ℂ))) / (‖(W - (A : ℂ)) / (W - (B : ℂ))‖ : ℂ) := by
    have hΦ2_cast : (Φ₂ : ℂ) * Complex.I =
        ((Real.pi / 2 - Real.arctan ((A - W.re) / (-W.im)) : ℝ) : ℂ) * Complex.I -
        ((Real.pi / 2 - Real.arctan ((B - W.re) / (-W.im)) : ℝ) : ℂ) * Complex.I := by
      dsimp only [Φ₂]; push_cast; ring
    rw [hΦ2_cast, Complex.exp_sub, exp_angle_real_sub A hW_im, exp_angle_real_sub B hW_im]
    have hneg_ratio : ((A : ℂ) - W) / ((B : ℂ) - W) = (W - (A : ℂ)) / (W - (B : ℂ)) := by
      rw [← neg_sub W (A : ℂ), ← neg_sub W (B : ℂ), neg_div_neg_eq]
    have hnormA : ‖(A : ℂ) - W‖ = ‖W - (A : ℂ)‖ := norm_sub_rev _ _
    have hnormB : ‖(B : ℂ) - W‖ = ‖W - (B : ℂ)‖ := norm_sub_rev _ _
    rw [norm_div, Complex.ofReal_div, hnormA, hnormB]
    have h1 : (‖W - (A : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hWA_ne)
    have h2 : (‖W - (B : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hWB_ne)
    have h3 : (B : ℂ) - W ≠ 0 := fun h0 => hWB_ne (by linear_combination -h0)
    have h4 : (A : ℂ) - W = -(W - (A : ℂ)) := by ring
    have h5 : (B : ℂ) - W = -(W - (B : ℂ)) := by ring
    rw [h4, h5]
    field_simp [h1, h2, hWB_ne]
  have hexp_eq : Complex.exp ((Φ₁ : ℂ) * Complex.I) = Complex.exp ((Φ₂ : ℂ) * Complex.I) := by
    rw [hexp1, hexp2, hratio, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hA hB), Complex.ofReal_mul]
    have hAB_C : ((A / B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hA hB).ne'
    have hprod_ne : (‖∏ j : Fin m, ((z - (αA j : ℂ)) / (z - (αB j : ℂ)))‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr <| norm_ne_zero_iff.mpr <| Finset.prod_ne_zero_iff.mpr fun j _ =>
        div_ne_zero (sub_ne_zero.mpr fun hEq => by have := congrArg Complex.im hEq; simp [z] at this; linarith)
          (sub_ne_zero.mpr fun hEq => by have := congrArg Complex.im hEq; simp [z] at this; linarith)
    field_simp [hAB_C, hprod_ne]
  have hΦ_eq : Φ₁ = Φ₂ := by
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
    obtain ⟨k, hk⟩ := hexp_eq
    have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [h2pi] at hk
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      mul_zero, mul_one, zero_mul, add_zero] at him
    have hk0 : k = 0 := by
      have hlt1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have hgt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
      have h1 : k < 1 := by exact_mod_cast hlt1
      have h2 : -1 < k := by exact_mod_cast hgt1
      omega
    rw [hk0] at him
    simpa using him
  calc Φ₂ / Real.pi = Φ₁ / Real.pi := by rw [hΦ_eq]
    _ = ∫ t in U, poissonKernel h (x - t) := hU_int.symm
    _ ≤ ∫ t in Target, poissonKernel h (x - t) :=
        setIntegral_mono_set hint_shift.integrableOn
          (Eventually.of_forall fun t => poissonKernel_nonneg hh _) (Eventually.of_forall hU_sub)

lemma lem_boundary_neg {m : ℕ} (hm : 0 < m) {y w : Fin m → ℝ}
    (hy : StrictMono y) (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1)
    {A B : ℝ} (hAB : A < B) (hB : B < 0) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    (Real.arctan ((B - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
        (-(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im)) -
      Real.arctan ((A - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
        (-(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im))) / Real.pi ≤
    ∫ t in {t : ℝ | (∀ j, t ≠ y j) ∧ cauchyFinReal y w t ∈ Icc A B}, poissonKernel h (x - t) := by
  let y' : Fin m → ℝ := fun j => -y j.rev
  let w' : Fin m → ℝ := fun j => w j.rev
  have hy' : StrictMono y' := fun i j hij => neg_lt_neg (hy (Fin.rev_lt_rev.mpr hij))
  have hw'_pos : ∀ j, 0 < w' j := fun j => hw_pos j.rev
  have hw'_sum : ∑ j, w' j = 1 := by
    exact (Equiv.sum_comp (Fin.revPerm (n := m)) w).trans hw_sum
  have hpos := lem_boundary_pos hm hy' hw'_pos hw'_sum (neg_pos.mpr hB) (neg_lt_neg hAB) (-x) hh
  rw [Complex.ofReal_neg] at hpos
  have hF_conj : cauchyFin y' w' ((-x : ℂ) + (h : ℂ) * Complex.I) =
      -(starRingEnd ℂ (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I))) := by
    unfold cauchyFin
    rw [map_sum, ← Finset.sum_neg_distrib]
    rw [← Equiv.sum_comp (Fin.revPerm (n := m))
      (fun j => -((starRingEnd ℂ) ((w j : ℂ) / ((x : ℂ) + (h : ℂ) * Complex.I - (y j : ℂ)))))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.revPerm_apply, y', w', map_div₀, Complex.conj_ofReal, map_sub, map_add, map_mul,
      Complex.conj_I, mul_neg]
    push_cast
    rw [← div_neg]
    congr 1
    ring
  have hre : (cauchyFin y' w' ((-x : ℂ) + (h : ℂ) * Complex.I)).re =
      -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re := by
    rw [hF_conj]; simp
  have him : (cauchyFin y' w' ((-x : ℂ) + (h : ℂ) * Complex.I)).im =
      (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im := by
    rw [hF_conj]; simp
  rw [hre, him] at hpos
  have hrhs_eq :
      (Real.arctan ((-A - -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
          -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im) -
        Real.arctan ((-B - -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
          -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im)) / Real.pi =
      (Real.arctan ((B - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
          -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im) -
        Real.arctan ((A - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
          -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im)) / Real.pi := by
    have h1 : (-A - -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
        -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im =
        -((A - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
          -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im) := by ring
    have h2 : (-B - -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
        -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im =
        -((B - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
          -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im) := by ring
    rw [h1, h2, Real.arctan_neg, Real.arctan_neg]
    ring
  have hlhs_eq :
      ∫ t in {t : ℝ | (∀ j, t ≠ y' j) ∧ cauchyFinReal y' w' t ∈ Icc (-B) (-A)},
        poissonKernel h (-x - t) =
      ∫ t in {t : ℝ | (∀ j, t ≠ y j) ∧ cauchyFinReal y w t ∈ Icc A B},
        poissonKernel h (x - t) := by
    have hFreal : ∀ t : ℝ, cauchyFinReal y' w' (-t) = -cauchyFinReal y w t := by
      intro t
      unfold cauchyFinReal
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Fin.revPerm (n := m)) (fun j => -(w j / (t - y j)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.revPerm_apply, y', w']
      rw [← div_neg]; congr 1; ring
    have hset : (fun t : ℝ => -t) ⁻¹' {t : ℝ | (∀ j, t ≠ y' j) ∧ cauchyFinReal y' w' t ∈ Icc (-B) (-A)} =
        {t : ℝ | (∀ j, t ≠ y j) ∧ cauchyFinReal y w t ∈ Icc A B} := by
      ext t
      simp only [mem_preimage, mem_ofPred_eq, hFreal, mem_Icc]
      constructor
      · rintro ⟨hne, h1, h2⟩
        refine ⟨fun j hEq => ?_, by linarith, by linarith⟩
        have := hne j.rev
        simp only [y', Fin.rev_rev] at this
        exact this (by linarith)
      · rintro ⟨hne, h1, h2⟩
        refine ⟨fun j hEq => ?_, by linarith, by linarith⟩
        simp only [y', neg_inj] at hEq
        exact hne j.rev hEq
    rw [← hset]
    have hcomp := MeasureTheory.integral_neg_eq_self
      (fun t => ({t : ℝ | (∀ j, t ≠ y' j) ∧ cauchyFinReal y' w' t ∈ Icc (-B) (-A)}).indicator
        (fun t => poissonKernel h (-x - t)) t) volume
    have hmeas_S : MeasurableSet {t : ℝ | (∀ j, t ≠ y' j) ∧ cauchyFinReal y' w' t ∈ Icc (-B) (-A)} := by
      have hm1 : MeasurableSet {t : ℝ | ∀ j, t ≠ y' j} := by
        have : {t : ℝ | ∀ j, t ≠ y' j} = ⋂ j : Fin m, ({y' j} : Set ℝ)ᶜ := by ext t; simp
        rw [this]; exact MeasurableSet.iInter fun j => (measurableSet_singleton _).compl
      have hm2 : Measurable (cauchyFinReal y' w') := by
        unfold cauchyFinReal
        exact Finset.measurable_sum _ fun j _ =>
          measurable_const.div (measurable_id.sub measurable_const)
      exact hm1.inter (hm2 measurableSet_Icc)
    have hmeas_pre : MeasurableSet ((fun t : ℝ => -t) ⁻¹'
        {t : ℝ | (∀ j, t ≠ y' j) ∧ cauchyFinReal y' w' t ∈ Icc (-B) (-A)}) :=
      measurable_neg hmeas_S
    rw [← integral_indicator hmeas_S, ← integral_indicator hmeas_pre, ← hcomp]
    congr 1; ext t
    by_cases ht : -t ∈ {t : ℝ | (∀ j, t ≠ y' j) ∧ cauchyFinReal y' w' t ∈ Icc (-B) (-A)}
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (mem_preimage.mpr ht)]
      rw [← poissonKernel_neg]; congr 1; ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (by simpa [mem_preimage] using ht)]
  rw [hrhs_eq, hlhs_eq] at hpos
  exact hpos

lemma lem_boundary_ge {m : ℕ} (hm : 0 < m) {y w : Fin m → ℝ}
    (hy : StrictMono y) (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1)
    {A B : ℝ} (hAB : A < B) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    (Real.arctan ((B - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
        (-(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im)) -
      Real.arctan ((A - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
        (-(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im))) / Real.pi ≤
    ∫ t in {t : ℝ | (∀ j, t ≠ y j) ∧ cauchyFinReal y w t ∈ Icc A B}, poissonKernel h (x - t) := by
  by_cases hA : 0 < A
  · exact lem_boundary_pos hm hy hw_pos hw_sum hA hAB x hh
  · by_cases hB : B < 0
    · exact lem_boundary_neg hm hy hw_pos hw_sum hAB hB x hh
    · push Not at hA hB
      set z : ℂ := (x : ℂ) + (h : ℂ) * Complex.I
      set W : ℂ := cauchyFin y w z
      set Target : Set ℝ := {t : ℝ | (∀ j, t ≠ y j) ∧ cauchyFinReal y w t ∈ Icc A B}
      have hint_shift : Integrable (fun t => poissonKernel h (x - t)) := by
        have heq : (fun t => poissonKernel h (x - t)) = (fun t => poissonKernel h (t - x)) := by
          ext t; rw [← poissonKernel_neg, neg_sub]
        rw [heq]
        exact (poissonKernel_integrable hh).comp_sub_right x
      let G : ℝ → ℝ := fun u => Real.arctan ((u - W.re) / (-W.im)) / Real.pi
      have hG_cont : Continuous G := by
        dsimp only [G]
        fun_prop
      have hgoal_eq : (Real.arctan ((B - W.re) / (-W.im)) - Real.arctan ((A - W.re) / (-W.im))) / Real.pi =
          G B - G A := by dsimp only [G]; ring
      rw [hgoal_eq]
      rcases eq_or_lt_of_le hA with rfl | hA_lt
      · -- A = 0 < B
        have hB_pos : 0 < B := hAB
        have hle_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
            G B - G ε ≤ ∫ t in Target, poissonKernel h (x - t) := by
          filter_upwards [Ioo_mem_nhdsGT hB_pos] with ε hε
          have h1 := lem_boundary_pos hm hy hw_pos hw_sum hε.1 hε.2 x hh
          have hsub : {t : ℝ | (∀ j, t ≠ y j) ∧ cauchyFinReal y w t ∈ Icc ε B} ⊆ Target :=
            fun t ht => ⟨ht.1, le_trans hε.1.le ht.2.1, ht.2.2⟩
          have h2 : ∫ t in {t : ℝ | (∀ j, t ≠ y j) ∧ cauchyFinReal y w t ∈ Icc ε B},
                poissonKernel h (x - t) ≤
              ∫ t in Target, poissonKernel h (x - t) :=
            setIntegral_mono_set hint_shift.integrableOn
              (Eventually.of_forall fun t => poissonKernel_nonneg hh _) (Eventually.of_forall hsub)
          have hGeq : G B - G ε =
              (Real.arctan ((B - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
                  -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im) -
                Real.arctan ((ε - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
                  -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im)) / Real.pi := by
            dsimp only [G, W, z]; ring
          linarith
        have htend : Tendsto (fun ε => G B - G ε) (nhdsWithin 0 (Ioi 0)) (nhds (G B - G 0)) :=
          tendsto_const_nhds.sub (hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        exact le_of_tendsto htend hle_ev
      · rcases eq_or_lt_of_le hB with hB0 | hB_pos
        · -- A < 0 = B
          subst hB0
          have hle_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
              G (-ε) - G A ≤ ∫ t in Target, poissonKernel h (x - t) := by
            filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hA_lt)] with ε hε
            have h1 := lem_boundary_neg hm hy hw_pos hw_sum (A := A) (B := -ε)
              (by linarith [hε.2]) (neg_lt_zero.mpr hε.1) x hh
            have hsub : {t : ℝ | (∀ j, t ≠ y j) ∧ cauchyFinReal y w t ∈ Icc A (-ε)} ⊆ Target :=
              fun t ht => ⟨ht.1, ht.2.1, le_trans ht.2.2 (by linarith [hε.1])⟩
            have h2 : ∫ t in {t : ℝ | (∀ j, t ≠ y j) ∧ cauchyFinReal y w t ∈ Icc A (-ε)},
                  poissonKernel h (x - t) ≤
                ∫ t in Target, poissonKernel h (x - t) :=
              setIntegral_mono_set hint_shift.integrableOn
                (Eventually.of_forall fun t => poissonKernel_nonneg hh _) (Eventually.of_forall hsub)
            have hGeq : G (-ε) - G A =
                (Real.arctan ((-ε - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
                    -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im) -
                  Real.arctan ((A - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
                    -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im)) / Real.pi := by
              dsimp only [G, W, z]; ring
            linarith
          have htend : Tendsto (fun ε => G (-ε) - G A) (nhdsWithin 0 (Ioi 0)) (nhds (G 0 - G A)) := by
            have hneg : Tendsto (fun ε : ℝ => -ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
              simpa using ((continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
            exact (hG_cont.continuousAt.tendsto.comp hneg).sub tendsto_const_nhds
          exact le_of_tendsto htend hle_ev
        · -- A < 0 < B
          have hm_pos : 0 < min (-A) B := lt_min (neg_pos.mpr hA_lt) hB_pos
          have hle_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
              (G (-ε) - G A) + (G B - G ε) ≤ ∫ t in Target, poissonKernel h (x - t) := by
            filter_upwards [Ioo_mem_nhdsGT hm_pos] with ε hε
            have hε1 : ε < -A := lt_of_lt_of_le hε.2 (min_le_left _ _)
            have hε2 : ε < B := lt_of_lt_of_le hε.2 (min_le_right _ _)
            have hneg := lem_boundary_neg hm hy hw_pos hw_sum (A := A) (B := -ε)
              (by linarith) (neg_lt_zero.mpr hε.1) x hh
            have hpos := lem_boundary_pos hm hy hw_pos hw_sum hε.1 hε2 x hh
            set S1 : Set ℝ := {t : ℝ | (∀ j, t ≠ y j) ∧ cauchyFinReal y w t ∈ Icc A (-ε)}
            set S2 : Set ℝ := {t : ℝ | (∀ j, t ≠ y j) ∧ cauchyFinReal y w t ∈ Icc ε B}
            have hdisj : Disjoint S1 S2 := by
              rw [Set.disjoint_left]
              intro t ht1 ht2
              linarith [ht1.2.2, ht2.2.1, hε.1]
            have hS2_meas : MeasurableSet S2 := by
              have hm1 : MeasurableSet {t : ℝ | ∀ j, t ≠ y j} := by
                have : {t : ℝ | ∀ j, t ≠ y j} = ⋂ j : Fin m, ({y j} : Set ℝ)ᶜ := by ext t; simp
                rw [this]; exact MeasurableSet.iInter fun j => (measurableSet_singleton _).compl
              have hm2 : Measurable (cauchyFinReal y w) := by
                unfold cauchyFinReal
                exact Finset.measurable_sum _ fun j _ =>
                  measurable_const.div (measurable_id.sub measurable_const)
              exact hm1.inter (hm2 measurableSet_Icc)
            have hunion_sub : S1 ∪ S2 ⊆ Target := by
              intro t ht
              rcases ht with ht1 | ht2
              · exact ⟨ht1.1, ht1.2.1, by linarith [ht1.2.2, hε.1, hB_pos]⟩
              · exact ⟨ht2.1, by linarith [ht2.2.1, hε.1, hA_lt], ht2.2.2⟩
            have hmono : ∫ t in S1 ∪ S2, poissonKernel h (x - t) ≤
                ∫ t in Target, poissonKernel h (x - t) :=
              setIntegral_mono_set hint_shift.integrableOn
                (Eventually.of_forall fun t => poissonKernel_nonneg hh _) (Eventually.of_forall hunion_sub)
            rw [setIntegral_union hdisj hS2_meas hint_shift.integrableOn hint_shift.integrableOn] at hmono
            have hG1 : G (-ε) - G A =
                (Real.arctan ((-ε - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
                    -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im) -
                  Real.arctan ((A - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
                    -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im)) / Real.pi := by
              dsimp only [G, W, z]; ring
            have hG2 : G B - G ε =
                (Real.arctan ((B - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
                    -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im) -
                  Real.arctan ((ε - (cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).re) /
                    -(cauchyFin y w ((x : ℂ) + (h : ℂ) * Complex.I)).im)) / Real.pi := by
              dsimp only [G, W, z]; ring
            linarith
          have htend : Tendsto (fun ε => (G (-ε) - G A) + (G B - G ε))
              (nhdsWithin 0 (Ioi 0)) (nhds (G B - G A)) := by
            have hneg : Tendsto (fun ε : ℝ => -ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
              simpa using ((continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
            have h1 : Tendsto (fun ε : ℝ => G (-ε) - G A)
                (nhdsWithin 0 (Ioi 0)) (nhds (G 0 - G A)) :=
              (hG_cont.continuousAt.tendsto.comp hneg).sub (tendsto_const_nhds (x := G A))
            have h2 : Tendsto (fun ε : ℝ => G B - G ε)
                (nhdsWithin 0 (Ioi 0)) (nhds (G B - G 0)) :=
              (tendsto_const_nhds (x := G B)).sub
                ((hG_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
            have hsum := h1.add h2
            have heq : (G 0 - G A) + (G B - G 0) = G B - G A := by ring
            rwa [heq] at hsum
          exact le_of_tendsto htend hle_ev

lemma lem_boundary_m_pm_g {n : ℕ} (hn : 2 ≤ n) {x : ℕ → ℝ} (hx_inj : InjOn x (Iio n))
    {s : ℝ} (hs : s = 1 ∨ s = -1) {A B : ℝ} (hAB : A < B) (t₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    let Fz : ℂ := cauchyM n x ((t₀ : ℂ) + (h : ℂ) * Complex.I) +
      (s : ℂ) * cauchyG n x ((t₀ : ℂ) + (h : ℂ) * Complex.I)
    (Real.arctan ((B - Fz.re) / (-Fz.im)) - Real.arctan ((A - Fz.re) / (-Fz.im))) / Real.pi ≤
    ∫ t in {t : ℝ | (∀ k < n, t ≠ x k) ∧ mReal n x t + s * gReal n x t ∈ Icc A B},
      poissonKernel h (t₀ - t) := by
  classical
  let wt : ℕ → ℝ := fun k => (1 + s * sigma n x k) * nu n x k
  have hwt_nonneg : ∀ k ∈ Finset.range n, 0 ≤ wt k := by
    intro k hk
    have hnu := nu_nonneg (by omega) hx_inj (Finset.mem_range.mp hk)
    rcases hs with rfl | rfl <;> rcases sigma_eq_one_or_neg_one n x k with h1 | h1 <;>
      dsimp only [wt] <;> rw [h1] <;> linarith
  have hwt_sum : ∑ k ∈ Finset.range n, wt k = 1 := by
    have h1 : ∑ k ∈ Finset.range n, wt k =
        (∑ k ∈ Finset.range n, nu n x k) + s * ∑ k ∈ Finset.range n, sigma n x k * nu n x k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [wt]; ring
    rw [h1, sum_nu_eq_one (by omega) hx_inj, sum_sigma_nu_eq_zero hn hx_inj, mul_zero, add_zero]
  let S_pos : Finset ℕ := (Finset.range n).filter (fun k => 0 < wt k)
  have hS_sum : ∑ k ∈ S_pos, wt k = 1 := by
    rw [← hwt_sum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
    simp only [S_pos, Finset.mem_filter, not_and, not_lt] at hnot
    exact le_antisymm (hnot hk) (hwt_nonneg k hk)
  have hS_nonempty : S_pos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hS_sum
    norm_num at hS_sum
  let img : Finset ℝ := S_pos.image x
  have hm_pos : 0 < img.card := Finset.card_pos.mpr (hS_nonempty.image x)
  let emb : Fin img.card ↪o ℝ := img.orderEmbOfFin rfl
  let y : Fin img.card → ℝ := fun j => emb j
  have hy_mono : StrictMono y := emb.strictMono
  have hy_mem : ∀ j, y j ∈ img := fun j => Finset.orderEmbOfFin_mem img rfl j
  have hpre : ∀ j : Fin img.card, ∃ k ∈ S_pos, x k = y j := fun j =>
    Finset.mem_image.mp (hy_mem j)
  let idx : Fin img.card → ℕ := fun j => (hpre j).choose
  have hidx_mem : ∀ j, idx j ∈ S_pos := fun j => (hpre j).choose_spec.1
  have hidx_eq : ∀ j, x (idx j) = y j := fun j => (hpre j).choose_spec.2
  have hidx_bij : ∀ k ∈ S_pos, ∃! j : Fin img.card, idx j = k := by
    intro k hk
    have hxk : x k ∈ img := Finset.mem_image_of_mem x hk
    have hmem_range : x k ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hxk
    obtain ⟨j, hj⟩ := hmem_range
    refine ⟨j, ?_, fun j' hj' => ?_⟩
    · have hk_lt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hj_lt : idx j < n := Finset.mem_range.mp (Finset.mem_filter.mp (hidx_mem j)).1
      exact hx_inj (mem_Iio.mpr hj_lt) (mem_Iio.mpr hk_lt) (by rw [hidx_eq j]; exact hj)
    · apply hy_mono.injective
      rw [← hidx_eq j', ← hidx_eq j, hj']
      have hk_lt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hj_lt : idx j < n := Finset.mem_range.mp (Finset.mem_filter.mp (hidx_mem j)).1
      exact congrArg x (hx_inj (mem_Iio.mpr hj_lt) (mem_Iio.mpr hk_lt)
        (by rw [hidx_eq j]; exact hj)).symm
  let w : Fin img.card → ℝ := fun j => wt (idx j)
  have hw_pos : ∀ j, 0 < w j := fun j => (Finset.mem_filter.mp (hidx_mem j)).2
  have hw_sum : ∑ j, w j = 1 := by
    rw [← hS_sum]
    refine Finset.sum_nbij idx (fun j _ => hidx_mem j) ?_ ?_ (fun j _ => rfl)
    · intro j₁ _ j₂ _ hEq
      exact hy_mono.injective (by rw [← hidx_eq j₁, ← hidx_eq j₂, hEq])
    · intro k hk
      obtain ⟨j, hj, _⟩ := hidx_bij k hk
      exact ⟨j, Finset.mem_univ j, hj⟩
  have hbound := lem_boundary_ge hm_pos hy_mono hw_pos hw_sum hAB t₀ hh
  have hFz_eq : cauchyFin y w ((t₀ : ℂ) + (h : ℂ) * Complex.I) =
      cauchyM n x ((t₀ : ℂ) + (h : ℂ) * Complex.I) +
        (s : ℂ) * cauchyG n x ((t₀ : ℂ) + (h : ℂ) * Complex.I) := by
    unfold cauchyFin cauchyM cauchyG
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsum_filt : ∑ k ∈ S_pos, ((wt k : ℝ) : ℂ) / ((t₀ : ℂ) + (h : ℂ) * Complex.I - (x k : ℂ)) =
        ∑ k ∈ Finset.range n,
          ((nu n x k : ℂ) / ((t₀ : ℂ) + (h : ℂ) * Complex.I - (x k : ℂ)) +
            (s : ℂ) * (((sigma n x k * nu n x k : ℝ) : ℂ) /
              ((t₀ : ℂ) + (h : ℂ) * Complex.I - (x k : ℂ)))) := by
      have hterm : ∀ k, ((wt k : ℝ) : ℂ) / ((t₀ : ℂ) + (h : ℂ) * Complex.I - (x k : ℂ)) =
          (nu n x k : ℂ) / ((t₀ : ℂ) + (h : ℂ) * Complex.I - (x k : ℂ)) +
          (s : ℂ) * (((sigma n x k * nu n x k : ℝ) : ℂ) /
            ((t₀ : ℂ) + (h : ℂ) * Complex.I - (x k : ℂ))) := by
        intro k; dsimp only [wt]; push_cast; ring
      simp_rw [← hterm]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
      simp only [S_pos, Finset.mem_filter, not_and, not_lt] at hnot
      have h0 : wt k = 0 := le_antisymm (hnot hk) (hwt_nonneg k hk)
      simp [h0]
    rw [← hsum_filt]
    refine Finset.sum_nbij idx (fun j _ => hidx_mem j) ?_ ?_ (fun j _ => ?_)
    · intro j₁ _ j₂ _ hEq
      exact hy_mono.injective (by rw [← hidx_eq j₁, ← hidx_eq j₂, hEq])
    · intro k hk
      obtain ⟨j, hj, _⟩ := hidx_bij k hk
      exact ⟨j, Finset.mem_univ j, hj⟩
    · simp only [w, hidx_eq]
  have hFreal_eq : ∀ t : ℝ, cauchyFinReal y w t = mReal n x t + s * gReal n x t := by
    intro t
    unfold cauchyFinReal mReal gReal
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ k, wt k / (t - x k) =
        nu n x k / (t - x k) + s * ((sigma n x k * nu n x k) / (t - x k)) := by
      intro k; dsimp only [wt]; ring
    simp_rw [← hterm]
    have hsum_filt : ∑ k ∈ S_pos, wt k / (t - x k) = ∑ k ∈ Finset.range n, wt k / (t - x k) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
      simp only [S_pos, Finset.mem_filter, not_and, not_lt] at hnot
      have h0 : wt k = 0 := le_antisymm (hnot hk) (hwt_nonneg k hk)
      simp [h0]
    rw [← hsum_filt]
    refine Finset.sum_nbij idx (fun j _ => hidx_mem j) ?_ ?_ (fun j _ => ?_)
    · intro j₁ _ j₂ _ hEq
      exact hy_mono.injective (by rw [← hidx_eq j₁, ← hidx_eq j₂, hEq])
    · intro k hk
      obtain ⟨j, hj, _⟩ := hidx_bij k hk
      exact ⟨j, Finset.mem_univ j, hj⟩
    · simp only [w, hidx_eq]
  -- Compare integrals on the two sets (differ by a finite set of measure zero)
  have hae : {t : ℝ | (∀ j, t ≠ y j) ∧ cauchyFinReal y w t ∈ Icc A B} =ᵐ[volume]
      {t : ℝ | (∀ k < n, t ≠ x k) ∧ mReal n x t + s * gReal n x t ∈ Icc A B} := by
    have hfin : (Set.image x (Finset.range n : Set ℕ)).Finite := (Finset.finite_toSet _).image x
    have hnull : volume (Set.image x (Finset.range n : Set ℕ)) = 0 := hfin.measure_zero volume
    have hae_compl : ∀ᵐ t ∂volume, t ∉ Set.image x (Finset.range n : Set ℕ) := by
      rw [ae_iff]
      convert hnull using 2
      ext t
      simp
    filter_upwards [hae_compl] with t ht
    simp only [hFreal_eq, eq_iff_iff]
    constructor
    · rintro ⟨_, hmem⟩
      refine ⟨fun k hk hEq => ht ⟨k, Finset.mem_range.mpr hk, hEq.symm⟩, hmem⟩
    · rintro ⟨hne, hmem⟩
      refine ⟨fun j hEq => ?_, hmem⟩
      have hj_lt : idx j < n := Finset.mem_range.mp (Finset.mem_filter.mp (hidx_mem j)).1
      exact hne (idx j) hj_lt (hEq.trans (hidx_eq j).symm)
  rw [setIntegral_congr_set hae, hFz_eq] at hbound
  exact hbound

/- Part 5: Truncated Potential, Kernel, Symmetrization, and Main Theorem -/

/-- Truncated potential $H_\eta(t) = \frac{2}{\pi} \int_\eta^1 \frac{\gamma_s(t)}{s}\,ds$. -/
noncomputable def H_eta (n : ℕ) (x : ℕ → ℝ) (η t : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ s in Icc η 1, gammaS n x s t / s

lemma integral_inv_sq_add_sq_le {r η : ℝ} (hr : 0 < r) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∫ s in Icc η 1, (r ^ 2 + s ^ 2)⁻¹ ≤ Real.pi / (2 * r) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hη1]
  have hderiv : ∀ s ∈ Set.uIcc η 1,
      HasDerivAt (fun s => (1 / r) * Real.arctan (s / r)) ((r ^ 2 + s ^ 2)⁻¹) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ => u / r) (1 / r) s := by
      simpa using (hasDerivAt_id s).div_const r
    have h2 : HasDerivAt (fun u : ℝ => Real.arctan (u / r))
        ((1 + (s / r) ^ 2)⁻¹ * (1 / r)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan (s / r)).comp s h1
    have h3 := h2.const_mul (1 / r)
    have heq : (1 / r) * ((1 + (s / r) ^ 2)⁻¹ * (1 / r)) = (r ^ 2 + s ^ 2)⁻¹ := by
      have hr0 : r ≠ 0 := hr.ne'
      have hden1 : r ^ 2 + s ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + (s / r) ^ 2 ≠ 0 := by positivity
      field_simp [hr0, hden1, hden2]
    rwa [heq] at h3
  have hcont : Continuous (fun s : ℝ => (r ^ 2 + s ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun s => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable η 1)]
  have h1 : Real.arctan (1 / r) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have h2 : 0 ≤ Real.arctan (η / r) := Real.arctan_nonneg.mpr (by positivity)
  have h3 : (1 / r) * Real.arctan (1 / r) ≤ (1 / r) * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left h1.le (by positivity)
  have h4 : 0 ≤ (1 / r) * Real.arctan (η / r) := mul_nonneg (by positivity) h2
  have h5 : (1 / r) * (Real.pi / 2) = Real.pi / (2 * r) := by ring
  linarith

lemma H_eta_le_Hfunc {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : InjOn x (Iio n))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {t : ℝ} (ht : ∀ k < n, t ≠ x k) :
    H_eta n x η t ≤ Hfunc n x t := by
  unfold H_eta Hfunc
  have hcongr : ∫ s in Icc η 1, gammaS n x s t / s =
      ∫ s in Icc η 1, ∑ k ∈ Finset.range n, nu n x k * ((t - x k) ^ 2 + s ^ 2)⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    have hs0 : s ≠ 0 := (lt_of_lt_of_le hη0 hs.1).ne'
    unfold gammaS
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hs0]
  rw [hcongr, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [integral_const_mul]
    have hr : 0 < |t - x k| := abs_pos.mpr (sub_ne_zero.mpr (ht k hk_lt))
    have hsq : ∀ s : ℝ, ((t - x k) ^ 2 + s ^ 2)⁻¹ = (|t - x k| ^ 2 + s ^ 2)⁻¹ := fun s => by
      rw [sq_abs]
    simp_rw [hsq]
    have hint := integral_inv_sq_add_sq_le hr hη0 hη1
    have hnu : 0 ≤ nu n x k := nu_nonneg hn hx hk_lt
    have hmul : (2 / Real.pi) * (nu n x k * ∫ s in Icc η 1, (|t - x k| ^ 2 + s ^ 2)⁻¹) ≤
        (2 / Real.pi) * (nu n x k * (Real.pi / (2 * |t - x k|))) := by
      gcongr
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : (2 / Real.pi) * (nu n x k * (Real.pi / (2 * |t - x k|))) =
        nu n x k / |t - x k| := by
      field_simp [hpi, hr.ne']
    linarith
  · intro k _
    have hcont : ContinuousOn (fun s : ℝ => nu n x k * ((t - x k) ^ 2 + s ^ 2)⁻¹) (Icc η 1) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_)
      have hs_pos : 0 < s := lt_of_lt_of_le hη0 hs.1
      positivity
    exact hcont.integrableOn_Icc

lemma H_eta_comp {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : InjOn x (Iio n))
    {η : ℝ} (hη0 : 0 < η) (t y : ℝ) :
    H_eta n x η t ≤ (1 + |t - y| / η) ^ 2 * H_eta n x η y := by
  unfold H_eta
  have hmul_comm : (1 + |t - y| / η) ^ 2 * ((2 / Real.pi) * ∫ s in Icc η 1, gammaS n x s y / s) =
      (2 / Real.pi) * ∫ s in Icc η 1, (1 + |t - y| / η) ^ 2 * (gammaS n x s y / s) := by
    rw [integral_const_mul]; ring
  rw [hmul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint_fn : ∀ w : ℝ, IntegrableOn (fun s => gammaS n x s w / s) (Icc η 1) := fun w => by
    have hcont : ContinuousOn (fun s => gammaS n x s w / s) (Icc η 1) := by
      unfold gammaS
      refine (continuousOn_finsetSum _ fun k _ => ?_).div continuousOn_id
        (fun s hs => (lt_of_lt_of_le hη0 hs.1).ne')
      refine (continuousOn_const.mul continuousOn_id).div (by fun_prop) fun s hs => ?_
      have hs_pos : 0 < s := lt_of_lt_of_le hη0 hs.1
      positivity
    exact hcont.integrableOn_Icc
  refine setIntegral_mono_on (hint_fn t) ((hint_fn y).const_mul _) measurableSet_Icc fun s hs => ?_
  have hs_pos : 0 < s := lt_of_lt_of_le hη0 hs.1
  have hs_ne : s ≠ 0 := hs_pos.ne'
  unfold gammaS
  rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hnu : 0 ≤ nu n x k := nu_nonneg hn hx (Finset.mem_range.mp hk)
  have ht_eq : nu n x k * s / ((t - x k) ^ 2 + s ^ 2) / s =
      nu n x k / ((t - x k) ^ 2 + s ^ 2) := by field_simp [hs_ne]
  have hy_eq : nu n x k * s / ((y - x k) ^ 2 + s ^ 2) / s =
      nu n x k / ((y - x k) ^ 2 + s ^ 2) := by field_simp [hs_ne]
  rw [ht_eq, hy_eq]
  have hd_le : |t - y| / s ≤ |t - y| / η :=
    div_le_div_of_nonneg_left (abs_nonneg _) hη0 hs.1
  have hsq_le : (1 + |t - y| / s) ^ 2 ≤ (1 + |t - y| / η) ^ 2 := by
    nlinarith [div_nonneg (abs_nonneg (t - y)) hs_pos.le]
  set u : ℝ := |t - x k|
  set d : ℝ := |t - y|
  have hy_tri : |y - x k| ≤ u + d := by
    have : y - x k = (t - x k) + (y - t) := by ring
    rw [this]
    calc |(t - x k) + (y - t)| ≤ |t - x k| + |y - t| := abs_add_le _ _
      _ = u + d := by rw [abs_sub_comm y t]
  have hy_sq : (y - x k) ^ 2 ≤ (u + d) ^ 2 := by
    rw [← sq_abs (y - x k)]
    nlinarith [abs_nonneg (y - x k)]
  have hident : (s + d) ^ 2 * (u ^ 2 + s ^ 2) - s ^ 2 * ((u + d) ^ 2 + s ^ 2) =
      2 * s * d * (u - s) ^ 2 + 2 * s ^ 2 * d * u + d ^ 2 * u ^ 2 := by ring
  have hpoly : s ^ 2 * ((y - x k) ^ 2 + s ^ 2) ≤ (s + d) ^ 2 * ((t - x k) ^ 2 + s ^ 2) := by
    have hu_sq : u ^ 2 = (t - x k) ^ 2 := sq_abs _
    have hnonneg : 0 ≤ 2 * s * d * (u - s) ^ 2 + 2 * s ^ 2 * d * u + d ^ 2 * u ^ 2 := by
      have hu0 : 0 ≤ u := abs_nonneg _
      have hd0 : 0 ≤ d := abs_nonneg _
      positivity
    nlinarith [hy_sq, hident, hu_sq, hnonneg]
  have hratio : (y - x k) ^ 2 + s ^ 2 ≤ (1 + d / s) ^ 2 * ((t - x k) ^ 2 + s ^ 2) := by
    have h1 : (1 + d / s) ^ 2 = (s + d) ^ 2 / s ^ 2 := by field_simp [hs_ne]
    rw [h1, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hs_pos)]
    linarith
  have hratio2 : (y - x k) ^ 2 + s ^ 2 ≤ (1 + d / η) ^ 2 * ((t - x k) ^ 2 + s ^ 2) :=
    le_trans hratio (mul_le_mul_of_nonneg_right hsq_le (by positivity))
  have hdt : 0 < (t - x k) ^ 2 + s ^ 2 := by positivity
  have hdy : 0 < (y - x k) ^ 2 + s ^ 2 := by positivity
  have hinv : ((t - x k) ^ 2 + s ^ 2)⁻¹ ≤ (1 + d / η) ^ 2 * ((y - x k) ^ 2 + s ^ 2)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hdt]
    have h1 : 1 ≤ (1 + d / η) ^ 2 * ((t - x k) ^ 2 + s ^ 2) / ((y - x k) ^ 2 + s ^ 2) :=
      (one_le_div hdy).mpr hratio2
    have h2 : (1 + d / η) ^ 2 * ((y - x k) ^ 2 + s ^ 2)⁻¹ * ((t - x k) ^ 2 + s ^ 2) =
        (1 + d / η) ^ 2 * ((t - x k) ^ 2 + s ^ 2) / ((y - x k) ^ 2 + s ^ 2) := by ring
    linarith
  calc nu n x k / ((t - x k) ^ 2 + s ^ 2)
      = nu n x k * ((t - x k) ^ 2 + s ^ 2)⁻¹ := div_eq_mul_inv _ _
    _ ≤ nu n x k * ((1 + d / η) ^ 2 * ((y - x k) ^ 2 + s ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hinv hnu
    _ = (1 + d / η) ^ 2 * (nu n x k / ((y - x k) ^ 2 + s ^ 2)) := by ring

lemma integral_inv_Icc {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∫ s in Icc η 1, (1 / s) = -Real.log η := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hη1]
  have hderiv : ∀ s ∈ Set.uIcc η 1, HasDerivAt Real.log (1 / s) s := by
    intro s hs
    rw [Set.uIcc_of_le hη1] at hs
    have hs0 : s ≠ 0 := (lt_of_lt_of_le hη0 hs.1).ne'
    simpa [one_div] using Real.hasDerivAt_log hs0
  have hcont : ContinuousOn (fun s : ℝ => 1 / s) (Set.uIcc η 1) := by
    rw [Set.uIcc_of_le hη1]
    exact continuousOn_const.div continuousOn_id fun s hs => (lt_of_lt_of_le hη0 hs.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable),
    Real.log_one, zero_sub]

/-- Averaged Poisson kernel $k_n(t) = \frac{1}{b \log n} \int_\eta^1 \frac{p_{s-h}(t)}{s}\,ds$. -/
noncomputable def kKernel (b : ℝ) (n : ℕ) (h η : ℝ) (t : ℝ) : ℝ :=
  (1 / (b * Real.log n)) * ∫ s in Icc η 1, poissonKernel (s - h) t / s

lemma kKernel_nonneg {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n)
    {h η : ℝ} (hhs : h < η) (hη0 : 0 < η) (t : ℝ) :
    0 ≤ kKernel b n h η t := by
  unfold kKernel
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun s hs => ?_)
  have hs_pos : 0 < s := lt_of_lt_of_le hη0 hs.1
  have hsh : 0 < s - h := by linarith [hs.1]
  exact div_nonneg (poissonKernel_nonneg hsh t) hs_pos.le

lemma kKernel_neg (b : ℝ) (n : ℕ) (h η t : ℝ) :
    kKernel b n h η (-t) = kKernel b n h η t := by
  unfold kKernel
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  rw [poissonKernel_neg]

lemma kKernel_measurable (b : ℝ) (n : ℕ) (h η : ℝ) :
    Measurable (kKernel b n h η) := by
  unfold kKernel
  have hjoint : Measurable (fun p : ℝ × ℝ => poissonKernel (p.2 - h) p.1 / p.2) := by
    unfold poissonKernel
    refine ((measurable_snd.sub measurable_const).div
      (measurable_const.mul ((measurable_fst.pow_const 2).add
        ((measurable_snd.sub measurable_const).pow_const 2)))).div measurable_snd
  exact measurable_const.mul hjoint.stronglyMeasurable.integral_prod_right'.measurable

lemma poissonKernel_div_prod_integrable {h η : ℝ} (hη0 : 0 < η) (hhη : h < η) (_hη1 : η ≤ 1) :
    Integrable (fun p : ℝ × ℝ => poissonKernel (p.1 - h) p.2 / p.1)
      ((volume.restrict (Icc η 1)).prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => poissonKernel (p.1 - h) p.2 / p.1)
      ((volume.restrict (Icc η 1)).prod volume) := by
    unfold poissonKernel
    exact (((measurable_fst.sub measurable_const).div
      (measurable_const.mul ((measurable_snd.pow_const 2).add
        ((measurable_fst.sub measurable_const).pow_const 2)))).div measurable_fst).aestronglyMeasurable
  rw [MeasureTheory.integrable_prod_iff hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (poissonKernel_integrable (by linarith [hs.1])).div_const s
  · have hcont : ContinuousOn (fun s : ℝ => 1 / s) (Icc η 1) :=
      continuousOn_const.div continuousOn_id fun s hs => (lt_of_lt_of_le hη0 hs.1).ne'
    refine hcont.integrableOn_Icc.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hη0 hs.1
    have hsh : 0 < s - h := by linarith [hs.1]
    have hnorm : ∀ t : ℝ, ‖poissonKernel (s - h) t / s‖ = poissonKernel (s - h) t / s := fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (poissonKernel_nonneg hsh t) hs_pos.le)]
    simp_rw [hnorm]
    rw [integral_div, integral_poissonKernel hsh]

lemma kKernel_integrable {b : ℝ} {n : ℕ} {h η : ℝ} (hη0 : 0 < η) (hhη : h < η) (hη1 : η ≤ 1) :
    Integrable (kKernel b n h η) := by
  unfold kKernel
  exact (poissonKernel_div_prod_integrable hη0 hhη hη1).integral_prod_right.const_mul _

lemma integral_kKernel {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n)
    {h η : ℝ} (hhη : h < η) (hη_eq : η = (n : ℝ) ^ (-b)) :
    ∫ t, kKernel b n h η t = 1 := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hη0 : 0 < η := by rw [hη_eq]; exact Real.rpow_pos_of_pos hn0 (-b)
  have hη1 : η ≤ 1 := by
    rw [hη_eq]
    exact (Real.rpow_lt_one_of_one_lt_of_neg hn1 (neg_lt_zero.mpr hb)).le
  unfold kKernel
  rw [integral_const_mul, ← MeasureTheory.integral_integral_swap (poissonKernel_div_prod_integrable hη0 hhη hη1)]
  have hinner : ∫ s in Icc η 1, ∫ t, poissonKernel (s - h) t / s = ∫ s in Icc η 1, 1 / s := by
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [integral_div, integral_poissonKernel (by linarith [hs.1])]
  rw [hinner, integral_inv_Icc hη0 hη1]
  have hlog_eq : -Real.log η = b * Real.log n := by
    rw [hη_eq, Real.log_rpow hn0]
    ring
  rw [hlog_eq]
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hne : b * Real.log n ≠ 0 := (mul_pos hb hlog_pos).ne'
  field_simp [hne]

lemma kKernel_tail_le {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n)
    {h η : ℝ} (hh0 : 0 < h) (hhη : h < η) (hη1 : η ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in {t : ℝ | δ < |t|}, kKernel b n h η t ≤ 2 / (Real.pi * δ * b * Real.log n) := by
  have hη0 : 0 < η := lt_trans hh0 hhη
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  unfold kKernel
  rw [integral_const_mul]
  set S : Set ℝ := {t : ℝ | δ < |t|}
  have hprod_S : Integrable (fun p : ℝ × ℝ => poissonKernel (p.1 - h) p.2 / p.1)
      ((volume.restrict (Icc η 1)).prod (volume.restrict S)) := by
    have hfull := poissonKernel_div_prod_integrable hη0 hhη hη1
    exact hfull.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [← MeasureTheory.integral_integral_swap hprod_S]
  have hstep : ∫ s in Icc η 1, ∫ t in S, poissonKernel (s - h) t / s ≤ 2 / (Real.pi * δ) := by
    have hinner_le : ∀ s ∈ Icc η 1,
        ∫ t in S, poissonKernel (s - h) t / s ≤ 2 / (Real.pi * δ) := by
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hη0 hs.1
      have hsh : 0 < s - h := by linarith [hs.1]
      rw [integral_div]
      have htail := integral_poissonKernel_tail_le hsh hδ
      calc (∫ t in S, poissonKernel (s - h) t) / s
          ≤ (2 * (s - h) / (Real.pi * δ)) / s := div_le_div_of_nonneg_right htail hs_pos.le
        _ ≤ (2 * s / (Real.pi * δ)) / s := by
            gcongr
            linarith
        _ = 2 / (Real.pi * δ) := by
            have hs0 : s ≠ 0 := hs_pos.ne'
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [hs0, hpi, hδ.ne']
    have hint_lhs : IntegrableOn (fun s => ∫ t in S, poissonKernel (s - h) t / s) (Icc η 1) :=
      hprod_S.integral_prod_left
    calc ∫ s in Icc η 1, ∫ t in S, poissonKernel (s - h) t / s
        ≤ ∫ _ in Icc η 1, (2 / (Real.pi * δ)) :=
          setIntegral_mono_on hint_lhs (integrableOn_const measure_Icc_lt_top.ne)
            measurableSet_Icc hinner_le
      _ = (1 - η) * (2 / (Real.pi * δ)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
      _ ≤ 1 * (2 / (Real.pi * δ)) := by
          have : 0 ≤ 2 / (Real.pi * δ) := by positivity
          nlinarith
      _ = 2 / (Real.pi * δ) := one_mul _
  calc (1 / (b * Real.log n)) * ∫ s in Icc η 1, ∫ t in S, poissonKernel (s - h) t / s
      ≤ (1 / (b * Real.log n)) * (2 / (Real.pi * δ)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = 2 / (Real.pi * δ * b * Real.log n) := by ring

lemma gammaS_le_inv {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : InjOn x (Iio n))
    {h : ℝ} (hh : 0 < h) (y : ℝ) : gammaS n x h y ≤ 1 / h := by
  unfold gammaS
  calc ∑ k ∈ Finset.range n, nu n x k * h / ((y - x k) ^ 2 + h ^ 2)
      ≤ ∑ k ∈ Finset.range n, nu n x k / h := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hnu := nu_nonneg hn hx (Finset.mem_range.mp hk)
        have hden : h ^ 2 ≤ (y - x k) ^ 2 + h ^ 2 := by nlinarith
        calc nu n x k * h / ((y - x k) ^ 2 + h ^ 2)
            ≤ nu n x k * h / h ^ 2 := by gcongr
          _ = nu n x k / h := by field_simp [hh.ne']
    _ = 1 / h := by rw [← Finset.sum_div, sum_nu_eq_one hn hx]

lemma H_eta_eq_conv {n : ℕ} (hn : 2 ≤ n) {x : ℕ → ℝ} (hx : InjOn x (Iio n))
    {b h η : ℝ} (hb : 0 < b) (hh0 : 0 < h) (hhη : h < η) (_hη1 : η ≤ 1) (t : ℝ) :
    H_eta n x η t = (2 * b / Real.pi) * Real.log n *
      ∫ y, kKernel b n h η (t - y) * gammaS n x h y := by
  have hη0 : 0 < η := lt_trans hh0 hhη
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hF_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => (poissonKernel (p.1 - h) (t - p.2) / p.1) * gammaS n x h p.2)
      ((volume.restrict (Icc η 1)).prod volume) := by
    have hm1 : Measurable (fun p : ℝ × ℝ => poissonKernel (p.1 - h) (t - p.2) / p.1) := by
      unfold poissonKernel
      exact (((measurable_fst.sub measurable_const).div
        (measurable_const.mul (((measurable_const.sub measurable_snd).pow_const 2).add
          ((measurable_fst.sub measurable_const).pow_const 2)))).div measurable_fst)
    have hm2 : Measurable (fun p : ℝ × ℝ => gammaS n x h p.2) :=
      (gammaS_continuous x hh0).measurable.comp measurable_snd
    exact (hm1.mul hm2).aestronglyMeasurable
  have hF_int : Integrable
      (fun p : ℝ × ℝ => (poissonKernel (p.1 - h) (t - p.2) / p.1) * gammaS n x h p.2)
      ((volume.restrict (Icc η 1)).prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hsh : 0 < s - h := by linarith [hs.1]
      have hs_pos : 0 < s := lt_of_lt_of_le hη0 hs.1
      have hint_p : Integrable (fun y => poissonKernel (s - h) (t - y)) := by
        have heq : (fun y => poissonKernel (s - h) (t - y)) =
            (fun y => poissonKernel (s - h) (y - t)) := by
          ext y; rw [← poissonKernel_neg, neg_sub]
        rw [heq]
        exact (poissonKernel_integrable hsh).comp_sub_right t
      refine ((hint_p.div_const s).mul_const (1 / h)).mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact (((poissonKernel_continuous hsh).comp (continuous_const.sub continuous_id)).div_const s
          |>.mul (gammaS_continuous x hh0)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
            (div_nonneg (poissonKernel_nonneg hsh _) hs_pos.le)
            (gammaS_pos (by omega) hx hh0 y).le)]
        exact mul_le_mul_of_nonneg_left (gammaS_le_inv (by omega) hx hh0 y)
          (div_nonneg (poissonKernel_nonneg hsh _) hs_pos.le)
    · have hcont : ContinuousOn (fun s : ℝ => (1 / s) * (1 / h)) (Icc η 1) :=
        (continuousOn_const.div continuousOn_id fun s hs =>
          (lt_of_lt_of_le hη0 hs.1).ne').mul continuousOn_const
      refine hcont.integrableOn_Icc.mono' ?_ ?_
      · have hsm : StronglyMeasurable
            (fun p : ℝ × ℝ => ‖(poissonKernel (p.1 - h) (t - p.2) / p.1) * gammaS n x h p.2‖) := by
          have hm1 : Measurable (fun p : ℝ × ℝ => poissonKernel (p.1 - h) (t - p.2) / p.1) := by
            unfold poissonKernel
            exact (((measurable_fst.sub measurable_const).div
              (measurable_const.mul (((measurable_const.sub measurable_snd).pow_const 2).add
                ((measurable_fst.sub measurable_const).pow_const 2)))).div measurable_fst)
          have hm2 : Measurable (fun p : ℝ × ℝ => gammaS n x h p.2) :=
            (gammaS_continuous x hh0).measurable.comp measurable_snd
          exact (hm1.mul hm2).norm.stronglyMeasurable
        exact hsm.integral_prod_right'.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hsh : 0 < s - h := by linarith [hs.1]
        have hs_pos : 0 < s := lt_of_lt_of_le hη0 hs.1
        have hnn : ∀ y : ℝ, 0 ≤ (poissonKernel (s - h) (t - y) / s) * gammaS n x h y := fun y =>
          mul_nonneg (div_nonneg (poissonKernel_nonneg hsh _) hs_pos.le)
            (gammaS_pos (by omega) hx hh0 y).le
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
        have hpt : ∀ y : ℝ, ‖(poissonKernel (s - h) (t - y) / s) * gammaS n x h y‖ ≤
            (poissonKernel (s - h) (t - y) / s) * (1 / h) := fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hnn y)]
          exact mul_le_mul_of_nonneg_left (gammaS_le_inv (by omega) hx hh0 y)
            (div_nonneg (poissonKernel_nonneg hsh _) hs_pos.le)
        have hint_p : Integrable (fun y => poissonKernel (s - h) (t - y)) := by
          have heq : (fun y => poissonKernel (s - h) (t - y)) =
              (fun y => poissonKernel (s - h) (y - t)) := by
            ext y; rw [← poissonKernel_neg, neg_sub]
          rw [heq]
          exact (poissonKernel_integrable hsh).comp_sub_right t
        have hint_dom : Integrable (fun y => (poissonKernel (s - h) (t - y) / s) * (1 / h)) :=
          (hint_p.div_const s).mul_const (1 / h)
        have hint_lhs : Integrable (fun y => ‖(poissonKernel (s - h) (t - y) / s) * gammaS n x h y‖) := by
          refine hint_dom.mono' ?_ (Eventually.of_forall fun y => ?_)
          · exact (((poissonKernel_continuous hsh).comp (continuous_const.sub continuous_id)).div_const s
              |>.mul (gammaS_continuous x hh0)).norm.aestronglyMeasurable
          · rw [norm_norm]; exact hpt y
        calc ∫ y, ‖(poissonKernel (s - h) (t - y) / s) * gammaS n x h y‖
            ≤ ∫ y, (poissonKernel (s - h) (t - y) / s) * (1 / h) := integral_mono hint_lhs hint_dom hpt
          _ = (1 / s) * (1 / h) := by
              rw [integral_mul_const, integral_div, integral_poissonKernel_sub hsh t]
  unfold H_eta
  have h1 : ∫ s in Icc η 1, gammaS n x s t / s =
      ∫ s in Icc η 1, ∫ y, (poissonKernel (s - h) (t - y) / s) * gammaS n x h y := by
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [gammaS_semigroup x hh0 (by linarith [hs.1]) t, ← integral_div]
    congr 1; ext y; ring
  rw [h1, MeasureTheory.integral_integral_swap hF_int]
  have h2 : ∀ y : ℝ, (∫ s in Icc η 1, (poissonKernel (s - h) (t - y) / s) * gammaS n x h y) =
      (b * Real.log n) * (kKernel b n h η (t - y) * gammaS n x h y) := by
    intro y
    rw [integral_mul_const]
    unfold kKernel
    have hne : b * Real.log n ≠ 0 := (mul_pos hb hlog_pos).ne'
    field_simp [hne]
  simp_rw [h2]
  rw [integral_const_mul]
  ring

lemma cancel_error_tendsto {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun n : ℕ =>
      (4 + ((n : ℝ) ^ (-a)) ^ 2) /
        (((n : ℝ) ^ (-a)) ^ 2 * Real.sinh ((n - 1 : ℝ) * (n : ℝ) ^ (-a) / 2)))
      atTop (nhds 0) := by
  have h1ma : 0 < 1 - a := sub_pos.mpr ha1
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * a + 1) / (1 - a))
  have hm_ineq : 2 * a + 1 < (m : ℝ) * (1 - a) := (div_lt_iff₀ h1ma).mp hm
  have hu_top : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - a) / 4) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num)
      ((tendsto_rpow_atTop h1ma).comp tendsto_natCast_atTop_atTop)
  have hu_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) ^ (1 - a) / 4 :=
    hu_top.eventually (eventually_ge_atTop 1)
  set C : ℝ := 5 * (4 ^ (m + 1) * (m.factorial : ℝ))
  have hC_tend : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  refine squeeze_zero' ?_ ?_ hC_tend
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hhn : 0 < (n : ℝ) ^ (-a) := Real.rpow_pos_of_pos hn0 (-a)
    have hnm1 : (0 : ℝ) < (n - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsinh : 0 < Real.sinh ((n - 1 : ℝ) * (n : ℝ) ^ (-a) / 2) :=
      Real.sinh_pos_iff.mpr (by positivity)
    positivity
  · filter_upwards [eventually_ge_atTop 2, hu_ge1] with n hn hu1
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hhn_pos : 0 < (n : ℝ) ^ (-a) := Real.rpow_pos_of_pos hn0 (-a)
    have hhn_le1 : (n : ℝ) ^ (-a) ≤ 1 :=
      (Real.rpow_lt_one_of_one_lt_of_neg hn1 (neg_lt_zero.mpr ha0)).le
    have hnum_le : 4 + ((n : ℝ) ^ (-a)) ^ 2 ≤ 5 := by nlinarith
    set u : ℝ := (n : ℝ) ^ (1 - a) / 4
    have hu_le_arg : u ≤ (n - 1 : ℝ) * (n : ℝ) ^ (-a) / 2 := by
      have hhalf : (n : ℝ) / 2 ≤ (n - 1 : ℝ) := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hrpow : (n : ℝ) ^ (1 - a) = (n : ℝ) * (n : ℝ) ^ (-a) := by
        rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one]
      dsimp only [u]
      rw [hrpow]
      nlinarith
    have hsinh_ge1 : Real.exp u / 4 ≤ Real.sinh u := by
      rw [Real.sinh_eq]
      have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexpu : 2 ≤ Real.exp u := le_trans hexp1 (Real.exp_le_exp.mpr hu1)
      have hexpneg : Real.exp (-u) ≤ Real.exp u / 2 := by
        rw [Real.exp_neg]
        have h1 : (Real.exp u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        linarith
      linarith
    have hpow_le : u ^ m / (m.factorial : ℝ) ≤ Real.exp u :=
      Real.pow_div_factorial_le_exp u (by linarith) m
    have hsinh_ge : u ^ m / (4 * (m.factorial : ℝ)) ≤
        Real.sinh ((n - 1 : ℝ) * (n : ℝ) ^ (-a) / 2) := by
      calc u ^ m / (4 * (m.factorial : ℝ))
          = (u ^ m / (m.factorial : ℝ)) / 4 := by ring
        _ ≤ Real.exp u / 4 := div_le_div_of_nonneg_right hpow_le (by norm_num)
        _ ≤ Real.sinh u := hsinh_ge1
        _ ≤ Real.sinh ((n - 1 : ℝ) * (n : ℝ) ^ (-a) / 2) :=
            Real.sinh_strictMono.monotone hu_le_arg
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hu_pow_eq : ((n : ℝ) ^ (-a)) ^ 2 * (u ^ m / (4 * (m.factorial : ℝ))) =
        (n : ℝ) ^ ((m : ℝ) * (1 - a) - 2 * a) / (4 ^ (m + 1) * (m.factorial : ℝ)) := by
      have h1 : ((n : ℝ) ^ (-a)) ^ 2 = (n : ℝ) ^ (-2 * a) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-a)) 2, ← Real.rpow_mul hn0.le]
        congr 1; ring
      have h2 : u ^ m = (n : ℝ) ^ ((m : ℝ) * (1 - a)) / 4 ^ m := by
        dsimp only [u]
        rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 - a)) m, ← Real.rpow_mul hn0.le]
        congr 1; congr 1; ring
      rw [h1, h2]
      have h3 : (n : ℝ) ^ (-2 * a) * (n : ℝ) ^ ((m : ℝ) * (1 - a)) =
          (n : ℝ) ^ ((m : ℝ) * (1 - a) - 2 * a) := by
        rw [← Real.rpow_add hn0]; congr 1; ring
      calc (n : ℝ) ^ (-2 * a) * ((n : ℝ) ^ ((m : ℝ) * (1 - a)) / 4 ^ m / (4 * ↑m.factorial))
          = ((n : ℝ) ^ (-2 * a) * (n : ℝ) ^ ((m : ℝ) * (1 - a))) / (4 ^ m * 4 * ↑m.factorial) := by ring
        _ = (n : ℝ) ^ ((m : ℝ) * (1 - a) - 2 * a) / (4 ^ (m + 1) * ↑m.factorial) := by
            rw [h3, pow_succ]
    have hpow_ge_n : (n : ℝ) ≤ (n : ℝ) ^ ((m : ℝ) * (1 - a) - 2 * a) := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ ((m : ℝ) * (1 - a) - 2 * a) :=
            Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith)
    have hden_ge : (n : ℝ) / (4 ^ (m + 1) * (m.factorial : ℝ)) ≤
        ((n : ℝ) ^ (-a)) ^ 2 * Real.sinh ((n - 1 : ℝ) * (n : ℝ) ^ (-a) / 2) := by
      calc (n : ℝ) / (4 ^ (m + 1) * (m.factorial : ℝ))
          ≤ (n : ℝ) ^ ((m : ℝ) * (1 - a) - 2 * a) / (4 ^ (m + 1) * (m.factorial : ℝ)) :=
            div_le_div_of_nonneg_right hpow_ge_n (by positivity)
        _ = ((n : ℝ) ^ (-a)) ^ 2 * (u ^ m / (4 * (m.factorial : ℝ))) := hu_pow_eq.symm
        _ ≤ ((n : ℝ) ^ (-a)) ^ 2 * Real.sinh ((n - 1 : ℝ) * (n : ℝ) ^ (-a) / 2) :=
            mul_le_mul_of_nonneg_left hsinh_ge (by positivity)
    have hden_pos : 0 < (n : ℝ) / (4 ^ (m + 1) * (m.factorial : ℝ)) := by positivity
    calc (4 + ((n : ℝ) ^ (-a)) ^ 2) /
          (((n : ℝ) ^ (-a)) ^ 2 * Real.sinh ((n - 1 : ℝ) * (n : ℝ) ^ (-a) / 2))
        ≤ 5 / ((n : ℝ) / (4 ^ (m + 1) * (m.factorial : ℝ))) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
      _ = C / (n : ℝ) := by
          dsimp only [C]
          field_simp [hn0.ne', hfac_pos.ne']

lemma setIntegral_union_add_inter_self {s t : Set ℝ} {f : ℝ → ℝ}
    (ht : MeasurableSet t) (hfs : IntegrableOn f s) (hft : IntegrableOn f t) :
    (∫ x in s ∪ t, f x) + (∫ x in s ∩ t, f x) = (∫ x in s, f x) + (∫ x in t, f x) := by
  have h1 : IntegrableOn f (s ∪ t) := hfs.union hft
  have h2 : IntegrableOn f (s ∩ t) := hfs.mono_set Set.inter_subset_left
  rw [← integral_add_measure h1 h2, Measure.restrict_union_add_inter s ht,
    integral_add_measure hfs hft]

lemma lem_pointwise_En {n : ℕ} (hn2 : 2 ≤ n) {x : ℕ → ℝ}
    (hx_mem : ∀ k, x k ∈ Icc (-1 : ℝ) 1) (hx_inj : Function.Injective x)
    {E En : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Ioo (-1 : ℝ) 1)
    {c : ℝ} (hc0 : 0 < c) (hE_le : ∀ y ∈ E, Erdos1132.lebesgueFunction n x y ≤ c * Real.log n)
    {b h η K R pK qK δ : ℝ} (hb0 : 0 < b) (hh_pos : 0 < h) (hh1 : h ≤ 1)
    (hhη : h < η) (hη1 : η ≤ 1) (hK_gt1 : 1 < K) (hR_pos : 0 < R)
    (hqK_eq : qK = 2 * pK - 1) (hR_bound : 2 / (Real.pi * R) < qK / 8)
    (hδ_eq : δ = (4 + h ^ 2) / (h ^ 2 * Real.sinh ((n - 1 : ℝ) * h / 2)))
    (hδ_lt : δ < 1 / 2)
    (harc_ge : pK - qK / 4 ≤ (2 / Real.pi) * Real.arctan ((K - δ) / (1 + δ)))
    {t : ℝ} (ht_E : t ∈ E) (ht_compl : ∫ y in Eᶜ, poissonKernel h (t - y) < qK / 8) :
    ∫ y in En, kKernel b n h η (t - y) * (gammaS n x h y / gammaS n x h t) ≤
      (Real.pi * c * K / (2 * b)) * (1 + R * (h / η)) ^ 2 := by
  have hn_pos : 0 < n := by omega
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hη0 : 0 < η := lt_trans hh_pos hhη
  have hK_pos : 0 < K := by linarith
  have ht_Icc : t ∈ Icc (-1 : ℝ) 1 := ⟨(hE_sub ht_E).1.le, (hE_sub ht_E).2.le⟩
  set z : ℂ := (t : ℂ) + (h : ℂ) * Complex.I
  set M : ℂ := cauchyM n x z
  set G : ℂ := cauchyG n x z
  set γ : ℝ := gammaS n x h t
  have hγ_pos : 0 < γ := gammaS_pos hn_pos hx_inj.injOn hh_pos t
  have hM_im : -M.im = γ := (gammaS_eq_neg_im_cauchyM n x h t).symm
  have hcancel : ‖G‖ / γ ≤ δ := by
    have hc := lem_cancellation hn2 (fun k _ => hx_mem k) hx_inj.injOn hh_pos hh1 ht_Icc
    simpa [hδ_eq, G, γ, z] using hc
  have hG_norm : ‖G‖ ≤ δ * γ := (div_le_iff₀ hγ_pos).mp hcancel
  have hG_re : |G.re| ≤ δ * γ := le_trans (Complex.abs_re_le_norm G) hG_norm
  have hG_im : |G.im| ≤ δ * γ := le_trans (Complex.abs_im_le_norm G) hG_norm
  set At : ℝ := M.re - K * γ
  set Bt : ℝ := M.re + K * γ
  have hAtBt : At < Bt := by
    dsimp only [At, Bt]
    have : 0 < K * γ := mul_pos hK_pos hγ_pos
    linarith
  have hS_bound : ∀ s : ℝ, s = 1 ∨ s = -1 →
      pK - qK / 4 ≤ ∫ y in {y : ℝ | (∀ k < n, y ≠ x k) ∧ mReal n x y + s * gReal n x y ∈ Icc At Bt},
        poissonKernel h (t - y) := by
    intro s hs
    have hlem := lem_boundary_m_pm_g hn2 hx_inj.injOn hs hAtBt t hh_pos
    set Fz : ℂ := M + (s : ℂ) * G
    have hFz_re : Fz.re = M.re + s * G.re := by
      dsimp only [Fz]
      simp [Complex.add_re, Complex.mul_re]
    have hFz_im : -Fz.im = γ - s * G.im := by
      dsimp only [Fz]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      linarith [hM_im]
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have h_sGre : |s * G.re| ≤ δ * γ := by rw [abs_mul, hs_abs, one_mul]; exact hG_re
    have h_sGim : |s * G.im| ≤ δ * γ := by rw [abs_mul, hs_abs, one_mul]; exact hG_im
    have hden_pos : 0 < -Fz.im := by
      have h1 := (abs_le.mp h_sGim).2
      have h2 : δ * γ < (1 / 2) * γ := mul_lt_mul_of_pos_right hδ_lt hγ_pos
      rw [hFz_im]
      linarith
    have hden_le : -Fz.im ≤ (1 + δ) * γ := by
      have h1 := (abs_le.mp h_sGim).1
      rw [hFz_im]
      linarith
    have hδ_nonneg : 0 ≤ δ := by
      have : 0 ≤ ‖G‖ / γ := div_nonneg (norm_nonneg _) hγ_pos.le
      linarith
    have hKmδ_pos : 0 < K - δ := by linarith
    have hupper_arg : (K - δ) / (1 + δ) ≤ (Bt - Fz.re) / (-Fz.im) := by
      have hnum_ge : (K - δ) * γ ≤ Bt - Fz.re := by
        have h1 := (abs_le.mp h_sGre).2
        rw [hFz_re]; dsimp only [Bt]; linarith
      calc (K - δ) / (1 + δ)
          = ((K - δ) * γ) / ((1 + δ) * γ) := by field_simp [hγ_pos.ne']
        _ ≤ (Bt - Fz.re) / (-Fz.im) :=
            div_le_div₀ (by linarith [mul_pos hKmδ_pos hγ_pos]) hnum_ge hden_pos hden_le
    have hlower_arg : (At - Fz.re) / (-Fz.im) ≤ -((K - δ) / (1 + δ)) := by
      have hnum_le : At - Fz.re ≤ -((K - δ) * γ) := by
        have h1 := (abs_le.mp h_sGre).1
        rw [hFz_re]; dsimp only [At]; linarith
      have hneg_ge : (K - δ) * γ ≤ -(At - Fz.re) := by linarith
      have h1 : (K - δ) / (1 + δ) ≤ (-(At - Fz.re)) / (-Fz.im) := by
        calc (K - δ) / (1 + δ)
            = ((K - δ) * γ) / ((1 + δ) * γ) := by field_simp [hγ_pos.ne']
          _ ≤ (-(At - Fz.re)) / (-Fz.im) :=
              div_le_div₀ (by linarith [mul_pos hKmδ_pos hγ_pos]) hneg_ge hden_pos hden_le
      rw [neg_div] at h1
      linarith
    have harc_up : Real.arctan ((K - δ) / (1 + δ)) ≤
        Real.arctan ((Bt - Fz.re) / (-Fz.im)) :=
      Real.arctan_strictMono.monotone hupper_arg
    have harc_lo : Real.arctan ((At - Fz.re) / (-Fz.im)) ≤
        -Real.arctan ((K - δ) / (1 + δ)) := by
      rw [← Real.arctan_neg]
      exact Real.arctan_strictMono.monotone hlower_arg
    have hdiff_ge : (2 / Real.pi) * Real.arctan ((K - δ) / (1 + δ)) ≤
        (Real.arctan ((Bt - Fz.re) / (-Fz.im)) - Real.arctan ((At - Fz.re) / (-Fz.im))) / Real.pi := by
      have : 2 * Real.arctan ((K - δ) / (1 + δ)) ≤
          Real.arctan ((Bt - Fz.re) / (-Fz.im)) - Real.arctan ((At - Fz.re) / (-Fz.im)) := by
        linarith
      have hdiv := div_le_div_of_nonneg_right this Real.pi_pos.le
      linarith [show (2 / Real.pi) * Real.arctan ((K - δ) / (1 + δ)) =
        2 * Real.arctan ((K - δ) / (1 + δ)) / Real.pi by ring]
    exact le_trans harc_ge (le_trans hdiff_ge hlem)
  set S_plus : Set ℝ := {y : ℝ | (∀ k < n, y ≠ x k) ∧ mReal n x y + 1 * gReal n x y ∈ Icc At Bt}
  set S_minus : Set ℝ := {y : ℝ | (∀ k < n, y ≠ x k) ∧ mReal n x y + (-1) * gReal n x y ∈ Icc At Bt}
  have hS_meas : ∀ s : ℝ, MeasurableSet {y : ℝ | (∀ k < n, y ≠ x k) ∧ mReal n x y + s * gReal n x y ∈ Icc At Bt} := fun s => by
    have hm1 : MeasurableSet {y : ℝ | ∀ k < n, y ≠ x k} := by
      have : {y : ℝ | ∀ k < n, y ≠ x k} = ⋂ k ∈ (Finset.range n : Set ℕ), ({x k} : Set ℝ)ᶜ := by
        ext y; simp
      rw [this]
      exact MeasurableSet.biInter (Finset.countable_toSet _) fun k _ =>
        (measurableSet_singleton _).compl
    have hm2 : Measurable (fun y => mReal n x y + s * gReal n x y) := by
      unfold mReal gReal
      exact (Finset.measurable_sum _ fun k _ => measurable_const.div (measurable_id.sub measurable_const)).add
        (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
          measurable_const.div (measurable_id.sub measurable_const)))
    exact hm1.inter (hm2 measurableSet_Icc)
  have hint_p : Integrable (fun y => poissonKernel h (t - y)) := by
    have heq : (fun y => poissonKernel h (t - y)) = (fun y => poissonKernel h (y - t)) := by
      ext y; rw [← poissonKernel_neg, neg_sub]
    rw [heq]
    exact (poissonKernel_integrable hh_pos).comp_sub_right t
  have hSp_ge := hS_bound 1 (Or.inl rfl)
  have hSm_ge := hS_bound (-1) (Or.inr rfl)
  have hSinter_ge : qK / 2 ≤ ∫ y in S_plus ∩ S_minus, poissonKernel h (t - y) := by
    have hunion_add := setIntegral_union_add_inter_self (s := S_plus) (hS_meas (-1))
      hint_p.integrableOn hint_p.integrableOn
    have hunion_le : ∫ y in S_plus ∪ S_minus, poissonKernel h (t - y) ≤ 1 := by
      calc ∫ y in S_plus ∪ S_minus, poissonKernel h (t - y)
          ≤ ∫ y, poissonKernel h (t - y) :=
            setIntegral_le_integral hint_p (Eventually.of_forall fun y => poissonKernel_nonneg hh_pos _)
        _ = 1 := integral_poissonKernel_sub hh_pos t
    linarith [hqK_eq]
  set B_far : Set ℝ := {y : ℝ | R * h < |y - t|}
  have hBfar_meas : MeasurableSet B_far :=
    measurableSet_lt measurable_const (measurable_id.sub measurable_const).abs
  have hBfar_lt : ∫ y in B_far, poissonKernel h (t - y) < qK / 8 := by
    have hchg : ∫ y in B_far, poissonKernel h (t - y) =
        ∫ u in {u : ℝ | R * h < |u|}, poissonKernel h u := by
      have hS0 : MeasurableSet {u : ℝ | R * h < |u|} :=
        measurableSet_lt measurable_const measurable_abs
      rw [← integral_indicator hBfar_meas, ← integral_indicator hS0]
      have hsub := integral_sub_left_eq_self
        (fun u => ({u : ℝ | R * h < |u|}).indicator (poissonKernel h) u) volume t
      rw [← hsub]
      congr 1; ext y
      by_cases hy : y ∈ B_far
      · have hy' : t - y ∈ {u : ℝ | R * h < |u|} := by simpa [B_far, abs_sub_comm] using hy
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
      · have hy' : t - y ∉ {u : ℝ | R * h < |u|} := by simpa [B_far, abs_sub_comm] using hy
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
    rw [hchg]
    have htail := integral_poissonKernel_tail_le hh_pos (mul_pos hR_pos hh_pos)
    have heq : 2 * h / (Real.pi * (R * h)) = 2 / (Real.pi * R) := by
      field_simp [hh_pos.ne', Real.pi_ne_zero, hR_pos.ne']
    linarith
  have hbad_lt : ∫ y in Eᶜ ∪ B_far, poissonKernel h (t - y) < qK / 4 := by
    have hadd := setIntegral_union_add_inter_self (s := Eᶜ) hBfar_meas
      hint_p.integrableOn hint_p.integrableOn
    have hinter_nn : 0 ≤ ∫ y in Eᶜ ∩ B_far, poissonKernel h (t - y) :=
      setIntegral_nonneg (hE_meas.compl.inter hBfar_meas) fun y _ => poissonKernel_nonneg hh_pos _
    linarith
  have hex_y : ∃ y, y ∈ S_plus ∩ S_minus ∧ y ∉ Eᶜ ∪ B_far := by
    by_contra hnone
    push Not at hnone
    have hsub : S_plus ∩ S_minus ⊆ Eᶜ ∪ B_far := fun y hy => hnone y hy
    have hle : ∫ y in S_plus ∩ S_minus, poissonKernel h (t - y) ≤
        ∫ y in Eᶜ ∪ B_far, poissonKernel h (t - y) :=
      setIntegral_mono_set hint_p.integrableOn
        (Eventually.of_forall fun y => poissonKernel_nonneg hh_pos _)
        (Eventually.of_forall hsub)
    have hqK_pos : 0 < qK := by
      have : 0 < 2 / (Real.pi * R) := by positivity
      linarith
    linarith
  obtain ⟨y, ⟨hy_p, hy_m⟩, hy_not_bad⟩ := hex_y
  have hy_E : y ∈ E := by
    by_contra hnot
    exact hy_not_bad (Or.inl hnot)
  have hy_near : |y - t| ≤ R * h := by
    by_contra hnot
    push Not at hnot
    exact hy_not_bad (Or.inr hnot)
  have hy_ne : ∀ k < n, y ≠ x k := hy_p.1
  have hg_bound : |gReal n x y| ≤ K * γ := by
    have hp1 : At ≤ mReal n x y + gReal n x y := by simpa using hy_p.2.1
    have hp2 : mReal n x y + gReal n x y ≤ Bt := by simpa using hy_p.2.2
    have hm1 : At ≤ mReal n x y - gReal n x y := by
      have := hy_m.2.1; linarith
    have hm2 : mReal n x y - gReal n x y ≤ Bt := by
      have := hy_m.2.2; linarith
    rw [abs_le]
    dsimp only [At, Bt] at hp1 hp2 hm1 hm2
    constructor <;> linarith
  have hLn_y : Erdos1132.lebesgueFunction n x y ≤ c * Real.log n := hE_le y hy_E
  have hHy_le : Hfunc n x y ≤ c * K * Real.log n * γ := by
    rw [← lebesgueFunction_mul_abs_gReal hn_pos hx_inj.injOn hy_ne]
    calc Erdos1132.lebesgueFunction n x y * |gReal n x y|
        ≤ (c * Real.log n) * (K * γ) :=
          mul_le_mul hLn_y hg_bound (abs_nonneg _) (by positivity)
      _ = c * K * Real.log n * γ := by ring
  have hHeta_t : H_eta n x η t ≤ (1 + R * (h / η)) ^ 2 * (c * K * Real.log n * γ) := by
    have hcomp := H_eta_comp hn_pos hx_inj.injOn hη0 t y
    have hleH := H_eta_le_Hfunc hn_pos hx_inj.injOn hη0 hη1 hy_ne
    have hty : |t - y| / η ≤ R * (h / η) := by
      rw [abs_sub_comm, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hy_near hη0.le
    have hsq : (1 + |t - y| / η) ^ 2 ≤ (1 + R * (h / η)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hHeta_y_nn : 0 ≤ H_eta n x η y := by
      unfold H_eta
      exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun s hs =>
        div_nonneg (gammaS_pos hn_pos hx_inj.injOn (lt_of_lt_of_le hη0 hs.1) y).le
          (lt_of_lt_of_le hη0 hs.1).le)
    calc H_eta n x η t
        ≤ (1 + |t - y| / η) ^ 2 * H_eta n x η y := hcomp
      _ ≤ (1 + R * (h / η)) ^ 2 * (c * K * Real.log n * γ) :=
          mul_le_mul hsq (le_trans hleH hHy_le) hHeta_y_nn (by positivity)
  rw [H_eta_eq_conv hn2 hx_inj.injOn hb0 hh_pos hhη hη1 t] at hHeta_t
  have hconv_le : ∫ y, kKernel b n h η (t - y) * gammaS n x h y ≤
      ((Real.pi * c * K / (2 * b)) * (1 + R * (h / η)) ^ 2) * γ := by
    have hpos_fac : 0 < (2 * b / Real.pi) * Real.log n := by positivity
    have hdiv := (le_div_iff₀' hpos_fac).mpr hHeta_t
    have hrhs : (1 + R * (h / η)) ^ 2 * (c * K * Real.log n * γ) /
        ((2 * b / Real.pi) * Real.log n) =
        ((Real.pi * c * K / (2 * b)) * (1 + R * (h / η)) ^ 2) * γ := by
      field_simp [hb0.ne', Real.pi_ne_zero, hlog_pos.ne']
    linarith
  have hK_nn : ∀ u, 0 ≤ kKernel b n h η u := fun u => kKernel_nonneg hb0 hn2 hhη hη0 u
  have hint_Kg : Integrable (fun y => kKernel b n h η (t - y) * gammaS n x h y) := by
    have hint_shift : Integrable (fun y => kKernel b n h η (t - y)) := by
      have heq : (fun y => kKernel b n h η (t - y)) = (fun y => kKernel b n h η (y - t)) := by
        ext y; rw [← kKernel_neg, neg_sub]
      rw [heq]
      exact (kKernel_integrable hη0 hhη hη1).comp_sub_right t
    refine (hint_shift.mul_const (1 / h)).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (((kKernel_measurable b n h η).comp (measurable_const.sub measurable_id)).mul
        (gammaS_continuous x hh_pos).measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _)
          (gammaS_pos hn_pos hx_inj.injOn hh_pos y).le)]
      exact mul_le_mul_of_nonneg_left (gammaS_le_inv hn_pos hx_inj.injOn hh_pos y) (hK_nn _)
  calc ∫ y in En, kKernel b n h η (t - y) * (gammaS n x h y / γ)
      = (∫ y in En, kKernel b n h η (t - y) * gammaS n x h y) / γ := by
        rw [← integral_div]
        congr 1; ext y; ring
    _ ≤ (∫ y, kKernel b n h η (t - y) * gammaS n x h y) / γ := by
        refine div_le_div_of_nonneg_right ?_ hγ_pos.le
        exact setIntegral_le_integral hint_Kg (Eventually.of_forall fun y =>
          mul_nonneg (hK_nn _) (gammaS_pos hn_pos hx_inj.injOn hh_pos y).le)
    _ ≤ (((Real.pi * c * K / (2 * b)) * (1 + R * (h / η)) ^ 2) * γ) / γ :=
        div_le_div_of_nonneg_right hconv_le hγ_pos.le
    _ = (Real.pi * c * K / (2 * b)) * (1 + R * (h / η)) ^ 2 :=
        mul_div_cancel_right₀ _ hγ_pos.ne'

lemma lem_symmetrize_En {E En : Set ℝ} (hE_meas : MeasurableSet E) (hEn_meas : MeasurableSet En)
    (hEn_sub : En ⊆ E) (hE_fin : volume E < ⊤)
    {K : ℝ → ℝ} (hK_meas : Measurable K) (hK_nn : ∀ u, 0 ≤ K u) (hK_int : Integrable K)
    (hK_one : ∫ u, K u = 1) (hK_even : ∀ u, K (-u) = K u)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ t, 0 < g t)
    {g_lo g_hi : ℝ} (hg_lo_pos : 0 < g_lo) (hg_lo : ∀ t ∈ En, g_lo ≤ g t)
    (hg_hi : ∀ t, g t ≤ g_hi)
    {C : ℝ} (hC_nn : 0 ≤ C) (hpt : ∀ t ∈ En, ∫ y in En, K (t - y) * (g y / g t) ≤ C) :
    volume.real E - (∫ t in E, ∫ y in Eᶜ, K (t - y)) - 2 * volume.real (E \ En) ≤
      C * volume.real E := by
  have hEn_fin : volume En < ⊤ := lt_of_le_of_lt (measure_mono hEn_sub) hE_fin
  have hK_shift : ∀ t : ℝ, Integrable (fun y => K (t - y)) := fun t => by
    have heq : (fun y => K (t - y)) = (fun y => K (y - t)) := by
      ext y; rw [← hK_even, neg_sub]
    rw [heq]
    exact hK_int.comp_sub_right t
  have hK_shift_one : ∀ t : ℝ, ∫ y, K (t - y) = 1 := fun t => by
    have heq : (fun y => K (t - y)) = (fun y => K (y - t)) := by
      ext y; rw [← hK_even, neg_sub]
    rw [heq, integral_sub_right_eq_self (μ := volume), hK_one]
  have hK_prod_int : ∀ S₁ S₂ : Set ℝ, volume S₁ < ⊤ →
      Integrable (fun p : ℝ × ℝ => K (p.1 - p.2))
        ((volume.restrict S₁).prod (volume.restrict S₂)) := by
    intro S₁ S₂ hS₁_fin
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => K (p.1 - p.2))
        ((volume.restrict S₁).prod (volume.restrict S₂)) :=
      (hK_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    rw [MeasureTheory.integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun t => (hK_shift t).integrableOn, ?_⟩
    refine (integrableOn_const hS₁_fin.ne (C := (1 : ℝ))).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact (hK_meas.comp (measurable_fst.sub measurable_snd)).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
      have hnorm : ∀ y, ‖K (t - y)‖ = K (t - y) := fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn _)]
      simp_rw [hnorm]
      calc ∫ y in S₂, K (t - y)
          ≤ ∫ y, K (t - y) := setIntegral_le_integral (hK_shift t) (Eventually.of_forall fun y => hK_nn _)
        _ = 1 := hK_shift_one t
  have hRatio_prod_int : Integrable (fun p : ℝ × ℝ => K (p.1 - p.2) * (g p.2 / g p.1))
      ((volume.restrict En).prod (volume.restrict En)) := by
    rw [Measure.prod_restrict]
    have hdom : Integrable (fun p : ℝ × ℝ => K (p.1 - p.2) * (g_hi / g_lo))
        ((volume.prod volume).restrict (En ×ˢ En)) := by
      rw [← Measure.prod_restrict]
      exact (hK_prod_int En En hEn_fin).mul_const (g_hi / g_lo)
    refine hdom.mono' ?_ ?_
    · exact ((hK_meas.comp (measurable_fst.sub measurable_snd)).mul
        ((hg_meas.comp measurable_snd).div (hg_meas.comp measurable_fst))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (hEn_meas.prod hEn_meas)] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _) (div_nonneg (hg_pos p.2).le (hg_pos p.1).le))]
      have hrat : g p.2 / g p.1 ≤ g_hi / g_lo :=
        div_le_div₀ (le_trans (hg_pos p.2).le (hg_hi p.2)) (hg_hi p.2) hg_lo_pos (hg_lo p.1 hp.1)
      exact mul_le_mul_of_nonneg_left hrat (hK_nn _)
  have hRatio_rev_int : Integrable (fun p : ℝ × ℝ => K (p.1 - p.2) * (g p.1 / g p.2))
      ((volume.restrict En).prod (volume.restrict En)) := by
    rw [Measure.prod_restrict]
    have hdom : Integrable (fun p : ℝ × ℝ => K (p.1 - p.2) * (g_hi / g_lo))
        ((volume.prod volume).restrict (En ×ˢ En)) := by
      rw [← Measure.prod_restrict]
      exact (hK_prod_int En En hEn_fin).mul_const (g_hi / g_lo)
    refine hdom.mono' ?_ ?_
    · exact ((hK_meas.comp (measurable_fst.sub measurable_snd)).mul
        ((hg_meas.comp measurable_fst).div (hg_meas.comp measurable_snd))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (hEn_meas.prod hEn_meas)] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn _) (div_nonneg (hg_pos p.1).le (hg_pos p.2).le))]
      have hrat : g p.1 / g p.2 ≤ g_hi / g_lo :=
        div_le_div₀ (le_trans (hg_pos p.1).le (hg_hi p.1)) (hg_hi p.1) hg_lo_pos (hg_lo p.2 hp.2)
      exact mul_le_mul_of_nonneg_left hrat (hK_nn _)
  set In : ℝ := ∫ t in En, ∫ y in En, K (t - y) * (g y / g t)
  set Jn : ℝ := ∫ t in En, ∫ y in En, K (t - y)
  have hIn_le : In ≤ C * volume.real E := by
    have h1 : In ≤ C * volume.real En := by
      calc In ≤ ∫ _ in En, C :=
            setIntegral_mono_on hRatio_prod_int.integral_prod_left
              (integrableOn_const hEn_fin.ne) hEn_meas hpt
        _ = C * volume.real En := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hvol_le : volume.real En ≤ volume.real E :=
      ENNReal.toReal_mono hE_fin.ne (measure_mono hEn_sub)
    exact le_trans h1 (mul_le_mul_of_nonneg_left hvol_le hC_nn)
  have hJn_le_In : Jn ≤ In := by
    set μP := (volume.restrict En).prod (volume.restrict En)
    have hswap : In = ∫ t in En, ∫ y in En, K (t - y) * (g t / g y) := by
      dsimp only [In]
      rw [MeasureTheory.integral_integral_swap hRatio_prod_int]
      refine setIntegral_congr_fun hEn_meas fun t _ => ?_
      refine setIntegral_congr_fun hEn_meas fun y _ => ?_
      rw [← hK_even (t - y), neg_sub]
    have h1 : In = ∫ p, K (p.1 - p.2) * (g p.2 / g p.1) ∂μP :=
      (MeasureTheory.integral_prod _ hRatio_prod_int).symm
    have h2 : In = ∫ p, K (p.1 - p.2) * (g p.1 / g p.2) ∂μP := by
      rw [hswap]; exact (MeasureTheory.integral_prod _ hRatio_rev_int).symm
    have h2In : 2 * In = ∫ p, K (p.1 - p.2) * (g p.2 / g p.1 + g p.1 / g p.2) ∂μP := by
      calc 2 * In = In + In := two_mul In
        _ = (∫ p, K (p.1 - p.2) * (g p.2 / g p.1) ∂μP) +
            (∫ p, K (p.1 - p.2) * (g p.1 / g p.2) ∂μP) := congr_arg₂ (· + ·) h1 h2
        _ = ∫ p, (K (p.1 - p.2) * (g p.2 / g p.1) + K (p.1 - p.2) * (g p.1 / g p.2)) ∂μP :=
            (integral_add hRatio_prod_int hRatio_rev_int).symm
        _ = ∫ p, K (p.1 - p.2) * (g p.2 / g p.1 + g p.1 / g p.2) ∂μP := by congr 1; ext p; ring
    have h2Jn : 2 * Jn = ∫ p, 2 * K (p.1 - p.2) ∂μP := by
      rw [integral_const_mul, MeasureTheory.integral_prod _ (hK_prod_int En En hEn_fin)]
    have h2le : 2 * Jn ≤ 2 * In := by
      rw [h2Jn, h2In]
      refine integral_mono ((hK_prod_int En En hEn_fin).const_mul 2)
        ((hRatio_prod_int.add hRatio_rev_int).congr (Eventually.of_forall fun p => by
          dsimp only [Pi.add_apply]; ring))
        fun p => ?_
      have hg1 := hg_pos p.1
      have hg2 := hg_pos p.2
      have hge2 : 2 ≤ g p.2 / g p.1 + g p.1 / g p.2 := by
        have hsq : 0 ≤ (g p.2 - g p.1) ^ 2 := sq_nonneg _
        have hdiff : g p.2 / g p.1 + g p.1 / g p.2 - 2 = (g p.2 - g p.1) ^ 2 / (g p.1 * g p.2) := by
          field_simp [hg1.ne', hg2.ne']; ring
        have hnn : 0 ≤ (g p.2 - g p.1) ^ 2 / (g p.1 * g p.2) := by positivity
        linarith
      have hmul : K (p.1 - p.2) * 2 ≤ K (p.1 - p.2) * (g p.2 / g p.1 + g p.1 / g p.2) :=
        mul_le_mul_of_nonneg_left hge2 (hK_nn (p.1 - p.2))
      linarith
    linarith
  have hEE_eq : volume.real E =
      (∫ t in E, ∫ y in E, K (t - y)) + (∫ t in E, ∫ y in Eᶜ, K (t - y)) := by
    have hinner : ∀ t : ℝ, (∫ y in E, K (t - y)) + (∫ y in Eᶜ, K (t - y)) = 1 := fun t => by
      rw [integral_add_compl hE_meas (hK_shift t), hK_shift_one t]
    rw [← integral_add (hK_prod_int E E hE_fin).integral_prod_left
      (hK_prod_int E Eᶜ hE_fin).integral_prod_left]
    simp_rw [hinner]
    simp
  have hE_decomp : E = En ∪ (E \ En) := (Set.union_sdiff_cancel hEn_sub).symm
  have hdisj : Disjoint En (E \ En) := disjoint_sdiff_self_right
  have hdiff_meas : MeasurableSet (E \ En) := hE_meas.diff hEn_meas
  have hdiff_fin : volume (E \ En) < ⊤ := lt_of_le_of_lt (measure_mono sdiff_subset) hE_fin
  have hEE_split : ∫ t in E, ∫ y in E, K (t - y) =
      Jn + (∫ t in En, ∫ y in E \ En, K (t - y)) + (∫ t in E \ En, ∫ y in E, K (t - y)) := by
    have houter : ∫ t in E, ∫ y in E, K (t - y) =
        (∫ t in En, ∫ y in E, K (t - y)) + (∫ t in E \ En, ∫ y in E, K (t - y)) := by
      nth_rw 1 [hE_decomp]
      exact setIntegral_union hdisj hdiff_meas
        (hK_prod_int En E hEn_fin).integral_prod_left
        (hK_prod_int (E \ En) E hdiff_fin).integral_prod_left
    have hinner : ∫ t in En, ∫ y in E, K (t - y) =
        Jn + ∫ t in En, ∫ y in E \ En, K (t - y) := by
      have hpt_s : ∀ t : ℝ, ∫ y in E, K (t - y) =
          (∫ y in En, K (t - y)) + (∫ y in E \ En, K (t - y)) := fun t => by
        conv_lhs => rw [hE_decomp]
        exact setIntegral_union hdisj hdiff_meas (hK_shift t).integrableOn (hK_shift t).integrableOn
      simp_rw [hpt_s]
      exact integral_add (hK_prod_int En En hEn_fin).integral_prod_left
        (hK_prod_int En (E \ En) hEn_fin).integral_prod_left
    linarith
  have herr1 : ∫ t in E \ En, ∫ y in E, K (t - y) ≤ volume.real (E \ En) := by
    calc ∫ t in E \ En, ∫ y in E, K (t - y)
        ≤ ∫ _ in E \ En, (1 : ℝ) := by
          refine setIntegral_mono_on (hK_prod_int (E \ En) E hdiff_fin).integral_prod_left
            (integrableOn_const hdiff_fin.ne) hdiff_meas fun t _ => ?_
          calc ∫ y in E, K (t - y)
              ≤ ∫ y, K (t - y) := setIntegral_le_integral (hK_shift t) (Eventually.of_forall fun y => hK_nn _)
            _ = 1 := hK_shift_one t
      _ = volume.real (E \ En) := by simp
  have herr2 : ∫ t in En, ∫ y in E \ En, K (t - y) ≤ volume.real (E \ En) := by
    rw [MeasureTheory.integral_integral_swap (hK_prod_int En (E \ En) hEn_fin)]
    calc ∫ y in E \ En, ∫ t in En, K (t - y)
        ≤ ∫ _ in E \ En, (1 : ℝ) := by
          refine setIntegral_mono_on (hK_prod_int En (E \ En) hEn_fin).integral_prod_right
            (integrableOn_const hdiff_fin.ne) hdiff_meas fun y _ => ?_
          calc ∫ t in En, K (t - y)
              ≤ ∫ t, K (t - y) :=
                setIntegral_le_integral (hK_int.comp_sub_right y) (Eventually.of_forall fun t => hK_nn _)
            _ = 1 := by rw [integral_sub_right_eq_self (μ := volume), hK_one]
      _ = volume.real (E \ En) := by simp
  linarith

lemma measure_low_set_eq_zero {x : ℕ → ℝ} (hx_mem : ∀ k, x k ∈ Icc (-1 : ℝ) 1)
    (hx_inj : Function.Injective x) {c : ℝ} (hc0 : 0 < c) (hc_lt : c < 2 / Real.pi) (N : ℕ) :
    volume {t ∈ Ioo (-1 : ℝ) 1 | ∀ n ≥ N, Erdos1132.lebesgueFunction n x t ≤ c * Real.log n} = 0 := by
  set E : Set ℝ := {t ∈ Ioo (-1 : ℝ) 1 | ∀ n ≥ N, Erdos1132.lebesgueFunction n x t ≤ c * Real.log n}
  have hE_meas : MeasurableSet E := by
    have hEq : E = Ioo (-1 : ℝ) 1 ∩
        ⋂ (n : {n : ℕ // N ≤ n}), {t : ℝ | Erdos1132.lebesgueFunction n.1 x t ≤ c * Real.log n.1} := by
      ext t; simp [E]
    rw [hEq]
    refine measurableSet_Ioo.inter (MeasurableSet.iInter fun n => ?_)
    have hcont : Continuous (Erdos1132.lebesgueFunction n.1 x) := by
      unfold Erdos1132.lebesgueFunction Erdos1132.lagrangeBasis
      refine continuous_finsetSum _ fun k _ => ?_
      refine Continuous.abs (Continuous.div_const ?_ _)
      exact continuous_finsetProd _ fun i _ => continuous_id.sub continuous_const
    exact measurableSet_le hcont.measurable measurable_const
  have hE_sub : E ⊆ Ioo (-1 : ℝ) 1 := fun t ht => ht.1
  have hE_fin : volume E < ⊤ :=
    lt_of_le_of_lt (measure_mono hE_sub) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  by_contra hE_ne
  have hvol_pos : 0 < volume.real E := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hE_ne hE_fin.ne
  -- Choose parameters K > 1, 0 < b < a < 1 with A = 2 b / (π c K) > 1
  set r : ℝ := 2 / (Real.pi * c)
  have hr_gt1 : 1 < r := by
    dsimp only [r]
    rw [one_lt_div (mul_pos Real.pi_pos hc0)]
    exact (lt_div_iff₀ Real.pi_pos).mp hc_lt |> fun h => by linarith
  set u : ℝ := min ((r - 1) / (2 * (r + 1))) (1 / 2)
  have hu_pos : 0 < u := lt_min (div_pos (by linarith) (by linarith)) (by norm_num)
  have hu_le_half : u ≤ 1 / 2 := min_le_right _ _
  have hu_le_r : u ≤ (r - 1) / (2 * (r + 1)) := min_le_left _ _
  set K : ℝ := 1 + u
  have hK_gt1 : 1 < K := by dsimp only [K]; linarith
  have hK_pos : 0 < K := by linarith
  set b : ℝ := 1 - u
  have hb0 : 0 < b := by dsimp only [b]; linarith
  have hb1 : b < 1 := by dsimp only [b]; linarith
  set a : ℝ := (b + 1) / 2
  have hba : b < a := by dsimp only [a]; linarith
  have ha0 : 0 < a := lt_trans hb0 hba
  have ha1 : a < 1 := by dsimp only [a]; linarith
  set A : ℝ := 2 * b / (Real.pi * c * K)
  have hA_gt1 : 1 < A := by
    dsimp only [A]
    rw [one_lt_div (by positivity)]
    have h1 : u * (r + 1) < r - 1 := by
      have h2 := mul_le_mul_of_nonneg_right hu_le_r (show 0 ≤ r + 1 by linarith)
      have hrp : r + 1 ≠ 0 := by linarith
      have h3 : (r - 1) / (2 * (r + 1)) * (r + 1) = (r - 1) / 2 := by field_simp [hrp]
      linarith
    have h2 : K < r * b := by dsimp only [K, b]; linarith
    have h3 : Real.pi * c * r = 2 := by
      dsimp only [r]; field_simp [Real.pi_ne_zero, hc0.ne']
    have h4 : Real.pi * c * K < Real.pi * c * (r * b) :=
      mul_lt_mul_of_pos_left h2 (mul_pos Real.pi_pos hc0)
    rw [← mul_assoc, h3] at h4
    linarith
  have hA_pos : 0 < A := by linarith
  set pK : ℝ := (2 / Real.pi) * Real.arctan K
  have hpK_gt : 1 / 2 < pK := by
    dsimp only [pK]
    have h1 : Real.pi / 4 < Real.arctan K := by
      rw [← Real.arctan_one]
      exact Real.arctan_strictMono hK_gt1
    have h2 : (2 / Real.pi) * (Real.pi / 4) = 1 / 2 := by field_simp [Real.pi_ne_zero]; ring
    have h3 : (2 / Real.pi) * (Real.pi / 4) < (2 / Real.pi) * Real.arctan K :=
      mul_lt_mul_of_pos_left h1 (div_pos two_pos Real.pi_pos)
    linarith
  set qK : ℝ := 2 * pK - 1
  have hqK_pos : 0 < qK := by dsimp only [qK]; linarith
  set R : ℝ := 20 / (Real.pi * qK)
  have hR_pos : 0 < R := by positivity
  have hR_bound : 2 / (Real.pi * R) < qK / 8 := by
    have h1 : 2 / (Real.pi * R) = qK / 10 := by
      dsimp only [R]
      field_simp [Real.pi_ne_zero, hqK_pos.ne']
      ring
    linarith
  -- Sequences h_n, η_n
  let hSeq : ℕ → ℝ := fun n => if n < 2 then 1 / 2 else (n : ℝ) ^ (-a)
  let ηSeq : ℕ → ℝ := fun n => if n < 2 then 1 else (n : ℝ) ^ (-b)
  have hh_pos : ∀ n, 0 < hSeq n := fun n => by
    dsimp only [hSeq]
    split_ifs with hlt
    · norm_num
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact Real.rpow_pos_of_pos hn0 (-a)
  have hh_tend : Tendsto hSeq atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop ha0).comp tendsto_natCast_atTop_atTop
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [hSeq, ite_eq_right (Nat.not_lt.mpr hn)]
  -- E_n sets and volume.real (E \ E_n) → 0
  let En : ℕ → Set ℝ := fun n =>
    {t ∈ E | ∫ y in Eᶜ, poissonKernel (hSeq n) (t - y) < qK / 8}
  have hP_compl_tend : Tendsto (fun n => ∫ t in E, ∫ y in Eᶜ, poissonKernel (hSeq n) (t - y))
      atTop (nhds 0) := by
    refine approx_id_compl_integral_tendsto hE_meas hE_fin
      (fun n => (poissonKernel_continuous (hh_pos n)).measurable)
      (fun n t => poissonKernel_nonneg (hh_pos n) t)
      (fun n => poissonKernel_integrable (hh_pos n))
      (fun n => integral_poissonKernel (hh_pos n))
      (fun δ hδ => ?_)
    refine squeeze_zero (fun n => setIntegral_nonneg
        (measurableSet_lt measurable_const measurable_abs) fun t _ =>
          poissonKernel_nonneg (hh_pos n) t)
      (fun n => integral_poissonKernel_tail_le (hh_pos n) hδ) ?_
    have hmul : Tendsto (fun n => 2 * hSeq n / (Real.pi * δ)) atTop (nhds 0) := by
      simpa using (hh_tend.const_mul 2).div_const (Real.pi * δ)
    exact hmul
  have hEn_meas : ∀ n, MeasurableSet (En n) := fun n => by
    have hEq : En n = E ∩ {t : ℝ | ∫ y in Eᶜ, poissonKernel (hSeq n) (t - y) < qK / 8} := rfl
    rw [hEq]
    have hsm : StronglyMeasurable (fun t : ℝ => ∫ y in Eᶜ, poissonKernel (hSeq n) (t - y)) := by
      have hm : Measurable (fun p : ℝ × ℝ => poissonKernel (hSeq n) (p.1 - p.2)) :=
        (poissonKernel_continuous (hh_pos n)).measurable.comp (measurable_fst.sub measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right'
    exact hE_meas.inter (measurableSet_lt hsm.measurable measurable_const)
  have hdiff_vol_tend : Tendsto (fun n => volume.real (E \ En n)) atTop (nhds 0) := by
    have hbound : ∀ n, volume.real (E \ En n) ≤
        (8 / qK) * ∫ t in E, ∫ y in Eᶜ, poissonKernel (hSeq n) (t - y) := fun n => by
      have hsm : StronglyMeasurable (fun t : ℝ => ∫ y in Eᶜ, poissonKernel (hSeq n) (t - y)) :=
        ((poissonKernel_continuous (hh_pos n)).measurable.comp
          (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'
      have hint_E : IntegrableOn (fun t : ℝ => ∫ y in Eᶜ, poissonKernel (hSeq n) (t - y)) E := by
        refine (integrableOn_const hE_fin.ne (C := (1 : ℝ))).mono' hsm.aestronglyMeasurable
          (Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg hE_meas.compl fun y _ =>
          poissonKernel_nonneg (hh_pos n) _)]
        have hint_shift : Integrable (fun y => poissonKernel (hSeq n) (t - y)) := by
          have heq : (fun y => poissonKernel (hSeq n) (t - y)) =
              (fun y => poissonKernel (hSeq n) (y - t)) := by
            ext y; rw [← poissonKernel_neg, neg_sub]
          rw [heq]
          exact (poissonKernel_integrable (hh_pos n)).comp_sub_right t
        calc ∫ y in Eᶜ, poissonKernel (hSeq n) (t - y)
            ≤ ∫ y, poissonKernel (hSeq n) (t - y) :=
              setIntegral_le_integral hint_shift
                (Eventually.of_forall fun y => poissonKernel_nonneg (hh_pos n) _)
          _ = 1 := integral_poissonKernel_sub (hh_pos n) t
      have hmarkov : (qK / 8) * volume.real (E \ En n) ≤
          ∫ t in E, ∫ y in Eᶜ, poissonKernel (hSeq n) (t - y) := by
        calc (qK / 8) * volume.real (E \ En n)
            = ∫ _ in E \ En n, (qK / 8) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ t in E \ En n, ∫ y in Eᶜ, poissonKernel (hSeq n) (t - y) := by
              refine setIntegral_mono_on
                (integrableOn_const (lt_of_le_of_lt (measure_mono sdiff_subset) hE_fin).ne)
                (hint_E.mono_set sdiff_subset) (hE_meas.diff (hEn_meas n)) fun t ht => ?_
              have hnot : ¬ (∫ y in Eᶜ, poissonKernel (hSeq n) (t - y) < qK / 8) :=
                fun hlt => ht.2 ⟨ht.1, hlt⟩
              exact not_lt.mp hnot
          _ ≤ ∫ t in E, ∫ y in Eᶜ, poissonKernel (hSeq n) (t - y) :=
              setIntegral_mono_set hint_E
                (Eventually.of_forall fun t => setIntegral_nonneg hE_meas.compl fun y _ =>
                  poissonKernel_nonneg (hh_pos n) _)
                (Eventually.of_forall sdiff_subset)
      have h1 := mul_le_mul_of_nonneg_left hmarkov (show 0 ≤ 8 / qK by positivity)
      have h2 : (8 / qK) * ((qK / 8) * volume.real (E \ En n)) = volume.real (E \ En n) := by
        field_simp [hqK_pos.ne']
      linarith
    refine squeeze_zero (fun n => by rw [Measure.real_def]; exact ENNReal.toReal_nonneg) hbound ?_
    simpa using hP_compl_tend.const_mul (8 / qK)
  -- kKernel sequence for n ≥ 2 (and poissonKernel 1 for n < 2)
  let KSeq : ℕ → ℝ → ℝ := fun n t =>
    if n < 2 then poissonKernel 1 t else kKernel b n (hSeq n) (ηSeq n) t
  have hK_compl_tend : Tendsto (fun n => ∫ t in E, ∫ y in Eᶜ, KSeq n (t - y)) atTop (nhds 0) := by
    refine approx_id_compl_integral_tendsto hE_meas hE_fin ?_ ?_ ?_ ?_ ?_
    · intro n
      by_cases hlt : n < 2
      · have : KSeq n = poissonKernel 1 := funext fun t => ite_eq_left hlt
        rw [this]; exact (poissonKernel_continuous one_pos).measurable
      · have : KSeq n = kKernel b n (hSeq n) (ηSeq n) := funext fun t => ite_eq_right hlt
        rw [this]; exact kKernel_measurable b n (hSeq n) (ηSeq n)
    · intro n t; dsimp only [KSeq]; split_ifs with hlt
      · exact poissonKernel_nonneg one_pos t
      · have hn2 : 2 ≤ n := Nat.not_lt.mp hlt
        have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
        have hhη : hSeq n < ηSeq n := by
          simp only [hSeq, ηSeq, ite_eq_right hlt]
          exact Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
        have hη0 : 0 < ηSeq n := lt_trans (hh_pos n) hhη
        exact kKernel_nonneg hb0 hn2 hhη hη0 t
    · intro n
      by_cases hlt : n < 2
      · have : KSeq n = poissonKernel 1 := funext fun t => ite_eq_left hlt
        rw [this]; exact poissonKernel_integrable one_pos
      · have : KSeq n = kKernel b n (hSeq n) (ηSeq n) := funext fun t => ite_eq_right hlt
        rw [this]
        have hn2 : 2 ≤ n := Nat.not_lt.mp hlt
        have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
        have hhη : hSeq n < ηSeq n := by
          simp only [hSeq, ηSeq, ite_eq_right hlt]
          exact Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
        have hη0 : 0 < ηSeq n := lt_trans (hh_pos n) hhη
        have hη1 : ηSeq n ≤ 1 := by
          simp only [ηSeq, ite_eq_right hlt]
          exact (Real.rpow_lt_one_of_one_lt_of_neg hn1 (neg_lt_zero.mpr hb0)).le
        exact kKernel_integrable hη0 hhη hη1
    · intro n
      by_cases hlt : n < 2
      · have : KSeq n = poissonKernel 1 := funext fun t => ite_eq_left hlt
        rw [this]; exact integral_poissonKernel one_pos
      · have : KSeq n = kKernel b n (hSeq n) (ηSeq n) := funext fun t => ite_eq_right hlt
        rw [this]
        have hn2 : 2 ≤ n := Nat.not_lt.mp hlt
        have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
        have hhη : hSeq n < ηSeq n := by
          simp only [hSeq, ηSeq, ite_eq_right hlt]
          exact Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
        exact integral_kKernel hb0 hn2 hhη (by simp only [ηSeq, ite_eq_right hlt])
    · intro δ hδ
      have hlog_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hbound_tend : Tendsto (fun n : ℕ => 2 / (Real.pi * δ * b * Real.log n)) atTop (nhds 0) := by
        have hden : Tendsto (fun n : ℕ => Real.pi * δ * b * Real.log n) atTop atTop :=
          Filter.Tendsto.const_mul_atTop (by positivity) hlog_top
        exact tendsto_const_nhds.div_atTop hden
      refine squeeze_zero' ?_ ?_ hbound_tend
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hlt : ¬ n < 2 := Nat.not_lt.mpr hn
        have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
        have hhη : hSeq n < ηSeq n := by
          simp only [hSeq, ηSeq, ite_eq_right hlt]
          exact Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
        have hη0 : 0 < ηSeq n := lt_trans (hh_pos n) hhη
        exact setIntegral_nonneg (measurableSet_lt measurable_const measurable_abs) fun t _ => by
          simp only [KSeq, ite_eq_right hlt]
          exact kKernel_nonneg hb0 hn hhη hη0 t
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hlt : ¬ n < 2 := Nat.not_lt.mpr hn
        have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
        have hhη : hSeq n < ηSeq n := by
          simp only [hSeq, ηSeq, ite_eq_right hlt]
          exact Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
        have hη1 : ηSeq n ≤ 1 := by
          simp only [ηSeq, ite_eq_right hlt]
          exact (Real.rpow_lt_one_of_one_lt_of_neg hn1 (neg_lt_zero.mpr hb0)).le
        simp only [KSeq, ite_eq_right hlt]
        exact kKernel_tail_le hb0 hn (hh_pos n) hhη hη1 hδ
  -- Cancellation error δ_n → 0 and arctan lower bound
  let δSeq : ℕ → ℝ := fun n =>
    (4 + ((n : ℝ) ^ (-a)) ^ 2) /
      (((n : ℝ) ^ (-a)) ^ 2 * Real.sinh ((n - 1 : ℝ) * (n : ℝ) ^ (-a) / 2))
  have hδ_tend : Tendsto δSeq atTop (nhds 0) := cancel_error_tendsto ha0 ha1
  have hδ_small : ∀ᶠ n : ℕ in atTop, δSeq n < 1 / 2 :=
    hδ_tend.eventually (gt_mem_nhds (by norm_num))
  have harctan_tend : Tendsto (fun n => (2 / Real.pi) * Real.arctan ((K - δSeq n) / (1 + δSeq n)))
      atTop (nhds pK) := by
    have hnum : Tendsto (fun n => K - δSeq n) atTop (nhds K) := by
      simpa using tendsto_const_nhds.sub hδ_tend
    have hden : Tendsto (fun n => 1 + δSeq n) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hδ_tend
    have hdiv : Tendsto (fun n => (K - δSeq n) / (1 + δSeq n)) atTop (nhds K) := by
      have h := hnum.div hden one_ne_zero
      rwa [div_one] at h
    exact (Real.continuous_arctan.continuousAt.tendsto.comp hdiv).const_mul (2 / Real.pi)
  have harctan_ev : ∀ᶠ n : ℕ in atTop,
      pK - qK / 4 ≤ (2 / Real.pi) * Real.arctan ((K - δSeq n) / (1 + δSeq n)) :=
    (harctan_tend.eventually (lt_mem_nhds (by linarith : pK - qK / 4 < pK))).mono fun _ h => h.le
  -- Pointwise comparison on E_n for large n, then symmetrization!
  let CSeq : ℕ → ℝ := fun n => (1 / A) * (1 + R * (hSeq n / ηSeq n)) ^ 2
  have hC_tend : Tendsto CSeq atTop (nhds (1 / A)) := by
    have hrat : Tendsto (fun n => hSeq n / ηSeq n) atTop (nhds 0) := by
      have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(a - b))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (sub_pos.mpr hba)).comp tendsto_natCast_atTop_atTop
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hlt : ¬ n < 2 := Nat.not_lt.mpr hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      simp only [hSeq, ηSeq, ite_eq_right hlt]
      rw [← Real.rpow_sub hn0]
      congr 1; ring
    have hsq : Tendsto (fun n => (1 + R * (hSeq n / ηSeq n)) ^ 2) atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hrat.const_mul R)).pow 2
    have hmul := hsq.const_mul (1 / A)
    rwa [mul_one] at hmul
  have hmain_ev : ∀ᶠ n : ℕ in atTop,
      volume.real E - (∫ t in E, ∫ y in Eᶜ, KSeq n (t - y)) - 2 * volume.real (E \ En n) ≤
        CSeq n * volume.real E := by
    filter_upwards [eventually_ge_atTop (max N 2), hδ_small, harctan_ev] with n hn hδ_lt harc_ge
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hlt2 : ¬ n < 2 := Nat.not_lt.mpr hn2
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_pos : 0 < Real.log n := Real.log_pos hn1
    have hhn_eq : hSeq n = (n : ℝ) ^ (-a) := ite_eq_right hlt2
    have hηn_eq : ηSeq n = (n : ℝ) ^ (-b) := ite_eq_right hlt2
    have hhn_pos : 0 < hSeq n := hh_pos n
    have hhη : hSeq n < ηSeq n := by
      rw [hhn_eq, hηn_eq]; exact Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
    have hη0 : 0 < ηSeq n := lt_trans hhn_pos hhη
    have hη1 : ηSeq n ≤ 1 := by
      rw [hηn_eq]; exact (Real.rpow_lt_one_of_one_lt_of_neg hn1 (neg_lt_zero.mpr hb0)).le
    have hhn1 : hSeq n ≤ 1 := le_trans hhη.le hη1
    have hKSeq_eq : ∀ u, KSeq n u = kKernel b n (hSeq n) (ηSeq n) u := fun u => ite_eq_right hlt2
    have hK_nn : ∀ u, 0 ≤ KSeq n u := fun u => by
      rw [hKSeq_eq]; exact kKernel_nonneg hb0 hn2 hhη hη0 u
    have hK_int : Integrable (KSeq n) := by
      have : KSeq n = kKernel b n (hSeq n) (ηSeq n) := funext hKSeq_eq
      rw [this]; exact kKernel_integrable hη0 hhη hη1
    have hK_one : ∫ u, KSeq n u = 1 := by
      simp_rw [hKSeq_eq]; exact integral_kKernel hb0 hn2 hhη hηn_eq
    have hK_even : ∀ u, KSeq n (-u) = KSeq n u := fun u => by
      simp_rw [hKSeq_eq]; exact kKernel_neg b n (hSeq n) (ηSeq n) u
    have hK_meas : Measurable (KSeq n) := by
      have : KSeq n = kKernel b n (hSeq n) (ηSeq n) := funext hKSeq_eq
      rw [this]; exact kKernel_measurable b n (hSeq n) (ηSeq n)
    have hn_pos : 0 < n := by omega
    have hC_eq : (Real.pi * c * K / (2 * b)) * (1 + R * (hSeq n / ηSeq n)) ^ 2 = CSeq n := by
      dsimp only [CSeq, A]
      field_simp [hb0.ne', Real.pi_ne_zero, hc0.ne', hK_pos.ne']
    have hpt_En : ∀ t ∈ En n,
        ∫ y in En n, KSeq n (t - y) * (gammaS n x (hSeq n) y / gammaS n x (hSeq n) t) ≤ CSeq n := by
      intro t ht_En
      simp_rw [hKSeq_eq, ← hC_eq]
      exact lem_pointwise_En hn2 hx_mem hx_inj hE_meas hE_sub hc0
        (fun y hy => hy.2 n hnN) hb0 hhn_pos hhn1 hhη hη1 hK_gt1 hR_pos
        rfl hR_bound (by simp only [δSeq, hhn_eq]) hδ_lt harc_ge ht_En.1 ht_En.2
    have hCn_nn : 0 ≤ CSeq n := by dsimp only [CSeq]; positivity
    exact lem_symmetrize_En hE_meas (hEn_meas n) (fun _ ht => ht.1) hE_fin
      hK_meas hK_nn hK_int hK_one hK_even
      (gammaS_continuous x hhn_pos).measurable
      (fun t => gammaS_pos hn_pos hx_inj.injOn hhn_pos t)
      (by positivity : 0 < hSeq n / (4 + (hSeq n) ^ 2))
      (fun t ht => gammaS_lower_bound hn_pos (fun k _ => hx_mem k) hx_inj.injOn hhn_pos
        ⟨ht.1.1.1.le, ht.1.1.2.le⟩)
      (fun t => gammaS_le_inv hn_pos hx_inj.injOn hhn_pos t)
      hCn_nn hpt_En
  -- Pass to the limit n → ∞
  have hlhs_tend : Tendsto (fun n =>
      volume.real E - (∫ t in E, ∫ y in Eᶜ, KSeq n (t - y)) - 2 * volume.real (E \ En n))
      atTop (nhds (volume.real E)) := by
    simpa using ((tendsto_const_nhds (x := volume.real E)).sub hK_compl_tend).sub
      (hdiff_vol_tend.const_mul 2)
  have hrhs_tend : Tendsto (fun n => CSeq n * volume.real E) atTop (nhds ((1 / A) * volume.real E)) :=
    hC_tend.mul_const (volume.real E)
  have hlim_le : volume.real E ≤ (1 / A) * volume.real E :=
    le_of_tendsto_of_tendsto hlhs_tend hrhs_tend hmain_ev
  have hinv_lt : 1 / A < 1 := (div_lt_one hA_pos).mpr hA_gt1
  have hstrict : (1 / A) * volume.real E < 1 * volume.real E :=
    mul_lt_mul_of_pos_right hinv_lt hvol_pos
  linarith

/-- Main theorem: Proof of `Erdos1132.erdos_1132.parts.ii`. -/
theorem erdos_1132_parts_ii :
    ∀ x : ℕ → ℝ, (∀ k, x k ∈ Set.Icc (-1 : ℝ) 1) → Function.Injective x →
      ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
          (2 / Real.pi - ε) * Real.log n ≤ Erdos1132.lebesgueFunction n x t := by
  intro x hx_mem hx_inj
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  set Bad : Set ℝ := {t : ℝ | ¬ (t ∈ Ioo (-1 : ℝ) 1 →
    ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
      (2 / Real.pi - ε) * Real.log n ≤ Erdos1132.lebesgueFunction n x t)}
  let Q : Type := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < 2 / Real.pi}
  have hBad_sub : Bad ⊆ ⋃ (q : Q), ⋃ (N : ℕ),
      {t ∈ Ioo (-1 : ℝ) 1 | ∀ n ≥ N, Erdos1132.lebesgueFunction n x t ≤ (q.1 : ℝ) * Real.log n} := by
    intro t ht
    simp only [Bad, mem_ofPred_eq, Classical.not_imp, not_forall, Filter.not_frequently,
      Filter.eventually_atTop, not_le] at ht
    obtain ⟨ht_Ioo, ε, hε_pos, N, hN⟩ := ht
    have hlt_max : max (0 : ℝ) (2 / Real.pi - ε) < 2 / Real.pi :=
      max_lt (div_pos two_pos Real.pi_pos) (by linarith)
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hlt_max
    have hq_pos : 0 < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_gt
    have hq_gt_eps : 2 / Real.pi - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_gt
    refine mem_iUnion.mpr ⟨⟨q, hq_pos, hq_lt⟩, mem_iUnion.mpr ⟨max N 2, ht_Ioo, fun n hn => ?_⟩⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hlog_nn : 0 ≤ Real.log n :=
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).le
    have hlt := hN n hnN
    have hmul : (2 / Real.pi - ε) * Real.log n ≤ (q : ℝ) * Real.log n :=
      mul_le_mul_of_nonneg_right hq_gt_eps.le hlog_nn
    linarith
  refine measure_mono_null hBad_sub ?_
  refine measure_iUnion_null fun q => measure_iUnion_null fun N => ?_
  exact measure_low_set_eq_zero hx_mem hx_inj q.2.1 q.2.2 N

end Ws88Proof
