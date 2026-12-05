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

public import Constant6a.Ws48Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic Calculus Properties and Tail Cases for WS48

This file establishes the calculus properties of `G`, `Gp`, `q0`, `W0`, `W0p`, and `F0`,
the bilinear 4-corner lemma, the analytic tail cases (Cases 1, 2, 2b, 3 and 1D tail bounds),
and the reduction from positivity of `F0` on `0 < s ≤ σ` to Lemma S on `[0, 1]^2`.
-/

@[expose] public section

namespace Ws48

/-! ## Section 1: Properties of `G` and `Gp` -/

lemma G_eq_exp_mul_H {u : ℝ} (hu : 0 < u) : G u = Real.exp u * H (Real.exp (-u)) := by
  have _ := hu
  unfold G H
  rw [Real.log_exp]
  have h1 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -u * h1 - Real.log (1 - Real.exp (-u)) * h1

lemma G_pos {u : ℝ} (hu : 0 < u) : 0 < G u := by
  rw [G_eq_exp_mul_H hu]
  exact mul_pos (Real.exp_pos u)
    (H_pos (Real.exp_pos (-u)) (Real.exp_lt_one_iff.mpr (by linarith)))

lemma hasDerivAt_G {u : ℝ} (hu : 0 < u) : HasDerivAt G (Gp u) u := by
  have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1sub : 0 < 1 - Real.exp (-u) := by linarith
  have hne : 1 - Real.exp (-u) ≠ 0 := h1sub.ne'
  have hd_exp_neg : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-u)) u := by
    have h := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    rwa [mul_neg_one] at h
  have hd_inner : HasDerivAt (fun x => 1 - Real.exp (-x)) (Real.exp (-u)) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).sub hd_exp_neg
    rwa [zero_sub, neg_neg] at h
  have hd_log : HasDerivAt (fun x => Real.log (1 - Real.exp (-x)))
      (Real.exp (-u) / (1 - Real.exp (-u))) u :=
    hd_inner.log hne
  have hd_pre : HasDerivAt (fun x => Real.exp x - 1) (Real.exp u) u := by
    have h := (Real.hasDerivAt_exp u).sub (hasDerivAt_const u (1 : ℝ))
    rwa [sub_zero] at h
  have hd_prod := hd_pre.mul hd_log
  have hd_G := (hasDerivAt_id u).sub hd_prod
  have hmul : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcancel : (Real.exp u - 1) * (Real.exp (-u) / (1 - Real.exp (-u))) = 1 := by
    field_simp [hne]
    linarith [hmul]
  have hval : 1 - (Real.exp u * Real.log (1 - Real.exp (-u)) +
      (Real.exp u - 1) * (Real.exp (-u) / (1 - Real.exp (-u)))) = Gp u := by
    rw [hcancel]
    unfold Gp
    ring
  rw [hval] at hd_G
  exact hd_G

lemma Gp_pos {u : ℝ} (hu : 0 < u) : 0 < Gp u := by
  unfold Gp
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlog_neg : Real.log (1 - Real.exp (-u)) < 0 :=
    Real.log_neg (by linarith) (by linarith)
  have hpos : 0 < Real.exp u := Real.exp_pos u
  nlinarith

lemma strictMonoOn_G : StrictMonoOn G (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro u hu
    exact (hasDerivAt_G hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    rw [(hasDerivAt_G hu).deriv]
    exact Gp_pos hu

lemma mono_G {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : G u ≤ G v :=
  strictMonoOn_G.monotoneOn hu (lt_of_lt_of_le hu huv) huv

lemma hasDerivAt_Gp {u : ℝ} (hu : 0 < u) :
    HasDerivAt Gp
      (Real.exp u * (-Real.log (1 - Real.exp (-u)) - Real.exp (-u) / (1 - Real.exp (-u)))) u := by
  have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hne : 1 - Real.exp (-u) ≠ 0 := by linarith
  have hd_exp_neg : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-u)) u := by
    have h := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    rwa [mul_neg_one] at h
  have hd_inner : HasDerivAt (fun x => 1 - Real.exp (-x)) (Real.exp (-u)) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).sub hd_exp_neg
    rwa [zero_sub, neg_neg] at h
  have hd_log : HasDerivAt (fun x => Real.log (1 - Real.exp (-x)))
      (Real.exp (-u) / (1 - Real.exp (-u))) u :=
    hd_inner.log hne
  have hd_pre : HasDerivAt (fun x => -Real.exp x) (-Real.exp u) u :=
    (Real.hasDerivAt_exp u).neg
  have hd := hd_pre.mul hd_log
  have hval : -Real.exp u * Real.log (1 - Real.exp (-u)) +
      -Real.exp u * (Real.exp (-u) / (1 - Real.exp (-u))) =
      Real.exp u * (-Real.log (1 - Real.exp (-u)) - Real.exp (-u) / (1 - Real.exp (-u))) := by
    ring
  rw [hval] at hd
  exact hd

lemma Gpp_neg {u : ℝ} (hu : 0 < u) :
    Real.exp u * (-Real.log (1 - Real.exp (-u)) - Real.exp (-u) / (1 - Real.exp (-u))) < 0 := by
  set x : ℝ := 1 - Real.exp (-u)
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx0 : 0 < x := by linarith
  have hx1 : x < 1 := by linarith
  have hinv_gt : 1 < x⁻¹ := one_lt_inv₀ hx0 |>.mpr hx1
  have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr hx0) hinv_gt.ne'
  rw [Real.log_inv] at hlog
  have hsub : x⁻¹ - 1 = Real.exp (-u) / x := by
    field_simp [hx0.ne']
    linarith [show x = 1 - Real.exp (-u) from rfl]
  rw [hsub] at hlog
  have hneg : -Real.log x - Real.exp (-u) / x < 0 := by linarith
  exact mul_neg_of_pos_of_neg (Real.exp_pos u) hneg

lemma strictAntiOn_Gp : StrictAntiOn Gp (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro u hu
    exact (hasDerivAt_Gp hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    rw [(hasDerivAt_Gp hu).deriv]
    exact Gpp_neg hu

lemma G_le_tangent {u u0 : ℝ} (hu : 0 < u) (hu0 : 0 < u0) :
    G u ≤ G u0 + Gp u0 * (u - u0) := by
  rcases lt_trichotomy u u0 with hlt | rfl | hgt
  · have hcont : ContinuousOn G (Set.Icc u u0) := fun x hx =>
      (hasDerivAt_G (lt_of_lt_of_le hu hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo u u0, HasDerivAt G (Gp x) x := fun x hx =>
      hasDerivAt_G (lt_trans hu hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G Gp hlt hcont hdiff
    have hgp : Gp u0 < Gp c := strictAntiOn_Gp (lt_trans hu hc.1) hu0 hc.2
    have hsub : 0 < u0 - u := by linarith
    have hmul : Gp u0 * (u0 - u) < Gp c * (u0 - u) := mul_lt_mul_of_pos_right hgp hsub
    have heq : Gp c * (u0 - u) = G u0 - G u := by
      rw [hslope, div_mul_cancel₀ _ hsub.ne']
    linarith
  · linarith
  · have hcont : ContinuousOn G (Set.Icc u0 u) := fun x hx =>
      (hasDerivAt_G (lt_of_lt_of_le hu0 hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo u0 u, HasDerivAt G (Gp x) x := fun x hx =>
      hasDerivAt_G (lt_trans hu0 hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G Gp hgt hcont hdiff
    have hgp : Gp c < Gp u0 := strictAntiOn_Gp hu0 (lt_trans hu0 hc.1) hc.1
    have hsub : 0 < u - u0 := by linarith
    have hmul : Gp c * (u - u0) < Gp u0 * (u - u0) := mul_lt_mul_of_pos_right hgp hsub
    have heq : Gp c * (u - u0) = G u - G u0 := by
      rw [hslope, div_mul_cancel₀ _ hsub.ne']
    linarith

lemma G_ge_secant {a b u : ℝ} (ha : 0 < a) (hab : a < b) (h1 : a ≤ u) (h2 : u ≤ b) :
    ((b - u) * G a + (u - a) * G b) / (b - a) ≤ G u := by
  have hu : 0 < u := lt_of_lt_of_le ha h1
  have hb : 0 < b := lt_trans ha hab
  have hA := G_le_tangent ha hu
  have hB := G_le_tangent hb hu
  have hba : 0 < b - a := by linarith
  rw [div_le_iff₀ hba]
  have hbu : 0 ≤ b - u := by linarith
  have hua : 0 ≤ u - a := by linarith
  nlinarith

lemma G_sub_id_pos {u : ℝ} (hu : 0 < u) : 0 < G u - u := by
  unfold G
  have hexp_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlog_neg : Real.log (1 - Real.exp (-u)) < 0 :=
    Real.log_neg (by linarith) (by linarith)
  nlinarith

lemma G_sub_id_lt_one {u : ℝ} (hu : 0 < u) : G u - u < 1 := by
  unfold G
  set t : ℝ := Real.exp (-u)
  have ht0 : 0 < t := Real.exp_pos (-u)
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1t : 0 < 1 - t := by linarith
  have hinv_gt : 1 < (1 - t)⁻¹ := one_lt_inv₀ h1t |>.mpr (by linarith)
  have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr h1t) hinv_gt.ne'
  rw [Real.log_inv] at hlog
  have hsub : (1 - t)⁻¹ - 1 = t / (1 - t) := by
    field_simp [h1t.ne']
    ring
  rw [hsub] at hlog
  have hexp_sub : Real.exp u - 1 = (1 - t) / t := by
    have hmul : Real.exp u * t = 1 := by
      simp only [t, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [ht0.ne']
    linarith [hmul]
  have hpos : 0 < (1 - t) / t := div_pos h1t ht0
  have hprod : ((1 - t) / t) * (-Real.log (1 - t)) < ((1 - t) / t) * (t / (1 - t)) :=
    mul_lt_mul_of_pos_left hlog hpos
  have h1 : ((1 - t) / t) * (t / (1 - t)) = 1 := by
    field_simp [ht0.ne', h1t.ne']
  rw [h1] at hprod
  rw [hexp_sub]
  linarith

lemma strictMonoOn_G_sub_id : StrictMonoOn (fun u => G u - u) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro u hu
    exact ((hasDerivAt_G hu).sub (hasDerivAt_id u)).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    have hd : HasDerivAt (fun x => G x - x) (Gp u - 1) u :=
      (hasDerivAt_G hu).sub (hasDerivAt_id u)
    rw [hd.deriv]
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    unfold Gp
    set t : ℝ := Real.exp (-u)
    have ht0 : 0 < t := Real.exp_pos (-u)
    have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hlog := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 - t) (by linarith : 1 - t ≠ 1)
    have hmul : Real.exp u * t = 1 := by
      simp only [t, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos : 0 < Real.exp u := Real.exp_pos u
    nlinarith

lemma D_lt_G_sub_id {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    G s + G σ - G (s + σ) < G s - s := by
  have h := strictMonoOn_G_sub_id hσ (show (0 : ℝ) < s + σ by linarith) (by linarith)
  dsimp only at h
  linarith

lemma D_lt_one {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    G s + G σ - G (s + σ) < 1 :=
  lt_trans (D_lt_G_sub_id hs hσ) (G_sub_id_lt_one hs)

private lemma neg_log_one_sub_gt_quad {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t + t ^ 2 / 2 < -Real.log (1 - t) := by
  set k : ℝ → ℝ := fun x => -Real.log (1 - x) - x - x ^ 2 / 2
  have hk0 : k 0 = 0 := by simp [k]
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt k (x ^ 2 / (1 - x)) x := by
    intro x hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun y => 1 - y) (-1 : ℝ) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      rwa [zero_sub] at h
    have h2 : HasDerivAt (fun y => -Real.log (1 - y)) (1 / (1 - x)) x := by
      have h := (h1.log h1x).neg
      rw [show -(-1 / (1 - x)) = 1 / (1 - x) by ring] at h
      exact h
    have h3 : HasDerivAt (fun y => y ^ 2 / 2) x x := by
      have hp := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      rw [show ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = x by norm_num] at hp
      exact hp
    have h4 : HasDerivAt k (1 / (1 - x) - 1 - x) x :=
      (h2.sub (hasDerivAt_id x)).sub h3
    rw [show 1 / (1 - x) - 1 - x = x ^ 2 / (1 - x) by field_simp [h1x]; ring] at h4
    exact h4
  have hmono : StrictMonoOn k (Set.Ico (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
    · intro x hx
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have hcont : ContinuousAt k x := by
        refine (((continuousAt_const.sub continuousAt_id).log h1x).neg.sub
          continuousAt_id).sub ((continuousAt_id.pow 2).div_const 2)
      exact hcont.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hd x hx).deriv]
      exact div_pos (sq_pos_of_pos hx.1) (by linarith [hx.2])
  have hpos : k 0 < k t := hmono ⟨le_refl 0, by norm_num⟩ ⟨ht0.le, ht1⟩ ht0
  rw [hk0] at hpos
  dsimp only [k] at hpos
  linarith

private lemma neg_log_lt_rational {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    -Real.log t < 2 * (1 - t) / (t * (1 + t)) := by
  set h : ℝ → ℝ := fun x => 2 * (1 - x) / (x * (1 + x)) + Real.log x
  have hh1 : h 1 = 0 := by simp [h]
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt h ((x - 1) * (x ^ 2 + 5 * x + 2) / (x * (1 + x)) ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have hden : x * (1 + x) ≠ 0 := mul_ne_zero hx0 h1x
    have hnum : HasDerivAt (fun y => 2 * (1 - y)) (-2 : ℝ) x := by
      have h1 : HasDerivAt (fun y => 1 - y) (-1 : ℝ) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        rwa [zero_sub] at h
      have h2 := h1.const_mul (2 : ℝ)
      rw [show (2 : ℝ) * (-1) = -2 by norm_num] at h2
      exact h2
    have hd_den : HasDerivAt (fun y => y * (1 + y)) (1 + 2 * x) x := by
      have h1 : HasDerivAt (fun y => 1 + y) 1 x := by
        have h := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
        rwa [zero_add] at h
      have h2 : HasDerivAt (fun y => y * (1 + y)) (1 * (1 + x) + x * 1) x :=
        (hasDerivAt_id x).mul h1
      rw [show 1 * (1 + x) + x * 1 = 1 + 2 * x by ring] at h2
      exact h2
    have hq := hnum.div hd_den hden
    have hsum : HasDerivAt h
        ((-2 * (x * (1 + x)) - 2 * (1 - x) * (1 + 2 * x)) / (x * (1 + x)) ^ 2 + x⁻¹) x :=
      hq.add (Real.hasDerivAt_log hx0)
    rw [show (-2 * (x * (1 + x)) - 2 * (1 - x) * (1 + 2 * x)) / (x * (1 + x)) ^ 2 + x⁻¹ =
        (x - 1) * (x ^ 2 + 5 * x + 2) / (x * (1 + x)) ^ 2 by field_simp [hx0, h1x]; ring] at hsum
    exact hsum
  have hanti : StrictAntiOn h (Set.Ioc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) ?_ ?_
    · intro x hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have hden : x * (1 + x) ≠ 0 := mul_ne_zero hx0 (by linarith [hx.1])
      have hcont : ContinuousAt h x :=
        ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
          (continuousAt_id.mul (continuousAt_const.add continuousAt_id)) hden).add
          (Real.continuousAt_log hx0)
      exact hcont.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hd x hx).deriv]
      have hnum_neg : (x - 1) * (x ^ 2 + 5 * x + 2) < 0 := by nlinarith [hx.1, hx.2]
      have hden_pos : 0 < (x * (1 + x)) ^ 2 := sq_pos_of_pos (by nlinarith [hx.1])
      exact div_neg_of_neg_of_pos hnum_neg hden_pos
  have hgt : h 1 < h t := hanti ⟨ht0, ht1.le⟩ ⟨by norm_num, le_refl 1⟩ ht1
  rw [hh1] at hgt
  dsimp only [h] at hgt
  linarith

private lemma strictMonoOn_log_add_Gp : StrictMonoOn (fun u => Real.log u + Gp u) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro u hu
    exact ((Real.hasDerivAt_log hu.ne').add (hasDerivAt_Gp hu)).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    have hd : HasDerivAt (fun x => Real.log x + Gp x)
        (u⁻¹ + Real.exp u * (-Real.log (1 - Real.exp (-u)) - Real.exp (-u) / (1 - Real.exp (-u)))) u :=
      (Real.hasDerivAt_log hu.ne').add (hasDerivAt_Gp hu)
    rw [hd.deriv]
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    set t : ℝ := Real.exp (-u)
    have ht0 : 0 < t := Real.exp_pos (-u)
    have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1t : 0 < 1 - t := by linarith
    have hmul : Real.exp u * t = 1 := by
      simp only [t, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_inv : Real.exp u = t⁻¹ := eq_inv_of_mul_eq_one_left hmul
    have hu_eq : u = -Real.log t := by simp [t]
    have h1 := neg_log_one_sub_gt_quad ht0 ht1
    have h2 := neg_log_lt_rational ht0 ht1
    rw [← hu_eq] at h2
    have h3 : t * (1 + t) / (2 * (1 - t)) < u⁻¹ := by
      rw [div_lt_iff₀ (by linarith : 0 < 2 * (1 - t))]
      have h2' : u * (t * (1 + t)) < 2 * (1 - t) := by
        rwa [lt_div_iff₀ (by positivity : 0 < t * (1 + t))] at h2
      have hmul_inv : u⁻¹ * (2 * (1 - t)) > t * (1 + t) := by
        rw [gt_iff_lt, lt_inv_mul_iff₀ hu]
        linarith
      linarith
    have h4 : -t * (1 + t) / (2 * (1 - t)) <
        Real.exp u * (-Real.log (1 - t) - t / (1 - t)) := by
      rw [hexp_inv]
      have hstep : t⁻¹ * (t + t ^ 2 / 2 - t / (1 - t)) <
          t⁻¹ * (-Real.log (1 - t) - t / (1 - t)) :=
        mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr ht0)
      have halg : t⁻¹ * (t + t ^ 2 / 2 - t / (1 - t)) = -t * (1 + t) / (2 * (1 - t)) := by
        field_simp [ht0.ne', h1t.ne']
        ring
      linarith
    have hneg : -t * (1 + t) / (2 * (1 - t)) = -(t * (1 + t) / (2 * (1 - t))) := by ring
    linarith

lemma D_lt_entropy {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    G s + G σ - G (s + σ) < (s + σ) * H (s / (s + σ)) := by
  have hsσ : 0 < s + σ := by linarith
  have hH_eq : (s + σ) * H (s / (s + σ)) =
      (s + σ) * Real.log (s + σ) - s * Real.log s - σ * Real.log σ := by
    unfold H
    have hsub : 1 - s / (s + σ) = σ / (s + σ) := by
      field_simp [hsσ.ne']
      ring
    rw [hsub, Real.log_div hs.ne' hsσ.ne', Real.log_div hσ.ne' hsσ.ne']
    field_simp [hsσ.ne']
    ring
  rw [hH_eq]
  set Φ : ℝ → ℝ := fun a =>
    ((a + σ) * Real.log (a + σ) - a * Real.log a - σ * Real.log σ) -
      (G a + G σ - G (a + σ))
  have hd_Φ : ∀ a > 0,
      HasDerivAt Φ ((Real.log (a + σ) + Gp (a + σ)) - (Real.log a + Gp a)) a := by
    intro a ha
    have haσ : 0 < a + σ := by linarith
    have hd1 : HasDerivAt (fun x => (x + σ) * Real.log (x + σ)) (Real.log (a + σ) + 1) a := by
      have hadd : HasDerivAt (fun x => x + σ) 1 a := by
        have h := (hasDerivAt_id a).add (hasDerivAt_const a σ)
        rwa [add_zero] at h
      have hlog : HasDerivAt (fun x => Real.log (x + σ)) (1 / (a + σ)) a :=
        hadd.log haσ.ne'
      have hm : HasDerivAt (fun x => (x + σ) * Real.log (x + σ))
          (1 * Real.log (a + σ) + (a + σ) * (1 / (a + σ))) a :=
        hadd.mul hlog
      rw [show 1 * Real.log (a + σ) + (a + σ) * (1 / (a + σ)) = Real.log (a + σ) + 1 by
        field_simp [haσ.ne']] at hm
      exact hm
    have hd2 : HasDerivAt (fun x => x * Real.log x) (Real.log a + 1) a := by
      have hlog : HasDerivAt Real.log a⁻¹ a := Real.hasDerivAt_log ha.ne'
      have hm : HasDerivAt (fun x => x * Real.log x) (1 * Real.log a + a * a⁻¹) a :=
        (hasDerivAt_id a).mul hlog
      rw [show 1 * Real.log a + a * a⁻¹ = Real.log a + 1 by field_simp [ha.ne']] at hm
      exact hm
    have hd3 : HasDerivAt (fun x => G (x + σ)) (Gp (a + σ)) a := by
      have hadd : HasDerivAt (fun x => x + σ) 1 a := by
        have h := (hasDerivAt_id a).add (hasDerivAt_const a σ)
        rwa [add_zero] at h
      have hc := (hasDerivAt_G haσ).comp a hadd
      rwa [mul_one] at hc
    have hd_all : HasDerivAt Φ
        ((Real.log (a + σ) + 1 - (Real.log a + 1) - 0) - (Gp a + 0 - Gp (a + σ))) a :=
      ((hd1.sub hd2).sub (hasDerivAt_const a (σ * Real.log σ))).sub
        (((hasDerivAt_G ha).add (hasDerivAt_const a (G σ))).sub hd3)
    rw [show (Real.log (a + σ) + 1 - (Real.log a + 1) - 0) - (Gp a + 0 - Gp (a + σ)) =
        (Real.log (a + σ) + Gp (a + σ)) - (Real.log a + Gp a) by ring] at hd_all
    exact hd_all
  have hmono : StrictMonoOn Φ (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · intro a ha
      exact (hd_Φ a ha).continuousAt.continuousWithinAt
    · intro a ha
      rw [interior_Ioi] at ha
      rw [(hd_Φ a ha).deriv]
      have ha_pos : 0 < a := Set.mem_Ioi.mp ha
      have hlt := strictMonoOn_log_add_Gp ha (show (0 : ℝ) < a + σ by linarith) (by linarith)
      dsimp only at hlt
      linarith
  have htend_G : Filter.Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun a : ℝ => Real.exp a * H (Real.exp (-a))) :=
      Real.continuous_exp.mul (continuous_H.comp (Real.continuous_exp.comp continuous_neg))
    have ht1 : Filter.Tendsto (fun a : ℝ => Real.exp a * H (Real.exp (-a)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp 0 * H (Real.exp (-0)))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simp only [Real.exp_zero, neg_zero, H_one, mul_zero] at ht1
    refine ht1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (G_eq_exp_mul_H ha).symm
  have htend_Φ : Filter.Tendsto Φ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun a : ℝ => (a + σ) * Real.log (a + σ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ * Real.log σ)) := by
      have hc : ContinuousAt (fun a : ℝ => (a + σ) * Real.log (a + σ)) 0 := by
        refine (continuousAt_id.add continuousAt_const).mul ?_
        exact (continuousAt_id.add continuousAt_const).log (by simpa using hσ.ne')
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun a : ℝ => a * Real.log a)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun a : ℝ => a * Real.log a) 0 :=
        Real.continuous_mul_log.continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Filter.Tendsto (fun a : ℝ => G (a + σ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (G σ)) := by
      have hc : ContinuousAt (fun a : ℝ => G (a + σ)) 0 :=
        ((hasDerivAt_G (by simpa using hσ)).continuousAt).comp
          (continuousAt_id.add continuousAt_const)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hcomb := ((h1.sub h2).sub (tendsto_const_nhds (x := σ * Real.log σ))).sub
      ((htend_G.add (tendsto_const_nhds (x := G σ))).sub h3)
    simpa [Φ] using hcomb
  have hs2_pos : 0 < s / 2 := by linarith
  have hle : 0 ≤ Φ (s / 2) := by
    refine le_of_tendsto htend_Φ ?_
    have hmem : Set.Ioo (0 : ℝ) (s / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT hs2_pos
    filter_upwards [hmem] with a ha
    exact (hmono ha.1 hs2_pos ha.2).le
  have hlt : Φ (s / 2) < Φ s := hmono hs2_pos hs (by linarith)
  have hpos : 0 < Φ s := lt_of_le_of_lt hle hlt
  dsimp only [Φ] at hpos
  linarith

/-! ## Section 2: Properties of `q0` and `W0` -/

lemma q0_mem_Ioo {u : ℝ} (hu : 0 < u) : q0 u ∈ Set.Ioo (0 : ℝ) 1 :=
  g0_mem_Ioo (Real.exp_pos (-u)) (Real.exp_lt_one_iff.mpr (by linarith))

private lemma hasDerivAt_g0 (x : ℝ) :
    HasDerivAt g0 (2 * x * (1 + tau0 * (1 - x) * (1 - 2 * x))) x := by
  have heq : g0 = fun y => y ^ 2 * (1 + tau0 * (1 - y) ^ 2) := by
    ext y; exact g0_eq y
  rw [heq]
  have h1 : HasDerivAt (fun y => y ^ 2) (2 * x) x := by
    have h := hasDerivAt_pow 2 x
    rw [show ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x by norm_num] at h
    exact h
  have h2 : HasDerivAt (fun y => 1 - y) (-1 : ℝ) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    rwa [zero_sub] at h
  have h3 : HasDerivAt (fun y => (1 - y) ^ 2) (2 * (1 - x) * (-1)) x := by
    have hp : HasDerivAt (fun y => y ^ 2) (2 * (1 - x)) (1 - x) := by
      have h := hasDerivAt_pow 2 (1 - x)
      rw [show ((2 : ℕ) : ℝ) * (1 - x) ^ (2 - 1) = 2 * (1 - x) by norm_num] at h
      exact h
    exact hp.comp x h2
  have h4 : HasDerivAt (fun y => 1 + tau0 * (1 - y) ^ 2) (tau0 * (2 * (1 - x) * (-1))) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).add (h3.const_mul tau0)
    rwa [zero_add] at h
  have h5 : HasDerivAt (fun y => y ^ 2 * (1 + tau0 * (1 - y) ^ 2))
      (2 * x * (1 + tau0 * (1 - x) ^ 2) + x ^ 2 * (tau0 * (2 * (1 - x) * (-1)))) x :=
    h1.mul h4
  rw [show 2 * x * (1 + tau0 * (1 - x) ^ 2) + x ^ 2 * (tau0 * (2 * (1 - x) * (-1))) =
      2 * x * (1 + tau0 * (1 - x) * (1 - 2 * x)) by ring] at h5
  exact h5

private lemma strictMonoOn_g0 : StrictMonoOn g0 (Set.Ioo (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro x _
    exact (hasDerivAt_g0 x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_g0 x).deriv]
    have htau : tau0 = 49 / 100 := rfl
    have hfactor : 0 < 1 + tau0 * (1 - x) * (1 - 2 * x) := by
      rw [htau]
      nlinarith [hx.1, hx.2, sq_nonneg (x - 3 / 4)]
    exact mul_pos (by linarith [hx.1]) hfactor

lemma strictAntiOn_q0 : StrictAntiOn q0 (Set.Ioi 0) := by
  intro u hu v hv huv
  unfold q0
  have hu_pos : 0 < u := Set.mem_Ioi.mp hu
  have hv_pos : 0 < v := Set.mem_Ioi.mp hv
  have hu' : Real.exp (-u) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hv' : Real.exp (-v) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hexp : Real.exp (-v) < Real.exp (-u) := Real.exp_lt_exp.mpr (by linarith)
  exact strictMonoOn_g0 hv' hu' hexp

lemma W0_pos {u : ℝ} (hu : 0 < u) : 0 < W0 u :=
  mul_pos (Real.exp_pos _) (H_pos (q0_mem_Ioo hu).1 (q0_mem_Ioo hu).2)

/-- Derivative of `W0`. -/
noncomputable def W0p (u : ℝ) : ℝ :=
  2 * Real.exp (2 * u) * (-Real.log (1 - q0 u)) +
    2 * tau0 * Real.exp (-u) * (1 - Real.exp (-u)) * Real.log ((1 - q0 u) / q0 u)

private lemma hasDerivAt_H {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt H (Real.log ((1 - p) / p)) p := by
  unfold H
  have h1p : 0 < 1 - p := by linarith
  have hd1 : HasDerivAt (fun x => -x * Real.log x) (-Real.log p - 1) p := by
    have h : HasDerivAt (fun x => -x * Real.log x) (-1 * Real.log p + (-p) * p⁻¹) p :=
      (hasDerivAt_neg p).mul (Real.hasDerivAt_log hp0.ne')
    rw [show -1 * Real.log p + (-p) * p⁻¹ = -Real.log p - 1 by field_simp [hp0.ne']; ring] at h
    exact h
  have hd2 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x)) (-Real.log (1 - p) - 1) p := by
    have hsub : HasDerivAt (fun x => 1 - x) (-1 : ℝ) p := by
      have h := (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
      rwa [zero_sub] at h
    have h : HasDerivAt (fun x => (1 - x) * Real.log (1 - x))
        ((-1) * Real.log (1 - p) + (1 - p) * ((-1) / (1 - p))) p :=
      hsub.mul (hsub.log h1p.ne')
    rw [show (-1) * Real.log (1 - p) + (1 - p) * ((-1) / (1 - p)) = -Real.log (1 - p) - 1 by
      field_simp [h1p.ne']; ring] at h
    exact h
  have hsub_all : HasDerivAt (fun x => -x * Real.log x - (1 - x) * Real.log (1 - x))
      ((-Real.log p - 1) - (-Real.log (1 - p) - 1)) p :=
    hd1.sub hd2
  rw [show (-Real.log p - 1) - (-Real.log (1 - p) - 1) = Real.log ((1 - p) / p) by
    rw [Real.log_div h1p.ne' hp0.ne']; ring] at hsub_all
  exact hsub_all

lemma hasDerivAt_W0 {u : ℝ} (hu : 0 < u) : HasDerivAt W0 (W0p u) u := by
  have hq := q0_mem_Ioo hu
  set x : ℝ := Real.exp (-u)
  have hd_x : HasDerivAt (fun t => Real.exp (-t)) (-x) u := by
    have h := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    rwa [mul_neg_one] at h
  have hd_q0 : HasDerivAt q0 (-2 * q0 u + 2 * tau0 * x ^ 3 * (1 - x)) u := by
    have hcomp := (hasDerivAt_g0 x).comp u hd_x
    have hq_eq : q0 u = x ^ 2 * (1 + tau0 * (1 - x) ^ 2) := g0_eq x
    rw [show 2 * x * (1 + tau0 * (1 - x) * (1 - 2 * x)) * (-x) =
        -2 * q0 u + 2 * tau0 * x ^ 3 * (1 - x) by rw [hq_eq]; ring] at hcomp
    exact hcomp
  have hd_Hq0 : HasDerivAt (fun t => H (q0 t))
      (Real.log ((1 - q0 u) / q0 u) * (-2 * q0 u + 2 * tau0 * x ^ 3 * (1 - x))) u :=
    (hasDerivAt_H hq.1 hq.2).comp u hd_q0
  have hd_exp2 : HasDerivAt (fun t => Real.exp (2 * t)) (2 * Real.exp (2 * u)) u := by
    have h2 : HasDerivAt (fun t => 2 * t) 2 u := by
      have h := (hasDerivAt_id u).const_mul (2 : ℝ)
      rwa [mul_one] at h
    have hc := (Real.hasDerivAt_exp (2 * u)).comp u h2
    rwa [mul_comm] at hc
  have hd_W0 : HasDerivAt W0
      (2 * Real.exp (2 * u) * H (q0 u) +
        Real.exp (2 * u) * (Real.log ((1 - q0 u) / q0 u) *
          (-2 * q0 u + 2 * tau0 * x ^ 3 * (1 - x)))) u :=
    hd_exp2.mul hd_Hq0
  have h1q : 0 < 1 - q0 u := by linarith [hq.2]
  have hexp_x3 : Real.exp (2 * u) * x ^ 3 = x := by
    have hx3 : x ^ 3 = Real.exp (-3 * u) := by
      simp only [x, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hx3, ← Real.exp_add]
    congr 1; ring
  have hderiv_eq : 2 * Real.exp (2 * u) * H (q0 u) +
      Real.exp (2 * u) * (Real.log ((1 - q0 u) / q0 u) *
        (-2 * q0 u + 2 * tau0 * x ^ 3 * (1 - x))) = W0p u := by
    unfold W0p H
    rw [Real.log_div h1q.ne' hq.1.ne']
    linear_combination
      2 * tau0 * (1 - x) * (Real.log (1 - q0 u) - Real.log (q0 u)) * hexp_x3
  rw [hderiv_eq] at hd_W0
  exact hd_W0

lemma W0p_pos {u : ℝ} (hu : 0 < u) : 0 < W0p u := by
  unfold W0p
  have hq := q0_mem_Ioo hu
  have h1q : 0 < 1 - q0 u := by linarith [hq.2]
  rw [Real.log_div h1q.ne' hq.1.ne']
  set x : ℝ := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos (-u)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp2 : 1 < Real.exp (2 * u) := Real.one_lt_exp_iff.mpr (by linarith)
  have hlog1 : 0 < -Real.log (1 - q0 u) := by
    linarith [Real.log_neg h1q (by linarith [hq.1] : 1 - q0 u < 1)]
  have hlog2 : 0 < -Real.log (q0 u) := by
    linarith [Real.log_neg hq.1 hq.2]
  have htau : tau0 = 49 / 100 := rfl
  have hc1 : 0 < Real.exp (2 * u) - tau0 * x * (1 - x) := by
    have hprod : tau0 * x * (1 - x) < 1 := by
      rw [htau]
      nlinarith
    linarith
  have hc2 : 0 < 2 * tau0 * x * (1 - x) := by
    rw [htau]; nlinarith
  have hrew : 2 * Real.exp (2 * u) * -Real.log (1 - q0 u) +
      2 * tau0 * x * (1 - x) * (Real.log (1 - q0 u) - Real.log (q0 u)) =
      2 * (Real.exp (2 * u) - tau0 * x * (1 - x)) * (-Real.log (1 - q0 u)) +
      2 * tau0 * x * (1 - x) * (-Real.log (q0 u)) := by ring
  rw [hrew]
  nlinarith

lemma strictMonoOn_W0 : StrictMonoOn W0 (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro u hu
    exact (hasDerivAt_W0 hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    rw [(hasDerivAt_W0 hu).deriv]
    exact W0p_pos hu

lemma mono_W0 {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : W0 u ≤ W0 v :=
  strictMonoOn_W0.monotoneOn hu (lt_of_lt_of_le hu huv) huv

lemma W0p_ge_box_bound {u1 u2 u : ℝ} (hu1 : 0 < u1) (h1 : u1 ≤ u) (h2 : u ≤ u2) :
    2 * Real.exp (2 * u1) * (-Real.log (1 - q0 u2)) +
      (if 0 ≤ Real.log ((1 - q0 u1) / q0 u1) then
        2 * tau0 * Real.exp (-u2) * (1 - Real.exp (-u1)) * Real.log ((1 - q0 u1) / q0 u1)
      else
        2 * tau0 * Real.exp (-u1) * (1 - Real.exp (-u2)) * Real.log ((1 - q0 u1) / q0 u1)) ≤
      W0p u := by
  have hu : 0 < u := lt_of_lt_of_le hu1 h1
  have hu2 : 0 < u2 := lt_of_lt_of_le hu h2
  have hq1 := q0_mem_Ioo hu1
  have hqu := q0_mem_Ioo hu
  have hq2 := q0_mem_Ioo hu2
  have hq_le1 : q0 u ≤ q0 u1 := strictAntiOn_q0.antitoneOn hu1 hu h1
  have hq_le2 : q0 u2 ≤ q0 u := strictAntiOn_q0.antitoneOn hu hu2 h2
  have hterm1 : 2 * Real.exp (2 * u1) * (-Real.log (1 - q0 u2)) ≤
      2 * Real.exp (2 * u) * (-Real.log (1 - q0 u)) := by
    have he : 2 * Real.exp (2 * u1) ≤ 2 * Real.exp (2 * u) := by
      gcongr
    have hl : -Real.log (1 - q0 u2) ≤ -Real.log (1 - q0 u) := by
      have hsub : 1 - q0 u ≤ 1 - q0 u2 := by linarith
      have hlog : Real.log (1 - q0 u) ≤ Real.log (1 - q0 u2) :=
        Real.log_le_log (by linarith [hqu.2]) hsub
      linarith
    have hl_nonneg : 0 ≤ -Real.log (1 - q0 u2) := by
      linarith [Real.log_neg (by linarith [hq2.2] : 0 < 1 - q0 u2) (by linarith [hq2.1])]
    exact mul_le_mul he hl hl_nonneg (by positivity)
  have hratio : (1 - q0 u1) / q0 u1 ≤ (1 - q0 u) / q0 u := by
    rw [div_le_div_iff₀ hq1.1 hqu.1]
    nlinarith
  have hlog_le : Real.log ((1 - q0 u1) / q0 u1) ≤ Real.log ((1 - q0 u) / q0 u) :=
    Real.log_le_log (div_pos (by linarith [hq1.2]) hq1.1) hratio
  have htau_pos : 0 < tau0 := tau0_pos
  have hexp_lo : Real.exp (-u2) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  have hexp_hi : Real.exp (-u) ≤ Real.exp (-u1) := Real.exp_le_exp.mpr (by linarith)
  have h1e_lo : 1 - Real.exp (-u1) ≤ 1 - Real.exp (-u) := by linarith
  have h1e_hi : 1 - Real.exp (-u) ≤ 1 - Real.exp (-u2) := by linarith
  have h1e1_pos : 0 < 1 - Real.exp (-u1) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -u1 < 0)]
  have h1eu_pos : 0 < 1 - Real.exp (-u) := by linarith
  have hpref_lo : 2 * tau0 * Real.exp (-u2) * (1 - Real.exp (-u1)) ≤
      2 * tau0 * Real.exp (-u) * (1 - Real.exp (-u)) := by
    have h_a : 2 * tau0 * Real.exp (-u2) ≤ 2 * tau0 * Real.exp (-u) := by
      nlinarith [htau_pos]
    exact mul_le_mul h_a h1e_lo h1e1_pos.le (by positivity)
  have hpref_hi : 2 * tau0 * Real.exp (-u) * (1 - Real.exp (-u)) ≤
      2 * tau0 * Real.exp (-u1) * (1 - Real.exp (-u2)) := by
    have h_a : 2 * tau0 * Real.exp (-u) ≤ 2 * tau0 * Real.exp (-u1) := by
      nlinarith [htau_pos]
    exact mul_le_mul h_a h1e_hi h1eu_pos.le (by positivity)
  unfold W0p
  split_ifs with hsign
  · have hterm2 : 2 * tau0 * Real.exp (-u2) * (1 - Real.exp (-u1)) *
        Real.log ((1 - q0 u1) / q0 u1) ≤
        2 * tau0 * Real.exp (-u) * (1 - Real.exp (-u)) *
        Real.log ((1 - q0 u) / q0 u) :=
      mul_le_mul hpref_lo hlog_le hsign (by positivity)
    linarith
  · push Not at hsign
    have hstep1 : 2 * tau0 * Real.exp (-u1) * (1 - Real.exp (-u2)) *
        Real.log ((1 - q0 u1) / q0 u1) ≤
        2 * tau0 * Real.exp (-u) * (1 - Real.exp (-u)) *
        Real.log ((1 - q0 u1) / q0 u1) :=
      mul_le_mul_of_nonpos_right hpref_hi hsign.le
    have hstep2 : 2 * tau0 * Real.exp (-u) * (1 - Real.exp (-u)) *
        Real.log ((1 - q0 u1) / q0 u1) ≤
        2 * tau0 * Real.exp (-u) * (1 - Real.exp (-u)) *
        Real.log ((1 - q0 u) / q0 u) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    linarith

lemma sqrt_W0_linear_lower {u1 u2 L u : ℝ} (hu1 : 0 < u1) (h1 : u1 ≤ u) (h2 : u ≤ u2)
    (hL : 2 * Real.sqrt (W0 u2) * L ≤
      2 * Real.exp (2 * u1) * (-Real.log (1 - q0 u2)) +
        (if 0 ≤ Real.log ((1 - q0 u1) / q0 u1) then
          2 * tau0 * Real.exp (-u2) * (1 - Real.exp (-u1)) * Real.log ((1 - q0 u1) / q0 u1)
        else
          2 * tau0 * Real.exp (-u1) * (1 - Real.exp (-u2)) * Real.log ((1 - q0 u1) / q0 u1))) :
    Real.sqrt (W0 u1) + L * (u - u1) ≤ Real.sqrt (W0 u) := by
  set f : ℝ → ℝ := fun t => Real.sqrt (W0 t) - L * t
  have hd : ∀ t ∈ Set.Icc u1 u2,
      HasDerivAt f (W0p t / (2 * Real.sqrt (W0 t)) - L) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hu1 ht.1
    have hsqrt : HasDerivAt (fun x => Real.sqrt (W0 x))
        (W0p t / (2 * Real.sqrt (W0 t))) t :=
      (hasDerivAt_W0 ht_pos).sqrt (W0_pos ht_pos).ne'
    have hlin : HasDerivAt (fun x => L * x) L t := by
      simpa using (hasDerivAt_id t).const_mul L
    exact hsqrt.sub hlin
  have hmono : MonotoneOn f (Set.Icc u1 u2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc u1 u2) ?_ ?_ ?_
    · intro t ht
      exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_icc : t ∈ Set.Icc u1 u2 := interior_subset ht
      have ht_pos : 0 < t := lt_of_lt_of_le hu1 ht_icc.1
      rw [(hd t ht_icc).deriv]
      have hsq_pos : 0 < Real.sqrt (W0 t) := Real.sqrt_pos.mpr (W0_pos ht_pos)
      have hW0p_pos : 0 < W0p t := W0p_pos ht_pos
      rcases le_or_gt 0 L with hL0 | hL0
      · have hsq_le : Real.sqrt (W0 t) ≤ Real.sqrt (W0 u2) :=
          Real.sqrt_le_sqrt (mono_W0 ht_pos ht_icc.2)
        have hbox := W0p_ge_box_bound hu1 ht_icc.1 ht_icc.2
        have hmul : 2 * Real.sqrt (W0 t) * L ≤ W0p t := by
          calc 2 * Real.sqrt (W0 t) * L
              ≤ 2 * Real.sqrt (W0 u2) * L := by nlinarith
            _ ≤ W0p t := le_trans hL hbox
        have hdiv : L ≤ W0p t / (2 * Real.sqrt (W0 t)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        linarith
      · have hdiv_pos : 0 < W0p t / (2 * Real.sqrt (W0 t)) := by positivity
        linarith
  have hu12 : u1 ≤ u2 := le_trans h1 h2
  have hle := hmono ⟨le_refl u1, hu12⟩ ⟨h1, h2⟩ h1
  dsimp only [f] at hle
  linarith

/-! ## Bilinear 4-Corner Lemma and Symmetry of `F0` -/

lemma F0_symm (s σ : ℝ) : F0 s σ = F0 σ s := by
  unfold F0
  rw [add_comm s σ, add_comm (G s) (G σ), mul_comm (W0 s) (W0 σ)]

lemma affine_ge_min_endpoints {p q a b x m : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b)
    (ha : m ≤ p * a + q) (hb : m ≤ p * b + q) :
    m ≤ p * x + q := by
  rcases le_or_gt 0 p with hp | hp <;> nlinarith

lemma bilinear_ge_min_corners {A B C D a b c d x y m : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d)
    (h1 : m ≤ A * a * c + B * a + C * c + D)
    (h2 : m ≤ A * a * d + B * a + C * d + D)
    (h3 : m ≤ A * b * c + B * b + C * c + D)
    (h4 : m ≤ A * b * d + B * b + C * d + D) :
    m ≤ A * x * y + B * x + C * y + D := by
  have hy_a : m ≤ (A * a + C) * y + (B * a + D) :=
    affine_ge_min_endpoints hy1 hy2 (by linarith) (by linarith)
  have hy_b : m ≤ (A * b + C) * y + (B * b + D) :=
    affine_ge_min_endpoints hy1 hy2 (by linarith) (by linarith)
  have hxy : m ≤ (A * y + B) * x + (C * y + D) :=
    affine_ge_min_endpoints hx1 hx2 (by linarith) (by linarith)
  linarith

/-! ## Section 3: Analytic Cases 1, 2, 2b, 3 and Tails -/

private lemma F0_eq_sub_D (s σ : ℝ) :
    F0 s σ = beta0 * Real.sqrt (W0 s * W0 σ) - (G s + G σ - G (s + σ)) / (2 * m0) := by
  unfold F0
  rw [alpha0_eq]
  ring

private lemma entropy_le_two_sqrt {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) (hle : s ≤ σ) :
    (s + σ) * H (s / (s + σ)) ≤ 2 * Real.sqrt (s * σ) := by
  have hsσ : 0 < s + σ := by linarith
  set r : ℝ := σ / s
  have hr1 : 1 ≤ r := (one_le_div hs).mpr hle
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hH_rew : (s + σ) * H (s / (s + σ)) =
      s * Real.log (1 + r) + σ * Real.log (1 + r⁻¹) := by
    unfold H
    have h1 : 1 - s / (s + σ) = σ / (s + σ) := by field_simp [hsσ.ne']; ring
    rw [h1]
    have h2 : 1 + r = (s + σ) / s := by simp only [r]; field_simp [hs.ne']
    have h3 : 1 + r⁻¹ = (s + σ) / σ := by simp only [r]; field_simp [hs.ne', hσ.ne']; ring
    rw [h2, h3, Real.log_div hs.ne' hsσ.ne', Real.log_div hσ.ne' hsσ.ne',
      Real.log_div hsσ.ne' hs.ne', Real.log_div hsσ.ne' hσ.ne']
    field_simp [hsσ.ne']
    ring
  rw [hH_rew]
  have hterm2 : σ * Real.log (1 + r⁻¹) ≤ s := by
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + r⁻¹)
    have hmul : σ * Real.log (1 + r⁻¹) ≤ σ * r⁻¹ :=
      mul_le_mul_of_nonneg_left (by linarith) hσ.le
    have hsr : σ * r⁻¹ = s := by simp only [r]; field_simp [hs.ne', hσ.ne']
    linarith
  have hlog1 : Real.log (1 + r) ≤ 2 * (Real.sqrt (1 + r) - 1) := by
    have hsq_pos : 0 < Real.sqrt (1 + r) := Real.sqrt_pos.mpr (by linarith)
    have hlog_sq : Real.log (1 + r) = 2 * Real.log (Real.sqrt (1 + r)) := by
      calc Real.log (1 + r)
          = Real.log (Real.sqrt (1 + r) ^ 2) := by rw [Real.sq_sqrt (by linarith)]
        _ = 2 * Real.log (Real.sqrt (1 + r)) := by rw [Real.log_pow]; ring
    rw [hlog_sq]
    linarith [Real.log_le_sub_one_of_pos hsq_pos]
  have hsqrt_diff : 2 * (Real.sqrt (1 + r) - Real.sqrt r) ≤ 1 := by
    have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    have hs1r_pos : 0 < Real.sqrt (1 + r) := Real.sqrt_pos.mpr (by linarith)
    have hsum_ge : 2 ≤ Real.sqrt (1 + r) + Real.sqrt r := by
      have h1 : 1 ≤ Real.sqrt r := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hr1
      have h2 : 1 ≤ Real.sqrt (1 + r) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + r) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hdiff_mul : (Real.sqrt (1 + r) - Real.sqrt r) * (Real.sqrt (1 + r) + Real.sqrt r) = 1 := by
      have h1 := Real.sq_sqrt (by linarith : 0 ≤ 1 + r)
      have h2 := Real.sq_sqrt hr0.le
      nlinarith
    nlinarith
  have hcomb : s * Real.log (1 + r) + σ * Real.log (1 + r⁻¹) ≤ 2 * s * Real.sqrt r := by
    have hlin : Real.log (1 + r) + 1 ≤ 2 * Real.sqrt r := by linarith
    nlinarith
  have hsqrt_eq : s * Real.sqrt r = Real.sqrt (s * σ) := by
    have hsr : s ^ 2 * r = s * σ := by simp only [r]; field_simp [hs.ne']
    calc s * Real.sqrt r
        = Real.sqrt (s ^ 2) * Real.sqrt r := by rw [Real.sqrt_sq hs.le]
      _ = Real.sqrt (s ^ 2 * r) := by rw [← Real.sqrt_mul (sq_nonneg s)]
      _ = Real.sqrt (s * σ) := by rw [hsr]
  linarith

private lemma W0_ge_ten_mul_small {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 512) :
    10 * u ≤ W0 u := by
  set x : ℝ := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos (-u)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx_ge : 1 - u ≤ x := by
    linarith [Real.add_one_le_exp (-u)]
  have h1x_le : 1 - x ≤ u := by linarith
  have h1x_ge : (512 / 513 : ℝ) * u ≤ 1 - x := by
    have hexp_ge : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hmul : Real.exp u * x = 1 := by
      simp only [x, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hx_le : x ≤ 1 / (1 + u) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + u)]
      nlinarith
    have h1 : u / (1 + u) ≤ 1 - x := by
      have : 1 - 1 / (1 + u) = u / (1 + u) := by field_simp [show 1 + u ≠ 0 by linarith]; ring
      linarith
    have h2 : (512 / 513 : ℝ) * u ≤ u / (1 + u) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + u)]
      nlinarith
    linarith
  have h1q_eq : 1 - q0 u = (1 - x) * (1 + x - tau0 * x ^ 2 * (1 - x)) := by
    unfold q0
    rw [g0_eq]
    ring
  have hq := q0_mem_Ioo hu0
  have h1q_pos : 0 < 1 - q0 u := by linarith [hq.2]
  have htau : tau0 = 49 / 100 := rfl
  have hfactor_le : 1 + x - tau0 * x ^ 2 * (1 - x) ≤ 2 := by
    rw [htau]; nlinarith [sq_nonneg x]
  have hfactor_ge : (199 / 100 : ℝ) ≤ 1 + x - tau0 * x ^ 2 * (1 - x) := by
    rw [htau]
    have hx_lo : (511 / 512 : ℝ) ≤ x := by linarith
    have hx2_le : x ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h1q_le : 1 - q0 u ≤ 1 / 256 := by
    rw [h1q_eq]; nlinarith
  have h1q_ge : (198 / 100 : ℝ) * u ≤ 1 - q0 u := by
    rw [h1q_eq]; nlinarith
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hneg_log : (552 / 100 : ℝ) ≤ -Real.log (1 - q0 u) := by
    have hle : Real.log (1 - q0 u) ≤ Real.log (1 / 256) :=
      Real.log_le_log h1q_pos h1q_le
    have h256 : Real.log (1 / 256 : ℝ) = -(8 * Real.log 2) := by
      have : (1 / 256 : ℝ) = ((2 : ℝ) ^ (8 : ℕ))⁻¹ := by norm_num
      rw [this, Real.log_inv, Real.log_pow]
      norm_num
    linarith
  have hW_ge : (1 - q0 u) * (-Real.log (1 - q0 u)) ≤ W0 u := by
    unfold W0 H
    have hexp2 : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
    have hterm1 : 0 ≤ -q0 u * Real.log (q0 u) := by
      have hlogq : Real.log (q0 u) < 0 := Real.log_neg hq.1 hq.2
      nlinarith [hq.1]
    have hH_ge : (1 - q0 u) * (-Real.log (1 - q0 u)) ≤
        -q0 u * Real.log (q0 u) - (1 - q0 u) * Real.log (1 - q0 u) := by linarith
    have hH_nonneg : 0 ≤ (1 - q0 u) * (-Real.log (1 - q0 u)) := by nlinarith
    nlinarith
  have hprod : 10 * u ≤ (1 - q0 u) * (-Real.log (1 - q0 u)) := by
    nlinarith
  linarith

lemma F0_pos_case3 {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    (hs_le : s ≤ 1 / 512) (hσ_le : σ ≤ 1 / 512) : 0 < F0 s σ := by
  suffices hmain : ∀ a b : ℝ, 0 < a → 0 < b → a ≤ b → a ≤ 1 / 512 → b ≤ 1 / 512 →
      0 < F0 a b by
    rcases le_total s σ with hle | hle
    · exact hmain s σ hs hσ hle hs_le hσ_le
    · rw [F0_symm]; exact hmain σ s hσ hs hle hσ_le hs_le
  intro a b ha hb hab ha_le hb_le
  rw [F0_eq_sub_D]
  have hD : G a + G b - G (a + b) < 2 * Real.sqrt (a * b) :=
    lt_of_lt_of_le (D_lt_entropy ha hb) (entropy_le_two_sqrt ha hb hab)
  have hWa : 10 * a ≤ W0 a := W0_ge_ten_mul_small ha ha_le
  have hWb : 10 * b ≤ W0 b := W0_ge_ten_mul_small hb hb_le
  have hWab : (10 * Real.sqrt (a * b)) ^ 2 ≤ W0 a * W0 b := by
    have hsq : (Real.sqrt (a * b)) ^ 2 = a * b := Real.sq_sqrt (by positivity)
    nlinarith
  have hsqrt_W : 10 * Real.sqrt (a * b) ≤ Real.sqrt (W0 a * W0 b) := by
    have h1 := Real.sqrt_le_sqrt hWab
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hsqrt_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hm0 : m0 = 2469 / 4000 := rfl
  have hbeta0 : beta0 = 469 / 2469 := rfl
  rw [hm0, hbeta0]
  have hdiv : (G a + G b - G (a + b)) / (2 * (2469 / 4000 : ℝ)) =
      (2000 / 2469 : ℝ) * (G a + G b - G (a + b)) := by ring
  rw [hdiv]
  linarith

lemma F0_pos_case2 (hW : 1 / (2 * m0) < beta0 * W0 (3 / 2))
    {s σ : ℝ} (hs : 3 / 2 ≤ s) (hσ : 3 / 2 ≤ σ) : 0 < F0 s σ := by
  have hs0 : 0 < s := by linarith
  have hσ0 : 0 < σ := by linarith
  rw [F0_eq_sub_D]
  have hD : (G s + G σ - G (s + σ)) / (2 * m0) < 1 / (2 * m0) :=
    div_lt_div_of_pos_right (D_lt_one hs0 hσ0) (by linarith [m0_pos])
  have hWs : W0 (3 / 2) ≤ W0 s := mono_W0 (by norm_num) hs
  have hWσ : W0 (3 / 2) ≤ W0 σ := mono_W0 (by norm_num) hσ
  have hW32_pos : 0 < W0 (3 / 2) := W0_pos (by norm_num)
  have hsq : W0 (3 / 2) ^ 2 ≤ W0 s * W0 σ := by nlinarith
  have hsqrt : W0 (3 / 2) ≤ Real.sqrt (W0 s * W0 σ) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hW32_pos.le] at h1
  have hbeta : beta0 * W0 (3 / 2) ≤ beta0 * Real.sqrt (W0 s * W0 σ) :=
    mul_le_mul_of_nonneg_left hsqrt beta0_pos.le
  linarith

lemma F0_pos_case2b (hW : 1 / (2 * m0) < beta0 * Real.sqrt (W0 (7 / 32) * W0 7))
    {s σ : ℝ} (hs : 7 / 32 ≤ s) (hσ : 7 ≤ σ) : 0 < F0 s σ := by
  have hs0 : 0 < s := by linarith
  have hσ0 : 0 < σ := by linarith
  rw [F0_eq_sub_D]
  have hD : (G s + G σ - G (s + σ)) / (2 * m0) < 1 / (2 * m0) :=
    div_lt_div_of_pos_right (D_lt_one hs0 hσ0) (by linarith [m0_pos])
  have hWs : W0 (7 / 32) ≤ W0 s := mono_W0 (by norm_num) hs
  have hWσ : W0 7 ≤ W0 σ := mono_W0 (by norm_num) hσ
  have hprod : W0 (7 / 32) * W0 7 ≤ W0 s * W0 σ :=
    mul_le_mul hWs hWσ (W0_pos (by norm_num)).le (W0_pos hs0).le
  have hsqrt : Real.sqrt (W0 (7 / 32) * W0 7) ≤ Real.sqrt (W0 s * W0 σ) :=
    Real.sqrt_le_sqrt hprod
  have hbeta : beta0 * Real.sqrt (W0 (7 / 32) * W0 7) ≤ beta0 * Real.sqrt (W0 s * W0 σ) :=
    mul_le_mul_of_nonneg_left hsqrt beta0_pos.le
  linarith

lemma F0_pos_case1
    (hW : ∀ v > 0, (3 / 2) * G v ≤ W0 v)
    (hG : ∀ v > 0, 9 * G v ≤ G (32 * v))
    {s σ : ℝ} (hs : 0 < s) (hσ : 32 * s ≤ σ) : 0 < F0 s σ := by
  have hσ0 : 0 < σ := by linarith
  rw [F0_eq_sub_D]
  have hD : G s + G σ - G (s + σ) < G s := by
    linarith [D_lt_G_sub_id hs hσ0]
  have hWs : (3 / 2) * G s ≤ W0 s := hW s hs
  have hWσ : (27 / 2) * G s ≤ W0 σ := by
    have h1 := hW σ hσ0
    have h2 : G (32 * s) ≤ G σ := mono_G (by linarith) hσ
    have h3 := hG s hs
    linarith
  have hGs : 0 < G s := G_pos hs
  have hsq : ((9 / 2) * G s) ^ 2 ≤ W0 s * W0 σ := by nlinarith
  have hsqrt : (9 / 2) * G s ≤ Real.sqrt (W0 s * W0 σ) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith)] at h1
  have hm0 : m0 = 2469 / 4000 := rfl
  have hbeta0 : beta0 = 469 / 2469 := rfl
  rw [hm0, hbeta0]
  have hdiv : (G s + G σ - G (s + σ)) / (2 * (2469 / 4000 : ℝ)) =
      (2000 / 2469 : ℝ) * (G s + G σ - G (s + σ)) := by ring
  rw [hdiv]
  linarith

lemma W0_ge_three_halves_G_small {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 1024) :
    (3 / 2) * G v ≤ W0 v := by
  set x : ℝ := Real.exp (-v)
  set t : ℝ := 1 - x
  have hx0 : 0 < x := Real.exp_pos (-v)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ht0 : 0 < t := by linarith
  have hx_ge : 1 - v ≤ x := by linarith [Real.add_one_le_exp (-v)]
  have ht_le : t ≤ 1 / 1024 := by linarith
  have hx_lo : (1023 / 1024 : ℝ) ≤ x := by linarith
  have hmul_ex : Real.exp v * x = 1 := by
    simp only [x, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_sub : Real.exp v - 1 = t / x := by
    field_simp [hx0.ne']; linarith [hmul_ex]
  have hexp_sub_le : Real.exp v - 1 ≤ (1024 / 1023 : ℝ) * t := by
    rw [hexp_sub, div_le_iff₀ hx0]
    nlinarith
  have hv_le : v ≤ (1024 / 1023 : ℝ) * t := by
    have hv_eq : v = Real.log x⁻¹ := by simp [x]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
    have hinv : x⁻¹ - 1 = t / x := by field_simp [hx0.ne']; linarith
    have hle : v ≤ t / x := by linarith
    have hle2 : t / x ≤ (1024 / 1023 : ℝ) * t := by
      rw [div_le_iff₀ hx0]; nlinarith
    linarith
  have hlogt_neg : 0 < -Real.log t := by
    linarith [Real.log_neg ht0 (by linarith : t < 1)]
  have hG_le : G v ≤ (1024 / 1023 : ℝ) * t * (1 - Real.log t) := by
    unfold G
    have h1 : (Real.exp v - 1) * (-Real.log t) ≤ (1024 / 1023 : ℝ) * t * (-Real.log t) :=
      mul_le_mul_of_nonneg_right hexp_sub_le hlogt_neg.le
    have h2 : v - (Real.exp v - 1) * Real.log (1 - Real.exp (-v)) =
        v + (Real.exp v - 1) * (-Real.log t) := by ring
    linarith
  have h1q_eq : 1 - q0 v = t * (1 + x - tau0 * x ^ 2 * t) := by
    unfold q0
    rw [g0_eq]
    ring
  set c : ℝ := 1 + x - tau0 * x ^ 2 * t
  have htau : tau0 = 49 / 100 := rfl
  have hc_le : c ≤ 2 := by
    dsimp only [c]; rw [htau]; nlinarith [sq_nonneg x]
  have hc_ge : (199 / 100 : ℝ) ≤ c := by
    dsimp only [c]; rw [htau]
    have hx2_le : x ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hc_pos : 0 < c := by linarith
  have hq := q0_mem_Ioo hv0
  have hW_ge : (1 - q0 v) * (-Real.log (1 - q0 v)) ≤ W0 v := by
    unfold W0 H
    have hexp2 : 1 ≤ Real.exp (2 * v) := Real.one_le_exp (by linarith)
    have hterm1 : 0 ≤ -q0 v * Real.log (q0 v) := by
      have hlogq : Real.log (q0 v) < 0 := Real.log_neg hq.1 hq.2
      nlinarith [hq.1]
    have h1q_pos : 0 < 1 - q0 v := by linarith [hq.2]
    have hlog1q_neg : Real.log (1 - q0 v) < 0 := Real.log_neg h1q_pos (by linarith [hq.1])
    have hH_nonneg : 0 ≤ (1 - q0 v) * (-Real.log (1 - q0 v)) := by nlinarith
    have hH_ge : (1 - q0 v) * (-Real.log (1 - q0 v)) ≤
        -q0 v * Real.log (q0 v) - (1 - q0 v) * Real.log (1 - q0 v) := by linarith
    nlinarith
  have hlog_1q : Real.log (1 - q0 v) ≤ Real.log t + Real.log 2 := by
    rw [h1q_eq, Real.log_mul ht0.ne' hc_pos.ne']
    linarith [Real.log_le_log hc_pos hc_le]
  have hneg_logt_ge : 10 * Real.log 2 ≤ -Real.log t := by
    have hle : Real.log t ≤ Real.log (1 / 1024 : ℝ) := Real.log_le_log ht0 ht_le
    have h1024 : Real.log (1 / 1024 : ℝ) = -(10 * Real.log 2) := by
      have : (1 / 1024 : ℝ) = ((2 : ℝ) ^ (10 : ℕ))⁻¹ := by norm_num
      rw [this, Real.log_inv, Real.log_pow]
      norm_num
    linarith
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hW_ge2 : (199 / 100 : ℝ) * t * (-Real.log t - Real.log 2) ≤
      (1 - q0 v) * (-Real.log (1 - q0 v)) := by
    have hpos_diff : 0 ≤ -Real.log t - Real.log 2 := by linarith
    have h1 : (199 / 100 : ℝ) * t ≤ 1 - q0 v := by rw [h1q_eq]; nlinarith
    have h2 : -Real.log t - Real.log 2 ≤ -Real.log (1 - q0 v) := by linarith
    exact mul_le_mul h1 h2 hpos_diff (by linarith [hq.2])
  have hcore : (3 / 2 : ℝ) * (1024 / 1023 : ℝ) * (1 - Real.log t) ≤
      (199 / 100 : ℝ) * (-Real.log t - Real.log 2) := by
    linarith
  have hscaled : (3 / 2 : ℝ) * ((1024 / 1023 : ℝ) * t * (1 - Real.log t)) ≤
      (199 / 100 : ℝ) * t * (-Real.log t - Real.log 2) := by
    nlinarith
  linarith

lemma W0_ge_three_halves_G_large {v : ℝ} (hv : 2 ≤ v) :
    (3 / 2) * G v ≤ W0 v := by
  have hv0 : 0 < v := by linarith
  have hG_lt : G v < v + 1 := by linarith [G_sub_id_lt_one hv0]
  set x : ℝ := Real.exp (-v)
  have hx0 : 0 < x := Real.exp_pos (-v)
  have he2_gt : (7 : ℝ) < Real.exp 2 := by
    have h1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith
  have hexpv_gt : (7 : ℝ) < Real.exp v := lt_of_lt_of_le he2_gt (Real.exp_le_exp.mpr hv)
  have hmul_ex : Real.exp v * x = 1 := by
    simp only [x, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hx_lt : x < 1 / 7 := by
    nlinarith
  set a : ℝ := 1 + tau0 * (1 - x) ^ 2
  have htau : tau0 = 49 / 100 := rfl
  have ha_ge : (34 / 25 : ℝ) ≤ a := by
    dsimp only [a]; rw [htau]
    have h1x : (6 / 7 : ℝ) < 1 - x := by linarith
    nlinarith
  have ha_le : a ≤ 149 / 100 := by
    dsimp only [a]; rw [htau]
    have h1x : 1 - x < 1 := by linarith
    have h1x0 : 0 < 1 - x := by linarith
    nlinarith
  have ha_pos : 0 < a := by linarith
  have hq_eq : q0 v = Real.exp (-2 * v) * a := by
    unfold q0
    rw [g0_eq]
    have hx2 : x ^ 2 = Real.exp (-2 * v) := by
      simp only [x, ← Real.exp_nat_mul]
      congr 1; ring
    rw [hx2]
  have hexp2_q : Real.exp (2 * v) * q0 v = a := by
    rw [hq_eq, ← mul_assoc, ← Real.exp_add]
    have : 2 * v + -2 * v = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  have hq_lt : q0 v < 1 / 25 := by
    rw [hq_eq]
    have he2v : Real.exp (2 * v) * Real.exp (-2 * v) = 1 := by
      rw [← Real.exp_add]
      have : 2 * v + -2 * v = 0 := by ring
      rw [this, Real.exp_zero]
    have he2v_gt : (49 : ℝ) < Real.exp (2 * v) := by
      have : Real.exp (2 * v) = Real.exp v * Real.exp v := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; nlinarith
    have hem2v_lt : Real.exp (-2 * v) < 1 / 49 := by nlinarith
    nlinarith
  have hlog_a : Real.log a ≤ 49 / 100 := by
    linarith [Real.log_le_sub_one_of_pos ha_pos]
  have hlog_q : -Real.log (q0 v) = 2 * v - Real.log a := by
    rw [hq_eq, Real.log_mul (Real.exp_pos _).ne' ha_pos.ne', Real.log_exp]
    ring
  have hq := q0_mem_Ioo hv0
  have h1q_pos : 0 < 1 - q0 v := by linarith [hq.2]
  have hlog_1q : q0 v ≤ -Real.log (1 - q0 v) := by
    linarith [Real.log_le_sub_one_of_pos h1q_pos]
  have hW_ge : a * (2 * v - Real.log a + (1 - q0 v)) ≤ W0 v := by
    unfold W0 H
    have h1 : Real.exp (2 * v) * (-q0 v * Real.log (q0 v)) = a * (2 * v - Real.log a) := by
      have : Real.exp (2 * v) * (-q0 v * Real.log (q0 v)) =
          (Real.exp (2 * v) * q0 v) * (-Real.log (q0 v)) := by ring
      rw [this, hexp2_q, hlog_q]
    have h2 : a * (1 - q0 v) ≤ Real.exp (2 * v) * (-(1 - q0 v) * Real.log (1 - q0 v)) := by
      have hmul : (1 - q0 v) * q0 v ≤ (1 - q0 v) * (-Real.log (1 - q0 v)) :=
        mul_le_mul_of_nonneg_left hlog_1q h1q_pos.le
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (2 * v)).le
      have hlhs : Real.exp (2 * v) * ((1 - q0 v) * q0 v) = a * (1 - q0 v) := by
        linear_combination (1 - q0 v) * hexp2_q
      have hrhs : Real.exp (2 * v) * ((1 - q0 v) * -Real.log (1 - q0 v)) =
          Real.exp (2 * v) * (-(1 - q0 v) * Real.log (1 - q0 v)) := by ring
      linarith
    have hsplit : Real.exp (2 * v) * (-q0 v * Real.log (q0 v) - (1 - q0 v) * Real.log (1 - q0 v)) =
        Real.exp (2 * v) * (-q0 v * Real.log (q0 v)) +
        Real.exp (2 * v) * (-(1 - q0 v) * Real.log (1 - q0 v)) := by ring
    linarith
  have hbracket : 2 * v + 47 / 100 ≤ 2 * v - Real.log a + (1 - q0 v) := by linarith
  have hW_ge2 : (34 / 25 : ℝ) * (2 * v + 47 / 100) ≤ W0 v := by nlinarith
  linarith

lemma G_32_ge_nine_G_small {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 128) :
    9 * G v ≤ G (32 * v) := by
  -- Upper bound on G v
  have h1ev_le : 1 - Real.exp (-v) ≤ v := by
    linarith [Real.add_one_le_exp (-v)]
  have hexpv_le : Real.exp v ≤ 128 / 127 := by
    have h1 : (127 / 128 : ℝ) ≤ Real.exp (-v) := by
      linarith [Real.add_one_le_exp (-v)]
    have hmul : Real.exp v * Real.exp (-v) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos v]
  have hexpv_sub_le : Real.exp v - 1 ≤ (128 / 127 : ℝ) * v := by
    have h1 : Real.exp v - 1 = Real.exp v * (1 - Real.exp (-v)) := by
      have hmul : Real.exp v * Real.exp (-v) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    rw [h1]
    have h1e_pos : 0 ≤ 1 - Real.exp (-v) := by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -v < 0)]
    exact mul_le_mul hexpv_le h1ev_le h1e_pos (by norm_num)
  have h1ev_ge : (128 / 129 : ℝ) * v ≤ 1 - Real.exp (-v) := by
    have hexp_ge : 1 + v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
    have hmul : Real.exp v * Real.exp (-v) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hx_le : Real.exp (-v) ≤ 1 / (1 + v) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + v)]
      nlinarith [Real.exp_pos (-v)]
    have h1 : v / (1 + v) ≤ 1 - Real.exp (-v) := by
      have : 1 - 1 / (1 + v) = v / (1 + v) := by field_simp [show 1 + v ≠ 0 by linarith]; ring
      linarith
    have h2 : (128 / 129 : ℝ) * v ≤ v / (1 + v) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + v)]
      nlinarith
    linarith
  have hneg_log_v_le : -Real.log (1 - Real.exp (-v)) ≤ -Real.log v + 1 / 128 := by
    have h1 : Real.log ((128 / 129 : ℝ) * v) ≤ Real.log (1 - Real.exp (-v)) :=
      Real.log_le_log (by positivity) h1ev_ge
    rw [Real.log_mul (by norm_num) hv0.ne'] at h1
    have h2 : -Real.log (128 / 129 : ℝ) ≤ 1 / 128 := by
      have hinv : -Real.log (128 / 129 : ℝ) = Real.log (129 / 128 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      rw [hinv]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 129 / 128)]
    linarith
  have hneg_log_pos : 0 ≤ -Real.log (1 - Real.exp (-v)) := by
    have hlt : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith [Real.log_neg (by linarith : 0 < 1 - Real.exp (-v)) (by linarith [Real.exp_pos (-v)])]
  have hG_le : G v ≤ v * ((128 / 127 : ℝ) * (-Real.log v) + 129 / 127) := by
    unfold G
    have h1 : (Real.exp v - 1) * (-Real.log (1 - Real.exp (-v))) ≤
        ((128 / 127 : ℝ) * v) * (-Real.log v + 1 / 128) :=
      mul_le_mul hexpv_sub_le hneg_log_v_le hneg_log_pos (by positivity)
    linarith
  -- Lower bound on G (32 * v)
  set w : ℝ := 32 * v
  have hw0 : 0 < w := by linarith
  have hw_le : w ≤ 1 / 4 := by linarith
  have hexpw_ge : w ≤ Real.exp w - 1 := by linarith [Real.add_one_le_exp w]
  have h1ew_le : 1 - Real.exp (-w) ≤ w := by linarith [Real.add_one_le_exp (-w)]
  have h1ew_pos : 0 < 1 - Real.exp (-w) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -w < 0)]
  have hneg_logw_ge : -Real.log v - 5 * Real.log 2 ≤ -Real.log (1 - Real.exp (-w)) := by
    have h1 : Real.log (1 - Real.exp (-w)) ≤ Real.log w := Real.log_le_log h1ew_pos h1ew_le
    have h2 : Real.log w = 5 * Real.log 2 + Real.log v := by
      dsimp only [w]
      have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [Real.log_mul (by norm_num) hv0.ne', h32, Real.log_pow]
      norm_num
    linarith
  have hneg_logv_ge : 7 * Real.log 2 ≤ -Real.log v := by
    have h1 : Real.log v ≤ Real.log (1 / 128 : ℝ) := Real.log_le_log hv0 hv1
    have h128 : Real.log (1 / 128 : ℝ) = -(7 * Real.log 2) := by
      have : (1 / 128 : ℝ) = ((2 : ℝ) ^ (7 : ℕ))⁻¹ := by norm_num
      rw [this, Real.log_inv, Real.log_pow]
      norm_num
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hGw_ge : 32 * v * (1 - Real.log v - 5 * Real.log 2) ≤ G (32 * v) := by
    unfold G
    have hnonneg : 0 ≤ -Real.log v - 5 * Real.log 2 := by linarith
    have h1 : w * (-Real.log v - 5 * Real.log 2) ≤
        (Real.exp w - 1) * (-Real.log (1 - Real.exp (-w))) :=
      mul_le_mul hexpw_ge hneg_logw_ge hnonneg (by linarith)
    dsimp only [w] at h1
    linarith
  have hcore : 9 * ((128 / 127 : ℝ) * (-Real.log v) + 129 / 127) ≤
      32 * (1 - Real.log v - 5 * Real.log 2) := by
    linarith
  nlinarith

lemma G_32_ge_nine_G_large {v : ℝ} (hv : 1 / 2 ≤ v) : 9 * G v ≤ G (32 * v) := by
  have hv0 : 0 < v := by linarith
  have h1 : G v < v + 1 := by linarith [G_sub_id_lt_one hv0]
  have h2 : 32 * v < G (32 * v) := by linarith [G_sub_id_pos (show (0 : ℝ) < 32 * v by linarith)]
  linarith

/-! ## Section 4: Reduction to Lemma S on `[0, 1]^2` -/

lemma lemma_S_of_F0_pos
    (hF : ∀ s σ, 0 < s → s ≤ σ → 0 < F0 s σ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (x * H y + y * H x) / m0 ≤
        2 * alpha0 * H (x * y) + 2 * beta0 * Real.sqrt (H (g0 x) * H (g0 y)) := by
  intro x hx y hy
  have hg0_zero : g0 0 = 0 := by rw [g0_eq]; norm_num
  have hg0_one : g0 1 = 1 := by rw [g0_eq]; norm_num
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [H_zero, hg0_zero]
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [H_zero, hg0_zero]
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp [H_one, hg0_one, alpha0_eq]
    ring_nf
    exact le_refl _
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · simp [H_one, hg0_one, alpha0_eq]
    ring_nf
    exact le_refl _
  -- Interior case: x, y ∈ (0, 1)
  set s : ℝ := -Real.log x
  set σ : ℝ := -Real.log y
  have hs : 0 < s := by
    dsimp only [s]; linarith [Real.log_neg hx0 hx1]
  have hσ : 0 < σ := by
    dsimp only [σ]; linarith [Real.log_neg hy0 hy1]
  have hx_eq : Real.exp (-s) = x := by
    simp only [s, neg_neg, Real.exp_log hx0]
  have hy_eq : Real.exp (-σ) = y := by
    simp only [σ, neg_neg, Real.exp_log hy0]
  have hxy_eq : Real.exp (-(s + σ)) = x * y := by
    rw [neg_add, Real.exp_add, hx_eq, hy_eq]
  have hHx : H x = x * G s := by
    have h := G_eq_exp_mul_H hs
    rw [hx_eq] at h
    have hmul : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hx_eq] at hmul
    linear_combination -x * h - H x * hmul
  have hHy : H y = y * G σ := by
    have h := G_eq_exp_mul_H hσ
    rw [hy_eq] at h
    have hmul : Real.exp (-σ) * Real.exp σ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hy_eq] at hmul
    linear_combination -y * h - H y * hmul
  have hHxy : H (x * y) = (x * y) * G (s + σ) := by
    have hsσ : 0 < s + σ := by linarith
    have h := G_eq_exp_mul_H hsσ
    rw [hxy_eq] at h
    have hmul : Real.exp (-(s + σ)) * Real.exp (s + σ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hxy_eq] at hmul
    linear_combination -(x * y) * h - H (x * y) * hmul
  have hHgx : H (g0 x) = x ^ 2 * W0 s := by
    unfold W0 q0
    rw [hx_eq]
    have hx2 : Real.exp (-2 * s) = x ^ 2 := by
      rw [show -2 * s = -s + -s by ring, Real.exp_add, hx_eq]; ring
    have hmul : Real.exp (-2 * s) * Real.exp (2 * s) = 1 := by
      rw [← Real.exp_add, show -2 * s + 2 * s = 0 by ring, Real.exp_zero]
    rw [hx2] at hmul
    linear_combination -H (g0 x) * hmul
  have hHgy : H (g0 y) = y ^ 2 * W0 σ := by
    unfold W0 q0
    rw [hy_eq]
    have hy2 : Real.exp (-2 * σ) = y ^ 2 := by
      rw [show -2 * σ = -σ + -σ by ring, Real.exp_add, hy_eq]; ring
    have hmul : Real.exp (-2 * σ) * Real.exp (2 * σ) = 1 := by
      rw [← Real.exp_add, show -2 * σ + 2 * σ = 0 by ring, Real.exp_zero]
    rw [hy2] at hmul
    linear_combination -H (g0 y) * hmul
  have hsqrt : Real.sqrt (H (g0 x) * H (g0 y)) = (x * y) * Real.sqrt (W0 s * W0 σ) := by
    rw [hHgx, hHgy]
    have hrew : x ^ 2 * W0 s * (y ^ 2 * W0 σ) = (x * y) ^ 2 * (W0 s * W0 σ) := by ring
    rw [hrew, Real.sqrt_mul (sq_nonneg (x * y)), Real.sqrt_sq (by positivity)]
  have hF_pos : 0 < F0 s σ := by
    rcases le_total s σ with hle | hle
    · exact hF s σ hs hle
    · rw [F0_symm]; exact hF σ s hσ hle
  have hxy_pos : 0 < x * y := mul_pos hx0 hy0
  have hdiff : 2 * alpha0 * H (x * y) + 2 * beta0 * Real.sqrt (H (g0 x) * H (g0 y)) -
      (x * H y + y * H x) / m0 = 2 * (x * y) * F0 s σ := by
    rw [hHx, hHy, hHxy, hsqrt]
    unfold F0
    field_simp [m0_pos.ne']
    ring
  have hpos : 0 < 2 * (x * y) * F0 s σ := by positivity
  linarith

end Ws48
