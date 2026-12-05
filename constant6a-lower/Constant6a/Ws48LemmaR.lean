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
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma R for WS48 (`H(g0 x) * H(g0 y) ≤ H(r0 x y)^2`)

Proves the Example 5 entropy inequality `H (g0 x) * H (g0 y) ≤ H (r0 x y) ^ 2` for all
`x, y ∈ [0, 1]` with `ell0 = 7/10`, `tau0 = 49/100`, using only elementary 1D calculus
(Mean Value Theorem) and an exact `(3, 3)` Bernstein certificate on `[0, 7/10]^2`.
-/

@[expose] public section

namespace Ws48

/-- First derivative of binary entropy: `H'(u) = log ((1 - u) / u)`. -/
noncomputable def Hp (u : ℝ) : ℝ := Real.log ((1 - u) / u)

/-- Second derivative of binary entropy: `H''(u) = -1 / (u * (1 - u))`. -/
noncomputable def Hpp (u : ℝ) : ℝ := -1 / (u * (1 - u))

/-- Log-entropy `Λ(u) = log (H u)`. -/
noncomputable def Lam (u : ℝ) : ℝ := Real.log (H u)

/-- First derivative of `Λ`: `Λ'(u) = H'(u) / H(u)`. -/
noncomputable def Lamp (u : ℝ) : ℝ := Hp u / H u

/-- Second derivative of `Λ`: `Λ''(u) = (H''(u) * H(u) - H'(u)^2) / H(u)^2`. -/
noncomputable def Lampp (u : ℝ) : ℝ := (Hpp u * H u - Hp u ^ 2) / H u ^ 2

/-- Elasticity `M(u) = u * H'(u) / H(u)`. -/
noncomputable def Mfun (u : ℝ) : ℝ := u * Hp u / H u

lemma hasDerivAt_H {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt H (Hp u) u := by
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_ne : 1 - u ≠ 0 := ne_of_gt h1u_pos
  have ha : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id' u).fun_neg
  have hb : HasDerivAt (fun t : ℝ => Real.log t) u⁻¹ u := Real.hasDerivAt_log hu_ne
  have h1 : HasDerivAt (fun t : ℝ => -t * Real.log t) (-Real.log u - 1) u := by
    refine (ha.fun_mul hb).congr_deriv ?_
    field_simp [hu_ne]
    ring
  have hc : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
    refine ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv ?_
    ring
  have hd : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - u)) u :=
    hc.log h1u_ne
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-Real.log (1 - u) - 1) u := by
    refine (hc.fun_mul hd).congr_deriv ?_
    field_simp [h1u_ne]
    ring
  refine (h1.fun_sub h2).congr_deriv ?_
  unfold Hp
  rw [Real.log_div h1u_ne hu_ne]
  ring

lemma hasDerivAt_Hp {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt Hp (Hpp u) u := by
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_ne : 1 - u ≠ 0 := ne_of_gt h1u_pos
  have hc : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
    refine ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).congr_deriv ?_
    ring
  have hdiv : HasDerivAt (fun t : ℝ => (1 - t) / t) (-1 / u ^ 2) u := by
    refine (hc.fun_div (hasDerivAt_id' u) hu_ne).congr_deriv ?_
    field_simp [hu_ne]
    ring
  have hpos : (1 - u) / u ≠ 0 := div_ne_zero h1u_ne hu_ne
  refine (hdiv.log hpos).congr_deriv ?_
  unfold Hpp
  field_simp [hu_ne, h1u_ne]

lemma hasDerivAt_Lam {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt Lam (Lamp u) u := by
  have hH_ne : H u ≠ 0 := ne_of_gt (H_pos hu0 hu1)
  exact (hasDerivAt_H hu0 hu1).log hH_ne

lemma hasDerivAt_Lamp {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt Lamp (Lampp u) u := by
  have hH_ne : H u ≠ 0 := ne_of_gt (H_pos hu0 hu1)
  refine ((hasDerivAt_Hp hu0 hu1).fun_div (hasDerivAt_H hu0 hu1) hH_ne).congr_deriv ?_
  unfold Lampp
  ring

lemma Hp_pos {u : ℝ} (hu0 : 0 < u) (hu_half : u < 1 / 2) : 0 < Hp u := by
  unfold Hp
  apply Real.log_pos
  rw [one_lt_div hu0]
  linarith

lemma Hp_nonpos {u : ℝ} (hu_half : 1 / 2 ≤ u) (hu1 : u < 1) : Hp u ≤ 0 := by
  unfold Hp
  apply Real.log_nonpos
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_le_one (by linarith)]
    linarith

lemma Lamp_pos {u : ℝ} (hu0 : 0 < u) (hu_half : u < 1 / 2) : 0 < Lamp u :=
  div_pos (Hp_pos hu0 hu_half) (H_pos hu0 (by linarith))

lemma Mfun_nonpos {u : ℝ} (hu_half : 1 / 2 ≤ u) (hu1 : u < 1) : Mfun u ≤ 0 := by
  unfold Mfun
  have hH : 0 < H u := H_pos (by linarith) hu1
  have hHp : Hp u ≤ 0 := Hp_nonpos hu_half hu1
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hHp) hH.le

/-- Lemma 4.1: For `u ∈ (0, 1/2)`, `1 / u + 1 / (1 - u) + Λ''(u) / Λ'(u) < 0`. -/
lemma entropy_one_variable {u : ℝ} (hu0 : 0 < u) (hu_half : u < 1 / 2) :
    1 / u + 1 / (1 - u) + Lampp u / Lamp u < 0 := by
  have hu1 : u < 1 := by linarith
  have h1u : 0 < 1 - u := by linarith
  have hH : 0 < H u := H_pos hu0 hu1
  have hlam : 0 < Hp u := Hp_pos hu0 hu_half
  set lam := Hp u with hlam_def
  set q := -Real.log (1 - u) with hq_def
  have hq_pos : 0 < q := by
    have : Real.log (1 - u) < 0 := Real.log_neg h1u (by linarith)
    linarith
  have hH_eq : H u = u * lam + q := by
    rw [hlam_def, hq_def]
    unfold H Hp
    rw [Real.log_div (ne_of_gt h1u) (ne_of_gt hu0)]
    ring
  have hident : -(1 / u + 1 / (1 - u) + Lampp u / Lamp u) =
      (q * (1 - lam) + u * lam * (1 - u * lam)) / (u * (1 - u) * lam * H u) := by
    unfold Lampp Lamp Hpp
    rw [← hlam_def]
    have hu_ne : u ≠ 0 := ne_of_gt hu0
    have h1u_ne : 1 - u ≠ 0 := ne_of_gt h1u
    have hH_ne : H u ≠ 0 := ne_of_gt hH
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    field_simp [hu_ne, h1u_ne, hH_ne, hlam_ne]
    rw [hH_eq]
    ring
  have hden : 0 < u * (1 - u) * lam * H u := by positivity
  suffices hnum : 0 < q * (1 - lam) + u * lam * (1 - u * lam) by
    have hpos : 0 < -(1 / u + 1 / (1 - u) + Lampp u / Lamp u) := by
      rw [hident]
      exact div_pos hnum hden
    linarith
  by_cases hlam1 : lam ≤ 1
  · have hq_term : 0 ≤ q * (1 - lam) := mul_nonneg hq_pos.le (by linarith)
    have hul : u * lam < 1 := by nlinarith
    have h2 : 0 < u * lam * (1 - u * lam) := mul_pos (mul_pos hu0 hlam) (by linarith)
    linarith
  · push Not at hlam1
    -- q = -log(1 - u) = log(1 + u/(1-u)) ≤ u/(1-u)
    have hq_le : q ≤ u / (1 - u) := by
      rw [hq_def]
      have hpos_inv : 0 < (1 - u)⁻¹ := inv_pos.mpr h1u
      have hlog : Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos hpos_inv
      rw [Real.log_inv] at hlog
      have hsub : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [ne_of_gt h1u]; ring
      linarith
    have hstep1 : (u / (1 - u)) * (1 - lam) + u * lam * (1 - u * lam) ≤
        q * (1 - lam) + u * lam * (1 - u * lam) := by
      have : (u / (1 - u)) * (1 - lam) ≤ q * (1 - lam) := by nlinarith
      linarith
    have hrew : (u / (1 - u)) * (1 - lam) + u * lam * (1 - u * lam) =
        (u / (1 - u)) * (1 - u * lam * (lam + 1) + u ^ 2 * lam ^ 2) := by
      field_simp [ne_of_gt h1u]
      ring
    have hexp_eq : Real.exp lam = (1 - u) / u := by
      rw [hlam_def]
      unfold Hp
      exact Real.exp_log (div_pos h1u hu0)
    have hexp_lt : Real.exp lam < 1 / u := by
      rw [hexp_eq]
      exact div_lt_div_of_pos_right (by linarith) hu0
    have hpoly_le : 1 + lam + lam ^ 2 / 2 + lam ^ 3 / 6 ≤ Real.exp lam := by
      have hsum := Real.sum_le_exp_of_nonneg hlam.le 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hpoly_gt : lam * (lam + 1) < 1 + lam + lam ^ 2 / 2 + lam ^ 3 / 6 := by
      have hident2 : (1 + lam + lam ^ 2 / 2 + lam ^ 3 / 6) - lam * (lam + 1) =
          (lam - 2) ^ 2 * (lam + 1) / 6 + 1 / 3 := by ring
      have hsq : 0 ≤ (lam - 2) ^ 2 * (lam + 1) / 6 := by positivity
      linarith
    have hlt_inv : lam * (lam + 1) < 1 / u := by linarith
    have hul_lt : u * lam * (lam + 1) < 1 := by
      have hmul := mul_lt_mul_of_pos_left hlt_inv hu0
      have hu_inv : u * (1 / u) = 1 := by field_simp [ne_of_gt hu0]
      linarith
    have hpos_fac : 0 < 1 - u * lam * (lam + 1) + u ^ 2 * lam ^ 2 := by
      have : 0 ≤ u ^ 2 * lam ^ 2 := by positivity
      linarith
    have hpos_lhs : 0 < (u / (1 - u)) * (1 - u * lam * (lam + 1) + u ^ 2 * lam ^ 2) :=
      mul_pos (div_pos hu0 h1u) hpos_fac
    linarith

/-- Express `G v` in terms of `H (exp (-v))`. -/
private lemma lemmaR_G_eq_exp_mul_H {v : ℝ} : G v = Real.exp v * H (Real.exp (-v)) := by
  unfold G H
  rw [Real.log_exp]
  have h1 : Real.exp v * Real.exp (-v) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp v * (-(Real.exp (-v) * (-v)) - (1 - Real.exp (-v)) * Real.log (1 - Real.exp (-v))) =
      Real.exp v * Real.exp (-v) * v - (Real.exp v - Real.exp v * Real.exp (-v)) * Real.log (1 - Real.exp (-v)) := by
    ring
  calc v - (Real.exp v - 1) * Real.log (1 - Real.exp (-v))
      = Real.exp v * Real.exp (-v) * v - (Real.exp v - Real.exp v * Real.exp (-v)) * Real.log (1 - Real.exp (-v)) := by
          rw [h1]; ring
    _ = Real.exp v * (-(Real.exp (-v) * (-v)) - (1 - Real.exp (-v)) * Real.log (1 - Real.exp (-v))) := h2.symm
    _ = Real.exp v * (-Real.exp (-v) * -v - (1 - Real.exp (-v)) * Real.log (1 - Real.exp (-v))) := by ring

private lemma lemmaR_G_pos_of_pos {v : ℝ} (hv : 0 < v) : 0 < G v := by
  rw [lemmaR_G_eq_exp_mul_H]
  have he_lt : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact mul_pos (Real.exp_pos v) (H_pos (Real.exp_pos (-v)) he_lt)

private lemma lemmaR_hasDerivAt_G_pos {v : ℝ} (hv : 0 < v) : HasDerivAt G (Gp v) v := by
  have he_lt : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1e_pos : 0 < 1 - Real.exp (-v) := by linarith
  have h1e_ne : 1 - Real.exp (-v) ≠ 0 := ne_of_gt h1e_pos
  have h_exp_neg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-v)) v := by
    refine ((hasDerivAt_id' v).fun_neg.exp).congr_deriv ?_
    ring
  have h_sub : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-v)) v := by
    refine ((hasDerivAt_const v (1 : ℝ)).fun_sub h_exp_neg).congr_deriv ?_
    ring
  have h_log : HasDerivAt (fun t : ℝ => Real.log (1 - Real.exp (-t)))
      (Real.exp (-v) / (1 - Real.exp (-v))) v :=
    h_sub.log h1e_ne
  have h_fac : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp v) v := by
    refine ((Real.hasDerivAt_exp v).fun_sub (hasDerivAt_const v (1 : ℝ))).congr_deriv ?_
    ring
  have h_prod := h_fac.fun_mul h_log
  have h_all := (hasDerivAt_id' v).fun_sub h_prod
  have hexp_mul : Real.exp v * Real.exp (-v) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine h_all.congr_deriv ?_
  unfold Gp
  have hcancel : (Real.exp v - 1) * (Real.exp (-v) / (1 - Real.exp (-v))) = 1 := by
    have hnum : (Real.exp v - 1) * Real.exp (-v) = 1 - Real.exp (-v) := by
      calc (Real.exp v - 1) * Real.exp (-v) = Real.exp v * Real.exp (-v) - Real.exp (-v) := by ring
        _ = 1 - Real.exp (-v) := by rw [hexp_mul]
    rw [← mul_div_assoc, hnum, div_self h1e_ne]
  linarith

private lemma lemmaR_hasDerivAt_Gp_pos {v : ℝ} (hv : 0 < v) :
    HasDerivAt Gp (Real.exp v * (-Real.log (1 - Real.exp (-v)) - Real.exp (-v) / (1 - Real.exp (-v)))) v := by
  have he_lt : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1e_pos : 0 < 1 - Real.exp (-v) := by linarith
  have h1e_ne : 1 - Real.exp (-v) ≠ 0 := ne_of_gt h1e_pos
  have h_exp_neg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-v)) v := by
    refine ((hasDerivAt_id' v).fun_neg.exp).congr_deriv ?_
    ring
  have h_sub : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-v)) v := by
    refine ((hasDerivAt_const v (1 : ℝ)).fun_sub h_exp_neg).congr_deriv ?_
    ring
  have h_log : HasDerivAt (fun t : ℝ => Real.log (1 - Real.exp (-t)))
      (Real.exp (-v) / (1 - Real.exp (-v))) v :=
    h_sub.log h1e_ne
  have h_neg_exp : HasDerivAt (fun t : ℝ => -Real.exp t) (-Real.exp v) v :=
    (Real.hasDerivAt_exp v).fun_neg
  refine (h_neg_exp.fun_mul h_log).congr_deriv ?_
  ring

private lemma lemmaR_Gpp_neg_of_pos {v : ℝ} (hv : 0 < v) :
    Real.exp v * (-Real.log (1 - Real.exp (-v)) - Real.exp (-v) / (1 - Real.exp (-v))) < 0 := by
  have he_pos : 0 < Real.exp (-v) := Real.exp_pos (-v)
  have he_lt : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1e_pos : 0 < 1 - Real.exp (-v) := by linarith
  have hinv_pos : 0 < (1 - Real.exp (-v))⁻¹ := inv_pos.mpr h1e_pos
  have hinv_ne : (1 - Real.exp (-v))⁻¹ ≠ 1 := by
    intro h
    have : 1 - Real.exp (-v) = 1 := by
      have := congrArg Inv.inv h
      simp at this
    linarith
  have hlog : Real.log ((1 - Real.exp (-v))⁻¹) < (1 - Real.exp (-v))⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos hinv_pos hinv_ne
  rw [Real.log_inv] at hlog
  have hsub : (1 - Real.exp (-v))⁻¹ - 1 = Real.exp (-v) / (1 - Real.exp (-v)) := by
    field_simp [ne_of_gt h1e_pos]
    ring
  have hneg : -Real.log (1 - Real.exp (-v)) - Real.exp (-v) / (1 - Real.exp (-v)) < 0 := by
    linarith
  exact mul_neg_of_pos_of_neg (Real.exp_pos v) hneg

private lemma lemmaR_Gp_div_G_eq_one_sub_M {v : ℝ} (hv : 0 < v) :
    Gp v / G v = 1 - Mfun (Real.exp (-v)) := by
  have he_pos : 0 < Real.exp (-v) := Real.exp_pos (-v)
  have he_lt : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1e_pos : 0 < 1 - Real.exp (-v) := by linarith
  have hH_pos : 0 < H (Real.exp (-v)) := H_pos he_pos he_lt
  have hH_ne : H (Real.exp (-v)) ≠ 0 := ne_of_gt hH_pos
  have hexp_ne : Real.exp v ≠ 0 := ne_of_gt (Real.exp_pos v)
  have hexp_mul : Real.exp v * Real.exp (-v) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [lemmaR_G_eq_exp_mul_H]
  unfold Gp Mfun Hp
  rw [Real.log_div (ne_of_gt h1e_pos) (ne_of_gt he_pos), Real.log_exp]
  field_simp [hH_ne, hexp_ne]
  unfold H
  rw [Real.log_exp]
  ring

/-- Lemma 4.2: `M(u) = u * H'(u) / H(u)` is strictly decreasing on `(0, 1)`. -/
lemma Mfun_strictAntiOn : StrictAntiOn Mfun (Set.Ioo (0 : ℝ) 1) := by
  have hanti_G : StrictAntiOn (fun v => Gp v / G v) (Set.Ioi (0 : ℝ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · intro v hv
      have hG_ne : G v ≠ 0 := ne_of_gt (lemmaR_G_pos_of_pos hv)
      exact ((lemmaR_hasDerivAt_Gp_pos hv).fun_div (lemmaR_hasDerivAt_G_pos hv) hG_ne).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Ioi] at hv
      have hG_pos : 0 < G v := lemmaR_G_pos_of_pos hv
      have hG_ne : G v ≠ 0 := ne_of_gt hG_pos
      have hd := (lemmaR_hasDerivAt_Gp_pos hv).fun_div (lemmaR_hasDerivAt_G_pos hv) hG_ne
      rw [hd.deriv]
      have hGpp : Real.exp v * (-Real.log (1 - Real.exp (-v)) - Real.exp (-v) / (1 - Real.exp (-v))) < 0 :=
        lemmaR_Gpp_neg_of_pos hv
      have hnum : Real.exp v * (-Real.log (1 - Real.exp (-v)) - Real.exp (-v) / (1 - Real.exp (-v))) * G v -
          Gp v * Gp v < 0 := by
        have h1 : Real.exp v * (-Real.log (1 - Real.exp (-v)) - Real.exp (-v) / (1 - Real.exp (-v))) * G v < 0 :=
          mul_neg_of_neg_of_pos hGpp hG_pos
        have h2 : 0 ≤ Gp v * Gp v := mul_self_nonneg (Gp v)
        linarith
      exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hG_pos)
  intro u hu w hw huw
  have hv1 : 0 < -Real.log w := by
    have : Real.log w < 0 := Real.log_neg hw.1 hw.2
    linarith
  have hv2 : 0 < -Real.log u := by
    have : Real.log u < 0 := Real.log_neg hu.1 hu.2
    linarith
  have hlt : -Real.log w < -Real.log u := by
    have : Real.log u < Real.log w := Real.log_lt_log hu.1 huw
    linarith
  have hdec := hanti_G hv1 hv2 hlt
  dsimp only at hdec
  rw [lemmaR_Gp_div_G_eq_one_sub_M hv1, lemmaR_Gp_div_G_eq_one_sub_M hv2] at hdec
  rw [neg_neg, neg_neg, Real.exp_log hw.1, Real.exp_log hu.1] at hdec
  linarith

/-- Check `g0 (7/10) > 1/2`. -/
lemma g0_seven_tenths_gt_half : (1 / 2 : ℝ) < g0 (7 / 10) := by
  unfold g0 r0 tau0
  norm_num

/-- Auxiliary factors `W, U, V` for derivatives of `r0`. -/
noncomputable def Wf (x y : ℝ) : ℝ := 1 + tau0 * (1 - x) * (1 - y)
noncomputable def Uf (x y : ℝ) : ℝ := 1 + tau0 * (1 - 2 * x) * (1 - y)
noncomputable def Vf (x y : ℝ) : ℝ := 1 + tau0 * (1 - x) * (1 - 2 * y)

lemma Wf_pos {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < Wf x y := by
  unfold Wf tau0; nlinarith

lemma Uf_pos {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < Uf x y := by
  unfold Uf tau0; nlinarith

lemma Vf_pos {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < Vf x y := by
  unfold Vf tau0; nlinarith

/-- Exact `(3, 3)` Bernstein certificate: `W * U * V ≥ tau0 * (1 - r0 x y)` on `[0, 7/10]^2`. -/
lemma bernstein_cert {x y : ℝ} (hx0 : 0 ≤ x) (hx7 : x ≤ 7 / 10)
    (hy0 : 0 ≤ y) (hy7 : y ≤ 7 / 10) :
    tau0 * (1 - r0 x y) ≤ Wf x y * Uf x y * Vf x y := by
  set s := (10 / 7 : ℝ) * x
  set t := (10 / 7 : ℝ) * y
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hs1 : 0 ≤ 1 - s := by dsimp only [s]; linarith
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp only [t]; linarith
  have hx_eq : x = (7 / 10 : ℝ) * s := by dsimp only [s]; ring
  have hy_eq : y = (7 / 10 : ℝ) * t := by dsimp only [t]; ring
  set b0s := (1 - s) ^ 3
  set b1s := 3 * s * (1 - s) ^ 2
  set b2s := 3 * s ^ 2 * (1 - s)
  set b3s := s ^ 3
  set b0t := (1 - t) ^ 3
  set b1t := 3 * t * (1 - t) ^ 2
  set b2t := 3 * t ^ 2 * (1 - t)
  set b3t := t ^ 3
  have hident : Wf x y * Uf x y * Vf x y - tau0 * (1 - r0 x y) =
      (2817949 / 1000000 : ℝ) * b0s * b0t +
      (27039349 / 15000000 : ℝ) * b0s * b1t +
      (64767553 / 60000000 : ℝ) * b0s * b2t +
      (141937409 / 250000000 : ℝ) * b0s * b3t +
      (27039349 / 15000000 : ℝ) * b1s * b0t +
      (300923099 / 225000000 : ℝ) * b1s * b1t +
      (283988711 / 300000000 : ℝ) * b1s * b2t +
      (2343082159 / 3750000000 : ℝ) * b1s * b3t +
      (64767553 / 60000000 : ℝ) * b2s * b0t +
      (283988711 / 300000000 : ℝ) * b2s * b1t +
      (2903440157 / 3600000000 : ℝ) * b2s * b2t +
      (9947113973 / 15000000000 : ℝ) * b2s * b3t +
      (141937409 / 250000000 : ℝ) * b3s * b0t +
      (2343082159 / 3750000000 : ℝ) * b3s * b1t +
      (9947113973 / 15000000000 : ℝ) * b3s * b2t +
      (21425380097 / 31250000000 : ℝ) * b3s * b3t := by
    rw [hx_eq, hy_eq]
    unfold Wf Uf Vf r0 tau0
    dsimp only [b0s, b1s, b2s, b3s, b0t, b1t, b2t, b3t]
    ring
  have hnonneg : 0 ≤ Wf x y * Uf x y * Vf x y - tau0 * (1 - r0 x y) := by
    rw [hident]
    dsimp only [b0s, b1s, b2s, b3s, b0t, b1t, b2t, b3t]
    positivity
  linarith

lemma hasDerivAt_r0_left (x y : ℝ) :
    HasDerivAt (fun s => r0 s y) (y * Uf x y) x := by
  have h1 : HasDerivAt (fun s : ℝ => s * y) y x := by
    refine ((hasDerivAt_id' x).mul_const y).congr_deriv ?_
    ring
  have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by
    refine ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s : ℝ => 1 + tau0 * (1 - s) * (1 - y)) (-tau0 * (1 - y)) x := by
    refine ((hasDerivAt_const x (1 : ℝ)).fun_add ((ha.const_mul tau0).mul_const (1 - y))).congr_deriv ?_
    ring
  refine (h1.fun_mul h2).congr_deriv ?_
  unfold Uf
  ring

lemma hasDerivAt_r0_right (x y : ℝ) :
    HasDerivAt (fun t => r0 x t) (x * Vf x y) y := by
  have hsym : (fun t => r0 x t) = (fun t => r0 t x) := by
    ext t; exact r0_symm x t
  rw [hsym]
  refine (hasDerivAt_r0_left y x).congr_deriv ?_
  unfold Uf Vf
  ring

lemma hasDerivAt_g0 (t : ℝ) :
    HasDerivAt g0 (2 * t * Vf t t) t := by
  have hpoly : g0 = fun s => s ^ 2 * (1 + tau0 * (1 - s) ^ 2) := by
    ext s; exact g0_eq s
  rw [hpoly]
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    refine ((hasDerivAt_id' t).pow 2).congr_deriv ?_
    ring
  have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).congr_deriv ?_
    ring
  have hb : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - t)) t := by
    refine (ha.pow 2).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s : ℝ => 1 + tau0 * (1 - s) ^ 2) (tau0 * (-2 * (1 - t))) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).fun_add (hb.const_mul tau0)).congr_deriv ?_
    ring
  refine (h1.fun_mul h2).congr_deriv ?_
  unfold Vf
  ring

lemma g0_strictMonoOn : StrictMonoOn g0 (Set.Icc (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · intro t _; exact (hasDerivAt_g0 t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_g0 t).deriv]
    exact mul_pos (by linarith [ht.1]) (Vf_pos ht.1.le ht.2.le ht.1.le ht.2.le)

lemma r0_strictMono_left {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    StrictMonoOn (fun s => r0 s y) (Set.Icc (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · intro s _; exact (hasDerivAt_r0_left s y).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    rw [(hasDerivAt_r0_left s y).deriv]
    exact mul_pos hy0 (Uf_pos hs.1.le hs.2.le hy0.le hy1.le)

/-- Second partial derivative of `log H (r0 x y)`: `L₂(x, y) = Λ'(r0 x y) * (x * Vf x y)`. -/
noncomputable def L2 (x y : ℝ) : ℝ := Lamp (r0 x y) * (x * Vf x y)

lemma hasDerivAt_L2_left {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    HasDerivAt (fun s => L2 s y)
      (Lampp (r0 x y) * (y * Uf x y) * (x * Vf x y) +
       Lamp (r0 x y) * (1 + tau0 * (1 - 2 * x) * (1 - 2 * y))) x := by
  have hr := r0_mem_Ioo hx0 hx1 hy0 hy1
  have h1 : HasDerivAt (fun s => Lamp (r0 s y)) (Lampp (r0 x y) * (y * Uf x y)) x := by
    have hcomp := (hasDerivAt_Lamp hr.1 hr.2).comp x (hasDerivAt_r0_left x y)
    exact hcomp
  have ha : HasDerivAt (fun s : ℝ => Vf s y) (-tau0 * (1 - 2 * y)) x := by
    have hb : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by
      refine ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv ?_
      ring
    refine ((hasDerivAt_const x (1 : ℝ)).fun_add ((hb.const_mul tau0).mul_const (1 - 2 * y))).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s => s * Vf s y) (1 + tau0 * (1 - 2 * x) * (1 - 2 * y)) x := by
    refine ((hasDerivAt_id' x).fun_mul ha).congr_deriv ?_
    unfold Vf
    ring
  refine (h1.fun_mul h2).congr_deriv ?_
  ring

/-- Key inequality: `L₂(t, t) < L₂(x, t)` for all `0 < x < t < 1`. -/
lemma L2_lt_of_lt {x t : ℝ} (hx0 : 0 < x) (hxt : x < t) (ht1 : t < 1) :
    L2 t t < L2 x t := by
  have ht0 : 0 < t := by linarith
  have hx1 : x < 1 := by linarith
  by_cases hgt : g0 t < 1 / 2
  · -- Case A: g0 t < 1/2, hence t < 7/10, and s ↦ L2 s t is strictly decreasing on [x, t].
    have ht7 : t < 7 / 10 := by
      by_contra hge
      push Not at hge
      have hle : g0 (7 / 10) ≤ g0 t :=
        g0_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨ht0.le, ht1.le⟩ hge
      linarith [g0_seven_tenths_gt_half]
    have hanti : StrictAntiOn (fun s => L2 s t) (Set.Icc x t) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc x t)
      · intro s hs
        have hs0 : 0 < s := by linarith [hs.1]
        have hs1 : s < 1 := by linarith [hs.2]
        exact (hasDerivAt_L2_left hs0 hs1 ht0 ht1).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs0 : 0 < s := by linarith [hs.1]
        have hs1 : s < 1 := by linarith [hs.2]
        have hs7 : s ≤ 7 / 10 := by linarith [hs.2]
        rw [(hasDerivAt_L2_left hs0 hs1 ht0 ht1).deriv]
        have hr_pos : 0 < r0 s t := (r0_mem_Ioo hs0 hs1 ht0 ht1).1
        have hr_lt_gt : r0 s t < g0 t :=
          r0_strictMono_left ht0 ht1 ⟨hs0.le, hs1.le⟩ ⟨ht0.le, ht1.le⟩ hs.2
        have hr_half : r0 s t < 1 / 2 := by linarith
        have hLamp : 0 < Lamp (r0 s t) := Lamp_pos hr_pos hr_half
        have hW : 0 < Wf s t := Wf_pos hs0.le hs1.le ht0.le ht1.le
        have hU : 0 < Uf s t := Uf_pos hs0.le hs1.le ht0.le ht1.le
        have hV : 0 < Vf s t := Vf_pos hs0.le hs1.le ht0.le ht1.le
        have hfac : 0 < Lamp (r0 s t) * (t * Uf s t) * (s * Vf s t) := by positivity
        set lp := Lamp (r0 s t)
        set lpp := Lampp (r0 s t)
        have hident : lpp * (t * Uf s t) * (s * Vf s t) +
            lp * (1 + tau0 * (1 - 2 * s) * (1 - 2 * t)) =
            (lp * (t * Uf s t) * (s * Vf s t)) *
              (lpp / lp + 1 / r0 s t + tau0 / (Wf s t * Uf s t * Vf s t)) := by
          have hlp_ne : lp ≠ 0 := ne_of_gt hLamp
          have hW_ne : Wf s t ≠ 0 := ne_of_gt hW
          have hU_ne : Uf s t ≠ 0 := ne_of_gt hU
          have hV_ne : Vf s t ≠ 0 := ne_of_gt hV
          have hs_ne : s ≠ 0 := ne_of_gt hs0
          have ht_ne : t ≠ 0 := ne_of_gt ht0
          have hr_eq : r0 s t = s * t * Wf s t := rfl
          rw [hr_eq]
          field_simp [hlp_ne, hW_ne, hU_ne, hV_ne, hs_ne, ht_ne]
          unfold Wf Uf Vf
          ring
        rw [hident]
        have hbern := bernstein_cert hs0.le hs7 ht0.le ht7.le
        have h1r : 0 < 1 - r0 s t := by linarith
        have htau_le : tau0 / (Wf s t * Uf s t * Vf s t) ≤ 1 / (1 - r0 s t) := by
          rw [div_le_div_iff₀ (by positivity) h1r]
          linarith
        have hent := entropy_one_variable hr_pos hr_half
        have hneg : lpp / lp + 1 / r0 s t + tau0 / (Wf s t * Uf s t * Vf s t) < 0 := by linarith
        exact mul_neg_of_pos_of_neg hfac hneg
    exact hanti ⟨le_refl x, hxt.le⟩ ⟨hxt.le, le_refl t⟩ hxt
  · -- Case B: 1/2 ≤ g0 t. Rewrite L2(s, t) = A_s(t) * M(r0 s t) and use M_strictAntiOn.
    push Not at hgt
    have hr_x := r0_mem_Ioo hx0 hx1 ht0 ht1
    have hr_t := g0_mem_Ioo ht0 ht1
    have hr_lt : r0 x t < g0 t :=
      r0_strictMono_left ht0 ht1 ⟨hx0.le, hx1.le⟩ ⟨ht0.le, ht1.le⟩ hxt
    have hM_lt : Mfun (g0 t) < Mfun (r0 x t) :=
      Mfun_strictAntiOn hr_x hr_t hr_lt
    have hM_t_nonpos : Mfun (g0 t) ≤ 0 := Mfun_nonpos hgt hr_t.2
    have hL2_eq : ∀ s : ℝ, 0 < s → s < 1 →
        L2 s t = (Vf s t / (t * Wf s t)) * Mfun (r0 s t) := by
      intro s hs0 hs1
      have hW_ne : Wf s t ≠ 0 := ne_of_gt (Wf_pos hs0.le hs1.le ht0.le ht1.le)
      have hs_ne : s ≠ 0 := ne_of_gt hs0
      have ht_ne : t ≠ 0 := ne_of_gt ht0
      have hH_ne : H (r0 s t) ≠ 0 :=
        ne_of_gt (H_pos (r0_mem_Ioo hs0 hs1 ht0 ht1).1 (r0_mem_Ioo hs0 hs1 ht0 ht1).2)
      unfold L2 Lamp Mfun
      have hr_eq : r0 s t = s * t * Wf s t := rfl
      set hp := Hp (r0 s t)
      set hval := H (r0 s t)
      rw [hr_eq]
      field_simp [hW_ne, hs_ne, ht_ne, hH_ne]
    rw [hL2_eq t ht0 ht1, hL2_eq x hx0 hx1]
    set Ax := Vf x t / (t * Wf x t)
    set At := Vf t t / (t * Wf t t)
    have hWx : 0 < Wf x t := Wf_pos hx0.le hx1.le ht0.le ht1.le
    have hWt : 0 < Wf t t := Wf_pos ht0.le ht1.le ht0.le ht1.le
    have hVx : 0 < Vf x t := Vf_pos hx0.le hx1.le ht0.le ht1.le
    have hVt : 0 < Vf t t := Vf_pos ht0.le ht1.le ht0.le ht1.le
    have hAx_pos : 0 < Ax := div_pos hVx (mul_pos ht0 hWx)
    have hAt_pos : 0 < At := div_pos hVt (mul_pos ht0 hWt)
    have hAx_lt_At : Ax < At := by
      dsimp only [Ax, At]
      rw [div_lt_div_iff₀ (mul_pos ht0 hWx) (mul_pos ht0 hWt)]
      have hdiff : Vf t t * (t * Wf x t) - Vf x t * (t * Wf t t) =
          tau0 * t ^ 2 * (t - x) := by
        unfold Vf Wf; ring
      have hpos : 0 < tau0 * t ^ 2 * (t - x) := by
        have : 0 < tau0 := tau0_pos
        have : 0 < t - x := by linarith
        positivity
      linarith
    have hgt_eq : r0 t t = g0 t := rfl
    rw [hgt_eq]
    by_cases hMx : 0 ≤ Mfun (r0 x t)
    · have h1 : At * Mfun (g0 t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hAt_pos.le hM_t_nonpos
      rcases eq_or_lt_of_le hMx with hMx0 | hMx_pos
      · have hMt_neg : Mfun (g0 t) < 0 := by linarith
        have h1' : At * Mfun (g0 t) < 0 := mul_neg_of_pos_of_neg hAt_pos hMt_neg
        have h2' : Ax * Mfun (r0 x t) = 0 := by rw [← hMx0, mul_zero]
        linarith
      · have h2' : 0 < Ax * Mfun (r0 x t) := mul_pos hAx_pos hMx_pos
        linarith
    · push Not at hMx
      have h1 : At * Mfun (g0 t) < At * Mfun (r0 x t) :=
        mul_lt_mul_of_pos_left hM_lt hAt_pos
      have h2 : At * Mfun (r0 x t) < Ax * Mfun (r0 x t) :=
        mul_lt_mul_of_neg_right hAx_lt_At hMx
      linarith

/-- Main theorem (Lemma R): `H (g0 x) * H (g0 y) ≤ H (r0 x y) ^ 2` for all `x, y ∈ [0, 1]`. -/
theorem lemma_R :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      H (g0 x) * H (g0 y) ≤ H (r0 x y) ^ 2 := by
  intro x hx y hy
  -- Handle boundary cases x ∈ {0, 1} or y ∈ {0, 1}
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [g0, r0, H_zero]
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp [g0, r0, H_one]; positivity
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [g0, r0, H_zero]
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · simp [g0, r0, H_one]; positivity
  -- Open square (0, 1)^2; reduce by symmetry to x < y
  have hmain : ∀ a b : ℝ, 0 < a → a < b → b < 1 → H (g0 a) * H (g0 b) ≤ H (r0 a b) ^ 2 := by
    intro a b ha0 hab hb1
    have ha1 : a < 1 := by linarith
    have hb0 : 0 < b := by linarith
    let Δ : ℝ → ℝ := fun t => Lam (r0 a t) - (1 / 2 : ℝ) * Lam (g0 a) - (1 / 2 : ℝ) * Lam (g0 t)
    have hderiv_Δ : ∀ t : ℝ, 0 < t → t < 1 → HasDerivAt Δ (L2 a t - L2 t t) t := by
      intro t ht0 ht1
      have hr := r0_mem_Ioo ha0 ha1 ht0 ht1
      have hg := g0_mem_Ioo ht0 ht1
      have h1 : HasDerivAt (fun s => Lam (r0 a s)) (L2 a t) t := by
        have hcomp := (hasDerivAt_Lam hr.1 hr.2).comp t (hasDerivAt_r0_right a t)
        exact hcomp
      have h2 : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ) * Lam (g0 a)) 0 t :=
        hasDerivAt_const t _
      have h3 : HasDerivAt (fun s => (1 / 2 : ℝ) * Lam (g0 s)) (L2 t t) t := by
        have hcomp := (hasDerivAt_Lam hg.1 hg.2).comp t (hasDerivAt_g0 t)
        have hd := hcomp.const_mul (1 / 2 : ℝ)
        refine hd.congr_deriv ?_
        unfold L2
        have : r0 t t = g0 t := rfl
        rw [this]
        ring
      refine ((h1.fun_sub h2).fun_sub h3).congr_deriv ?_
      ring
    have hmono : StrictMonoOn Δ (Set.Icc a b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc a b)
      · intro t ht
        exact (hderiv_Δ t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv_Δ t (by linarith [ht.1]) (by linarith [ht.2])).deriv]
        linarith [L2_lt_of_lt ha0 ht.1 (by linarith [ht.2])]
    have hΔ_pos : Δ a < Δ b := hmono ⟨le_refl a, hab.le⟩ ⟨hab.le, le_refl b⟩ hab
    have hΔ_a : Δ a = 0 := by
      dsimp only [Δ]
      have : r0 a a = g0 a := rfl
      rw [this]
      ring
    have hlog_ineq : Real.log (H (g0 a)) + Real.log (H (g0 b)) ≤ 2 * Real.log (H (r0 a b)) := by
      dsimp only [Δ, Lam] at hΔ_pos hΔ_a
      linarith
    have hHa : 0 < H (g0 a) := H_pos (g0_mem_Ioo ha0 ha1).1 (g0_mem_Ioo ha0 ha1).2
    have hHb : 0 < H (g0 b) := H_pos (g0_mem_Ioo hb0 hb1).1 (g0_mem_Ioo hb0 hb1).2
    have hHr : 0 < H (r0 a b) := H_pos (r0_mem_Ioo ha0 ha1 hb0 hb1).1 (r0_mem_Ioo ha0 ha1 hb0 hb1).2
    have hexp := Real.exp_le_exp.mpr hlog_ineq
    rw [Real.exp_add, Real.exp_log hHa, Real.exp_log hHb] at hexp
    have hrhs : Real.exp (2 * Real.log (H (r0 a b))) = H (r0 a b) ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log hHr, sq]
    rw [hrhs] at hexp
    exact hexp
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hmain x y hx0 hxy hy1
  · have : r0 x x = g0 x := rfl
    rw [this, sq]
  · rw [mul_comm, r0_symm]
    exact hmain y x hy0 hyx hx1

end Ws48
