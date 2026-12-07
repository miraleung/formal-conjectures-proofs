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
public import Erdos390.Stage4ShellsCertEdge

/-!
# Stage 4.2 Certificate Operator Soundness (`Erdos390Stage4ShellsCertOp`)

Connects a verified real-valued cell enclosure `CellRealBounds` on a cell
`[tL_num / 6400, tR_num / 6400]` to an exact solved bin weight function `W_bin`
on `ordStrictTuples T (finCut T0) (U_good T0 T A B k_split) id` satisfying all
hypotheses of `combine_peel_and_bin` (weight cap `19400`, exact marginal `R'`,
and `(1/1000) * R j` finishing marginal lower bound).
-/

@[expose] public section

namespace Erdos390Stage4ShellsCertOp

open Erdos390Stage4ShellsCore
open Erdos390Stage4ShellsBin
open Erdos390Stage4ShellsBridge
open Erdos390Stage4ShellsPeel
open Erdos390Stage4ShellsCertCommon
open Erdos390Stage4ShellsCertGeom
open Erdos390Stage4ShellsCertEdge

/-! ### Section 1: Target Profile, Partner Predicates, and `CellRealBounds` -/

/-- Fine-bin left endpoint `(72 + q) / 1200`. -/
noncomputable def losF (q : ℕ) : ℝ := (72 + (q : ℝ)) / 1200

/-- Fine-bin midpoint `(72 + q) / 1200 + 1 / 2400`. -/
noncomputable def midsF (q : ℕ) : ℝ := (72 + (q : ℝ)) / 1200 + 1 / 2400

/-- Clamp `b : ℝ` into fine bin `q`'s canonical interval `[losF q, losF q + 1 / 1200]`. -/
noncomputable def clampB (q : ℕ) (b : ℝ) : ℝ :=
  max (losF q) (min (losF q + 1 / 1200) b)

/-- Band-selected target shell profile `R*(b)` for fine bin `q`. -/
noncomputable def RstarQ (q : ℕ) (b : ℝ) : ℝ :=
  if q < 348 then Rstar1 b else Rstar3 b

/-- Conservative envelope `Err_f(q, losF q)` for `|T0 * R' k - RstarQ q (clampB q (k / T0))|`. -/
noncomputable def ErrFQ (q : ℕ) : ℝ :=
  let b := losF q
  (if q < 348 then ((55 / 1000 : ℝ) * b / (1 - b) + (6 / 1000 : ℝ)) / b
   else (21 / 1000 : ℝ) / b) + 1 / 10000

/-- Valid partner fine-bin predicate on cell `[tL_num / 6400, tR_num / 6400]`. -/
def isPartnerQ (tL_num tR_num q qp : ℕ) : Prop :=
  partnerQMin tL_num q ≤ qp ∧ qp ≤ partnerQMax tR_num q ∧ qp < 708 ∧
    regMask tL_num tR_num qp (partnerRegOf q) = true

/-- Whether a fine bin `q` can have a partner `T - k ∈ U_good` on `[tL_num / 6400, tR_num / 6400]`. -/
def hasPartnerCond (tL_num tR_num q : ℕ) : Prop :=
  16 * 72 < 3 * (tR_num : ℤ) - 16 * (72 + (q : ℤ)) ∧
  (3 * (tL_num : ℤ) - 16 * (72 + (q : ℤ) + 1) < 16 * 780 ∨ 345 ≤ q) ∧
  ∃ qp, isPartnerQ tL_num tR_num q qp

/-- Whether a partner fine bin `qp` corresponds to shell regime `r ∈ {1, 2, 3}`. -/
def partnerInReg (r : Fin 4) (qp : ℕ) : Prop :=
  match r.1 with
  | 1 => 348 ≤ qp
  | 2 => 228 ≤ qp ∧ qp < 348
  | 3 => qp < 228
  | _ => False

/-- Strictly-in-range partner predicate (`T - k` is guaranteed to lie in `Icc A B`). -/
def strictPartnerIn (tL_num tR_num q : ℕ) : Prop :=
  16 * 72 < 3 * (tL_num : ℤ) - 16 * (72 + (q : ℤ) + 1) ∧
  3 * (tR_num : ℤ) - 16 * (72 + (q : ℤ)) < 16 * 780

/-- Real-valued cell certificate record bridging `CertCheck` (integer `decide`) and `CertOp`
(continuous operator analysis on `U_good`). -/
structure CellRealBounds where
  tL_num : ℕ
  tR_num : ℕ
  htL_lo : 4800 ≤ tL_num
  ht_le : tL_num ≤ tR_num
  htR_hi : tR_num ≤ 6408
  brM : Fin 4 → ℕ → ℝ
  a_lo : ℕ → ℝ
  a_hi : ℕ → ℝ
  F_mid : ℕ → ℕ → ℝ
  R_mat : ℕ → ℕ → ℝ
  z : ℕ → ℝ
  c0 : ℝ
  α : ℝ
  η : ℝ
  S3_lo : ℕ → ℝ
  S3_hi : ℕ → ℝ
  H34_lo : ℕ → ℕ → ℝ
  H34_hi : ℕ → ℕ → ℝ
  m1_fin_lo : ℕ → ℝ
  bt_d_lo : ℕ → ℝ
  bt_d_hi : ℕ → ℝ
  bt_o_lo : ℕ → ℝ
  bt_o_hi : ℕ → ℝ
  res_lo : ℕ → ℝ
  res_hi : ℕ → ℝ
  res_avg_lo : ℕ → ℝ
  res_avg_hi : ℕ → ℝ
  ur_lo : ℕ → ℝ
  ur_hi : ℕ → ℝ
  c2_lo : ℕ → ℝ
  c2_hi : ℕ → ℝ
  ura_lo : ℕ → ℝ
  ura_hi : ℕ → ℝ
  A_mid : ℕ → ℝ
  A_rad : ℕ → ℝ
  A_hi : ℕ → ℝ
  blo : ℕ → ℕ → ℝ
  bhi : ℕ → ℕ → ℝ
  dF_da_abs : ℕ → ℕ → ℝ
  dF_m1 : ℕ → ℕ → ℝ
  Eq_mat : ℕ → ℕ → ℝ
  ea_f : ℕ → ℝ
  E_a : ℕ → ℝ
  E_v : ℕ → ℝ
  b_tot : ℕ → ℝ
  Kz : ℕ → ℝ
  M_all : ℝ
  M_fin : ℝ
  C_w0 : ℝ
  -- Basic parameter ranges
  hbrM_bounds : ∀ r : Fin 4, ∀ q < 708, (1 / 10 : ℝ) ≤ brM r q ∧ brM r q ≤ 35
  ha_lo_le : ∀ q < 708, ∀ r : Fin 4, regMask tL_num tR_num q r = true → a_lo q ≤ brM r q
  ha_hi_ge : ∀ q < 708, ∀ r : Fin 4, regMask tL_num tR_num q r = true → brM r q ≤ a_hi q
  ha_lo_bounds : ∀ q < 708, (1 / 10 : ℝ) ≤ a_lo q ∧ a_lo q ≤ 35
  ha_hi_bounds : ∀ q < 708, (1 / 10 : ℝ) ≤ a_hi q ∧ a_hi q ≤ 35
  hR_mat_le : ∀ i < 118, ∀ j < 118, |R_mat i j| ≤ 50
  hF_mid_le : ∀ i < 118, ∀ j < 118, |F_mid i j| ≤ 50
  hz_bounds : ∀ i < 118, (1 / 100 : ℝ) ≤ z i ∧ z i ≤ 1
  hc0_bounds : 0 ≤ c0 ∧ 5 * c0 ≤ 1
  hα_bounds : 0 ≤ α ∧ α ≤ 16
  hη_bounds : (1 / 10 : ℝ) ≤ η ∧ η ≤ 95 / 100
  -- S3 and H34 enclosures
  hS3_nn : ∀ q < 708, 0 ≤ S3_lo q
  hS3_pos_no_partner : ∀ q < 708, ¬strictPartnerIn tL_num tR_num q → (1 / 10 ^ 9 : ℝ) ≤ S3_lo q
  hS3_pos_partner : ∀ q < 708, ∀ qp, isPartnerQ tL_num tR_num q qp →
    (1 / 10 ^ 9 : ℝ) ≤ S3_lo q + S3_lo qp
  hS3_lo : ∀ q : ℕ, q < 708 → ∀ y : ℝ,
    ((3 * (tL_num : ℤ) - 16 * (72 + (q : ℤ) + 1) : ℤ) : ℝ) / 16 ≤ y →
    y ≤ ((3 * (tR_num : ℤ) - 16 * (72 + (q : ℤ)) : ℤ) : ℝ) / 16 →
    S3_lo q ≤ max 0 (S3_bspline (Erdos390Stage4ShellsCertEdge.polyC_lo a_lo 2 q)
      (Erdos390Stage4ShellsCertEdge.polyC_lo a_lo 3 q)
      (Erdos390Stage4ShellsCertEdge.polyC_lo a_lo 4 q) y - 1 / 10000)
  hS3_hi : ∀ q : ℕ, q < 708 → ∀ y : ℝ,
    ((3 * (tL_num : ℤ) - 16 * (72 + (q : ℤ) + 1) : ℤ) : ℝ) / 16 ≤ y →
    y ≤ ((3 * (tR_num : ℤ) - 16 * (72 + (q : ℤ)) : ℤ) : ℝ) / 16 →
    S3_bspline (Erdos390Stage4ShellsCertEdge.polyC_hi a_hi 2 q)
      (Erdos390Stage4ShellsCertEdge.polyC_hi a_hi 3 q)
      (Erdos390Stage4ShellsCertEdge.polyC_hi a_hi 4 q) y + 1 / 10000 ≤ S3_hi q
  hH34_symm : ∀ i < 118, ∀ j < 118, H34_lo i j = H34_lo j i ∧ H34_hi i j = H34_hi j i
  hH34_nn : ∀ i < 118, ∀ j < 118, 0 ≤ H34_lo i j ∧ H34_hi i j ≤ 1000
  hH34_lo : ∀ i : ℕ, i < 118 → ∀ j : ℕ, j < 118 → i ≤ j → ∀ y : ℝ,
    ((3 * (tL_num : ℤ) - 16 * (144 + 6 * ((i : ℤ) + 1) + 6 * ((j : ℤ) + 1)) : ℤ) : ℝ) / 16 ≤ y →
    y ≤ ((3 * (tR_num : ℤ) - 16 * (144 + 6 * (i : ℤ) + 6 * (j : ℤ)) : ℤ) : ℝ) / 16 →
    H34_lo i j ≤ max 0 (H34_bspline (polyG2_lo a_lo i j) (polyG3_lo a_lo i j) y - 1 / 10000)
  hH34_hi : ∀ i : ℕ, i < 118 → ∀ j : ℕ, j < 118 → i ≤ j → ∀ y : ℝ,
    ((3 * (tL_num : ℤ) - 16 * (144 + 6 * ((i : ℤ) + 1) + 6 * ((j : ℤ) + 1)) : ℤ) : ℝ) / 16 ≤ y →
    y ≤ ((3 * (tR_num : ℤ) - 16 * (144 + 6 * (i : ℤ) + 6 * (j : ℤ)) : ℤ) : ℝ) / 16 →
    H34_bspline (polyG2_hi a_hi i j) (polyG3_hi a_hi i j) y + 1 / 10000 ≤ H34_hi i j
  -- Finishing marginal lower bound
  hm1_fin_nn : ∀ q : ℕ, 228 ≤ q → q < 708 → 0 ≤ m1_fin_lo q
  hm1_fin_spec : ∀ q : ℕ, 228 ≤ q → q < 708 →
    (m1_fin_lo q = 0 ∨
      (16 * 72 < 3 * (tL_num : ℤ) - 16 * (72 + (q : ℤ) + 1) ∧
       3 * (tR_num : ℤ) - 16 * (72 + (q : ℤ)) < 16 * (72 + (q : ℤ)) ∧
       ∀ qp, isPartnerQ tL_num tR_num q qp → qp < q → m1_fin_lo q ≤ brM (partnerRegOf q) qp))
  hfin_lo : ∀ q : ℕ, 228 ≤ q → q < 708 → ∀ y : ℝ,
    ((3 * (tL_num : ℤ) - 16 * (72 + (q : ℤ) + 1) : ℤ) : ℝ) / 16 ≤ y →
    y ≤ ((3 * (tR_num : ℤ) - 16 * (72 + (q : ℤ)) : ℤ) : ℝ) / 16 →
    (1 / 1000 : ℝ) * (RstarQ q (losF q) + ErrFQ q) ≤
      (1 - η) * (a_lo q * (m1_fin_lo q +
        S3_bspline (polyP a_lo 2 q) (polyP a_lo 3 q) (polyP a_lo 4 q) y) - 1 / 10000)
  -- Block 2x2 inverse enclosures (`bt_d`, `bt_o`)
  hbt_nn : ∀ q < 708, 0 ≤ bt_d_lo q ∧ bt_d_lo q ≤ bt_d_hi q ∧ bt_d_hi q ≤ 100 ∧
    0 ≤ bt_o_lo q ∧ bt_o_lo q ≤ bt_o_hi q ∧ bt_o_hi q ≤ 100
  hbt_no_partner : ∀ q < 708, ¬strictPartnerIn tL_num tR_num q →
    ∀ s1, S3_lo q ≤ s1 → s1 ≤ S3_hi q →
      bt_d_lo q ≤ 1 / s1 ∧ 1 / s1 ≤ bt_d_hi q ∧ bt_o_lo q ≤ 0
  hbt_with_partner : ∀ q < 708, hasPartnerCond tL_num tR_num q →
    ∀ r : Fin 4, regMask tL_num tR_num q r = true → r ≠ 0 →
    ∀ qp, isPartnerQ tL_num tR_num q qp →
    ∀ s1 s2, S3_lo q ≤ s1 → s1 ≤ S3_hi q → S3_lo qp ≤ s2 → s2 ≤ S3_hi qp →
      let ak := brM r q
      let ap := brM (partnerRegOf q) qp
      let denom := s1 + ap * (s2 / (s2 + ak))
      bt_d_lo q ≤ 1 / denom ∧ 1 / denom ≤ bt_d_hi q ∧
      bt_o_lo q ≤ (ap / (s2 + ak)) / denom ∧ (ap / (s2 + ak)) / denom ≤ bt_o_hi q
  -- Clean residual enclosures
  hres_abs_le : ∀ q < 708, |res_lo q| ≤ 1000 ∧ |res_hi q| ≤ 1000 ∧
    |res_avg_lo q| ≤ 1000 ∧ |res_avg_hi q| ≤ 1000
  hres_reg0 : ∀ q < 708, regMask tL_num tR_num q 0 = true →
    res_lo q ≤ RstarQ q (losF q + 1 / 1200) - brM 0 q * S3_hi q ∧
    RstarQ q (losF q) - brM 0 q * S3_lo q ≤ res_hi q ∧
    res_avg_lo q ≤ RstarQ q (midsF q) - brM 0 q * S3_hi q ∧
    (RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2 - brM 0 q * S3_lo q ≤ res_avg_hi q
  hres_regp : ∀ q < 708, ∀ r : Fin 4, regMask tL_num tR_num q r = true → r ≠ 0 →
    ∀ qp, isPartnerQ tL_num tR_num q qp → partnerInReg r qp →
    res_lo q ≤ RstarQ q (losF q + 1 / 1200) - brM r q * (S3_hi q + brM (partnerRegOf q) qp) ∧
    RstarQ q (losF q) - brM r q * (S3_lo q + brM (partnerRegOf q) qp) ≤ res_hi q ∧
    res_avg_lo q ≤ RstarQ q (midsF q) - brM r q * (S3_hi q + brM (partnerRegOf q) qp) ∧
    (RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2 -
      brM r q * (S3_lo q + brM (partnerRegOf q) qp) ≤ res_avg_hi q
  -- Preconditioned RHS enclosures (`ur`, `ura`, `E_a`, `E_v`, `b_tot`)
  hur_no_partner : ∀ q < 708, ¬hasPartnerCond tL_num tR_num q →
    ∀ bd rv av, bt_d_lo q ≤ bd → bd ≤ bt_d_hi q →
      res_lo q ≤ rv → rv ≤ res_hi q → a_lo q ≤ av → av ≤ a_hi q →
      ur_lo q ≤ bd * rv / av ∧ bd * rv / av ≤ ur_hi q
  hur_with_partner : ∀ q < 708, hasPartnerCond tL_num tR_num q →
    ∀ bd bo rv av, bt_d_lo q ≤ bd → bd ≤ bt_d_hi q →
      bt_o_lo q ≤ bo → bo ≤ bt_o_hi q →
      res_lo q ≤ rv → rv ≤ res_hi q → a_lo q ≤ av → av ≤ a_hi q →
      ∀ rp ap,
        ((rp = 0 ∧ ap = 1) ∨
          ∃ qp, isPartnerQ tL_num tR_num q qp ∧
            res_lo qp ≤ rp ∧ rp ≤ res_hi qp ∧ ap = brM (partnerRegOf q) qp) →
      ur_lo q ≤ bd * rv / av - bo * rp / ap ∧ bd * rv / av - bo * rp / ap ≤ ur_hi q
  hc2_no_partner : ∀ q < 708, ¬hasPartnerCond tL_num tR_num q → c2_lo q = 0 ∧ c2_hi q = 0
  hc2_zero_if_not_strict : ∀ q < 708, hasPartnerCond tL_num tR_num q →
    ¬strictPartnerIn tL_num tR_num q → c2_lo q ≤ 0 ∧ 0 ≤ c2_hi q
  hc2_with_partner : ∀ q < 708, hasPartnerCond tL_num tR_num q →
    ∀ r : Fin 4, regMask tL_num tR_num q r = true → r ≠ 0 →
    ∀ qp, isPartnerQ tL_num tR_num q qp →
    ∀ bo rv, bt_o_lo q ≤ bo → bo ≤ bt_o_hi q → res_lo qp ≤ rv → rv ≤ res_hi qp →
      c2_lo q ≤ -(brM r q * bo * rv / brM (partnerRegOf q) qp) ∧
      -(brM r q * bo * rv / brM (partnerRegOf q) qp) ≤ c2_hi q
  hc2_abs_le : ∀ q < 708, |c2_lo q| ≤ 10 ^ 6 ∧ |c2_hi q| ≤ 10 ^ 6
  hura_bounds : ∀ i < 118,
    let bdm := fun q => (bt_d_lo q + bt_d_hi q) / 2
    let bdr := fun q => (bt_d_hi q - bt_d_lo q) / 2
    let res_abs := fun q => max |res_lo q| |res_hi q|
    ura_lo i ≤ (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6,
      (bdm (6 * i + sk) * res_avg_lo (6 * i + sk) - bdr (6 * i + sk) * res_abs (6 * i + sk) + c2_lo (6 * i + sk)) ∧
    (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6,
      (bdm (6 * i + sk) * res_avg_hi (6 * i + sk) + bdr (6 * i + sk) * res_abs (6 * i + sk) + c2_hi (6 * i + sk)) ≤
      ura_hi i
  hE_v_no_partner : ∀ i < 118, ∀ sk < 6, ¬hasPartnerCond tL_num tR_num (6 * i + sk) →
    bt_d_hi (6 * i + sk) * ErrFQ (6 * i + sk) / a_lo (6 * i + sk) ≤ E_v i
  hE_v_with_partner : ∀ i < 118, ∀ sk < 6, hasPartnerCond tL_num tR_num (6 * i + sk) →
    bt_d_hi (6 * i + sk) * ErrFQ (6 * i + sk) / a_lo (6 * i + sk) ≤ E_v i ∧
    ∀ qp, isPartnerQ tL_num tR_num (6 * i + sk) qp →
      bt_d_hi (6 * i + sk) * ErrFQ (6 * i + sk) / a_lo (6 * i + sk) +
        bt_o_hi (6 * i + sk) * ErrFQ qp / brM (partnerRegOf (6 * i + sk)) qp ≤ E_v i
  hea_f_no_partner : ∀ q < 708, ¬hasPartnerCond tL_num tR_num q →
    bt_d_hi q * ErrFQ q ≤ ea_f q
  hea_f_with_partner : ∀ q < 708, hasPartnerCond tL_num tR_num q →
    bt_d_hi q * ErrFQ q ≤ ea_f q ∧
    ∀ r : Fin 4, regMask tL_num tR_num q r = true → r ≠ 0 →
    ∀ qp, isPartnerQ tL_num tR_num q qp →
      bt_d_hi q * ErrFQ q +
        brM r q * bt_o_hi q * ErrFQ qp / brM (partnerRegOf q) qp ≤ ea_f q
  hea_f_le : ∀ q < 708, ea_f q ≤ 10 ^ 5
  hE_a_sum : ∀ i < 118, (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, ea_f (6 * i + sk) ≤ E_a i
  hb_tot : ∀ i < 118, ∀ sk < 6,
    let r_lo := ∑ u ∈ Finset.range 118, min (R_mat i u * ura_lo u) (R_mat i u * ura_hi u)
    let r_hi := ∑ u ∈ Finset.range 118, max (R_mat i u * ura_lo u) (R_mat i u * ura_hi u)
    let r_err := ∑ u ∈ Finset.range 118, |R_mat i u| * E_a u
    max |ur_lo (6 * i + sk) + r_lo| |ur_hi (6 * i + sk) + r_hi| + E_v i + r_err + 1 / 10000 ≤ b_tot i
  -- Kernel & contraction enclosures
  hA_c : ∀ i < 118,
    let Alo := (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, a_lo (6 * i + sk)
    let Ahi := (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, a_hi (6 * i + sk)
    A_mid i = (Alo + Ahi) / 2 ∧ A_rad i = (Ahi - Alo) / 2 ∧ A_hi i = Ahi
  hblo_le_bhi : ∀ qk < 708, ∀ ql < 708, blo qk ql ≤ bhi qk ql ∧ |blo qk ql| ≤ 1000 ∧ |bhi qk ql| ≤ 1000
  hker_no_partner : ∀ qk : ℕ, qk < 708 → ∀ ql : ℕ, ql < 708 → ¬hasPartnerCond tL_num tR_num qk →
    ∀ bd h2 h34, bt_d_lo qk ≤ bd → bd ≤ bt_d_hi qk →
      (h2 = 0 ∨ ∃ qz : ℕ, qz < 708 ∧
        ((3 * (tL_num : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) ∧
         (qz : ℤ) ≤ (3 * (tR_num : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 ∧
         ((228 ≤ qk ∧ ql ≤ qk ∧ qz ≤ qk) ∨ (228 ≤ ql ∧ qk ≤ ql ∧ qz ≤ ql) ∨
          (228 ≤ qz ∧ qk ≤ qz ∧ ql ≤ qz)) ∧
         a_lo qz ≤ h2 ∧ h2 ≤ a_hi qz)) →
      (16 * 72 < 3 * (tL_num : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) →
       3 * (tR_num : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) < 16 * 780 →
       (∀ qz : ℕ, qz < 708 →
         (3 * (tL_num : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) →
         (qz : ℤ) ≤ (3 * (tR_num : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 →
         (228 ≤ qk ∧ ql < qk ∧ qz < qk) ∨ (228 ≤ ql ∧ qk < ql ∧ qz < ql) ∨
          (228 ≤ qz ∧ qk < qz ∧ ql < qz)) →
       ∃ qz : ℕ, qz < 708 ∧
         (3 * (tL_num : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) ∧
         (qz : ℤ) ≤ (3 * (tR_num : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 ∧
         a_lo qz ≤ h2) →
      H34_lo (qk / 6) (ql / 6) ≤ h34 → h34 ≤ H34_hi (qk / 6) (ql / 6) →
      blo qk ql ≤ bd * (h2 + h34) ∧ bd * (h2 + h34) ≤ bhi qk ql
  hker_with_partner : ∀ qk : ℕ, qk < 708 → ∀ ql : ℕ, ql < 708 → hasPartnerCond tL_num tR_num qk →
    ∀ bd bo h2 h34 h2p h34p,
      bt_d_lo qk ≤ bd → bd ≤ bt_d_hi qk →
      bt_o_lo qk ≤ bo → bo ≤ bt_o_hi qk →
      (h2 = 0 ∨ ∃ qz : ℕ, qz < 708 ∧
        ((3 * (tL_num : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) ∧
         (qz : ℤ) ≤ (3 * (tR_num : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 ∧
         ((228 ≤ qk ∧ ql ≤ qk ∧ qz ≤ qk) ∨ (228 ≤ ql ∧ qk ≤ ql ∧ qz ≤ ql) ∨
          (228 ≤ qz ∧ qk ≤ qz ∧ ql ≤ qz)) ∧
         a_lo qz ≤ h2 ∧ h2 ≤ a_hi qz)) →
      (16 * 72 < 3 * (tL_num : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) →
       3 * (tR_num : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) < 16 * 780 →
       (∀ qz : ℕ, qz < 708 →
         (3 * (tL_num : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) →
         (qz : ℤ) ≤ (3 * (tR_num : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 →
         (228 ≤ qk ∧ ql < qk ∧ qz < qk) ∨ (228 ≤ ql ∧ qk < ql ∧ qz < ql) ∨
          (228 ≤ qz ∧ qk < qz ∧ ql < qz)) →
       ∃ qz : ℕ, qz < 708 ∧
         (3 * (tL_num : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) ∧
         (qz : ℤ) ≤ (3 * (tR_num : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 ∧
         a_lo qz ≤ h2) →
      H34_lo (qk / 6) (ql / 6) ≤ h34 → h34 ≤ H34_hi (qk / 6) (ql / 6) →
      ((¬strictPartnerIn tL_num tR_num qk ∧ h2p = 0 ∧ h34p = 0) ∨
        ∃ qp : ℕ, isPartnerQ tL_num tR_num qk qp ∧
          H34_lo (qp / 6) (ql / 6) ≤ h34p ∧ h34p ≤ H34_hi (qp / 6) (ql / 6) ∧
          (h2p = 0 ∨ ∃ qz : ℕ, qz < 708 ∧
            ((qk : ℤ) - (ql : ℤ) - 73 ≤ (qz : ℤ) ∧ (qz : ℤ) ≤ (qk : ℤ) - (ql : ℤ) - 71 ∧
             ((228 ≤ qp ∧ ql ≤ qp ∧ qz ≤ qp) ∨ (228 ≤ ql ∧ qp ≤ ql ∧ qz ≤ ql) ∨
              (228 ≤ qz ∧ qp ≤ qz ∧ ql ≤ qz)) ∧
             a_lo qz ≤ h2p ∧ h2p ≤ a_hi qz)) ∧
          (strictPartnerIn tL_num tR_num qk →
           (72 : ℤ) ≤ (qk : ℤ) - (ql : ℤ) - 1 → (qk : ℤ) - (ql : ℤ) + 1 < 780 →
           (∀ qz : ℕ, qz < 708 → (qk : ℤ) - (ql : ℤ) - 73 ≤ (qz : ℤ) → (qz : ℤ) ≤ (qk : ℤ) - (ql : ℤ) - 71 →
             (228 ≤ qp ∧ ql < qp ∧ qz < qp) ∨ (228 ≤ ql ∧ qp < ql ∧ qz < ql) ∨
             (228 ≤ qz ∧ qp < qz ∧ ql < qz)) →
           ∃ qz : ℕ, qz < 708 ∧ (qk : ℤ) - (ql : ℤ) - 73 ≤ (qz : ℤ) ∧ (qz : ℤ) ≤ (qk : ℤ) - (ql : ℤ) - 71 ∧
             a_lo qz ≤ h2p)) →
      blo qk ql ≤ bd * (h2 + h34) - bo * (h2p + h34p) ∧
      bd * (h2 + h34) - bo * (h2p + h34p) ≤ bhi qk ql
  hdF_da_abs : ∀ i < 118, ∀ j < 118, ∀ sk < 6,
    (1 / 1200 : ℝ) * ∑ sl ∈ Finset.range 6,
      a_hi (6 * j + sl) *
        max |blo (6 * i + sk) (6 * j + sl) - F_mid i j| |bhi (6 * i + sk) (6 * j + sl) - F_mid i j| ≤
      dF_da_abs i j
  hdF_m1 : ∀ i < 118, ∀ j < 118,
    ∀ pval : ℕ → ℕ → ℝ,
      (∀ sk < 6, ∀ sl < 6,
        let qk := 6 * i + sk
        let ql := 6 * j + sl
        let fl := blo qk ql - F_mid i j
        let fh := bhi qk ql - F_mid i j
        min (min (a_lo qk * fl) (a_lo qk * fh)) (min (a_hi qk * fl) (a_hi qk * fh)) ≤ pval sk sl ∧
        pval sk sl ≤ max (max (a_lo qk * fl) (a_lo qk * fh)) (max (a_hi qk * fl) (a_hi qk * fh))) →
      (1 / 1200 : ℝ) * ∑ sl ∈ Finset.range 6,
        a_hi (6 * j + sl) * |(1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, pval sk sl| ≤
        dF_m1 i j
  hEq_mat : ∀ i < 118, ∀ j < 118,
    Eq_mat i j = R_mat i j + F_mid i j + ∑ u ∈ Finset.range 118, R_mat i u * A_mid u * F_mid u j
  hKz : ∀ i < 118,
    let g := fun u => ∑ j ∈ Finset.range 118, (dF_m1 u j + A_rad u * |F_mid u j| * A_hi j) * z j
    (∑ j ∈ Finset.range 118, (dF_da_abs i j + |Eq_mat i j| * A_hi j) * z j) +
      (∑ u ∈ Finset.range 118, |R_mat i u| * g u) + 1 / 10000 ≤ Kz i
  -- Super-solution, contraction, linear weight, and exponential weight cap
  hKz_le : ∀ i < 118, Kz i ≤ (80 / 100 : ℝ) * z i
  hsuper : ∀ i < 118, b_tot i + Kz i ≤ z i
  hz_le : ∀ i < 118, z i ≤
    (η - 1 / 1000) * (c0 + (1 - 5 * c0) * (((72 + 6 * (i : ℝ)) / 1200) / ((tR_num : ℝ) / 6400)))
  hM_all_nn : 0 ≤ M_all
  hM_all : ∀ q < 708,
    a_hi q * (1 / (1 - α * ((72 + (q : ℝ) + 1) / 1200) / 1024)) ^ 1024 ≤ M_all
  hM_fin : ∀ q, 228 ≤ q → q < 708 →
    a_hi q * (1 / (1 - α * ((72 + (q : ℝ) + 1) / 1200) / 1024)) ^ 1024 ≤ M_fin
  hC_w0 : ∀ m ∈ Finset.Icc (1 : ℕ) 4,
    (1 / ((m.factorial : ℕ) : ℝ)) *
      (1 / (1 + α * ((tL_num : ℝ) / 6400) / 1024) ^ 1024) * M_all ^ m * M_fin ≤ C_w0
  hC_w0_nn : 0 ≤ C_w0
  hC_cap : (39 / 20 : ℝ) * C_w0 ≤ 19000


/-! ### Section 2: Shell Baseline Weights, Marginal, and Gram Matrix Decomposition -/

/-- Exact piecewise shell baseline intensity `a_s(k) = brM (regOf' k) (qOf k)`. -/
noncomputable def aShell (C : CellRealBounds) (T0 T A B k_split k : ℕ) : ℝ :=
  C.brM (regOf' T0 T A B k_split k) (qOf T0 k_split k)

/-- Ordered bin tuples `Ω_bin = ordStrictTuples T (finCut T0) U' id`. -/
def binTuples (T0 T A B k_split : ℕ) : Finset (List ℕ × ℕ) :=
  ordStrictTuples T (finCut T0) (U_good T0 T A B k_split) id

/-- Ordered bin baseline weight `w₀(l, fin) = (1/|l|!) * (∏ s ∈ l, a_s s / T0) * a_s fin`. -/
noncomputable def binWeight (C : CellRealBounds) (T0 T A B k_split : ℕ) :
    (List ℕ × ℕ) → ℝ :=
  let a_s := aShell C T0 T A B k_split
  ordBaselineWeight (fun _ s => a_s s / (T0 : ℝ)) (fun _ fin => a_s fin)

lemma aShell_bounds (C : CellRealBounds) {T0 T A B k_split k : ℕ}
    (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hkU : k ∈ U_good T0 T A B k_split) :
    let q := qOf T0 k_split k
    C.a_lo q ≤ aShell C T0 T A B k_split k ∧
    aShell C T0 T A B k_split k ≤ C.a_hi q ∧
    (1 / 10 : ℝ) ≤ aShell C T0 T A B k_split k ∧
    aShell C T0 T A B k_split k ≤ 35 := by
  intro q
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hq : q < 708 := qOf_lt_708 hT0 hB_hi hks_lo hkI.2
  have hmask := qOf_regOf'_mem_regMask hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
    hT_lo hT_hi C.htL_lo C.ht_le hkU
  have hbr := C.hbrM_bounds (regOf' T0 T A B k_split k) q hq
  exact ⟨C.ha_lo_le q hq _ hmask, C.ha_hi_ge q hq _ hmask, hbr.1, hbr.2⟩

lemma aShell_partner_eq (C : CellRealBounds) {T0 T A B k_split k : ℕ}
    (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T)
    (hkU : k ∈ U_good T0 T A B k_split) :
    aShell C T0 T A B k_split (T - k) =
      C.brM (partnerRegOf (qOf T0 k_split k)) (qOf T0 k_split (T - k)) := by
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hkT : k ≤ T := by
    have := le_trans (Nat.mul_le_mul_right T0 C.htL_lo) hT_lo; omega
  unfold aShell
  rw [qOf_regOf'_partner hT0 hA_lo hks_lo hks_hi hkI.1 hkI.2 hkT]

/-- Exact closed-form marginal of `binWeight` on `binTuples`:
`marginal k = (a_s k / T0) * (S3_actual k + if T - k ∈ U' then a_s (T - k) else 0)`. -/
theorem marginal_bin_eq (C : CellRealBounds) {T0 T A B k_split k : ℕ}
    (hT0 : 10 ^ 12 ≤ T0)
    (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T)
    (hkU : k ∈ U_good T0 T A B k_split) :
    let U' := U_good T0 T A B k_split
    let a_s := aShell C T0 T A B k_split
    marginal (binTuples T0 T A B k_split) (binWeight C T0 T A B k_split) k =
      (a_s k / (T0 : ℝ)) * (S3_actual T0 T U' a_s k + if T - k ∈ U' then a_s (T - k) else 0) := by
  intro U' a_s
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkP := U_good_props hkU
  have hT_lo75 : 75 * T0 / 100 ≤ T := by
    have := le_trans (Nat.mul_le_mul_right T0 C.htL_lo) hT_lo; omega
  have hk_lt_T : k < T := by omega
  have hmax_fc : finCut T0 ≤ k ∨ finCut T0 ≤ T - k := by unfold finCut; omega
  have hkU' : k ∈ U' := hkU
  unfold binTuples binWeight
  rw [marginal_ordStrictTuples, marginal_sortedStrictTuples T (finCut T0) U' id _ _ hkU',
    finMarginal_sortedStrictTuples]
  simp only [id_eq, hkU', hk_lt_T.le, true_and, and_true]
  have hIcc : Finset.Icc (1 : ℕ) 4 = insert 1 (Finset.Icc (2 : ℕ) 4) := by decide
  have hscale : ∀ (S : Finset ℕ) (m s : ℕ),
      ordConv S m (fun x => a_s x / (T0 : ℝ)) s = (1 / (T0 : ℝ)) ^ m * ordConv S m a_s s := by
    intro S m s
    have hfun : (fun x => a_s x / (T0 : ℝ)) = (fun x => a_s x * (1 / (T0 : ℝ))) := by
      ext x; ring
    rw [hfun, ordConv_scale]
  -- Split `m = 1` vs `m ∈ Icc 2 4` in both the finishing and non-finishing sums.
  have hfin_split :
      (if finCut T0 ≤ k then
        ∑ m ∈ Finset.Icc (1 : ℕ) 4,
          (1 / ((m.factorial : ℕ) : ℝ)) * a_s k *
            ordConv (U'.filter (· < k)) m (fun s => a_s s / (T0 : ℝ)) (T - k)
       else 0) =
      (a_s k / (T0 : ℝ)) * (if finCut T0 ≤ k ∧ T - k ∈ U' ∧ T - k < k then a_s (T - k) else 0) +
      (a_s k / (T0 : ℝ)) * (if finCut T0 ≤ k then
        ∑ m ∈ Finset.Icc (2 : ℕ) 4,
          (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) *
            ordConv (U'.filter (· < k)) m a_s (T - k)
       else 0) := by
    by_cases hfc : finCut T0 ≤ k
    · rw [ite_eq_left hfc, ite_eq_left hfc, hIcc, Finset.sum_insert (by decide), hscale, ordConv_one]
      simp only [Finset.mem_filter, Nat.factorial_one, Nat.cast_one, div_one, pow_one,
        hfc, true_and]
      rw [Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m hm => ?_)
      · split_ifs <;> ring
      · have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        have hp : (1 / (T0 : ℝ)) ^ m = (1 / (T0 : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hm1]
        rw [hscale, hp]
        ring
    · rw [ite_eq_right hfc, ite_eq_right hfc, ite_eq_right (fun h => hfc h.1)]
      ring
  have hmid_split :
      (∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
        ∑ m ∈ Finset.Icc (1 : ℕ) 4,
          if k + fin ≤ T then
            ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (a_s k / (T0 : ℝ)) * a_s fin *
              ordConv (U'.filter (· < fin)) (m - 1) (fun s => a_s s / (T0 : ℝ)) (T - fin - k)
          else 0) =
      (a_s k / (T0 : ℝ)) * (if finCut T0 ≤ T - k ∧ T - k ∈ U' ∧ k < T - k then a_s (T - k) else 0) +
      (a_s k / (T0 : ℝ)) * (∑ m ∈ Finset.Icc (2 : ℕ) 4,
        ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) *
          ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
            if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k)
            else 0) := by
    have hsplit_fin : ∀ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
        (∑ m ∈ Finset.Icc (1 : ℕ) 4,
          if k + fin ≤ T then
            ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (a_s k / (T0 : ℝ)) * a_s fin *
              ordConv (U'.filter (· < fin)) (m - 1) (fun s => a_s s / (T0 : ℝ)) (T - fin - k)
          else 0) =
        (if fin = T - k then (a_s k / (T0 : ℝ)) * a_s fin else 0) +
        (∑ m ∈ Finset.Icc (2 : ℕ) 4,
          if k + fin ≤ T then
            (a_s k / (T0 : ℝ)) * (((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1)) *
              (a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k))
          else 0) := by
      intro fin _
      rw [hIcc, Finset.sum_insert (by decide)]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m _ => ?_)
      · simp only [Nat.sub_self, ordConv_zero, Nat.cast_one, Nat.factorial_one, div_one, one_mul]
        by_cases hfeq : fin = T - k
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left hfeq]; ring
        · by_cases hle : k + fin ≤ T
          · rw [ite_eq_left hle, ite_eq_right (by omega), ite_eq_right hfeq]; ring
          · rw [ite_eq_right hle, ite_eq_right hfeq]
      · split_ifs with hle
        · rw [hscale]; ring
        · rfl
    rw [Finset.sum_congr rfl hsplit_fin, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter]
      by_cases hcond : finCut T0 ≤ T - k ∧ T - k ∈ U' ∧ k < T - k
      · have hmem : T - k ∈ U' ∧ finCut T0 ≤ T - k ∧ T - k ≤ T ∧ k < T - k :=
          ⟨hcond.2.1, hcond.1, Nat.sub_le T k, hcond.2.2⟩
        rw [ite_eq_left hmem, ite_eq_left hcond]
      · have hnot : ¬(T - k ∈ U' ∧ finCut T0 ≤ T - k ∧ T - k ≤ T ∧ k < T - k) := by tauto
        rw [ite_eq_right hnot, ite_eq_right hcond, mul_zero]
    · rw [Finset.sum_comm]
      have hmul_rhs :
          (a_s k / (T0 : ℝ)) * ∑ m ∈ Finset.Icc (2 : ℕ) 4,
            ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) *
              ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
                (if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k)
                 else 0) =
          ∑ m ∈ Finset.Icc (2 : ℕ) 4,
            (a_s k / (T0 : ℝ)) * (((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) *
              ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
                (if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k)
                 else 0)) := Finset.mul_sum _ _ _
      rw [hmul_rhs]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmul_fin :
          (a_s k / (T0 : ℝ)) * (((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) *
            ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
              (if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k)
               else 0)) =
          ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
            ((a_s k / (T0 : ℝ)) * (((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1))) *
              (if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k)
               else 0) := by
        rw [← mul_assoc, Finset.mul_sum]
      rw [hmul_fin]
      refine Finset.sum_congr rfl fun fin _ => ?_
      split_ifs <;> ring
  have hfin_split' :
      (if finCut T0 ≤ k then
        ∑ m ∈ Finset.Icc (1 : ℕ) 4,
          (1 / ((m.factorial : ℕ) : ℝ)) * aShell C T0 T A B k_split k *
            ordConv ((U_good T0 T A B k_split).filter (· < k)) m
              (fun s => aShell C T0 T A B k_split s / (T0 : ℝ)) (T - k)
       else 0) =
      (a_s k / (T0 : ℝ)) * (if finCut T0 ≤ k ∧ T - k ∈ U' ∧ T - k < k then a_s (T - k) else 0) +
      (a_s k / (T0 : ℝ)) * (if finCut T0 ≤ k then
        ∑ m ∈ Finset.Icc (2 : ℕ) 4,
          (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) *
            ordConv (U'.filter (· < k)) m a_s (T - k)
       else 0) := hfin_split
  have hmid_split' :
      (∑ fin ∈ (U_good T0 T A B k_split).filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
        ∑ m ∈ Finset.Icc (1 : ℕ) 4,
          if k + fin ≤ T then
            ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (aShell C T0 T A B k_split k / (T0 : ℝ)) *
              aShell C T0 T A B k_split fin *
              ordConv ((U_good T0 T A B k_split).filter (· < fin)) (m - 1)
                (fun s => aShell C T0 T A B k_split s / (T0 : ℝ)) (T - fin - k)
          else 0) =
      (a_s k / (T0 : ℝ)) * (if finCut T0 ≤ T - k ∧ T - k ∈ U' ∧ k < T - k then a_s (T - k) else 0) +
      (a_s k / (T0 : ℝ)) * (∑ m ∈ Finset.Icc (2 : ℕ) 4,
        ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) *
          ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
            if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k)
            else 0) := hmid_split
  rw [hfin_split', hmid_split']
  have hm1_comb :
      (if finCut T0 ≤ k ∧ T - k ∈ U' ∧ T - k < k then a_s (T - k) else 0) +
      (if finCut T0 ≤ T - k ∧ T - k ∈ U' ∧ k < T - k then a_s (T - k) else 0) =
      (if T - k ∈ U' then a_s (T - k) else 0) := by
    by_cases hTkU : T - k ∈ U'
    · by_cases hlt : T - k < k
      · have hfc1 : finCut T0 ≤ k := by unfold finCut; omega
        rw [ite_eq_left ⟨hfc1, hTkU, hlt⟩, ite_eq_right (by omega), ite_eq_left hTkU, add_zero]
      · have hgt : k < T - k := by omega
        have hfc2 : finCut T0 ≤ T - k := by unfold finCut; omega
        rw [ite_eq_right (by omega), ite_eq_left ⟨hfc2, hTkU, hgt⟩, ite_eq_left hTkU, zero_add]
    · rw [ite_eq_right (fun h => hTkU h.2.1), ite_eq_right (fun h => hTkU h.2.1), ite_eq_right hTkU, add_zero]
  unfold S3_actual
  set p1 := (if finCut T0 ≤ k then
      ∑ m ∈ Finset.Icc (2 : ℕ) 4,
        (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) *
          ordConv (U'.filter (· < k)) m a_s (T - k)
    else 0)
  set p2 := ∑ m ∈ Finset.Icc (2 : ℕ) 4,
      ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) *
        ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
          if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k)
          else 0
  set q1 := (if finCut T0 ≤ k ∧ T - k ∈ U' ∧ T - k < k then a_s (T - k) else 0)
  set q2 := (if finCut T0 ≤ T - k ∧ T - k ∈ U' ∧ k < T - k then a_s (T - k) else 0)
  have hre : (a_s k / (T0 : ℝ)) * q1 + (a_s k / (T0 : ℝ)) * p1 +
      ((a_s k / (T0 : ℝ)) * q2 + (a_s k / (T0 : ℝ)) * p2) =
      (a_s k / (T0 : ℝ)) * ((p1 + p2) + (q1 + q2)) := by ring
  rw [hre, hm1_comb]

/-- Diagonal excess `G(k, k) - marginal k` from repeated occurrences of `k` in `t.1`. -/
noncomputable def fallingDiag (C : CellRealBounds) (T0 T A B k_split k : ℕ) : ℝ :=
  let U' := U_good T0 T A B k_split
  let a_s := aShell C T0 T A B k_split
  ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
    ∑ m ∈ Finset.Icc (2 : ℕ) 4,
      if 2 * k + fin ≤ T then
        (((m : ℝ) * ((m : ℝ) - 1)) / ((m.factorial : ℕ) : ℝ)) * (a_s k / (T0 : ℝ)) ^ 2 * a_s fin *
          ordConv (U'.filter (· < fin)) (m - 2) (fun s => a_s s / (T0 : ℝ)) (T - fin - 2 * k)
      else 0

lemma fallingDiag_bounds (C : CellRealBounds) {T0 T A B k_split k : ℕ}
    (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hkU : k ∈ U_good T0 T A B k_split) :
    0 ≤ fallingDiag C T0 T A B k_split k ∧
      fallingDiag C T0 T A B k_split k ≤ (10 ^ 8 : ℝ) / (T0 : ℝ) ^ 2 := by
  set U' := U_good T0 T A B k_split
  set a_s := aShell C T0 T A B k_split
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_bd : ∀ x ∈ U', (0 : ℝ) ≤ a_s x ∧ a_s x ≤ 35 := fun x hx => by
    have h := aShell_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hx
    exact ⟨by linarith only [h.2.2.1], h.2.2.2⟩
  have hU_card : (U'.card : ℝ) ≤ (T0 : ℝ) := by
    have hsub : U' ⊆ Finset.Icc A B := Finset.sdiff_subset
    have hc : U'.card ≤ T0 := le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega)
    exact_mod_cast hc
  have hscale : ∀ (S : Finset ℕ) (m s : ℕ),
      ordConv S m (fun x => a_s x / (T0 : ℝ)) s = (1 / (T0 : ℝ)) ^ m * ordConv S m a_s s := by
    intro S m s
    have hfun : (fun x => a_s x / (T0 : ℝ)) = (fun x => a_s x * (1 / (T0 : ℝ))) := by ext x; ring
    rw [hfun, ordConv_scale]
  have hord_nn : ∀ (S : Finset ℕ) (m s : ℕ), S ⊆ U' →
      0 ≤ ordConv S m (fun x => a_s x / (T0 : ℝ)) s := fun S m s hSU =>
    ordConv_nonneg (fun x hx => div_nonneg (ha_bd x (hSU hx)).1 hT0_pos.le) m s
  have hord_le : ∀ (S : Finset ℕ) (m s : ℕ), S ⊆ U' → 1 ≤ m →
      ordConv S m (fun x => a_s x / (T0 : ℝ)) s ≤ (35 : ℝ) ^ m / (T0 : ℝ) := by
    intro S m s hSU hm1
    rw [hscale]
    have hle := ordConv_le_M_mul_pow (I := S) (a := a_s) (M := 35)
      (fun x hx => ha_bd x (hSU hx)) (by norm_num) hm1 s
    have hsum : ∑ x ∈ S, a_s x ≤ 35 * (T0 : ℝ) := by
      calc ∑ x ∈ S, a_s x ≤ ∑ _x ∈ S, (35 : ℝ) := Finset.sum_le_sum fun x hx => (ha_bd x (hSU hx)).2
        _ = (S.card : ℝ) * 35 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (U'.card : ℝ) * 35 := mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_le_card hSU) (by norm_num)
        _ ≤ (T0 : ℝ) * 35 := mul_le_mul_of_nonneg_right hU_card (by norm_num)
        _ = 35 * (T0 : ℝ) := by ring
    have hpow : (∑ x ∈ S, a_s x) ^ (m - 1) ≤ (35 * (T0 : ℝ)) ^ (m - 1) :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun x hx => (ha_bd x (hSU hx)).1) hsum _
    have h1 : ordConv S m a_s s ≤ 35 * (35 * (T0 : ℝ)) ^ (m - 1) :=
      le_trans hle (mul_le_mul_of_nonneg_left hpow (by norm_num))
    calc (1 / (T0 : ℝ)) ^ m * ordConv S m a_s s
        ≤ (1 / (T0 : ℝ)) ^ m * (35 * (35 * (T0 : ℝ)) ^ (m - 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (35 : ℝ) ^ m / (T0 : ℝ) := by
          rw [mul_pow, show m = (m - 1) + 1 by omega, pow_succ (1 / (T0 : ℝ)), pow_succ (35 : ℝ)]
          have hcancel : (1 / (T0 : ℝ)) ^ (m - 1) * (T0 : ℝ) ^ (m - 1) = 1 := by
            rw [← mul_pow, one_div_mul_cancel hT0_pos.ne', one_pow]
          calc (1 / (T0 : ℝ)) ^ (m - 1) * (1 / (T0 : ℝ)) *
                (35 * ((35 : ℝ) ^ (m - 1) * (T0 : ℝ) ^ (m - 1)))
              = ((1 / (T0 : ℝ)) ^ (m - 1) * (T0 : ℝ) ^ (m - 1)) *
                  (((35 : ℝ) ^ (m - 1) * 35) * (1 / (T0 : ℝ))) := by ring
            _ = ((35 : ℝ) ^ (m - 1) * 35) / (T0 : ℝ) := by rw [hcancel, one_mul]; ring
  constructor
  · unfold fallingDiag
    refine Finset.sum_nonneg fun fin hfin => Finset.sum_nonneg fun m hm => ?_
    split_ifs
    · have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hfinU := (Finset.mem_filter.mp hfin).1
      have hcoeff : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1)) / ((m.factorial : ℕ) : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg m)
          (by have hm2r : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2; linarith))
          (Nat.cast_nonneg _)
      exact mul_nonneg (mul_nonneg (mul_nonneg hcoeff (sq_nonneg _)) (ha_bd fin hfinU).1)
        (hord_nn _ _ _ (Finset.filter_subset _ _))
    · exact le_rfl
  · unfold fallingDiag
    rw [Finset.sum_comm]
    have hIcc24 : Finset.Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
    rw [hIcc24, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hak : a_s k ≤ 35 := (ha_bd k hkU).2
    have hak0 : 0 ≤ a_s k := (ha_bd k hkU).1
    have hsq : (a_s k / (T0 : ℝ)) ^ 2 ≤ 35 ^ 2 / (T0 : ℝ) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    -- `m = 2`: at most one `fin = T - 2 * k`.
    have hm2 :
        (∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
          if 2 * k + fin ≤ T then
            (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ).factorial : ℕ) : ℝ)) *
              (a_s k / (T0 : ℝ)) ^ 2 * a_s fin *
              ordConv (U'.filter (· < fin)) (2 - 2) (fun s => a_s s / (T0 : ℝ)) (T - fin - 2 * k)
          else 0) ≤ (10 ^ 5 : ℝ) / (T0 : ℝ) ^ 2 := by
      have hterm : ∀ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
          (if 2 * k + fin ≤ T then
            (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ).factorial : ℕ) : ℝ)) *
              (a_s k / (T0 : ℝ)) ^ 2 * a_s fin *
              ordConv (U'.filter (· < fin)) (2 - 2) (fun s => a_s s / (T0 : ℝ)) (T - fin - 2 * k)
           else 0) ≤ if fin = T - 2 * k then (10 ^ 5 : ℝ) / (T0 : ℝ) ^ 2 else 0 := by
        intro fin hfin
        have hfinU := (Finset.mem_filter.mp hfin).1
        simp only [Nat.sub_self, ordConv_zero]
        by_cases hfeq : fin = T - 2 * k
        · rw [ite_eq_left hfeq]
          by_cases hle : 2 * k + fin ≤ T
          · rw [ite_eq_left hle, ite_eq_left (by omega)]
            have hfac : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ).factorial : ℕ) : ℝ) = 1 := by norm_num
            rw [hfac, one_mul, mul_one]
            have h1 := mul_le_mul hsq (ha_bd fin hfinU).2 (ha_bd fin hfinU).1 (by positivity)
            calc (a_s k / (T0 : ℝ)) ^ 2 * a_s fin ≤ 35 ^ 2 / (T0 : ℝ) ^ 2 * 35 := h1
              _ ≤ (10 ^ 5 : ℝ) / (T0 : ℝ) ^ 2 := by
                  rw [mul_comm, mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
          · rw [ite_eq_right hle]; positivity
        · rw [ite_eq_right hfeq]
          by_cases hle : 2 * k + fin ≤ T
          · rw [ite_eq_left hle, ite_eq_right (by omega), mul_zero]
          · rw [ite_eq_right hle]
      calc _ ≤ ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
                (if fin = T - 2 * k then (10 ^ 5 : ℝ) / (T0 : ℝ) ^ 2 else 0) :=
              Finset.sum_le_sum hterm
        _ ≤ (10 ^ 5 : ℝ) / (T0 : ℝ) ^ 2 := by
              rw [Finset.sum_ite_eq']; split_ifs <;> [exact le_rfl; positivity]
    -- `m = 3`: each term ≤ `35^4 / T0^3`, summed over ≤ `T0` terms.
    have hm3 :
        (∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
          if 2 * k + fin ≤ T then
            (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) / (((3 : ℕ).factorial : ℕ) : ℝ)) *
              (a_s k / (T0 : ℝ)) ^ 2 * a_s fin *
              ordConv (U'.filter (· < fin)) (3 - 2) (fun s => a_s s / (T0 : ℝ)) (T - fin - 2 * k)
          else 0) ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) ^ 2 := by
      have hfac : ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) / (((3 : ℕ).factorial : ℕ) : ℝ) = 1 := by norm_num
      have hterm : ∀ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
          (if 2 * k + fin ≤ T then
            (((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) / (((3 : ℕ).factorial : ℕ) : ℝ)) *
              (a_s k / (T0 : ℝ)) ^ 2 * a_s fin *
              ordConv (U'.filter (· < fin)) (3 - 2) (fun s => a_s s / (T0 : ℝ)) (T - fin - 2 * k)
           else 0) ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) ^ 3 := by
        intro fin hfin
        have hfinU := (Finset.mem_filter.mp hfin).1
        split_ifs
        · rw [hfac, one_mul]
          have ho := hord_le (U'.filter (· < fin)) 1 (T - fin - 2 * k) (Finset.filter_subset _ _) le_rfl
          have h1 := mul_le_mul hsq (ha_bd fin hfinU).2 (ha_bd fin hfinU).1 (by positivity)
          have h2 := mul_le_mul h1 ho (hord_nn _ _ _ (Finset.filter_subset _ _)) (by positivity)
          calc (a_s k / (T0 : ℝ)) ^ 2 * a_s fin * _
              ≤ (35 ^ 2 / (T0 : ℝ) ^ 2 * 35) * ((35 : ℝ) ^ 1 / (T0 : ℝ)) := h2
            _ = (35 ^ 4 : ℝ) / (T0 : ℝ) ^ 3 := by ring
            _ ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) ^ 3 :=
                div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hT0_pos.le 3)
        · positivity
      calc _ ≤ ∑ _fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
                ((2 * 10 ^ 6 : ℝ) / (T0 : ℝ) ^ 3) := Finset.sum_le_sum hterm
        _ = ((U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin)).card : ℝ) *
              ((2 * 10 ^ 6 : ℝ) / (T0 : ℝ) ^ 3) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (T0 : ℝ) * ((2 * 10 ^ 6 : ℝ) / (T0 : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right
                (le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hU_card)
                (by positivity)
        _ = (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) ^ 2 := by field_simp [hT0_pos.ne']
    -- `m = 4`: each term ≤ `(1/2) * 35^5 / T0^3`, summed over ≤ `T0` terms.
    have hm4 :
        (∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
          if 2 * k + fin ≤ T then
            (((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - 1) / (((4 : ℕ).factorial : ℕ) : ℝ)) *
              (a_s k / (T0 : ℝ)) ^ 2 * a_s fin *
              ordConv (U'.filter (· < fin)) (4 - 2) (fun s => a_s s / (T0 : ℝ)) (T - fin - 2 * k)
          else 0) ≤ (3 * 10 ^ 7 : ℝ) / (T0 : ℝ) ^ 2 := by
      have hfac : ((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - 1) / (((4 : ℕ).factorial : ℕ) : ℝ) = 1 / 2 := by norm_num
      have hterm : ∀ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
          (if 2 * k + fin ≤ T then
            (((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - 1) / (((4 : ℕ).factorial : ℕ) : ℝ)) *
              (a_s k / (T0 : ℝ)) ^ 2 * a_s fin *
              ordConv (U'.filter (· < fin)) (4 - 2) (fun s => a_s s / (T0 : ℝ)) (T - fin - 2 * k)
           else 0) ≤ (3 * 10 ^ 7 : ℝ) / (T0 : ℝ) ^ 3 := by
        intro fin hfin
        have hfinU := (Finset.mem_filter.mp hfin).1
        split_ifs
        · rw [hfac]
          have ho := hord_le (U'.filter (· < fin)) 2 (T - fin - 2 * k) (Finset.filter_subset _ _) (by decide)
          have h1 := mul_le_mul hsq (ha_bd fin hfinU).2 (ha_bd fin hfinU).1 (by positivity)
          have h1' : (1 / 2 : ℝ) * (a_s k / (T0 : ℝ)) ^ 2 * a_s fin ≤
              (1 / 2 : ℝ) * (35 ^ 2 / (T0 : ℝ) ^ 2 * 35) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
          have h2 := mul_le_mul h1' ho (hord_nn _ _ _ (Finset.filter_subset _ _)) (by positivity)
          calc (1 / 2 : ℝ) * (a_s k / (T0 : ℝ)) ^ 2 * a_s fin * _
              ≤ ((1 / 2 : ℝ) * (35 ^ 2 / (T0 : ℝ) ^ 2 * 35)) * ((35 : ℝ) ^ 2 / (T0 : ℝ)) := h2
            _ = ((1 / 2 : ℝ) * 35 ^ 5) / (T0 : ℝ) ^ 3 := by ring
            _ ≤ (3 * 10 ^ 7 : ℝ) / (T0 : ℝ) ^ 3 :=
                div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hT0_pos.le 3)
        · positivity
      calc _ ≤ ∑ _fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
                ((3 * 10 ^ 7 : ℝ) / (T0 : ℝ) ^ 3) := Finset.sum_le_sum hterm
        _ = ((U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin)).card : ℝ) *
              ((3 * 10 ^ 7 : ℝ) / (T0 : ℝ) ^ 3) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (T0 : ℝ) * ((3 * 10 ^ 7 : ℝ) / (T0 : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right
                (le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hU_card)
                (by positivity)
        _ = (3 * 10 ^ 7 : ℝ) / (T0 : ℝ) ^ 2 := by field_simp [hT0_pos.ne']
    have hsum_le : (10 ^ 5 : ℝ) / (T0 : ℝ) ^ 2 + (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) ^ 2 +
        (3 * 10 ^ 7 : ℝ) / (T0 : ℝ) ^ 2 ≤ (10 ^ 8 : ℝ) / (T0 : ℝ) ^ 2 := by
      have hsq_pos : (0 : ℝ) ≤ (T0 : ℝ) ^ 2 := sq_nonneg _
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hsq_pos
    linarith only [hm2, hm3, hm4, hsum_le]

/-- Exact diagonal Gram matrix entry `G(k, k) = marginal k + fallingDiag k`. -/
theorem tupleGram_diag_bin_eq (C : CellRealBounds) {T0 T A B k_split k : ℕ}
    (hkU : k ∈ U_good T0 T A B k_split) :
    (∑ t ∈ binTuples T0 T A B k_split,
      (tupleCount t k : ℝ) * (tupleCount t k : ℝ) * binWeight C T0 T A B k_split t) =
      marginal (binTuples T0 T A B k_split) (binWeight C T0 T A B k_split) k +
        fallingDiag C T0 T A B k_split k := by
  unfold binTuples binWeight
  have hperm := sum_ordStrictTuples_ordBaselineWeight T (finCut T0) (U_good T0 T A B k_split) id
    (fun _ s => aShell C T0 T A B k_split s / (T0 : ℝ)) (fun _ fin => aShell C T0 T A B k_split fin)
    (fun t => (tupleCount t k : ℝ) * (tupleCount t k : ℝ)) (fun l l' fin hp => by
      simp only [tupleCount, hp.count_eq])
  rw [hperm, marginal_ordStrictTuples]
  have hdiag := tupleGram_diag_sortedStrictTuples T (finCut T0) (U_good T0 T A B k_split) id
    (fun _ _ => le_rfl) (fun _ s => aShell C T0 T A B k_split s / (T0 : ℝ))
    (fun _ fin => aShell C T0 T A B k_split fin) hkU
  simp only [id_eq] at hdiag
  exact hdiag

/-- Exact partner Gram matrix entry `G(k, T - k) = (a_s k * a_s (T - k)) / T0`. -/
theorem tupleGram_partner_bin_eq (C : CellRealBounds) {T0 T A B k_split k : ℕ}
    (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T)
    (hkU : k ∈ U_good T0 T A B k_split) (hTkU : T - k ∈ U_good T0 T A B k_split) :
    (∑ t ∈ binTuples T0 T A B k_split,
      (tupleCount t k : ℝ) * (tupleCount t (T - k) : ℝ) * binWeight C T0 T A B k_split t) =
      (aShell C T0 T A B k_split k * aShell C T0 T A B k_split (T - k)) / (T0 : ℝ) := by
  set U' := U_good T0 T A B k_split
  set a_s := aShell C T0 T A B k_split
  have hkP := U_good_props hkU
  have hT_lo75 : 75 * T0 / 100 ≤ T := by
    have := le_trans (Nat.mul_le_mul_right T0 C.htL_lo) hT_lo; omega
  have hkne : k ≠ T - k := by omega
  have hkT : k ≤ T := by omega
  have hTkk : k + (T - k) = T := by omega
  unfold binTuples binWeight
  have hperm := sum_ordStrictTuples_ordBaselineWeight T (finCut T0) U' id
    (fun _ s => a_s s / (T0 : ℝ)) (fun _ fin => a_s fin)
    (fun t => (tupleCount t k : ℝ) * (tupleCount t (T - k) : ℝ)) (fun l l' fin hp => by
      simp only [tupleCount, hp.count_eq])
  rw [hperm]
  have hoff := tupleGram_offdiag_sortedStrictTuples T (finCut T0) U' id
    (fun _ _ => le_rfl) (fun _ s => a_s s / (T0 : ℝ)) (fun _ fin => a_s fin) hkU hTkU hkne
  simp only [id_eq] at hoff
  rw [hoff]
  have hzero3 :
      (∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin ∧ T - k < fin),
        ∑ m ∈ Finset.Icc (2 : ℕ) 4,
          if k + (T - k) + fin ≤ T then
            (((m : ℝ) * ((m : ℝ) - 1)) / ((m.factorial : ℕ) : ℝ)) *
              (a_s k / (T0 : ℝ)) * (a_s (T - k) / (T0 : ℝ)) * a_s fin *
              ordConv (U'.filter (· < fin)) (m - 2) (fun s => a_s s / (T0 : ℝ)) (T - fin - k - (T - k))
          else 0) = 0 :=
    Finset.sum_eq_zero fun fin hfin => Finset.sum_eq_zero fun m _ => by
      have hfc := (Finset.mem_filter.mp hfin).2.1
      have hfin_pos : 0 < fin := by unfold finCut at hfc; omega
      rw [ite_eq_right (by omega)]
  have hord0 : ∀ (S : Finset ℕ) (m : ℕ), S ⊆ U' → 2 ≤ m →
      ordConv S (m - 1) (fun s => a_s s / (T0 : ℝ)) 0 = 0 := by
    intro S m hSU hm2
    unfold ordConv ordLists
    refine Finset.sum_eq_zero fun l hl => ?_
    exfalso
    rcases Finset.mem_filter.mp hl with ⟨hl_mem, hsum0⟩
    rcases mem_listsOfLen.mp hl_mem with ⟨hlen, hmem⟩
    cases l with
    | nil => simp at hlen; omega
    | cons x tl =>
      have hxU := hSU (hmem x (by simp))
      have hxA := (U_good_props hxU).1
      simp only [List.sum_cons] at hsum0
      omega
  have hsum_only1 : ∀ (S : Finset ℕ) (x y : ℕ), S ⊆ U' →
      (∑ m ∈ Finset.Icc (1 : ℕ) 4,
        ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (a_s x / (T0 : ℝ)) * a_s y *
          ordConv S (m - 1) (fun s => a_s s / (T0 : ℝ)) 0) = (a_s x * a_s y) / (T0 : ℝ) := by
    intro S x y hSU
    have hIcc : Finset.Icc (1 : ℕ) 4 = insert 1 (Finset.Icc (2 : ℕ) 4) := by decide
    rw [hIcc, Finset.sum_insert (by decide)]
    have hrest : ∑ m ∈ Finset.Icc (2 : ℕ) 4,
        ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (a_s x / (T0 : ℝ)) * a_s y *
          ordConv S (m - 1) (fun s => a_s s / (T0 : ℝ)) 0 = 0 :=
      Finset.sum_eq_zero fun m hm => by rw [hord0 S m hSU (Finset.mem_Icc.mp hm).1, mul_zero]
    rw [hrest, add_zero, Nat.sub_self, ordConv_zero, ite_eq_left rfl]
    simp only [Nat.cast_one, Nat.factorial_one, div_one, one_mul, mul_one]
    ring
  rw [hzero3, add_zero]
  have hsub1 : T - k - (T - k) = 0 := Nat.sub_self _
  have hsub2 : T - (T - k) - k = 0 := by omega
  rw [hsub1, hsub2, hsum_only1 _ _ _ (Finset.filter_subset _ _),
    hsum_only1 _ _ _ (Finset.filter_subset _ _)]
  by_cases hlt : T - k < k
  · have hfc1 : finCut T0 ≤ k := by unfold finCut; omega
    rw [ite_eq_left ⟨hfc1, hkT, hlt, by omega⟩, ite_eq_right (by omega), add_zero]; ring
  · have hgt : k < T - k := by omega
    have hfc2 : finCut T0 ≤ T - k := by unfold finCut; omega
    rw [ite_eq_right (by omega), ite_eq_left ⟨hfc2, Nat.sub_le T k, hgt, by omega⟩, zero_add]

private lemma offdiag_part_fin {T0 T : ℕ} {U' : Finset ℕ} {a_s : ℕ → ℝ} {k l : ℕ}
    (hkT : k ≤ T) (hkl_ne_T : k + l ≠ T) :
    (if finCut T0 ≤ k ∧ k ≤ T ∧ l < k ∧ k + l ≤ T then
      ∑ m ∈ Finset.Icc (1 : ℕ) 4,
        ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (a_s l / (T0 : ℝ)) * a_s k *
          ordConv (U'.filter (· < k)) (m - 1) (fun s => a_s s / (T0 : ℝ)) (T - k - l)
     else 0) =
    (a_s k * a_s l / (T0 : ℝ) ^ 2) *
      ((if k + l ≤ T ∧ T - k - l ∈ U' ∧ finCut T0 ≤ k ∧ l < k ∧ T - k - l < k then a_s (T - k - l) else 0) +
       (if finCut T0 ≤ k ∧ l < k ∧ k + l ≤ T then
         (3 / 6 : ℝ) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < k)) 2 a_s (T - k - l) +
         (4 / 24 : ℝ) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < k)) 3 a_s (T - k - l)
        else 0)) := by
  have hIcc14 : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
  have hscale : ∀ (S : Finset ℕ) (m s : ℕ),
      ordConv S m (fun x => a_s x / (T0 : ℝ)) s = (1 / (T0 : ℝ)) ^ m * ordConv S m a_s s := by
    intro S m s
    have hfun : (fun x => a_s x / (T0 : ℝ)) = (fun x => a_s x * (1 / (T0 : ℝ))) := by ext x; ring
    rw [hfun, ordConv_scale]
  by_cases hc : finCut T0 ≤ k ∧ l < k ∧ k + l ≤ T
  · rw [ite_eq_left ⟨hc.1, hkT, hc.2.1, hc.2.2⟩, ite_eq_left hc]
    rw [hIcc14, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Nat.sub_self, ordConv_zero, show T - k - l ≠ 0 by omega, ↓reduceIte, mul_zero, zero_add]
    rw [hscale, hscale, hscale, ordConv_one]
    simp only [Finset.mem_filter]
    have h2f : ((2 : ℕ) : ℝ) / (((2 : ℕ).factorial : ℕ) : ℝ) = 1 := by norm_num
    have h3f : ((3 : ℕ) : ℝ) / (((3 : ℕ).factorial : ℕ) : ℝ) = 3 / 6 := by norm_num
    have h4f : ((4 : ℕ) : ℝ) / (((4 : ℕ).factorial : ℕ) : ℝ) = 4 / 24 := by norm_num
    rw [h2f, h3f, h4f]
    by_cases hz : T - k - l ∈ U' ∧ T - k - l < k
    · rw [ite_eq_left hz, ite_eq_left ⟨hc.2.2, hz.1, hc.1, hc.2.1, hz.2⟩]; ring
    · rw [ite_eq_right hz, ite_eq_right (by tauto)]; ring
  · rw [ite_eq_right (by tauto), ite_eq_right hc, ite_eq_right (by tauto)]; ring

private lemma offdiag_part_mid {T0 T : ℕ} {U' : Finset ℕ} {a_s : ℕ → ℝ} {k l : ℕ} :
    (∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin ∧ l < fin),
      ∑ m ∈ Finset.Icc (2 : ℕ) 4,
        if k + l + fin ≤ T then
          (((m : ℝ) * ((m : ℝ) - 1)) / ((m.factorial : ℕ) : ℝ)) *
            (a_s k / (T0 : ℝ)) * (a_s l / (T0 : ℝ)) * a_s fin *
            ordConv (U'.filter (· < fin)) (m - 2) (fun s => a_s s / (T0 : ℝ)) (T - fin - k - l)
        else 0) =
    (a_s k * a_s l / (T0 : ℝ) ^ 2) *
      ((if k + l ≤ T ∧ T - k - l ∈ U' ∧ finCut T0 ≤ T - k - l ∧ k < T - k - l ∧ l < T - k - l then
          a_s (T - k - l) else 0) +
       ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin ∧ l < fin),
         if k + l + fin ≤ T then
           a_s fin *
             ((6 / 6 : ℝ) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < fin)) 1 a_s (T - fin - k - l) +
              (12 / 24 : ℝ) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < fin)) 2 a_s (T - fin - k - l))
         else 0) := by
  have hIcc24 : Finset.Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
  have hscale : ∀ (S : Finset ℕ) (m s : ℕ),
      ordConv S m (fun x => a_s x / (T0 : ℝ)) s = (1 / (T0 : ℝ)) ^ m * ordConv S m a_s s := by
    intro S m s
    have hfun : (fun x => a_s x / (T0 : ℝ)) = (fun x => a_s x * (1 / (T0 : ℝ))) := by ext x; ring
    rw [hfun, ordConv_scale]
  have hsplit_fin : ∀ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin ∧ l < fin),
      (∑ m ∈ Finset.Icc (2 : ℕ) 4,
        if k + l + fin ≤ T then
          (((m : ℝ) * ((m : ℝ) - 1)) / ((m.factorial : ℕ) : ℝ)) *
            (a_s k / (T0 : ℝ)) * (a_s l / (T0 : ℝ)) * a_s fin *
            ordConv (U'.filter (· < fin)) (m - 2) (fun s => a_s s / (T0 : ℝ)) (T - fin - k - l)
        else 0) =
      (if fin = T - k - l ∧ k + l ≤ T then (a_s k * a_s l / (T0 : ℝ) ^ 2) * a_s fin else 0) +
      (a_s k * a_s l / (T0 : ℝ) ^ 2) *
        (if k + l + fin ≤ T then
          a_s fin *
            ((6 / 6 : ℝ) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < fin)) 1 a_s (T - fin - k - l) +
             (12 / 24 : ℝ) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < fin)) 2 a_s (T - fin - k - l))
         else 0) := by
    intro fin _
    rw [hIcc24, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    by_cases hle : k + l + fin ≤ T
    · rw [ite_eq_left hle, ite_eq_left hle, ite_eq_left hle, ite_eq_left hle]
      rw [Nat.sub_self, ordConv_zero, hscale, hscale]
      have h2f : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ).factorial : ℕ) : ℝ) = 1 := by norm_num
      have h3f : ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) / (((3 : ℕ).factorial : ℕ) : ℝ) = 6 / 6 := by norm_num
      have h4f : ((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - 1) / (((4 : ℕ).factorial : ℕ) : ℝ) = 12 / 24 := by norm_num
      rw [h2f, h3f, h4f]
      have hiff : (T - fin - k - l = 0) ↔ (fin = T - k - l ∧ k + l ≤ T) := by omega
      by_cases hz : fin = T - k - l ∧ k + l ≤ T
      · rw [ite_eq_left (hiff.mpr hz), ite_eq_left hz]; ring
      · rw [ite_eq_right (fun h => hz (hiff.mp h)), ite_eq_right hz]; ring
    · rw [ite_eq_right hle, ite_eq_right hle, ite_eq_right hle, ite_eq_right hle, ite_eq_right (by omega)]; ring
  rw [Finset.sum_congr rfl hsplit_fin, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  refine congrArg₂ (· + ·) ?_ rfl
  have hite :
      (∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin ∧ l < fin),
        if fin = T - k - l ∧ k + l ≤ T then (a_s k * a_s l / (T0 : ℝ) ^ 2) * a_s fin else 0) =
      if k + l ≤ T then
        ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin ∧ l < fin),
          if fin = T - k - l then (a_s k * a_s l / (T0 : ℝ) ^ 2) * a_s fin else 0
      else 0 := by
    by_cases hkl_le : k + l ≤ T
    · rw [ite_eq_left hkl_le]; refine Finset.sum_congr rfl fun fin _ => by simp [hkl_le]
    · rw [ite_eq_right hkl_le]; exact Finset.sum_eq_zero fun fin _ => by simp [hkl_le]
  rw [hite]
  by_cases hkl_le : k + l ≤ T
  · rw [ite_eq_left hkl_le, Finset.sum_ite_eq']
    simp only [Finset.mem_filter]
    by_cases hc : T - k - l ∈ U' ∧ finCut T0 ≤ T - k - l ∧ k < T - k - l ∧ l < T - k - l
    · rw [ite_eq_left ⟨hc.1, hc.2.1, by omega, hc.2.2.1, hc.2.2.2⟩,
        ite_eq_left ⟨hkl_le, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩]
    · rw [ite_eq_right (by tauto), ite_eq_right (by tauto), mul_zero]
  · rw [ite_eq_right hkl_le, ite_eq_right (by tauto), mul_zero]

/-- Exact off-diagonal non-partner Gram matrix entry (`l ≠ k`, `l ≠ T - k`):
`G(k, l) = (a_s k * a_s l / T0^2) * (H2_actual k l + H34_actual k l)`. -/
theorem tupleGram_offdiag_bin_eq (C : CellRealBounds) {T0 T A B k_split k l : ℕ}
    (hT0 : 10 ^ 12 ≤ T0) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T)
    (hkU : k ∈ U_good T0 T A B k_split) (hlU : l ∈ U_good T0 T A B k_split)
    (hkl : k ≠ l) (hlTk : l ≠ T - k) :
    let U' := U_good T0 T A B k_split
    let a_s := aShell C T0 T A B k_split
    (∑ t ∈ binTuples T0 T A B k_split,
      (tupleCount t k : ℝ) * (tupleCount t l : ℝ) * binWeight C T0 T A B k_split t) =
      (a_s k * a_s l / (T0 : ℝ) ^ 2) * (H2_actual T0 T U' a_s k l + H34_actual T0 T U' a_s k l) := by
  intro U' a_s
  have hkP := U_good_props hkU
  have hlP := U_good_props hlU
  have hT_lo75 : 75 * T0 / 100 ≤ T := by
    have := le_trans (Nat.mul_le_mul_right T0 C.htL_lo) hT_lo; omega
  have hkT : k ≤ T := by omega
  have hlT : l ≤ T := by omega
  have hkl_ne_T : k + l ≠ T := by omega
  have hlk_ne_T : l + k ≠ T := by omega
  unfold binTuples binWeight
  have hperm := sum_ordStrictTuples_ordBaselineWeight T (finCut T0) U' id
    (fun _ s => a_s s / (T0 : ℝ)) (fun _ fin => a_s fin)
    (fun t => (tupleCount t k : ℝ) * (tupleCount t l : ℝ)) (fun l1 l2 fin hp => by
      simp only [tupleCount, hp.count_eq])
  rw [hperm]
  have hoff := tupleGram_offdiag_sortedStrictTuples T (finCut T0) U' id
    (fun _ _ => le_rfl) (fun _ s => a_s s / (T0 : ℝ)) (fun _ fin => a_s fin) hkU hlU hkl
  simp only [id_eq] at hoff
  rw [hoff]
  have hpart1 := offdiag_part_fin (T0 := T0) (T := T) (U' := U') (a_s := a_s) hkT hkl_ne_T
  have hpart2 :
      (if finCut T0 ≤ l ∧ l ≤ T ∧ k < l ∧ k + l ≤ T then
        ∑ m ∈ Finset.Icc (1 : ℕ) 4,
          ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (a_s k / (T0 : ℝ)) * a_s l *
            ordConv (U'.filter (· < l)) (m - 1) (fun s => a_s s / (T0 : ℝ)) (T - l - k)
       else 0) =
      (a_s k * a_s l / (T0 : ℝ) ^ 2) *
        ((if k + l ≤ T ∧ T - k - l ∈ U' ∧ finCut T0 ≤ l ∧ k < l ∧ T - k - l < l then a_s (T - k - l) else 0) +
         (if finCut T0 ≤ l ∧ k < l ∧ k + l ≤ T then
           (3 / 6 : ℝ) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < l)) 2 a_s (T - l - k) +
           (4 / 24 : ℝ) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < l)) 3 a_s (T - l - k)
          else 0)) := by
    have h2 := offdiag_part_fin (T0 := T0) (T := T) (U' := U') (a_s := a_s) hlT hlk_ne_T
    have hTlk : T - l - k = T - k - l := by omega
    have hadd : l + k = k + l := Nat.add_comm l k
    rw [hadd] at h2
    rw [h2, mul_comm (a_s l) (a_s k)]
    simp only [hTlk]
  have hpart3 := offdiag_part_mid (T0 := T0) (T := T) (U' := U') (a_s := a_s) (k := k) (l := l)
  -- Combine the three disjoint `H2_actual` cases.
  have hH2_comb :
      (if k + l ≤ T ∧ T - k - l ∈ U' ∧ finCut T0 ≤ k ∧ l < k ∧ T - k - l < k then a_s (T - k - l) else 0) +
      (if k + l ≤ T ∧ T - k - l ∈ U' ∧ finCut T0 ≤ l ∧ k < l ∧ T - k - l < l then a_s (T - k - l) else 0) +
      (if k + l ≤ T ∧ T - k - l ∈ U' ∧ finCut T0 ≤ T - k - l ∧ k < T - k - l ∧ l < T - k - l then
        a_s (T - k - l) else 0) =
      H2_actual T0 T U' a_s k l := by
    unfold H2_actual
    by_cases h1 : k + l ≤ T ∧ T - k - l ∈ U'
    · by_cases ha : finCut T0 ≤ k ∧ l < k ∧ T - k - l < k
      · rw [ite_eq_left ⟨h1.1, h1.2, ha⟩,
          ite_eq_right (fun h => Nat.lt_asymm ha.2.1 h.2.2.2.1),
          ite_eq_right (fun h => Nat.lt_asymm ha.2.2 h.2.2.2.1),
          ite_eq_left ⟨h1.1, h1.2, Or.inl ha⟩]; ring
      · by_cases hb : finCut T0 ≤ l ∧ k < l ∧ T - k - l < l
        · rw [ite_eq_right (fun h => ha h.2.2),
            ite_eq_left ⟨h1.1, h1.2, hb⟩,
            ite_eq_right (fun h => Nat.lt_asymm hb.2.2 h.2.2.2.2),
            ite_eq_left ⟨h1.1, h1.2, Or.inr (Or.inl hb)⟩]; ring
        · by_cases hc : finCut T0 ≤ T - k - l ∧ k < T - k - l ∧ l < T - k - l
          · rw [ite_eq_right (fun h => ha h.2.2),
              ite_eq_right (fun h => hb h.2.2),
              ite_eq_left ⟨h1.1, h1.2, hc⟩,
              ite_eq_left ⟨h1.1, h1.2, Or.inr (Or.inr hc)⟩]; ring
          · rw [ite_eq_right (fun h => ha h.2.2),
              ite_eq_right (fun h => hb h.2.2),
              ite_eq_right (fun h => hc h.2.2),
              ite_eq_right (fun h => h.2.2.elim ha (fun h' => h'.elim hb hc))]; ring
    · rw [ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩),
        ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩),
        ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩),
        ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)]; ring
  rw [hpart1, hpart2, hpart3]
  unfold H34_actual
  rw [← hH2_comb]
  ring

/-! ### Section 3: Block `2 × 2` Inverse (`bt_d`, `bt_o`), `E_bad`, and `F_ker_raw` Enclosure -/

/-- Exact diagonal block entry `d_B0 k = marginal Ω_bin w0_bin k`. -/
noncomputable def dB0 (C : CellRealBounds) (T0 T A B k_split k : ℕ) : ℝ :=
  marginal (binTuples T0 T A B k_split) (binWeight C T0 T A B k_split) k

/-- Exact partner block entry `c_B0 k = (a_s k * a_s (T - k)) / T0`. -/
noncomputable def cB0 (C : CellRealBounds) (T0 T A B k_split k : ℕ) : ℝ :=
  (aShell C T0 T A B k_split k * aShell C T0 T A B k_split (T - k)) / (T0 : ℝ)

/-- Scaled block-inverse diagonal multiplier `bt_d k`. -/
noncomputable def btD (C : CellRealBounds) (T0 T A B k_split k : ℕ) : ℝ :=
  let U' := U_good T0 T A B k_split
  let a_s := aShell C T0 T A B k_split
  let s1 := S3_actual T0 T U' a_s k
  if T - k ∈ U' then
    let s2 := S3_actual T0 T U' a_s (T - k)
    1 / (s1 + a_s (T - k) * (s2 / (s2 + a_s k)))
  else
    1 / s1

/-- Scaled block-inverse off-diagonal partner multiplier `bt_o k`. -/
noncomputable def btO (C : CellRealBounds) (T0 T A B k_split k : ℕ) : ℝ :=
  let U' := U_good T0 T A B k_split
  let a_s := aShell C T0 T A B k_split
  let s1 := S3_actual T0 T U' a_s k
  if T - k ∈ U' then
    let s2 := S3_actual T0 T U' a_s (T - k)
    (a_s (T - k) / (s2 + a_s k)) / (s1 + a_s (T - k) * (s2 / (s2 + a_s k)))
  else
    0

lemma S3_actual_in_bounds (C : CellRealBounds) {T0 T A B k_split k : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hkU : k ∈ U_good T0 T A B k_split) :
    let q := qOf T0 k_split k
    C.S3_lo q ≤ S3_actual T0 T (U_good T0 T A B k_split) (aShell C T0 T A B k_split) k ∧
    S3_actual T0 T (U_good T0 T A B k_split) (aShell C T0 T A B k_split) k ≤ C.S3_hi q := by
  intro q
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hq : q < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1).2
  have ha_lo_nn : ∀ q' < 708, 0 ≤ C.a_lo q' := fun q' hq' => by linarith [(C.ha_lo_bounds q' hq').1]
  have ha_hi_nn : ∀ q' < 708, 0 ≤ C.a_hi q' := fun q' hq' => by linarith [(C.ha_hi_bounds q' hq').1]
  obtain ⟨y, hy_lo, hy_hi, hlo, hhi⟩ := S3_actual_bounds hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
    hT_lo hT_hi C.htL_lo C.ht_le C.htR_hi ha_lo_nn (fun q' hq' => (C.ha_lo_bounds q' hq').2)
    ha_hi_nn (fun q' hq' => (C.ha_hi_bounds q' hq').2)
    (fun x hx => (aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hx).1)
    (fun x hx => (aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hx).2.1)
    hkU
  have hS3_nn_act : 0 ≤ S3_actual T0 T (U_good T0 T A B k_split) (aShell C T0 T A B k_split) k := by
    unfold S3_actual
    have ha_s_nn : ∀ x ∈ U_good T0 T A B k_split, 0 ≤ aShell C T0 T A B k_split x := fun x hx => by
      linarith [(aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hx).2.2.1]
    have hconv_nn : ∀ (S : Finset ℕ) (m s : ℕ), S ⊆ U_good T0 T A B k_split →
        0 ≤ ordConv S m (aShell C T0 T A B k_split) s := by
      intro S m s hsub
      unfold ordConv
      refine Finset.sum_nonneg fun l hl => List.prod_nonneg ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      have huS := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2 u hu
      exact ha_s_nn u (hsub huS)
    refine add_nonneg ?_ (Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (Finset.sum_nonneg fun fin hfin => ?_))
    · split_ifs
      · exact Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (hconv_nn _ _ _ (Finset.filter_subset _ _))
      · exact le_refl 0
    · split_ifs
      · exact mul_nonneg (ha_s_nn fin (Finset.mem_filter.mp hfin).1)
          (hconv_nn _ _ _ (Finset.filter_subset _ _))
      · exact le_refl 0
  exact ⟨le_trans (C.hS3_lo q hq y hy_lo hy_hi) (max_le hS3_nn_act hlo),
    le_trans hhi (C.hS3_hi q hq y hy_lo hy_hi)⟩

lemma H34_actual_in_bounds (C : CellRealBounds) {T0 T A B k_split k l : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hkU : k ∈ U_good T0 T A B k_split) (hlU : l ∈ U_good T0 T A B k_split) :
    let i := cOf T0 k_split k
    let j := cOf T0 k_split l
    C.H34_lo i j ≤ H34_actual T0 T (U_good T0 T A B k_split) (aShell C T0 T A B k_split) k l ∧
    H34_actual T0 T (U_good T0 T A B k_split) (aShell C T0 T A B k_split) k l ≤ C.H34_hi i j := by
  intro i j
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hi : i < 118 := cOf_lt_118 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1).2
  have hj : j < 118 := cOf_lt_118 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hlU).1).2
  have ha_lo_nn : ∀ q' < 708, 0 ≤ C.a_lo q' := fun q' hq' => by linarith [(C.ha_lo_bounds q' hq').1]
  have ha_hi_nn : ∀ q' < 708, 0 ≤ C.a_hi q' := fun q' hq' => by linarith [(C.ha_hi_bounds q' hq').1]
  have hH34_nn_act : ∀ x y : ℕ, 0 ≤ H34_actual T0 T (U_good T0 T A B k_split) (aShell C T0 T A B k_split) x y := by
    intro x y
    have ha_s_nn : ∀ z ∈ U_good T0 T A B k_split, 0 ≤ aShell C T0 T A B k_split z := fun z hz => by
      linarith [(aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hz).2.2.1]
    have hord_nn : ∀ (S : Finset ℕ) (m s : ℕ), S ⊆ U_good T0 T A B k_split →
        0 ≤ ordConv S m (aShell C T0 T A B k_split) s := fun S m s hSU => by
      unfold ordConv ordLists
      refine Finset.sum_nonneg fun xs hxs => List.prod_nonneg fun w hw => ?_
      rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
      exact ha_s_nn z (hSU ((mem_listsOfLen.mp (Finset.mem_filter.mp hxs).1).2 z hz))
    unfold H34_actual
    refine add_nonneg (add_nonneg ?_ ?_) (Finset.sum_nonneg fun fin hfin => ?_)
    · split_ifs
      · exact add_nonneg (mul_nonneg (by positivity) (hord_nn _ _ _ (Finset.filter_subset _ _)))
          (mul_nonneg (by positivity) (hord_nn _ _ _ (Finset.filter_subset _ _)))
      · exact le_rfl
    · split_ifs
      · exact add_nonneg (mul_nonneg (by positivity) (hord_nn _ _ _ (Finset.filter_subset _ _)))
          (mul_nonneg (by positivity) (hord_nn _ _ _ (Finset.filter_subset _ _)))
      · exact le_rfl
    · split_ifs
      · exact mul_nonneg (ha_s_nn fin (Finset.mem_filter.mp hfin).1)
          (add_nonneg (mul_nonneg (by positivity) (hord_nn _ _ _ (Finset.filter_subset _ _)))
            (mul_nonneg (by positivity) (hord_nn _ _ _ (Finset.filter_subset _ _))))
      · exact le_rfl
  have hsym := C.hH34_symm i hi j hj
  by_cases hij : i ≤ j
  · obtain ⟨y, hy_lo, hy_hi, hlo, hhi⟩ := H34_actual_bounds hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hT_lo hT_hi C.htL_lo C.ht_le C.htR_hi ha_lo_nn (fun q' hq' => (C.ha_lo_bounds q' hq').2)
      ha_hi_nn (fun q' hq' => (C.ha_hi_bounds q' hq').2)
      (fun x hx => (aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hx).1)
      (fun x hx => (aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hx).2.1)
      hkU hlU hij
    exact ⟨le_trans (C.hH34_lo i hi j hj hij y hy_lo hy_hi) (max_le (hH34_nn_act k l) hlo),
      le_trans hhi (C.hH34_hi i hi j hj hij y hy_lo hy_hi)⟩
  · have hji : j ≤ i := by omega
    obtain ⟨y, hy_lo, hy_hi, hlo, hhi⟩ := H34_actual_bounds hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hT_lo hT_hi C.htL_lo C.ht_le C.htR_hi ha_lo_nn (fun q' hq' => (C.ha_lo_bounds q' hq').2)
      ha_hi_nn (fun q' hq' => (C.ha_hi_bounds q' hq').2)
      (fun x hx => (aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hx).1)
      (fun x hx => (aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hx).2.1)
      hlU hkU hji
    rw [H34_actual_symm, hsym.1, hsym.2]
    exact ⟨le_trans (C.hH34_lo j hj i hi hji y hy_lo hy_hi) (max_le (hH34_nn_act l k) hlo),
      le_trans hhi (C.hH34_hi j hj i hi hji y hy_lo hy_hi)⟩

lemma partner_props_of_mem (C : CellRealBounds) {T0 T A B k_split k : ℕ}
    (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hkU : k ∈ U_good T0 T A B k_split) (hTkU : T - k ∈ U_good T0 T A B k_split) :
    let q := qOf T0 k_split k
    let qp := qOf T0 k_split (T - k)
    hasPartnerCond C.tL_num C.tR_num q ∧
    isPartnerQ C.tL_num C.tR_num q qp ∧
    regOf' T0 T A B k_split k ≠ 0 ∧
    partnerInReg (regOf' T0 T A B k_split k) qp := by
  intro q qp
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hTkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hTkU).1
  have hkT : k ≤ T := by
    have := le_trans (Nat.mul_le_mul_right T0 C.htL_lo) hT_lo; omega
  have hqp_bd := partner_qOf_bounds hT0 hA_lo hB_hi hks_lo hks_hi hT_lo hT_hi C.htL_lo C.ht_le
    hkI.1 hkI.2 hTkI.1 hTkI.2 hkT
  have hqp_lt : qp < 708 := qOf_lt_708 hT0 hB_hi hks_lo hTkI.2
  have hqp_mask : regMask C.tL_num C.tR_num qp (partnerRegOf q) = true := by
    have h1 := qOf_regOf'_mem_regMask hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hT_lo hT_hi C.htL_lo C.ht_le hTkU
    rwa [qOf_regOf'_partner hT0 hA_lo hks_lo hks_hi hkI.1 hkI.2 hkT] at h1
  have hisP : isPartnerQ C.tL_num C.tR_num q qp := ⟨hqp_bd.1, hqp_bd.2, hqp_lt, hqp_mask⟩
  have hnot_out1 : 16 * 72 < 3 * (C.tR_num : ℤ) - 16 * (72 + (q : ℤ)) := by
    by_contra hle
    exact partner_not_mem_Icc_of_out_qOf hT0 hA_lo hB_hi hks_lo hks_hi hT_lo hT_hi
      C.htL_lo C.ht_le hkU (Or.inl (by omega)) (Finset.mem_sdiff.mp hTkU).1
  have hnot_out2 : 3 * (C.tL_num : ℤ) - 16 * (72 + (q : ℤ) + 1) < 16 * 780 ∨ 345 ≤ q := by
    by_contra h
    push Not at h
    exact partner_not_mem_Icc_of_out_qOf hT0 hA_lo hB_hi hks_lo hks_hi hT_lo hT_hi
      C.htL_lo C.ht_le hkU (Or.inr ⟨h.1, by omega⟩) (Finset.mem_sdiff.mp hTkU).1
  have hne0 : regOf' T0 T A B k_split k ≠ 0 := qOf_regOf'_ne_zero hTkI.1 hTkI.2 hkT
  have hpin : partnerInReg (regOf' T0 T A B k_split k) qp := by
    have hfc_iff := finCut_le_iff_qOf hT0 hA_lo hks_lo hks_hi hTkI.1
    have h348_iff := qOf_lt_348_iff hT0 hA_lo hks_lo hks_hi hTkI.1
    unfold regOf'
    have hnot0 : ¬(T < k + A ∨ B < T - k) := by omega
    rw [ite_eq_right hnot0]
    by_cases hks : k_split ≤ T - k
    · rw [ite_eq_left hks]; dsimp only [partnerInReg]
      by_contra hlt
      exact Nat.not_lt.mpr hks (h348_iff.mp (Nat.lt_of_not_ge hlt))
    · rw [ite_eq_right hks]
      have hqp348 : qp < 348 := h348_iff.mpr (Nat.lt_of_not_ge hks)
      by_cases hfc : finCut T0 ≤ T - k
      · rw [ite_eq_left hfc]; dsimp only [partnerInReg]
        exact ⟨hfc_iff.mp hfc, hqp348⟩
      · rw [ite_eq_right hfc]; dsimp only [partnerInReg]
        by_contra hge
        exact hfc (hfc_iff.mpr (Nat.le_of_not_lt hge))
  exact ⟨⟨hnot_out1, hnot_out2, qp, hisP⟩, hisP, hne0, hpin⟩

lemma no_partner_props_of_not_mem (C : CellRealBounds) {T0 T A B k_split k : ℕ}
    (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hkU : k ∈ U_good T0 T A B k_split) (hTkU : T - k ∉ U_good T0 T A B k_split) :
    ¬strictPartnerIn C.tL_num C.tR_num (qOf T0 k_split k) ∧
      regOf' T0 T A B k_split k = 0 := by
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hT_lo75 : 75 * T0 / 100 ≤ T := by
    have := le_trans (Nat.mul_le_mul_right T0 C.htL_lo) hT_lo; omega
  have hnotIcc : T - k ∉ Finset.Icc A B := fun hI =>
    hTkU (U_good_symm (by omega) hT_lo75 hB_hi hkU hI)
  refine ⟨fun hs => hnotIcc (partner_mem_Icc_of_in_qOf hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
    hT_lo hT_hi hkI.1 hkI.2 hs.1 hs.2), ?_⟩
  unfold regOf'
  rw [Finset.mem_Icc] at hnotIcc
  have hkT : k ≤ T := by omega
  rw [ite_eq_left (by omega)]

lemma bt_bounds (C : CellRealBounds) {T0 T A B k_split k : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hkU : k ∈ U_good T0 T A B k_split) :
    let q := qOf T0 k_split k
    C.bt_d_lo q ≤ btD C T0 T A B k_split k ∧ btD C T0 T A B k_split k ≤ C.bt_d_hi q ∧
    C.bt_o_lo q ≤ btO C T0 T A B k_split k ∧ btO C T0 T A B k_split k ≤ C.bt_o_hi q := by
  intro q
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hq : q < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hkI.2
  have hs1 := S3_actual_in_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU
  unfold btD btO
  by_cases hTkU : T - k ∈ U_good T0 T A B k_split
  · rw [ite_eq_left hTkU, ite_eq_left hTkU]
    have ⟨hhasP, hisP, hne0, _⟩ := partner_props_of_mem C hT0_12 hA_lo hA_hi hB_lo hB_hi
      hks_lo hks_hi hT_lo hT_hi hkU hTkU
    have hmask := qOf_regOf'_mem_regMask hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hT_lo hT_hi C.htL_lo C.ht_le hkU
    have hs2 := S3_actual_in_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hTkU
    have hap := aShell_partner_eq C hT0_12 hA_lo hB_hi hks_lo hks_hi hT_lo hkU
    rw [hap]
    exact C.hbt_with_partner q hq hhasP _ hmask hne0 _ hisP _ _ hs1.1 hs1.2 hs2.1 hs2.2
  · rw [ite_eq_right hTkU, ite_eq_right hTkU]
    have ⟨hns, _⟩ := no_partner_props_of_not_mem C hT0_12 hA_lo hA_hi hB_lo hB_hi
      hks_lo hks_hi hT_lo hT_hi hkU hTkU
    have hbd := C.hbt_no_partner q hq hns _ hs1.1 hs1.2
    have hnn := C.hbt_nn q hq
    exact ⟨hbd.1, hbd.2.1, hbd.2.2, le_trans hnn.2.2.2.1 hnn.2.2.2.2.1⟩

lemma B0_inv_nonzero_and_apply (C : CellRealBounds) {T0 T A B k_split : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0) :
    let U' := U_good T0 T A B k_split
    let d := dB0 C T0 T A B k_split
    let c := cB0 C T0 T A B k_split
    (∀ k ∈ U', T - k ∉ U' → d k ≠ 0) ∧
    (∀ k ∈ U', T - k ∈ U' → d k * d (T - k) - c k * c (T - k) ≠ 0) ∧
    (∀ (x : U' → ℝ) (k : U'),
      partialBlock2x2InvLinear T U' d c x k =
        ((T0 : ℝ) / aShell C T0 T A B k_split k.1) * btD C T0 T A B k_split k.1 * x k -
        (if h : T - k.1 ∈ U' then
          ((T0 : ℝ) / aShell C T0 T A B k_split (T - k.1)) * btO C T0 T A B k_split k.1 *
            x ⟨T - k.1, h⟩
         else 0)) := by
  intro U' d c
  set a_s := aShell C T0 T A B k_split
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_lo75 : 75 * T0 / 100 ≤ T := by
    have := le_trans (Nat.mul_le_mul_right T0 C.htL_lo) hT_lo; omega
  have ha_pos : ∀ k ∈ U', (0 : ℝ) < a_s k := fun k hk => by
    have h := (aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hk).2.2.1
    linarith
  have hs_nn : ∀ k ∈ U', (0 : ℝ) ≤ S3_actual T0 T U' a_s k := fun k hk => by
    have hq := qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).2
    have h1 := C.hS3_nn (qOf T0 k_split k) hq
    have h2 := (S3_actual_in_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hk).1
    linarith
  have hs_pos_no_p : ∀ k ∈ U', T - k ∉ U' → (0 : ℝ) < S3_actual T0 T U' a_s k := fun k hk hTk => by
    have hq := qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).2
    have hns := (no_partner_props_of_not_mem C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hT_lo hT_hi hk hTk).1
    have h1 := C.hS3_pos_no_partner (qOf T0 k_split k) hq hns
    have h2 := (S3_actual_in_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hk).1
    linarith
  have hs_sum_pos : ∀ k ∈ U', T - k ∈ U' →
      (0 : ℝ) < S3_actual T0 T U' a_s k + S3_actual T0 T U' a_s (T - k) := fun k hk hTk => by
    have hq := qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).2
    have hisP := (partner_props_of_mem C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hT_lo hT_hi hk hTk).2.1
    have h1 := C.hS3_pos_partner (qOf T0 k_split k) hq (qOf T0 k_split (T - k)) hisP
    have h2 := (S3_actual_in_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hk).1
    have h3 := (S3_actual_in_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hTk).1
    linarith
  have hd_eq : ∀ k ∈ U', d k = (a_s k / (T0 : ℝ)) * (S3_actual T0 T U' a_s k +
      if T - k ∈ U' then a_s (T - k) else 0) := fun k hk =>
    marginal_bin_eq C hT0_12 hB_hi hT_lo hk
  have hdet_pos : ∀ k ∈ U', T - k ∈ U' →
      0 < d k * d (T - k) - c k * c (T - k) := by
    intro k hk hTk
    have hkT : k ≤ T := by have := (U_good_props hk).2.1; omega
    have hTTk : T - (T - k) = k := Nat.sub_sub_self hkT
    rw [hd_eq k hk, hd_eq (T - k) hTk, ite_eq_left hTk, hTTk, ite_eq_left hk]
    dsimp only [c, cB0]
    rw [hTTk]
    have hfac :
        (a_s k / (T0 : ℝ) * (S3_actual T0 T U' a_s k + a_s (T - k))) *
          (a_s (T - k) / (T0 : ℝ) * (S3_actual T0 T U' a_s (T - k) + a_s k)) -
        (a_s k * a_s (T - k) / (T0 : ℝ)) * (a_s (T - k) * a_s k / (T0 : ℝ)) =
        (a_s k * a_s (T - k) / (T0 : ℝ) ^ 2) *
          (S3_actual T0 T U' a_s k * S3_actual T0 T U' a_s (T - k) +
           S3_actual T0 T U' a_s k * a_s k +
           a_s (T - k) * S3_actual T0 T U' a_s (T - k)) := by ring
    rw [hfac]
    have h1 := ha_pos k hk
    have h2 := ha_pos (T - k) hTk
    have h3 := hs_nn k hk
    have h4 := hs_nn (T - k) hTk
    have h5 := hs_sum_pos k hk hTk
    have hinner_pos : 0 < S3_actual T0 T U' a_s k * S3_actual T0 T U' a_s (T - k) +
        S3_actual T0 T U' a_s k * a_s k + a_s (T - k) * S3_actual T0 T U' a_s (T - k) := by
      have hprod_nn : 0 ≤ S3_actual T0 T U' a_s k * S3_actual T0 T U' a_s (T - k) := mul_nonneg h3 h4
      have hlin_pos : 0 < S3_actual T0 T U' a_s k * a_s k + a_s (T - k) * S3_actual T0 T U' a_s (T - k) := by
        by_cases hs1 : 0 < S3_actual T0 T U' a_s k
        · nlinarith
        · have hs2 : 0 < S3_actual T0 T U' a_s (T - k) := by linarith
          nlinarith
      linarith
    exact mul_pos (by positivity) hinner_pos
  refine ⟨?_, fun k hk hTk => (hdet_pos k hk hTk).ne', ?_⟩
  · intro k hk hTk
    rw [hd_eq k hk, ite_eq_right hTk, add_zero]
    have h1 := ha_pos k hk
    have h2 := hs_pos_no_p k hk hTk
    positivity
  · intro x ⟨k, hk⟩
    simp only [partialBlock2x2InvLinear, LinearMap.coe_mk, AddHom.coe_mk, btD, btO]
    by_cases hTk : T - k ∈ U'
    · have hTk' : T - k ∈ U_good T0 T A B k_split := hTk
      rw [dite_eq_left hTk, dite_eq_left hTk, ite_eq_left hTk', ite_eq_left hTk']
      have hkT : k ≤ T := by have := (U_good_props hk).2.1; omega
      have hTTk : T - (T - k) = k := Nat.sub_sub_self hkT
      have h1 := ha_pos k hk
      have h2 := ha_pos (T - k) hTk
      have h3 := hs_nn k hk
      have h4 := hs_nn (T - k) hTk
      have h5 := hs_sum_pos k hk hTk
      have hdet_ne := (hdet_pos k hk hTk).ne'
      rw [hd_eq k hk, hd_eq (T - k) hTk, ite_eq_left hTk, hTTk, ite_eq_left hk] at hdet_ne ⊢
      dsimp only [c, cB0, a_s, U'] at hdet_ne h1 h2 h3 h4 h5 ⊢
      rw [hTTk] at hdet_ne ⊢
      have halg : ∀ (t0 a1 a2 s1 s2 x1 x2 : ℝ),
          0 < t0 → 0 < a1 → 0 < a2 → 0 ≤ s1 → 0 ≤ s2 → 0 < s1 + s2 →
          (a2 / t0 * (s2 + a1) * x1 - a1 * a2 / t0 * x2) /
              (a1 / t0 * (s1 + a2) * (a2 / t0 * (s2 + a1)) -
                a1 * a2 / t0 * (a2 * a1 / t0)) =
            t0 / a1 * (1 / (s1 + a2 * (s2 / (s2 + a1)))) * x1 -
              t0 / a2 * (a2 / (s2 + a1) / (s1 + a2 * (s2 / (s2 + a1)))) * x2 := by
        intro t0 a1 a2 s1 s2 x1 x2 ht0 ha1 ha2 hs1 hs2 hsum
        have h1' : 0 < s2 + a1 := by linarith
        have h3_pos : 0 < s2 * s1 + s2 * a2 + a1 * s1 := by
          have hpp : 0 ≤ s2 * s1 := mul_nonneg hs2 hs1
          by_cases hp1 : 0 < s1
          · nlinarith
          · have hp2 : 0 < s2 := by linarith
            nlinarith
        have h2_eq : s1 + a2 * (s2 / (s2 + a1)) = (s2 * s1 + s2 * a2 + a1 * s1) / (s2 + a1) := by
          field_simp [h1'.ne']; ring
        have h2' : s1 + a2 * (s2 / (s2 + a1)) ≠ 0 := by
          rw [h2_eq]; exact (div_pos h3_pos h1').ne'
        have h4' : a1 / t0 * (s1 + a2) * (a2 / t0 * (s2 + a1)) -
            a1 * a2 / t0 * (a2 * a1 / t0) =
            (a1 * a2 / t0 ^ 2) * (s2 * s1 + s2 * a2 + a1 * s1) := by ring
        rw [h4']
        have h5' : a1 * a2 / t0 ^ 2 * (s2 * s1 + s2 * a2 + a1 * s1) ≠ 0 :=
          (mul_pos (by positivity) h3_pos).ne'
        field_simp [ht0.ne', ha1.ne', ha2.ne', h1'.ne', h2', h3_pos.ne', h5']
        ring
      exact halg (T0 : ℝ) _ _ _ _ _ _ hT0_pos h1 h2 h3 h4 h5
    · have hTk' : T - k ∉ U_good T0 T A B k_split := hTk
      rw [dite_eq_right hTk, dite_eq_right hTk, ite_eq_right hTk', sub_zero]
      rw [hd_eq k hk, ite_eq_right hTk, add_zero]
      have h1 := ha_pos k hk
      have h3 := hs_pos_no_p k hk hTk
      dsimp only [a_s, U'] at h1 h3 ⊢
      field_simp [hT0_pos.ne', h1.ne', h3.ne']

/-- Noncomputable `Finset.filter`-based alias of `S_bdy` avoiding `Finset.range 709` `whnf` expansion. -/
noncomputable def S_bdy_fast (T0 k_split : ℕ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun x => ∃ q < 709,
      A0 T0 k_split + q * hf T0 - 2000 ≤ x ∧ x < A0 T0 k_split + q * hf T0 + 2000)
    (fun _ => Classical.propDecidable _)
    (Finset.Ico (A0 T0 k_split - 2000) (A0 T0 k_split + 709 * hf T0 + 2000))

private lemma S_bdy_fast_eq_S_bdy (T0 k_split : ℕ) :
    S_bdy_fast T0 k_split = S_bdy T0 k_split := by
  ext x
  simp only [S_bdy_fast, S_bdy, Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion,
    Finset.mem_range]
  constructor
  · rintro ⟨_, q, hq, hlo, hhi⟩
    exact ⟨q, hq, hlo, hhi⟩
  · rintro ⟨q, hq, hlo, hhi⟩
    have hmul : q * hf T0 ≤ 709 * hf T0 := Nat.mul_le_mul_right (hf T0) (Nat.le_of_lt hq)
    have h1 : A0 T0 k_split - 2000 ≤ x :=
      le_trans (Nat.sub_le_sub_right (Nat.le_add_right _ _) 2000) hlo
    have h2 : x < A0 T0 k_split + 709 * hf T0 + 2000 :=
      lt_of_lt_of_le hhi (Nat.add_le_add_right (Nat.add_le_add_left hmul _) 2000)
    exact ⟨⟨h1, h2⟩, q, hq, hlo, hhi⟩

private lemma not_mem_S_bdy_of_not_mem_fast {T0 k_split x : ℕ}
    (hx : x ∉ S_bdy_fast T0 k_split) : x ∉ S_bdy T0 k_split := by
  rwa [← S_bdy_fast_eq_S_bdy]

private lemma S_bdy_fast_card_le (T0 k_split : ℕ) :
    (S_bdy_fast T0 k_split).card ≤ 3 * 10 ^ 6 := by
  rw [S_bdy_fast_eq_S_bdy]
  exact S_bdy_card_le T0 k_split

/-- Exceptional index set `E_bad k` of cardinality `≤ 10^7` around grid boundaries, `S_bad`, and
`{k, T - k}`. Outside `E_bad k`, `F_ker_raw k l ∈ [blo (qOf k) (qOf l), bhi (qOf k) (qOf l)]`. -/
noncomputable def E_bad (T0 T A B k_split k : ℕ) : Finset ℕ :=
  S_bdy_fast T0 k_split ∪
  (S_bdy_fast T0 k_split).image (fun s => T - k - s) ∪
  (S_bdy_fast T0 k_split).image (fun s => k - s) ∪
  (S_bad T0 T A B k_split).image (fun s => T - k - s) ∪
  (S_bad T0 T A B k_split).image (fun s => k - s) ∪
  {k, T - k}

private lemma mem_E_bad_of_bdy {T0 T A B k_split k x : ℕ} (hx : x ∈ S_bdy_fast T0 k_split) :
    x ∈ E_bad T0 T A B k_split k := by
  unfold E_bad
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
    (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))))))))

private lemma mem_E_bad_of_bdy_sub {T0 T A B k_split k s : ℕ} (hs : s ∈ S_bdy_fast T0 k_split) :
    T - k - s ∈ E_bad T0 T A B k_split k := by
  unfold E_bad
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
    (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨s, hs, rfl⟩))))))))))

private lemma mem_E_bad_of_bdy_diff {T0 T A B k_split k s : ℕ} (hs : s ∈ S_bdy_fast T0 k_split) :
    k - s ∈ E_bad T0 T A B k_split k := by
  unfold E_bad
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
    (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨s, hs, rfl⟩))))))))

private lemma mem_E_bad_of_bad_sub {T0 T A B k_split k s : ℕ} (hs : s ∈ S_bad T0 T A B k_split) :
    T - k - s ∈ E_bad T0 T A B k_split k := by
  unfold E_bad
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
    (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨s, hs, rfl⟩))))))

private lemma mem_E_bad_of_bad_diff {T0 T A B k_split k s : ℕ} (hs : s ∈ S_bad T0 T A B k_split) :
    k - s ∈ E_bad T0 T A B k_split k := by
  unfold E_bad
  exact Finset.mem_union.mpr (Or.inl
    (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨s, hs, rfl⟩))))

private lemma mem_E_bad_self (T0 T A B k_split k : ℕ) :
    k ∈ E_bad T0 T A B k_split k := by
  unfold E_bad
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self k {T - k}))

private lemma mem_E_bad_partner (T0 T A B k_split k : ℕ) :
    T - k ∈ E_bad T0 T A B k_split k := by
  unfold E_bad
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self (T - k))))

lemma E_bad_card_le {T0 T A B k_split k : ℕ}
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2) :
    (E_bad T0 T A B k_split k).card ≤ 10 ^ 7 := by
  have hbdy := S_bdy_fast_card_le T0 k_split
  have hbad := S_bad_card_le (T := T) (k_split := k_split) hA_lo hB_hi
  unfold E_bad
  have h1 := Finset.card_union_le
    (S_bdy_fast T0 k_split ∪ (S_bdy_fast T0 k_split).image (fun s => T - k - s) ∪
      (S_bdy_fast T0 k_split).image (fun s => k - s) ∪
      (S_bad T0 T A B k_split).image (fun s => T - k - s) ∪
      (S_bad T0 T A B k_split).image (fun s => k - s)) {k, T - k}
  have h2 := Finset.card_union_le
    (S_bdy_fast T0 k_split ∪ (S_bdy_fast T0 k_split).image (fun s => T - k - s) ∪
      (S_bdy_fast T0 k_split).image (fun s => k - s) ∪
      (S_bad T0 T A B k_split).image (fun s => T - k - s))
    ((S_bad T0 T A B k_split).image (fun s => k - s))
  have h3 := Finset.card_union_le
    (S_bdy_fast T0 k_split ∪ (S_bdy_fast T0 k_split).image (fun s => T - k - s) ∪
      (S_bdy_fast T0 k_split).image (fun s => k - s))
    ((S_bad T0 T A B k_split).image (fun s => T - k - s))
  have h4 := Finset.card_union_le
    (S_bdy_fast T0 k_split ∪ (S_bdy_fast T0 k_split).image (fun s => T - k - s))
    ((S_bdy_fast T0 k_split).image (fun s => k - s))
  have h5 := Finset.card_union_le
    (S_bdy_fast T0 k_split) ((S_bdy_fast T0 k_split).image (fun s => T - k - s))
  have hi1 : ((S_bdy_fast T0 k_split).image (fun s => T - k - s)).card ≤ (S_bdy_fast T0 k_split).card :=
    Finset.card_image_le
  have hi2 : ((S_bdy_fast T0 k_split).image (fun s => k - s)).card ≤ (S_bdy_fast T0 k_split).card :=
    Finset.card_image_le
  have hi3 : ((S_bad T0 T A B k_split).image (fun s => T - k - s)).card ≤
      (S_bad T0 T A B k_split).card := Finset.card_image_le
  have hi4 : ((S_bad T0 T A B k_split).image (fun s => k - s)).card ≤
      (S_bad T0 T A B k_split).card := Finset.card_image_le
  have hpair : ({k, T - k} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

/-- Raw preconditioned Fredholm kernel `F_ker_raw k l`. -/
noncomputable def F_ker_raw (C : CellRealBounds) (T0 T A B k_split k l : ℕ) : ℝ :=
  let U' := U_good T0 T A B k_split
  let a_s := aShell C T0 T A B k_split
  btD C T0 T A B k_split k * (H2_actual T0 T U' a_s k l + H34_actual T0 T U' a_s k l) -
    if T - k ∈ U' then
      btO C T0 T A B k_split k * (H2_actual T0 T U' a_s (T - k) l + H34_actual T0 T U' a_s (T - k) l)
    else 0

private lemma H2_actual_direct_bounds (C : CellRealBounds) {T0 T A B k_split k l : ℕ}
    (hT0_12 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hkU : k ∈ U_good T0 T A B k_split) (hlU : l ∈ U_good T0 T A B k_split)
    (hl_nb : l ∉ S_bdy T0 k_split)
    (hTkl_nb : k + l ≤ T → T - k - l ∉ S_bdy T0 k_split)
    (hTkl_notbad : k + l ≤ T → T - k - l ∉ S_bad T0 T A B k_split) :
    let qk := qOf T0 k_split k
    let ql := qOf T0 k_split l
    let U' := U_good T0 T A B k_split
    let a_s := aShell C T0 T A B k_split
    (H2_actual T0 T U' a_s k l = 0 ∨ ∃ qz : ℕ, qz < 708 ∧
      ((3 * (C.tL_num : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) ∧
       (qz : ℤ) ≤ (3 * (C.tR_num : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 ∧
       ((228 ≤ qk ∧ ql ≤ qk ∧ qz ≤ qk) ∨ (228 ≤ ql ∧ qk ≤ ql ∧ qz ≤ ql) ∨
        (228 ≤ qz ∧ qk ≤ qz ∧ ql ≤ qz)) ∧
       C.a_lo qz ≤ H2_actual T0 T U' a_s k l ∧ H2_actual T0 T U' a_s k l ≤ C.a_hi qz)) ∧
    (16 * 72 < 3 * (C.tL_num : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) →
     3 * (C.tR_num : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) < 16 * 780 →
     (∀ qz : ℕ, qz < 708 →
       (3 * (C.tL_num : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) →
       (qz : ℤ) ≤ (3 * (C.tR_num : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 →
       (228 ≤ qk ∧ ql < qk ∧ qz < qk) ∨ (228 ≤ ql ∧ qk < ql ∧ qz < ql) ∨
        (228 ≤ qz ∧ qk < qz ∧ ql < qz)) →
     ∃ qz : ℕ, qz < 708 ∧
       (3 * (C.tL_num : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1) - 16 * 72) / 16 ≤ (qz : ℤ) ∧
       (qz : ℤ) ≤ (3 * (C.tR_num : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ)) - 16 * 72) / 16 ∧
       C.a_lo qz ≤ H2_actual T0 T U' a_s k l) := by
  intro qk ql U' a_s
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hlI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hlU).1
  have hlt_of_q : ∀ x y : ℕ, A ≤ x → A ≤ y → qOf T0 k_split x < qOf T0 k_split y → x < y := by
    intro x y hx hy hqlt
    by_contra hge
    have hle : y ≤ x := Nat.le_of_not_lt hge
    have hqm := qOf_mono hT0_12 hA_lo hks_lo hks_hi hy hle
    exact absurd hqlt (Nat.not_lt.mpr hqm)
  constructor
  · unfold H2_actual
    split_ifs with hc
    · right
      rcases hc with ⟨hklT, hzU, hmax⟩
      have hzI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hzU).1
      set qz := qOf T0 k_split (T - k - l)
      have hqz_lt : qz < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hzI.2
      have htri := triple_qOf_bounds_of_not_bdy hT0_12 hA_lo hB_hi hks_lo hks_hi hT_lo hT_hi
        C.htR_hi C.ht_le hkI.1 hkI.2 hlI.1 hlI.2 hzI.1 hzI.2 hklT hl_nb (hTkl_nb hklT)
      have haz := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hzU
      have hqmax : (228 ≤ qk ∧ ql ≤ qk ∧ qz ≤ qk) ∨ (228 ≤ ql ∧ qk ≤ ql ∧ qz ≤ ql) ∨
          (228 ≤ qz ∧ qk ≤ qz ∧ ql ≤ qz) := by
        rcases hmax with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨(finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hkI.1).mp h1,
            qOf_mono hT0_12 hA_lo hks_lo hks_hi hlI.1 h2.le,
            qOf_mono hT0_12 hA_lo hks_lo hks_hi hzI.1 h3.le⟩
        · exact Or.inr (Or.inl ⟨(finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hlI.1).mp h1,
            qOf_mono hT0_12 hA_lo hks_lo hks_hi hkI.1 h2.le,
            qOf_mono hT0_12 hA_lo hks_lo hks_hi hzI.1 h3.le⟩)
        · exact Or.inr (Or.inr ⟨(finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hzI.1).mp h1,
            qOf_mono hT0_12 hA_lo hks_lo hks_hi hkI.1 h2.le,
            qOf_mono hT0_12 hA_lo hks_lo hks_hi hlI.1 h3.le⟩)
      exact ⟨qz, hqz_lt, htri.1, htri.2, hqmax, haz.1, haz.2.1⟩
    · exact Or.inl rfl
  · intro hin1 hin2 hstrict
    have ⟨hklT, hzIcc⟩ := triple_mem_Icc_of_in_qOf hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hT_lo hT_hi hkI.1 hkI.2 hlI.1 hlI.2 hin1 hin2
    have hzU : T - k - l ∈ U' := Finset.mem_sdiff.mpr ⟨hzIcc, hTkl_notbad hklT⟩
    have hzI := Finset.mem_Icc.mp hzIcc
    set qz := qOf T0 k_split (T - k - l)
    have hqz_lt : qz < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hzI.2
    have htri := triple_qOf_bounds_of_not_bdy hT0_12 hA_lo hB_hi hks_lo hks_hi hT_lo hT_hi
      C.htR_hi C.ht_le hkI.1 hkI.2 hlI.1 hlI.2 hzI.1 hzI.2 hklT hl_nb (hTkl_nb hklT)
    have hst := hstrict qz hqz_lt htri.1 htri.2
    have hmax : (finCut T0 ≤ k ∧ l < k ∧ T - k - l < k) ∨
        (finCut T0 ≤ l ∧ k < l ∧ T - k - l < l) ∨
        (finCut T0 ≤ T - k - l ∧ k < T - k - l ∧ l < T - k - l) := by
      rcases hst with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨(finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hkI.1).mpr h1,
          hlt_of_q l k hlI.1 hkI.1 h2, hlt_of_q _ k hzI.1 hkI.1 h3⟩
      · exact Or.inr (Or.inl ⟨(finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hlI.1).mpr h1,
          hlt_of_q k l hkI.1 hlI.1 h2, hlt_of_q _ l hzI.1 hlI.1 h3⟩)
      · exact Or.inr (Or.inr ⟨(finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hzI.1).mpr h1,
          hlt_of_q k _ hkI.1 hzI.1 h2, hlt_of_q l _ hlI.1 hzI.1 h3⟩)
    have hH2_eq : H2_actual T0 T U' a_s k l = a_s (T - k - l) := by
      unfold H2_actual; rw [ite_eq_left ⟨hklT, hzU, hmax⟩]
    rw [hH2_eq]
    exact ⟨qz, hqz_lt, htri.1, htri.2,
      (aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hzU).1⟩

private lemma H2_actual_partner_bounds (C : CellRealBounds) {T0 T A B k_split k l : ℕ}
    (hT0_12 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hkU : k ∈ U_good T0 T A B k_split) (hTkU : T - k ∈ U_good T0 T A B k_split)
    (hlU : l ∈ U_good T0 T A B k_split)
    (hl_nb : l ∉ S_bdy T0 k_split)
    (hkl_nb : l ≤ k → k - l ∉ S_bdy T0 k_split)
    (hkl_notbad : l ≤ k → k - l ∉ S_bad T0 T A B k_split) :
    let qk := qOf T0 k_split k
    let ql := qOf T0 k_split l
    let qp := qOf T0 k_split (T - k)
    let U' := U_good T0 T A B k_split
    let a_s := aShell C T0 T A B k_split
    (H2_actual T0 T U' a_s (T - k) l = 0 ∨ ∃ qz : ℕ, qz < 708 ∧
      ((qk : ℤ) - (ql : ℤ) - 73 ≤ (qz : ℤ) ∧ (qz : ℤ) ≤ (qk : ℤ) - (ql : ℤ) - 71 ∧
       ((228 ≤ qp ∧ ql ≤ qp ∧ qz ≤ qp) ∨ (228 ≤ ql ∧ qp ≤ ql ∧ qz ≤ ql) ∨
        (228 ≤ qz ∧ qp ≤ qz ∧ ql ≤ qz)) ∧
       C.a_lo qz ≤ H2_actual T0 T U' a_s (T - k) l ∧ H2_actual T0 T U' a_s (T - k) l ≤ C.a_hi qz)) ∧
    (strictPartnerIn C.tL_num C.tR_num qk →
     (72 : ℤ) ≤ (qk : ℤ) - (ql : ℤ) - 1 → (qk : ℤ) - (ql : ℤ) + 1 < 780 →
     (∀ qz : ℕ, qz < 708 → (qk : ℤ) - (ql : ℤ) - 73 ≤ (qz : ℤ) → (qz : ℤ) ≤ (qk : ℤ) - (ql : ℤ) - 71 →
       (228 ≤ qp ∧ ql < qp ∧ qz < qp) ∨ (228 ≤ ql ∧ qp < ql ∧ qz < ql) ∨
       (228 ≤ qz ∧ qp < qz ∧ ql < qz)) →
     ∃ qz : ℕ, qz < 708 ∧ (qk : ℤ) - (ql : ℤ) - 73 ≤ (qz : ℤ) ∧ (qz : ℤ) ≤ (qk : ℤ) - (ql : ℤ) - 71 ∧
       C.a_lo qz ≤ H2_actual T0 T U' a_s (T - k) l) := by
  intro qk ql qp U' a_s
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hTkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hTkU).1
  have hlI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hlU).1
  have hkT : k ≤ T := by have := le_trans (Nat.mul_le_mul_right T0 C.htL_lo) hT_lo; omega
  have hsub_eq : T - (T - k) - l = k - l := by omega
  have hlt_of_q : ∀ x y : ℕ, A ≤ x → A ≤ y → qOf T0 k_split x < qOf T0 k_split y → x < y := by
    intro x y hx hy hqlt
    by_contra hge
    have hle : y ≤ x := Nat.le_of_not_lt hge
    have hqm := qOf_mono hT0_12 hA_lo hks_lo hks_hi hy hle
    exact absurd hqlt (Nat.not_lt.mpr hqm)
  constructor
  · unfold H2_actual
    split_ifs with hc
    · right
      rcases hc with ⟨hklT, hzU, hmax⟩
      rw [hsub_eq] at hzU hmax ⊢
      have hlk : l ≤ k := by omega
      have hzI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hzU).1
      set qz := qOf T0 k_split (k - l)
      have hqz_lt : qz < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hzI.2
      have hdiff := diff_qOf_bounds_of_not_bdy hT0_12 hA_lo hB_hi hks_lo hks_hi
        hkI.1 hkI.2 hlI.1 hlI.2 hzI.1 hlk hl_nb (hkl_nb hlk)
      have haz := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hzU
      have hqmax : (228 ≤ qp ∧ ql ≤ qp ∧ qz ≤ qp) ∨ (228 ≤ ql ∧ qp ≤ ql ∧ qz ≤ ql) ∨
          (228 ≤ qz ∧ qp ≤ qz ∧ ql ≤ qz) := by
        rcases hmax with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨(finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hTkI.1).mp h1,
            qOf_mono hT0_12 hA_lo hks_lo hks_hi hlI.1 h2.le,
            qOf_mono hT0_12 hA_lo hks_lo hks_hi hzI.1 h3.le⟩
        · exact Or.inr (Or.inl ⟨(finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hlI.1).mp h1,
            qOf_mono hT0_12 hA_lo hks_lo hks_hi hTkI.1 h2.le,
            qOf_mono hT0_12 hA_lo hks_lo hks_hi hzI.1 h3.le⟩)
        · exact Or.inr (Or.inr ⟨(finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hzI.1).mp h1,
            qOf_mono hT0_12 hA_lo hks_lo hks_hi hTkI.1 h2.le,
            qOf_mono hT0_12 hA_lo hks_lo hks_hi hlI.1 h3.le⟩)
      exact ⟨qz, hqz_lt, hdiff.1, hdiff.2, hqmax, haz.1, haz.2.1⟩
    · exact Or.inl rfl
  · intro _ hlo hhi hstrict
    have ⟨hlk, hzIcc⟩ := diff_mem_Icc_of_in_qOf hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hkI.1 hkI.2 hlI.1 hlI.2 hl_nb hlo hhi
    have hzU : k - l ∈ U' := Finset.mem_sdiff.mpr ⟨hzIcc, hkl_notbad hlk⟩
    have hzI := Finset.mem_Icc.mp hzIcc
    set qz := qOf T0 k_split (k - l)
    have hqz_lt : qz < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hzI.2
    have hdiff := diff_qOf_bounds_of_not_bdy hT0_12 hA_lo hB_hi hks_lo hks_hi
      hkI.1 hkI.2 hlI.1 hlI.2 hzI.1 hlk hl_nb (hkl_nb hlk)
    have hst := hstrict qz hqz_lt hdiff.1 hdiff.2
    have hmax : (finCut T0 ≤ T - k ∧ l < T - k ∧ k - l < T - k) ∨
        (finCut T0 ≤ l ∧ T - k < l ∧ k - l < l) ∨
        (finCut T0 ≤ k - l ∧ T - k < k - l ∧ l < k - l) := by
      rcases hst with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨(finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hTkI.1).mpr h1,
          hlt_of_q l (T - k) hlI.1 hTkI.1 h2, hlt_of_q _ (T - k) hzI.1 hTkI.1 h3⟩
      · exact Or.inr (Or.inl ⟨(finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hlI.1).mpr h1,
          hlt_of_q (T - k) l hTkI.1 hlI.1 h2, hlt_of_q _ l hzI.1 hlI.1 h3⟩)
      · exact Or.inr (Or.inr ⟨(finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hzI.1).mpr h1,
          hlt_of_q (T - k) _ hTkI.1 hzI.1 h2, hlt_of_q l _ hlI.1 hzI.1 h3⟩)
    have hH2_eq : H2_actual T0 T U' a_s (T - k) l = a_s (k - l) := by
      unfold H2_actual; rw [hsub_eq, ite_eq_left ⟨by omega, hzU, hmax⟩]
    rw [hH2_eq]
    exact ⟨qz, hqz_lt, hdiff.1, hdiff.2,
      (aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hzU).1⟩

/-- Outside `E_bad k`, `F_ker_raw k l` lies in `[C.blo (qOf k) (qOf l), C.bhi (qOf k) (qOf l)]`. -/
theorem F_ker_raw_bounds (C : CellRealBounds) {T0 T A B k_split k l : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hkU : k ∈ U_good T0 T A B k_split) (hlU : l ∈ U_good T0 T A B k_split)
    (hl_good : l ∉ E_bad T0 T A B k_split k) :
    let qk := qOf T0 k_split k
    let ql := qOf T0 k_split l
    C.blo qk ql ≤ F_ker_raw C T0 T A B k_split k l ∧
      F_ker_raw C T0 T A B k_split k l ≤ C.bhi qk ql := by
  intro qk ql
  set U' := U_good T0 T A B k_split
  set a_s := aShell C T0 T A B k_split
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hlI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hlU).1
  have hqk : qk < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hkI.2
  have hql : ql < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hlI.2
  -- Extract individual non-membership facts from `l ∉ E_bad k`.
  have hl_nb : l ∉ S_bdy T0 k_split :=
    not_mem_S_bdy_of_not_mem_fast fun hs => hl_good (mem_E_bad_of_bdy hs)
  have hTkl_nb : k + l ≤ T → T - k - l ∉ S_bdy T0 k_split := fun hle =>
    not_mem_S_bdy_of_not_mem_fast fun hs => hl_good (by
      have h1 := mem_E_bad_of_bdy_sub (T := T) (A := A) (B := B) (k := k) hs
      rwa [show T - k - (T - k - l) = l by omega] at h1)
  have hkl_nb : l ≤ k → k - l ∉ S_bdy T0 k_split := fun hle =>
    not_mem_S_bdy_of_not_mem_fast fun hs => hl_good (by
      have h1 := mem_E_bad_of_bdy_diff (T := T) (A := A) (B := B) (k := k) hs
      rwa [show k - (k - l) = l by omega] at h1)
  have hTkl_notbad : k + l ≤ T → T - k - l ∉ S_bad T0 T A B k_split := fun hle hs => hl_good (by
    have h1 := mem_E_bad_of_bad_sub (k := k) hs
    rwa [show T - k - (T - k - l) = l by omega] at h1)
  have hkl_notbad : l ≤ k → k - l ∉ S_bad T0 T A B k_split := fun hle hs => hl_good (by
    have h1 := mem_E_bad_of_bad_diff (k := k) hs
    rwa [show k - (k - l) = l by omega] at h1)
  have hbt := bt_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU
  have hH34 := H34_actual_in_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU hlU
  have ⟨hH2_upper, hH2_lower⟩ := H2_actual_direct_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi
    hks_lo hks_hi hT_lo hT_hi hkU hlU hl_nb hTkl_nb hTkl_notbad
  dsimp only [F_ker_raw]
  by_cases hhasP : hasPartnerCond C.tL_num C.tR_num qk
  · by_cases hTkU : T - k ∈ U'
    · rw [ite_eq_left hTkU]
      have ⟨_, hisP, _, _⟩ := partner_props_of_mem C hT0_12 hA_lo hA_hi hB_lo hB_hi
        hks_lo hks_hi hT_lo hT_hi hkU hTkU
      have hH34p := H34_actual_in_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hTkU hlU
      have ⟨hH2p_up, hH2p_lo⟩ := H2_actual_partner_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi
        hks_lo hks_hi hT_lo hT_hi hkU hTkU hlU hl_nb hkl_nb hkl_notbad
      exact C.hker_with_partner qk hqk ql hql hhasP _ _ _ _ _ _
        hbt.1 hbt.2.1 hbt.2.2.1 hbt.2.2.2 hH2_upper hH2_lower hH34.1 hH34.2
        (Or.inr ⟨qOf T0 k_split (T - k), hisP, hH34p.1, hH34p.2, hH2p_up, hH2p_lo⟩)
    · rw [ite_eq_right hTkU, sub_zero]
      have ⟨hns, _⟩ := no_partner_props_of_not_mem C hT0_12 hA_lo hA_hi hB_lo hB_hi
        hks_lo hks_hi hT_lo hT_hi hkU hTkU
      have hres := C.hker_with_partner qk hqk ql hql hhasP
        (btD C T0 T A B k_split k) (btO C T0 T A B k_split k)
        (H2_actual T0 T U' a_s k l) (H34_actual T0 T U' a_s k l) 0 0
        hbt.1 hbt.2.1 hbt.2.2.1 hbt.2.2.2 hH2_upper hH2_lower hH34.1 hH34.2
        (Or.inl ⟨hns, rfl, rfl⟩)
      simpa using hres
  · have hnotTk : T - k ∉ U' := fun hTkU =>
      hhasP (partner_props_of_mem C hT0_12 hA_lo hA_hi hB_lo hB_hi
        hks_lo hks_hi hT_lo hT_hi hkU hTkU).1
    rw [ite_eq_right hnotTk, sub_zero]
    exact C.hker_no_partner qk hqk ql hql hhasP _ _ _
      hbt.1 hbt.2.1 hH2_upper hH2_lower hH34.1 hH34.2



/-! ### Section 4: Residual Decomposition, Hermite-Hadamard Bin Averages, and RHS Bound -/

/-- Clean residual `R*(clampB q (k/T0)) - T0 * marginal k`. -/
noncomputable def resClean (C : CellRealBounds) (T0 T A B k_split k : ℕ) : ℝ :=
  let U' := U_good T0 T A B k_split
  let a_s := aShell C T0 T A B k_split
  let q := qOf T0 k_split k
  RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ))) -
    a_s k * (S3_actual T0 T U' a_s k + if T - k ∈ U' then a_s (T - k) else 0)

/-- True residual error `T0 * R' k - R*(clampB q (k/T0))`. -/
noncomputable def errTrue (T0 k_split : ℕ) (R' : ℕ → ℝ) (k : ℕ) : ℝ :=
  let q := qOf T0 k_split k
  (T0 : ℝ) * R' k - RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))

lemma resClean_add_errTrue (C : CellRealBounds) {T0 T A B k_split k : ℕ}
    (R' : ℕ → ℝ)
    (hT0 : 10 ^ 12 ≤ T0) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T)
    (hkU : k ∈ U_good T0 T A B k_split) :
    R' k - marginal (binTuples T0 T A B k_split) (binWeight C T0 T A B k_split) k =
      (1 / (T0 : ℝ)) * (resClean C T0 T A B k_split k + errTrue T0 k_split R' k) := by
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [marginal_bin_eq C hT0 hB_hi hT_lo hkU]
  unfold resClean errTrue
  field_simp [hT0_pos.ne']
  ring

lemma RstarQ_lipschitz_and_abs {q : ℕ} {x y : ℝ}
    (hx1 : (1 / 20 : ℝ) ≤ x) (hx2 : x ≤ (4 / 5 : ℝ))
    (hy1 : (1 / 20 : ℝ) ≤ y) (hy2 : y ≤ (4 / 5 : ℝ))
    (hbd1 : q < 348 → x ≤ (2 / 5 : ℝ) ∧ y ≤ (2 / 5 : ℝ)) :
    |RstarQ q x| ≤ 25 ∧ |RstarQ q x - RstarQ q y| ≤ 500 * |x - y| := by
  unfold RstarQ
  split_ifs with hq
  · obtain ⟨hx4, hy4⟩ := hbd1 hq
    unfold Rstar1
    have hx_pos : (0 : ℝ) < x := by linarith
    have hy_pos : (0 : ℝ) < y := by linarith
    have h1x_pos : (0 : ℝ) < 1 - x := by linarith
    have h1y_pos : (0 : ℝ) < 1 - y := by linarith
    constructor
    · have h1 : 1 / x ≤ 20 := by rw [div_le_iff₀ hx_pos]; linarith
      have h2 : 0 ≤ 1 / x := by positivity
      have h3 : 1 / (1 - x) ≤ 2 := by rw [div_le_iff₀ h1x_pos]; linarith
      have h4 : 0 ≤ 1 / (1 - x) := by positivity
      rw [abs_le]; constructor <;> linarith
    · have hdiff : (1 / x - 1 / (1 - x)) - (1 / y - 1 / (1 - y)) =
          (y - x) * (1 / (x * y) + 1 / ((1 - x) * (1 - y))) := by
        field_simp [hx_pos.ne', hy_pos.ne', h1x_pos.ne', h1y_pos.ne']; ring
      rw [hdiff, abs_mul, abs_sub_comm]
      have hf_nn : 0 ≤ 1 / (x * y) + 1 / ((1 - x) * (1 - y)) := by positivity
      rw [abs_of_nonneg hf_nn]
      have hxy : 1 / (x * y) ≤ 400 := by
        rw [div_le_iff₀ (mul_pos hx_pos hy_pos)]; nlinarith
      have h1xy : 1 / ((1 - x) * (1 - y)) ≤ 100 := by
        rw [div_le_iff₀ (mul_pos h1x_pos h1y_pos)]; nlinarith
      have hfac : 1 / (x * y) + 1 / ((1 - x) * (1 - y)) ≤ 500 := by linarith
      nlinarith [abs_nonneg (x - y)]
  · unfold Rstar3
    have hx_pos : (0 : ℝ) < x := by linarith
    have hy_pos : (0 : ℝ) < y := by linarith
    constructor
    · have h1 : (9875 / 10000 : ℝ) / x ≤ 25 := by rw [div_le_iff₀ hx_pos]; linarith
      have h2 : 0 ≤ (9875 / 10000 : ℝ) / x := by positivity
      rw [abs_of_nonneg h2]; exact h1
    · have hdiff : (9875 / 10000 : ℝ) / x - (9875 / 10000 : ℝ) / y =
          (y - x) * ((9875 / 10000 : ℝ) / (x * y)) := by
        field_simp [hx_pos.ne', hy_pos.ne']
      rw [hdiff, abs_mul, abs_sub_comm]
      have hf_nn : 0 ≤ (9875 / 10000 : ℝ) / (x * y) := by positivity
      rw [abs_of_nonneg hf_nn]
      have hxy : (9875 / 10000 : ℝ) / (x * y) ≤ 500 := by
        rw [div_le_iff₀ (mul_pos hx_pos hy_pos)]; nlinarith
      nlinarith [abs_nonneg (x - y)]

private lemma errTrue_band1_lip_aux {b blo T0R : ℝ}
    (hT0_pos : 0 < T0R) (hT0_24 : (10 ^ 24 : ℝ) ≤ T0R)
    (hb_lo : 1 / 20 ≤ b) (hb_le36 : b ≤ 3501 / 10000)
    (hblo_lo : 6 / 100 ≤ blo) (hblo_hi : blo ≤ 35 / 100)
    (hblo_sub : blo - 2000 / T0R ≤ b) (hblo_add : b ≤ blo + 1 / 1200 + 2000 / T0R) :
    ((55 / 1000 : ℝ) * b / (1 - b) + 6 / 1000) / b -
      ((55 / 1000 : ℝ) * blo / (1 - blo) + 6 / 1000) / blo ≤ 9 / 100000 := by
  have hb_pos : (0 : ℝ) < b := by linarith
  have h1b : (0 : ℝ) < 1 - b := by linarith
  have h1blo : (0 : ℝ) < 1 - blo := by linarith
  have hblo_pos : (0 : ℝ) < blo := by linarith
  have hrewrite :
      ((55 / 1000 : ℝ) * b / (1 - b) + 6 / 1000) / b -
      ((55 / 1000 : ℝ) * blo / (1 - blo) + 6 / 1000) / blo =
      (b - blo) * ((55 / 1000 : ℝ) / ((1 - b) * (1 - blo)) - (6 / 1000 : ℝ) / (b * blo)) := by
    field_simp [hb_pos.ne', hblo_pos.ne', h1b.ne', h1blo.ne']; ring
  rw [hrewrite]
  by_cases hle : b ≤ blo
  · have hdiff_le : blo - b ≤ 2000 / T0R := by linarith
    have ht1 : 0 ≤ (55 / 1000 : ℝ) / ((1 - b) * (1 - blo)) := by positivity
    have ht2 : (6 / 1000 : ℝ) / (b * blo) ≤ 3 := by
      rw [div_le_iff₀ (mul_pos hb_pos hblo_pos)]
      have hprod : (1 / 20 : ℝ) * (6 / 100 : ℝ) ≤ b * blo :=
        mul_le_mul hb_lo hblo_lo (by norm_num) hb_pos.le
      linarith only [hprod]
    have htiny : 3 * (2000 / T0R) ≤ 9 / 100000 := by
      have : (6000 : ℝ) / T0R ≤ 9 / 100000 := by rw [div_le_iff₀ hT0_pos]; linarith
      linarith [show (3 : ℝ) * (2000 / T0R) = 6000 / T0R by ring]
    have hrew : (b - blo) * ((55 / 1000 : ℝ) / ((1 - b) * (1 - blo)) - (6 / 1000 : ℝ) / (b * blo)) =
        (blo - b) * ((6 / 1000 : ℝ) / (b * blo) - (55 / 1000 : ℝ) / ((1 - b) * (1 - blo))) := by ring
    rw [hrew]
    have hfac : (6 / 1000 : ℝ) / (b * blo) - (55 / 1000 : ℝ) / ((1 - b) * (1 - blo)) ≤ 3 := by
      linarith only [ht1, ht2]
    have hmul := mul_le_mul_of_nonneg_left hfac (by linarith only [hle] : 0 ≤ blo - b)
    have hmul2 := mul_le_mul_of_nonneg_left hdiff_le (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [hmul, hmul2, htiny]
  · push Not at hle
    have hdb_le : b - blo ≤ 84 / 100000 := by
      have htiny : (2000 : ℝ) / T0R ≤ 6 / 1000000 := by rw [div_le_iff₀ hT0_pos]; linarith
      linarith
    have hblo_le_b : blo ≤ b := hle.le
    by_cases hb30 : b ≤ 3 / 10
    · have h1 : (55 / 1000 : ℝ) / ((1 - b) * (1 - blo)) ≤ 113 / 1000 := by
        rw [div_le_iff₀ (mul_pos h1b h1blo)]
        have hprod : (7 / 10 : ℝ) * (7 / 10 : ℝ) ≤ (1 - b) * (1 - blo) :=
          mul_le_mul (by linarith only [hb30]) (by linarith only [hb30, hblo_le_b]) (by norm_num) (by linarith only [h1b])
        linarith only [hprod]
      have h2 : (66 / 1000 : ℝ) ≤ (6 / 1000 : ℝ) / (b * blo) := by
        rw [le_div_iff₀ (mul_pos hb_pos hblo_pos)]
        have hprod : b * blo ≤ (3 / 10 : ℝ) * (3 / 10 : ℝ) :=
          mul_le_mul hb30 (by linarith only [hb30, hblo_le_b]) hblo_pos.le (by norm_num)
        linarith only [hprod]
      have hfac : (55 / 1000 : ℝ) / ((1 - b) * (1 - blo)) - (6 / 1000 : ℝ) / (b * blo) ≤ 47 / 1000 := by
        linarith only [h1, h2]
      have hmul := mul_le_mul_of_nonneg_left hfac (by linarith only [hle] : 0 ≤ b - blo)
      linarith only [hmul, hdb_le]
    · have h1 : (55 / 1000 : ℝ) / ((1 - b) * (1 - blo)) ≤ 131 / 1000 := by
        rw [div_le_iff₀ (mul_pos h1b h1blo)]
        have hprod : (6499 / 10000 : ℝ) * (6499 / 10000 : ℝ) ≤ (1 - b) * (1 - blo) :=
          mul_le_mul (by linarith only [hb_le36]) (by linarith only [hb_le36, hblo_le_b]) (by norm_num) (by linarith only [h1b])
        linarith only [hprod]
      have h2 : (48 / 1000 : ℝ) ≤ (6 / 1000 : ℝ) / (b * blo) := by
        rw [le_div_iff₀ (mul_pos hb_pos hblo_pos)]
        have hprod : b * blo ≤ (3501 / 10000 : ℝ) * (3501 / 10000 : ℝ) :=
          mul_le_mul hb_le36 (by linarith only [hb_le36, hblo_le_b]) hblo_pos.le (by norm_num)
        linarith only [hprod]
      have hfac : (55 / 1000 : ℝ) / ((1 - b) * (1 - blo)) - (6 / 1000 : ℝ) / (b * blo) ≤ 83 / 1000 := by
        linarith only [h1, h2]
      have hmul := mul_le_mul_of_nonneg_left hfac (by linarith only [hle] : 0 ≤ b - blo)
      linarith only [hmul, hdb_le]

private lemma errTrue_band2_lip_aux {T0R b blo : ℝ}
    (hT0_pos : 0 < T0R) (hT0_24 : (10 ^ 24 : ℝ) ≤ T0R)
    (hb_lo : (1 / 20 : ℝ) ≤ b) (hblo_lo : (6 / 100 : ℝ) ≤ blo)
    (hcoord_lo : blo - 2000 / T0R ≤ b) :
    (21 / 1000 : ℝ) / b - (21 / 1000 : ℝ) / blo ≤ 1 / 100000 := by
  have hb_pos : (0 : ℝ) < b := by linarith
  have hblo_pos : (0 : ℝ) < blo := by linarith
  have hrew : (21 / 1000 : ℝ) / b - (21 / 1000 : ℝ) / blo =
      (21 / 1000 : ℝ) * (blo - b) / (b * blo) := by
    field_simp [hb_pos.ne', hblo_pos.ne']
  rw [hrew]
  have hdiff_le : blo - b ≤ 2000 / T0R := by linarith
  have hnum : (21 / 1000 : ℝ) * (blo - b) ≤ 42 / T0R := by
    have h1 := mul_le_mul_of_nonneg_left hdiff_le (by norm_num : (0 : ℝ) ≤ 21 / 1000)
    linarith [show (21 / 1000 : ℝ) * (2000 / T0R) = 42 / T0R by ring]
  have hden : (1 / 400 : ℝ) ≤ b * blo := by nlinarith
  calc (21 / 1000 : ℝ) * (blo - b) / (b * blo)
      ≤ (42 / T0R) / (b * blo) := div_le_div_of_nonneg_right hnum (mul_pos hb_pos hblo_pos).le
    _ ≤ (42 / T0R) / (1 / 400 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ ≤ 1 / 100000 := by
        have : (42 / T0R) / (1 / 400 : ℝ) = 16800 / T0R := by ring
        rw [this, div_le_iff₀ hT0_pos]; linarith

lemma errTrue_abs_le {T0 T A B k_split k : ℕ} {R R' : ℕ → ℝ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000)
    (hpeel_shift : 0 ≤ R k - R' k ∧ (k : ℝ) * (R k - R' k) ≤ 250 / (T0 : ℝ))
    (hkU : k ∈ U_good T0 T A B k_split) :
    let q := qOf T0 k_split k
    |(T0 : ℝ) * R k - RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))| +
      |(T0 : ℝ) * (R k - R' k)| ≤ ErrFQ q := by
  intro q
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT0_24 : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hkP := U_good_props hkU
  have hq : q < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hkP.2.1
  set b : ℝ := (k : ℝ) / (T0 : ℝ)
  set blo : ℝ := losF q
  set bhi : ℝ := blo + 1 / 1200
  set bcl : ℝ := clampB q b
  have hb_coord := qOf_coord_bounds hT0_12 hA_lo hB_hi hks_lo hks_hi hkP.1 hkP.2.1
  have hblo_le_bhi : blo ≤ bhi := by dsimp only [bhi]; linarith
  have hbcl_ge : blo ≤ bcl := le_max_left _ _
  have hbcl_le : bcl ≤ bhi := max_le hblo_le_bhi (min_le_left _ _)
  have hb_close : |b - bcl| ≤ 2000 / (T0 : ℝ) := by
    have h1 : blo - 2000 / (T0 : ℝ) ≤ b := by
      dsimp only [b, blo, losF, q]; exact hb_coord.1
    have h2 : b ≤ bhi + 2000 / (T0 : ℝ) := by
      dsimp only [b, bhi, blo, losF, q]
      have := hb_coord.2
      linarith
    rw [abs_le]; dsimp only [bcl, clampB]
    have hnn : (0 : ℝ) ≤ 2000 / (T0 : ℝ) := by positivity
    constructor
    · by_cases hm : b ≤ bhi
      · rw [min_eq_right hm]
        by_cases hM : blo ≤ b
        · rw [max_eq_right hM]; linarith
        · rw [max_eq_left (le_of_not_ge hM)]; linarith
      · rw [min_eq_left (le_of_not_ge hm), max_eq_right hblo_le_bhi]; linarith
    · by_cases hm : b ≤ bhi
      · rw [min_eq_right hm]
        have := le_max_right blo b; linarith
      · rw [min_eq_left (le_of_not_ge hm), max_eq_right hblo_le_bhi]; linarith
  have hqR_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hqR_le : (q : ℝ) ≤ 707 := by exact_mod_cast (by omega : q ≤ 707)
  have hblo_lo : (6 / 100 : ℝ) ≤ blo := by dsimp only [blo, losF]; linarith
  have hbhi_hi : bhi ≤ (66 / 100 : ℝ) := by dsimp only [bhi, blo, losF]; linarith
  have hb_lo : (1 / 20 : ℝ) ≤ b := by
    have : blo - 2000 / (T0 : ℝ) ≤ b := by dsimp only [b, blo, losF, q]; exact hb_coord.1
    have htiny : (2000 : ℝ) / (T0 : ℝ) ≤ 1 / 100 := by rw [div_le_iff₀ hT0_pos]; linarith
    linarith
  have hb_hi : b ≤ (4 / 5 : ℝ) := by
    have : b ≤ bhi + 2000 / (T0 : ℝ) := by
      dsimp only [b, bhi, blo, losF, q]; have := hb_coord.2; linarith
    have htiny : (2000 : ℝ) / (T0 : ℝ) ≤ 1 / 100 := by rw [div_le_iff₀ hT0_pos]; linarith
    linarith
  have hb_pos : (0 : ℝ) < b := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : (1 / 20 : ℝ) * (T0 : ℝ) ≤ (k : ℝ) := (le_div_iff₀ hT0_pos).mp hb_lo
    linarith
  -- Peel shift bound `|T0 * (R k - R' k)| ≤ 5000 / T0`.
  have hshift_le : |(T0 : ℝ) * (R k - R' k)| ≤ 5000 / (T0 : ℝ) := by
    rw [abs_of_nonneg (mul_nonneg hT0_pos.le hpeel_shift.1)]
    have h1 : (T0 : ℝ) * (R k - R' k) ≤ 250 / (k : ℝ) := by
      have := div_le_div_of_nonneg_right hpeel_shift.2 hk_pos.le
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hdiv : (k : ℝ) * (R k - R' k) / (k : ℝ) = R k - R' k := mul_div_cancel_left₀ _ hk_ne
      rw [hdiv] at this
      have := mul_le_mul_of_nonneg_left this hT0_pos.le
      calc (T0 : ℝ) * (R k - R' k) ≤ (T0 : ℝ) * (250 / (T0 : ℝ) / (k : ℝ)) := this
        _ = 250 / (k : ℝ) := by field_simp [hT0_pos.ne', hk_ne]
    have h2 : 250 / (k : ℝ) ≤ 5000 / (T0 : ℝ) := by
      have hk_ge : (1 / 20 : ℝ) * (T0 : ℝ) ≤ (k : ℝ) := (le_div_iff₀ hT0_pos).mp hb_lo
      rw [div_le_div_iff₀ hk_pos hT0_pos]; linarith
    exact le_trans h1 h2
  -- Band 1 vs Band 2.
  by_cases hq348 : q < 348
  · have hk_lt_ks : k < k_split := (qOf_lt_348_iff hT0_12 hA_lo hks_lo hks_hi hkP.1).mp hq348
    have hk_b1 : k ∈ Finset.Icc A (k_split - 1) := by
      rw [Finset.mem_Icc]; omega
    have hq_le347 : (q : ℝ) ≤ 347 := by exact_mod_cast (by omega : q ≤ 347)
    have hbhi_le35 : bhi ≤ 35 / 100 := by dsimp only [bhi, blo, losF]; linarith
    have hb_le36 : b ≤ 3501 / 10000 := by
      have hnat : 10000 * k ≤ 3501 * T0 := by omega
      have hR : 10000 * (k : ℝ) ≤ 3501 * (T0 : ℝ) := by exact_mod_cast hnat
      rw [div_le_iff₀ hT0_pos]; linarith
    have hlip := (RstarQ_lipschitz_and_abs (q := q) (x := b) (y := bcl) hb_lo hb_hi
      (by linarith) (by linarith) (fun _ => ⟨by linarith, by linarith⟩)).2
    have hcl_diff : |RstarQ q b - RstarQ q bcl| ≤ 10 ^ 6 / (T0 : ℝ) := by
      have h1 := le_trans hlip (mul_le_mul_of_nonneg_left hb_close (by norm_num))
      linarith [show (500 : ℝ) * (2000 / (T0 : ℝ)) = 10 ^ 6 / (T0 : ℝ) by ring]
    have hb1_raw := hR_band1 k hk_b1
    have hRstar1_eq : RstarQ q b = (1 - b / (1 - b)) / b := by
      unfold RstarQ; rw [ite_eq_left hq348, Rstar1_eq_band1 b hb_pos.ne']
    have hT0R_eq : (T0 : ℝ) * R k = ((k : ℝ) * R k) / b := by
      dsimp only [b]; field_simp [hT0_pos.ne', hk_pos.ne']
    have hmain : |(T0 : ℝ) * R k - RstarQ q b| ≤
        ((55 / 1000 : ℝ) * b / (1 - b) + 6 / 1000) / b := by
      rw [hT0R_eq, hRstar1_eq, ← sub_div, abs_div, abs_of_pos hb_pos]
      have hrhs : (55 / 1000 : ℝ) * (b / (1 - b)) + 6 / 1000 =
          (55 / 1000 : ℝ) * b / (1 - b) + 6 / 1000 := by ring
      rw [← hrhs]
      exact div_le_div_of_nonneg_right hb1_raw hb_pos.le
    have hf1_diff : ((55 / 1000 : ℝ) * b / (1 - b) + 6 / 1000) / b -
        ((55 / 1000 : ℝ) * blo / (1 - blo) + 6 / 1000) / blo ≤ 9 / 100000 :=
      errTrue_band1_lip_aux hT0_pos hT0_24 hb_lo hb_le36
        (by unfold blo losF; linarith) (by unfold blo losF; linarith)
        (by dsimp only [b, blo, losF, q]; exact hb_coord.1)
        (by dsimp only [b, blo, losF, q]; have := hb_coord.2; linarith)
    have htri : |(T0 : ℝ) * R k - RstarQ q bcl| ≤
        |(T0 : ℝ) * R k - RstarQ q b| + |RstarQ q b - RstarQ q bcl| := by
      have : (T0 : ℝ) * R k - RstarQ q bcl =
          ((T0 : ℝ) * R k - RstarQ q b) + (RstarQ q b - RstarQ q bcl) := by ring
      rw [this]; exact abs_add_le _ _
    have htiny : (10 ^ 6 : ℝ) / (T0 : ℝ) + 5000 / (T0 : ℝ) ≤ 1 / 100000 := by
      rw [← add_div, div_le_iff₀ hT0_pos]; linarith
    unfold ErrFQ
    dsimp only
    rw [ite_eq_left hq348]
    dsimp only [blo] at hf1_diff
    linarith only [htri, hmain, hcl_diff, hshift_le, hf1_diff, htiny]
  · have hk_ge_ks : k_split ≤ k := by
      by_contra hlt
      exact hq348 ((qOf_lt_348_iff hT0_12 hA_lo hks_lo hks_hi hkP.1).mpr (by omega))
    have hk_b2 : k ∈ Finset.Icc (k_split + 8) B := by
      rw [Finset.mem_Icc]
      rcases hkP.2.2.2.2.2 with hlt | hgt
      · omega
      · exact ⟨by omega, hkP.2.1⟩
    have hlip := (RstarQ_lipschitz_and_abs (q := q) (x := b) (y := bcl) hb_lo hb_hi
      (by linarith) (by linarith) (fun h => (hq348 h).elim)).2
    have hcl_diff : |RstarQ q b - RstarQ q bcl| ≤ 10 ^ 6 / (T0 : ℝ) := by
      have h1 := le_trans hlip (mul_le_mul_of_nonneg_left hb_close (by norm_num))
      linarith [show (500 : ℝ) * (2000 / (T0 : ℝ)) = 10 ^ 6 / (T0 : ℝ) by ring]
    have hb2_raw := hR_band2 k hk_b2
    have hRstar3_eq : RstarQ q b = (9875 / 10000 : ℝ) / b := by
      unfold RstarQ; rw [ite_eq_right hq348]; rfl
    have hT0R_eq : (T0 : ℝ) * R k = ((k : ℝ) * R k) / b := by
      dsimp only [b]; field_simp [hT0_pos.ne', hk_pos.ne']
    have hmain : |(T0 : ℝ) * R k - RstarQ q b| ≤ (21 / 1000 : ℝ) / b := by
      rw [hT0R_eq, hRstar3_eq, ← sub_div, abs_div, abs_of_pos hb_pos]
      exact div_le_div_of_nonneg_right hb2_raw hb_pos.le
    have hf2_diff : (21 / 1000 : ℝ) / b - (21 / 1000 : ℝ) / blo ≤ 1 / 100000 :=
      errTrue_band2_lip_aux hT0_pos hT0_24 hb_lo hblo_lo
        (by dsimp only [b, blo, losF, q]; exact hb_coord.1)
    have htri : |(T0 : ℝ) * R k - RstarQ q bcl| ≤
        |(T0 : ℝ) * R k - RstarQ q b| + |RstarQ q b - RstarQ q bcl| := by
      have : (T0 : ℝ) * R k - RstarQ q bcl =
          ((T0 : ℝ) * R k - RstarQ q b) + (RstarQ q b - RstarQ q bcl) := by ring
      rw [this]; exact abs_add_le _ _
    have htiny : (10 ^ 6 : ℝ) / (T0 : ℝ) + 5000 / (T0 : ℝ) ≤ 1 / 100000 := by
      rw [← add_div, div_le_iff₀ hT0_pos]; linarith
    unfold ErrFQ
    dsimp only
    rw [ite_eq_right hq348]
    dsimp only [blo] at hf2_diff
    linarith only [htri, hmain, hcl_diff, hshift_le, hf2_diff, htiny]

lemma resClean_pointwise_bounds (C : CellRealBounds) {T0 T A B k_split k : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hkU : k ∈ U_good T0 T A B k_split) :
    let q := qOf T0 k_split k
    let bcl := clampB q ((k : ℝ) / (T0 : ℝ))
    C.res_lo q ≤ resClean C T0 T A B k_split k ∧
    resClean C T0 T A B k_split k ≤ C.res_hi q ∧
    RstarQ q bcl - RstarQ q (midsF q) + C.res_avg_lo q ≤ resClean C T0 T A B k_split k ∧
    resClean C T0 T A B k_split k ≤
      RstarQ q bcl - (RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2 + C.res_avg_hi q := by
  intro q bcl
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hq : q < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hkI.2
  have hmask := qOf_regOf'_mem_regMask hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
    hT_lo hT_hi C.htL_lo C.ht_le hkU
  have hs3 := S3_actual_in_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU
  have ha_nn : 0 ≤ aShell C T0 T A B k_split k := by
    have := (aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU).2.2.1
    linarith
  have hblo_le_bhi : losF q ≤ losF q + 1 / 1200 := by linarith
  have hbcl_ge : losF q ≤ bcl := le_max_left _ _
  have hbcl_le : bcl ≤ losF q + 1 / 1200 := max_le hblo_le_bhi (min_le_left _ _)
  have hR_anti : RstarQ q (losF q + 1 / 1200) ≤ RstarQ q bcl ∧ RstarQ q bcl ≤ RstarQ q (losF q) := by
    have hqR : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hlo_pos : (0 : ℝ) < losF q := by unfold losF; linarith
    have hbcl_pos : (0 : ℝ) < bcl := by linarith
    unfold RstarQ
    split_ifs with hq348
    · have hq347 : (q : ℝ) ≤ 347 := by exact_mod_cast (by omega : q ≤ 347)
      have hhi_lt1 : losF q + 1 / 1200 < 1 := by unfold losF; linarith
      exact ⟨Rstar1_antitone hbcl_pos hbcl_le hhi_lt1,
        Rstar1_antitone hlo_pos hbcl_ge (by linarith)⟩
    · exact ⟨Rstar3_antitone hbcl_pos hbcl_le, Rstar3_antitone hlo_pos hbcl_ge⟩
  -- Bound `M_k := a_s k * (S3_actual k + if T - k ∈ U' then a_s (T - k) else 0)`.
  unfold resClean
  dsimp only
  by_cases hTkU : T - k ∈ U_good T0 T A B k_split
  · rw [ite_eq_left hTkU]
    have ⟨_, hisP, hne0, hpin⟩ := partner_props_of_mem C hT0_12 hA_lo hA_hi hB_lo hB_hi
      hks_lo hks_hi hT_lo hT_hi hkU hTkU
    have hap := aShell_partner_eq C hT0_12 hA_lo hB_hi hks_lo hks_hi hT_lo hkU
    have hrp := C.hres_regp q hq _ hmask hne0 _ hisP hpin
    rw [hap]
    have hM_lo : aShell C T0 T A B k_split k *
        (C.S3_lo q + C.brM (partnerRegOf q) (qOf T0 k_split (T - k))) ≤
        aShell C T0 T A B k_split k *
        (S3_actual T0 T (U_good T0 T A B k_split) (aShell C T0 T A B k_split) k +
          C.brM (partnerRegOf q) (qOf T0 k_split (T - k))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs3.1]) ha_nn
    have hM_hi : aShell C T0 T A B k_split k *
        (S3_actual T0 T (U_good T0 T A B k_split) (aShell C T0 T A B k_split) k +
          C.brM (partnerRegOf q) (qOf T0 k_split (T - k))) ≤
        aShell C T0 T A B k_split k *
        (C.S3_hi q + C.brM (partnerRegOf q) (qOf T0 k_split (T - k))) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs3.2]) ha_nn
    unfold aShell at hM_lo hM_hi ⊢
    refine ⟨by linarith only [hR_anti.1, hM_hi, hrp.1],
      by linarith only [hR_anti.2, hM_lo, hrp.2.1],
      by linarith only [hM_hi, hrp.2.2.1],
      by linarith only [hM_lo, hrp.2.2.2]⟩
  · rw [ite_eq_right hTkU, add_zero]
    have ⟨_, hreg0⟩ := no_partner_props_of_not_mem C hT0_12 hA_lo hA_hi hB_lo hB_hi
      hks_lo hks_hi hT_lo hT_hi hkU hTkU
    rw [hreg0] at hmask
    have hr0 := C.hres_reg0 q hq hmask
    have hM_lo : aShell C T0 T A B k_split k * C.S3_lo q ≤
        aShell C T0 T A B k_split k *
        S3_actual T0 T (U_good T0 T A B k_split) (aShell C T0 T A B k_split) k :=
      mul_le_mul_of_nonneg_left hs3.1 ha_nn
    have hM_hi : aShell C T0 T A B k_split k *
        S3_actual T0 T (U_good T0 T A B k_split) (aShell C T0 T A B k_split) k ≤
        aShell C T0 T A B k_split k * C.S3_hi q :=
      mul_le_mul_of_nonneg_left hs3.2 ha_nn
    unfold aShell at hM_lo hM_hi ⊢
    rw [hreg0] at hM_lo hM_hi ⊢
    refine ⟨by linarith only [hR_anti.1, hM_hi, hr0.1],
      by linarith only [hR_anti.2, hM_lo, hr0.2.1],
      by linarith only [hM_hi, hr0.2.2.1],
      by linarith only [hM_lo, hr0.2.2.2]⟩

private lemma resClean_sum_close_aux {T0 T A B k_split q : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hq : q < 708)
    (hgrid_pts_range : ∀ r < hf T0,
      (1 / 20 : ℝ) ≤ ((A0 T0 k_split + q * hf T0 : ℕ) : ℝ) / (T0 : ℝ) + (r : ℝ) * (1 / (T0 : ℝ)) ∧
      ((A0 T0 k_split + q * hf T0 : ℕ) : ℝ) / (T0 : ℝ) + (r : ℝ) * (1 / (T0 : ℝ)) ≤ 4 / 5 ∧
      (q < 348 → ((A0 T0 k_split + q * hf T0 : ℕ) : ℝ) / (T0 : ℝ) + (r : ℝ) * (1 / (T0 : ℝ)) ≤ 2 / 5))
    (hGq_sdiff_Sq : (gridInterval T0 k_split q \ (U_good T0 T A B k_split).filter (fun k => qOf T0 k_split k = q)).card ≤ 1800)
    (hSq_sdiff_Gq : ((U_good T0 T A B k_split).filter (fun k => qOf T0 k_split k = q) \ gridInterval T0 k_split q).card ≤ 300) :
    let Sq := (U_good T0 T A B k_split).filter (fun k => qOf T0 k_split k = q)
    let Gq := gridInterval T0 k_split q
    |(∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) -
     (∑ k ∈ Gq, RstarQ q ((k : ℝ) / (T0 : ℝ)))| ≤ 2 * 10 ^ 6 := by
  intro Sq Gq
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := ((A0 T0 k_split + q * hf T0 : ℕ) : ℝ) / (T0 : ℝ)
  set d : ℝ := 1 / (T0 : ℝ)
  have hsplit_Sq : ∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ))) =
      (∑ k ∈ Sq ∩ Gq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) +
      (∑ k ∈ Sq \ Gq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) := by
    have hdisj : Disjoint (Sq ∩ Gq) (Sq \ Gq) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have hunion : (Sq ∩ Gq) ∪ (Sq \ Gq) = Sq := by ext x; simp; tauto
    rw [← Finset.sum_union hdisj, hunion]
  have hsplit_Gq : ∑ k ∈ Gq, RstarQ q ((k : ℝ) / (T0 : ℝ)) =
      (∑ k ∈ Sq ∩ Gq, RstarQ q ((k : ℝ) / (T0 : ℝ))) +
      (∑ k ∈ Gq \ Sq, RstarQ q ((k : ℝ) / (T0 : ℝ))) := by
    have hdisj : Disjoint (Gq ∩ Sq) (Gq \ Sq) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have hunion : (Gq ∩ Sq) ∪ (Gq \ Sq) = Gq := by ext x; simp; tauto
    rw [Finset.inter_comm, ← Finset.sum_union hdisj, hunion]
  rw [hsplit_Sq, hsplit_Gq]
  have hrew :
      ((∑ k ∈ Sq ∩ Gq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) +
       (∑ k ∈ Sq \ Gq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ))))) -
      ((∑ k ∈ Sq ∩ Gq, RstarQ q ((k : ℝ) / (T0 : ℝ))) +
       (∑ k ∈ Gq \ Sq, RstarQ q ((k : ℝ) / (T0 : ℝ)))) =
      (∑ k ∈ Sq ∩ Gq, (RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ))) - RstarQ q ((k : ℝ) / (T0 : ℝ)))) +
      (∑ k ∈ Sq \ Gq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) -
      (∑ k ∈ Gq \ Sq, RstarQ q ((k : ℝ) / (T0 : ℝ))) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hrew]
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hq707 : (q : ℝ) ≤ 707 := by exact_mod_cast (by omega : q ≤ 707)
  have hcl_bd : ∀ k : ℕ, |RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))| ≤ 25 := fun k => by
    have h1 : losF q ≤ clampB q ((k : ℝ) / (T0 : ℝ)) := le_max_left _ _
    have h2 : clampB q ((k : ℝ) / (T0 : ℝ)) ≤ losF q + 1 / 1200 :=
      max_le (by linarith) (min_le_left _ _)
    exact (RstarQ_lipschitz_and_abs (q := q)
      (x := clampB q ((k : ℝ) / (T0 : ℝ))) (y := clampB q ((k : ℝ) / (T0 : ℝ)))
      (by unfold losF at h1; linarith) (by unfold losF at h2; linarith)
      (by unfold losF at h1; linarith) (by unfold losF at h2; linarith)
      (fun hq348 => by
        have hq347 : (q : ℝ) ≤ 347 := by exact_mod_cast (by omega : q ≤ 347)
        unfold losF at h2; exact ⟨by linarith, by linarith⟩)).1
  have hGq_bd : ∀ k ∈ Gq, |RstarQ q ((k : ℝ) / (T0 : ℝ))| ≤ 25 := fun k hk => by
    dsimp only [Gq, gridInterval] at hk; rw [Finset.mem_Ico] at hk
    have hr : k - (A0 T0 k_split + q * hf T0) < hf T0 := by
      have : (q + 1) * hf T0 = q * hf T0 + hf T0 := by ring
      omega
    have hpt := hgrid_pts_range (k - (A0 T0 k_split + q * hf T0)) hr
    have hk_eq : (k : ℝ) / (T0 : ℝ) = L + ((k - (A0 T0 k_split + q * hf T0) : ℕ) : ℝ) * d := by
      have hnat : k = A0 T0 k_split + q * hf T0 + (k - (A0 T0 k_split + q * hf T0)) := by omega
      have hR : (k : ℝ) = ((A0 T0 k_split + q * hf T0 : ℕ) : ℝ) + ((k - (A0 T0 k_split + q * hf T0) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      dsimp only [L, d]; rw [hR]; ring
    rw [hk_eq]
    exact (RstarQ_lipschitz_and_abs (q := q)
      (x := L + ((k - (A0 T0 k_split + q * hf T0) : ℕ) : ℝ) * d)
      (y := L + ((k - (A0 T0 k_split + q * hf T0) : ℕ) : ℝ) * d)
      hpt.1 hpt.2.1 hpt.1 hpt.2.1 (fun h => ⟨hpt.2.2 h, hpt.2.2 h⟩)).1
  have hinter_le :
      |∑ k ∈ Sq ∩ Gq, (RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ))) - RstarQ q ((k : ℝ) / (T0 : ℝ)))| ≤
        10 ^ 6 := by
    calc _ ≤ ∑ k ∈ Sq ∩ Gq, |RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ))) - RstarQ q ((k : ℝ) / (T0 : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Sq ∩ Gq, (10 ^ 6 : ℝ) / (T0 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkS := (Finset.mem_inter.mp hk).1
          have hkG := (Finset.mem_inter.mp hk).2
          rcases Finset.mem_filter.mp hkS with ⟨hkU, hqk⟩
          have hkP := U_good_props hkU
          have hco := qOf_coord_bounds hT0_12 hA_lo hB_hi hks_lo hks_hi hkP.1 hkP.2.1
          rw [hqk] at hco
          have h1 : losF q ≤ clampB q ((k : ℝ) / (T0 : ℝ)) := le_max_left _ _
          have h2 : clampB q ((k : ℝ) / (T0 : ℝ)) ≤ losF q + 1 / 1200 :=
            max_le (by linarith) (min_le_left _ _)
          have hr : k - (A0 T0 k_split + q * hf T0) < hf T0 := by
            dsimp only [Gq, gridInterval] at hkG; rw [Finset.mem_Ico] at hkG
            have : (q + 1) * hf T0 = q * hf T0 + hf T0 := by ring
            omega
          have hpt := hgrid_pts_range (k - (A0 T0 k_split + q * hf T0)) hr
          have hk_eq : (k : ℝ) / (T0 : ℝ) = L + ((k - (A0 T0 k_split + q * hf T0) : ℕ) : ℝ) * d := by
            dsimp only [Gq, gridInterval] at hkG; rw [Finset.mem_Ico] at hkG
            have hnat : k = A0 T0 k_split + q * hf T0 + (k - (A0 T0 k_split + q * hf T0)) := by omega
            have hR : (k : ℝ) = ((A0 T0 k_split + q * hf T0 : ℕ) : ℝ) + ((k - (A0 T0 k_split + q * hf T0) : ℕ) : ℝ) := by
              exact_mod_cast hnat
            dsimp only [L, d]; rw [hR]; ring
          have hlip := (RstarQ_lipschitz_and_abs (q := q)
            (x := clampB q ((k : ℝ) / (T0 : ℝ))) (y := (k : ℝ) / (T0 : ℝ))
            (by unfold losF at h1; linarith) (by unfold losF at h2; linarith)
            (by rw [hk_eq]; exact hpt.1) (by rw [hk_eq]; exact hpt.2.1) (fun hq348 => by
              have hq347 : (q : ℝ) ≤ 347 := by exact_mod_cast (by omega : q ≤ 347)
              exact ⟨by unfold losF at h2; linarith, by rw [hk_eq]; exact hpt.2.2 hq348⟩)).2
          have hclose : |clampB q ((k : ℝ) / (T0 : ℝ)) - (k : ℝ) / (T0 : ℝ)| ≤ 2000 / (T0 : ℝ) := by
            rw [abs_sub_comm, abs_le]
            have hlo_b : losF q - 2000 / (T0 : ℝ) ≤ (k : ℝ) / (T0 : ℝ) := hco.1
            have hhi_b : (k : ℝ) / (T0 : ℝ) ≤ losF q + 1 / 1200 + 2000 / (T0 : ℝ) := by
              unfold losF; have := hco.2; linarith
            have hnn : (0 : ℝ) ≤ 2000 / (T0 : ℝ) := by positivity
            dsimp only [clampB]
            constructor
            · by_cases hm : (k : ℝ) / (T0 : ℝ) ≤ losF q + 1 / 1200
              · rw [min_eq_right hm]
                by_cases hM : losF q ≤ (k : ℝ) / (T0 : ℝ)
                · rw [max_eq_right hM]; linarith
                · rw [max_eq_left (le_of_not_ge hM)]; linarith
              · rw [min_eq_left (le_of_not_ge hm), max_eq_right (by linarith)]; linarith
            · by_cases hm : (k : ℝ) / (T0 : ℝ) ≤ losF q + 1 / 1200
              · rw [min_eq_right hm]; have := le_max_right (losF q) ((k : ℝ) / (T0 : ℝ)); linarith
              · rw [min_eq_left (le_of_not_ge hm), max_eq_right (by linarith)]; linarith
          calc |RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ))) - RstarQ q ((k : ℝ) / (T0 : ℝ))|
              ≤ 500 * |clampB q ((k : ℝ) / (T0 : ℝ)) - (k : ℝ) / (T0 : ℝ)| := hlip
            _ ≤ 500 * (2000 / (T0 : ℝ)) := mul_le_mul_of_nonneg_left hclose (by norm_num)
            _ = (10 ^ 6 : ℝ) / (T0 : ℝ) := by ring
      _ = ((Sq ∩ Gq).card : ℝ) * ((10 ^ 6 : ℝ) / (T0 : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T0 : ℝ) * ((10 ^ 6 : ℝ) / (T0 : ℝ)) := by
          have hc : (Sq ∩ Gq).card ≤ T0 := by
            calc (Sq ∩ Gq).card ≤ Gq.card := Finset.card_le_card Finset.inter_subset_right
              _ = hf T0 := gridInterval_card T0 k_split q
              _ ≤ T0 := by unfold hf; omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = 10 ^ 6 := by field_simp [hT0_pos.ne']
  have hd1 : |∑ k ∈ Sq \ Gq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))| ≤ 7500 := by
    calc _ ≤ ∑ k ∈ Sq \ Gq, |RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Sq \ Gq, (25 : ℝ) := Finset.sum_le_sum fun k _ => hcl_bd k
      _ = ((Sq \ Gq).card : ℝ) * 25 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 300 * 25 := mul_le_mul_of_nonneg_right (by exact_mod_cast hSq_sdiff_Gq) (by norm_num)
      _ = 7500 := by norm_num
  have hd2 : |∑ k ∈ Gq \ Sq, RstarQ q ((k : ℝ) / (T0 : ℝ))| ≤ 45000 := by
    calc _ ≤ ∑ k ∈ Gq \ Sq, |RstarQ q ((k : ℝ) / (T0 : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Gq \ Sq, (25 : ℝ) := Finset.sum_le_sum fun k hk => hGq_bd k (Finset.mem_sdiff.mp hk).1
      _ = ((Gq \ Sq).card : ℝ) * 25 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1800 * 25 := mul_le_mul_of_nonneg_right (by exact_mod_cast hGq_sdiff_Sq) (by norm_num)
      _ = 45000 := by norm_num
  have htri1 := abs_sub ((∑ k ∈ Sq ∩ Gq, (RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ))) - RstarQ q ((k : ℝ) / (T0 : ℝ)))) +
    (∑ k ∈ Sq \ Gq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))))
    (∑ k ∈ Gq \ Sq, RstarQ q ((k : ℝ) / (T0 : ℝ)))
  have htri2 := abs_add_le
    (∑ k ∈ Sq ∩ Gq, (RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ))) - RstarQ q ((k : ℝ) / (T0 : ℝ))))
    (∑ k ∈ Sq \ Gq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ))))
  linarith only [htri1, htri2, hinter_le, hd1, hd2]

/-- Lipschitz comparison and absolute bounds for `RstarQ q` at grid endpoints and midpoint. -/
private lemma resClean_R_lip_aux {q T0 : ℕ} {L d : ℝ} (hq : q < 708) (hhf1 : 1 ≤ hf T0)
    (hT0_pos : (0 : ℝ) < (T0 : ℝ))
    (hL_close : |L - losF q| ≤ 1000 / (T0 : ℝ))
    (hR_close : |L + ((hf T0 - 1 : ℕ) : ℝ) * d - (losF q + 1 / 1200)| ≤ 2000 / (T0 : ℝ))
    (hM_close : |L + (((hf T0 - 1 : ℕ) : ℝ) / 2) * d - midsF q| ≤ 2000 / (T0 : ℝ))
    (hgrid_pts_range : ∀ r < hf T0,
      (1 / 20 : ℝ) ≤ L + (r : ℝ) * d ∧ L + (r : ℝ) * d ≤ 4 / 5 ∧
      (q < 348 → L + (r : ℝ) * d ≤ 2 / 5)) :
    |RstarQ q (L + (((hf T0 - 1 : ℕ) : ℝ) / 2) * d) - RstarQ q (midsF q)| ≤ 10 ^ 6 / (T0 : ℝ) ∧
    |(RstarQ q L + RstarQ q (L + ((hf T0 - 1 : ℕ) : ℝ) * d)) / 2 -
      (RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2| ≤ 10 ^ 6 / (T0 : ℝ) ∧
    |RstarQ q (midsF q)| ≤ 25 ∧
    |(RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2| ≤ 25 := by
  have hT0_nn : (0 : ℝ) ≤ 1 / (T0 : ℝ) := div_nonneg zero_le_one hT0_pos.le
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hq707 : (q : ℝ) ≤ 707 := by exact_mod_cast (by omega : q ≤ 707)
  have hpt0 := hgrid_pts_range 0 (by omega)
  have hpt1 := hgrid_pts_range (hf T0 - 1) (by omega)
  have hR_mid_close : |RstarQ q (L + (((hf T0 - 1 : ℕ) : ℝ) / 2) * d) - RstarQ q (midsF q)| ≤
      10 ^ 6 / (T0 : ℝ) := by
    have hlip := (RstarQ_lipschitz_and_abs (q := q)
      (x := L + (((hf T0 - 1 : ℕ) : ℝ) / 2) * d) (y := midsF q)
      (by linarith [hpt0.1, hpt1.1])
      (by linarith [hpt0.2.1, hpt1.2.1]) (by unfold midsF; linarith) (by unfold midsF; linarith)
      (fun hq348 => by
        have hq347 : (q : ℝ) ≤ 347 := by exact_mod_cast (by omega : q ≤ 347)
        unfold midsF; exact ⟨by linarith [hpt0.2.2 hq348, hpt1.2.2 hq348], by linarith⟩)).2
    have h1 := le_trans hlip (mul_le_mul_of_nonneg_left hM_close (by norm_num))
    have h2 : (500 : ℝ) * (2000 / (T0 : ℝ)) ≤ 10 ^ 6 / (T0 : ℝ) := by
      have h2a : (500 : ℝ) * (2000 / (T0 : ℝ)) = 1000000 * (1 / (T0 : ℝ)) := by ring
      have h2b : (10 ^ 6 : ℝ) / (T0 : ℝ) = 1000000 * (1 / (T0 : ℝ)) := by ring
      linarith only [h2a, h2b, hT0_nn]
    linarith only [h1, h2]
  have hR_end_close : |(RstarQ q L + RstarQ q (L + ((hf T0 - 1 : ℕ) : ℝ) * d)) / 2 -
      (RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2| ≤ 10 ^ 6 / (T0 : ℝ) := by
    have hlipL := (RstarQ_lipschitz_and_abs (q := q) (x := L) (y := losF q)
      (by simpa using hpt0.1) (by simpa using hpt0.2.1)
      (by unfold losF; linarith) (by unfold losF; linarith) (fun hq348 => by
        have hq347 : (q : ℝ) ≤ 347 := by exact_mod_cast (by omega : q ≤ 347)
        unfold losF; exact ⟨by simpa using hpt0.2.2 hq348, by linarith⟩)).2
    have hlipR := (RstarQ_lipschitz_and_abs (q := q)
      (x := L + ((hf T0 - 1 : ℕ) : ℝ) * d) (y := losF q + 1 / 1200)
      hpt1.1 hpt1.2.1
      (by unfold losF; linarith) (by unfold losF; linarith) (fun hq348 => by
        have hq347 : (q : ℝ) ≤ 347 := by exact_mod_cast (by omega : q ≤ 347)
        unfold losF; exact ⟨hpt1.2.2 hq348, by linarith⟩)).2
    have h1 : |RstarQ q L - RstarQ q (losF q)| ≤ 5 * 10 ^ 5 / (T0 : ℝ) := by
      have h := le_trans hlipL (mul_le_mul_of_nonneg_left hL_close (by norm_num))
      have ha : (500 : ℝ) * (1000 / (T0 : ℝ)) = 500000 * (1 / (T0 : ℝ)) := by ring
      have hb : (5 * 10 ^ 5 : ℝ) / (T0 : ℝ) = 500000 * (1 / (T0 : ℝ)) := by ring
      linarith only [h, ha, hb, hT0_nn]
    have h2 : |RstarQ q (L + ((hf T0 - 1 : ℕ) : ℝ) * d) - RstarQ q (losF q + 1 / 1200)| ≤
        10 ^ 6 / (T0 : ℝ) := by
      have h := le_trans hlipR (mul_le_mul_of_nonneg_left hR_close (by norm_num))
      have ha : (500 : ℝ) * (2000 / (T0 : ℝ)) = 1000000 * (1 / (T0 : ℝ)) := by ring
      have hb : (10 ^ 6 : ℝ) / (T0 : ℝ) = 1000000 * (1 / (T0 : ℝ)) := by ring
      linarith only [h, ha, hb, hT0_nn]
    have hrew : (RstarQ q L + RstarQ q (L + ((hf T0 - 1 : ℕ) : ℝ) * d)) / 2 -
        (RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2 =
        ((RstarQ q L - RstarQ q (losF q)) +
         (RstarQ q (L + ((hf T0 - 1 : ℕ) : ℝ) * d) - RstarQ q (losF q + 1 / 1200))) / 2 := by ring
    rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hadd := abs_add_le (RstarQ q L - RstarQ q (losF q))
      (RstarQ q (L + ((hf T0 - 1 : ℕ) : ℝ) * d) - RstarQ q (losF q + 1 / 1200))
    have h3 : ((5 * 10 ^ 5 : ℝ) / (T0 : ℝ) + 10 ^ 6 / (T0 : ℝ)) / 2 = 750000 * (1 / (T0 : ℝ)) := by ring
    have h4 : (10 ^ 6 : ℝ) / (T0 : ℝ) = 1000000 * (1 / (T0 : ℝ)) := by ring
    linarith only [h1, h2, hadd, h3, h4, hT0_nn]
  have hR_mids_abs : |RstarQ q (midsF q)| ≤ 25 :=
    (RstarQ_lipschitz_and_abs (q := q) (x := midsF q) (y := midsF q)
      (by unfold midsF; linarith) (by unfold midsF; linarith)
      (by unfold midsF; linarith) (by unfold midsF; linarith) (fun hq348 => by
        have hq347 : (q : ℝ) ≤ 347 := by exact_mod_cast (by omega : q ≤ 347)
        unfold midsF; exact ⟨by linarith, by linarith⟩)).1
  have hR_end_abs : |(RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2| ≤ 25 := by
    have ha := (RstarQ_lipschitz_and_abs (q := q) (x := losF q) (y := losF q)
      (by unfold losF; linarith) (by unfold losF; linarith)
      (by unfold losF; linarith) (by unfold losF; linarith) (fun hq348 => by
        have hq347 : (q : ℝ) ≤ 347 := by exact_mod_cast (by omega : q ≤ 347)
        unfold losF; exact ⟨by linarith, by linarith⟩)).1
    have hb := (RstarQ_lipschitz_and_abs (q := q) (x := losF q + 1 / 1200) (y := losF q + 1 / 1200)
      (by unfold losF; linarith) (by unfold losF; linarith)
      (by unfold losF; linarith) (by unfold losF; linarith) (fun hq348 => by
        have hq347 : (q : ℝ) ≤ 347 := by exact_mod_cast (by omega : q ≤ 347)
        unfold losF; exact ⟨by linarith, by linarith⟩)).1
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [ha, hb, abs_add_le (RstarQ q (losF q)) (RstarQ q (losF q + 1 / 1200))]
  exact ⟨hR_mid_close, hR_end_close, hR_mids_abs, hR_end_abs⟩

private lemma resClean_bin_avg_R_bounds {T0 T A B k_split q : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hq : q < 708) :
    let Sq := (U_good T0 T A B k_split).filter (fun k => qOf T0 k_split k = q)
    ((1 / 1200 : ℝ) - 1600 / (T0 : ℝ) ≤ (Sq.card : ℝ) / (T0 : ℝ)) ∧
    ((Sq.card : ℝ) / (T0 : ℝ) ≤ (1 / 1200 : ℝ) + 400 / (T0 : ℝ)) ∧
    (-(4 * 10 ^ 6 : ℝ) / (T0 : ℝ) ≤
      (∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) / (T0 : ℝ) -
        ((Sq.card : ℝ) / (T0 : ℝ)) * RstarQ q (midsF q)) ∧
    ((∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) / (T0 : ℝ) -
        ((Sq.card : ℝ) / (T0 : ℝ)) * ((RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2) ≤
      (4 * 10 ^ 6 : ℝ) / (T0 : ℝ)) := by
  intro Sq
  set U' := U_good T0 T A B k_split
  set Gq := gridInterval T0 k_split q
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT0_24 : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hhf1 : 1 ≤ hf T0 := by unfold hf; omega
  have hhf_lo : (T0 : ℝ) / 1200 ≤ (hf T0 : ℝ) := by
    unfold hf; have h1 : T0 ≤ 1200 * (T0 / 1200 + 2) := by omega
    have h2 : (T0 : ℝ) ≤ 1200 * ((T0 / 1200 + 2 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hhf_hi : (hf T0 : ℝ) ≤ (T0 : ℝ) / 1200 + 2 := by
    unfold hf; have h1 : 1200 * (T0 / 1200) ≤ T0 := Nat.mul_div_le T0 1200
    have h2 : 1200 * ((T0 / 1200 : ℕ) : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast h1
    push_cast; linarith
  have hSq_card := qOf_bin_card_bounds (T := T) hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hq
  have hSq_loR : (1 / 1200 : ℝ) - 1600 / (T0 : ℝ) ≤ (Sq.card : ℝ) / (T0 : ℝ) := by
    have hc : (hf T0 : ℝ) - 1500 ≤ (Sq.card : ℝ) := by
      have h1 : hf T0 - 1500 ≤ Sq.card := hSq_card.1
      have : hf T0 ≤ Sq.card + 1500 := by omega
      have hR : (hf T0 : ℝ) ≤ (Sq.card : ℝ) + 1500 := by exact_mod_cast this
      linarith
    rw [le_div_iff₀ hT0_pos]
    have e : ((1 / 1200 : ℝ) - 1600 / (T0 : ℝ)) * (T0 : ℝ) = (T0 : ℝ) / 1200 - 1600 := by
      field_simp [hT0_pos.ne']
    rw [e]; linarith
  have hSq_hiR : (Sq.card : ℝ) / (T0 : ℝ) ≤ (1 / 1200 : ℝ) + 400 / (T0 : ℝ) := by
    have hc : (Sq.card : ℝ) ≤ (hf T0 : ℝ) + 300 := by exact_mod_cast hSq_card.2
    rw [div_le_iff₀ hT0_pos]
    have e : ((1 / 1200 : ℝ) + 400 / (T0 : ℝ)) * (T0 : ℝ) = (T0 : ℝ) / 1200 + 400 := by
      field_simp [hT0_pos.ne']
    rw [e]; linarith
  set L : ℝ := ((A0 T0 k_split + q * hf T0 : ℕ) : ℝ) / (T0 : ℝ)
  set d : ℝ := 1 / (T0 : ℝ)
  have hgp_lo := grid_point_19200_tight hT0_12 hks_lo hks_hi (m := q) (by omega)
  have hL_close : |L - losF q| ≤ 1000 / (T0 : ℝ) := by
    have h1 : 16 * (72 + (q : ℝ)) * (T0 : ℝ) - 15 * 10 ^ 6 ≤ 19200 * ((A0 T0 k_split + q * hf T0 : ℕ) : ℝ) := by
      have := hgp_lo.1; push_cast at this ⊢; exact_mod_cast this
    have h2 : 19200 * ((A0 T0 k_split + q * hf T0 : ℕ) : ℝ) ≤ 16 * (72 + (q : ℝ)) * (T0 : ℝ) + 15 * 10 ^ 6 := by
      have := hgp_lo.2; push_cast at this ⊢; exact_mod_cast this
    have hrew : (L - losF q) * (19200 * (T0 : ℝ)) =
        19200 * ((A0 T0 k_split + q * hf T0 : ℕ) : ℝ) - 16 * (72 + (q : ℝ)) * (T0 : ℝ) := by
      dsimp only [L, losF]; field_simp [hT0_pos.ne']; ring
    rw [abs_le]
    have hpos : (0 : ℝ) < 19200 * (T0 : ℝ) := by positivity
    constructor
    · refine le_of_mul_le_mul_right ?_ hpos
      rw [hrew]; have e : -(1000 / (T0 : ℝ)) * (19200 * (T0 : ℝ)) = -19200000 := by
        field_simp [hT0_pos.ne']; ring
      rw [e]; linarith
    · refine le_of_mul_le_mul_right ?_ hpos
      rw [hrew]; have e : (1000 / (T0 : ℝ)) * (19200 * (T0 : ℝ)) = 19200000 := by
        field_simp [hT0_pos.ne']; ring
      rw [e]; linarith
  have hR_close : |(L + ((hf T0 - 1 : ℕ) : ℝ) * d) - (losF q + 1 / 1200)| ≤ 2000 / (T0 : ℝ) := by
    have hsub : ((hf T0 - 1 : ℕ) : ℝ) = (hf T0 : ℝ) - 1 := by rw [Nat.cast_sub hhf1]; simp
    have hdiff : (L + ((hf T0 - 1 : ℕ) : ℝ) * d) - (losF q + 1 / 1200) =
        (L - losF q) + ((hf T0 : ℝ) - 1 - (T0 : ℝ) / 1200) / (T0 : ℝ) := by
      rw [hsub]; dsimp only [d]; field_simp [hT0_pos.ne']; ring
    rw [hdiff]
    have h2 : |((hf T0 : ℝ) - 1 - (T0 : ℝ) / 1200) / (T0 : ℝ)| ≤ 2 / (T0 : ℝ) := by
      rw [abs_div, abs_of_pos hT0_pos]
      exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> linarith) hT0_pos.le
    have htri := abs_add_le (L - losF q) (((hf T0 : ℝ) - 1 - (T0 : ℝ) / 1200) / (T0 : ℝ))
    have htiny : (2 : ℝ) / (T0 : ℝ) ≤ 1000 / (T0 : ℝ) := div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
    have h2000 : (1000 : ℝ) / (T0 : ℝ) + 1000 / (T0 : ℝ) = 2000 / (T0 : ℝ) := by ring
    linarith only [htri, hL_close, h2, htiny, h2000]
  have hM_close : |(L + (((hf T0 - 1 : ℕ) : ℝ) / 2) * d) - midsF q| ≤ 2000 / (T0 : ℝ) := by
    have hsub : ((hf T0 - 1 : ℕ) : ℝ) = (hf T0 : ℝ) - 1 := by rw [Nat.cast_sub hhf1]; simp
    have hdiff : (L + (((hf T0 - 1 : ℕ) : ℝ) / 2) * d) - midsF q =
        (L - losF q) + ((hf T0 : ℝ) - 1 - (T0 : ℝ) / 1200) / (2 * (T0 : ℝ)) := by
      rw [hsub]; dsimp only [d, midsF, losF]; field_simp [hT0_pos.ne']; ring
    rw [hdiff]
    have h2 : |((hf T0 : ℝ) - 1 - (T0 : ℝ) / 1200) / (2 * (T0 : ℝ))| ≤ 2 / (T0 : ℝ) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (T0 : ℝ))]
      have hnum : |(hf T0 : ℝ) - 1 - (T0 : ℝ) / 1200| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      have : |(hf T0 : ℝ) - 1 - (T0 : ℝ) / 1200| / (2 * (T0 : ℝ)) ≤ 2 / (2 * (T0 : ℝ)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      have : 2 / (2 * (T0 : ℝ)) ≤ 2 / (T0 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hT0_pos]; linarith
      linarith
    have htri := abs_add_le (L - losF q) (((hf T0 : ℝ) - 1 - (T0 : ℝ) / 1200) / (2 * (T0 : ℝ)))
    have htiny : (2 : ℝ) / (T0 : ℝ) ≤ 1000 / (T0 : ℝ) := div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
    have h2000 : (1000 : ℝ) / (T0 : ℝ) + 1000 / (T0 : ℝ) = 2000 / (T0 : ℝ) := by ring
    linarith only [htri, hL_close, h2, htiny, h2000]
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_nn : (0 : ℝ) ≤ d := hd_pos.le
  have hgrid_pts_range : ∀ r < hf T0,
      (1 / 20 : ℝ) ≤ L + (r : ℝ) * d ∧ L + (r : ℝ) * d ≤ 4 / 5 ∧
      (q < 348 → L + (r : ℝ) * d ≤ 2 / 5) := by
    intro r hr
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hr1 : (r : ℝ) ≤ ((hf T0 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ hf T0 - 1)
    have hrd0 : (0 : ℝ) ≤ (r : ℝ) * d := mul_nonneg hr0 hd_nn
    have hrd1 : (r : ℝ) * d ≤ ((hf T0 - 1 : ℕ) : ℝ) * d := mul_le_mul_of_nonneg_right hr1 hd_nn
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hq707 : (q : ℝ) ≤ 707 := by exact_mod_cast (by omega : q ≤ 707)
    have hL_ge : (6 / 100 : ℝ) - 1000 / (T0 : ℝ) ≤ L := by
      have := (abs_le.mp hL_close).1; unfold losF at this; linarith
    have hR_le : L + ((hf T0 - 1 : ℕ) : ℝ) * d ≤ losF q + 1 / 1200 + 2000 / (T0 : ℝ) := by
      have := (abs_le.mp hR_close).2; linarith
    have htiny : (2000 : ℝ) / (T0 : ℝ) ≤ 1 / 1000 := by rw [div_le_iff₀ hT0_pos]; linarith
    have htiny1 : (1000 : ℝ) / (T0 : ℝ) ≤ 1 / 1000 := by rw [div_le_iff₀ hT0_pos]; linarith
    refine ⟨by linarith only [hL_ge, htiny1, hrd0], ?_, ?_⟩
    · have hlos : losF q + 1 / 1200 ≤ 66 / 100 := by unfold losF; linarith
      linarith only [hR_le, hlos, htiny, hrd1]
    · intro hq348
      have hq347 : (q : ℝ) ≤ 347 := by exact_mod_cast (by omega : q ≤ 347)
      have hlos : losF q + 1 / 1200 ≤ 35 / 100 := by unfold losF; linarith
      linarith only [hR_le, hlos, htiny, hrd1]
  have hHH := discrete_hermite_hadamard (RstarQ q) L d (hf T0) hhf1 hd_pos
    (fun r hr => by
      have hp1 := hgrid_pts_range r hr
      have hp2 := hgrid_pts_range (hf T0 - 1 - r) (by omega)
      have havg : ((L + (r : ℝ) * d) + (L + ((hf T0 - 1 - r : ℕ) : ℝ) * d)) / 2 =
          L + (((hf T0 - 1 : ℕ) : ℝ) / 2) * d := by
        have hsum : (r : ℝ) + ((hf T0 - 1 - r : ℕ) : ℝ) = ((hf T0 - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : r + (hf T0 - 1 - r) = hf T0 - 1)
        linarith [show (r : ℝ) * d + ((hf T0 - 1 - r : ℕ) : ℝ) * d = ((hf T0 - 1 : ℕ) : ℝ) * d by
          rw [← add_mul, hsum]]
      rw [← havg]
      unfold RstarQ
      split_ifs with hq348
      · exact Rstar1_midpoint_le (by linarith only [hp1.1]) (by linarith only [hp2.1])
          (by linarith only [hp1.2.2 hq348]) (by linarith only [hp2.2.2 hq348])
      · exact Rstar3_midpoint_le (by linarith only [hp1.1]) (by linarith only [hp2.1]))
    (fun r hr => by
      have hpL := hgrid_pts_range 0 (by omega)
      simp only [Nat.cast_zero, zero_mul, add_zero] at hpL
      have hpR := hgrid_pts_range (hf T0 - 1) (by omega)
      have hhr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hhr2 : (r : ℝ) ≤ ((hf T0 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ hf T0 - 1)
      have hrd0 : (0 : ℝ) ≤ (r : ℝ) * d := mul_nonneg hhr hd_nn
      have hrd1 : (r : ℝ) * d ≤ ((hf T0 - 1 : ℕ) : ℝ) * d := mul_le_mul_of_nonneg_right hhr2 hd_nn
      have hsub_r : ((hf T0 - 1 - r : ℕ) : ℝ) = ((hf T0 - 1 : ℕ) : ℝ) - (r : ℝ) := by
        rw [Nat.cast_sub (by omega : r ≤ hf T0 - 1)]
      have ha_eq : (L + ((hf T0 - 1 : ℕ) : ℝ) * d) - L = ((hf T0 - 1 : ℕ) : ℝ) * d := by ring
      have hb_eq : (L + ((hf T0 - 1 : ℕ) : ℝ) * d) - (L + (r : ℝ) * d) =
          ((hf T0 - 1 - r : ℕ) : ℝ) * d := by rw [hsub_r]; ring
      have hc_eq : (L + (r : ℝ) * d) - L = (r : ℝ) * d := by ring
      unfold RstarQ
      split_ifs with hq348
      · have hsec := Rstar1_secant_le (a := L) (x := L + (r : ℝ) * d) (b := L + ((hf T0 - 1 : ℕ) : ℝ) * d)
          (by linarith only [hpL.1]) (by linarith only [hrd0])
          (by linarith only [hrd1]) (by linarith only [hpR.2.2 hq348])
        rwa [ha_eq, hb_eq, hc_eq] at hsec
      · have hsec := Rstar3_secant_le (a := L) (x := L + (r : ℝ) * d) (b := L + ((hf T0 - 1 : ℕ) : ℝ) * d)
          (by linarith only [hpL.1]) (by linarith only [hrd0])
          (by linarith only [hrd1])
        rwa [ha_eq, hb_eq, hc_eq] at hsec)
  have hsum_Gq : ∑ r ∈ Finset.range (hf T0), RstarQ q (L + (r : ℝ) * d) =
      ∑ k ∈ Gq, RstarQ q ((k : ℝ) / (T0 : ℝ)) := by
    refine Finset.sum_bij (fun r _ => A0 T0 k_split + q * hf T0 + r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr; dsimp only [Gq, gridInterval]; rw [Finset.mem_Ico]
      have : (q + 1) * hf T0 = q * hf T0 + hf T0 := by ring
      omega
    · intro r1 _ r2 _ h; omega
    · intro k hk; dsimp only [Gq, gridInterval] at hk; rw [Finset.mem_Ico] at hk
      have : (q + 1) * hf T0 = q * hf T0 + hf T0 := by ring
      exact ⟨k - (A0 T0 k_split + q * hf T0), Finset.mem_range.mpr (by omega), by omega⟩
    · intro r _
      congr 1
      dsimp only [L, d]; push_cast; ring
  rw [hsum_Gq] at hHH
  have hSbad : (S_bad T0 T A B k_split).card ≤ 40 := S_bad_card_le hA_lo hB_hi
  have hA0_lt := A0_lt_A hT0_12 hA_lo hks_hi
  have hGq_sdiff_Sq : (Gq \ Sq).card ≤ 1800 := by
    have hsub : Gq \ Sq ⊆ (gridPref T0 k_split (q + 1) \ U') ∪ I_edge T0 k_split := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxG, hxS⟩
      by_cases hxU : x ∈ U'
      · refine Finset.mem_union.mpr (Or.inr ?_)
        have hxI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1
        have hfb : fineBin T0 k_split x = q := (mem_gridInterval_iff (by omega)).mp hxG
        by_contra hne
        have hqeq := qOf_eq_fineBin_of_not_I_edge hT0_12 hA_lo hks_hi hxI.1 hne
        exact hxS (Finset.mem_filter.mpr ⟨hxU, hqeq.trans hfb⟩)
      · refine Finset.mem_union.mpr (Or.inl ?_)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ?_, hxU⟩
        rcases Finset.mem_Ico.mp hxG with ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
    have h1 : (gridPref T0 k_split (q + 1) \ U').card ≤ 1500 :=
      gridPref_sdiff_U_card_le hT0_12 hA_hi hB_lo hks_lo hks_hi hSbad (by omega)
    have h2 := I_edge_card_le hT0_12 hks_lo hks_hi
    have h3 := Finset.card_union_le (gridPref T0 k_split (q + 1) \ U') (I_edge T0 k_split)
    have h4 := Finset.card_le_card hsub
    omega
  have hSq_sdiff_Gq : (Sq \ Gq).card ≤ 300 := by
    have hsub : Sq \ Gq ⊆ I_edge T0 k_split := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxG⟩
      rcases Finset.mem_filter.mp hxS with ⟨hxU, hqx⟩
      have hxI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1
      by_contra hne
      have hqeq := qOf_eq_fineBin_of_not_I_edge hT0_12 hA_lo hks_hi hxI.1 hne
      exact hxG ((mem_gridInterval_iff (by omega)).mpr (hqeq.symm.trans hqx))
    exact le_trans (Finset.card_le_card hsub) (I_edge_card_le hT0_12 hks_lo hks_hi)
  have hR_sum_close :
      |(∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) -
       (∑ k ∈ Gq, RstarQ q ((k : ℝ) / (T0 : ℝ)))| ≤ 2 * 10 ^ 6 :=
    resClean_sum_close_aux hT0 hA_lo hB_hi hks_lo hks_hi hq hgrid_pts_range hGq_sdiff_Sq hSq_sdiff_Gq
  rcases resClean_R_lip_aux hq hhf1 hT0_pos hL_close hR_close hM_close hgrid_pts_range with
    ⟨hR_mid_close, hR_end_close, hR_mids_abs, hR_end_abs⟩
  have hSq_le_hf : (Sq.card : ℝ) - (hf T0 : ℝ) ≤ 300 := by
    have : (Sq.card : ℝ) ≤ (hf T0 : ℝ) + 300 := by exact_mod_cast hSq_card.2
    linarith
  have hhf_le_Sq : (hf T0 : ℝ) - (Sq.card : ℝ) ≤ 1500 := by
    have h1s : hf T0 - 1500 ≤ Sq.card := hSq_card.1
    have : hf T0 ≤ Sq.card + 1500 := by omega
    have hR : (hf T0 : ℝ) ≤ (Sq.card : ℝ) + 1500 := by exact_mod_cast this
    linarith only [hR]
  have hhf_Sq_abs : |(hf T0 : ℝ) - (Sq.card : ℝ)| ≤ 1500 :=
    abs_le.mpr ⟨by linarith only [hSq_le_hf], by linarith only [hhf_le_Sq]⟩
  have hhf_nn : (0 : ℝ) ≤ (hf T0 : ℝ) := Nat.cast_nonneg _
  have hhf_le_T0 : (hf T0 : ℝ) ≤ (T0 : ℝ) := by
    have : hf T0 ≤ T0 := by unfold hf; omega
    exact_mod_cast this
  have h5 : (hf T0 : ℝ) * (10 ^ 6 / (T0 : ℝ)) ≤ 10 ^ 6 := by
    calc (hf T0 : ℝ) * (10 ^ 6 / (T0 : ℝ)) ≤ (T0 : ℝ) * (10 ^ 6 / (T0 : ℝ)) :=
          mul_le_mul_of_nonneg_right hhf_le_T0 (by positivity)
      _ = 10 ^ 6 := by field_simp [hT0_pos.ne']
  refine ⟨hSq_loR, hSq_hiR, ?_, ?_⟩
  · have h2 := (abs_le.mp hR_sum_close).1
    have h3 := (abs_le.mp hR_mid_close).1
    have h4 : (hf T0 : ℝ) * (RstarQ q (midsF q) - 10 ^ 6 / (T0 : ℝ)) ≤
        ∑ k ∈ Gq, RstarQ q ((k : ℝ) / (T0 : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith only [h3]) hhf_nn) hHH.1
    have hdiff_R : |((hf T0 : ℝ) - (Sq.card : ℝ)) * RstarQ q (midsF q)| ≤ 37500 := by
      rw [abs_mul]
      have hmul' := mul_le_mul hhf_Sq_abs hR_mids_abs (abs_nonneg _) (by norm_num)
      linarith only [hmul']
    have h4' : (hf T0 : ℝ) * RstarQ q (midsF q) - (hf T0 : ℝ) * (10 ^ 6 / (T0 : ℝ)) ≤
        ∑ k ∈ Gq, RstarQ q ((k : ℝ) / (T0 : ℝ)) := by linarith only [h4]
    have hdiff_lo : -(37500 : ℝ) ≤ (hf T0 : ℝ) * RstarQ q (midsF q) - (Sq.card : ℝ) * RstarQ q (midsF q) := by
      have h := (abs_le.mp hdiff_R).1
      have hr : ((hf T0 : ℝ) - (Sq.card : ℝ)) * RstarQ q (midsF q) =
          (hf T0 : ℝ) * RstarQ q (midsF q) - (Sq.card : ℝ) * RstarQ q (midsF q) := by ring
      linarith only [h, hr]
    have hnum : -(4 * 10 ^ 6 : ℝ) ≤
        (∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) - (Sq.card : ℝ) * RstarQ q (midsF q) := by
      linarith only [h2, h4', h5, hdiff_lo]
    have hdiv := div_le_div_of_nonneg_right hnum hT0_pos.le
    have hrew2 : ((∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) - (Sq.card : ℝ) * RstarQ q (midsF q)) / (T0 : ℝ) =
        (∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) / (T0 : ℝ) -
        ((Sq.card : ℝ) / (T0 : ℝ)) * RstarQ q (midsF q) := by ring
    linarith only [hdiv, hrew2]
  · have h2 := (abs_le.mp hR_sum_close).2
    have h3 := (abs_le.mp hR_end_close).2
    have hHH2' : ∑ k ∈ Gq, RstarQ q ((k : ℝ) / (T0 : ℝ)) ≤
        (hf T0 : ℝ) * ((RstarQ q L + RstarQ q (L + ((hf T0 - 1 : ℕ) : ℝ) * d)) / 2) := by
      have heq : (hf T0 : ℝ) / 2 * (RstarQ q L + RstarQ q (L + ((hf T0 - 1 : ℕ) : ℝ) * d)) =
          (hf T0 : ℝ) * ((RstarQ q L + RstarQ q (L + ((hf T0 - 1 : ℕ) : ℝ) * d)) / 2) := by ring
      linarith only [hHH.2, heq]
    have h4 : ∑ k ∈ Gq, RstarQ q ((k : ℝ) / (T0 : ℝ)) ≤
        (hf T0 : ℝ) * ((RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2 + 10 ^ 6 / (T0 : ℝ)) :=
      le_trans hHH2' (mul_le_mul_of_nonneg_left (by linarith only [h3]) hhf_nn)
    have hdiff_R : |((hf T0 : ℝ) - (Sq.card : ℝ)) *
        ((RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2)| ≤ 37500 := by
      rw [abs_mul]
      have hmul' := mul_le_mul hhf_Sq_abs hR_end_abs (abs_nonneg _) (by norm_num)
      linarith only [hmul']
    have h4' : ∑ k ∈ Gq, RstarQ q ((k : ℝ) / (T0 : ℝ)) ≤
        (hf T0 : ℝ) * ((RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2) +
          (hf T0 : ℝ) * (10 ^ 6 / (T0 : ℝ)) := by linarith only [h4]
    have hdiff_hi : (hf T0 : ℝ) * ((RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2) -
        (Sq.card : ℝ) * ((RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2) ≤ 37500 := by
      have h := (abs_le.mp hdiff_R).2
      have hr : ((hf T0 : ℝ) - (Sq.card : ℝ)) * ((RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2) =
          (hf T0 : ℝ) * ((RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2) -
          (Sq.card : ℝ) * ((RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2) := by ring
      linarith only [h, hr]
    have hnum : (∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) -
        (Sq.card : ℝ) * ((RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2) ≤ 4 * 10 ^ 6 := by
      linarith only [h2, h4', h5, hdiff_hi]
    have hdiv := div_le_div_of_nonneg_right hnum hT0_pos.le
    have hrew2 : ((∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) -
        (Sq.card : ℝ) * ((RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2)) / (T0 : ℝ) =
        (∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) / (T0 : ℝ) -
        ((Sq.card : ℝ) / (T0 : ℝ)) * ((RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2) := by ring
    linarith only [hdiv, hrew2]

/-- Discrete Hermite-Hadamard fine-bin average of `resClean`:
`(1/1200) * res_avg_lo q - 1e-12 ≤ (1/T0) * ∑_{qOf k = q} resClean k ≤ (1/1200) * res_avg_hi q + 1e-12`. -/
theorem resClean_bin_avg_bounds (C : CellRealBounds) {T0 T A B k_split q : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hq : q < 708) :
    let Sq := (U_good T0 T A B k_split).filter (fun k => qOf T0 k_split k = q)
    (1 / 1200 : ℝ) * C.res_avg_lo q - 1 / 10 ^ 12 ≤
      (1 / (T0 : ℝ)) * ∑ k ∈ Sq, resClean C T0 T A B k_split k ∧
    (1 / (T0 : ℝ)) * ∑ k ∈ Sq, resClean C T0 T A B k_split k ≤
      (1 / 1200 : ℝ) * C.res_avg_hi q + 1 / 10 ^ 12 := by
  intro Sq
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT0_24 : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hpos_div : (0 : ℝ) ≤ 1 / (T0 : ℝ) := div_nonneg zero_le_one hT0_pos.le
  rcases resClean_bin_avg_R_bounds (T := T) hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hq with
    ⟨hSq_loR, hSq_hiR, hRdiff_lo, hRdiff_hi⟩
  change -(4 * 10 ^ 6 : ℝ) / (T0 : ℝ) ≤
    (∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) / (T0 : ℝ) -
      ((Sq.card : ℝ) / (T0 : ℝ)) * RstarQ q (midsF q) at hRdiff_lo
  change (∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) / (T0 : ℝ) -
      ((Sq.card : ℝ) / (T0 : ℝ)) * ((RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2) ≤
    (4 * 10 ^ 6 : ℝ) / (T0 : ℝ) at hRdiff_hi
  have hres_avg_abs : |C.res_avg_lo q| ≤ 2000 ∧ |C.res_avg_hi q| ≤ 2000 :=
    ⟨by linarith [(C.hres_abs_le q hq).2.2.1], by linarith [(C.hres_abs_le q hq).2.2.2]⟩
  have hSq_err : |(Sq.card : ℝ) / (T0 : ℝ) - 1 / 1200| ≤ 1600 / (T0 : ℝ) := by
    have h400_le : (400 : ℝ) / (T0 : ℝ) ≤ 1600 / (T0 : ℝ) := by
      have e1 : (400 : ℝ) / (T0 : ℝ) = 400 * (1 / (T0 : ℝ)) := by ring
      have e2 : (1600 : ℝ) / (T0 : ℝ) = 1600 * (1 / (T0 : ℝ)) := by ring
      linarith only [e1, e2, hpos_div]
    exact abs_le.mpr ⟨by linarith only [hSq_loR], by linarith only [hSq_hiR, h400_le]⟩
  have htiny : (4 * 10 ^ 6 : ℝ) / (T0 : ℝ) + 3200000 / (T0 : ℝ) ≤ 1 / 10 ^ 12 := by
    rw [← add_div, div_le_iff₀ hT0_pos]; linarith only [hT0_24]
  constructor
  · have hsum_lo :
        ∑ k ∈ Sq, (RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ))) - RstarQ q (midsF q) + C.res_avg_lo q) ≤
          ∑ k ∈ Sq, resClean C T0 T A B k_split k := by
      refine Finset.sum_le_sum fun k hk => ?_
      rcases Finset.mem_filter.mp hk with ⟨hkU, hqk⟩
      have hpt := (resClean_pointwise_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU).2.2.1
      rwa [hqk] at hpt
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at hsum_lo
    have hmul := mul_le_mul_of_nonneg_left hsum_lo hpos_div
    have hrew : (1 / (T0 : ℝ)) *
        ((∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) - (Sq.card : ℝ) * RstarQ q (midsF q) +
          (Sq.card : ℝ) * C.res_avg_lo q) =
        ((∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) / (T0 : ℝ) -
          ((Sq.card : ℝ) / (T0 : ℝ)) * RstarQ q (midsF q)) +
        ((Sq.card : ℝ) / (T0 : ℝ)) * C.res_avg_lo q := by ring
    have havg_diff : |((Sq.card : ℝ) / (T0 : ℝ) - 1 / 1200) * C.res_avg_lo q| ≤ 3200000 / (T0 : ℝ) := by
      rw [abs_mul]
      have h2' := mul_le_mul hSq_err hres_avg_abs.1 (abs_nonneg _) (div_nonneg (by norm_num) hT0_pos.le)
      have h3' : (1600 : ℝ) / (T0 : ℝ) * 2000 = 3200000 / (T0 : ℝ) := by ring
      linarith only [h2', h3']
    have havg_lo := (abs_le.mp havg_diff).1
    have havg_rew : ((Sq.card : ℝ) / (T0 : ℝ) - 1 / 1200) * C.res_avg_lo q =
        ((Sq.card : ℝ) / (T0 : ℝ)) * C.res_avg_lo q - (1 / 1200 : ℝ) * C.res_avg_lo q := by ring
    rw [neg_div] at hRdiff_lo
    linarith only [hmul, hrew, hRdiff_lo, havg_lo, havg_rew, htiny]
  · have hsum_hi :
        ∑ k ∈ Sq, resClean C T0 T A B k_split k ≤
          ∑ k ∈ Sq, (RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ))) -
            (RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2 + C.res_avg_hi q) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rcases Finset.mem_filter.mp hk with ⟨hkU, hqk⟩
      have hpt := (resClean_pointwise_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU).2.2.2
      rwa [hqk] at hpt
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at hsum_hi
    have hmul := mul_le_mul_of_nonneg_left hsum_hi hpos_div
    have hrew : (1 / (T0 : ℝ)) *
        ((∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) -
          (Sq.card : ℝ) * ((RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2) +
          (Sq.card : ℝ) * C.res_avg_hi q) =
        ((∑ k ∈ Sq, RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) / (T0 : ℝ) -
          ((Sq.card : ℝ) / (T0 : ℝ)) * ((RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2)) +
        ((Sq.card : ℝ) / (T0 : ℝ)) * C.res_avg_hi q := by ring
    have havg_diff : |((Sq.card : ℝ) / (T0 : ℝ) - 1 / 1200) * C.res_avg_hi q| ≤ 3200000 / (T0 : ℝ) := by
      rw [abs_mul]
      have h2' := mul_le_mul hSq_err hres_avg_abs.2 (abs_nonneg _) (div_nonneg (by norm_num) hT0_pos.le)
      have h3' : (1600 : ℝ) / (T0 : ℝ) * 2000 = 3200000 / (T0 : ℝ) := by ring
      linarith only [h2', h3']
    have havg_hi := (abs_le.mp havg_diff).2
    have havg_rew : ((Sq.card : ℝ) / (T0 : ℝ) - 1 / 1200) * C.res_avg_hi q =
        ((Sq.card : ℝ) / (T0 : ℝ)) * C.res_avg_hi q - (1 / 1200 : ℝ) * C.res_avg_hi q := by ring
    linarith only [hmul, hrew, hRdiff_hi, havg_hi, havg_rew, htiny]



/-- Split a coarse-bin sum over `U'` into the 6 fine sub-bins `6 * u + sk`. -/
lemma sum_coarse_eq_sum_fine {T0 k_split u : ℕ} {U' : Finset ℕ} (f : ℕ → ℝ) :
    (∑ p : U', if cOf T0 k_split p.1 = u then f p.1 else 0) =
    ∑ sk ∈ Finset.range 6, ∑ k ∈ U'.filter (fun k => qOf T0 k_split k = 6 * u + sk), f k := by
  rw [Finset.sum_coe_sort U' (fun k => if cOf T0 k_split k = u then f k else 0)]
  have hrhs : (∑ sk ∈ Finset.range 6,
      ∑ k ∈ U'.filter (fun k => qOf T0 k_split k = 6 * u + sk), f k) =
      ∑ k ∈ U', ∑ sk ∈ Finset.range 6, if qOf T0 k_split k = 6 * u + sk then f k else 0 := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold cOf
  by_cases hdiv : qOf T0 k_split k / 6 = u
  · rw [ite_eq_left hdiv]
    have hsk_lt : qOf T0 k_split k % 6 < 6 := Nat.mod_lt _ (by decide)
    have hsk_eq : ∀ sk ∈ Finset.range 6,
        (qOf T0 k_split k = 6 * u + sk) ↔ (sk = qOf T0 k_split k % 6) := by
      intro sk hsk; rw [Finset.mem_range] at hsk; omega
    have hsum : (∑ sk ∈ Finset.range 6, if qOf T0 k_split k = 6 * u + sk then f k else 0) =
        ∑ sk ∈ Finset.range 6, if sk = qOf T0 k_split k % 6 then f k else 0 :=
      Finset.sum_congr rfl fun sk hsk => by rw [if_congr (hsk_eq sk hsk) rfl rfl]
    rw [hsum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hsk_lt)]
  · rw [ite_eq_right hdiv]
    symm
    refine Finset.sum_eq_zero fun sk hsk => ?_
    rw [Finset.mem_range] at hsk
    rw [ite_eq_right (by omega)]

/-- Clean part of `(B0_inv (R' - marginal)) k`. -/
noncomputable def uClean (C : CellRealBounds) (T0 T A B k_split k : ℕ) : ℝ :=
  let U' := U_good T0 T A B k_split
  let a_s := aShell C T0 T A B k_split
  (btD C T0 T A B k_split k / a_s k) * resClean C T0 T A B k_split k -
    if T - k ∈ U' then
      (btO C T0 T A B k_split k / a_s (T - k)) * resClean C T0 T A B k_split (T - k)
    else 0

/-- Error part of `(B0_inv (R' - marginal)) k`. -/
noncomputable def uErr (C : CellRealBounds) (T0 T A B k_split : ℕ) (R' : ℕ → ℝ) (k : ℕ) : ℝ :=
  let U' := U_good T0 T A B k_split
  let a_s := aShell C T0 T A B k_split
  (btD C T0 T A B k_split k / a_s k) * errTrue T0 k_split R' k -
    if T - k ∈ U' then
      (btO C T0 T A B k_split k / a_s (T - k)) * errTrue T0 k_split R' (T - k)
    else 0

lemma B0_inv_dR_eq (C : CellRealBounds) {T0 T A B k_split : ℕ} (R' : ℕ → ℝ)
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (p : U_good T0 T A B k_split) :
    let U' := U_good T0 T A B k_split
    let dR : U' → ℝ := fun j =>
      R' j.1 - marginal (binTuples T0 T A B k_split) (binWeight C T0 T A B k_split) j.1
    partialBlock2x2InvLinear T U' (dB0 C T0 T A B k_split) (cB0 C T0 T A B k_split) dR p =
      uClean C T0 T A B k_split p.1 + uErr C T0 T A B k_split R' p.1 := by
  intro U' dR
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB0 := (B0_inv_nonzero_and_apply C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi).2.2 dR p
  rw [hB0]
  dsimp only [dR, uClean, uErr]
  rw [resClean_add_errTrue C R' hT0_12 hB_hi hT_lo p.2]
  by_cases hTk : T - p.1 ∈ U'
  · rw [dite_eq_left hTk, ite_eq_left hTk, ite_eq_left hTk, resClean_add_errTrue C R' hT0_12 hB_hi hT_lo hTk]
    field_simp [hT0_pos.ne']
    ring
  · rw [dite_eq_right hTk, ite_eq_right hTk, ite_eq_right hTk]
    field_simp [hT0_pos.ne']
    ring

lemma uClean_uErr_pointwise_bounds (C : CellRealBounds) {T0 T A B k_split k : ℕ}
    {R R' : ℕ → ℝ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000)
    (hpeel_shift : ∀ j ∈ U_good T0 T A B k_split,
      0 ≤ R j - R' j ∧ (j : ℝ) * (R j - R' j) ≤ 250 / (T0 : ℝ))
    (hkU : k ∈ U_good T0 T A B k_split) :
    let q := qOf T0 k_split k
    let i := cOf T0 k_split k
    let U' := U_good T0 T A B k_split
    let a_s := aShell C T0 T A B k_split
    C.ur_lo q ≤ uClean C T0 T A B k_split k ∧
    uClean C T0 T A B k_split k ≤ C.ur_hi q ∧
    |uErr C T0 T A B k_split R' k| ≤ C.E_v i ∧
    C.c2_lo q ≤ (if T - k ∈ U' then -(a_s k * btO C T0 T A B k_split k *
      resClean C T0 T A B k_split (T - k) / a_s (T - k)) else 0) ∧
    (if T - k ∈ U' then -(a_s k * btO C T0 T A B k_split k *
      resClean C T0 T A B k_split (T - k) / a_s (T - k)) else 0) ≤ C.c2_hi q ∧
    |a_s k * uErr C T0 T A B k_split R' k| ≤ C.ea_f q := by
  intro q i U' a_s
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hq : q < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hkI.2
  have hi : i < 118 := cOf_lt_118 hT0_12 hB_hi hks_lo hkI.2
  have hsk : q % 6 < 6 := Nat.mod_lt q (by decide)
  have hq_eq : 6 * i + q % 6 = q := by unfold i cOf; omega
  have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU
  have hbt := bt_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU
  have hres := resClean_pointwise_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU
  have herr_k : |errTrue T0 k_split R' k| ≤ ErrFQ q := by
    have h1 := errTrue_abs_le hT0 hA_lo hB_hi hks_lo hks_hi hR_band1 hR_band2 (hpeel_shift k hkU) hkU
    unfold errTrue
    have hrew : (T0 : ℝ) * R' k - RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ))) =
        ((T0 : ℝ) * R k - RstarQ q (clampB q ((k : ℝ) / (T0 : ℝ)))) - (T0 : ℝ) * (R k - R' k) := by ring
    rw [hrew]
    exact le_trans (abs_sub _ _) h1
  have hbt_nn := C.hbt_nn q hq
  have ha_lo_pos : (0 : ℝ) < C.a_lo q := by linarith [(C.ha_lo_bounds q hq).1]
  have ha_pos : (0 : ℝ) < a_s k := by linarith [ha.2.2.1]
  have hbtD_nn : 0 ≤ btD C T0 T A B k_split k := le_trans hbt_nn.1 hbt.1
  have hbtO_nn : 0 ≤ btO C T0 T A B k_split k := le_trans hbt_nn.2.2.2.1 hbt.2.2.1
  have herr_term1 : |(btD C T0 T A B k_split k / a_s k) * errTrue T0 k_split R' k| ≤
      C.bt_d_hi q * ErrFQ q / C.a_lo q := by
    rw [abs_mul, abs_div, abs_of_nonneg hbtD_nn, abs_of_pos ha_pos]
    have h1 : btD C T0 T A B k_split k / a_s k ≤ C.bt_d_hi q / C.a_lo q :=
      div_le_div₀ (le_trans hbt_nn.1 hbt_nn.2.1) hbt.2.1 ha_lo_pos ha.1
    have h2 : |errTrue T0 k_split R' k| ≤ ErrFQ q := herr_k
    have hmul := mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg (le_trans hbt_nn.1 hbt_nn.2.1) ha_lo_pos.le)
    linarith [show C.bt_d_hi q / C.a_lo q * ErrFQ q = C.bt_d_hi q * ErrFQ q / C.a_lo q by ring]
  have herr_term1_a : |btD C T0 T A B k_split k * errTrue T0 k_split R' k| ≤ C.bt_d_hi q * ErrFQ q := by
    rw [abs_mul, abs_of_nonneg hbtD_nn]
    exact mul_le_mul hbt.2.1 herr_k (abs_nonneg _) (le_trans hbt_nn.1 hbt_nn.2.1)
  have has_uErr_rew : a_s k * uErr C T0 T A B k_split R' k =
      btD C T0 T A B k_split k * errTrue T0 k_split R' k -
        if T - k ∈ U' then
          a_s k * (btO C T0 T A B k_split k / a_s (T - k)) * errTrue T0 k_split R' (T - k)
        else 0 := by
    dsimp only [a_s] at ha_pos
    dsimp only [uErr, U', a_s]
    by_cases hTk : T - k ∈ U_good T0 T A B k_split
    · rw [ite_eq_left hTk, ite_eq_left hTk]; field_simp [ha_pos.ne']
    · rw [ite_eq_right hTk, ite_eq_right hTk]; field_simp [ha_pos.ne']; ring
  by_cases hhasP : hasPartnerCond C.tL_num C.tR_num q
  · by_cases hTkU : T - k ∈ U'
    · have ⟨_, hisP, hne0, _⟩ := partner_props_of_mem C hT0_12 hA_lo hA_hi hB_lo hB_hi
        hks_lo hks_hi hT_lo hT_hi hkU hTkU
      have hmask := qOf_regOf'_mem_regMask hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
        hT_lo hT_hi C.htL_lo C.ht_le hkU
      have hresp := resClean_pointwise_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hTkU
      have hap := aShell_partner_eq C hT0_12 hA_lo hB_hi hks_lo hks_hi hT_lo hkU
      have herr_p : |errTrue T0 k_split R' (T - k)| ≤ ErrFQ (qOf T0 k_split (T - k)) := by
        have h1 := errTrue_abs_le hT0 hA_lo hB_hi hks_lo hks_hi hR_band1 hR_band2
          (hpeel_shift (T - k) hTkU) hTkU
        unfold errTrue
        have hrew : (T0 : ℝ) * R' (T - k) - RstarQ (qOf T0 k_split (T - k))
              (clampB (qOf T0 k_split (T - k)) (((T - k : ℕ) : ℝ) / (T0 : ℝ))) =
            ((T0 : ℝ) * R (T - k) - RstarQ (qOf T0 k_split (T - k))
              (clampB (qOf T0 k_split (T - k)) (((T - k : ℕ) : ℝ) / (T0 : ℝ)))) -
              (T0 : ℝ) * (R (T - k) - R' (T - k)) := by ring
        rw [hrew]
        exact le_trans (abs_sub _ _) h1
      have hur := C.hur_with_partner q hq hhasP (btD C T0 T A B k_split k) (btO C T0 T A B k_split k)
        (resClean C T0 T A B k_split k) (a_s k)
        hbt.1 hbt.2.1 hbt.2.2.1 hbt.2.2.2 hres.1 hres.2.1 ha.1 ha.2.1
        (resClean C T0 T A B k_split (T - k)) (a_s (T - k))
        (Or.inr ⟨qOf T0 k_split (T - k), hisP, hresp.1, hresp.2.1, hap⟩)
      have hc2 := C.hc2_with_partner q hq hhasP (regOf' T0 T A B k_split k) hmask hne0
        (qOf T0 k_split (T - k)) hisP (btO C T0 T A B k_split k) (resClean C T0 T A B k_split (T - k))
        hbt.2.2.1 hbt.2.2.2 hresp.1 hresp.2.1
      have hEv := (C.hE_v_with_partner i hi (q % 6) hsk (by rwa [hq_eq])).2
        (qOf T0 k_split (T - k)) (by rwa [hq_eq])
      rw [hq_eq] at hEv
      have hea := (C.hea_f_with_partner q hq hhasP).2 (regOf' T0 T A B k_split k) hmask hne0
        (qOf T0 k_split (T - k)) hisP
      have hap_pos : (0 : ℝ) < C.brM (partnerRegOf q) (qOf T0 k_split (T - k)) := by
        linarith [(C.hbrM_bounds (partnerRegOf q) (qOf T0 k_split (T - k)) hisP.2.2.1).1]
      have herr_term2 : |(btO C T0 T A B k_split k / a_s (T - k)) * errTrue T0 k_split R' (T - k)| ≤
          C.bt_o_hi q * ErrFQ (qOf T0 k_split (T - k)) / C.brM (partnerRegOf q) (qOf T0 k_split (T - k)) := by
        dsimp only [a_s]
        rw [hap, abs_mul, abs_div, abs_of_nonneg hbtO_nn, abs_of_pos hap_pos]
        have h1 : btO C T0 T A B k_split k / C.brM (partnerRegOf q) (qOf T0 k_split (T - k)) ≤
            C.bt_o_hi q / C.brM (partnerRegOf q) (qOf T0 k_split (T - k)) :=
          div_le_div_of_nonneg_right hbt.2.2.2 hap_pos.le
        have hmul := mul_le_mul h1 herr_p (abs_nonneg _)
          (div_nonneg (le_trans hbt_nn.2.2.2.1 hbt_nn.2.2.2.2.1) hap_pos.le)
        linarith [show C.bt_o_hi q / C.brM (partnerRegOf q) (qOf T0 k_split (T - k)) *
            ErrFQ (qOf T0 k_split (T - k)) =
            C.bt_o_hi q * ErrFQ (qOf T0 k_split (T - k)) / C.brM (partnerRegOf q) (qOf T0 k_split (T - k)) by ring]
      have huClean_eq : uClean C T0 T A B k_split k =
          btD C T0 T A B k_split k * resClean C T0 T A B k_split k / a_s k -
          btO C T0 T A B k_split k * resClean C T0 T A B k_split (T - k) / a_s (T - k) := by
        dsimp only [uClean]; rw [ite_eq_left hTkU]; ring
      refine ⟨by rw [huClean_eq]; exact hur.1, by rw [huClean_eq]; exact hur.2, ?_, ?_, ?_, ?_⟩
      · dsimp only [uErr]; rw [ite_eq_left hTkU]
        exact le_trans (abs_sub _ _) (by linarith only [herr_term1, herr_term2, hEv])
      · rw [ite_eq_left hTkU]; dsimp only [a_s]; rw [hap]; exact hc2.1
      · rw [ite_eq_left hTkU]; dsimp only [a_s]; rw [hap]; exact hc2.2
      · rw [has_uErr_rew, ite_eq_left hTkU]
        have ht2 : |a_s k * (btO C T0 T A B k_split k / a_s (T - k)) * errTrue T0 k_split R' (T - k)| ≤
            C.brM (regOf' T0 T A B k_split k) q * C.bt_o_hi q * ErrFQ (qOf T0 k_split (T - k)) /
              C.brM (partnerRegOf q) (qOf T0 k_split (T - k)) := by
          have hrew : a_s k * (btO C T0 T A B k_split k / a_s (T - k)) * errTrue T0 k_split R' (T - k) =
              a_s k * ((btO C T0 T A B k_split k / a_s (T - k)) * errTrue T0 k_split R' (T - k)) := by ring
          rw [hrew, abs_mul, abs_of_pos ha_pos]
          have hmul := mul_le_mul_of_nonneg_left herr_term2 ha_pos.le
          have hrew2 : a_s k * (C.bt_o_hi q * ErrFQ (qOf T0 k_split (T - k)) /
              C.brM (partnerRegOf q) (qOf T0 k_split (T - k))) =
              C.brM (regOf' T0 T A B k_split k) q * C.bt_o_hi q * ErrFQ (qOf T0 k_split (T - k)) /
              C.brM (partnerRegOf q) (qOf T0 k_split (T - k)) := by
            dsimp only [a_s, aShell, q]; ring
          linarith only [hmul, hrew2]
        exact le_trans (abs_sub _ _) (by linarith only [herr_term1_a, ht2, hea])
    · have ⟨hns, _⟩ := no_partner_props_of_not_mem C hT0_12 hA_lo hA_hi hB_lo hB_hi
        hks_lo hks_hi hT_lo hT_hi hkU hTkU
      have hur := C.hur_with_partner q hq hhasP (btD C T0 T A B k_split k) (btO C T0 T A B k_split k)
        (resClean C T0 T A B k_split k) (a_s k)
        hbt.1 hbt.2.1 hbt.2.2.1 hbt.2.2.2 hres.1 hres.2.1 ha.1 ha.2.1 0 1 (Or.inl ⟨rfl, rfl⟩)
      have hc2 := C.hc2_zero_if_not_strict q hq hhasP hns
      have hEv := (C.hE_v_with_partner i hi (q % 6) hsk (by rwa [hq_eq])).1
      rw [hq_eq] at hEv
      have hea := (C.hea_f_with_partner q hq hhasP).1
      have huClean_eq : uClean C T0 T A B k_split k =
          btD C T0 T A B k_split k * resClean C T0 T A B k_split k / a_s k -
          btO C T0 T A B k_split k * 0 / 1 := by
        dsimp only [uClean]; rw [ite_eq_right hTkU]; ring
      refine ⟨by rw [huClean_eq]; exact hur.1, by rw [huClean_eq]; exact hur.2, ?_, ?_, ?_, ?_⟩
      · dsimp only [uErr]; rw [ite_eq_right hTkU, sub_zero]; exact le_trans herr_term1 hEv
      · rw [ite_eq_right hTkU]; exact hc2.1
      · rw [ite_eq_right hTkU]; exact hc2.2
      · rw [has_uErr_rew, ite_eq_right hTkU, sub_zero]; exact le_trans herr_term1_a hea
  · have hnotTk : T - k ∉ U' := fun hTkU =>
      hhasP (partner_props_of_mem C hT0_12 hA_lo hA_hi hB_lo hB_hi
        hks_lo hks_hi hT_lo hT_hi hkU hTkU).1
    have hur := C.hur_no_partner q hq hhasP (btD C T0 T A B k_split k)
      (resClean C T0 T A B k_split k) (a_s k)
      hbt.1 hbt.2.1 hres.1 hres.2.1 ha.1 ha.2.1
    have hc2 := C.hc2_no_partner q hq hhasP
    have hEv := C.hE_v_no_partner i hi (q % 6) hsk (by rwa [hq_eq])
    rw [hq_eq] at hEv
    have hea := C.hea_f_no_partner q hq hhasP
    have huClean_eq : uClean C T0 T A B k_split k =
        btD C T0 T A B k_split k * resClean C T0 T A B k_split k / a_s k := by
      dsimp only [uClean]; rw [ite_eq_right hnotTk, sub_zero]; ring
    refine ⟨by rw [huClean_eq]; exact hur.1, by rw [huClean_eq]; exact hur.2, ?_, ?_, ?_, ?_⟩
    · dsimp only [uErr]; rw [ite_eq_right hnotTk, sub_zero]; exact le_trans herr_term1 hEv
    · rw [ite_eq_right hnotTk, hc2.1]
    · rw [ite_eq_right hnotTk, hc2.2]
    · rw [has_uErr_rew, ite_eq_right hnotTk, sub_zero]; exact le_trans herr_term1_a hea

lemma coarse_uClean_uErr_bounds (C : CellRealBounds) {T0 T A B k_split u : ℕ}
    {R R' : ℕ → ℝ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000)
    (hpeel_shift : ∀ j ∈ U_good T0 T A B k_split,
      0 ≤ R j - R' j ∧ (j : ℝ) * (R j - R' j) ≤ 250 / (T0 : ℝ))
    (hu : u < 118) :
    let U' := U_good T0 T A B k_split
    let a_s := aShell C T0 T A B k_split
    C.ura_lo u - 1 / 10 ^ 9 ≤
      (1 / (T0 : ℝ)) * ∑ p : U', (if cOf T0 k_split p.1 = u then a_s p.1 * uClean C T0 T A B k_split p.1 else 0) ∧
    (1 / (T0 : ℝ)) * ∑ p : U', (if cOf T0 k_split p.1 = u then a_s p.1 * uClean C T0 T A B k_split p.1 else 0) ≤
      C.ura_hi u + 1 / 10 ^ 9 ∧
    |(1 / (T0 : ℝ)) * ∑ p : U', (if cOf T0 k_split p.1 = u then a_s p.1 * uErr C T0 T A B k_split R' p.1 else 0)| ≤
      C.E_a u + 1 / 10 ^ 9 := by
  intro U' a_s
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT0_24 : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hfine_card : ∀ q < 708,
      let Sq := U'.filter (fun k => qOf T0 k_split k = q)
      (1 / 1200 : ℝ) - 1600 / (T0 : ℝ) ≤ (Sq.card : ℝ) / (T0 : ℝ) ∧
      (Sq.card : ℝ) / (T0 : ℝ) ≤ (1 / 1200 : ℝ) + 400 / (T0 : ℝ) := by
    intro q hq Sq
    have hc := qOf_bin_card_bounds (T := T) hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hq
    have hhf_lo : (T0 : ℝ) / 1200 ≤ (hf T0 : ℝ) := by
      unfold hf; have h1 : T0 ≤ 1200 * (T0 / 1200 + 2) := by omega
      have h2 : (T0 : ℝ) ≤ 1200 * ((T0 / 1200 + 2 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hhf_hi : (hf T0 : ℝ) ≤ (T0 : ℝ) / 1200 + 2 := by
      unfold hf; have h1 : 1200 * (T0 / 1200) ≤ T0 := Nat.mul_div_le T0 1200
      have h2 : 1200 * ((T0 / 1200 : ℕ) : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast h1
      push_cast; linarith
    constructor
    · have h1 : (hf T0 : ℝ) - 1500 ≤ (Sq.card : ℝ) := by
        have hhc : hf T0 - 1500 ≤ Sq.card := hc.1
        have : hf T0 ≤ Sq.card + 1500 := by omega
        have hR : (hf T0 : ℝ) ≤ (Sq.card : ℝ) + 1500 := by exact_mod_cast this
        linarith
      rw [le_div_iff₀ hT0_pos]
      have e : ((1 / 1200 : ℝ) - 1600 / (T0 : ℝ)) * (T0 : ℝ) = (T0 : ℝ) / 1200 - 1600 := by
        field_simp [hT0_pos.ne']
      rw [e]; linarith
    · have h1 : (Sq.card : ℝ) ≤ (hf T0 : ℝ) + 300 := by exact_mod_cast hc.2
      rw [div_le_iff₀ hT0_pos]
      have e : ((1 / 1200 : ℝ) + 400 / (T0 : ℝ)) * (T0 : ℝ) = (T0 : ℝ) / 1200 + 400 := by
        field_simp [hT0_pos.ne']
      rw [e]; linarith
  -- Per fine bin `q = 6 * u + sk`, bound the `uClean` and `uErr` sums.
  have hfine_clean : ∀ sk < 6,
      let q := 6 * u + sk
      let Sq := U'.filter (fun k => qOf T0 k_split k = q)
      let bdm := (C.bt_d_lo q + C.bt_d_hi q) / 2
      let bdr := (C.bt_d_hi q - C.bt_d_lo q) / 2
      let res_abs := max |C.res_lo q| |C.res_hi q|
      (1 / 1200 : ℝ) * (bdm * C.res_avg_lo q - bdr * res_abs + C.c2_lo q) - 1 / (6 * 10 ^ 9) ≤
        (1 / (T0 : ℝ)) * ∑ k ∈ Sq, a_s k * uClean C T0 T A B k_split k ∧
      (1 / (T0 : ℝ)) * ∑ k ∈ Sq, a_s k * uClean C T0 T A B k_split k ≤
        (1 / 1200 : ℝ) * (bdm * C.res_avg_hi q + bdr * res_abs + C.c2_hi q) + 1 / (6 * 10 ^ 9) := by
    intro sk hsk q Sq bdm bdr res_abs
    have hq : q < 708 := by omega
    have havg := resClean_bin_avg_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hq
    have hcard := hfine_card q hq
    have hbt_nn := C.hbt_nn q hq
    have hbdm_nn : 0 ≤ bdm := by dsimp only [bdm]; linarith
    have hbdm_le : bdm ≤ 100 := by dsimp only [bdm]; linarith
    have hbdr_nn : 0 ≤ bdr := by dsimp only [bdr]; linarith
    have hbdr_le : bdr ≤ 100 := by dsimp only [bdr]; linarith
    have hres_abs_nn : 0 ≤ res_abs := le_trans (abs_nonneg _) (le_max_left _ _)
    have hres_abs_le : res_abs ≤ 1000 := max_le (C.hres_abs_le q hq).1 (C.hres_abs_le q hq).2.1
    have hc2_abs := C.hc2_abs_le q hq
    have hpt : ∀ k ∈ Sq,
        bdm * resClean C T0 T A B k_split k - bdr * res_abs + C.c2_lo q ≤
          a_s k * uClean C T0 T A B k_split k ∧
        a_s k * uClean C T0 T A B k_split k ≤
          bdm * resClean C T0 T A B k_split k + bdr * res_abs + C.c2_hi q := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkU, hqk⟩
      have ha_pos : (0 : ℝ) < a_s k := by
        linarith [(aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU).2.2.1]
      have hbt := bt_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU
      have hres := resClean_pointwise_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU
      have hpu := uClean_uErr_pointwise_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
        hT_lo hT_hi hR_band1 hR_band2 hpeel_shift hkU
      rw [hqk] at hbt hres hpu
      have hrew : a_s k * uClean C T0 T A B k_split k =
          bdm * resClean C T0 T A B k_split k +
          (btD C T0 T A B k_split k - bdm) * resClean C T0 T A B k_split k +
          (if T - k ∈ U' then -(a_s k * btO C T0 T A B k_split k *
            resClean C T0 T A B k_split (T - k) / a_s (T - k)) else 0) := by
        dsimp only [a_s] at ha_pos
        dsimp only [uClean, U', a_s]
        by_cases hTk : T - k ∈ U_good T0 T A B k_split
        · rw [ite_eq_left hTk, ite_eq_left hTk]; field_simp [ha_pos.ne']; ring
        · rw [ite_eq_right hTk, ite_eq_right hTk]; field_simp [ha_pos.ne']; ring
      have hdiff_bd : |(btD C T0 T A B k_split k - bdm) * resClean C T0 T A B k_split k| ≤ bdr * res_abs := by
        rw [abs_mul]
        have h1 : |btD C T0 T A B k_split k - bdm| ≤ bdr := by
          rw [abs_le]; dsimp only [bdm, bdr]; constructor <;> linarith [hbt.1, hbt.2.1]
        have h2 : |resClean C T0 T A B k_split k| ≤ res_abs := by
          rw [abs_le]
          have hlo1 : -res_abs ≤ C.res_lo q := by
            have := neg_le_of_abs_le (le_max_left |C.res_lo q| |C.res_hi q|); linarith
          have hhi1 : C.res_hi q ≤ res_abs :=
            le_trans (le_abs_self _) (le_max_right |C.res_lo q| |C.res_hi q|)
          exact ⟨by linarith [hres.1], by linarith [hres.2.1]⟩
        exact mul_le_mul h1 h2 (abs_nonneg _) hbdr_nn
      have hda := abs_le.mp hdiff_bd
      rw [hrew]
      exact ⟨by linarith [hda.1, hpu.2.2.2.1], by linarith [hda.2, hpu.2.2.2.2.1]⟩
    have hcard_close : |(Sq.card : ℝ) / (T0 : ℝ) - 1 / 1200| ≤ 1600 / (T0 : ℝ) := by
      have h400 : (400 : ℝ) / (T0 : ℝ) ≤ 1600 / (T0 : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hT0_pos.le
      rw [abs_le]; exact ⟨by linarith only [hcard.1], by linarith only [hcard.2, h400]⟩
    have htiny : 100 * (1 / 10 ^ 12 : ℝ) + (1600 / (T0 : ℝ)) * (100 * 1000 + 10 ^ 6) ≤
        1 / (6 * 10 ^ 9 : ℝ) := by
      have h1 : (1600 / (T0 : ℝ)) * (100 * 1000 + 10 ^ 6) ≤ 1 / 10 ^ 12 := by
        have hrew : (1600 / (T0 : ℝ)) * (100 * 1000 + 10 ^ 6) = (176 * 10 ^ 7 : ℝ) / (T0 : ℝ) := by ring
        rw [hrew, div_le_iff₀ hT0_pos]; linarith
      linarith
    constructor
    · have hsum := Finset.sum_le_sum fun k hk => (hpt k hk).1
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (T0 : ℝ))
      have hrew : (1 / (T0 : ℝ)) *
          (bdm * ∑ k ∈ Sq, resClean C T0 T A B k_split k - (Sq.card : ℝ) * (bdr * res_abs) +
            (Sq.card : ℝ) * C.c2_lo q) =
          bdm * ((1 / (T0 : ℝ)) * ∑ k ∈ Sq, resClean C T0 T A B k_split k) +
          ((Sq.card : ℝ) / (T0 : ℝ)) * (C.c2_lo q - bdr * res_abs) := by ring
      rw [hrew] at hmul
      have h1 : bdm * ((1 / 1200 : ℝ) * C.res_avg_lo q - 1 / 10 ^ 12) ≤
          bdm * ((1 / (T0 : ℝ)) * ∑ k ∈ Sq, resClean C T0 T A B k_split k) :=
        mul_le_mul_of_nonneg_left havg.1 hbdm_nn
      have h2 : |((Sq.card : ℝ) / (T0 : ℝ) - 1 / 1200) * (C.c2_lo q - bdr * res_abs)| ≤
          (1600 / (T0 : ℝ)) * (100 * 1000 + 10 ^ 6) := by
        rw [abs_mul]
        have hval : |C.c2_lo q - bdr * res_abs| ≤ 100 * 1000 + 10 ^ 6 := by
          have hsub := abs_sub (C.c2_lo q) (bdr * res_abs)
          rw [abs_of_nonneg (mul_nonneg hbdr_nn hres_abs_nn)] at hsub
          have hmul_br : bdr * res_abs ≤ 100 * 1000 :=
            mul_le_mul hbdr_le hres_abs_le hres_abs_nn (by norm_num)
          linarith only [hsub, hc2_abs.1, hmul_br]
        exact mul_le_mul hcard_close hval (abs_nonneg _) (by positivity)
      have h2' := (abs_le.mp h2).1
      have hbdm_err : bdm * (1 / 10 ^ 12 : ℝ) ≤ 100 * (1 / 10 ^ 12 : ℝ) :=
        mul_le_mul_of_nonneg_right hbdm_le (by positivity)
      linarith only [hmul, h1, h2', hbdm_err, htiny]
    · have hsum := Finset.sum_le_sum fun k hk => (hpt k hk).2
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (T0 : ℝ))
      have hrew : (1 / (T0 : ℝ)) *
          (bdm * ∑ k ∈ Sq, resClean C T0 T A B k_split k + (Sq.card : ℝ) * (bdr * res_abs) +
            (Sq.card : ℝ) * C.c2_hi q) =
          bdm * ((1 / (T0 : ℝ)) * ∑ k ∈ Sq, resClean C T0 T A B k_split k) +
          ((Sq.card : ℝ) / (T0 : ℝ)) * (C.c2_hi q + bdr * res_abs) := by ring
      rw [hrew] at hmul
      have h1 : bdm * ((1 / (T0 : ℝ)) * ∑ k ∈ Sq, resClean C T0 T A B k_split k) ≤
          bdm * ((1 / 1200 : ℝ) * C.res_avg_hi q + 1 / 10 ^ 12) :=
        mul_le_mul_of_nonneg_left havg.2 hbdm_nn
      have h2 : |((Sq.card : ℝ) / (T0 : ℝ) - 1 / 1200) * (C.c2_hi q + bdr * res_abs)| ≤
          (1600 / (T0 : ℝ)) * (100 * 1000 + 10 ^ 6) := by
        rw [abs_mul]
        have hval : |C.c2_hi q + bdr * res_abs| ≤ 100 * 1000 + 10 ^ 6 := by
          have hadd := abs_add_le (C.c2_hi q) (bdr * res_abs)
          rw [abs_of_nonneg (mul_nonneg hbdr_nn hres_abs_nn)] at hadd
          have hmul_br : bdr * res_abs ≤ 100 * 1000 :=
            mul_le_mul hbdr_le hres_abs_le hres_abs_nn (by norm_num)
          linarith only [hadd, hc2_abs.2, hmul_br]
        exact mul_le_mul hcard_close hval (abs_nonneg _) (by positivity)
      have h2' := (abs_le.mp h2).2
      have hbdm_err : bdm * (1 / 10 ^ 12 : ℝ) ≤ 100 * (1 / 10 ^ 12 : ℝ) :=
        mul_le_mul_of_nonneg_right hbdm_le (by positivity)
      linarith only [hmul, h1, h2', hbdm_err, htiny]
  have hura := C.hura_bounds u hu
  have hEa := C.hE_a_sum u hu
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [U']
    rw [sum_coarse_eq_sum_fine (f := fun k => a_s k * uClean C T0 T A B k_split k), Finset.mul_sum]
    have hsum := Finset.sum_le_sum fun sk hsk => (hfine_clean sk (Finset.mem_range.mp hsk)).1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum
    have h6 : ((6 : ℕ) : ℝ) * (1 / (6 * 10 ^ 9 : ℝ)) = 1 / 10 ^ 9 := by norm_num
    rw [h6] at hsum
    linarith only [hsum, hura.1]
  · dsimp only [U']
    rw [sum_coarse_eq_sum_fine (f := fun k => a_s k * uClean C T0 T A B k_split k), Finset.mul_sum]
    have hsum := Finset.sum_le_sum fun sk hsk => (hfine_clean sk (Finset.mem_range.mp hsk)).2
    have hRhs : ∑ sk ∈ Finset.range 6, (1 / 1200 : ℝ) *
        ((C.bt_d_lo (6 * u + sk) + C.bt_d_hi (6 * u + sk)) / 2 * C.res_avg_hi (6 * u + sk) +
          (C.bt_d_hi (6 * u + sk) - C.bt_d_lo (6 * u + sk)) / 2 *
            max |C.res_lo (6 * u + sk)| |C.res_hi (6 * u + sk)| +
          C.c2_hi (6 * u + sk)) =
        (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6,
        ((C.bt_d_lo (6 * u + sk) + C.bt_d_hi (6 * u + sk)) / 2 * C.res_avg_hi (6 * u + sk) +
          (C.bt_d_hi (6 * u + sk) - C.bt_d_lo (6 * u + sk)) / 2 *
            max |C.res_lo (6 * u + sk)| |C.res_hi (6 * u + sk)| +
          C.c2_hi (6 * u + sk)) := (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_add_distrib, hRhs, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum
    have h6 : ((6 : ℕ) : ℝ) * (1 / (6 * 10 ^ 9 : ℝ)) = 1 / 10 ^ 9 := by norm_num
    rw [h6] at hsum
    dsimp only [U'] at hsum
    linarith only [hsum, hura.2]
  · dsimp only [U']
    rw [sum_coarse_eq_sum_fine (f := fun k => a_s k * uErr C T0 T A B k_split R' k), Finset.mul_sum]
    have htri := Finset.abs_sum_le_sum_abs (fun sk => (1 / (T0 : ℝ)) *
      ∑ k ∈ U'.filter (fun k => qOf T0 k_split k = 6 * u + sk), a_s k * uErr C T0 T A B k_split R' k)
      (Finset.range 6)
    have hterm : ∀ sk ∈ Finset.range 6,
        |(1 / (T0 : ℝ)) * ∑ k ∈ U'.filter (fun k => qOf T0 k_split k = 6 * u + sk),
            a_s k * uErr C T0 T A B k_split R' k| ≤
          (1 / 1200 : ℝ) * C.ea_f (6 * u + sk) + 1 / (6 * 10 ^ 9 : ℝ) := by
      intro sk hsk
      have hq : 6 * u + sk < 708 := by have := Finset.mem_range.mp hsk; omega
      have hcard := (hfine_card (6 * u + sk) hq).2
      have hea_le := C.hea_f_le (6 * u + sk) hq
      have hea_nn : 0 ≤ C.ea_f (6 * u + sk) := by
        have hbt_nn := C.hbt_nn (6 * u + sk) hq
        have hErr_nn : 0 ≤ ErrFQ (6 * u + sk) := by
          unfold ErrFQ losF
          have hq0 : (0 : ℝ) ≤ ((6 * u + sk : ℕ) : ℝ) := Nat.cast_nonneg _
          split_ifs with h348
          · have hq347 : ((6 * u + sk : ℕ) : ℝ) ≤ 347 := by exact_mod_cast (by omega : 6 * u + sk ≤ 347)
            have h1 : (0 : ℝ) < (72 + ((6 * u + sk : ℕ) : ℝ)) / 1200 := by linarith
            have h2 : (0 : ℝ) < 1 - (72 + ((6 * u + sk : ℕ) : ℝ)) / 1200 := by linarith
            positivity
          · have h1 : (0 : ℝ) < (72 + ((6 * u + sk : ℕ) : ℝ)) / 1200 := by linarith
            positivity
        by_cases hp : hasPartnerCond C.tL_num C.tR_num (6 * u + sk)
        · exact le_trans (mul_nonneg (le_trans hbt_nn.1 hbt_nn.2.1) hErr_nn)
            (C.hea_f_with_partner (6 * u + sk) hq hp).1
        · exact le_trans (mul_nonneg (le_trans hbt_nn.1 hbt_nn.2.1) hErr_nn)
            (C.hea_f_no_partner (6 * u + sk) hq hp)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T0 : ℝ))]
      calc (1 / (T0 : ℝ)) * |∑ k ∈ U'.filter (fun k => qOf T0 k_split k = 6 * u + sk),
              a_s k * uErr C T0 T A B k_split R' k|
          ≤ (1 / (T0 : ℝ)) * ∑ k ∈ U'.filter (fun k => qOf T0 k_split k = 6 * u + sk),
              |a_s k * uErr C T0 T A B k_split R' k| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (T0 : ℝ)) * ∑ _k ∈ U'.filter (fun k => qOf T0 k_split k = 6 * u + sk),
              C.ea_f (6 * u + sk) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => by
              rcases Finset.mem_filter.mp hk with ⟨hkU, hqk⟩
              have hpu := (uClean_uErr_pointwise_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
                hT_lo hT_hi hR_band1 hR_band2 hpeel_shift hkU).2.2.2.2.2
              rwa [hqk] at hpu) (by positivity)
        _ = ((U'.filter (fun k => qOf T0 k_split k = 6 * u + sk)).card : ℝ) / (T0 : ℝ) *
              C.ea_f (6 * u + sk) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((1 / 1200 : ℝ) + 400 / (T0 : ℝ)) * C.ea_f (6 * u + sk) :=
            mul_le_mul_of_nonneg_right hcard hea_nn
        _ ≤ (1 / 1200 : ℝ) * C.ea_f (6 * u + sk) + 1 / (6 * 10 ^ 9 : ℝ) := by
            have h1 : (400 / (T0 : ℝ)) * C.ea_f (6 * u + sk) ≤ 1 / (6 * 10 ^ 9 : ℝ) := by
              have h2 : (400 / (T0 : ℝ)) * C.ea_f (6 * u + sk) ≤ (400 / (T0 : ℝ)) * 10 ^ 5 :=
                mul_le_mul_of_nonneg_left hea_le (by positivity)
              have h3 : (400 / (T0 : ℝ)) * 10 ^ 5 ≤ 1 / (6 * 10 ^ 9 : ℝ) := by
                have e : (400 / (T0 : ℝ)) * 10 ^ 5 = (4 * 10 ^ 7 : ℝ) / (T0 : ℝ) := by ring
                rw [e, div_le_iff₀ hT0_pos]; linarith
              linarith
            linarith
    have hsum := le_trans htri (Finset.sum_le_sum hterm)
    have hRhs : ∑ sk ∈ Finset.range 6, (1 / 1200 : ℝ) * C.ea_f (6 * u + sk) =
        (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, C.ea_f (6 * u + sk) := (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_add_distrib, hRhs, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum
    have h6 : ((6 : ℕ) : ℝ) * (1 / (6 * 10 ^ 9 : ℝ)) = 1 / 10 ^ 9 := by norm_num
    rw [h6] at hsum
    dsimp only [U'] at hsum
    linarith only [hsum, hEa]

/-- Preconditioned RHS bound: `|(A_op (R' - marginal)) p| ≤ C.b_tot (cOf p)`. -/
theorem rhs_bin_bound (C : CellRealBounds) {T0 T A B k_split : ℕ} {R R' : ℕ → ℝ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000)
    (hpeel_shift : ∀ j ∈ U_good T0 T A B k_split,
      0 ≤ R j - R' j ∧ (j : ℝ) * (R j - R' j) ≤ 250 / (T0 : ℝ))
    (p : U_good T0 T A B k_split) :
    let U' := U_good T0 T A B k_split
    let a_s := aShell C T0 T A B k_split
    let B0_inv := partialBlock2x2InvLinear T U' (dB0 C T0 T A B k_split) (cB0 C T0 T A B k_split)
    let R_op := coarseKernelLinear T0 U' (cOf T0 k_split) a_s C.R_mat
    let A_op := (LinearMap.id + R_op).comp B0_inv
    let dR : U' → ℝ := fun j =>
      R' j.1 - marginal (binTuples T0 T A B k_split) (binWeight C T0 T A B k_split) j.1
    |(A_op dR) p| ≤ C.b_tot (cOf T0 k_split p.1) := by
  intro U' a_s B0_inv R_op A_op dR
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hpI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp p.2).1
  set q := qOf T0 k_split p.1
  set i := cOf T0 k_split p.1
  have hi : i < 118 := cOf_lt_118 hT0_12 hB_hi hks_lo hpI.2
  have hsk : q % 6 < 6 := Nat.mod_lt q (by decide)
  have hq_eq : 6 * i + q % 6 = q := by dsimp only [i, q, cOf]; omega
  have hB0_eq : ∀ x : U', B0_inv dR x = uClean C T0 T A B k_split x.1 + uErr C T0 T A B k_split R' x.1 :=
    fun x => B0_inv_dR_eq C R' hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi x
  -- Decompose `(R_op (B0_inv dR)) p` into coarse bins `u ∈ range 118`.
  have hgroup : ∀ f : U' → ℝ,
      ∑ x : U', f x = ∑ u ∈ Finset.range 118, ∑ x : U', if cOf T0 k_split x.1 = u then f x else 0 := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hxu : cOf T0 k_split x.1 < 118 :=
      cOf_lt_118 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp x.2).1).2
    rw [Finset.sum_ite_eq (Finset.range 118) (cOf T0 k_split x.1) (fun _ => f x),
      ite_eq_left (Finset.mem_range.mpr hxu)]
  set Sc : ℕ → ℝ := fun u =>
    (1 / (T0 : ℝ)) * ∑ x : U', (if cOf T0 k_split x.1 = u then a_s x.1 * uClean C T0 T A B k_split x.1 else 0)
  set Se : ℕ → ℝ := fun u =>
    (1 / (T0 : ℝ)) * ∑ x : U', (if cOf T0 k_split x.1 = u then a_s x.1 * uErr C T0 T A B k_split R' x.1 else 0)
  have hA_eq : (A_op dR) p =
      (uClean C T0 T A B k_split p.1 + ∑ u ∈ Finset.range 118, C.R_mat i u * Sc u) +
      (uErr C T0 T A B k_split R' p.1 + ∑ u ∈ Finset.range 118, C.R_mat i u * Se u) := by
    have h1 : (A_op dR) p = B0_inv dR p + (R_op (B0_inv dR)) p := rfl
    rw [h1, hB0_eq p]
    have hR : (R_op (B0_inv dR)) p =
        (∑ u ∈ Finset.range 118, C.R_mat i u * Sc u) +
        (∑ u ∈ Finset.range 118, C.R_mat i u * Se u) := by
      dsimp only [R_op, coarseKernelLinear, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hgroup, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [Sc, Se]
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hB0_eq x]
      split_ifs with hxu
      · rw [hxu]; ring
      · simp
    rw [hR]; ring
  have hpu := uClean_uErr_pointwise_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
    hT_lo hT_hi hR_band1 hR_band2 hpeel_shift p.2
  have hRclean_lo :
      (∑ u ∈ Finset.range 118, min (C.R_mat i u * C.ura_lo u) (C.R_mat i u * C.ura_hi u)) -
        (118 * 50 : ℝ) / 10 ^ 9 ≤ ∑ u ∈ Finset.range 118, C.R_mat i u * Sc u := by
    have hterm : ∀ u ∈ Finset.range 118,
        min (C.R_mat i u * C.ura_lo u) (C.R_mat i u * C.ura_hi u) - 50 / 10 ^ 9 ≤
          C.R_mat i u * Sc u := by
      intro u hu
      have hu' := Finset.mem_range.mp hu
      have hc := coarse_uClean_uErr_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
        hT_lo hT_hi hR_band1 hR_band2 hpeel_shift hu'
      have hRbd := C.hR_mat_le i hi u hu'
      by_cases hr : 0 ≤ C.R_mat i u
      · have hRle : C.R_mat i u ≤ 50 := (abs_le.mp hRbd).2
        have h1 : C.R_mat i u * (C.ura_lo u - 1 / 10 ^ 9) ≤ C.R_mat i u * Sc u :=
          mul_le_mul_of_nonneg_left hc.1 hr
        have h2 : min (C.R_mat i u * C.ura_lo u) (C.R_mat i u * C.ura_hi u) ≤ C.R_mat i u * C.ura_lo u :=
          min_le_left _ _
        nlinarith
      · push Not at hr
        have hRge : -50 ≤ C.R_mat i u := (abs_le.mp hRbd).1
        have h1 : C.R_mat i u * (C.ura_hi u + 1 / 10 ^ 9) ≤ C.R_mat i u * Sc u :=
          mul_le_mul_of_nonpos_left hc.2.1 hr.le
        have h2 : min (C.R_mat i u * C.ura_lo u) (C.R_mat i u * C.ura_hi u) ≤ C.R_mat i u * C.ura_hi u :=
          min_le_right _ _
        nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have e : ((118 : ℕ) : ℝ) * (50 / 10 ^ 9 : ℝ) = (118 * 50 : ℝ) / 10 ^ 9 := by norm_num
    linarith only [hsum, e]
  have hRclean_hi :
      ∑ u ∈ Finset.range 118, C.R_mat i u * Sc u ≤
        (∑ u ∈ Finset.range 118, max (C.R_mat i u * C.ura_lo u) (C.R_mat i u * C.ura_hi u)) +
          (118 * 50 : ℝ) / 10 ^ 9 := by
    have hterm : ∀ u ∈ Finset.range 118,
        C.R_mat i u * Sc u ≤
          max (C.R_mat i u * C.ura_lo u) (C.R_mat i u * C.ura_hi u) + 50 / 10 ^ 9 := by
      intro u hu
      have hu' := Finset.mem_range.mp hu
      have hc := coarse_uClean_uErr_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
        hT_lo hT_hi hR_band1 hR_band2 hpeel_shift hu'
      have hRbd := C.hR_mat_le i hi u hu'
      by_cases hr : 0 ≤ C.R_mat i u
      · have hRle : C.R_mat i u ≤ 50 := (abs_le.mp hRbd).2
        have h1 : C.R_mat i u * Sc u ≤ C.R_mat i u * (C.ura_hi u + 1 / 10 ^ 9) :=
          mul_le_mul_of_nonneg_left hc.2.1 hr
        have h2 : C.R_mat i u * C.ura_hi u ≤ max (C.R_mat i u * C.ura_lo u) (C.R_mat i u * C.ura_hi u) :=
          le_max_right _ _
        nlinarith
      · push Not at hr
        have hRge : -50 ≤ C.R_mat i u := (abs_le.mp hRbd).1
        have h1 : C.R_mat i u * Sc u ≤ C.R_mat i u * (C.ura_lo u - 1 / 10 ^ 9) :=
          mul_le_mul_of_nonpos_left hc.1 hr.le
        have h2 : C.R_mat i u * C.ura_lo u ≤ max (C.R_mat i u * C.ura_lo u) (C.R_mat i u * C.ura_hi u) :=
          le_max_left _ _
        nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have e : ((118 : ℕ) : ℝ) * (50 / 10 ^ 9 : ℝ) = (118 * 50 : ℝ) / 10 ^ 9 := by norm_num
    linarith only [hsum, e]
  have hRerr_abs :
      |∑ u ∈ Finset.range 118, C.R_mat i u * Se u| ≤
        (∑ u ∈ Finset.range 118, |C.R_mat i u| * C.E_a u) + (118 * 50 : ℝ) / 10 ^ 9 := by
    calc |∑ u ∈ Finset.range 118, C.R_mat i u * Se u|
        ≤ ∑ u ∈ Finset.range 118, |C.R_mat i u * Se u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ Finset.range 118, (|C.R_mat i u| * C.E_a u + 50 / 10 ^ 9) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu' := Finset.mem_range.mp hu
          have hc := (coarse_uClean_uErr_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
            hT_lo hT_hi hR_band1 hR_band2 hpeel_shift hu').2.2
          have hRbd := C.hR_mat_le i hi u hu'
          rw [abs_mul]
          have h1 : |C.R_mat i u| * |Se u| ≤ |C.R_mat i u| * (C.E_a u + 1 / 10 ^ 9) :=
            mul_le_mul_of_nonneg_left hc (abs_nonneg _)
          nlinarith [abs_nonneg (C.R_mat i u)]
      _ = (∑ u ∈ Finset.range 118, |C.R_mat i u| * C.E_a u) + (118 * 50 : ℝ) / 10 ^ 9 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
  have hclean_abs :
      |uClean C T0 T A B k_split p.1 + ∑ u ∈ Finset.range 118, C.R_mat i u * Sc u| ≤
        max |C.ur_lo q + ∑ u ∈ Finset.range 118, min (C.R_mat i u * C.ura_lo u) (C.R_mat i u * C.ura_hi u)|
            |C.ur_hi q + ∑ u ∈ Finset.range 118, max (C.R_mat i u * C.ura_lo u) (C.R_mat i u * C.ura_hi u)| +
          (118 * 50 : ℝ) / 10 ^ 9 := by
    set L0 := C.ur_lo q + ∑ u ∈ Finset.range 118, min (C.R_mat i u * C.ura_lo u) (C.R_mat i u * C.ura_hi u)
    set U0 := C.ur_hi q + ∑ u ∈ Finset.range 118, max (C.R_mat i u * C.ura_lo u) (C.R_mat i u * C.ura_hi u)
    rw [abs_le]
    have hL1 : -max |L0| |U0| ≤ L0 := by
      have := neg_le_of_abs_le (le_max_left |L0| |U0|); linarith
    have hU1 : U0 ≤ max |L0| |U0| := le_trans (le_abs_self _) (le_max_right |L0| |U0|)
    exact ⟨by linarith only [hpu.1, hRclean_lo, hL1], by linarith only [hpu.2.1, hRclean_hi, hU1]⟩
  have hbtot := C.hb_tot i hi (q % 6) hsk
  rw [hq_eq] at hbtot
  have hslack : (118 * 50 : ℝ) / 10 ^ 9 + (118 * 50 : ℝ) / 10 ^ 9 ≤ 1 / 10000 := by norm_num
  rw [hA_eq]
  have htri1 := abs_add_le
    (uClean C T0 T A B k_split p.1 + ∑ u ∈ Finset.range 118, C.R_mat i u * Sc u)
    (uErr C T0 T A B k_split R' p.1 + ∑ u ∈ Finset.range 118, C.R_mat i u * Se u)
  have htri2 := abs_add_le
    (uErr C T0 T A B k_split R' p.1)
    (∑ u ∈ Finset.range 118, C.R_mat i u * Se u)
  linarith only [htri1, htri2, hclean_abs, hpu.2.2.1, hRerr_abs, hbtot, hslack]



/-! ### Section 5: Fredholm Contraction Bound -/

/-- Cleaned off-diagonal kernel agreeing with `F_ker_raw` outside `E_bad k` and set to
`C.blo (qOf k) (qOf l)` on `E_bad k` so that it lies in `[blo, bhi]` everywhere on `U' × U'`. -/
noncomputable def F_ker_clean (C : CellRealBounds) (T0 T A B k_split k l : ℕ) : ℝ :=
  if l ∈ E_bad T0 T A B k_split k then C.blo (qOf T0 k_split k) (qOf T0 k_split l)
  else F_ker_raw C T0 T A B k_split k l

lemma F_ker_clean_bounds (C : CellRealBounds) {T0 T A B k_split k l : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hkU : k ∈ U_good T0 T A B k_split) (hlU : l ∈ U_good T0 T A B k_split) :
    let qk := qOf T0 k_split k
    let ql := qOf T0 k_split l
    C.blo qk ql ≤ F_ker_clean C T0 T A B k_split k l ∧
    F_ker_clean C T0 T A B k_split k l ≤ C.bhi qk ql ∧
    |F_ker_clean C T0 T A B k_split k l| ≤ 1000 := by
  intro qk ql
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hqk : qk < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1).2
  have hql : ql < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hlU).1).2
  have hb := C.hblo_le_bhi qk hqk ql hql
  unfold F_ker_clean
  split_ifs with hbad
  · exact ⟨le_rfl, hb.1, hb.2.1⟩
  · have hraw := F_ker_raw_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU hlU hbad
    refine ⟨hraw.1, hraw.2, ?_⟩
    have h1 := (abs_le.mp hb.2.1).1
    have h2 := (abs_le.mp hb.2.2).2
    dsimp only [qk, ql] at h1 h2 hraw
    exact abs_le.mpr ⟨by linarith only [h1, hraw.1], by linarith only [h2, hraw.2]⟩

private lemma F_ker_raw_abs_le (C : CellRealBounds) {T0 T A B k_split k l : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hkU : k ∈ U_good T0 T A B k_split) (hlU : l ∈ U_good T0 T A B k_split) :
    |F_ker_raw C T0 T A B k_split k l| ≤ 210000 := by
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  set U' := U_good T0 T A B k_split
  set a_s := aShell C T0 T A B k_split
  have hqk : qOf T0 k_split k < 708 :=
    qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1).2
  have hbt := bt_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU
  have hbt_nn := C.hbt_nn (qOf T0 k_split k) hqk
  have hH2_bd : ∀ p ∈ U', 0 ≤ H2_actual T0 T U' a_s p l ∧ H2_actual T0 T U' a_s p l ≤ 35 := by
    intro p _
    unfold H2_actual
    split_ifs with h
    · have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi h.2.1
      exact ⟨by linarith [ha.2.2.1], ha.2.2.2⟩
    · exact ⟨le_rfl, by norm_num⟩
  have hH34_bd : ∀ p ∈ U', 0 ≤ H34_actual T0 T U' a_s p l ∧ H34_actual T0 T U' a_s p l ≤ 1000 := by
    intro p hpU
    have hp := H34_actual_in_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hpU hlU
    have hcp : cOf T0 k_split p < 118 :=
      cOf_lt_118 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hpU).1).2
    have hcl : cOf T0 k_split l < 118 :=
      cOf_lt_118 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hlU).1).2
    have hnn := C.hH34_nn (cOf T0 k_split p) hcp (cOf T0 k_split l) hcl
    exact ⟨le_trans hnn.1 hp.1, le_trans hp.2 hnn.2⟩
  have h1 := hH2_bd k hkU
  have h2 := hH34_bd k hkU
  have hbd_nn : 0 ≤ btD C T0 T A B k_split k := le_trans hbt_nn.1 hbt.1
  have hbd_le : btD C T0 T A B k_split k ≤ 100 := le_trans hbt.2.1 hbt_nn.2.2.1
  have hbo_nn : 0 ≤ btO C T0 T A B k_split k := le_trans hbt_nn.2.2.2.1 hbt.2.2.1
  have hbo_le : btO C T0 T A B k_split k ≤ 100 := le_trans hbt.2.2.2 hbt_nn.2.2.2.2.2
  have ht1 : 0 ≤ btD C T0 T A B k_split k * (H2_actual T0 T U' a_s k l + H34_actual T0 T U' a_s k l) ∧
      btD C T0 T A B k_split k * (H2_actual T0 T U' a_s k l + H34_actual T0 T U' a_s k l) ≤ 105000 :=
    ⟨mul_nonneg hbd_nn (by linarith), by nlinarith⟩
  unfold F_ker_raw
  dsimp only [U', a_s] at ht1 ⊢
  split_ifs with hTk
  · have h3 := hH2_bd (T - k) hTk
    have h4 := hH34_bd (T - k) hTk
    have ht2 : 0 ≤ btO C T0 T A B k_split k * (H2_actual T0 T U' a_s (T - k) l + H34_actual T0 T U' a_s (T - k) l) ∧
        btO C T0 T A B k_split k * (H2_actual T0 T U' a_s (T - k) l + H34_actual T0 T U' a_s (T - k) l) ≤ 105000 :=
      ⟨mul_nonneg hbo_nn (by linarith), by nlinarith⟩
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [sub_zero, abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Cleaned off-diagonal operator `(F_op_clean x) k = (1 / T0) * ∑ l : U', F_ker_clean k l * a_s l * x l`. -/
noncomputable def F_op_clean (C : CellRealBounds) (T0 T A B k_split : ℕ) :
    (U_good T0 T A B k_split → ℝ) →ₗ[ℝ] (U_good T0 T A B k_split → ℝ) where
  toFun x k :=
    (1 / (T0 : ℝ)) * ∑ l : U_good T0 T A B k_split,
      F_ker_clean C T0 T A B k_split k.1 l.1 * aShell C T0 T A B k_split l.1 * x l
  map_add' x y := by
    ext k; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring

/-- Pointwise bound `|B0_inv (M_op v) k - (v k + F_op_clean v k)| ≤ 10^(-9) * C_sc`. -/
theorem B0_inv_M_op_err_bound (C : CellRealBounds) {T0 T A B k_split : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (v : U_good T0 T A B k_split → ℝ) {C_sc : ℝ} (hC_nn : 0 ≤ C_sc)
    (hv : ∀ l : U_good T0 T A B k_split, |v l| ≤ C_sc)
    (k : U_good T0 T A B k_split) :
    let U' := U_good T0 T A B k_split
    let M_op := tupleGramLinear (binTuples T0 T A B k_split) (binWeight C T0 T A B k_split) U'
    let B0_inv := partialBlock2x2InvLinear T U' (dB0 C T0 T A B k_split) (cB0 C T0 T A B k_split)
    |B0_inv (M_op v) k - (v k + F_op_clean C T0 T A B k_split v k)| ≤ (1 / 10 ^ 9 : ℝ) * C_sc := by
  intro U' M_op B0_inv
  set a_s := aShell C T0 T A B k_split
  set B0 := partialBlock2x2Linear T U' (dB0 C T0 T A B k_split) (cB0 C T0 T A B k_split)
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT0_ge : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hle_T : ∀ p ∈ U', p ≤ T := by
    intro p hp
    have hpB := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hp).1).2
    have := le_trans (Nat.mul_le_mul_right T0 C.htL_lo) hT_lo
    omega
  have hB0_props := B0_inv_nonzero_and_apply C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi
  have hB0_left_inv : B0_inv (B0 v) = v := by
    have hcomp := partialBlock2x2InvLinear_comp T U' hle_T
      (dB0 C T0 T A B k_split) (cB0 C T0 T A B k_split) hB0_props.1 hB0_props.2.1
    exact congrFun (congrArg DFunLike.coe hcomp) v
  set fallVec : U' → ℝ := fun p => fallingDiag C T0 T A B k_split p.1 * v p
  set offVec : U' → ℝ := fun p =>
    ∑ l : U', (if l.1 ≠ p.1 ∧ l.1 ≠ T - p.1 then
      (a_s p.1 * a_s l.1 / (T0 : ℝ) ^ 2) *
        (H2_actual T0 T U' a_s p.1 l.1 + H34_actual T0 T U' a_s p.1 l.1) else 0) * v l
  -- Exact decomposition `M_op v = B0 v + fallVec + offVec`.
  have hM_eq : M_op v = B0 v + fallVec + offVec := by
    funext p
    simp only [Pi.add_apply]
    have hΩ : ∀ t ∈ binTuples T0 T A B k_split, (∀ s ∈ t.1, s ∈ U') ∧ t.2 ∈ U' := by
      intro t ht
      rcases mem_ordStrictTuples.mp ht with ⟨hfinU, _, _, _, _, hl⟩
      have hmem := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2
      exact ⟨fun s hs => (Finset.mem_filter.mp (hmem s hs)).1, hfinU⟩
    have hM_sum : M_op v p =
        ∑ l : U', (∑ t ∈ binTuples T0 T A B k_split,
          (tupleCount t p.1 : ℝ) * (tupleCount t l.1 : ℝ) * binWeight C T0 T A B k_split t) * v l := by
      dsimp only [M_op, tupleGramLinear, LinearMap.coe_mk, AddHom.coe_mk]
      rw [tupleGram_eq_sum_matrix hΩ, ← Finset.sum_coe_sort U']
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [extendByZero, dite_eq_left l.2]
    rw [hM_sum]
    have hp_ne_Tp : p.1 ≠ T - p.1 := by
      have hpP := U_good_props p.2
      have hT75 := le_trans (Nat.mul_le_mul_right T0 C.htL_lo) hT_lo
      omega
    have hsplit_term : ∀ l : U',
        (∑ t ∈ binTuples T0 T A B k_split,
          (tupleCount t p.1 : ℝ) * (tupleCount t l.1 : ℝ) * binWeight C T0 T A B k_split t) * v l =
        (if l = p then (dB0 C T0 T A B k_split p.1 + fallingDiag C T0 T A B k_split p.1) * v l else 0) +
        (if l.1 = T - p.1 then cB0 C T0 T A B k_split p.1 * v l else 0) +
        (if l.1 ≠ p.1 ∧ l.1 ≠ T - p.1 then
          (a_s p.1 * a_s l.1 / (T0 : ℝ) ^ 2) *
            (H2_actual T0 T U' a_s p.1 l.1 + H34_actual T0 T U' a_s p.1 l.1) else 0) * v l := by
      intro l
      by_cases hlp : l = p
      · subst hlp
        rw [ite_eq_left rfl, ite_eq_right hp_ne_Tp, ite_eq_right (by tauto), zero_mul, add_zero, add_zero]
        rw [tupleGram_diag_bin_eq C l.2]
        rfl
      · have hlp1 : l.1 ≠ p.1 := fun h => hlp (Subtype.ext h)
        by_cases hlTp : l.1 = T - p.1
        · rw [ite_eq_right hlp, ite_eq_left hlTp, ite_eq_right (by tauto), zero_add, zero_mul, add_zero]
          have hTpU : T - p.1 ∈ U' := hlTp ▸ l.2
          rw [hlTp, tupleGram_partner_bin_eq C hT0_12 hA_lo hB_hi hT_lo p.2 hTpU]
          rfl
        · rw [ite_eq_right hlp, ite_eq_right hlTp, ite_eq_left ⟨hlp1, hlTp⟩, zero_add, zero_add]
          rw [tupleGram_offdiag_bin_eq C hT0_12 hB_hi hT_lo p.2 l.2 hlp1.symm hlTp]
    simp_rw [hsplit_term]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hdiag_sum :
        (∑ l : U', if l = p then (dB0 C T0 T A B k_split p.1 + fallingDiag C T0 T A B k_split p.1) * v l else 0) =
        dB0 C T0 T A B k_split p.1 * v p + fallingDiag C T0 T A B k_split p.1 * v p := by
      rw [Finset.sum_ite_eq' Finset.univ p, ite_eq_left (Finset.mem_univ p)]
      ring
    have hpart_sum :
        (∑ l : U', if l.1 = T - p.1 then cB0 C T0 T A B k_split p.1 * v l else 0) =
        if h : T - p.1 ∈ U' then cB0 C T0 T A B k_split p.1 * v ⟨T - p.1, h⟩ else 0 := by
      by_cases hTp : T - p.1 ∈ U'
      · rw [dite_eq_left hTp]
        have heq : ∀ l : U', (l.1 = T - p.1) ↔ (l = ⟨T - p.1, hTp⟩) := fun l =>
          ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        have hrew : (∑ l : U', if l.1 = T - p.1 then cB0 C T0 T A B k_split p.1 * v l else 0) =
            ∑ l : U', if l = ⟨T - p.1, hTp⟩ then cB0 C T0 T A B k_split p.1 * v l else 0 :=
          Finset.sum_congr rfl fun l _ => by rw [if_congr (heq l) rfl rfl]
        rw [hrew, Finset.sum_ite_eq' Finset.univ (⟨T - p.1, hTp⟩ : U'), ite_eq_left (Finset.mem_univ _)]
      · rw [dite_eq_right hTp]
        exact Finset.sum_eq_zero fun l _ => ite_eq_right (fun h => hTp (by rw [← h]; exact l.2))
    rw [hdiag_sum, hpart_sum]
    dsimp only [B0, partialBlock2x2Linear, LinearMap.coe_mk, AddHom.coe_mk, fallVec, offVec]
    ring
  -- Apply `B0_inv` to `M_op v = B0 v + fallVec + offVec`.
  have hB0_M : B0_inv (M_op v) k = v k + B0_inv fallVec k + B0_inv offVec k := by
    rw [hM_eq, map_add, map_add, hB0_left_inv]
    rfl
  -- Exact identity for `B0_inv offVec k`.
  have hB0_off : B0_inv offVec k =
      (1 / (T0 : ℝ)) * ∑ l : U',
        (if l.1 ≠ k.1 ∧ l.1 ≠ T - k.1 then F_ker_raw C T0 T A B k_split k.1 l.1 else 0) *
          a_s l.1 * v l := by
    rw [hB0_props.2.2 offVec k]
    have ha_k_pos : 0 < a_s k.1 := by
      have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi k.2
      linarith [ha.2.2.1]
    have hterm1 :
        ((T0 : ℝ) / a_s k.1 * btD C T0 T A B k_split k.1) * offVec k =
        (1 / (T0 : ℝ)) * ∑ l : U',
          (if l.1 ≠ k.1 ∧ l.1 ≠ T - k.1 then
            btD C T0 T A B k_split k.1 *
              (H2_actual T0 T U' a_s k.1 l.1 + H34_actual T0 T U' a_s k.1 l.1) else 0) *
            a_s l.1 * v l := by
      dsimp only [offVec]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs
      · field_simp [hT0_pos.ne', ha_k_pos.ne']
      · ring
    dsimp only [U', a_s] at hterm1 ⊢
    rw [hterm1]
    by_cases hTk : T - k.1 ∈ U_good T0 T A B k_split
    · rw [dite_eq_left hTk]
      have ha_Tk_pos : 0 < a_s (T - k.1) := by
        have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hTk
        linarith [ha.2.2.1]
      have hinv : T - (T - k.1) = k.1 := Nat.sub_sub_self (hle_T k.1 k.2)
      have hterm2 :
          ((T0 : ℝ) / a_s (T - k.1) * btO C T0 T A B k_split k.1) * offVec ⟨T - k.1, hTk⟩ =
          (1 / (T0 : ℝ)) * ∑ l : U',
            (if l.1 ≠ k.1 ∧ l.1 ≠ T - k.1 then
              btO C T0 T A B k_split k.1 *
                (H2_actual T0 T U' a_s (T - k.1) l.1 + H34_actual T0 T U' a_s (T - k.1) l.1) else 0) *
              a_s l.1 * v l := by
        dsimp only [offVec]
        rw [hinv, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hcond : (l.1 ≠ T - k.1 ∧ l.1 ≠ k.1) ↔ (l.1 ≠ k.1 ∧ l.1 ≠ T - k.1) := And.comm
        rw [if_congr hcond rfl rfl]
        split_ifs
        · field_simp [hT0_pos.ne', ha_Tk_pos.ne']
        · ring
      dsimp only [U', a_s] at hterm2
      rw [hterm2, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold F_ker_raw
      dsimp only
      rw [ite_eq_left hTk]
      split_ifs <;> ring
    · rw [dite_eq_right hTk, sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold F_ker_raw
      dsimp only
      rw [ite_eq_right hTk]
      split_ifs <;> ring
  -- Bound `|B0_inv fallVec k| ≤ (1 / 10 ^ 10) * C_sc`.
  have hfall_bd : |B0_inv fallVec k| ≤ (1 / 10 ^ 10 : ℝ) * C_sc := by
    rw [hB0_props.2.2 fallVec k]
    have hqk : qOf T0 k_split k.1 < 708 :=
      qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp k.2).1).2
    have hbt := bt_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi k.2
    have hbt_nn := C.hbt_nn (qOf T0 k_split k.1) hqk
    have hbd_nn : 0 ≤ btD C T0 T A B k_split k.1 := le_trans hbt_nn.1 hbt.1
    have hbd_le : btD C T0 T A B k_split k.1 ≤ 100 := le_trans hbt.2.1 hbt_nn.2.2.1
    have hbo_nn : 0 ≤ btO C T0 T A B k_split k.1 := le_trans hbt_nn.2.2.2.1 hbt.2.2.1
    have hbo_le : btO C T0 T A B k_split k.1 ≤ 100 := le_trans hbt.2.2.2 hbt_nn.2.2.2.2.2
    have hfall_each : ∀ p : U', |fallVec p| ≤ ((10 ^ 8 : ℝ) / (T0 : ℝ) ^ 2) * C_sc := by
      intro p
      have hf := fallingDiag_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi p.2
      dsimp only [fallVec]
      rw [abs_mul, abs_of_nonneg hf.1]
      exact mul_le_mul hf.2 (hv p) (abs_nonneg _) (by positivity)
    have hfac_bd : ∀ (bt : ℝ) (p : U'), 0 ≤ bt → bt ≤ 100 →
        |((T0 : ℝ) / a_s p.1 * bt) * fallVec p| ≤ (10 ^ 11 / (T0 : ℝ)) * C_sc := by
      intro bt p hbt0 hbt100
      have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi p.2
      have ha_pos : (0 : ℝ) < a_s p.1 := by linarith [ha.2.2.1]
      have hdiv_le : (T0 : ℝ) / a_s p.1 * bt ≤ 1000 * (T0 : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ ha_pos]
        nlinarith [ha.2.2.1]
      rw [abs_mul, abs_of_nonneg (mul_nonneg (div_nonneg hT0_pos.le ha_pos.le) hbt0)]
      calc ((T0 : ℝ) / a_s p.1 * bt) * |fallVec p|
          ≤ (1000 * (T0 : ℝ)) * (((10 ^ 8 : ℝ) / (T0 : ℝ) ^ 2) * C_sc) :=
            mul_le_mul hdiv_le (hfall_each p) (abs_nonneg _) (by positivity)
        _ = (10 ^ 11 / (T0 : ℝ)) * C_sc := by field_simp [hT0_pos.ne']; ring
    have h1 := hfac_bd (btD C T0 T A B k_split k.1) k hbd_nn hbd_le
    have h2 : |if h : T - k.1 ∈ U' then
        ((T0 : ℝ) / a_s (T - k.1) * btO C T0 T A B k_split k.1) * fallVec ⟨T - k.1, h⟩ else 0| ≤
        (10 ^ 11 / (T0 : ℝ)) * C_sc := by
      split_ifs with hTk
      · exact hfac_bd (btO C T0 T A B k_split k.1) ⟨T - k.1, hTk⟩ hbo_nn hbo_le
      · rw [abs_zero]; positivity
    have hnum : (2 * 10 ^ 11 : ℝ) / (T0 : ℝ) ≤ 1 / 10 ^ 10 := by
      rw [div_le_div_iff₀ hT0_pos (by norm_num : (0 : ℝ) < 10 ^ 10)]
      nlinarith
    have htri := abs_sub
      (((T0 : ℝ) / a_s k.1 * btD C T0 T A B k_split k.1) * fallVec k)
      (if h : T - k.1 ∈ U' then
        ((T0 : ℝ) / a_s (T - k.1) * btO C T0 T A B k_split k.1) * fallVec ⟨T - k.1, h⟩ else 0)
    have hmul := mul_le_mul_of_nonneg_right hnum hC_nn
    have hadd_eq : (10 ^ 11 / (T0 : ℝ)) * C_sc + (10 ^ 11 / (T0 : ℝ)) * C_sc =
        ((2 * 10 ^ 11 : ℝ) / (T0 : ℝ)) * C_sc := by ring
    dsimp only [U', a_s] at htri h1 h2
    linarith only [htri, h1, h2, hmul, hadd_eq]
  -- Bound `|B0_inv offVec k - F_op_clean v k| ≤ (1 / 10 ^ 10) * C_sc`.
  have hoff_diff_bd : |B0_inv offVec k - F_op_clean C T0 T A B k_split v k| ≤
      (1 / 10 ^ 10 : ℝ) * C_sc := by
    rw [hB0_off]
    dsimp only [F_op_clean, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T0 : ℝ))]
    have hterm : ∀ l : U',
        |(if l.1 ≠ k.1 ∧ l.1 ≠ T - k.1 then F_ker_raw C T0 T A B k_split k.1 l.1 else 0) * a_s l.1 * v l -
          F_ker_clean C T0 T A B k_split k.1 l.1 * a_s l.1 * v l| ≤
        if l.1 ∈ E_bad T0 T A B k_split k.1 then (10 ^ 7 : ℝ) * C_sc else 0 := by
      intro l
      by_cases hbad : l.1 ∈ E_bad T0 T A B k_split k.1
      · rw [ite_eq_left hbad]
        have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi l.2
        have hraw := F_ker_raw_abs_le C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi k.2 l.2
        have hcl := (F_ker_clean_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi k.2 l.2).2.2
        have hdiff_k : |(if l.1 ≠ k.1 ∧ l.1 ≠ T - k.1 then F_ker_raw C T0 T A B k_split k.1 l.1 else 0) -
            F_ker_clean C T0 T A B k_split k.1 l.1| ≤ 211000 := by
          split_ifs
          · linarith [abs_sub (F_ker_raw C T0 T A B k_split k.1 l.1) (F_ker_clean C T0 T A B k_split k.1 l.1)]
          · rw [zero_sub, abs_neg]; linarith
        have hfac : (if l.1 ≠ k.1 ∧ l.1 ≠ T - k.1 then F_ker_raw C T0 T A B k_split k.1 l.1 else 0) *
              a_s l.1 * v l - F_ker_clean C T0 T A B k_split k.1 l.1 * a_s l.1 * v l =
            ((if l.1 ≠ k.1 ∧ l.1 ≠ T - k.1 then F_ker_raw C T0 T A B k_split k.1 l.1 else 0) -
              F_ker_clean C T0 T A B k_split k.1 l.1) * a_s l.1 * v l := by ring
        dsimp only [a_s] at ha ⊢
        rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by linarith [ha.2.2.1] : (0 : ℝ) ≤ aShell C T0 T A B k_split l.1)]
        have h1 : |(if l.1 ≠ k.1 ∧ l.1 ≠ T - k.1 then F_ker_raw C T0 T A B k_split k.1 l.1 else 0) -
            F_ker_clean C T0 T A B k_split k.1 l.1| * aShell C T0 T A B k_split l.1 ≤ 211000 * 35 :=
          mul_le_mul hdiff_k ha.2.2.2 (by linarith [ha.2.2.1]) (by norm_num)
        have h2 := mul_le_mul h1 (hv l) (abs_nonneg _) (by norm_num)
        nlinarith
      · rw [ite_eq_right hbad]
        have hne_k : l.1 ≠ k.1 := fun h => by
          rw [h] at hbad; exact hbad (mem_E_bad_self T0 T A B k_split k.1)
        have hne_Tk : l.1 ≠ T - k.1 := fun h => by
          rw [h] at hbad; exact hbad (mem_E_bad_partner T0 T A B k_split k.1)
        unfold F_ker_clean
        rw [ite_eq_left ⟨hne_k, hne_Tk⟩, ite_eq_right hbad, sub_self, abs_zero]
    have hsum_bad :
        (∑ l : U', if l.1 ∈ E_bad T0 T A B k_split k.1 then (10 ^ 7 : ℝ) * C_sc else 0) ≤
          (10 ^ 7 : ℝ) * ((10 ^ 7 : ℝ) * C_sc) := by
      rw [Finset.sum_coe_sort U' (fun l => if l ∈ E_bad T0 T A B k_split k.1 then (10 ^ 7 : ℝ) * C_sc else 0)]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : U'.filter (fun l => l ∈ E_bad T0 T A B k_split k.1) ⊆ E_bad T0 T A B k_split k.1 :=
        fun x hx => (Finset.mem_filter.mp hx).2
      have hcard : ((U'.filter (fun l => l ∈ E_bad T0 T A B k_split k.1)).card : ℝ) ≤ (10 ^ 7 : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) (E_bad_card_le hA_lo hB_hi)
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hsum_abs := le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun l _ => hterm l) hsum_bad)
    have hdiv_le : (1 / (T0 : ℝ)) * ((10 ^ 7 : ℝ) * ((10 ^ 7 : ℝ) * C_sc)) ≤ (1 / 10 ^ 10 : ℝ) * C_sc := by
      have hnum : (10 ^ 14 : ℝ) / (T0 : ℝ) ≤ 1 / 10 ^ 10 := by
        rw [div_le_div_iff₀ hT0_pos (by norm_num : (0 : ℝ) < 10 ^ 10)]
        nlinarith
      have heq : (1 / (T0 : ℝ)) * ((10 ^ 7 : ℝ) * ((10 ^ 7 : ℝ) * C_sc)) = ((10 ^ 14 : ℝ) / (T0 : ℝ)) * C_sc := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hnum hC_nn
    exact le_trans (mul_le_mul_of_nonneg_left hsum_abs (by positivity)) hdiv_le
  -- Combine `B0_inv fallVec k` and `B0_inv offVec k - F_op_clean v k`.
  have hre : B0_inv (M_op v) k - (v k + F_op_clean C T0 T A B k_split v k) =
      B0_inv fallVec k + (B0_inv offVec k - F_op_clean C T0 T A B k_split v k) := by
    rw [hB0_M]; ring
  rw [hre]
  have htri := abs_add_le (B0_inv fallVec k) (B0_inv offVec k - F_op_clean C T0 T A B k_split v k)
  nlinarith only [htri, hfall_bd, hoff_diff_bd, hC_nn]

/-- Coarse-bin baseline mass `A_act u = (1/T0) * ∑_{p ∈ U', cOf p = u} a_s p` bounds. -/
private lemma coarse_a_sum_bounds (C : CellRealBounds) {T0 T A B k_split u : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hu : u < 118) :
    let U' := U_good T0 T A B k_split
    let a_s := aShell C T0 T A B k_split
    let A_act := (1 / (T0 : ℝ)) * ∑ p : U', if cOf T0 k_split p.1 = u then a_s p.1 else 0
    A_act ≤ C.A_hi u + 1 / 10 ^ 16 ∧
    |A_act - C.A_mid u| ≤ C.A_rad u + 1 / 10 ^ 16 ∧
    0 ≤ C.A_hi u ∧ C.A_hi u ≤ 1 ∧ 0 ≤ C.A_rad u ∧ C.A_rad u ≤ 1 := by
  intro U' a_s A_act
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT0_ge : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hAc := C.hA_c u hu
  set Alo := (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, C.a_lo (6 * u + sk)
  set Ahi := (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, C.a_hi (6 * u + sk)
  have hAlo_bd : 0 ≤ Alo ∧ Alo ≤ 1 := by
    have h1 : 0 ≤ ∑ sk ∈ Finset.range 6, C.a_lo (6 * u + sk) :=
      Finset.sum_nonneg fun sk hsk => by
        have hq : 6 * u + sk < 708 := by have := Finset.mem_range.mp hsk; omega
        linarith [(C.ha_lo_bounds _ hq).1]
    have h2 : ∑ sk ∈ Finset.range 6, C.a_lo (6 * u + sk) ≤ 6 * 35 := by
      calc ∑ sk ∈ Finset.range 6, C.a_lo (6 * u + sk)
          ≤ ∑ _sk ∈ Finset.range 6, (35 : ℝ) := Finset.sum_le_sum fun sk hsk => by
            have hq : 6 * u + sk < 708 := by have := Finset.mem_range.mp hsk; omega
            exact (C.ha_lo_bounds _ hq).2
        _ = 6 * 35 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact ⟨by dsimp only [Alo]; linarith, by dsimp only [Alo]; linarith⟩
  have hAhi_bd : 0 ≤ Ahi ∧ Ahi ≤ 1 := by
    have h1 : 0 ≤ ∑ sk ∈ Finset.range 6, C.a_hi (6 * u + sk) :=
      Finset.sum_nonneg fun sk hsk => by
        have hq : 6 * u + sk < 708 := by have := Finset.mem_range.mp hsk; omega
        linarith [(C.ha_hi_bounds _ hq).1]
    have h2 : ∑ sk ∈ Finset.range 6, C.a_hi (6 * u + sk) ≤ 6 * 35 := by
      calc ∑ sk ∈ Finset.range 6, C.a_hi (6 * u + sk)
          ≤ ∑ _sk ∈ Finset.range 6, (35 : ℝ) := Finset.sum_le_sum fun sk hsk => by
            have hq : 6 * u + sk < 708 := by have := Finset.mem_range.mp hsk; omega
            exact (C.ha_hi_bounds _ hq).2
        _ = 6 * 35 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact ⟨by dsimp only [Ahi]; linarith, by dsimp only [Ahi]; linarith⟩
  have hAlo_le_Ahi : Alo ≤ Ahi := by
    dsimp only [Alo, Ahi]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sk hsk => ?_) (by norm_num)
    have hq : 6 * u + sk < 708 := by have := Finset.mem_range.mp hsk; omega
    have hSq_card := qOf_bin_card_bounds (T := T) hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hq
    have hne : (U'.filter (fun k => qOf T0 k_split k = 6 * u + sk)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hc0 : (U'.filter (fun k => qOf T0 k_split k = 6 * u + sk)).card = 0 := by simp [hemp]
      have h1 := hSq_card.1
      rw [hc0] at h1
      unfold hf at h1; omega
    rcases hne with ⟨k0, hk0⟩
    rcases Finset.mem_filter.mp hk0 with ⟨hk0U, hk0q⟩
    have ha0 := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hk0U
    rw [hk0q] at ha0
    exact le_trans ha0.1 ha0.2.1
  have hA_split : A_act = ∑ sk ∈ Finset.range 6,
      (1 / (T0 : ℝ)) * ∑ k ∈ U'.filter (fun k => qOf T0 k_split k = 6 * u + sk), a_s k := by
    dsimp only [A_act]
    rw [sum_coarse_eq_sum_fine, Finset.mul_sum]
  have hA_lo_hi : Alo - 1 / 10 ^ 16 ≤ A_act ∧ A_act ≤ Ahi + 1 / 10 ^ 16 := by
    rw [hA_split]
    have hfine : ∀ sk ∈ Finset.range 6,
        (1 / 1200 : ℝ) * C.a_lo (6 * u + sk) - 60000 / (T0 : ℝ) ≤
          (1 / (T0 : ℝ)) * ∑ k ∈ U'.filter (fun k => qOf T0 k_split k = 6 * u + sk), a_s k ∧
        (1 / (T0 : ℝ)) * ∑ k ∈ U'.filter (fun k => qOf T0 k_split k = 6 * u + sk), a_s k ≤
          (1 / 1200 : ℝ) * C.a_hi (6 * u + sk) + 60000 / (T0 : ℝ) := by
      intro sk hsk
      have hq : 6 * u + sk < 708 := by have := Finset.mem_range.mp hsk; omega
      set Sq := U'.filter (fun k => qOf T0 k_split k = 6 * u + sk)
      have hSq := qOf_bin_card_bounds (T := T) hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hq
      have hcard_lo : (1 / 1200 : ℝ) - 1600 / (T0 : ℝ) ≤ (Sq.card : ℝ) / (T0 : ℝ) := by
        have h1 : hf T0 - 1500 ≤ Sq.card := hSq.1
        have hnat : T0 ≤ 1200 * (Sq.card + 1600) := by unfold hf at h1; omega
        have hR : (T0 : ℝ) ≤ 1200 * ((Sq.card : ℝ) + 1600) := by exact_mod_cast hnat
        rw [le_div_iff₀ hT0_pos]
        have heq : ((1 / 1200 : ℝ) - 1600 / (T0 : ℝ)) * (T0 : ℝ) = (T0 : ℝ) / 1200 - 1600 := by
          field_simp [hT0_pos.ne']
        rw [heq]; linarith
      have hcard_hi : (Sq.card : ℝ) / (T0 : ℝ) ≤ (1 / 1200 : ℝ) + 400 / (T0 : ℝ) := by
        have h2 : Sq.card ≤ hf T0 + 300 := hSq.2
        have hnat : 1200 * Sq.card ≤ T0 + 1200 * 400 := by unfold hf at h2; omega
        have hR : 1200 * (Sq.card : ℝ) ≤ (T0 : ℝ) + 1200 * 400 := by exact_mod_cast hnat
        rw [div_le_iff₀ hT0_pos]
        have heq : ((1 / 1200 : ℝ) + 400 / (T0 : ℝ)) * (T0 : ℝ) = (T0 : ℝ) / 1200 + 400 := by
          field_simp [hT0_pos.ne']
        rw [heq]; linarith
      have hslo : (Sq.card : ℝ) * C.a_lo (6 * u + sk) ≤ ∑ k ∈ Sq, a_s k := by
        calc (Sq.card : ℝ) * C.a_lo (6 * u + sk)
            = ∑ _k ∈ Sq, C.a_lo (6 * u + sk) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Sq, a_s k := Finset.sum_le_sum fun k hk => by
              rcases Finset.mem_filter.mp hk with ⟨hkU, hkq⟩
              have ha := (aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU).1
              rwa [hkq] at ha
      have hshi : ∑ k ∈ Sq, a_s k ≤ (Sq.card : ℝ) * C.a_hi (6 * u + sk) := by
        calc ∑ k ∈ Sq, a_s k
            ≤ ∑ _k ∈ Sq, C.a_hi (6 * u + sk) := Finset.sum_le_sum fun k hk => by
              rcases Finset.mem_filter.mp hk with ⟨hkU, hkq⟩
              have ha := (aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hkU).2.1
              rwa [hkq] at ha
          _ = (Sq.card : ℝ) * C.a_hi (6 * u + sk) := by simp [Finset.sum_const, nsmul_eq_mul]
      have halo := C.ha_lo_bounds (6 * u + sk) hq
      have hahi := C.ha_hi_bounds (6 * u + sk) hq
      have hrew_l : (1 / (T0 : ℝ)) * ((Sq.card : ℝ) * C.a_lo (6 * u + sk)) =
          ((Sq.card : ℝ) / (T0 : ℝ)) * C.a_lo (6 * u + sk) := by ring
      have hrew_h : (1 / (T0 : ℝ)) * ((Sq.card : ℝ) * C.a_hi (6 * u + sk)) =
          ((Sq.card : ℝ) / (T0 : ℝ)) * C.a_hi (6 * u + sk) := by ring
      have h1 := mul_le_mul_of_nonneg_left hslo (by positivity : (0 : ℝ) ≤ 1 / (T0 : ℝ))
      have h2 := mul_le_mul_of_nonneg_left hshi (by positivity : (0 : ℝ) ≤ 1 / (T0 : ℝ))
      rw [hrew_l] at h1
      rw [hrew_h] at h2
      have hm1 : ((1 / 1200 : ℝ) - 1600 / (T0 : ℝ)) * C.a_lo (6 * u + sk) ≤
          ((Sq.card : ℝ) / (T0 : ℝ)) * C.a_lo (6 * u + sk) :=
        mul_le_mul_of_nonneg_right hcard_lo (by linarith [halo.1])
      have hm2 : ((Sq.card : ℝ) / (T0 : ℝ)) * C.a_hi (6 * u + sk) ≤
          ((1 / 1200 : ℝ) + 400 / (T0 : ℝ)) * C.a_hi (6 * u + sk) :=
        mul_le_mul_of_nonneg_right hcard_hi (by linarith [hahi.1])
      constructor
      · have : 1600 / (T0 : ℝ) * C.a_lo (6 * u + sk) ≤ 60000 / (T0 : ℝ) := by
          have : 1600 * C.a_lo (6 * u + sk) ≤ 60000 := by linarith [halo.2]
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right this hT0_pos.le
        linarith
      · have : 400 / (T0 : ℝ) * C.a_hi (6 * u + sk) ≤ 60000 / (T0 : ℝ) := by
          have : 400 * C.a_hi (6 * u + sk) ≤ 60000 := by linarith [hahi.2]
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right this hT0_pos.le
        linarith
    have h6_slack : 6 * (60000 / (T0 : ℝ)) ≤ 1 / 10 ^ 16 := by
      have hrew : (6 : ℝ) * (60000 / (T0 : ℝ)) = 360000 / (T0 : ℝ) := by ring
      rw [hrew, div_le_div_iff₀ hT0_pos (by norm_num : (0 : ℝ) < 10 ^ 16)]
      linarith
    constructor
    · have hs := Finset.sum_le_sum fun sk hsk => (hfine sk hsk).1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      dsimp only [Alo]
      have h6eq : ((6 : ℕ) : ℝ) * (60000 / (T0 : ℝ)) = 6 * (60000 / (T0 : ℝ)) := by norm_num
      rw [h6eq] at hs; linarith
    · have hs := Finset.sum_le_sum fun sk hsk => (hfine sk hsk).2
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      have hAhi_eq : ∑ sk ∈ Finset.range 6, (1 / 1200 : ℝ) * C.a_hi (6 * u + sk) = Ahi := by
        dsimp only [Ahi]; rw [Finset.mul_sum]
      have h6eq : ((6 : ℕ) : ℝ) * (60000 / (T0 : ℝ)) = 6 * (60000 / (T0 : ℝ)) := by norm_num
      rw [hAhi_eq, h6eq] at hs; linarith
  refine ⟨by rw [hAc.2.2]; exact hA_lo_hi.2, ?_, by rw [hAc.2.2]; exact hAhi_bd.1,
    by rw [hAc.2.2]; exact hAhi_bd.2, by rw [hAc.2.1]; linarith, by rw [hAc.2.1]; linarith⟩
  rw [hAc.1, hAc.2.1, abs_le]
  exact ⟨by linarith [hA_lo_hi.1], by linarith [hA_lo_hi.2]⟩

/-- Inner `dF_m1` coarse-bin bound for a fixed `(u, j)`:
`(1/T0) * ∑_{l ∈ U', cOf l = j} |(1/T0) * ∑_{p ∈ U', cOf p = u} a_s p * (F_ker_clean p l - F_mid u j)| * a_s l
  ≤ C.dF_m1 u j + 1 / 10 ^ 12`. -/
private lemma dF_m1_coarse_bound (C : CellRealBounds) {T0 T A B k_split u j : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hu : u < 118) (hj : j < 118) :
    let U' := U_good T0 T A B k_split
    let a_s := aShell C T0 T A B k_split
    (1 / (T0 : ℝ)) * ∑ l : U',
      (if cOf T0 k_split l.1 = j then
        |(1 / (T0 : ℝ)) * ∑ p : U',
          if cOf T0 k_split p.1 = u then
            a_s p.1 * (F_ker_clean C T0 T A B k_split p.1 l.1 - C.F_mid u j)
          else 0| * a_s l.1
       else 0) ≤ C.dF_m1 u j + 1 / 10 ^ 12 := by
  intro U' a_s
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT0_ge : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hSq_ne : ∀ q < 708, (U'.filter (fun x => qOf T0 k_split x = q)).Nonempty := by
    intro q hq
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h1 := (qOf_bin_card_bounds (T := T) hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hq).1
    have hc0 : (U'.filter (fun x => qOf T0 k_split x = q)).card = 0 := by simp [hemp]
    rw [hc0] at h1
    unfold hf at h1; omega
  have hcard_dev : ∀ q < 708,
      |(U'.filter (fun x => qOf T0 k_split x = q)).card / (T0 : ℝ) - 1 / 1200| ≤ 1600 / (T0 : ℝ) := by
    intro q hq
    have hSq := qOf_bin_card_bounds (T := T) hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hq
    set c := (U'.filter (fun x => qOf T0 k_split x = q)).card
    have h1 : hf T0 - 1500 ≤ c := hSq.1
    have h2 : c ≤ hf T0 + 300 := hSq.2
    have hlo : T0 ≤ 1200 * (c + 1600) := by unfold hf at h1; omega
    have hhi : 1200 * c ≤ T0 + 1200 * 400 := by unfold hf at h2; omega
    have hloR : (T0 : ℝ) ≤ 1200 * ((c : ℝ) + 1600) := by exact_mod_cast hlo
    have hhiR : 1200 * (c : ℝ) ≤ (T0 : ℝ) + 1200 * 400 := by exact_mod_cast hhi
    rw [abs_le]
    constructor
    · have hge : (1 / 1200 : ℝ) - 1600 / (T0 : ℝ) ≤ (c : ℝ) / (T0 : ℝ) := by
        rw [le_div_iff₀ hT0_pos]
        have e1 : ((1 / 1200 : ℝ) - 1600 / (T0 : ℝ)) * (T0 : ℝ) = (T0 : ℝ) / 1200 - 1600 := by
          field_simp [hT0_pos.ne']
        rw [e1]; linarith
      linarith
    · have hle : (c : ℝ) / (T0 : ℝ) ≤ (1 / 1200 : ℝ) + 1600 / (T0 : ℝ) := by
        rw [div_le_iff₀ hT0_pos]
        have e1 : ((1 / 1200 : ℝ) + 1600 / (T0 : ℝ)) * (T0 : ℝ) = (T0 : ℝ) / 1200 + 1600 := by
          field_simp [hT0_pos.ne']
        rw [e1]; linarith
      linarith
  set Sp : ℕ → ℝ := fun l =>
    (1 / (T0 : ℝ)) * ∑ p : U',
      if cOf T0 k_split p.1 = u then
        a_s p.1 * (F_ker_clean C T0 T A B k_split p.1 l - C.F_mid u j)
      else 0
  -- For each `sl < 6`, pick `l_max sl ∈ Sq(6*j+sl)` maximizing `|Sp l|`.
  have hex_max : ∀ sl < 6, ∃ lmax ∈ U'.filter (fun x => qOf T0 k_split x = 6 * j + sl),
      ∀ l ∈ U'.filter (fun x => qOf T0 k_split x = 6 * j + sl), |Sp l| ≤ |Sp lmax| := by
    intro sl hsl
    have hql : 6 * j + sl < 708 := by omega
    exact Finset.exists_max_image _ (fun l => |Sp l|) (hSq_ne (6 * j + sl) hql)
  -- Choose `lmax : ℕ → ℕ` using `Classical.choose` scoped locally.
  let lmax : ℕ → ℕ := fun sl =>
    if h : sl < 6 then Classical.choose (hex_max sl h) else 0
  have hlmax_mem : ∀ sl < 6, lmax sl ∈ U'.filter (fun x => qOf T0 k_split x = 6 * j + sl) := fun sl h => by
    dsimp only [lmax]; rw [dite_eq_left h]; exact (Classical.choose_spec (hex_max sl h)).1
  have hlmax_ge : ∀ sl < 6, ∀ l ∈ U'.filter (fun x => qOf T0 k_split x = 6 * j + sl),
      |Sp l| ≤ |Sp (lmax sl)| := fun sl h => by
    dsimp only [lmax]; rw [dite_eq_left h]; exact (Classical.choose_spec (hex_max sl h)).2
  -- Define `pval sk sl` as the exact fine-bin average over `Sq(6*u+sk)` at `lmax sl`.
  let pval : ℕ → ℕ → ℝ := fun sk sl =>
    let Sq := U'.filter (fun x => qOf T0 k_split x = 6 * u + sk)
    (1 / (Sq.card : ℝ)) * ∑ p ∈ Sq, a_s p * (F_ker_clean C T0 T A B k_split p (lmax sl) - C.F_mid u j)
  have hpval_in : ∀ sk < 6, ∀ sl < 6,
      let qk := 6 * u + sk
      let ql := 6 * j + sl
      let fl := C.blo qk ql - C.F_mid u j
      let fh := C.bhi qk ql - C.F_mid u j
      min (min (C.a_lo qk * fl) (C.a_lo qk * fh)) (min (C.a_hi qk * fl) (C.a_hi qk * fh)) ≤ pval sk sl ∧
      pval sk sl ≤ max (max (C.a_lo qk * fl) (C.a_lo qk * fh)) (max (C.a_hi qk * fl) (C.a_hi qk * fh)) := by
    intro sk hsk sl hsl qk ql fl fh
    have hqk : qk < 708 := by omega
    set Sq := U'.filter (fun x => qOf T0 k_split x = qk)
    have hne := hSq_ne qk hqk
    have hcard_pos : (0 : ℝ) < (Sq.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hne)
    rcases Finset.mem_filter.mp (hlmax_mem sl hsl) with ⟨hlU, hlq⟩
    have hpt : ∀ p ∈ Sq,
        min (min (C.a_lo qk * fl) (C.a_lo qk * fh)) (min (C.a_hi qk * fl) (C.a_hi qk * fh)) ≤
          a_s p * (F_ker_clean C T0 T A B k_split p (lmax sl) - C.F_mid u j) ∧
        a_s p * (F_ker_clean C T0 T A B k_split p (lmax sl) - C.F_mid u j) ≤
          max (max (C.a_lo qk * fl) (C.a_lo qk * fh)) (max (C.a_hi qk * fl) (C.a_hi qk * fh)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpU, hpq⟩
      have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hpU
      have hf := F_ker_clean_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hpU hlU
      rw [hpq] at ha hf
      rw [hlq] at hf
      set xv := a_s p
      set yv := F_ker_clean C T0 T A B k_split p (lmax sl) - C.F_mid u j
      have hxv : C.a_lo qk ≤ xv ∧ xv ≤ C.a_hi qk := ⟨ha.1, ha.2.1⟩
      have hyv : fl ≤ yv ∧ yv ≤ fh := ⟨by linarith [hf.1], by linarith [hf.2.1]⟩
      have hlo_nn : 0 ≤ C.a_lo qk := by linarith [(C.ha_lo_bounds qk hqk).1]
      have hxv_nn : 0 ≤ xv := le_trans hlo_nn hxv.1
      have h1 : xv * fl ≤ xv * yv := mul_le_mul_of_nonneg_left hyv.1 hxv_nn
      have h2 : xv * yv ≤ xv * fh := mul_le_mul_of_nonneg_left hyv.2 hxv_nn
      constructor
      · by_cases hfl : 0 ≤ fl
        · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
            (le_trans (mul_le_mul_of_nonneg_right hxv.1 hfl) h1)
        · push Not at hfl
          exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _))
            (le_trans (mul_le_mul_of_nonpos_right hxv.2 hfl.le) h1)
      · by_cases hfh : 0 ≤ fh
        · exact le_trans h2 (le_trans (mul_le_mul_of_nonneg_right hxv.2 hfh)
            (le_trans (le_max_right _ _) (le_max_right _ _)))
        · push Not at hfh
          exact le_trans h2 (le_trans (mul_le_mul_of_nonpos_right hxv.1 hfh.le)
            (le_trans (le_max_right _ _) (le_max_left _ _)))
    dsimp only [pval]
    have hsum_lo := Finset.sum_le_sum fun p hp => (hpt p hp).1
    have hsum_hi := Finset.sum_le_sum fun p hp => (hpt p hp).2
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lo hsum_hi
    constructor
    · calc _ = (1 / (Sq.card : ℝ)) * ((Sq.card : ℝ) * _) := by field_simp [hcard_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_lo (by positivity)
    · calc _ ≤ (1 / (Sq.card : ℝ)) * ((Sq.card : ℝ) * _) := mul_le_mul_of_nonneg_left hsum_hi (by positivity)
        _ = _ := by field_simp [hcard_pos.ne']
  have hpval_abs : ∀ sk < 6, ∀ sl < 6, |pval sk sl| ≤ 40000 := by
    intro sk hsk sl hsl
    have hqk : 6 * u + sk < 708 := by omega
    set Sq := U'.filter (fun x => qOf T0 k_split x = 6 * u + sk)
    have hcard_pos : (0 : ℝ) < (Sq.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hSq_ne _ hqk))
    rcases Finset.mem_filter.mp (hlmax_mem sl hsl) with ⟨hlU, _⟩
    have hF_bd := C.hF_mid_le u hu j hj
    dsimp only [pval]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (Sq.card : ℝ))]
    have hs : |∑ p ∈ Sq, a_s p * (F_ker_clean C T0 T A B k_split p (lmax sl) - C.F_mid u j)| ≤
        (Sq.card : ℝ) * 40000 := by
      calc |∑ p ∈ Sq, _|
          ≤ ∑ p ∈ Sq, |a_s p * (F_ker_clean C T0 T A B k_split p (lmax sl) - C.F_mid u j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ Sq, (40000 : ℝ) := Finset.sum_le_sum fun p hp => by
            rcases Finset.mem_filter.mp hp with ⟨hpU, _⟩
            have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hpU
            have hf := (F_ker_clean_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hpU hlU).2.2
            dsimp only [a_s] at ha ⊢
            rw [abs_mul, abs_of_nonneg (by linarith [ha.2.2.1])]
            have hsub : |F_ker_clean C T0 T A B k_split p (lmax sl) - C.F_mid u j| ≤ 1050 := by
              linarith [abs_sub (F_ker_clean C T0 T A B k_split p (lmax sl)) (C.F_mid u j)]
            have hmul := mul_le_mul ha.2.2.2 hsub (abs_nonneg _) (by norm_num)
            linarith only [hmul]
        _ = (Sq.card : ℝ) * 40000 := by simp [Finset.sum_const, nsmul_eq_mul]
    calc (1 / (Sq.card : ℝ)) * |∑ p ∈ Sq, _|
        ≤ (1 / (Sq.card : ℝ)) * ((Sq.card : ℝ) * 40000) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 40000 := by field_simp [hcard_pos.ne']
  -- Relate `|Sp (lmax sl)|` to `|(1/1200) * ∑ sk < 6, pval sk sl|`.
  have hSp_lmax : ∀ sl < 6,
      |Sp (lmax sl)| ≤ |(1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, pval sk sl| + 1 / 10 ^ 15 := by
    intro sl hsl
    have hSp_eq : Sp (lmax sl) = ∑ sk ∈ Finset.range 6,
        ((U'.filter (fun x => qOf T0 k_split x = 6 * u + sk)).card / (T0 : ℝ)) * pval sk sl := by
      dsimp only [Sp, U']
      rw [sum_coarse_eq_sum_fine (f := fun p => a_s p * (F_ker_clean C T0 T A B k_split p (lmax sl) - C.F_mid u j)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun sk hsk => ?_
      have hqk : 6 * u + sk < 708 := by have := Finset.mem_range.mp hsk; omega
      have hcard_pos : (0 : ℝ) < ((U'.filter (fun x => qOf T0 k_split x = 6 * u + sk)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hSq_ne _ hqk))
      dsimp only [pval, U'] at hcard_pos ⊢
      field_simp [hT0_pos.ne', hcard_pos.ne']
    rw [hSp_eq]
    have hdiff :
        (∑ sk ∈ Finset.range 6,
          ((U'.filter (fun x => qOf T0 k_split x = 6 * u + sk)).card / (T0 : ℝ)) * pval sk sl) -
        (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, pval sk sl =
        ∑ sk ∈ Finset.range 6,
          (((U'.filter (fun x => qOf T0 k_split x = 6 * u + sk)).card / (T0 : ℝ)) - 1 / 1200) * pval sk sl := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun sk _ => by ring
    have hdiff_bd :
        |∑ sk ∈ Finset.range 6,
          (((U'.filter (fun x => qOf T0 k_split x = 6 * u + sk)).card / (T0 : ℝ)) - 1 / 1200) * pval sk sl| ≤
          1 / 10 ^ 15 := by
      calc |∑ sk ∈ Finset.range 6, _|
          ≤ ∑ sk ∈ Finset.range 6,
              |(((U'.filter (fun x => qOf T0 k_split x = 6 * u + sk)).card / (T0 : ℝ)) - 1 / 1200) * pval sk sl| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _sk ∈ Finset.range 6, ((1600 / (T0 : ℝ)) * 40000) := Finset.sum_le_sum fun sk hsk => by
            have hsk' := Finset.mem_range.mp hsk
            have hqk : 6 * u + sk < 708 := by omega
            rw [abs_mul]
            exact mul_le_mul (hcard_dev _ hqk) (hpval_abs sk hsk' sl hsl) (abs_nonneg _) (by positivity)
        _ = 6 * ((1600 / (T0 : ℝ)) * 40000) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 / 10 ^ 15 := by
            have hrew : (6 : ℝ) * ((1600 / (T0 : ℝ)) * 40000) = 384000000 / (T0 : ℝ) := by ring
            rw [hrew, div_le_div_iff₀ hT0_pos (by norm_num : (0 : ℝ) < 10 ^ 15)]
            linarith
    have htri := abs_add_le ((1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, pval sk sl)
      (∑ sk ∈ Finset.range 6,
        (((U'.filter (fun x => qOf T0 k_split x = 6 * u + sk)).card / (T0 : ℝ)) - 1 / 1200) * pval sk sl)
    have hrew : (∑ sk ∈ Finset.range 6,
          ((U'.filter (fun x => qOf T0 k_split x = 6 * u + sk)).card / (T0 : ℝ)) * pval sk sl) =
        ((1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, pval sk sl) +
        (∑ sk ∈ Finset.range 6,
          (((U'.filter (fun x => qOf T0 k_split x = 6 * u + sk)).card / (T0 : ℝ)) - 1 / 1200) * pval sk sl) := by
      linarith [hdiff]
    rw [hrew]; linarith
  -- Sum over `l` grouped by `sl ∈ range 6` and apply `C.hdF_m1 u hu j hj pval hpval_in`.
  rw [sum_coarse_eq_sum_fine (f := fun l => |Sp l| * a_s l), Finset.mul_sum]
  have hper_sl : ∀ sl ∈ Finset.range 6,
      (1 / (T0 : ℝ)) * ∑ l ∈ U'.filter (fun x => qOf T0 k_split x = 6 * j + sl), |Sp l| * a_s l ≤
        (1 / 1200 : ℝ) * (C.a_hi (6 * j + sl) * |(1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, pval sk sl|) +
          1 / 10 ^ 13 := by
    intro sl hsl
    have hsl' := Finset.mem_range.mp hsl
    have hql : 6 * j + sl < 708 := by omega
    set Sql := U'.filter (fun x => qOf T0 k_split x = 6 * j + sl)
    set M_sl := |(1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, pval sk sl|
    have hM_le : M_sl ≤ 250 := by
      dsimp only [M_sl]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1200)]
      have hs : |∑ sk ∈ Finset.range 6, pval sk sl| ≤ 6 * 40000 := by
        calc |∑ sk ∈ Finset.range 6, pval sk sl|
            ≤ ∑ sk ∈ Finset.range 6, |pval sk sl| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _sk ∈ Finset.range 6, (40000 : ℝ) :=
              Finset.sum_le_sum fun sk hsk => hpval_abs sk (Finset.mem_range.mp hsk) sl hsl'
          _ = 6 * 40000 := by simp [Finset.sum_const, nsmul_eq_mul]
      linarith
    have hM_nn : 0 ≤ M_sl + 1 / 10 ^ 15 := add_nonneg (abs_nonneg _) (by norm_num)
    have hsum_l : ∑ l ∈ Sql, |Sp l| * a_s l ≤ (Sql.card : ℝ) * ((M_sl + 1 / 10 ^ 15) * C.a_hi (6 * j + sl)) := by
      calc ∑ l ∈ Sql, |Sp l| * a_s l
          ≤ ∑ _l ∈ Sql, ((M_sl + 1 / 10 ^ 15) * C.a_hi (6 * j + sl)) := Finset.sum_le_sum fun l hl => by
              rcases Finset.mem_filter.mp hl with ⟨hlU, hlq⟩
              have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hlU
              rw [hlq] at ha
              have hsp := le_trans (hlmax_ge sl hsl' l hl) (hSp_lmax sl hsl')
              dsimp only [a_s] at ha ⊢
              exact mul_le_mul hsp ha.2.1 (by linarith [ha.2.2.1]) hM_nn
        _ = (Sql.card : ℝ) * ((M_sl + 1 / 10 ^ 15) * C.a_hi (6 * j + sl)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_hi : (Sql.card : ℝ) / (T0 : ℝ) ≤ (1 / 1200 : ℝ) + 1600 / (T0 : ℝ) := by
      linarith [(abs_le.mp (hcard_dev _ hql)).2]
    have hahi := C.ha_hi_bounds _ hql
    have h1 := mul_le_mul_of_nonneg_left hsum_l (by positivity : (0 : ℝ) ≤ 1 / (T0 : ℝ))
    have hrew : (1 / (T0 : ℝ)) * ((Sql.card : ℝ) * ((M_sl + 1 / 10 ^ 15) * C.a_hi (6 * j + sl))) =
        ((Sql.card : ℝ) / (T0 : ℝ)) * ((M_sl + 1 / 10 ^ 15) * C.a_hi (6 * j + sl)) := by ring
    rw [hrew] at h1
    have h2 : ((Sql.card : ℝ) / (T0 : ℝ)) * ((M_sl + 1 / 10 ^ 15) * C.a_hi (6 * j + sl)) ≤
        ((1 / 1200 : ℝ) + 1600 / (T0 : ℝ)) * ((M_sl + 1 / 10 ^ 15) * C.a_hi (6 * j + sl)) :=
      mul_le_mul_of_nonneg_right hcard_hi (mul_nonneg hM_nn (by linarith [hahi.1]))
    have hrem : (1 / 1200 : ℝ) * (1 / 10 ^ 15 * C.a_hi (6 * j + sl)) +
        (1600 / (T0 : ℝ)) * ((M_sl + 1 / 10 ^ 15) * C.a_hi (6 * j + sl)) ≤ 1 / 10 ^ 13 := by
      have ha_nn : (0 : ℝ) ≤ C.a_hi (6 * j + sl) := by linarith only [hahi.1]
      have ha_le : C.a_hi (6 * j + sl) ≤ 35 := hahi.2
      have hterm_a : (1 / 1200 : ℝ) * (1 / 10 ^ 15 * C.a_hi (6 * j + sl)) ≤ 1 / (2 * 10 ^ 13) := by
        linarith only [ha_le]
      have hterm_b : (1600 / (T0 : ℝ)) * ((M_sl + 1 / 10 ^ 15) * C.a_hi (6 * j + sl)) ≤ 1 / (2 * 10 ^ 13) := by
        have hM1 : M_sl + 1 / 10 ^ 15 ≤ 251 := by linarith only [hM_le]
        have hM35 : (M_sl + 1 / 10 ^ 15) * C.a_hi (6 * j + sl) ≤ 10000 := by
          have hm := mul_le_mul hM1 ha_le ha_nn (by norm_num : (0 : ℝ) ≤ 251)
          linarith only [hm]
        have hmul : (1600 / (T0 : ℝ)) * ((M_sl + 1 / 10 ^ 15) * C.a_hi (6 * j + sl)) ≤ (1600 / (T0 : ℝ)) * 10000 :=
          mul_le_mul_of_nonneg_left hM35 (div_nonneg (by norm_num) (le_of_lt hT0_pos))
        have hdiv : (1600 / (T0 : ℝ)) * 10000 ≤ 1 / (2 * 10 ^ 13) := by
          have hrew' : (1600 / (T0 : ℝ)) * 10000 = 16000000 / (T0 : ℝ) := by ring
          rw [hrew', div_le_div_iff₀ hT0_pos (by norm_num : (0 : ℝ) < 2 * 10 ^ 13)]
          linarith only [hT0_ge]
        linarith only [hmul, hdiv]
      linarith only [hterm_a, hterm_b]
    have hexp : ((1 / 1200 : ℝ) + 1600 / (T0 : ℝ)) * ((M_sl + 1 / 10 ^ 15) * C.a_hi (6 * j + sl)) =
        (1 / 1200 : ℝ) * (C.a_hi (6 * j + sl) * M_sl) +
        (1 / 1200 : ℝ) * (1 / 10 ^ 15 * C.a_hi (6 * j + sl)) +
        (1600 / (T0 : ℝ)) * ((M_sl + 1 / 10 ^ 15) * C.a_hi (6 * j + sl)) := by ring
    linarith only [h1, h2, hexp, hrem]
  have hsum := Finset.sum_le_sum hper_sl
  have hRhs : ∑ sl ∈ Finset.range 6, (1 / 1200 : ℝ) *
        (C.a_hi (6 * j + sl) * |(1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, pval sk sl|) =
      (1 / 1200 : ℝ) * ∑ sl ∈ Finset.range 6,
        (C.a_hi (6 * j + sl) * |(1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, pval sk sl|) :=
    (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_add_distrib, hRhs, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hdF := C.hdF_m1 u hu j hj pval hpval_in
  push_cast at hsum
  dsimp only [U', a_s] at hsum ⊢
  linarith

private lemma contraction_T1 (C : CellRealBounds) {T0 T A B k_split : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (v : U_good T0 T A B k_split → ℝ) {C_sc : ℝ} (hC_nn : 0 ≤ C_sc)
    (hv : ∀ l : U_good T0 T A B k_split, |v l| ≤ C_sc * C.z (cOf T0 k_split l.1))
    {i : ℕ} (hi : i < 118) :
    let U' := U_good T0 T A B k_split
    let a_s := aShell C T0 T A B k_split
    |(1 / (T0 : ℝ)) * ∑ l : U', C.Eq_mat i (cOf T0 k_split l.1) * a_s l.1 * v l| ≤
      C_sc * (∑ j ∈ Finset.range 118, |C.Eq_mat i j| * C.A_hi j * C.z j) + (1 / 10 ^ 7 : ℝ) * C_sc := by
  intro U' a_s
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcbin : ∀ x ∈ U', cOf T0 k_split x < 118 := fun x hx =>
    cOf_lt_118 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
  have hgroup : ∀ f : U' → ℝ,
      ∑ l : U', f l = ∑ j ∈ Finset.range 118, ∑ l : U', if cOf T0 k_split l.1 = j then f l else 0 := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_ite_eq (Finset.range 118) (cOf T0 k_split l.1) (fun _ => f l),
      ite_eq_left (Finset.mem_range.mpr (hcbin l.1 l.2))]
  rw [hgroup, Finset.mul_sum]
  have hper_j : ∀ j ∈ Finset.range 118,
      |(1 / (T0 : ℝ)) * ∑ l : U', if cOf T0 k_split l.1 = j then
        C.Eq_mat i (cOf T0 k_split l.1) * a_s l.1 * v l else 0| ≤
      C_sc * (|C.Eq_mat i j| * C.A_hi j * C.z j) + (1 / 10 ^ 10 : ℝ) * C_sc := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hAc := coarse_a_sum_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hj'
    have hz := C.hz_bounds j hj'
    have hEq_le : |C.Eq_mat i j| ≤ 10 ^ 6 := by
      rw [C.hEq_mat i hi j hj']
      have hR := C.hR_mat_le i hi j hj'
      have hF := C.hF_mid_le i hi j hj'
      have hsum_le : |∑ u ∈ Finset.range 118, C.R_mat i u * C.A_mid u * C.F_mid u j| ≤ 118 * 50 * 1 * 50 := by
        calc |∑ u ∈ Finset.range 118, _|
            ≤ ∑ u ∈ Finset.range 118, |C.R_mat i u * C.A_mid u * C.F_mid u j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u ∈ Finset.range 118, (50 * 1 * 50 : ℝ) := Finset.sum_le_sum fun u hu => by
              have hu' := Finset.mem_range.mp hu
              have hAcu := coarse_a_sum_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hu'
              have hAmid : |C.A_mid u| ≤ 1 := by
                have h1 := (C.hA_c u hu').1
                have h2 := (C.hA_c u hu').2.1
                have h3 := (C.hA_c u hu').2.2
                rw [abs_le]; constructor <;> linarith [hAcu.2.2.1, hAcu.2.2.2.1, hAcu.2.2.2.2.1, hAcu.2.2.2.2.2]
              rw [abs_mul, abs_mul]
              have h1 := mul_le_mul (C.hR_mat_le i hi u hu') hAmid (abs_nonneg _) (by norm_num)
              exact mul_le_mul h1 (C.hF_mid_le u hu' j hj') (abs_nonneg _) (by norm_num)
          _ = 118 * 50 * 1 * 50 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have htri1 := abs_add_le (C.R_mat i j + C.F_mid i j)
        (∑ u ∈ Finset.range 118, C.R_mat i u * C.A_mid u * C.F_mid u j)
      have htri2 := abs_add_le (C.R_mat i j) (C.F_mid i j)
      linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T0 : ℝ))]
    have hs : |∑ l : U', if cOf T0 k_split l.1 = j then
          C.Eq_mat i (cOf T0 k_split l.1) * a_s l.1 * v l else 0| ≤
        (|C.Eq_mat i j| * (C_sc * C.z j)) *
          (∑ l : U', if cOf T0 k_split l.1 = j then a_s l.1 else 0) := by
      rw [Finset.mul_sum]
      calc |∑ l : U', _|
          ≤ ∑ l : U', |if cOf T0 k_split l.1 = j then
              C.Eq_mat i (cOf T0 k_split l.1) * a_s l.1 * v l else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l : U', (|C.Eq_mat i j| * (C_sc * C.z j)) *
              (if cOf T0 k_split l.1 = j then a_s l.1 else 0) := Finset.sum_le_sum fun l _ => by
            split_ifs with hlj
            · rw [hlj, abs_mul, abs_mul]
              have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi l.2
              dsimp only [a_s] at ha ⊢
              rw [abs_of_nonneg (by linarith [ha.2.2.1] : (0 : ℝ) ≤ aShell C T0 T A B k_split l.1)]
              have hvl := hv l; rw [hlj] at hvl
              have h1 := mul_le_mul_of_nonneg_left hvl
                (mul_nonneg (abs_nonneg (C.Eq_mat i j)) (by linarith [ha.2.2.1] : (0 : ℝ) ≤ aShell C T0 T A B k_split l.1))
              linarith only [h1]
            · rw [abs_zero, mul_zero]
    have h1 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 1 / (T0 : ℝ))
    have hrew : (1 / (T0 : ℝ)) * ((|C.Eq_mat i j| * (C_sc * C.z j)) *
        (∑ l : U', if cOf T0 k_split l.1 = j then a_s l.1 else 0)) =
        (|C.Eq_mat i j| * (C_sc * C.z j)) *
        ((1 / (T0 : ℝ)) * ∑ l : U', if cOf T0 k_split l.1 = j then a_s l.1 else 0) := by ring
    rw [hrew] at h1
    have h2 : (|C.Eq_mat i j| * (C_sc * C.z j)) *
        ((1 / (T0 : ℝ)) * ∑ l : U', if cOf T0 k_split l.1 = j then a_s l.1 else 0) ≤
        (|C.Eq_mat i j| * (C_sc * C.z j)) * (C.A_hi j + 1 / 10 ^ 16) :=
      mul_le_mul_of_nonneg_left hAc.1 (mul_nonneg (abs_nonneg _) (mul_nonneg hC_nn (by linarith [hz.1])))
    have hrem : |C.Eq_mat i j| * (C_sc * C.z j) * (1 / 10 ^ 16) ≤ (1 / 10 ^ 10 : ℝ) * C_sc := by
      have hEz : |C.Eq_mat i j| * C.z j ≤ 10 ^ 6 := by
        have := mul_le_mul hEq_le hz.2 (by linarith [hz.1]) (by norm_num)
        linarith only [this]
      have hmul := mul_le_mul_of_nonneg_right hEz (mul_nonneg hC_nn (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 16))
      linarith only [hmul]
    linarith only [h1, h2, hrem]
  calc |∑ j ∈ Finset.range 118, (1 / (T0 : ℝ)) * ∑ l : U',
          if cOf T0 k_split l.1 = j then C.Eq_mat i (cOf T0 k_split l.1) * a_s l.1 * v l else 0|
      ≤ ∑ j ∈ Finset.range 118, |(1 / (T0 : ℝ)) * ∑ l : U',
          if cOf T0 k_split l.1 = j then C.Eq_mat i (cOf T0 k_split l.1) * a_s l.1 * v l else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 118, (C_sc * (|C.Eq_mat i j| * C.A_hi j * C.z j) + (1 / 10 ^ 10 : ℝ) * C_sc) :=
        Finset.sum_le_sum hper_j
    _ = C_sc * (∑ j ∈ Finset.range 118, |C.Eq_mat i j| * C.A_hi j * C.z j) +
          118 * ((1 / 10 ^ 10 : ℝ) * C_sc) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ C_sc * (∑ j ∈ Finset.range 118, |C.Eq_mat i j| * C.A_hi j * C.z j) + (1 / 10 ^ 7 : ℝ) * C_sc := by
        nlinarith [hC_nn]

private lemma contraction_T2 (C : CellRealBounds) {T0 T A B k_split : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (v : U_good T0 T A B k_split → ℝ) {C_sc : ℝ} (hC_nn : 0 ≤ C_sc)
    (hv : ∀ l : U_good T0 T A B k_split, |v l| ≤ C_sc * C.z (cOf T0 k_split l.1))
    (k : U_good T0 T A B k_split) :
    let U' := U_good T0 T A B k_split
    let a_s := aShell C T0 T A B k_split
    let i := cOf T0 k_split k.1
    |(1 / (T0 : ℝ)) * ∑ l : U',
        (F_ker_clean C T0 T A B k_split k.1 l.1 - C.F_mid i (cOf T0 k_split l.1)) * a_s l.1 * v l| ≤
      C_sc * (∑ j ∈ Finset.range 118, C.dF_da_abs i j * C.z j) + (1 / 10 ^ 10 : ℝ) * C_sc := by
  intro U' a_s i
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT0_ge : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hcbin : ∀ x ∈ U', cOf T0 k_split x < 118 := fun x hx =>
    cOf_lt_118 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
  set qk := qOf T0 k_split k.1
  have hi : i < 118 := hcbin k.1 k.2
  have hsk : qk % 6 < 6 := Nat.mod_lt qk (by decide)
  have hqk_eq : 6 * i + qk % 6 = qk := by dsimp only [i, qk, cOf]; omega
  have hgroup : ∀ f : U' → ℝ,
      ∑ l : U', f l = ∑ j ∈ Finset.range 118, ∑ l : U', if cOf T0 k_split l.1 = j then f l else 0 := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_ite_eq (Finset.range 118) (cOf T0 k_split l.1) (fun _ => f l),
      ite_eq_left (Finset.mem_range.mpr (hcbin l.1 l.2))]
  rw [hgroup, Finset.mul_sum]
  have hper_j : ∀ j ∈ Finset.range 118,
      |(1 / (T0 : ℝ)) * ∑ l : U', if cOf T0 k_split l.1 = j then
        (F_ker_clean C T0 T A B k_split k.1 l.1 - C.F_mid i (cOf T0 k_split l.1)) * a_s l.1 * v l else 0| ≤
      C_sc * (C.dF_da_abs i j * C.z j) + (1 / 10 ^ 13 : ℝ) * C_sc := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hz := C.hz_bounds j hj'
    have hdF := C.hdF_da_abs i hi j hj' (qk % 6) hsk
    rw [hqk_eq] at hdF
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T0 : ℝ))]
    have hsum_le : |∑ l : U', if cOf T0 k_split l.1 = j then
          (F_ker_clean C T0 T A B k_split k.1 l.1 - C.F_mid i (cOf T0 k_split l.1)) * a_s l.1 * v l else 0| ≤
        (C_sc * C.z j) * ∑ sl ∈ Finset.range 6,
          ((U'.filter (fun x => qOf T0 k_split x = 6 * j + sl)).card : ℝ) *
            (C.a_hi (6 * j + sl) *
              max |C.blo qk (6 * j + sl) - C.F_mid i j| |C.bhi qk (6 * j + sl) - C.F_mid i j|) := by
      have hstep1 : |∑ l : U', if cOf T0 k_split l.1 = j then
            (F_ker_clean C T0 T A B k_split k.1 l.1 - C.F_mid i (cOf T0 k_split l.1)) * a_s l.1 * v l else 0| ≤
          ∑ l : U', if cOf T0 k_split l.1 = j then
            (C_sc * C.z j) * (C.a_hi (qOf T0 k_split l.1) *
              max |C.blo qk (qOf T0 k_split l.1) - C.F_mid i j|
                  |C.bhi qk (qOf T0 k_split l.1) - C.F_mid i j|) else 0 := by
        calc |∑ l : U', _|
            ≤ ∑ l : U', |if cOf T0 k_split l.1 = j then
                (F_ker_clean C T0 T A B k_split k.1 l.1 - C.F_mid i (cOf T0 k_split l.1)) * a_s l.1 * v l else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ l : U', _ := Finset.sum_le_sum fun l _ => by
              split_ifs with hlj
              · rw [hlj, abs_mul, abs_mul]
                have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi l.2
                have hf := F_ker_clean_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi k.2 l.2
                have hF_abs : |F_ker_clean C T0 T A B k_split k.1 l.1 - C.F_mid i j| ≤
                    max |C.blo qk (qOf T0 k_split l.1) - C.F_mid i j|
                        |C.bhi qk (qOf T0 k_split l.1) - C.F_mid i j| := by
                  rw [abs_le]
                  have hL := neg_le_of_abs_le (le_max_left |C.blo qk (qOf T0 k_split l.1) - C.F_mid i j|
                    |C.bhi qk (qOf T0 k_split l.1) - C.F_mid i j|)
                  have hU := le_trans (le_abs_self _) (le_max_right |C.blo qk (qOf T0 k_split l.1) - C.F_mid i j|
                    |C.bhi qk (qOf T0 k_split l.1) - C.F_mid i j|)
                  exact ⟨by linarith [hf.1], by linarith [hf.2.1]⟩
                dsimp only [a_s] at ha ⊢
                rw [abs_of_nonneg (by linarith [ha.2.2.1] : (0 : ℝ) ≤ aShell C T0 T A B k_split l.1)]
                have hvl := hv l; rw [hlj] at hvl
                have h1 := mul_le_mul hF_abs ha.2.1 (by linarith [ha.2.2.1])
                  (le_trans (abs_nonneg _) (le_max_left _ _))
                have h2 := mul_le_mul h1 hvl (abs_nonneg _)
                  (mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (by linarith [ha.2.1, ha.2.2.1]))
                linarith only [h2]
              · rw [abs_zero]
      refine le_trans hstep1 ?_
      dsimp only [U']
      rw [sum_coarse_eq_sum_fine (f := fun l =>
        (C_sc * C.z j) * (C.a_hi (qOf T0 k_split l) *
          max |C.blo qk (qOf T0 k_split l) - C.F_mid i j|
              |C.bhi qk (qOf T0 k_split l) - C.F_mid i j|)), Finset.mul_sum]
      refine Finset.sum_le_sum fun sl _ => ?_
      have hconst : ∑ l ∈ (U_good T0 T A B k_split).filter (fun x => qOf T0 k_split x = 6 * j + sl),
          (C_sc * C.z j) * (C.a_hi (qOf T0 k_split l) *
            max |C.blo qk (qOf T0 k_split l) - C.F_mid i j|
                |C.bhi qk (qOf T0 k_split l) - C.F_mid i j|) =
          ∑ _l ∈ (U_good T0 T A B k_split).filter (fun x => qOf T0 k_split x = 6 * j + sl),
            (C_sc * C.z j) * (C.a_hi (6 * j + sl) *
              max |C.blo qk (6 * j + sl) - C.F_mid i j|
                  |C.bhi qk (6 * j + sl) - C.F_mid i j|) :=
        Finset.sum_congr rfl fun l hl => by rw [(Finset.mem_filter.mp hl).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (T0 : ℝ))
    have hrew : (1 / (T0 : ℝ)) * ((C_sc * C.z j) * ∑ sl ∈ Finset.range 6,
        ((U'.filter (fun x => qOf T0 k_split x = 6 * j + sl)).card : ℝ) *
          (C.a_hi (6 * j + sl) *
            max |C.blo qk (6 * j + sl) - C.F_mid i j| |C.bhi qk (6 * j + sl) - C.F_mid i j|)) =
        (C_sc * C.z j) * ∑ sl ∈ Finset.range 6,
          (((U'.filter (fun x => qOf T0 k_split x = 6 * j + sl)).card : ℝ) / (T0 : ℝ)) *
            (C.a_hi (6 * j + sl) *
              max |C.blo qk (6 * j + sl) - C.F_mid i j| |C.bhi qk (6 * j + sl) - C.F_mid i j|) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun sl _ => by ring
    rw [hrew] at hmul
    have hsum_sl : ∑ sl ∈ Finset.range 6,
        (((U'.filter (fun x => qOf T0 k_split x = 6 * j + sl)).card : ℝ) / (T0 : ℝ)) *
          (C.a_hi (6 * j + sl) *
            max |C.blo qk (6 * j + sl) - C.F_mid i j| |C.bhi qk (6 * j + sl) - C.F_mid i j|) ≤
        C.dF_da_abs i j + 1 / 10 ^ 13 := by
      have hterm_sl : ∀ sl ∈ Finset.range 6,
          (((U'.filter (fun x => qOf T0 k_split x = 6 * j + sl)).card : ℝ) / (T0 : ℝ)) *
            (C.a_hi (6 * j + sl) *
              max |C.blo qk (6 * j + sl) - C.F_mid i j| |C.bhi qk (6 * j + sl) - C.F_mid i j|) ≤
          (1 / 1200 : ℝ) * (C.a_hi (6 * j + sl) *
            max |C.blo qk (6 * j + sl) - C.F_mid i j| |C.bhi qk (6 * j + sl) - C.F_mid i j|) +
            (400 / (T0 : ℝ)) * (35 * 1050) := by
        intro sl hsl
        have hql : 6 * j + sl < 708 := by have := Finset.mem_range.mp hsl; omega
        have hSq := qOf_bin_card_bounds (T := T) hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hql
        have hcard_hi : ((U'.filter (fun x => qOf T0 k_split x = 6 * j + sl)).card : ℝ) / (T0 : ℝ) ≤
            (1 / 1200 : ℝ) + 400 / (T0 : ℝ) := by
          have hnat : 1200 * (U'.filter (fun x => qOf T0 k_split x = 6 * j + sl)).card ≤ T0 + 1200 * 400 := by
            dsimp only [U'] at hSq ⊢; unfold hf at hSq; omega
          have hR : 1200 * ((U'.filter (fun x => qOf T0 k_split x = 6 * j + sl)).card : ℝ) ≤
              (T0 : ℝ) + 1200 * 400 := by exact_mod_cast hnat
          rw [div_le_iff₀ hT0_pos]
          have heq : ((1 / 1200 : ℝ) + 400 / (T0 : ℝ)) * (T0 : ℝ) = (T0 : ℝ) / 1200 + 400 := by
            field_simp [hT0_pos.ne']
          rw [heq]; linarith
        have hahi := C.ha_hi_bounds _ hql
        have hqk_lt : qk < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp k.2).1).2
        have hb := C.hblo_le_bhi qk hqk_lt (6 * j + sl) hql
        have hFm := C.hF_mid_le i hi j hj'
        have hmax_le : max |C.blo qk (6 * j + sl) - C.F_mid i j| |C.bhi qk (6 * j + sl) - C.F_mid i j| ≤ 1050 :=
          max_le (by linarith [abs_sub (C.blo qk (6 * j + sl)) (C.F_mid i j)])
                 (by linarith [abs_sub (C.bhi qk (6 * j + sl)) (C.F_mid i j)])
        have hprod_nn : 0 ≤ C.a_hi (6 * j + sl) *
            max |C.blo qk (6 * j + sl) - C.F_mid i j| |C.bhi qk (6 * j + sl) - C.F_mid i j| :=
          mul_nonneg (by linarith [hahi.1]) (le_trans (abs_nonneg _) (le_max_left _ _))
        have hprod_le : C.a_hi (6 * j + sl) *
            max |C.blo qk (6 * j + sl) - C.F_mid i j| |C.bhi qk (6 * j + sl) - C.F_mid i j| ≤ 35 * 1050 :=
          mul_le_mul hahi.2 hmax_le (le_trans (abs_nonneg _) (le_max_left _ _)) (by norm_num)
        have h1 := mul_le_mul_of_nonneg_right hcard_hi hprod_nn
        have h2 := mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ 400 / (T0 : ℝ))
        linarith
      have hs := Finset.sum_le_sum hterm_sl
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      have hrem : ((6 : ℕ) : ℝ) * ((400 / (T0 : ℝ)) * (35 * 1050)) ≤ 1 / 10 ^ 13 := by
        have hrew : ((6 : ℕ) : ℝ) * ((400 / (T0 : ℝ)) * (35 * 1050)) = (88200000 : ℝ) / (T0 : ℝ) := by
          push_cast; ring
        rw [hrew, div_le_div_iff₀ hT0_pos (by norm_num : (0 : ℝ) < 10 ^ 13)]; nlinarith
      linarith only [hs, hdF, hrem]
    have h2 := mul_le_mul_of_nonneg_left hsum_sl (mul_nonneg hC_nn (by linarith [hz.1] : (0 : ℝ) ≤ C.z j))
    have hrem : (C_sc * C.z j) * (1 / 10 ^ 13) ≤ (1 / 10 ^ 13 : ℝ) * C_sc := by nlinarith [hz.1, hz.2, hC_nn]
    linarith only [hmul, h2, hrem]
  calc |∑ j ∈ Finset.range 118, _|
      ≤ ∑ j ∈ Finset.range 118, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 118, (C_sc * (C.dF_da_abs i j * C.z j) + (1 / 10 ^ 13 : ℝ) * C_sc) :=
        Finset.sum_le_sum hper_j
    _ = C_sc * (∑ j ∈ Finset.range 118, C.dF_da_abs i j * C.z j) +
          118 * ((1 / 10 ^ 13 : ℝ) * C_sc) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ C_sc * (∑ j ∈ Finset.range 118, C.dF_da_abs i j * C.z j) + (1 / 10 ^ 10 : ℝ) * C_sc := by
        nlinarith [hC_nn]

private lemma contraction_T3 (C : CellRealBounds) {T0 T A B k_split : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (v : U_good T0 T A B k_split → ℝ) {C_sc : ℝ} (hC_nn : 0 ≤ C_sc)
    (hv : ∀ l : U_good T0 T A B k_split, |v l| ≤ C_sc * C.z (cOf T0 k_split l.1))
    {i : ℕ} (hi : i < 118) :
    let U' := U_good T0 T A B k_split
    let a_s := aShell C T0 T A B k_split
    |∑ u ∈ Finset.range 118, C.R_mat i u *
        ((1 / (T0 : ℝ)) * ∑ l : U',
          ((1 / (T0 : ℝ)) * ∑ p : U',
            if cOf T0 k_split p.1 = u then a_s p.1 * (F_ker_clean C T0 T A B k_split p.1 l.1 - C.F_mid u (cOf T0 k_split l.1)) else 0) *
            a_s l.1 * v l)| ≤
      C_sc * (∑ u ∈ Finset.range 118, |C.R_mat i u| * ∑ j ∈ Finset.range 118, C.dF_m1 u j * C.z j) +
        (1 / 10 ^ 6 : ℝ) * C_sc := by
  intro U' a_s
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcbin : ∀ x ∈ U', cOf T0 k_split x < 118 := fun x hx =>
    cOf_lt_118 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
  have hgroup : ∀ f : U' → ℝ,
      ∑ l : U', f l = ∑ j ∈ Finset.range 118, ∑ l : U', if cOf T0 k_split l.1 = j then f l else 0 := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_ite_eq (Finset.range 118) (cOf T0 k_split l.1) (fun _ => f l),
      ite_eq_left (Finset.mem_range.mpr (hcbin l.1 l.2))]
  have hper_u : ∀ u ∈ Finset.range 118,
      |C.R_mat i u * ((1 / (T0 : ℝ)) * ∑ l : U',
        ((1 / (T0 : ℝ)) * ∑ p : U',
          if cOf T0 k_split p.1 = u then a_s p.1 * (F_ker_clean C T0 T A B k_split p.1 l.1 - C.F_mid u (cOf T0 k_split l.1)) else 0) *
          a_s l.1 * v l)| ≤
      C_sc * (|C.R_mat i u| * ∑ j ∈ Finset.range 118, C.dF_m1 u j * C.z j) +
        (6 / 10 ^ 9 : ℝ) * C_sc := by
    intro u hu
    have hu' := Finset.mem_range.mp hu
    have hRu := C.hR_mat_le i hi u hu'
    rw [abs_mul]
    have hinner : |(1 / (T0 : ℝ)) * ∑ l : U',
          ((1 / (T0 : ℝ)) * ∑ p : U',
            if cOf T0 k_split p.1 = u then a_s p.1 * (F_ker_clean C T0 T A B k_split p.1 l.1 - C.F_mid u (cOf T0 k_split l.1)) else 0) *
            a_s l.1 * v l| ≤
        C_sc * (∑ j ∈ Finset.range 118, C.dF_m1 u j * C.z j) + 118 * ((1 / 10 ^ 12 : ℝ) * C_sc) := by
      rw [hgroup, Finset.mul_sum]
      calc |∑ j ∈ Finset.range 118, _|
          ≤ ∑ j ∈ Finset.range 118,
              |(1 / (T0 : ℝ)) * ∑ l : U', if cOf T0 k_split l.1 = j then
                ((1 / (T0 : ℝ)) * ∑ p : U',
                  if cOf T0 k_split p.1 = u then a_s p.1 * (F_ker_clean C T0 T A B k_split p.1 l.1 - C.F_mid u (cOf T0 k_split l.1)) else 0) *
                  a_s l.1 * v l else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range 118, (C_sc * (C.dF_m1 u j * C.z j) + (1 / 10 ^ 12 : ℝ) * C_sc) :=
            Finset.sum_le_sum fun j hj => by
              have hj' := Finset.mem_range.mp hj
              have hz := C.hz_bounds j hj'
              have hdm := dF_m1_coarse_bound C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hu' hj'
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T0 : ℝ))]
              have hs : |∑ l : U', if cOf T0 k_split l.1 = j then
                    ((1 / (T0 : ℝ)) * ∑ p : U',
                      if cOf T0 k_split p.1 = u then a_s p.1 * (F_ker_clean C T0 T A B k_split p.1 l.1 - C.F_mid u (cOf T0 k_split l.1)) else 0) *
                      a_s l.1 * v l else 0| ≤
                  (C_sc * C.z j) * ∑ l : U', if cOf T0 k_split l.1 = j then
                    |(1 / (T0 : ℝ)) * ∑ p : U',
                      if cOf T0 k_split p.1 = u then a_s p.1 * (F_ker_clean C T0 T A B k_split p.1 l.1 - C.F_mid u j) else 0| *
                      a_s l.1 else 0 := by
                rw [Finset.mul_sum]
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun l _ => ?_)
                split_ifs with hlj
                · rw [hlj, abs_mul, abs_mul]
                  have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi l.2
                  dsimp only [a_s] at ha ⊢
                  rw [abs_of_nonneg (by linarith [ha.2.2.1] : (0 : ℝ) ≤ aShell C T0 T A B k_split l.1)]
                  have hvl := hv l; rw [hlj] at hvl
                  have h1 := mul_le_mul_of_nonneg_left hvl
                    (mul_nonneg (abs_nonneg ((1 / (T0 : ℝ)) * ∑ p : U',
                      if cOf T0 k_split p.1 = u then
                        aShell C T0 T A B k_split p.1 * (F_ker_clean C T0 T A B k_split p.1 l.1 - C.F_mid u j)
                      else 0))
                      (by linarith [ha.2.2.1] : (0 : ℝ) ≤ aShell C T0 T A B k_split l.1))
                  linarith only [h1]
                · rw [abs_zero, mul_zero]
              have h1 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 1 / (T0 : ℝ))
              have hrew : (1 / (T0 : ℝ)) * ((C_sc * C.z j) * ∑ l : U', if cOf T0 k_split l.1 = j then
                  |(1 / (T0 : ℝ)) * ∑ p : U',
                    if cOf T0 k_split p.1 = u then a_s p.1 * (F_ker_clean C T0 T A B k_split p.1 l.1 - C.F_mid u j) else 0| *
                    a_s l.1 else 0) =
                  (C_sc * C.z j) * ((1 / (T0 : ℝ)) * ∑ l : U', if cOf T0 k_split l.1 = j then
                  |(1 / (T0 : ℝ)) * ∑ p : U',
                    if cOf T0 k_split p.1 = u then a_s p.1 * (F_ker_clean C T0 T A B k_split p.1 l.1 - C.F_mid u j) else 0| *
                    a_s l.1 else 0) := by ring
              rw [hrew] at h1
              have h2 := mul_le_mul_of_nonneg_left hdm (mul_nonneg hC_nn (by linarith [hz.1] : (0 : ℝ) ≤ C.z j))
              have hrem : (C_sc * C.z j) * (1 / 10 ^ 12) ≤ (1 / 10 ^ 12 : ℝ) * C_sc := by nlinarith [hz.1, hz.2, hC_nn]
              linarith only [h1, h2, hrem]
        _ = C_sc * (∑ j ∈ Finset.range 118, C.dF_m1 u j * C.z j) + 118 * ((1 / 10 ^ 12 : ℝ) * C_sc) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast; ring
    have h1 := mul_le_mul_of_nonneg_left hinner (abs_nonneg (C.R_mat i u))
    rw [mul_add] at h1
    have hrem : |C.R_mat i u| * (118 * ((1 / 10 ^ 12 : ℝ) * C_sc)) ≤ (6 / 10 ^ 9 : ℝ) * C_sc := by
      have hm := mul_le_mul_of_nonneg_right hRu (by positivity : (0 : ℝ) ≤ 118 * ((1 / 10 ^ 12 : ℝ) * C_sc))
      have h50 : (50 : ℝ) * (118 * ((1 / 10 ^ 12 : ℝ) * C_sc)) = (5900 / 10 ^ 12 : ℝ) * C_sc := by ring
      have hcmp : (5900 / 10 ^ 12 : ℝ) ≤ 6 / 10 ^ 9 := by norm_num
      exact le_trans hm (by rw [h50]; exact mul_le_mul_of_nonneg_right hcmp hC_nn)
    have hcomm : |C.R_mat i u| * (C_sc * ∑ j ∈ Finset.range 118, C.dF_m1 u j * C.z j) =
        C_sc * (|C.R_mat i u| * ∑ j ∈ Finset.range 118, C.dF_m1 u j * C.z j) := by ring
    linarith only [h1, hrem, hcomm]
  calc |∑ u ∈ Finset.range 118, _|
      ≤ ∑ u ∈ Finset.range 118, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ Finset.range 118,
          (C_sc * (|C.R_mat i u| * ∑ j ∈ Finset.range 118, C.dF_m1 u j * C.z j) +
            (6 / 10 ^ 9 : ℝ) * C_sc) := Finset.sum_le_sum hper_u
    _ = C_sc * (∑ u ∈ Finset.range 118, |C.R_mat i u| * ∑ j ∈ Finset.range 118, C.dF_m1 u j * C.z j) +
          118 * ((6 / 10 ^ 9 : ℝ) * C_sc) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ _ := by nlinarith [hC_nn]

private lemma contraction_T4 (C : CellRealBounds) {T0 T A B k_split : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (v : U_good T0 T A B k_split → ℝ) {C_sc : ℝ} (hC_nn : 0 ≤ C_sc)
    (hv : ∀ l : U_good T0 T A B k_split, |v l| ≤ C_sc * C.z (cOf T0 k_split l.1))
    {i : ℕ} (hi : i < 118) :
    let U' := U_good T0 T A B k_split
    let a_s := aShell C T0 T A B k_split
    |∑ u ∈ Finset.range 118,
        C.R_mat i u * (((1 / (T0 : ℝ)) * ∑ p : U', if cOf T0 k_split p.1 = u then a_s p.1 else 0) - C.A_mid u) *
          ((1 / (T0 : ℝ)) * ∑ l : U', C.F_mid u (cOf T0 k_split l.1) * a_s l.1 * v l)| ≤
      C_sc * (∑ u ∈ Finset.range 118, |C.R_mat i u| *
        ∑ j ∈ Finset.range 118, C.A_rad u * |C.F_mid u j| * C.A_hi j * C.z j) + (1 / 10 ^ 6 : ℝ) * C_sc := by
  intro U' a_s
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcbin : ∀ x ∈ U', cOf T0 k_split x < 118 := fun x hx =>
    cOf_lt_118 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
  have hgroup : ∀ f : U' → ℝ,
      ∑ l : U', f l = ∑ j ∈ Finset.range 118, ∑ l : U', if cOf T0 k_split l.1 = j then f l else 0 := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_ite_eq (Finset.range 118) (cOf T0 k_split l.1) (fun _ => f l),
      ite_eq_left (Finset.mem_range.mpr (hcbin l.1 l.2))]
  have hper_u : ∀ u ∈ Finset.range 118,
      |C.R_mat i u * (((1 / (T0 : ℝ)) * ∑ p : U', if cOf T0 k_split p.1 = u then a_s p.1 else 0) - C.A_mid u) *
        ((1 / (T0 : ℝ)) * ∑ l : U', C.F_mid u (cOf T0 k_split l.1) * a_s l.1 * v l)| ≤
      C_sc * (|C.R_mat i u| * ∑ j ∈ Finset.range 118, C.A_rad u * |C.F_mid u j| * C.A_hi j * C.z j) +
        (1 / 10 ^ 9 : ℝ) * C_sc := by
    intro u hu
    have hu' := Finset.mem_range.mp hu
    have hRu := C.hR_mat_le i hi u hu'
    have hAcu := coarse_a_sum_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hu'
    have hFsum : |(1 / (T0 : ℝ)) * ∑ l : U', C.F_mid u (cOf T0 k_split l.1) * a_s l.1 * v l| ≤
        C_sc * (∑ j ∈ Finset.range 118, |C.F_mid u j| * C.A_hi j * C.z j) +
          118 * (50 * (1 / 10 ^ 16 : ℝ) * C_sc) := by
      rw [hgroup, Finset.mul_sum]
      calc |∑ j ∈ Finset.range 118, _|
          ≤ ∑ j ∈ Finset.range 118,
              |(1 / (T0 : ℝ)) * ∑ l : U', if cOf T0 k_split l.1 = j then
                C.F_mid u (cOf T0 k_split l.1) * a_s l.1 * v l else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range 118, (C_sc * (|C.F_mid u j| * C.A_hi j * C.z j) +
              50 * (1 / 10 ^ 16 : ℝ) * C_sc) := Finset.sum_le_sum fun j hj => by
            have hj' := Finset.mem_range.mp hj
            have hAcj := coarse_a_sum_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hj'
            have hz := C.hz_bounds j hj'
            have hFm := C.hF_mid_le u hu' j hj'
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T0 : ℝ))]
            have hs : |∑ l : U', if cOf T0 k_split l.1 = j then
                  C.F_mid u (cOf T0 k_split l.1) * a_s l.1 * v l else 0| ≤
                (|C.F_mid u j| * (C_sc * C.z j)) *
                  ∑ l : U', if cOf T0 k_split l.1 = j then a_s l.1 else 0 := by
              rw [Finset.mul_sum]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun l _ => ?_)
              split_ifs with hlj
              · rw [hlj, abs_mul, abs_mul]
                have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi l.2
                dsimp only [a_s] at ha ⊢
                rw [abs_of_nonneg (by linarith [ha.2.2.1] : (0 : ℝ) ≤ aShell C T0 T A B k_split l.1)]
                have hvl := hv l; rw [hlj] at hvl
                have h1 := mul_le_mul_of_nonneg_left hvl
                  (mul_nonneg (abs_nonneg (C.F_mid u j)) (by linarith [ha.2.2.1] : (0 : ℝ) ≤ aShell C T0 T A B k_split l.1))
                linarith only [h1]
              · rw [abs_zero, mul_zero]
            have h1 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 1 / (T0 : ℝ))
            have hrew : (1 / (T0 : ℝ)) * ((|C.F_mid u j| * (C_sc * C.z j)) *
                ∑ l : U', if cOf T0 k_split l.1 = j then a_s l.1 else 0) =
                (|C.F_mid u j| * (C_sc * C.z j)) *
                ((1 / (T0 : ℝ)) * ∑ l : U', if cOf T0 k_split l.1 = j then a_s l.1 else 0) := by ring
            rw [hrew] at h1
            have h2 := mul_le_mul_of_nonneg_left hAcj.1
              (mul_nonneg (abs_nonneg (C.F_mid u j)) (mul_nonneg hC_nn (by linarith [hz.1] : (0 : ℝ) ≤ C.z j)))
            have hrem : |C.F_mid u j| * (C_sc * C.z j) * (1 / 10 ^ 16) ≤ 50 * (1 / 10 ^ 16 : ℝ) * C_sc := by
              have : |C.F_mid u j| * C.z j ≤ 50 := by nlinarith [hz.1, hz.2, abs_nonneg (C.F_mid u j)]
              nlinarith [hC_nn]
            linarith only [h1, h2, hrem]
        _ = C_sc * (∑ j ∈ Finset.range 118, |C.F_mid u j| * C.A_hi j * C.z j) +
              118 * (50 * (1 / 10 ^ 16 : ℝ) * C_sc) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast; ring
    have hFsum_le : ∑ j ∈ Finset.range 118, |C.F_mid u j| * C.A_hi j * C.z j ≤ 118 * 50 := by
      calc ∑ j ∈ Finset.range 118, |C.F_mid u j| * C.A_hi j * C.z j
          ≤ ∑ _j ∈ Finset.range 118, (50 : ℝ) := Finset.sum_le_sum fun j hj => by
            have hj' := Finset.mem_range.mp hj
            have hAcj := coarse_a_sum_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hj'
            have hz := C.hz_bounds j hj'
            have hFm := C.hF_mid_le u hu' j hj'
            have hm1 := mul_le_mul hFm hAcj.2.2.2.1 hAcj.2.2.1 (by norm_num : (0 : ℝ) ≤ 50)
            have hm2 := mul_le_mul hm1 hz.2 (by linarith [hz.1] : (0 : ℝ) ≤ C.z j) (by norm_num : (0 : ℝ) ≤ 50 * 1)
            linarith only [hm2]
        _ = 118 * 50 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hFsum_nn : 0 ≤ ∑ j ∈ Finset.range 118, |C.F_mid u j| * C.A_hi j * C.z j :=
      Finset.sum_nonneg fun j hj => by
        have hj' := Finset.mem_range.mp hj
        have hAcj := coarse_a_sum_bounds C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hj'
        have hz := C.hz_bounds j hj'
        exact mul_nonneg (mul_nonneg (abs_nonneg _) hAcj.2.2.1) (by linarith [hz.1])
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hAcu.2.1 hFsum (abs_nonneg _) (by linarith [hAcu.2.2.2.2.1])
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (C.R_mat i u))
    have hpull : |C.R_mat i u| * (C.A_rad u * (C_sc * ∑ j ∈ Finset.range 118, |C.F_mid u j| * C.A_hi j * C.z j)) =
        C_sc * (|C.R_mat i u| * ∑ j ∈ Finset.range 118, C.A_rad u * |C.F_mid u j| * C.A_hi j * C.z j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hrem : |C.R_mat i u| * (C.A_rad u * (118 * (50 * (1 / 10 ^ 16 : ℝ) * C_sc)) +
        (1 / 10 ^ 16 : ℝ) * (C_sc * ∑ j ∈ Finset.range 118, |C.F_mid u j| * C.A_hi j * C.z j) +
        (1 / 10 ^ 16 : ℝ) * (118 * (50 * (1 / 10 ^ 16 : ℝ) * C_sc))) ≤ (1 / 10 ^ 9 : ℝ) * C_sc := by
      have hpart1 : C.A_rad u * (118 * (50 * (1 / 10 ^ 16 : ℝ) * C_sc)) ≤ (6000 / 10 ^ 16 : ℝ) * C_sc := by
        nlinarith [hAcu.2.2.2.2.1, hAcu.2.2.2.2.2, hC_nn]
      have hpart2 : (1 / 10 ^ 16 : ℝ) * (C_sc * ∑ j ∈ Finset.range 118, |C.F_mid u j| * C.A_hi j * C.z j) ≤
          (6000 / 10 ^ 16 : ℝ) * C_sc := by nlinarith [hFsum_le, hFsum_nn, hC_nn]
      have hpart3 : (1 / 10 ^ 16 : ℝ) * (118 * (50 * (1 / 10 ^ 16 : ℝ) * C_sc)) ≤ (1 / 10 ^ 16 : ℝ) * C_sc := by
        nlinarith [hC_nn]
      nlinarith [hRu, abs_nonneg (C.R_mat i u), hC_nn]
    have hexp : |C.R_mat i u| * ((C.A_rad u + 1 / 10 ^ 16) *
        (C_sc * (∑ j ∈ Finset.range 118, |C.F_mid u j| * C.A_hi j * C.z j) +
          118 * (50 * (1 / 10 ^ 16 : ℝ) * C_sc))) =
        |C.R_mat i u| * (C.A_rad u * (C_sc * ∑ j ∈ Finset.range 118, |C.F_mid u j| * C.A_hi j * C.z j)) +
        |C.R_mat i u| * (C.A_rad u * (118 * (50 * (1 / 10 ^ 16 : ℝ) * C_sc)) +
          (1 / 10 ^ 16 : ℝ) * (C_sc * ∑ j ∈ Finset.range 118, |C.F_mid u j| * C.A_hi j * C.z j) +
          (1 / 10 ^ 16 : ℝ) * (118 * (50 * (1 / 10 ^ 16 : ℝ) * C_sc))) := by ring
    rw [mul_assoc] at h2 ⊢
    linarith only [h2, hexp, hpull, hrem]
  calc |∑ u ∈ Finset.range 118, _|
      ≤ ∑ u ∈ Finset.range 118, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ Finset.range 118,
          (C_sc * (|C.R_mat i u| * ∑ j ∈ Finset.range 118, C.A_rad u * |C.F_mid u j| * C.A_hi j * C.z j) +
            (1 / 10 ^ 9 : ℝ) * C_sc) := Finset.sum_le_sum hper_u
    _ = C_sc * (∑ u ∈ Finset.range 118, |C.R_mat i u| *
          ∑ j ∈ Finset.range 118, C.A_rad u * |C.F_mid u j| * C.A_hi j * C.z j) +
          118 * ((1 / 10 ^ 9 : ℝ) * C_sc) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ _ := by nlinarith [hC_nn]

/-- Master contraction bound: if `|v l| ≤ C_sc * C.z (cOf l)` on `U'`, then
`|(v - A_op (M_op v)) k| ≤ C_sc * C.Kz (cOf k)` for every `k : U'`. -/
theorem contraction_bin_bound (C : CellRealBounds) {T0 T A B k_split : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (v : U_good T0 T A B k_split → ℝ) {C_sc : ℝ} (hC_nn : 0 ≤ C_sc)
    (hv : ∀ l : U_good T0 T A B k_split, |v l| ≤ C_sc * C.z (cOf T0 k_split l.1))
    (k : U_good T0 T A B k_split) :
    let U' := U_good T0 T A B k_split
    let a_s := aShell C T0 T A B k_split
    let M_op := tupleGramLinear (binTuples T0 T A B k_split) (binWeight C T0 T A B k_split) U'
    let B0_inv := partialBlock2x2InvLinear T U' (dB0 C T0 T A B k_split) (cB0 C T0 T A B k_split)
    let R_op := coarseKernelLinear T0 U' (cOf T0 k_split) a_s C.R_mat
    let A_op := (LinearMap.id + R_op).comp B0_inv
    |(v - A_op (M_op v)) k| ≤ C_sc * C.Kz (cOf T0 k_split k.1) := by
  intro U' a_s M_op B0_inv R_op A_op
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcbin : ∀ x ∈ U', cOf T0 k_split x < 118 := fun x hx =>
    cOf_lt_118 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
  set i := cOf T0 k_split k.1
  have hi : i < 118 := hcbin k.1 k.2
  have hv_le_C : ∀ l : U', |v l| ≤ C_sc := fun l => by
    have hz := (C.hz_bounds (cOf T0 k_split l.1) (hcbin l.1 l.2)).2
    have h1 := hv l
    nlinarith
  set F_op := F_op_clean C T0 T A B k_split
  set tiny : U' → ℝ := fun p => B0_inv (M_op v) p - (v p + F_op v p)
  have htiny_bd : ∀ p : U', |tiny p| ≤ (1 / 10 ^ 9 : ℝ) * C_sc := fun p =>
    B0_inv_M_op_err_bound C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi v hC_nn hv_le_C p
  have hR_tiny_bd : |(R_op tiny) k| ≤ (1 / 10 ^ 5 : ℝ) * C_sc := by
    dsimp only [R_op, coarseKernelLinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T0 : ℝ))]
    have hU_card : (U'.card : ℝ) ≤ (T0 : ℝ) := by
      have hsub : U' ⊆ Finset.Icc A B := Finset.sdiff_subset
      exact_mod_cast le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega)
    have hsum : |∑ l : U', C.R_mat i (cOf T0 k_split l.1) * a_s l.1 * tiny l| ≤
        (T0 : ℝ) * (50 * 35 * ((1 / 10 ^ 9 : ℝ) * C_sc)) := by
      calc |∑ l : U', _|
          ≤ ∑ l : U', |C.R_mat i (cOf T0 k_split l.1) * a_s l.1 * tiny l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : U', (50 * 35 * ((1 / 10 ^ 9 : ℝ) * C_sc)) := Finset.sum_le_sum fun l _ => by
            have hR := C.hR_mat_le i hi (cOf T0 k_split l.1) (hcbin l.1 l.2)
            have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi l.2
            dsimp only [a_s] at ha ⊢
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ha.2.2.1] : (0 : ℝ) ≤ aShell C T0 T A B k_split l.1)]
            have h1 : |C.R_mat i (cOf T0 k_split l.1)| * aShell C T0 T A B k_split l.1 ≤ 50 * 35 :=
              mul_le_mul hR ha.2.2.2 (by linarith [ha.2.2.1]) (by norm_num)
            exact mul_le_mul h1 (htiny_bd l) (abs_nonneg _) (by norm_num)
        _ = (U'.card : ℝ) * (50 * 35 * ((1 / 10 ^ 9 : ℝ) * C_sc)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (T0 : ℝ) * (50 * 35 * ((1 / 10 ^ 9 : ℝ) * C_sc)) :=
            mul_le_mul_of_nonneg_right hU_card (by positivity)
    calc (1 / (T0 : ℝ)) * |∑ l : U', _|
        ≤ (1 / (T0 : ℝ)) * ((T0 : ℝ) * (50 * 35 * ((1 / 10 ^ 9 : ℝ) * C_sc))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (1750 / 10 ^ 9 : ℝ) * C_sc := by field_simp [hT0_pos.ne']; ring
      _ ≤ (1 / 10 ^ 5 : ℝ) * C_sc := mul_le_mul_of_nonneg_right (by norm_num) hC_nn
  have hsplit_main : (v - A_op (M_op v)) k =
      -((R_op v + F_op v + R_op (F_op v)) k) - (tiny k + (R_op tiny) k) := by
    have hBM : B0_inv (M_op v) = v + F_op v + tiny := by
      funext p; dsimp only [tiny]; simp only [Pi.add_apply]; ring
    have hA : A_op (M_op v) = B0_inv (M_op v) + R_op (B0_inv (M_op v)) := rfl
    rw [hA, hBM, map_add, map_add]
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hfred := fredholm_precond_identity (T0 := T0) (N_c := 118) (cOf T0 k_split) hcbin
    a_s C.R_mat C.F_mid C.A_mid (F_ker_clean C T0 T A B k_split) v k
  have hT1 := contraction_T1 C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi v hC_nn hv hi
  have hT2 := contraction_T2 C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi v hC_nn hv k
  have hT3 := contraction_T3 C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi v hC_nn hv hi
  have hT4 := contraction_T4 C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi v hC_nn hv hi
  have hKz := C.hKz i hi
  have hKz_eq :
      (∑ j ∈ Finset.range 118, (C.dF_da_abs i j + |C.Eq_mat i j| * C.A_hi j) * C.z j) +
        (∑ u ∈ Finset.range 118, |C.R_mat i u| *
          ∑ j ∈ Finset.range 118, (C.dF_m1 u j + C.A_rad u * |C.F_mid u j| * C.A_hi j) * C.z j) =
      (∑ j ∈ Finset.range 118, |C.Eq_mat i j| * C.A_hi j * C.z j) +
      (∑ j ∈ Finset.range 118, C.dF_da_abs i j * C.z j) +
      (∑ u ∈ Finset.range 118, |C.R_mat i u| * ∑ j ∈ Finset.range 118, C.dF_m1 u j * C.z j) +
      (∑ u ∈ Finset.range 118, |C.R_mat i u| *
        ∑ j ∈ Finset.range 118, C.A_rad u * |C.F_mid u j| * C.A_hi j * C.z j) := by
    have h1 : (∑ j ∈ Finset.range 118, (C.dF_da_abs i j + |C.Eq_mat i j| * C.A_hi j) * C.z j) =
        (∑ j ∈ Finset.range 118, C.dF_da_abs i j * C.z j) +
        (∑ j ∈ Finset.range 118, |C.Eq_mat i j| * C.A_hi j * C.z j) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ u ∈ Finset.range 118, |C.R_mat i u| *
          ∑ j ∈ Finset.range 118, (C.dF_m1 u j + C.A_rad u * |C.F_mid u j| * C.A_hi j) * C.z j) =
        (∑ u ∈ Finset.range 118, |C.R_mat i u| * ∑ j ∈ Finset.range 118, C.dF_m1 u j * C.z j) +
        (∑ u ∈ Finset.range 118, |C.R_mat i u| *
          ∑ j ∈ Finset.range 118, C.A_rad u * |C.F_mid u j| * C.A_hi j * C.z j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]; ring
  have hfred_abs : |(R_op v + F_op v + R_op (F_op v)) k| ≤
      C_sc * ((∑ j ∈ Finset.range 118, |C.Eq_mat i j| * C.A_hi j * C.z j) +
        (∑ j ∈ Finset.range 118, C.dF_da_abs i j * C.z j) +
        (∑ u ∈ Finset.range 118, |C.R_mat i u| * ∑ j ∈ Finset.range 118, C.dF_m1 u j * C.z j) +
        (∑ u ∈ Finset.range 118, |C.R_mat i u| *
          ∑ j ∈ Finset.range 118, C.A_rad u * |C.F_mid u j| * C.A_hi j * C.z j)) +
      (3 / 10 ^ 6 : ℝ) * C_sc := by
    dsimp only at hfred hT1 hT2 hT3 hT4
    have hEq_sum :
        (1 / (T0 : ℝ)) * ∑ l : U',
          (C.R_mat i (cOf T0 k_split l.1) + C.F_mid i (cOf T0 k_split l.1) +
            ∑ u ∈ Finset.range 118, C.R_mat i u * C.A_mid u * C.F_mid u (cOf T0 k_split l.1)) *
            a_s l.1 * v l =
        (1 / (T0 : ℝ)) * ∑ l : U', C.Eq_mat i (cOf T0 k_split l.1) * a_s l.1 * v l := by
      congr 1; refine Finset.sum_congr rfl fun l _ => ?_
      rw [← C.hEq_mat i hi (cOf T0 k_split l.1) (hcbin l.1 l.2)]
    have hfred_eq : (R_op v + F_op v + R_op (F_op v)) k =
        ((1 / (T0 : ℝ)) * ∑ l : U',
          (C.R_mat i (cOf T0 k_split l.1) + C.F_mid i (cOf T0 k_split l.1) +
            ∑ u ∈ Finset.range 118, C.R_mat i u * C.A_mid u * C.F_mid u (cOf T0 k_split l.1)) *
            a_s l.1 * v l) +
        ((1 / (T0 : ℝ)) * ∑ l : U',
          (F_ker_clean C T0 T A B k_split k.1 l.1 - C.F_mid i (cOf T0 k_split l.1)) * a_s l.1 * v l) +
        (∑ u ∈ Finset.range 118, C.R_mat i u *
          ((1 / (T0 : ℝ)) * ∑ l : U',
            ((1 / (T0 : ℝ)) * ∑ p : U',
              if cOf T0 k_split p.1 = u then a_s p.1 * (F_ker_clean C T0 T A B k_split p.1 l.1 - C.F_mid u (cOf T0 k_split l.1)) else 0) *
              a_s l.1 * v l)) +
        (∑ u ∈ Finset.range 118, C.R_mat i u *
          (((1 / (T0 : ℝ)) * ∑ p : U', if cOf T0 k_split p.1 = u then a_s p.1 else 0) - C.A_mid u) *
          ((1 / (T0 : ℝ)) * ∑ l : U', C.F_mid u (cOf T0 k_split l.1) * a_s l.1 * v l)) := hfred
    rw [hfred_eq, hEq_sum]
    set S1 := (1 / (T0 : ℝ)) * ∑ l : U', C.Eq_mat i (cOf T0 k_split l.1) * a_s l.1 * v l
    set S2 := (1 / (T0 : ℝ)) * ∑ l : U', (F_ker_clean C T0 T A B k_split k.1 l.1 - C.F_mid i (cOf T0 k_split l.1)) * a_s l.1 * v l
    set S3 := ∑ u ∈ Finset.range 118, C.R_mat i u *
      ((1 / (T0 : ℝ)) * ∑ l : U',
        ((1 / (T0 : ℝ)) * ∑ p : U',
          if cOf T0 k_split p.1 = u then a_s p.1 * (F_ker_clean C T0 T A B k_split p.1 l.1 - C.F_mid u (cOf T0 k_split l.1)) else 0) *
          a_s l.1 * v l)
    set S4 := ∑ u ∈ Finset.range 118, C.R_mat i u *
      (((1 / (T0 : ℝ)) * ∑ p : U', if cOf T0 k_split p.1 = u then a_s p.1 else 0) - C.A_mid u) *
      ((1 / (T0 : ℝ)) * ∑ l : U', C.F_mid u (cOf T0 k_split l.1) * a_s l.1 * v l)
    have htri : |S1 + S2 + S3 + S4| ≤ |S1| + |S2| + |S3| + |S4| := by
      linarith only [abs_add_le (S1 + S2 + S3) S4, abs_add_le (S1 + S2) S3, abs_add_le S1 S2]
    nlinarith only [htri, hT1, hT2, hT3, hT4, hC_nn]
  rw [hsplit_main]
  have htri_main : |-((R_op v + F_op v + R_op (F_op v)) k) - (tiny k + (R_op tiny) k)| ≤
      |(R_op v + F_op v + R_op (F_op v)) k| + |tiny k| + |(R_op tiny) k| := by
    have h1 := abs_sub (-((R_op v + F_op v + R_op (F_op v)) k)) (tiny k + (R_op tiny) k)
    rw [abs_neg] at h1
    linarith [h1, abs_add_le (tiny k) ((R_op tiny) k)]
  have hKz_mul := mul_le_mul_of_nonneg_left hKz hC_nn
  rw [hKz_eq] at hKz_mul
  nlinarith only [htri_main, hfred_abs, htiny_bd k, hR_tiny_bd, hKz_mul, hC_nn]

/-! ### Section 6: Exponential Weight Cap, Finishing Marginal Lower Bound, and Master Bin Solver -/

/-- Pointwise exponential-tilted baseline weight cap `0 ≤ binWeight t ≤ (1001/1000) * C.C_w0 * T0^(-m)`. -/
theorem binWeight_bounds_exp (C : CellRealBounds) {T0 T A B k_split : ℕ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    {t : List ℕ × ℕ} (ht : t ∈ binTuples T0 T A B k_split) :
    0 ≤ binWeight C T0 T A B k_split t ∧
      binWeight C T0 T A B k_split t ≤ ((1001 / 1000 : ℝ) * C.C_w0) * (T0 : ℝ) ^ (-(t.1.length : ℤ)) := by
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos_nat : 0 < T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr hT0_pos_nat
  have hT0_24 : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  set U' := U_good T0 T A B k_split
  set a_s := aShell C T0 T A B k_split
  -- `exp(32000 / T0) ≤ 1 + 1 / 10000`.
  have hexp_eps : Real.exp (32000 / (T0 : ℝ)) ≤ 1 + 1 / 10000 := by
    have hlt1 : (32000 : ℝ) / (T0 : ℝ) < (1 : ℕ) := by
      push_cast; rw [div_lt_one hT0_pos]; linarith
    have h1 := exp_le_inv_pow_sub_one (x := 32000 / (T0 : ℝ)) 1 (by decide) hlt1
    simp only [Nat.cast_one, div_one, pow_one] at h1
    have hpos : 0 < 1 - 32000 / (T0 : ℝ) := by linarith [hlt1]
    have hinv : (1 - 32000 / (T0 : ℝ))⁻¹ ≤ 1 + 1 / 10000 := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      have htiny : (32000 : ℝ) / (T0 : ℝ) ≤ 1 / 20000 := by rw [div_le_iff₀ hT0_pos]; linarith
      nlinarith
    exact le_trans h1 hinv
  -- Per-shell tilt bound: `a_s s * exp(α * s / T0) ≤ (1 + 1/10000) * a_hi q * (1/(1 - α*(72+q+1)/1200/1024))^1024`.
  have htilt_shell : ∀ s ∈ U',
      let q := qOf T0 k_split s
      a_s s * Real.exp (C.α * (s : ℝ) / (T0 : ℝ)) ≤
        (1 + 1 / 10000 : ℝ) * (C.a_hi q * (1 / (1 - C.α * ((72 + (q : ℝ) + 1) / 1200) / 1024)) ^ 1024) := by
    intro s hsU q
    have hsI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hsU).1
    have hq : q < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hsI.2
    have hqR : (q : ℝ) ≤ 707 := by exact_mod_cast (by omega : q ≤ 707)
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hsU
    have hcoord := (qOf_coord_bounds hT0_12 hA_lo hB_hi hks_lo hks_hi hsI.1 hsI.2).2
    have hα := C.hα_bounds
    have harg : C.α * (s : ℝ) / (T0 : ℝ) ≤ C.α * ((72 + (q : ℝ) + 1) / 1200) + 32000 / (T0 : ℝ) := by
      have h1 : C.α * ((s : ℝ) / (T0 : ℝ)) ≤ C.α * ((72 + (q : ℝ) + 1) / 1200 + 2000 / (T0 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcoord hα.1
      have h2 : C.α * (2000 / (T0 : ℝ)) ≤ 32000 / (T0 : ℝ) := by
        have : C.α * 2000 ≤ 32000 := by linarith
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right this hT0_pos.le
      have hrew : C.α * (s : ℝ) / (T0 : ℝ) = C.α * ((s : ℝ) / (T0 : ℝ)) := by ring
      linarith
    have hlt1024 : C.α * ((72 + (q : ℝ) + 1) / 1200) < (1024 : ℕ) := by
      push_cast; nlinarith
    have hexp_q : Real.exp (C.α * ((72 + (q : ℝ) + 1) / 1200)) ≤
        (1 / (1 - C.α * ((72 + (q : ℝ) + 1) / 1200) / 1024)) ^ 1024 := by
      have h := exp_le_inv_pow_sub_one (x := C.α * ((72 + (q : ℝ) + 1) / 1200)) 1024 (by decide) hlt1024
      simpa only [Nat.cast_ofNat, one_div] using h
    have hexp_s : Real.exp (C.α * (s : ℝ) / (T0 : ℝ)) ≤
        (1 / (1 - C.α * ((72 + (q : ℝ) + 1) / 1200) / 1024)) ^ 1024 * (1 + 1 / 10000 : ℝ) := by
      calc Real.exp (C.α * (s : ℝ) / (T0 : ℝ))
          ≤ Real.exp (C.α * ((72 + (q : ℝ) + 1) / 1200) + 32000 / (T0 : ℝ)) := Real.exp_le_exp.mpr harg
        _ = Real.exp (C.α * ((72 + (q : ℝ) + 1) / 1200)) * Real.exp (32000 / (T0 : ℝ)) := Real.exp_add _ _
        _ ≤ (1 / (1 - C.α * ((72 + (q : ℝ) + 1) / 1200) / 1024)) ^ 1024 * (1 + 1 / 10000 : ℝ) :=
            mul_le_mul hexp_q hexp_eps (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hexp_q)
    have ha_nn : 0 ≤ a_s s := by linarith [ha.2.2.1]
    have hmul := mul_le_mul ha.2.1 hexp_s (Real.exp_pos _).le (by linarith [ha.2.1, ha.2.2.1])
    linarith [show C.a_hi q * ((1 / (1 - C.α * ((72 + (q : ℝ) + 1) / 1200) / 1024)) ^ 1024 * (1 + 1 / 10000 : ℝ)) =
      (1 + 1 / 10000 : ℝ) * (C.a_hi q * (1 / (1 - C.α * ((72 + (q : ℝ) + 1) / 1200) / 1024)) ^ 1024) by ring]
  -- Lower bound on `exp(α * T / T0)` via `exp_ge_pow_add_one 1024`.
  have hexp_negT : Real.exp (-(C.α * (T : ℝ) / (T0 : ℝ))) ≤
      1 / (1 + C.α * ((C.tL_num : ℝ) / 6400) / 1024) ^ 1024 := by
    have hα := C.hα_bounds
    have htL_nn : (0 : ℝ) ≤ (C.tL_num : ℝ) / 6400 := by positivity
    have hT_ge : (C.tL_num : ℝ) / 6400 ≤ (T : ℝ) / (T0 : ℝ) := by
      have hR : (C.tL_num : ℝ) * (T0 : ℝ) ≤ 6400 * (T : ℝ) := by exact_mod_cast hT_lo
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 6400) hT0_pos]
      linarith
    have harg_le : C.α * ((C.tL_num : ℝ) / 6400) ≤ C.α * (T : ℝ) / (T0 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hT_ge hα.1
      have hrew : C.α * ((T : ℝ) / (T0 : ℝ)) = C.α * (T : ℝ) / (T0 : ℝ) := by ring
      linarith
    have hpow := exp_ge_pow_add_one (x := C.α * ((C.tL_num : ℝ) / 6400)) 1024 (by decide)
      (mul_nonneg hα.1 htL_nn)
    have hpos : (0 : ℝ) < (1 + C.α * ((C.tL_num : ℝ) / 6400) / 1024) ^ 1024 :=
      pow_pos (by linarith [mul_nonneg hα.1 htL_nn]) 1024
    have hle_exp : (1 + C.α * ((C.tL_num : ℝ) / 6400) / 1024) ^ 1024 ≤ Real.exp (C.α * (T : ℝ) / (T0 : ℝ)) := by
      have hpow' : (1 + C.α * ((C.tL_num : ℝ) / 6400) / 1024) ^ 1024 ≤
          Real.exp (C.α * ((C.tL_num : ℝ) / 6400)) := by simpa only [Nat.cast_ofNat] using hpow
      exact le_trans hpow' (Real.exp_le_exp.mpr harg_le)
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hpos hle_exp
  have hM_fin_nn : 0 ≤ C.M_fin := by
    have hq228 : 228 < 708 := by decide
    have h1 := C.hM_fin 228 le_rfl hq228
    have ha := C.ha_hi_bounds 228 hq228
    have hden : (0 : ℝ) < 1 - C.α * ((72 + ((228 : ℕ) : ℝ) + 1) / 1200) / 1024 := by
      push_cast; nlinarith [C.hα_bounds.1, C.hα_bounds.2]
    exact le_trans (mul_nonneg (by linarith [ha.1]) (pow_nonneg (by positivity) 1024)) h1
  unfold binWeight
  exact ordBaselineWeight_bounds_exp
    (M_a := fun _ => (1 + 1 / 10000 : ℝ) * C.M_all)
    (M_b := fun _ => (1 + 1 / 10000 : ℝ) * C.M_fin)
    (α := C.α) (C_w0 := (1001 / 1000 : ℝ) * C.C_w0)
    hT0_pos_nat
    (fun _ _ s hsU => by
      have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hsU
      exact div_nonneg (by linarith [ha.2.2.1]) hT0_pos.le)
    (fun _ _ s hsU => by
      have hq : qOf T0 k_split s < 708 :=
        qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hsU).1).2
      have h1 := le_trans (htilt_shell s hsU)
        (mul_le_mul_of_nonneg_left (C.hM_all (qOf T0 k_split s) hq) (by norm_num))
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h1 hT0_pos.le)
    (fun _ _ fin hfinU _ => by
      have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hfinU
      linarith [ha.2.2.1])
    (fun _ _ fin hfinU hfc => by
      have hfinI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hfinU).1
      have hq : qOf T0 k_split fin < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hfinI.2
      have hq228 : 228 ≤ qOf T0 k_split fin :=
        (finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hfinI.1).mp hfc
      exact le_trans (htilt_shell fin hfinU)
        (mul_le_mul_of_nonneg_left (C.hM_fin (qOf T0 k_split fin) hq228 hq) (by norm_num)))
    (fun _ _ => mul_nonneg (by norm_num) C.hM_all_nn)
    (fun m hm => by
      have hm_le4 : m ≤ 4 := (Finset.mem_Icc.mp hm).2
      have hfac_pos : (0 : ℝ) < 1 / ((m.factorial : ℕ) : ℝ) :=
        div_pos one_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))
      have hpow_eps : (1 + 1 / 10000 : ℝ) ^ m * (1 + 1 / 10000 : ℝ) ≤ 1001 / 1000 := by
        have h1 : (1 + 1 / 10000 : ℝ) ^ m ≤ (1 + 1 / 10000 : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by norm_num) hm_le4
        have h2 : (1 + 1 / 10000 : ℝ) ^ 4 * (1 + 1 / 10000 : ℝ) ≤ 1001 / 1000 := by norm_num
        nlinarith
      have hrew : (1 / ((m.factorial : ℕ) : ℝ)) * Real.exp (-(C.α * (T : ℝ) / (T0 : ℝ))) *
            ((1 + 1 / 10000 : ℝ) * C.M_all) ^ m * ((1 + 1 / 10000 : ℝ) * C.M_fin) =
          ((1 + 1 / 10000 : ℝ) ^ m * (1 + 1 / 10000 : ℝ)) *
            ((1 / ((m.factorial : ℕ) : ℝ)) * Real.exp (-(C.α * (T : ℝ) / (T0 : ℝ))) *
              C.M_all ^ m * C.M_fin) := by rw [mul_pow]; ring
      rw [hrew]
      have hbase_nn : 0 ≤ (1 / ((m.factorial : ℕ) : ℝ)) * Real.exp (-(C.α * (T : ℝ) / (T0 : ℝ))) *
          C.M_all ^ m * C.M_fin :=
        mul_nonneg (mul_nonneg (mul_nonneg hfac_pos.le (Real.exp_pos _).le)
          (pow_nonneg C.hM_all_nn m)) hM_fin_nn
      have hbase_le : (1 / ((m.factorial : ℕ) : ℝ)) * Real.exp (-(C.α * (T : ℝ) / (T0 : ℝ))) *
          C.M_all ^ m * C.M_fin ≤ C.C_w0 := by
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_negT hfac_pos.le)
            (pow_nonneg C.hM_all_nn m)) hM_fin_nn
        exact le_trans h1 (C.hC_w0 m hm)
      exact mul_le_mul hpow_eps hbase_le hbase_nn (by norm_num))
    ht

/-- Finishing-shell marginal lower bound `(1/1000) * R j ≤ (1/20) * finMarginal binTuples binWeight j`. -/
theorem finMarginal_bin_lower (C : CellRealBounds) {T0 T A B k_split j : ℕ} {R R' : ℕ → ℝ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hR_band1 : ∀ k ∈ Finset.Icc A (k_split - 1),
      |(k : ℝ) * R k - (1 - ((k : ℝ) / T0) / (1 - (k : ℝ) / T0))| ≤
        (55 / 1000) * (((k : ℝ) / T0) / (1 - (k : ℝ) / T0)) + (6 / 1000))
    (hR_band2 : ∀ k ∈ Finset.Icc (k_split + 8) B,
      |(k : ℝ) * R k - (9875 / 10000)| ≤ 21 / 1000)
    (hpeel_shift : 0 ≤ R j - R' j ∧ (j : ℝ) * (R j - R' j) ≤ 250 / (T0 : ℝ))
    (hjU : j ∈ U_good T0 T A B k_split) (hfc : finCut T0 ≤ j) :
    (1 / 1000 : ℝ) * R j ≤ (1 - C.η) * finMarginal (binTuples T0 T A B k_split)
      (binWeight C T0 T A B k_split) j := by
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  set U' := U_good T0 T A B k_split
  set a_s := aShell C T0 T A B k_split
  set q := qOf T0 k_split j
  have hjI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hjU).1
  have hq : q < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hjI.2
  have hq228 : 228 ≤ q := (finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hjI.1).mp hfc
  -- Verify `m1_fin_lo q ≤ if T - j ∈ U' ∧ T - j < j then a_s (T - j) else 0`.
  have hm1_le : C.m1_fin_lo q ≤ if T - j ∈ U' ∧ T - j < j then a_s (T - j) else 0 := by
    rcases C.hm1_fin_spec q hq228 hq with h0 | ⟨hlo, hhi, hspec⟩
    · rw [h0]
      split_ifs with hc
      · have ha := aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hc.1
        linarith [ha.2.2.1]
      · exact le_rfl
    · have hst : strictPartnerIn C.tL_num C.tR_num q := ⟨hlo, by omega⟩
      have hTjU : T - j ∈ U' := by
        by_contra hnot
        exact (no_partner_props_of_not_mem C hT0_12 hA_lo hA_hi hB_lo hB_hi
          hks_lo hks_hi hT_lo hT_hi hjU hnot).1 hst
      have ⟨_, hisP, _, _⟩ := partner_props_of_mem C hT0_12 hA_lo hA_hi hB_lo hB_hi
        hks_lo hks_hi hT_lo hT_hi hjU hTjU
      set qp := qOf T0 k_split (T - j)
      have hqp_lt_q : qp < q := by
        have h1 : qp ≤ partnerQMax C.tR_num q := hisP.2.1
        have h2 : partnerQMax C.tR_num q ≤ Int.toNat ((3 * (C.tR_num : ℤ) - 16 * (72 + (q : ℤ)) - 16 * 72 - 1) / 16) :=
          min_le_right _ _
        omega
      have hTj_lt_j : T - j < j := by
        by_contra hge
        have hle : j ≤ T - j := Nat.le_of_not_lt hge
        have hqm := qOf_mono hT0_12 hA_lo hks_lo hks_hi hjI.1 hle
        exact absurd hqp_lt_q (Nat.not_lt.mpr hqm)
      rw [ite_eq_left ⟨hTjU, hTj_lt_j⟩]
      have hap := aShell_partner_eq C hT0_12 hA_lo hB_hi hks_lo hks_hi hT_lo hjU
      dsimp only [a_s]; rw [hap]
      exact hspec qp hisP hqp_lt_q
  -- Invoke `finMarginal_ord_lower`.
  obtain ⟨y, hy_lo, hy_hi, hfm⟩ := finMarginal_ord_lower
    (a_s := a_s) (a_lo := C.a_lo) (m1_lo := C.m1_fin_lo q)
    hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi C.htL_lo C.ht_le C.htR_hi
    (fun q' hq' => by linarith [(C.ha_lo_bounds q' hq').1])
    (fun q' hq' => (C.ha_lo_bounds q' hq').2)
    (fun x hx => (aShell_bounds C hT0_12 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hx).1)
    hjU hfc (C.hm1_fin_nn q hq228 hq) hm1_le
  have hfin_cert := C.hfin_lo q hq228 hq y hy_lo hy_hi
  -- Upper bound `T0 * R j ≤ RstarQ q (losF q) + ErrFQ q`.
  have hT0R_le : (T0 : ℝ) * R j ≤ RstarQ q (losF q) + ErrFQ q := by
    have herr := errTrue_abs_le hT0 hA_lo hB_hi hks_lo hks_hi hR_band1 hR_band2 hpeel_shift hjU
    have h1 : |(T0 : ℝ) * R j - RstarQ q (clampB q ((j : ℝ) / (T0 : ℝ)))| ≤ ErrFQ q := by
      linarith [abs_nonneg ((T0 : ℝ) * (R j - R' j))]
    have h2 : (T0 : ℝ) * R j ≤ RstarQ q (clampB q ((j : ℝ) / (T0 : ℝ))) + ErrFQ q := by
      linarith [(abs_le.mp h1).2]
    have hbcl_ge : losF q ≤ clampB q ((j : ℝ) / (T0 : ℝ)) := le_max_left _ _
    have hbcl_le : clampB q ((j : ℝ) / (T0 : ℝ)) ≤ losF q + 1 / 1200 :=
      max_le (by linarith) (min_le_left _ _)
    have hqR : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hlo_pos : (0 : ℝ) < losF q := by unfold losF; linarith
    have hR_le : RstarQ q (clampB q ((j : ℝ) / (T0 : ℝ))) ≤ RstarQ q (losF q) := by
      unfold RstarQ
      split_ifs with hq348
      · have hq347 : (q : ℝ) ≤ 347 := by exact_mod_cast (by omega : q ≤ 347)
        exact Rstar1_antitone hlo_pos hbcl_ge (by unfold losF at hbcl_le; linarith)
      · exact Rstar3_antitone hlo_pos hbcl_ge
    linarith
  have hmul_T0 : (1 / 1000 : ℝ) * ((T0 : ℝ) * R j) ≤
      (1 - C.η) * ((T0 : ℝ) * finMarginal (binTuples T0 T A B k_split)
        (binWeight C T0 T A B k_split) j) := by
    have h1 : (1 / 1000 : ℝ) * ((T0 : ℝ) * R j) ≤ (1 / 1000 : ℝ) * (RstarQ q (losF q) + ErrFQ q) :=
      mul_le_mul_of_nonneg_left hT0R_le (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hfm (by linarith [C.hη_bounds.2] : (0 : ℝ) ≤ 1 - C.η)
    unfold binTuples binWeight
    linarith only [h1, hfin_cert, h2]
  refine le_of_mul_le_mul_left ?_ hT0_pos
  linarith only [hmul_T0]

/-- Master Stage 4.2 bin solver on a verified cell `CellRealBounds`: produces a solved bin weight
`W_bin` on `binTuples` with `0 ≤ W_bin t ≤ 19400 * T0^(-m)`, exact residual marginal `R'`, and
`(1/1000) * R j` finishing marginal lower bound on `U_good`. -/
theorem solve_bin_of_real_bounds (C : CellRealBounds) {T0 T A B k_split : ℕ} {R R' : ℕ → ℝ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : C.tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ C.tR_num * T0)
    (hR_band1 : ∀ j ∈ Finset.Icc A (k_split - 1),
      |(j : ℝ) * R j - (1 - ((j : ℝ) / T0) / (1 - (j : ℝ) / T0))| ≤
        (55 / 1000) * (((j : ℝ) / T0) / (1 - (j : ℝ) / T0)) + (6 / 1000))
    (hR_band2 : ∀ j ∈ Finset.Icc (k_split + 8) B,
      |(j : ℝ) * R j - (9875 / 10000)| ≤ 21 / 1000)
    (hpeel_shift : ∀ j ∈ U_good T0 T A B k_split,
      0 ≤ R j - R' j ∧ (j : ℝ) * (R j - R' j) ≤ 250 / (T0 : ℝ)) :
    ∃ W_bin : (List ℕ × ℕ) → ℝ,
      (∀ t ∈ binTuples T0 T A B k_split,
        0 ≤ W_bin t ∧ W_bin t ≤ 19400 * (T0 : ℝ) ^ (-(t.1.length : ℤ))) ∧
      (∀ k ∈ U_good T0 T A B k_split, marginal (binTuples T0 T A B k_split) W_bin k = R' k) ∧
      (∀ j ∈ U_good T0 T A B k_split, finCut T0 ≤ j →
        (1 / 1000 : ℝ) * R j ≤ finMarginal (binTuples T0 T A B k_split) W_bin j) := by
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos_nat : 0 < T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr hT0_pos_nat
  have hT0_24 : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hT_pos_nat : 0 < T := by
    have := le_trans (Nat.mul_le_mul_right T0 C.htL_lo) hT_lo; omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos_nat
  set U' := U_good T0 T A B k_split
  set a_s := aShell C T0 T A B k_split
  let B0_inv := partialBlock2x2InvLinear T U' (dB0 C T0 T A B k_split) (cB0 C T0 T A B k_split)
  let R_op := coarseKernelLinear T0 U' (cOf T0 k_split) a_s C.R_mat
  let A_op := (LinearMap.id + R_op).comp B0_inv
  have hcbin : ∀ k ∈ U', cOf T0 k_split k < 118 := fun k hk =>
    cOf_lt_118 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).2
  -- Prove `C.z (cOf k.1) ≤ C.η * linWeight C.c0 (1 - 5 * C.c0) T k.1`.
  have hz_le_lin : ∀ k : U', C.z (cOf T0 k_split k.1) ≤
      C.η * linWeight C.c0 (1 - 5 * C.c0) T k.1 := by
    intro k
    set i := cOf T0 k_split k.1
    set q := qOf T0 k_split k.1
    have hi : i < 118 := hcbin k.1 k.2
    have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp k.2).1
    have h6i_le_q : (6 * (i : ℝ)) ≤ (q : ℝ) := by
      have : 6 * i ≤ q := by dsimp only [i, q, cOf]; omega
      exact_mod_cast this
    have hcoord := (qOf_coord_bounds hT0_12 hA_lo hB_hi hks_lo hks_hi hkI.1 hkI.2).1
    have htR_pos : (0 : ℝ) < (C.tR_num : ℝ) / 6400 := by
      have : (4800 : ℝ) ≤ (C.tR_num : ℝ) := by exact_mod_cast le_trans C.htL_lo C.ht_le
      linarith
    have hT_le_tR : (T : ℝ) / (T0 : ℝ) ≤ (C.tR_num : ℝ) / 6400 := by
      have hR : 6400 * (T : ℝ) ≤ (C.tR_num : ℝ) * (T0 : ℝ) := by exact_mod_cast hT_hi
      rw [div_le_div_iff₀ hT0_pos (by norm_num : (0 : ℝ) < 6400)]
      linarith
    have hT_ge_34 : (3 / 4 : ℝ) ≤ (T : ℝ) / (T0 : ℝ) := by
      have h1 : 4800 * T0 ≤ 6400 * T := le_trans (Nat.mul_le_mul_right T0 C.htL_lo) hT_lo
      have hR : 4800 * (T0 : ℝ) ≤ 6400 * (T : ℝ) := by exact_mod_cast h1
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hT0_pos]; linarith
    have hk_div_T0 : ((72 + 6 * (i : ℝ)) / 1200) - 2000 / (T0 : ℝ) ≤ (k.1 : ℝ) / (T0 : ℝ) := by
      linarith
    have hq_nn : (0 : ℝ) ≤ (72 + 6 * (i : ℝ)) / 1200 := by positivity
    have hfrac_ge : ((72 + 6 * (i : ℝ)) / 1200) / ((C.tR_num : ℝ) / 6400) - 4000 / (T0 : ℝ) ≤
        (k.1 : ℝ) / (T : ℝ) := by
      have h1 : ((72 + 6 * (i : ℝ)) / 1200) / ((C.tR_num : ℝ) / 6400) ≤
          ((72 + 6 * (i : ℝ)) / 1200) / ((T : ℝ) / (T0 : ℝ)) :=
        div_le_div_of_nonneg_left hq_nn (by linarith) hT_le_tR
      have h2 : ((72 + 6 * (i : ℝ)) / 1200 - 2000 / (T0 : ℝ)) / ((T : ℝ) / (T0 : ℝ)) ≤
          ((k.1 : ℝ) / (T0 : ℝ)) / ((T : ℝ) / (T0 : ℝ)) :=
        div_le_div_of_nonneg_right hk_div_T0 (by linarith)
      have h3 : ((k.1 : ℝ) / (T0 : ℝ)) / ((T : ℝ) / (T0 : ℝ)) = (k.1 : ℝ) / (T : ℝ) :=
        div_div_div_cancel_right₀ hT0_pos.ne' _ _
      have h4 : (2000 / (T0 : ℝ)) / ((T : ℝ) / (T0 : ℝ)) ≤ 4000 / (T0 : ℝ) := by
        have hrew : (2000 / (T0 : ℝ)) / ((T : ℝ) / (T0 : ℝ)) = 2000 / (T : ℝ) :=
          div_div_div_cancel_right₀ hT0_pos.ne' _ _
        rw [hrew, div_le_div_iff₀ hT_pos hT0_pos]
        have : (3 / 4 : ℝ) * (T0 : ℝ) ≤ (T : ℝ) := (le_div_iff₀ hT0_pos).mp hT_ge_34
        linarith
      rw [h3, sub_div] at h2
      linarith
    have hkT_ge : (1 / 20 : ℝ) ≤ (k.1 : ℝ) / (T : ℝ) := by
      have h1 : (6 / 100 : ℝ) - 2000 / (T0 : ℝ) ≤ (k.1 : ℝ) / (T0 : ℝ) := by
        have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; linarith
      have hT_le2 : (T : ℝ) / (T0 : ℝ) ≤ 101 / 100 := by
        have h1' : 6400 * T ≤ 6408 * T0 := le_trans hT_hi (Nat.mul_le_mul_right T0 C.htR_hi)
        have hR : 6400 * (T : ℝ) ≤ 6408 * (T0 : ℝ) := by exact_mod_cast h1'
        rw [div_le_div_iff₀ hT0_pos (by norm_num : (0 : ℝ) < 100)]; linarith
      have htiny : (2000 : ℝ) / (T0 : ℝ) ≤ 1 / 1000 := by rw [div_le_iff₀ hT0_pos]; linarith
      have hpos_div : (0 : ℝ) < (T : ℝ) / (T0 : ℝ) := by linarith
      have : (1 / 20 : ℝ) * ((T : ℝ) / (T0 : ℝ)) ≤ (k.1 : ℝ) / (T0 : ℝ) := by nlinarith
      have hrew : (k.1 : ℝ) / (T : ℝ) = ((k.1 : ℝ) / (T0 : ℝ)) / ((T : ℝ) / (T0 : ℝ)) :=
        (div_div_div_cancel_right₀ hT0_pos.ne' _ _).symm
      rw [hrew, le_div_iff₀ hpos_div]; exact this
    have hlin_ge : (1 / 20 : ℝ) ≤ linWeight C.c0 (1 - 5 * C.c0) T k.1 := by
      unfold linWeight
      have hc0 := C.hc0_bounds
      nlinarith
    have hlin_comp : C.c0 + (1 - 5 * C.c0) * (((72 + 6 * (i : ℝ)) / 1200) / ((C.tR_num : ℝ) / 6400)) ≤
        linWeight C.c0 (1 - 5 * C.c0) T k.1 + 4000 / (T0 : ℝ) := by
      unfold linWeight
      have hc0 := C.hc0_bounds
      have h1 : (1 - 5 * C.c0) * (((72 + 6 * (i : ℝ)) / 1200) / ((C.tR_num : ℝ) / 6400) - 4000 / (T0 : ℝ)) ≤
          (1 - 5 * C.c0) * ((k.1 : ℝ) / (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hfrac_ge (by linarith)
      have h2 : (1 - 5 * C.c0) * (4000 / (T0 : ℝ)) ≤ 4000 / (T0 : ℝ) := by
        have : (0 : ℝ) ≤ 4000 / (T0 : ℝ) := by positivity
        nlinarith
      linarith
    have htiny : (C.η - 1 / 1000) * (4000 / (T0 : ℝ)) ≤ (1 / 1000 : ℝ) * (1 / 20 : ℝ) := by
      have h4k : (4000 : ℝ) / (T0 : ℝ) ≤ 1 / 20000 := by rw [div_le_iff₀ hT0_pos]; linarith
      have h4k_nn : (0 : ℝ) ≤ 4000 / (T0 : ℝ) := by positivity
      nlinarith only [C.hη_bounds.1, C.hη_bounds.2, h4k, h4k_nn]
    have hzi := C.hz_le i hi
    have hmul_comp := mul_le_mul_of_nonneg_left hlin_comp (by linarith [C.hη_bounds.1] : (0 : ℝ) ≤ C.η - 1 / 1000)
    nlinarith only [hzi, hmul_comp, hlin_ge, htiny]
  exact solve_bin_of_super_solution (fin_cut := finCut T0) (R := R) (R' := R')
    A_op (fun k : U' => C.z (cOf T0 k_split k.1))
    (fun k : U' => C.Kz (cOf T0 k_split k.1))
    (fun k : U' => C.b_tot (cOf T0 k_split k.1))
    (c0 := C.c0) (c1 := 1 - 5 * C.c0) (ρ := 80 / 100) (η := C.η)
    (C_w0 := (1001 / 1000 : ℝ) * C.C_w0)
    hT_pos_nat hT0_pos_nat C.hc0_bounds.1 (by linarith)
    (by linarith [C.hη_bounds.1]) (by linarith [C.hη_bounds.2]) (by norm_num)
    (by nlinarith only [C.hη_bounds.2, C.hC_w0_nn, C.hC_cap])
    (ordStrictTuples_subset_strictTuples (by unfold finCut; omega) (fun _ _ => le_rfl))
    (fun t ht => binWeight_bounds_exp C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi ht)
    (fun k => by linarith [(C.hz_bounds _ (hcbin k.1 k.2)).1])
    hz_le_lin
    (fun k => C.hKz_le _ (hcbin k.1 k.2))
    (fun k => C.hsuper _ (hcbin k.1 k.2))
    (fun v C_sc hC_nn hv k =>
      contraction_bin_bound C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi v hC_nn hv k)
    (fun p =>
      rhs_bin_bound C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi hR_band1 hR_band2 hpeel_shift p)
    (fun j hjU hfc =>
      finMarginal_bin_lower C hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi
        hR_band1 hR_band2 (hpeel_shift j hjU) hjU hfc)

end Erdos390Stage4ShellsCertOp
