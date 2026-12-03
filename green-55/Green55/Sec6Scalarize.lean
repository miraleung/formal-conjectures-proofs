/-
Copyright 2026 The Formal Conjectures Authors and Mira Leung.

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

public import Green55.Sec5Separating

@[expose] public section

namespace Green55

open scoped BigOperators
open Complex
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

section EigenbasisScalarization

open scoped Matrix
open Matrix
open SeparatingFields (mingapM mingapM_nonneg mingapM_le_gap mingapM_pos_of_injective
  abs_mingapM_sub_le antitone_eq_of_map_eq hermitian_eigenvalues₀_map_eq
  roots_prod_X_sub_C_eq mingapM_conj_unitary)

/- Section 6: Translation in a Controlled Eigenbasis (Proposition 5.3). -/

/-- Sub-accuracy `t = e / 100` used inside Proposition 5.3. -/
noncomputable def scalarizeT (e : ℝ) : ℝ := e / 100

/-- Grid size for choosing the spectral-gap threshold `v_* ∈ [γ/2, γ]`. -/
noncomputable def scalarizeQg (r : ℕ) (e : ℝ) : ℕ :=
  Nat.ceil (4000 * (r : ℝ) / (scalarizeT e) ^ 2) + 1

/-- Gap avoidance half-width `θ_g = γ / (8 * Q_g)`. -/
noncomputable def scalarizeThetaG (r : ℕ) (γ e : ℝ) : ℝ :=
  γ / (8 * (scalarizeQg r e : ℝ))

/-- Grid size for choosing the pivot-norm threshold `v_p ∈ [1/(3√r), 1/(2√r)]`. -/
noncomputable def scalarizeQp (r : ℕ) (e : ℝ) : ℕ :=
  Nat.ceil (4000 * (r : ℝ) ^ 3 / (scalarizeT e) ^ 2) + 1

/-- Pivot avoidance half-width `θ_p = 1 / (24 * √r * Q_p)`. -/
noncomputable def scalarizeThetaP (r : ℕ) (e : ℝ) : ℝ :=
  1 / (24 * Real.sqrt (r : ℝ) * (scalarizeQp r e : ℝ))

/-- Operator-norm cell-stability radius `d_*`. -/
noncomputable def scalarizeDStar (r : ℕ) (γ e : ℝ) : ℝ :=
  min (scalarizeThetaG r γ e / 8)
    (min (γ * scalarizeThetaP r e / 64)
      (γ * scalarizeT e / (3840 * (r : ℝ))))

/-- Required L² Frobenius accuracy `a` for the step approximation `A_approx` to `A_star`. -/
noncomputable def scalarizeA (r : ℕ) (γ e : ℝ) : ℝ :=
  scalarizeT e * scalarizeDStar r γ e / (100 * ((r : ℝ) + 1))

lemma scalarizeT_pos {e : ℝ} (he : 0 < e) : 0 < scalarizeT e := by
  unfold scalarizeT; positivity

lemma scalarizeQg_pos (r : ℕ) (e : ℝ) : 0 < scalarizeQg r e := by
  unfold scalarizeQg; omega

lemma scalarizeQp_pos (r : ℕ) (e : ℝ) : 0 < scalarizeQp r e := by
  unfold scalarizeQp; omega

lemma scalarizeThetaG_pos (r : ℕ) {γ e : ℝ} (hγ : 0 < γ) :
    0 < scalarizeThetaG r γ e := by
  unfold scalarizeThetaG
  have hq : (0 : ℝ) < (scalarizeQg r e : ℝ) := Nat.cast_pos.mpr (scalarizeQg_pos r e)
  positivity

lemma scalarizeThetaP_pos {r : ℕ} (hr : 2 ≤ r) (e : ℝ) :
    0 < scalarizeThetaP r e := by
  unfold scalarizeThetaP
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : (0 : ℝ) < (scalarizeQp r e : ℝ) := Nat.cast_pos.mpr (scalarizeQp_pos r e)
  positivity

lemma scalarizeDStar_pos {r : ℕ} (hr : 2 ≤ r) {γ e : ℝ} (hγ : 0 < γ) (he : 0 < e) :
    0 < scalarizeDStar r γ e := by
  unfold scalarizeDStar
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have htg := scalarizeThetaG_pos r hγ (e := e)
  have htp := scalarizeThetaP_pos hr e
  have ht := scalarizeT_pos he
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

lemma scalarizeA_pos {r : ℕ} (hr : 2 ≤ r) {γ e : ℝ} (hγ : 0 < γ) (he : 0 < e) :
    0 < scalarizeA r γ e := by
  unfold scalarizeA
  have ht := scalarizeT_pos he
  have hd := scalarizeDStar_pos hr hγ he
  positivity

/-- Explicit polynomial lower bound on `scalarizeA r γ e` (independent of `|G|`). -/
lemma scalarizeA_ge_poly {r : ℕ} (hr : 2 ≤ r) {γ e : ℝ}
    (hγ : 0 < γ) (he : 0 < e) (he1 : e ≤ 1 / 2) :
    γ * e ^ 3 / (10 ^ 16 * (r : ℝ) ^ 5) ≤ scalarizeA r γ e := by
  have hr1 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  set t : ℝ := scalarizeT e
  have ht : 0 < t := scalarizeT_pos he
  have ht_le : t ≤ 1 / 200 := by dsimp only [t, scalarizeT]; linarith
  have hrt2 : (1 : ℝ) ≤ (r : ℝ) / t ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ht)]
    nlinarith
  have hQg_le : (scalarizeQg r e : ℝ) ≤ 4002 * (r : ℝ) / t ^ 2 := by
    unfold scalarizeQg
    push_cast
    change (Nat.ceil (4000 * (r : ℝ) / t ^ 2) : ℝ) + 1 ≤ 4002 * (r : ℝ) / t ^ 2
    have hceil : (Nat.ceil (4000 * (r : ℝ) / t ^ 2) : ℝ) < 4000 * (r : ℝ) / t ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdiff : 4002 * (r : ℝ) / t ^ 2 - 4000 * (r : ℝ) / t ^ 2 = 2 * ((r : ℝ) / t ^ 2) := by
      ring
    linarith
  have hQp_le : (scalarizeQp r e : ℝ) ≤ 4002 * (r : ℝ) ^ 3 / t ^ 2 := by
    unfold scalarizeQp
    push_cast
    change (Nat.ceil (4000 * (r : ℝ) ^ 3 / t ^ 2) : ℝ) + 1 ≤ 4002 * (r : ℝ) ^ 3 / t ^ 2
    have hceil : (Nat.ceil (4000 * (r : ℝ) ^ 3 / t ^ 2) : ℝ) <
        4000 * (r : ℝ) ^ 3 / t ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hrt3 : (1 : ℝ) ≤ (r : ℝ) ^ 3 / t ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos ht)]
      nlinarith [sq_nonneg ((r : ℝ) - 1)]
    have hdiff : 4002 * (r : ℝ) ^ 3 / t ^ 2 - 4000 * (r : ℝ) ^ 3 / t ^ 2 =
        2 * ((r : ℝ) ^ 3 / t ^ 2) := by ring
    linarith
  have hQg_pos : (0 : ℝ) < (scalarizeQg r e : ℝ) := Nat.cast_pos.mpr (scalarizeQg_pos r e)
  have hQp_pos : (0 : ℝ) < (scalarizeQp r e : ℝ) := Nat.cast_pos.mpr (scalarizeQp_pos r e)
  have hsqrt_le : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
    conv_rhs => rw [← Real.sqrt_sq hrpos.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hd_lo : γ * t ^ 2 / (6200000 * (r : ℝ) ^ 4) ≤ scalarizeDStar r γ e := by
    unfold scalarizeDStar
    refine le_min ?_ (le_min ?_ ?_)
    · unfold scalarizeThetaG
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 8 * (scalarizeQg r e : ℝ) * 8 ≤ 8 * (4002 * (r : ℝ) / t ^ 2) * 8 := by linarith
      have h2 : γ * t ^ 2 * (8 * (scalarizeQg r e : ℝ) * 8) ≤
          γ * t ^ 2 * (8 * (4002 * (r : ℝ) / t ^ 2) * 8) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : γ * t ^ 2 * (8 * (4002 * (r : ℝ) / t ^ 2) * 8) = 256128 * γ * (r : ℝ) := by
        field_simp [ht.ne']; ring
      have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
        nlinarith [sq_nonneg ((r : ℝ) - 1)]
      nlinarith
    · unfold scalarizeThetaP
      have hmul_pos : 0 < 24 * Real.sqrt (r : ℝ) * (scalarizeQp r e : ℝ) := by positivity
      rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 24 * Real.sqrt (r : ℝ) * (scalarizeQp r e : ℝ) * 64 ≤
          24 * (r : ℝ) * (4002 * (r : ℝ) ^ 3 / t ^ 2) * 64 := by
        have hstep1 : 24 * Real.sqrt (r : ℝ) * (scalarizeQp r e : ℝ) ≤
            24 * (r : ℝ) * (scalarizeQp r e : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hQp_pos.le
        have hstep2 : 24 * (r : ℝ) * (scalarizeQp r e : ℝ) ≤
            24 * (r : ℝ) * (4002 * (r : ℝ) ^ 3 / t ^ 2) :=
          mul_le_mul_of_nonneg_left hQp_le (by positivity)
        linarith
      have h2 : γ * t ^ 2 * (24 * Real.sqrt (r : ℝ) * (scalarizeQp r e : ℝ) * 64) ≤
          γ * t ^ 2 * (24 * (r : ℝ) * (4002 * (r : ℝ) ^ 3 / t ^ 2) * 64) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : γ * t ^ 2 * (24 * (r : ℝ) * (4002 * (r : ℝ) ^ 3 / t ^ 2) * 64) =
          6147072 * γ * (r : ℝ) ^ 4 := by
        field_simp [ht.ne']; ring
      nlinarith [pow_pos hrpos 4]
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
        nlinarith [sq_nonneg ((r : ℝ) - 1)]
      have h1 : γ * t ^ 2 * (3840 * (r : ℝ)) ≤ γ * t * (6200000 * (r : ℝ) ^ 4) := by
        have ht1 : t ^ 2 ≤ t := by nlinarith
        have hgt : γ * t ^ 2 ≤ γ * t := mul_le_mul_of_nonneg_left ht1 hγ.le
        have hrr : 3840 * (r : ℝ) ≤ 6200000 * (r : ℝ) ^ 4 := by nlinarith
        exact mul_le_mul hgt hrr (by positivity) (by positivity)
      exact h1
  unfold scalarizeA
  have hrp1 : (r : ℝ) + 1 ≤ 2 * (r : ℝ) := by linarith
  calc γ * e ^ 3 / (10 ^ 16 * (r : ℝ) ^ 5)
      = γ * (100 * t) ^ 3 / (10 ^ 16 * (r : ℝ) ^ 5) := by
        dsimp only [t, scalarizeT]; ring_nf
    _ = t * (γ * t ^ 2 / (6200000 * (r : ℝ) ^ 4)) / (100 * (2 * (r : ℝ))) *
          (1240000000 / 10 ^ 10) := by
        field_simp [hrpos.ne']; ring
    _ ≤ t * (γ * t ^ 2 / (6200000 * (r : ℝ) ^ 4)) / (100 * (2 * (r : ℝ))) * 1 := by
        apply mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = t * (γ * t ^ 2 / (6200000 * (r : ℝ) ^ 4)) / (100 * (2 * (r : ℝ))) := mul_one _
    _ ≤ t * scalarizeDStar r γ e / (100 * ((r : ℝ) + 1)) := by
        have hnn : 0 ≤ t * scalarizeDStar r γ e :=
          mul_nonneg ht.le (scalarizeDStar_pos hr hγ he).le
        exact div_le_div₀ hnn
          (mul_le_mul_of_nonneg_left hd_lo ht.le)
          (by positivity)
          (by linarith)

/-- Normalization Lipschitz inequality: for vectors `v, w` with `‖v‖, ‖w‖ ≥ b > 0`,
`‖v / ‖v‖ - w / ‖w‖‖ ≤ (2 / b) * ‖v - w‖`. -/
lemma norm_normalize_sub_le {r : ℕ} (v w : Fin r → ℂ) {b : ℝ} (hb : 0 < b)
    (hv : b ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2)) (hw : b ≤ Real.sqrt (∑ i, ‖w i‖ ^ 2)) :
    let nv := Real.sqrt (∑ i, ‖v i‖ ^ 2)
    let nw := Real.sqrt (∑ i, ‖w i‖ ^ 2)
    Real.sqrt (∑ i, ‖((nv⁻¹ : ℝ) : ℂ) * v i - ((nw⁻¹ : ℝ) : ℂ) * w i‖ ^ 2) ≤
      (2 / b) * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by
  intro nv nw
  have hnv : 0 < nv := lt_of_lt_of_le hb hv
  have hnw : 0 < nw := lt_of_lt_of_le hb hw
  have hnw_sq : nw ^ 2 = ∑ i, ‖w i‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hvec_tri : ∀ (x y : Fin r → ℂ),
      Real.sqrt (∑ i, ‖x i + y i‖ ^ 2) ≤
        Real.sqrt (∑ i, ‖x i‖ ^ 2) + Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
    intro x y
    have hX : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hY : 0 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    apply Real.sqrt_le_sqrt
    rw [add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
    have hcs : ∑ i : Fin r, ‖x i‖ * ‖y i‖ ≤
        Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
      rw [← Real.sqrt_mul hX]
      have hnn : 0 ≤ ∑ i : Fin r, ‖x i‖ * ‖y i‖ :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖))
    have hexp : ∑ i, ‖x i + y i‖ ^ 2 ≤
        (∑ i, ‖x i‖ ^ 2) + 2 * (∑ i, ‖x i‖ * ‖y i‖) + ∑ i, ‖y i‖ ^ 2 := by
      calc ∑ i, ‖x i + y i‖ ^ 2
          ≤ ∑ i, (‖x i‖ ^ 2 + 2 * (‖x i‖ * ‖y i‖) + ‖y i‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := norm_add_le (x i) (y i)
            have hneg : -(‖x i‖ + ‖y i‖) ≤ ‖x i + y i‖ := by
              linarith [norm_nonneg (x i + y i), norm_nonneg (x i), norm_nonneg (y i)]
            have h2 : ‖x i + y i‖ ^ 2 ≤ (‖x i‖ + ‖y i‖) ^ 2 := sq_le_sq' hneg h1
            linarith
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hrev_tri : |nw - nv| ≤ Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by
    rw [abs_le]
    have h1 : nw ≤ nv + Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by
      have hsub : ∑ i, ‖w i - v i‖ ^ 2 = ∑ i, ‖v i - w i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]
      dsimp only [nw, nv]
      calc Real.sqrt (∑ i, ‖w i‖ ^ 2)
          = Real.sqrt (∑ i, ‖v i + (w i - v i)‖ ^ 2) := by
            congr 1; exact Finset.sum_congr rfl fun i _ => by ring_nf
        _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) + Real.sqrt (∑ i, ‖w i - v i‖ ^ 2) := hvec_tri _ _
        _ = Real.sqrt (∑ i, ‖v i‖ ^ 2) + Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by rw [hsub]
    have h2 : nv ≤ nw + Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by
      dsimp only [nw, nv]
      calc Real.sqrt (∑ i, ‖v i‖ ^ 2)
          = Real.sqrt (∑ i, ‖w i + (v i - w i)‖ ^ 2) := by
            congr 1; exact Finset.sum_congr rfl fun i _ => by ring_nf
        _ ≤ Real.sqrt (∑ i, ‖w i‖ ^ 2) + Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := hvec_tri _ _
    constructor <;> linarith
  let x : Fin r → ℂ := fun i => ((nv⁻¹ : ℝ) : ℂ) * (v i - w i)
  let y : Fin r → ℂ := fun i => (((nv⁻¹ - nw⁻¹ : ℝ) : ℂ)) * w i
  have hxy : ∀ i, ((nv⁻¹ : ℝ) : ℂ) * v i - ((nw⁻¹ : ℝ) : ℂ) * w i = x i + y i := by
    intro i; dsimp only [x, y]; push_cast; ring
  have hx_norm : Real.sqrt (∑ i, ‖x i‖ ^ 2) = nv⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by
    have h1 : ∑ i, ‖x i‖ ^ 2 = nv⁻¹ ^ 2 * ∑ i, ‖v i - w i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [x]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), mul_pow]
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hnv.le)]
  have hy_norm : Real.sqrt (∑ i, ‖y i‖ ^ 2) = |nw - nv| / nv := by
    have h1 : ∑ i, ‖y i‖ ^ 2 = (nv⁻¹ - nw⁻¹) ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [y]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h1, ← hnw_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq hnw.le]
    have hdiff : nv⁻¹ - nw⁻¹ = (nw - nv) / (nv * nw) := by field_simp [hnv.ne', hnw.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hnv hnw)]
    field_simp [hnv.ne', hnw.ne']
  have hle1 : Real.sqrt (∑ i, ‖((nv⁻¹ : ℝ) : ℂ) * v i - ((nw⁻¹ : ℝ) : ℂ) * w i‖ ^ 2) ≤
      nv⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) + |nw - nv| / nv := by
    have hrew : ∑ i, ‖((nv⁻¹ : ℝ) : ℂ) * v i - ((nw⁻¹ : ℝ) : ℂ) * w i‖ ^ 2 =
        ∑ i, ‖x i + y i‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hxy i]
    rw [hrew]
    exact (hvec_tri x y).trans (by rw [hx_norm, hy_norm])
  have hinv_le : nv⁻¹ ≤ b⁻¹ := inv_anti₀ hb hv
  have h1 : nv⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) ≤ b⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hinv_le (Real.sqrt_nonneg _)
  have h2 : |nw - nv| / nv ≤ b⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by
    rw [div_eq_inv_mul]
    calc nv⁻¹ * |nw - nv| ≤ nv⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hrev_tri (inv_nonneg.mpr hnv.le)
      _ ≤ b⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := h1
  have hsum : b⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) + b⁻¹ * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) =
      (2 / b) * Real.sqrt (∑ i, ‖v i - w i‖ ^ 2) := by ring
  linarith

/-- Unitary conjugation preserves sorted eigenvalues `eigenvalues₀`. -/
lemma eigenvalues₀_conj_unitary {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) (U : Matrix.unitaryGroup (Fin r) ℂ)
    {H' : Matrix (Fin r) (Fin r) ℂ} (hH' : H'.IsHermitian)
    (hconj : H' = (U : Matrix (Fin r) (Fin r) ℂ) * H * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ) :
    hH'.eigenvalues₀ = hH.eigenvalues₀ := by
  have hchar_eq : H'.charpoly = H.charpoly := by
    rw [hconj]
    have hUU : (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * (U : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      Unitary.coe_star_mul_self U
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hchar_herm : ∀ (A : Matrix (Fin r) (Fin r) ℂ) (hA : A.IsHermitian),
      A.charpoly =
        ∏ i : Fin r, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    intro A hA
    conv_lhs => rw [hA.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    have hU : (hA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        (hA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
    rfl
  rw [hchar_herm H' hH', hchar_herm H hH] at hchar_eq
  have hroots := congr_arg Polynomial.roots hchar_eq
  rw [roots_prod_X_sub_C_eq, roots_prod_X_sub_C_eq] at hroots
  have hmap : ∀ (g : Fin r → ℝ),
      Finset.univ.val.map (fun i => ((g i : ℝ) : ℂ)) =
        (Finset.univ.val.map g).map Complex.ofReal := by
    intro g; rw [Multiset.map_map]; rfl
  rw [hmap, hmap] at hroots
  have hms : Finset.univ.val.map hH'.eigenvalues₀ = Finset.univ.val.map hH.eigenvalues₀ := by
    rw [hermitian_eigenvalues₀_map_eq hH', hermitian_eigenvalues₀_map_eq hH]
    exact Multiset.map_injective Complex.ofReal_injective hroots
  exact antitone_eq_of_map_eq hH'.eigenvalues₀_antitone hH.eigenvalues₀_antitone hms

/-- Unitary covariance of simple eigenvectors: if `A' = U * A * Uᴴ` with simple spectrum,
then `U *ᵥ v j` is a unit-modulus scalar multiple of `v' j`. -/
lemma unitary_conj_eigenvec_phase {r : ℕ} {A A' : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) (hA' : A'.IsHermitian) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (hconj : A' = (U : Matrix (Fin r) (Fin r) ℂ) * A * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ)
    (heig_eq : hA'.eigenvalues₀ = hA.eigenvalues₀)
    (hsimple : Function.Injective hA.eigenvalues₀)
    (j : Fin (Fintype.card (Fin r)))
    (v : Fin (Fintype.card (Fin r)) → Fin r → ℂ)
    (hv_eig : ∀ k, A *ᵥ v k = (hA.eigenvalues₀ k : ℂ) • v k)
    (hv_ortho : ∀ k l, dotProduct (star (v k)) (v l) = if k = l then 1 else 0)
    (v' : Fin (Fintype.card (Fin r)) → Fin r → ℂ)
    (hv'_eig : ∀ k, A' *ᵥ v' k = (hA'.eigenvalues₀ k : ℂ) • v' k)
    (hv'_ortho : ∀ k l, dotProduct (star (v' k)) (v' l) = if k = l then 1 else 0) :
    ∃ s : ℂ, ‖s‖ = 1 ∧ (U : Matrix (Fin r) (Fin r) ℂ) *ᵥ v j = s • v' j := by
  let w : Fin r → ℂ := (U : Matrix (Fin r) (Fin r) ℂ) *ᵥ v j
  have hUhU : (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * (U : Matrix (Fin r) (Fin r) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hw_eig : A' *ᵥ w = (hA.eigenvalues₀ j : ℂ) • w := by
    dsimp only [w]
    rw [hconj, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUhU, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hv_eig j, Matrix.mulVec_smul]
  have horth : ∀ k : Fin (Fintype.card (Fin r)), k ≠ j → dotProduct (star (v' k)) w = 0 := by
    intro k hkj
    have h1 : dotProduct (star (v' k)) (A' *ᵥ w) =
        (hA.eigenvalues₀ j : ℂ) * dotProduct (star (v' k)) w := by
      rw [hw_eig, dotProduct_smul, smul_eq_mul]
    have h2 : dotProduct (star (v' k)) (A' *ᵥ w) =
        (hA'.eigenvalues₀ k : ℂ) * dotProduct (star (v' k)) w := by
      have hsym : dotProduct (star (v' k)) (A' *ᵥ w) = dotProduct (star (A' *ᵥ v' k)) w := by
        have hstar : star (A' *ᵥ v' k) = star (v' k) ᵥ* A' := by
          ext a
          simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
          refine Finset.sum_congr rfl fun b _ => ?_
          have hab : star (A' a b) = A' b a := by
            have := congr_fun (congr_fun hA'.eq b) a
            simpa [Matrix.conjTranspose_apply] using this
          rw [hab, mul_comm]
        rw [hstar, ← Matrix.dotProduct_mulVec]
      rw [hsym, hv'_eig k]
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hdiff : ((hA'.eigenvalues₀ k : ℂ) - (hA.eigenvalues₀ j : ℂ)) *
        dotProduct (star (v' k)) w = 0 := by
      linear_combination h2.symm.trans h1
    have hne : (hA'.eigenvalues₀ k : ℂ) - (hA.eigenvalues₀ j : ℂ) ≠ 0 := by
      rw [heig_eq, sub_ne_zero]
      intro h; exact hkj (hsimple (Complex.ofReal_inj.mp h))
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  let e : Fin r ≃ Fin (Fintype.card (Fin r)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))).symm
  let V' : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a b => v' (e b) a
  have hV'hV' : V'ᴴ * V' = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V', Matrix.of_apply, Matrix.one_apply]
    have h := hv'_ortho (e a) (e b)
    simp only [dotProduct, Pi.star_apply] at h
    rw [h]
    by_cases hab : a = b
    · subst hab; simp
    · have : e a ≠ e b := fun he => hab (e.injective he)
      simp [hab, this]
  have hV'V'h : V' * V'ᴴ = 1 := mul_eq_one_comm.mp hV'hV'
  let s : ℂ := dotProduct (star (v' j)) w
  have hw_eq : w = s • v' j := by
    have hexp : w = V' *ᵥ (V'ᴴ *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, hV'V'h, Matrix.one_mulVec]
    have hcoord : ∀ b : Fin r, (V'ᴴ *ᵥ w) b = if e b = j then s else 0 := by
      intro b
      have hdot : (V'ᴴ *ᵥ w) b = dotProduct (star (v' (e b))) w := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, V', Matrix.of_apply,
          Pi.star_apply]
      rw [hdot]
      by_cases hbj : e b = j
      · rw [ite_eq_left hbj, hbj]
      · rw [ite_eq_right hbj, horth (e b) hbj]
    have hvec : V'ᴴ *ᵥ w = fun b => if e b = j then s else 0 := funext hcoord
    ext a
    conv_lhs => rw [hexp, hvec]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (e.symm j)
      (fun b _ hne => by
        have : e b ≠ j := fun h => hne (e.injective (by simpa using h))
        simp [this])
      (by simp)]
    simp [V', mul_comm]
  have hs_norm : ‖s‖ = 1 := by
    have hnorm_w : dotProduct (star w) w = 1 := by
      have hstar : star w = star (v j) ᵥ* (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
        ext a
        simp only [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
          Matrix.conjTranspose_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun b _ => mul_comm _ _
      rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUhU, Matrix.one_mulVec,
        hv_ortho j j, ite_eq_left rfl]
    have hnorm_s : dotProduct (star (s • v' j)) (s • v' j) = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : dotProduct (star (s • v' j)) (s • v' j) =
          (star s * s) * dotProduct (star (v' j)) (v' j) := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [h1, hv'_ortho j j, ite_eq_left rfl, mul_one, Complex.star_def, mul_comm, Complex.mul_conj',
        Complex.ofReal_pow]
    rw [hw_eq, hnorm_s] at hnorm_w
    have hsq : ‖s‖ ^ 2 = 1 := Complex.ofReal_inj.mp (by simpa using hnorm_w)
    nlinarith [norm_nonneg s]
  exact ⟨s, hs_norm, hw_eq⟩

/-- Default well-separated Hermitian diagonal matrix `diag(1, 2, ..., r)` used off `E`. -/
def diagNat (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal (fun k : Fin r => ((k.val + 1 : ℕ) : ℂ))

lemma diagNat_isHermitian (r : ℕ) : (diagNat r).IsHermitian := by
  ext i j
  simp only [diagNat, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

lemma mingapM_diagNat {r : ℕ} (hr : 2 ≤ r) : mingapM (diagNat r) = 1 := by
  let hD := diagNat_isHermitian r
  let f : Fin (Fintype.card (Fin r)) → ℝ := fun j => (r : ℝ) - (j.val : ℝ)
  have hf_anti : Antitone f := by
    intro a b hab
    dsimp only [f]
    have : (a.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hab
    linarith
  have hchar_D : (diagNat r).charpoly =
      ∏ i : Fin r, (Polynomial.X - Polynomial.C (((i.val + 1 : ℕ) : ℝ) : ℂ)) := by
    unfold diagNat
    rw [Matrix.charpoly_diagonal]
    refine Finset.prod_congr rfl fun i _ => by simp
  have hchar_spec : (diagNat r).charpoly =
      ∏ i : Fin r, (Polynomial.X - Polynomial.C ((hD.eigenvalues i : ℝ) : ℂ)) := by
    conv_lhs => rw [hD.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    have hU : (hD.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        (hD.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      Unitary.coe_star_mul_self hD.eigenvectorUnitary
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
    rfl
  have hroots := congr_arg Polynomial.roots (hchar_spec.symm.trans hchar_D)
  rw [roots_prod_X_sub_C_eq, roots_prod_X_sub_C_eq] at hroots
  have hmap : ∀ (g : Fin r → ℝ),
      Finset.univ.val.map (fun i => ((g i : ℝ) : ℂ)) =
        (Finset.univ.val.map g).map Complex.ofReal := by
    intro g; rw [Multiset.map_map]; rfl
  rw [hmap, hmap] at hroots
  have hms1 : Finset.univ.val.map hD.eigenvalues₀ =
      Finset.univ.val.map (fun i : Fin r => ((i.val + 1 : ℕ) : ℝ)) := by
    rw [hermitian_eigenvalues₀_map_eq hD]
    exact Multiset.map_injective Complex.ofReal_injective hroots
  have hms2 : Finset.univ.val.map (fun i : Fin r => ((i.val + 1 : ℕ) : ℝ)) =
      Finset.univ.val.map f := by
    let e : Fin r ≃ Fin (Fintype.card (Fin r)) :=
      Fin.revPerm.trans (Fin.castOrderIso (Fintype.card_fin r).symm).toEquiv
    have hfe : ∀ i : Fin r, f (e i) = ((i.val + 1 : ℕ) : ℝ) := by
      intro i
      dsimp only [f, e]
      simp only [Equiv.trans_apply, Fin.revPerm_apply, RelIso.coe_fn_toEquiv,
        Fin.castOrderIso_apply, Fin.val_cast, Fin.val_rev]
      have hi : i.val + 1 ≤ r := i.isLt
      have hcast : ((r - (i.val + 1) : ℕ) : ℝ) = (r : ℝ) - ((i.val + 1 : ℕ) : ℝ) :=
        Nat.cast_sub hi
      rw [hcast]; ring
    have hbij : (Finset.univ : Finset (Fin r)).map e.toEmbedding = Finset.univ := by
      ext x; simp
    have hval := congr_arg Finset.val hbij.symm
    rw [Finset.map_val] at hval
    rw [hval, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => (hfe i).symm
  have heig : hD.eigenvalues₀ = f :=
    antitone_eq_of_map_eq hD.eigenvalues₀_antitone hf_anti (hms1.trans hms2)
  unfold mingapM
  rw [dite_eq_left hD, dite_eq_left hr, heig]
  have hconst : ∀ j : Fin (r - 1),
      |f ⟨j.val, by simp; omega⟩ - f ⟨j.val + 1, by simp; omega⟩| = 1 := by
    intro j
    dsimp only [f]
    push_cast
    have : ((r : ℝ) - (j.val : ℝ)) - ((r : ℝ) - ((j.val : ℝ) + 1)) = 1 := by ring
    rw [this, abs_one]
  simp_rw [hconst]
  exact Finset.inf'_const _ _

/-- Euclidean norm of column `i` of `eigenproj₀ hH j` equals `‖(eigenvec₀ hH j) i‖`. -/
lemma eigenproj₀_col_norm_eq {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ} (hH : H.IsHermitian)
    (j : Fin (Fintype.card (Fin r))) (i : Fin r) :
    Real.sqrt (∑ a : Fin r, ‖eigenproj₀ hH j a i‖ ^ 2) = ‖(eigenvec₀ hH j).ofLp i‖ := by
  let v := eigenvec₀ hH j
  have hv_sq : ∑ a : Fin r, ‖v.ofLp a‖ ^ 2 = 1 := by
    have hv1 : ‖v‖ = 1 := (eigenvec₀ hH).orthonormal.1 j
    have hnsq : ‖v‖ ^ 2 = ∑ a : Fin r, ‖v.ofLp a‖ ^ 2 := EuclideanSpace.norm_sq_eq v
    rw [← hnsq, hv1, one_pow]
  have hsum : ∑ a : Fin r, ‖eigenproj₀ hH j a i‖ ^ 2 = ‖v.ofLp i‖ ^ 2 := by
    have h1 : ∀ a : Fin r, ‖eigenproj₀ hH j a i‖ ^ 2 = ‖v.ofLp a‖ ^ 2 * ‖v.ofLp i‖ ^ 2 := by
      intro a
      simp only [eigenproj₀, rankOneProj, Matrix.of_apply, norm_mul, norm_star, mul_pow, v]
    simp_rw [h1, ← Finset.sum_mul, hv_sq, one_mul]
  rw [hsum, Real.sqrt_sq (norm_nonneg _)]

/-- Sum of squared column norms of `eigenproj₀ hH j` equals `1`. -/
lemma eigenproj₀_col_norm_sq_sum {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) (j : Fin (Fintype.card (Fin r))) :
    ∑ i : Fin r, (Real.sqrt (∑ a : Fin r, ‖eigenproj₀ hH j a i‖ ^ 2)) ^ 2 = 1 := by
  simp_rw [eigenproj₀_col_norm_eq hH j]
  have hv1 : ‖eigenvec₀ hH j‖ = 1 := (eigenvec₀ hH).orthonormal.1 j
  have hnsq : ‖eigenvec₀ hH j‖ ^ 2 = ∑ i : Fin r, ‖(eigenvec₀ hH j).ofLp i‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq (eigenvec₀ hH j)
  rw [← hnsq, hv1, one_pow]

/-- If `∑ i, (Y i)^2 = 1` and `v_p ≤ 1 / (2 √r)` (`r ≥ 2`), then some `i` satisfies `v_p < Y i`. -/
lemma exists_pivot_gt {r : ℕ} (hr : 2 ≤ r) {vp : ℝ}
    (hvp : vp ≤ 1 / (2 * Real.sqrt (r : ℝ))) {Y : Fin r → ℝ}
    (hYnn : ∀ i, 0 ≤ Y i) (hYsum : ∑ i : Fin r, Y i ^ 2 = 1) :
    ∃ i : Fin r, vp < Y i := by
  by_contra hall
  push Not at hall
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : ∀ i : Fin r, Y i ^ 2 ≤ (1 / (2 * Real.sqrt (r : ℝ))) ^ 2 := by
    intro i
    have hi : Y i ≤ 1 / (2 * Real.sqrt (r : ℝ)) := (hall i).trans hvp
    exact sq_le_sq' (by linarith [hYnn i]) hi
  have hle : (1 : ℝ) ≤ (r : ℝ) * (1 / (2 * Real.sqrt (r : ℝ))) ^ 2 := by
    calc (1 : ℝ) = ∑ i : Fin r, Y i ^ 2 := hYsum.symm
      _ ≤ ∑ _i : Fin r, (1 / (2 * Real.sqrt (r : ℝ))) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
      _ = (r : ℝ) * (1 / (2 * Real.sqrt (r : ℝ))) ^ 2 := by simp
  have hval : (r : ℝ) * (1 / (2 * Real.sqrt (r : ℝ))) ^ 2 = 1 / 4 := by
    rw [one_div, inv_pow, mul_pow, Real.sq_sqrt hrpos.le]
    field_simp [hrpos.ne']
    ring
  linarith

/-- Column difference norm bound: `‖(M *ᵥ e_i)‖_2 ≤ opNormM M`. -/
lemma col_norm_le_opNormM {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (i : Fin r) :
    Real.sqrt (∑ a : Fin r, ‖M a i‖ ^ 2) ≤ opNormM M := by
  let ei : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (Pi.single i (1 : ℂ))
  have hei : ‖ei‖ = 1 := by
    have hsq : ‖ei‖ ^ 2 = ∑ a : Fin r, ‖(Pi.single i (1 : ℂ) : Fin r → ℂ) a‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq ei
    have h1 : ∑ a : Fin r, ‖(Pi.single i (1 : ℂ) : Fin r → ℂ) a‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
      simp
    rw [h1] at hsq
    nlinarith [norm_nonneg ei]
  have hmul : M *ᵥ ei.ofLp = fun a => M a i := by
    ext a
    simp only [ei, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  have hbound := norm_toLp_mulVec_le M ei
  rw [hei, mul_one, hmul] at hbound
  have hnorm : ‖WithLp.toLp 2 (fun a : Fin r => M a i)‖ = Real.sqrt (∑ a : Fin r, ‖M a i‖ ^ 2) :=
    EuclideanSpace.norm_eq (WithLp.toLp 2 (fun a : Fin r => M a i))
  rwa [hnorm] at hbound

/-- Cauchy–Schwarz for `dotProduct` of complex vectors. -/
lemma norm_dotProduct_le {r : ℕ} (v w : Fin r → ℂ) :
    ‖dotProduct v w‖ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
  have h1 : ‖dotProduct v w‖ ≤ ∑ i : Fin r, ‖v i‖ * ‖w i‖ := by
    calc ‖∑ i : Fin r, v i * w i‖ ≤ ∑ i : Fin r, ‖v i * w i‖ := norm_sum_le _ _
      _ = ∑ i : Fin r, ‖v i‖ * ‖w i‖ := Finset.sum_congr rfl fun i _ => norm_mul _ _
  have hX : 0 ≤ ∑ i : Fin r, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn : 0 ≤ ∑ i : Fin r, ‖v i‖ * ‖w i‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcs : ∑ i : Fin r, ‖v i‖ * ‖w i‖ ≤
      Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
    rw [← Real.sqrt_mul hX, ← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖w i‖))
  exact h1.trans hcs

/-- Frobenius norm squared of a unitary matrix is `r`. -/
lemma frobSq_unitary {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ) :
    frobSq (U : Matrix (Fin r) (Fin r) ℂ) = (r : ℝ) := by
  rw [frobSq_eq_trace_re, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self U,
    Matrix.trace_one]
  simp

/-- Frobenius norm squared of the difference of two unitary matrices is at most `4 * r`. -/
lemma frobSq_unitary_sub_le {r : ℕ} (U V : Matrix.unitaryGroup (Fin r) ℂ) :
    frobSq ((U : Matrix (Fin r) (Fin r) ℂ) - (V : Matrix (Fin r) (Fin r) ℂ)) ≤ 4 * (r : ℝ) := by
  let A : Matrix (Fin r) (Fin r) ℂ :=
    (U : Matrix (Fin r) (Fin r) ℂ) - (V : Matrix (Fin r) (Fin r) ℂ)
  have htri : frobNorm A ≤ 2 * Real.sqrt (r : ℝ) := by
    calc frobNorm A
        ≤ frobNorm (U : Matrix (Fin r) (Fin r) ℂ) + frobNorm (V : Matrix (Fin r) (Fin r) ℂ) :=
          frobNorm_sub_le _ _
      _ = Real.sqrt (r : ℝ) + Real.sqrt (r : ℝ) := by
          simp only [frobNorm, frobSq_unitary]
      _ = 2 * Real.sqrt (r : ℝ) := by ring
  have hneg : -(2 * Real.sqrt (r : ℝ)) ≤ frobNorm A := by
    linarith [frobNorm_nonneg A, Real.sqrt_nonneg (r : ℝ)]
  have hsq : frobSq A ≤ (2 * Real.sqrt (r : ℝ)) ^ 2 := by
    rw [← frobNorm_sq]
    exact sq_le_sq' hneg htri
  have hr : (2 * Real.sqrt (r : ℝ)) ^ 2 = 4 * (r : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]; ring
  linarith

/-- Telescoping operator-norm bound for a product of three contractions. -/
lemma opNormM_triple_contraction_sub_le {r : ℕ}
    (a1 a2 a3 b1 b2 b3 : Matrix (Fin r) (Fin r) ℂ)
    (ha2 : opNormM a2 ≤ 1) (ha3 : opNormM a3 ≤ 1)
    (hb1 : opNormM b1 ≤ 1) (hb2 : opNormM b2 ≤ 1) :
    opNormM (a1 * a2 * a3 - b1 * b2 * b3) ≤
      opNormM (a1 - b1) + opNormM (a2 - b2) + opNormM (a3 - b3) := by
  have htel : a1 * a2 * a3 - b1 * b2 * b3 =
      ((a1 - b1) * a2 * a3 + b1 * (a2 - b2) * a3) + b1 * b2 * (a3 - b3) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have h1 : opNormM ((a1 - b1) * a2 * a3) ≤ opNormM (a1 - b1) := by
    calc opNormM ((a1 - b1) * a2 * a3)
        ≤ opNormM ((a1 - b1) * a2) * opNormM a3 := opNormM_mul_le _ _
      _ ≤ opNormM ((a1 - b1) * a2) * 1 :=
          mul_le_mul_of_nonneg_left ha3 (opNormM_nonneg _)
      _ = opNormM ((a1 - b1) * a2) := mul_one _
      _ ≤ opNormM (a1 - b1) * opNormM a2 := opNormM_mul_le _ _
      _ ≤ opNormM (a1 - b1) * 1 :=
          mul_le_mul_of_nonneg_left ha2 (opNormM_nonneg _)
      _ = opNormM (a1 - b1) := mul_one _
  have h2 : opNormM (b1 * (a2 - b2) * a3) ≤ opNormM (a2 - b2) := by
    calc opNormM (b1 * (a2 - b2) * a3)
        ≤ opNormM (b1 * (a2 - b2)) * opNormM a3 := opNormM_mul_le _ _
      _ ≤ opNormM (b1 * (a2 - b2)) * 1 :=
          mul_le_mul_of_nonneg_left ha3 (opNormM_nonneg _)
      _ = opNormM (b1 * (a2 - b2)) := mul_one _
      _ ≤ opNormM b1 * opNormM (a2 - b2) := opNormM_mul_le _ _
      _ ≤ 1 * opNormM (a2 - b2) :=
          mul_le_mul_of_nonneg_right hb1 (opNormM_nonneg _)
      _ = opNormM (a2 - b2) := one_mul _
  have h3 : opNormM (b1 * b2 * (a3 - b3)) ≤ opNormM (a3 - b3) := by
    calc opNormM (b1 * b2 * (a3 - b3))
        ≤ opNormM (b1 * b2) * opNormM (a3 - b3) := opNormM_mul_le _ _
      _ ≤ (opNormM b1 * opNormM b2) * opNormM (a3 - b3) :=
          mul_le_mul_of_nonneg_right (opNormM_mul_le _ _) (opNormM_nonneg _)
      _ ≤ (1 * 1) * opNormM (a3 - b3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hb1 hb2 (opNormM_nonneg _) zero_le_one) (opNormM_nonneg _)
      _ = opNormM (a3 - b3) := by ring
  rw [htel]
  have hadd1 := opNormM_add_le
    ((a1 - b1) * a2 * a3 + b1 * (a2 - b2) * a3) (b1 * b2 * (a3 - b3))
  have hadd2 := opNormM_add_le ((a1 - b1) * a2 * a3) (b1 * (a2 - b2) * a3)
  linarith

/-- Helper: given a cellwise-stable unitary eigenbasis `U` and good indicator `E` on a
`L_A`-step partition, construct `L_A`-step approximants `(U', e')` with L² error `≤ t`. -/
lemma scalarize_approx_U_e
    {G : Type*} [Fintype G] [Nonempty G]
    {r L_A : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 0 < t)
    (E Good : G × G → Prop) [DecidablePred E] [DecidablePred Good]
    (U : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (A_approx : G × G → Matrix (Fin r) (Fin r) ℂ)
    (hA_approx_step : IsStep L_A A_approx)
    (hGood_bad_prob : ravg (fun z : G × G => if Good z then (0 : ℝ) else 1) ≤
      t ^ 2 / (1000 * (r : ℝ)))
    (hCell_stable : ∀ z z' : G × G, Good z → Good z' → A_approx z = A_approx z' →
      (E z ↔ E z') ∧
      frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U z' : Matrix (Fin r) (Fin r) ℂ)) ≤
        (t / 10) ^ 2) :
    ∃ (U' : G × G → Matrix.unitaryGroup (Fin r) ℂ) (e' : G × G → Bool),
      0 < L_A ∧
      IsStep L_A (fun z => (U' z, e' z)) ∧
      ravg (fun z : G × G => ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2) ≤
        t ^ 2 ∧
      ravg (fun z : G × G =>
        frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))) ≤
        t ^ 2 := by
  classical
  have hr1 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  rcases hA_approx_step with ⟨pA, qA, tblA, htblA⟩
  have hLA_pos : 0 < L_A := Fin.pos (pA (Classical.arbitrary G))
  let cellHasGood : Fin L_A → Fin L_A → Prop :=
    fun i j => ∃ z : G × G, pA z.1 = i ∧ qA z.2 = j ∧ Good z
  let tblUE : Fin L_A → Fin L_A → Matrix.unitaryGroup (Fin r) ℂ × Bool := fun i j =>
    if h : cellHasGood i j then
      let z0 := Classical.choose h
      (U z0, decide (E z0))
    else
      (1, false)
  let U' : G × G → Matrix.unitaryGroup (Fin r) ℂ := fun z => (tblUE (pA z.1) (qA z.2)).1
  let e' : G × G → Bool := fun z => (tblUE (pA z.1) (qA z.2)).2
  have hGood_agree : ∀ z : G × G, Good z →
      (e' z = decide (E z)) ∧
      frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)) ≤
        (t / 10) ^ 2 := by
    intro z hz
    have hcell : cellHasGood (pA z.1) (qA z.2) := ⟨z, rfl, rfl, hz⟩
    let z0 := Classical.choose hcell
    have hz0 := Classical.choose_spec hcell
    have hAeq : A_approx z = A_approx z0 := by
      have h1 := htblA z.1 z.2
      have h2 := htblA z0.1 z0.2
      rw [hz0.1, hz0.2.1] at h2
      exact h1.trans h2.symm
    have hst := hCell_stable z z0 hz hz0.2.2 hAeq
    have hU'eq : U' z = U z0 := by dsimp only [U', tblUE]; rw [dite_eq_left hcell]
    have he'eq : e' z = decide (E z0) := by dsimp only [e', tblUE]; rw [dite_eq_left hcell]
    rw [hU'eq, he'eq]
    refine ⟨?_, hst.2⟩
    by_cases hEz : E z
    · simp [hEz, hst.1.mp hEz]
    · simp [hEz, mt hst.1.mpr hEz]
  have he'_err : ravg (fun z : G × G =>
      ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2) ≤ t ^ 2 := by
    have hpt : ∀ z : G × G,
        ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2 ≤
          if Good z then (0 : ℝ) else 1 := by
      intro z
      by_cases hG : Good z
      · rw [ite_eq_left hG, (hGood_agree z hG).1]
        by_cases hEz : E z <;> simp [hEz]
      · rw [ite_eq_right hG]
        by_cases hEz : E z <;> cases e' z <;> simp [hEz]
    have hdiv_le : t ^ 2 / (1000 * (r : ℝ)) ≤ t ^ 2 :=
      div_le_self (sq_nonneg t) (by linarith)
    exact (ravg_mono hpt).trans (hGood_bad_prob.trans hdiv_le)
  have hU'_err : ravg (fun z : G × G =>
      frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))) ≤
      t ^ 2 := by
    have hpt : ∀ z : G × G,
        frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)) ≤
          (t / 10) ^ 2 + (4 * (r : ℝ)) * (if Good z then (0 : ℝ) else 1) := by
      intro z
      by_cases hG : Good z
      · rw [ite_eq_left hG, mul_zero, add_zero]
        exact (hGood_agree z hG).2
      · rw [ite_eq_right hG, mul_one]
        linarith [frobSq_unitary_sub_le (U z) (U' z), sq_nonneg (t / 10)]
    have h1 := ravg_mono hpt
    rw [ravg_add, ravg_const, ravg_const_mul] at h1
    have h2 : (4 * (r : ℝ)) * ravg (fun z : G × G => if Good z then (0 : ℝ) else 1) ≤
        (4 * (r : ℝ)) * (t ^ 2 / (1000 * (r : ℝ))) :=
      mul_le_mul_of_nonneg_left hGood_bad_prob (by linarith)
    have h3 : (4 * (r : ℝ)) * (t ^ 2 / (1000 * (r : ℝ))) = 4 / 1000 * t ^ 2 := by
      field_simp [hrpos.ne']
    linarith [sq_nonneg t]
  exact ⟨U', e', hLA_pos, ⟨pA, qA, tblUE, fun a b => rfl⟩, he'_err, hU'_err⟩

/-- Helper: build `(L * L_A^2)`-step approximants `c'` and `ρ'` from `(U', e')`, `R'`, `σ_tilde`. -/
lemma scalarize_build_c'_ρ'
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {r L L_A : ℕ} (hLA_pos : 0 < L_A)
    {e ζ : ℝ} (he : 0 < e) (hζ : 0 ≤ ζ) (hζ_e : ζ ≤ e / 100)
    (E : G × G → Prop) [DecidablePred E]
    (σ σ_tilde : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (U U' : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (e' : G × G → Bool)
    (R R' : G × G → Fin r → ℂ)
    (ϕ : Fin r → G × G → ℂ)
    (hρ_eq : ∀ j h z, star (ϕ j z) * ϕ j (z + (h, h)) =
      ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        ((if E z then σ h z else 1 : Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) *
        (U z : Matrix (Fin r) (Fin r) ℂ)) j j)
    (hR_norm : ∀ z, ∑ k : Fin r, ‖R z k‖ ^ 2 ≤ 1)
    (hR'_step : IsStep L R')
    (hR'_norm : ∀ z, ∑ k : Fin r, ‖R' z k‖ ^ 2 ≤ 1)
    (hR'_err : ravg (fun z => ∑ k : Fin r, ‖R' z k - R z k‖ ^ 2) ≤ ζ ^ 2)
    (hσ_tilde_step : ∀ h, IsStep L (σ_tilde h))
    (hσ_tilde_err : ravg (fun p : G × (G × G) =>
      frobSq ((σ_tilde p.1 p.2 : Matrix (Fin r) (Fin r) ℂ) -
              (σ p.1 p.2 : Matrix (Fin r) (Fin r) ℂ))) ≤ ζ ^ 2)
    (hUE_step : IsStep L_A (fun z => (U' z, e' z)))
    (he'_err : ravg (fun z : G × G =>
      ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2) ≤ (scalarizeT e) ^ 2)
    (hU'_err : ravg (fun z : G × G =>
      frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))) ≤
      (scalarizeT e) ^ 2) :
    ∃ (c' : Fin r → G × G → ℂ) (ρ' : Fin r → G → G × G → ℂ),
      (∀ j z, ‖c' j z‖ ≤ 1) ∧
      (∀ j, IsStep (L * (L_A * L_A)) (c' j)) ∧
      (∀ j, ravg (fun z =>
        ‖(if E z then ∑ k : Fin r, R z k * (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) -
          c' j z‖ ^ 2) ≤ e ^ 2) ∧
      (∀ j h z, ‖ρ' j h z‖ ≤ 1) ∧
      (∀ j h, IsStep (L * (L_A * L_A)) (ρ' j h)) ∧
      (∀ j, ravg (fun p : G × (G × G) =>
        ‖star (ϕ j p.2) * ϕ j (p.2 + (p.1, p.1)) - ρ' j p.1 p.2‖ ^ 2) ≤ e ^ 2) := by
  set t : ℝ := scalarizeT e
  have hζ_sq_le : ζ ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [scalarizeT_pos he]) hζ_e
  let σ0 : G → G × G → Matrix.unitaryGroup (Fin r) ℂ := fun h z => if E z then σ h z else 1
  let c' : Fin r → G × G → ℂ := fun j z =>
    (if e' z then (1 : ℂ) else 0) *
      ∑ k : Fin r, R' z k * (U' z : Matrix (Fin r) (Fin r) ℂ) k j
  let S0 : G → G × G → Matrix.unitaryGroup (Fin r) ℂ :=
    fun h z => if e' z then σ_tilde h z else 1
  let Q : G → G × G → Matrix.unitaryGroup (Fin r) ℂ :=
    fun h z => star (U' (z + (h, h))) * S0 h z * U' z
  let ρ' : Fin r → G → G × G → ℂ := fun j h z => (Q h z : Matrix (Fin r) (Fin r) ℂ) j j
  have hU_col_norm : ∀ (M : Matrix.unitaryGroup (Fin r) ℂ) (j : Fin r),
      ∑ k : Fin r, ‖(M : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2 = 1 := by
    intro M j
    have hM : (M : Matrix (Fin r) (Fin r) ℂ)ᴴ * (M : Matrix (Fin r) (Fin r) ℂ) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self M
    have hjj := congr_fun (congr_fun hM j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hjj
    have hrew : ∑ k : Fin r, star ((M : Matrix (Fin r) (Fin r) ℂ) k j) *
        (M : Matrix (Fin r) (Fin r) ℂ) k j =
        ((∑ k : Fin r, ‖(M : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, mul_star_self_eq_norm_sq, Complex.ofReal_pow]
    rw [hrew] at hjj
    exact Complex.ofReal_inj.mp hjj
  have hc'_norm : ∀ j z, ‖c' j z‖ ≤ 1 := by
    intro j z
    dsimp only [c']
    rw [norm_mul]
    have he1 : ‖(if e' z then (1 : ℂ) else 0)‖ ≤ 1 := by cases e' z <;> simp
    have hdot : ‖∑ k : Fin r, R' z k * (U' z : Matrix (Fin r) (Fin r) ℂ) k j‖ ≤ 1 := by
      have hcs := norm_dotProduct_le (R' z) (fun k => (U' z : Matrix (Fin r) (Fin r) ℂ) k j)
      have h1 : Real.sqrt (∑ k : Fin r, ‖R' z k‖ ^ 2) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hR'_norm z)
      have h2 : Real.sqrt (∑ k : Fin r, ‖(U' z : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2) = 1 := by
        rw [hU_col_norm (U' z) j, Real.sqrt_one]
      simpa [dotProduct, h2] using hcs.trans (by rw [h2, mul_one]; exact h1)
    exact (mul_le_mul he1 hdot (norm_nonneg _) zero_le_one).trans (by norm_num)
  have hc'_step : ∀ j, IsStep (L * (L_A * L_A)) (c' j) := by
    intro j
    have h1 : IsStep (L * L_A) (c' j) :=
      isStep_map (isStep_pair hR'_step hUE_step)
        (fun p => (if p.2.2 then (1 : ℂ) else 0) *
          ∑ k : Fin r, p.1 k * (p.2.1 : Matrix (Fin r) (Fin r) ℂ) k j)
    have hle : L * L_A ≤ L * (L_A * L_A) :=
      Nat.mul_le_mul_left L (Nat.le_mul_of_pos_right L_A hLA_pos)
    exact isStep_mono hle h1
  have hc'_err : ∀ j, ravg (fun z : G × G =>
      ‖(if E z then ∑ k : Fin r, R z k * (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) -
        c' j z‖ ^ 2) ≤ e ^ 2 := by
    intro j
    have hpt : ∀ z : G × G,
        ‖(if E z then ∑ k : Fin r, R z k * (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) -
          c' j z‖ ^ 2 ≤
          3 * (((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2 +
               (∑ k : Fin r, ‖R' z k - R z k‖ ^ 2) +
               frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))) := by
      intro z
      let e1C : ℂ := if E z then 1 else 0
      let e2C : ℂ := if e' z then 1 else 0
      let d1 : ℂ := ∑ k : Fin r, R z k * (U z : Matrix (Fin r) (Fin r) ℂ) k j
      let d2 : ℂ := ∑ k : Fin r, R' z k * (U' z : Matrix (Fin r) (Fin r) ℂ) k j
      have htel : (if E z then d1 else 0) - c' j z =
          (e1C - e2C) * d1 +
          e2C * (∑ k : Fin r, (R z k - R' z k) * (U z : Matrix (Fin r) (Fin r) ℂ) k j) +
          e2C * (∑ k : Fin r, R' z k *
            ((U z : Matrix (Fin r) (Fin r) ℂ) k j - (U' z : Matrix (Fin r) (Fin r) ℂ) k j)) := by
        have hlhs : (if E z then d1 else 0) - c' j z = e1C * d1 - e2C * d2 := by
          dsimp only [e1C, e2C, d1, d2, c']
          by_cases hEz : E z <;> simp [hEz]
        rw [hlhs]
        have hsum : d1 - d2 =
            (∑ k : Fin r, (R z k - R' z k) * (U z : Matrix (Fin r) (Fin r) ℂ) k j) +
            (∑ k : Fin r, R' z k *
              ((U z : Matrix (Fin r) (Fin r) ℂ) k j - (U' z : Matrix (Fin r) (Fin r) ℂ) k j)) := by
          dsimp only [d1, d2]
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        calc e1C * d1 - e2C * d2 = (e1C - e2C) * d1 + e2C * (d1 - d2) := by ring
          _ = _ := by rw [hsum]; ring
      have hd1_le : ‖d1‖ ≤ 1 := by
        have hcs := norm_dotProduct_le (R z) (fun k => (U z : Matrix (Fin r) (Fin r) ℂ) k j)
        have h1 : Real.sqrt (∑ k : Fin r, ‖R z k‖ ^ 2) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hR_norm z)
        have h2 : Real.sqrt (∑ k : Fin r, ‖(U z : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2) = 1 := by
          rw [hU_col_norm (U z) j, Real.sqrt_one]
        simpa [d1, dotProduct, h2] using hcs.trans (by rw [h2, mul_one]; exact h1)
      have he2_le : ‖e2C‖ ≤ 1 := by dsimp only [e2C]; cases e' z <;> simp
      have hterm1 : ‖(e1C - e2C) * d1‖ ≤
          |(if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)| := by
        rw [norm_mul]
        have heC : ‖e1C - e2C‖ = |(if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)| := by
          dsimp only [e1C, e2C]
          by_cases hEz : E z <;> cases e' z <;> simp [hEz]
        rw [heC]
        exact (mul_le_mul_of_nonneg_left hd1_le (abs_nonneg _)).trans (by rw [mul_one])
      have hterm2 : ‖e2C * (∑ k : Fin r, (R z k - R' z k) *
          (U z : Matrix (Fin r) (Fin r) ℂ) k j)‖ ≤
          Real.sqrt (∑ k : Fin r, ‖R' z k - R z k‖ ^ 2) := by
        rw [norm_mul]
        have hcs := norm_dotProduct_le (fun k => R z k - R' z k)
          (fun k => (U z : Matrix (Fin r) (Fin r) ℂ) k j)
        have h2 : Real.sqrt (∑ k : Fin r, ‖(U z : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2) = 1 := by
          rw [hU_col_norm (U z) j, Real.sqrt_one]
        have hrev : ∑ k : Fin r, ‖R z k - R' z k‖ ^ 2 = ∑ k : Fin r, ‖R' z k - R z k‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [norm_sub_rev]
        have hdot : ‖∑ k : Fin r, (R z k - R' z k) * (U z : Matrix (Fin r) (Fin r) ℂ) k j‖ ≤
            Real.sqrt (∑ k : Fin r, ‖R' z k - R z k‖ ^ 2) := by
          simpa [dotProduct, h2, hrev] using hcs
        exact (mul_le_mul he2_le hdot (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      have hterm3 : ‖e2C * (∑ k : Fin r, R' z k *
          ((U z : Matrix (Fin r) (Fin r) ℂ) k j - (U' z : Matrix (Fin r) (Fin r) ℂ) k j))‖ ≤
          frobNorm ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)) := by
        rw [norm_mul]
        have hcs := norm_dotProduct_le (R' z)
          (fun k => (U z : Matrix (Fin r) (Fin r) ℂ) k j - (U' z : Matrix (Fin r) (Fin r) ℂ) k j)
        have h1 : Real.sqrt (∑ k : Fin r, ‖R' z k‖ ^ 2) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hR'_norm z)
        have hcol : ∑ k : Fin r, ‖(U z : Matrix (Fin r) (Fin r) ℂ) k j -
            (U' z : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2 ≤
            frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)) := by
          unfold frobSq
          refine Finset.sum_le_sum fun k _ => ?_
          exact Finset.single_le_sum (f := fun l => ‖((U z : Matrix (Fin r) (Fin r) ℂ) -
            (U' z : Matrix (Fin r) (Fin r) ℂ)) k l‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have hdot : ‖∑ k : Fin r, R' z k *
            ((U z : Matrix (Fin r) (Fin r) ℂ) k j - (U' z : Matrix (Fin r) (Fin r) ℂ) k j)‖ ≤
            frobNorm ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)) := by
          calc ‖∑ k : Fin r, R' z k *
                  ((U z : Matrix (Fin r) (Fin r) ℂ) k j -
                    (U' z : Matrix (Fin r) (Fin r) ℂ) k j)‖
              ≤ Real.sqrt (∑ k : Fin r, ‖R' z k‖ ^ 2) *
                  Real.sqrt (∑ k : Fin r, ‖(U z : Matrix (Fin r) (Fin r) ℂ) k j -
                    (U' z : Matrix (Fin r) (Fin r) ℂ) k j‖ ^ 2) := hcs
            _ ≤ 1 * frobNorm ((U z : Matrix (Fin r) (Fin r) ℂ) -
                  (U' z : Matrix (Fin r) (Fin r) ℂ)) :=
                mul_le_mul h1 (Real.sqrt_le_sqrt hcol) (Real.sqrt_nonneg _) zero_le_one
            _ = _ := one_mul _
        exact (mul_le_mul he2_le hdot (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      let x1 : ℝ := |(if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)|
      let x2 : ℝ := Real.sqrt (∑ k : Fin r, ‖R' z k - R z k‖ ^ 2)
      let x3 : ℝ := frobNorm ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))
      have hsum_le : ‖(if E z then d1 else 0) - c' j z‖ ≤ x1 + x2 + x3 := by
        rw [htel]
        have h12 := norm_add_le
          ((e1C - e2C) * d1)
          (e2C * ∑ k : Fin r, (R z k - R' z k) * (U z : Matrix (Fin r) (Fin r) ℂ) k j)
        have h123 := norm_add_le
          ((e1C - e2C) * d1 +
            e2C * ∑ k : Fin r, (R z k - R' z k) * (U z : Matrix (Fin r) (Fin r) ℂ) k j)
          (e2C * ∑ k : Fin r, R' z k *
            ((U z : Matrix (Fin r) (Fin r) ℂ) k j - (U' z : Matrix (Fin r) (Fin r) ℂ) k j))
        linarith [hterm1, hterm2, hterm3]
      have hneg : -(x1 + x2 + x3) ≤ ‖(if E z then d1 else 0) - c' j z‖ := by
        have hx1nn : 0 ≤ x1 := abs_nonneg _
        have hx2nn : 0 ≤ x2 := Real.sqrt_nonneg _
        have hx3nn : 0 ≤ x3 := frobNorm_nonneg _
        linarith [norm_nonneg ((if E z then d1 else 0) - c' j z)]
      have hsq : ‖(if E z then d1 else 0) - c' j z‖ ^ 2 ≤ (x1 + x2 + x3) ^ 2 :=
        sq_le_sq' hneg hsum_le
      have h3sq : (x1 + x2 + x3) ^ 2 ≤ 3 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
        nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x2 - x3), sq_nonneg (x3 - x1)]
      have hx1 : x1 ^ 2 = ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2 := sq_abs _
      have hx2 : x2 ^ 2 = ∑ k : Fin r, ‖R' z k - R z k‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hx3 : x3 ^ 2 =
          frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)) :=
        frobNorm_sq _
      linarith
    have h1 := ravg_mono hpt
    rw [ravg_const_mul, ravg_add, ravg_add] at h1
    have hr_t : ravg (fun z : G × G => ∑ k : Fin r, ‖R' z k - R z k‖ ^ 2) ≤ t ^ 2 :=
      hR'_err.trans hζ_sq_le
    have hte : 9 * t ^ 2 ≤ e ^ 2 := by dsimp only [t, scalarizeT]; nlinarith [sq_nonneg e]
    linarith
  have hρ'_norm : ∀ j h z, ‖ρ' j h z‖ ≤ 1 := fun j h z =>
    (norm_entry_le_opNormM (Q h z : Matrix (Fin r) (Fin r) ℂ) j j).trans
      (opNormM_unitary_le_one (Q h z))
  have hρ'_step : ∀ j h, IsStep (L * (L_A * L_A)) (ρ' j h) := by
    intro j h
    have hU'_tr : IsStep L_A (fun z : G × G => U' (z + (h, h))) :=
      isStep_translate (isStep_map hUE_step Prod.fst) h
    have hcomb : IsStep (L * (L_A * L_A))
        (fun z : G × G => (σ_tilde h z, ((U' z, e' z), U' (z + (h, h))))) :=
      isStep_pair (hσ_tilde_step h) (isStep_pair hUE_step hU'_tr)
    exact isStep_map hcomb fun p =>
      ((star p.2.2 * (if p.2.1.2 then p.1 else 1) * p.2.1.1 :
        Matrix.unitaryGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) j j
  have hρ'_err : ∀ j, ravg (fun p : G × (G × G) =>
      ‖star (ϕ j p.2) * ϕ j (p.2 + (p.1, p.1)) - ρ' j p.1 p.2‖ ^ 2) ≤ e ^ 2 := by
    intro j
    have hpt : ∀ p : G × (G × G),
        ‖star (ϕ j p.2) * ϕ j (p.2 + (p.1, p.1)) - ρ' j p.1 p.2‖ ^ 2 ≤
          4 * (frobSq ((U (p.2 + (p.1, p.1)) : Matrix (Fin r) (Fin r) ℂ) -
                        (U' (p.2 + (p.1, p.1)) : Matrix (Fin r) (Fin r) ℂ)) +
               frobSq ((σ_tilde p.1 p.2 : Matrix (Fin r) (Fin r) ℂ) -
                        (σ p.1 p.2 : Matrix (Fin r) (Fin r) ℂ)) +
               4 * ((if E p.2 then (1 : ℝ) else 0) - (if e' p.2 then 1 else 0)) ^ 2 +
               frobSq ((U p.2 : Matrix (Fin r) (Fin r) ℂ) -
                        (U' p.2 : Matrix (Fin r) (Fin r) ℂ))) := by
      intro p
      let h := p.1
      let z := p.2
      rw [hρ_eq j h z]
      let A1 : Matrix (Fin r) (Fin r) ℂ := (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ
      let A2 : Matrix (Fin r) (Fin r) ℂ := (σ0 h z : Matrix (Fin r) (Fin r) ℂ)
      let A3 : Matrix (Fin r) (Fin r) ℂ := (U z : Matrix (Fin r) (Fin r) ℂ)
      let B1 : Matrix (Fin r) (Fin r) ℂ := (U' (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ
      let B2 : Matrix (Fin r) (Fin r) ℂ := (S0 h z : Matrix (Fin r) (Fin r) ℂ)
      let B3 : Matrix (Fin r) (Fin r) ℂ := (U' z : Matrix (Fin r) (Fin r) ℂ)
      have hdiff_ent : ‖(A1 * A2 * A3) j j - ρ' j h z‖ ≤ opNormM (A1 * A2 * A3 - B1 * B2 * B3) := by
        have heq : (A1 * A2 * A3) j j - ρ' j h z = (A1 * A2 * A3 - B1 * B2 * B3) j j := by
          simp [A1, A2, A3, B1, B2, B3, ρ', Q, Matrix.star_eq_conjTranspose]
        rw [heq]
        exact norm_entry_le_opNormM _ j j
      have htri : opNormM (A1 * A2 * A3 - B1 * B2 * B3) ≤
          opNormM (A1 - B1) + opNormM (A2 - B2) + opNormM (A3 - B3) :=
        opNormM_triple_contraction_sub_le A1 A2 A3 B1 B2 B3
          (opNormM_unitary_le_one (σ0 h z))
          (opNormM_unitary_le_one (U z))
          (by rw [opNormM_conjTranspose]; exact opNormM_unitary_le_one (U' (z + (h, h))))
          (opNormM_unitary_le_one (S0 h z))
      have h1 : opNormM (A1 - B1) ≤
          frobNorm ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) -
            (U' (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)) := by
        have hct : A1 - B1 = ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) -
            (U' (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ))ᴴ := by
          simp [A1, B1, Matrix.conjTranspose_sub]
        rw [hct, opNormM_conjTranspose]
        exact opNormM_le_frobNorm _
      have h2 : opNormM (A2 - B2) ≤
          frobNorm ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
            (σ h z : Matrix (Fin r) (Fin r) ℂ)) +
          2 * |(if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)| := by
        by_cases hEz : E z
        · cases he'z : e' z
          · have h2le : opNormM (A2 - B2) ≤ 2 :=
              (opNormM_sub_le _ _).trans
                ((add_le_add (opNormM_unitary_le_one (σ0 h z))
                  (opNormM_unitary_le_one (S0 h z))).trans (by norm_num))
            simp only [hEz, ↓reduceIte, Bool.false_eq_true, sub_zero, abs_one, mul_one]
            linarith [frobNorm_nonneg ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
              (σ h z : Matrix (Fin r) (Fin r) ℂ))]
          · have hsub : A2 - B2 =
                -((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
                  (σ h z : Matrix (Fin r) (Fin r) ℂ)) := by
              simp [A2, B2, σ0, S0, hEz, he'z]
            rw [hsub, opNormM_neg]
            simp only [hEz, ↓reduceIte, sub_self, abs_zero, mul_zero, add_zero]
            exact opNormM_le_frobNorm _
        · cases he'z : e' z
          · have hsub : A2 - B2 = 0 := by simp [A2, B2, σ0, S0, hEz, he'z]
            rw [hsub, opNormM_zero]
            simp only [hEz, ↓reduceIte, Bool.false_eq_true, sub_self, abs_zero, mul_zero,
              add_zero]
            exact frobNorm_nonneg _
          · have h2le : opNormM (A2 - B2) ≤ 2 :=
              (opNormM_sub_le _ _).trans
                ((add_le_add (opNormM_unitary_le_one (σ0 h z))
                  (opNormM_unitary_le_one (S0 h z))).trans (by norm_num))
            simp only [hEz, ↓reduceIte, zero_sub, abs_neg, abs_one, mul_one]
            linarith [frobNorm_nonneg ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
              (σ h z : Matrix (Fin r) (Fin r) ℂ))]
      have h3 : opNormM (A3 - B3) ≤
          frobNorm ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)) :=
        opNormM_le_frobNorm _
      let y1 : ℝ := frobNorm ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) -
        (U' (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ))
      let y2 : ℝ := frobNorm ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
        (σ h z : Matrix (Fin r) (Fin r) ℂ))
      let y3 : ℝ := 2 * |(if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)|
      let y4 : ℝ := frobNorm ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))
      have hle4 : ‖(A1 * A2 * A3) j j - ρ' j h z‖ ≤ y1 + y2 + y3 + y4 := by
        linarith [hdiff_ent, htri, h1, h2, h3]
      have hneg : -(y1 + y2 + y3 + y4) ≤ ‖(A1 * A2 * A3) j j - ρ' j h z‖ := by
        have hy1nn : 0 ≤ y1 := frobNorm_nonneg _
        have hy2nn : 0 ≤ y2 := frobNorm_nonneg _
        have hy3nn : 0 ≤ y3 := mul_nonneg (by norm_num) (abs_nonneg _)
        have hy4nn : 0 ≤ y4 := frobNorm_nonneg _
        linarith [norm_nonneg ((A1 * A2 * A3) j j - ρ' j h z)]
      have hsq : ‖(A1 * A2 * A3) j j - ρ' j h z‖ ^ 2 ≤ (y1 + y2 + y3 + y4) ^ 2 :=
        sq_le_sq' hneg hle4
      have h4sq : (y1 + y2 + y3 + y4) ^ 2 ≤ 4 * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) := by
        nlinarith [sq_nonneg (y1 - y2), sq_nonneg (y1 - y3), sq_nonneg (y1 - y4),
          sq_nonneg (y2 - y3), sq_nonneg (y2 - y4), sq_nonneg (y3 - y4)]
      have hy1 : y1 ^ 2 = frobSq ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) -
          (U' (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)) := frobNorm_sq _
      have hy2 : y2 ^ 2 = frobSq ((σ_tilde h z : Matrix (Fin r) (Fin r) ℂ) -
          (σ h z : Matrix (Fin r) (Fin r) ℂ)) := frobNorm_sq _
      have hy3 : y3 ^ 2 = 4 * ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2 := by
        dsimp only [y3]; rw [mul_pow, sq_abs]; ring
      have hy4 : y4 ^ 2 = frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) -
          (U' z : Matrix (Fin r) (Fin r) ℂ)) := frobNorm_sq _
      linarith
    have htr_avg : ravg (fun p : G × (G × G) =>
        frobSq ((U (p.2 + (p.1, p.1)) : Matrix (Fin r) (Fin r) ℂ) -
                (U' (p.2 + (p.1, p.1)) : Matrix (Fin r) (Fin r) ℂ))) =
        ravg (fun z : G × G =>
          frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))) := by
      rw [ravg_prod]
      have hinner : ∀ h : G, ravg (fun z : G × G =>
          frobSq ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) -
                  (U' (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ))) =
          ravg (fun z : G × G =>
            frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))) :=
        fun h => ravg_add_right (h, h) (fun z : G × G =>
          frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)))
      simp_rw [hinner, ravg_const]
    have he'_prod : ravg (fun p : G × (G × G) =>
        ((if E p.2 then (1 : ℝ) else 0) - (if e' p.2 then 1 else 0)) ^ 2) =
        ravg (fun z : G × G =>
          ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2) := by
      rw [ravg_prod]
      exact ravg_const (ravg fun z : G × G =>
        ((if E z then (1 : ℝ) else 0) - (if e' z then 1 else 0)) ^ 2)
    have hU'_prod : ravg (fun p : G × (G × G) =>
        frobSq ((U p.2 : Matrix (Fin r) (Fin r) ℂ) - (U' p.2 : Matrix (Fin r) (Fin r) ℂ))) =
        ravg (fun z : G × G =>
          frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ))) := by
      rw [ravg_prod]
      exact ravg_const (ravg fun z : G × G =>
        frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U' z : Matrix (Fin r) (Fin r) ℂ)))
    have h1 := ravg_mono hpt
    rw [ravg_const_mul, ravg_add, ravg_add, ravg_add, ravg_const_mul,
      htr_avg, he'_prod, hU'_prod] at h1
    have hσ_t : ravg (fun p : G × (G × G) =>
        frobSq ((σ_tilde p.1 p.2 : Matrix (Fin r) (Fin r) ℂ) -
                (σ p.1 p.2 : Matrix (Fin r) (Fin r) ℂ))) ≤ t ^ 2 :=
      hσ_tilde_err.trans hζ_sq_le
    have hte : 28 * t ^ 2 ≤ e ^ 2 := by dsimp only [t, scalarizeT]; nlinarith [sq_nonneg e]
    linarith
  exact ⟨c', ρ', hc'_norm, hc'_step, hc'_err, hρ'_norm, hρ'_step, hρ'_err⟩

/-- Proposition 5.3 (Scalarization at a prescribed accuracy `e`):
Given a translation-covariant Hermitian field `A_star` with spectral gap `> γ` outside a set of
density `< η`, a unitary cocycle `σ` with `Φ(T_h z) = σ_h(z) Φ(z)`, a contraction row `R`, and
rectangular step approximations `R'`, `σ_tilde`, `A_approx`, constructs:
- a translation-invariant good set `E` with `P(Eᶜ) < η`,
- an exact unitary eigenbasis `U`, scalar phases `ϕ_j`, and diagonal unitary `W(d)` such that
  `Φ(z) = U(z) * diag(ϕ(z)) * W(z.1 - z.2)` on `E` (and `R(z) · Φ(z) u0(d)` decomposes as
  `∑ j, c_j(z) * (W(d) u0(d))_j * ϕ_j(z)` on `E`),
- one-bounded `(L * L_A^2)`-step approximations `c'_j` and `ρ'_{j,h}` to `1_E R U_j` and
  `star(ϕ_j) * T_h ϕ_j` with L² errors at most `e`. -/
theorem eigenbasis_scalarization
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {r L L_A : ℕ} (hr : 2 ≤ r)
    {γ η e ζ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (he : 0 < e) (hζ : 0 ≤ ζ)
    (hζ_e : ζ ≤ e / 100)
    (σ : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (hσ_cocycle : ∀ h k z,
      (σ (h + k) z : Matrix (Fin r) (Fin r) ℂ) =
        (σ h (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) *
          (σ k z : Matrix (Fin r) (Fin r) ℂ))
    (Φ : G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (hΦ_trans : ∀ h z,
      (Φ (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) =
        (σ h z : Matrix (Fin r) (Fin r) ℂ) * (Φ z : Matrix (Fin r) (Fin r) ℂ))
    (R R' : G × G → Fin r → ℂ)
    (hR_norm : ∀ z, ∑ k : Fin r, ‖R z k‖ ^ 2 ≤ 1)
    (hR'_step : IsStep L R')
    (hR'_norm : ∀ z, ∑ k : Fin r, ‖R' z k‖ ^ 2 ≤ 1)
    (hR'_err : ravg (fun z => ∑ k : Fin r, ‖R' z k - R z k‖ ^ 2) ≤ ζ ^ 2)
    (σ_tilde : G → G × G → Matrix.unitaryGroup (Fin r) ℂ)
    (hσ_tilde_step : ∀ h, IsStep L (σ_tilde h))
    (hσ_tilde_err : ravg (fun p : G × (G × G) =>
      frobSq ((σ_tilde p.1 p.2 : Matrix (Fin r) (Fin r) ℂ) -
              (σ p.1 p.2 : Matrix (Fin r) (Fin r) ℂ))) ≤ ζ ^ 2)
    (A_star A_approx : G × G → Matrix (Fin r) (Fin r) ℂ)
    (hA_herm : ∀ z, (A_star z).IsHermitian)
    (hA_cov : ∀ h z,
      A_star (z + (h, h)) =
        (σ h z : Matrix (Fin r) (Fin r) ℂ) * A_star z *
          (σ h z : Matrix (Fin r) (Fin r) ℂ)ᴴ)
    (hA_gap : ravg (fun z => if mingapM (A_star z) ≤ γ then (1 : ℝ) else 0) < η)
    (hA_approx_step : IsStep L_A A_approx)
    (hA_approx_err : ravg (fun z => frobSq (A_star z - A_approx z)) ≤
      (scalarizeA r γ e) ^ 2) :
    ∃ (E : G × G → Prop)
      (_ : DecidablePred E)
      (U : G × G → Matrix.unitaryGroup (Fin r) ℂ)
      (ϕ : Fin r → G × G → ℂ)
      (W : G → Matrix.unitaryGroup (Fin r) ℂ)
      (c' : Fin r → G × G → ℂ)
      (ρ' : Fin r → G → G × G → ℂ),
      (∀ h z, E (z + (h, h)) ↔ E z) ∧
      ravg (fun z => if E z then (0 : ℝ) else 1) < η ∧
      (∀ j z, ‖ϕ j z‖ = 1) ∧
      (∀ h z, E z →
        (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
          (σ h z : Matrix (Fin r) (Fin r) ℂ) *
          (U z : Matrix (Fin r) (Fin r) ℂ) =
        Matrix.diagonal (fun j => star (ϕ j z) * ϕ j (z + (h, h)))) ∧
      (∀ z, E z →
        (Φ z : Matrix (Fin r) (Fin r) ℂ) =
          (U z : Matrix (Fin r) (Fin r) ℂ) *
            Matrix.diagonal (fun j => ϕ j z) *
            (W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ)) ∧
      (∀ (u0 : G → Fin r → ℂ) (z : G × G), E z →
        ∑ k : Fin r, R z k * ((Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ u0 (z.1 - z.2)) k =
          ∑ j : Fin r,
            (∑ k : Fin r, R z k * (U z : Matrix (Fin r) (Fin r) ℂ) k j) *
              ((W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ u0 (z.1 - z.2)) j *
              ϕ j z) ∧
      (∀ j z, ‖c' j z‖ ≤ 1) ∧
      (∀ j, IsStep (L * (L_A * L_A)) (c' j)) ∧
      (∀ j, ravg (fun z =>
        ‖(if E z then ∑ k : Fin r, R z k * (U z : Matrix (Fin r) (Fin r) ℂ) k j else 0) -
          c' j z‖ ^ 2) ≤ e ^ 2) ∧
      (∀ j h z, ‖ρ' j h z‖ ≤ 1) ∧
      (∀ j h, IsStep (L * (L_A * L_A)) (ρ' j h)) ∧
      (∀ j, ravg (fun p : G × (G × G) =>
        ‖star (ϕ j p.2) * ϕ j (p.2 + (p.1, p.1)) - ρ' j p.1 p.2‖ ^ 2) ≤ e ^ 2) := by
  classical
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrpos
  set t : ℝ := scalarizeT e
  set Qg : ℕ := scalarizeQg r e
  set θg : ℝ := scalarizeThetaG r γ e
  set Qp : ℕ := scalarizeQp r e
  set θp : ℝ := scalarizeThetaP r e
  set dstar : ℝ := scalarizeDStar r γ e
  set a : ℝ := scalarizeA r γ e
  have ht : 0 < t := scalarizeT_pos he
  have hQg_pos : 0 < Qg := scalarizeQg_pos r e
  have hQp_pos : 0 < Qp := scalarizeQp_pos r e
  have hθg : 0 < θg := scalarizeThetaG_pos r hγ
  have hθp : 0 < θp := scalarizeThetaP_pos hr e
  have hdstar : 0 < dstar := scalarizeDStar_pos hr hγ he
  have ha : 0 < a := scalarizeA_pos hr hγ he
  have hζ_le_t : ζ ≤ t := hζ_e
  have hζ_sq_le : ζ ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith) hζ_le_t
  -- Parameter inequalities
  have hQg_inv : (1 : ℝ) / (Qg : ℝ) ≤ t ^ 2 / (4000 * (r : ℝ)) := by
    have hQg_ge : 4000 * (r : ℝ) / t ^ 2 ≤ (Qg : ℝ) := by
      dsimp only [Qg, scalarizeQg]
      have hc := Nat.le_ceil (4000 * (r : ℝ) / t ^ 2)
      push_cast; linarith
    have h1 := one_div_le_one_div_of_le (by positivity) hQg_ge
    rwa [one_div_div] at h1
  have hQp_inv : ((r * r : ℕ) : ℝ) / (Qp : ℝ) ≤ t ^ 2 / (4000 * (r : ℝ)) := by
    have hQp_ge : 4000 * (r : ℝ) ^ 3 / t ^ 2 ≤ (Qp : ℝ) := by
      dsimp only [Qp, scalarizeQp]
      have hc := Nat.le_ceil (4000 * (r : ℝ) ^ 3 / t ^ 2)
      push_cast; linarith
    have hQp_r : (0 : ℝ) < (Qp : ℝ) := Nat.cast_pos.mpr hQp_pos
    rw [div_le_div_iff₀ hQp_r (by positivity)]
    push_cast
    have hmul : (r : ℝ) * (r : ℝ) * (4000 * (r : ℝ)) = t ^ 2 * (4000 * (r : ℝ) ^ 3 / t ^ 2) := by
      field_simp [ht.ne']
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hQp_ge (sq_nonneg t)
  have ha_div_d : a ^ 2 / dstar ^ 2 ≤ t ^ 2 / (2000 * (r : ℝ)) := by
    have hrat : a / dstar = t / (100 * ((r : ℝ) + 1)) := by
      have ha_eq : a = t * dstar / (100 * ((r : ℝ) + 1)) := rfl
      rw [ha_eq]
      field_simp [hdstar.ne']
    rw [← div_pow, hrat, div_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : 2000 * (r : ℝ) ≤ (100 * ((r : ℝ) + 1)) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hpoly (sq_nonneg t)
  have hd_θg : 4 * dstar < θg := by
    have h1 : dstar ≤ θg / 8 := min_le_left _ _
    linarith
  have hd_θp : 32 * dstar / γ < θp := by
    have h1 : dstar ≤ γ * θp / 64 := (min_le_right _ _).trans (min_le_left _ _)
    rw [div_lt_iff₀ hγ]; linarith
  have hd_t : 192 * (r : ℝ) * dstar / γ ≤ t / 10 := by
    have h1 : dstar ≤ γ * t / (3840 * (r : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [div_le_iff₀ hγ]
    have h2 : (3840 * (r : ℝ)) * dstar ≤ γ * t := by
      rwa [le_div_iff₀ (by positivity), mul_comm] at h1
    nlinarith
  -- Step 1: Choose spectral-gap threshold `v_star ∈ [γ/2, γ]` via `exists_grid_avoiding`.
  obtain ⟨kg, hv_lo, hv_hi, hgap_avoid⟩ := exists_grid_avoiding (Ω := G × G)
    (a := γ / 2) (b := γ) (by linarith) Qg hQg_pos 1 (fun z _ => mingapM (A_star z))
  set v_star : ℝ := γ / 2 + (2 * (kg.val : ℝ) + 1) * ((γ - γ / 2) / (2 * (Qg : ℝ)))
  have hvg_eq : (γ - γ / 2) / (2 * (Qg : ℝ)) / 2 = θg := by
    dsimp only [θg, scalarizeThetaG]; ring
  have hgap_bad :
      ravg (fun z : G × G => if |mingapM (A_star z) - v_star| ≤ θg then (1 : ℝ) else 0) ≤
        t ^ 2 / (4000 * (r : ℝ)) := by
    have hcongr : ravg (fun z : G × G =>
        if |mingapM (A_star z) - v_star| ≤ θg then (1 : ℝ) else 0) =
      ravg (fun z : G × G =>
        if ∃ _ : Fin 1, |mingapM (A_star z) - v_star| ≤ (γ - γ / 2) / (2 * (Qg : ℝ)) / 2
        then (1 : ℝ) else 0) := by
      refine ravg_congr fun z => ?_
      rw [hvg_eq]
      by_cases h : |mingapM (A_star z) - v_star| ≤ θg
      · simp [h]
      · simp [h]
    rw [hcongr]
    exact (by simpa using hgap_avoid : _ ≤ (1 : ℝ) / (Qg : ℝ)).trans hQg_inv
  -- Define translation-invariant good set `E`.
  let E : G × G → Prop := fun z => v_star < mingapM (A_star z)
  have hE_inv : ∀ h z, E (z + (h, h)) ↔ E z := by
    intro h z
    dsimp only [E]
    rw [hA_cov h z, mingapM_conj_unitary hr (hA_herm z) (σ h z)]
  have hE_bad : ravg (fun z : G × G => if E z then (0 : ℝ) else 1) < η := by
    have hle : ravg (fun z : G × G => if E z then (0 : ℝ) else 1) ≤
        ravg (fun z : G × G => if mingapM (A_star z) ≤ γ then (1 : ℝ) else 0) := by
      refine ravg_mono fun z => ?_
      by_cases hEz : E z
      · simp only [hEz, ↓reduceIte]; split_ifs <;> norm_num
      · have hle_g : mingapM (A_star z) ≤ γ := le_trans (not_lt.mp hEz) hv_hi
        simp [hEz, hle_g]
    exact lt_of_le_of_lt hle hA_gap
  -- Step 2: Modified fields `A, σ0, Φ0` on `E` vs `Eᶜ`.
  let A : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => if E z then A_star z else diagNat r
  let σ0 : G → G × G → Matrix.unitaryGroup (Fin r) ℂ := fun h z => if E z then σ h z else 1
  let Φ0 : G × G → Matrix.unitaryGroup (Fin r) ℂ := fun z => if E z then Φ z else 1
  have hA_h : ∀ z, (A z).IsHermitian := fun z => by
    dsimp only [A]; split_ifs
    · exact hA_herm z
    · exact diagNat_isHermitian r
  have hA_gap_lo : ∀ z, γ / 2 ≤ mingapM (A z) := fun z => by
    dsimp only [A]; split_ifs with hEz
    · exact le_trans hv_lo (le_of_lt hEz)
    · rw [mingapM_diagNat hr]; linarith
  have hA0_cov : ∀ h z,
      A (z + (h, h)) =
        (σ0 h z : Matrix (Fin r) (Fin r) ℂ) * A z * (σ0 h z : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
    intro h z
    dsimp only [A, σ0]
    by_cases hEz : E z
    · have hEz' : E (z + (h, h)) := (hE_inv h z).mpr hEz
      simp only [hEz, hEz', ↓reduceIte]
      exact hA_cov h z
    · have hEz' : ¬ E (z + (h, h)) := fun h' => hEz ((hE_inv h z).mp h')
      simp [hEz, hEz']
  have hσ0_coc : ∀ h k z,
      (σ0 (h + k) z : Matrix (Fin r) (Fin r) ℂ) =
        (σ0 h (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) *
          (σ0 k z : Matrix (Fin r) (Fin r) ℂ) := by
    intro h k z
    dsimp only [σ0]
    by_cases hEz : E z
    · have hEz' : E (z + (k, k)) := (hE_inv k z).mpr hEz
      simp only [hEz, hEz', ↓reduceIte]
      exact hσ_cocycle h k z
    · have hEz' : ¬ E (z + (k, k)) := fun h' => hEz ((hE_inv k z).mp h')
      simp [hEz, hEz']
  have hΦ0_trans : ∀ h z,
      (Φ0 (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ) =
        (σ0 h z : Matrix (Fin r) (Fin r) ℂ) * (Φ0 z : Matrix (Fin r) (Fin r) ℂ) := by
    intro h z
    dsimp only [Φ0, σ0]
    by_cases hEz : E z
    · have hEz' : E (z + (h, h)) := (hE_inv h z).mpr hEz
      simp only [hEz, hEz', ↓reduceIte]
      exact hΦ_trans h z
    · have hEz' : ¬ E (z + (h, h)) := fun h' => hEz ((hE_inv h z).mp h')
      simp [hEz, hEz']
  -- Step 3: Eigenprojections `P`, column norms `Y`, and pivot threshold `v_p`.
  let idx : Fin r → Fin (Fintype.card (Fin r)) := fun j => j.cast (Fintype.card_fin r).symm
  let P : G × G → Fin r → Matrix (Fin r) (Fin r) ℂ := fun z j => eigenproj₀ (hA_h z) (idx j)
  let Y : G × G → Fin r → Fin r → ℝ :=
    fun z j i => Real.sqrt (∑ a : Fin r, ‖P z j a i‖ ^ 2)
  have hvp_int : 1 / (3 * Real.sqrt (r : ℝ)) < 1 / (2 * Real.sqrt (r : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  obtain ⟨kp, hvp_lo, hvp_hi, hpiv_avoid⟩ := exists_grid_avoiding (Ω := G × G)
    (a := 1 / (3 * Real.sqrt (r : ℝ))) (b := 1 / (2 * Real.sqrt (r : ℝ)))
    hvp_int Qp hQp_pos (r * r)
    (fun z k => Y z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  set vp : ℝ := 1 / (3 * Real.sqrt (r : ℝ)) +
    (2 * (kp.val : ℝ) + 1) *
      ((1 / (2 * Real.sqrt (r : ℝ)) - 1 / (3 * Real.sqrt (r : ℝ))) / (2 * (Qp : ℝ)))
  have hvp_pos : 0 < vp := lt_of_lt_of_le (by positivity) hvp_lo
  have hvp_eq :
      (1 / (2 * Real.sqrt (r : ℝ)) - 1 / (3 * Real.sqrt (r : ℝ))) / (2 * (Qp : ℝ)) / 2 = θp := by
    have hθp_def : θp = 1 / (24 * Real.sqrt (r : ℝ) * (Qp : ℝ)) := rfl
    rw [hθp_def]
    have hQp_r : (0 : ℝ) < (Qp : ℝ) := Nat.cast_pos.mpr hQp_pos
    field_simp [hsqrt_pos.ne', hQp_r.ne']
    ring
  have hpiv_bad :
      ravg (fun z : G × G =>
        if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then (1 : ℝ) else 0) ≤
        t ^ 2 / (4000 * (r : ℝ)) := by
    have hcongr : ravg (fun z : G × G =>
        if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then (1 : ℝ) else 0) =
      ravg (fun z : G × G =>
        if ∃ k : Fin (r * r),
          |Y z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 - vp| ≤
            (1 / (2 * Real.sqrt (r : ℝ)) - 1 / (3 * Real.sqrt (r : ℝ))) /
              (2 * (Qp : ℝ)) / 2
        then (1 : ℝ) else 0) := by
      refine ravg_congr fun z => ?_
      rw [hvp_eq]
      have hiff : (∃ j i : Fin r, |Y z j i - vp| ≤ θp) ↔
          (∃ k : Fin (r * r),
            |Y z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 - vp| ≤ θp) := by
        constructor
        · rintro ⟨j, i, hji⟩
          exact ⟨finProdFinEquiv (j, i), by simpa using hji⟩
        · rintro ⟨k, hk⟩
          exact ⟨(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2, hk⟩
      by_cases h : ∃ j i : Fin r, |Y z j i - vp| ≤ θp
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
    rw [hcongr]
    exact hpiv_avoid.trans hQp_inv
  -- Step 4: Construct exact eigenbasis `U`.
  have hpiv_ne : ∀ z j, (Finset.univ.filter fun i : Fin r => vp < Y z j i).Nonempty := by
    intro z j
    obtain ⟨i, hi⟩ := exists_pivot_gt hr hvp_hi
      (fun i => Real.sqrt_nonneg _) (eigenproj₀_col_norm_sq_sum (hA_h z) (idx j))
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let piv : G × G → Fin r → Fin r :=
    fun z j => (Finset.univ.filter fun i : Fin r => vp < Y z j i).min' (hpiv_ne z j)
  have hpiv_gt : ∀ z j, vp < Y z j (piv z j) := fun z j =>
    (Finset.mem_filter.mp (Finset.min'_mem _ (hpiv_ne z j))).2
  let uCol : G × G → Fin r → Fin r → ℂ :=
    fun z j a => (((Y z j (piv z j))⁻¹ : ℝ) : ℂ) * P z j a (piv z j)
  have huCol_phase : ∀ z j, ∃ c : ℂ, ‖c‖ = 1 ∧
      uCol z j = c • (eigenvec₀ (hA_h z) (idx j)).ofLp := by
    intro z j
    let v := (eigenvec₀ (hA_h z) (idx j)).ofLp
    have hYeq : Y z j (piv z j) = ‖v (piv z j)‖ :=
      eigenproj₀_col_norm_eq (hA_h z) (idx j) (piv z j)
    have hYpos : 0 < Y z j (piv z j) := lt_trans hvp_pos (hpiv_gt z j)
    let c : ℂ := (((Y z j (piv z j))⁻¹ : ℝ) : ℂ) * star (v (piv z j))
    refine ⟨c, ?_, ?_⟩
    · dsimp only [c]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hYpos.le),
        norm_star, ← hYeq, inv_mul_cancel₀ hYpos.ne']
    · ext a
      dsimp only [uCol, P, eigenproj₀, rankOneProj, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        c, v]
      ring
  have huCol_eig : ∀ z j,
      A z *ᵥ uCol z j = ((hA_h z).eigenvalues₀ (idx j) : ℂ) • uCol z j := by
    intro z j
    obtain ⟨c, _, hc⟩ := huCol_phase z j
    rw [hc, Matrix.mulVec_smul, mulVec_eigenvec₀ (hA_h z) (idx j)]
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  have huCol_ortho : ∀ z j k,
      dotProduct (star (uCol z j)) (uCol z k) = if j = k then 1 else 0 := by
    intro z j k
    by_cases hjk : j = k
    · subst hjk
      obtain ⟨cj, hcj, hucj⟩ := huCol_phase z j
      rw [hucj, ite_eq_left rfl]
      have hdot : dotProduct (star (cj • (eigenvec₀ (hA_h z) (idx j)).ofLp))
          (cj • (eigenvec₀ (hA_h z) (idx j)).ofLp) =
          (cj * star cj) *
            inner ℂ (eigenvec₀ (hA_h z) (idx j)) (eigenvec₀ (hA_h z) (idx j)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hdot, orthonormal_iff_ite.mp (eigenvec₀ (hA_h z)).orthonormal (idx j) (idx j),
        ite_eq_left rfl, mul_one, mul_star_self_eq_norm_sq, hcj]
      simp
    · obtain ⟨cj, _, hucj⟩ := huCol_phase z j
      obtain ⟨ck, _, huck⟩ := huCol_phase z k
      rw [hucj, huck, ite_eq_right hjk]
      have hdot : dotProduct (star (cj • (eigenvec₀ (hA_h z) (idx j)).ofLp))
          (ck • (eigenvec₀ (hA_h z) (idx k)).ofLp) =
          (star cj * ck) *
            inner ℂ (eigenvec₀ (hA_h z) (idx j)) (eigenvec₀ (hA_h z) (idx k)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      have hne : idx j ≠ idx k := fun h => hjk (Fin.ext (by
        have := congr_arg Fin.val h; simpa [idx] using this))
      rw [hdot, orthonormal_iff_ite.mp (eigenvec₀ (hA_h z)).orthonormal (idx j) (idx k),
        ite_eq_right hne, mul_zero]
  let U_mat : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => Matrix.of fun a j => uCol z j a
  have hU_mem : ∀ z, U_mat z ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    intro z
    rw [Matrix.mem_unitaryGroup_iff']
    ext j k
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      U_mat, Matrix.of_apply, Matrix.one_apply]
    have h := huCol_ortho z j k
    simpa only [dotProduct, Pi.star_apply] using h
  let U : G × G → Matrix.unitaryGroup (Fin r) ℂ := fun z => ⟨U_mat z, hU_mem z⟩
  -- Step 5: Exact phases `sPhase`, `ϕ`, `W`, and factorization.
  let sPhase : Fin r → G → G × G → ℂ := fun j h z =>
    ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
      (σ0 h z : Matrix (Fin r) (Fin r) ℂ) *
      (U z : Matrix (Fin r) (Fin r) ℂ)) j j
  have hU_step : ∀ h z j, ∃ s : ℂ, ‖s‖ = 1 ∧
      (σ0 h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ uCol z j = s • uCol (z + (h, h)) j := by
    intro h z j
    have heig_eq : (hA_h (z + (h, h))).eigenvalues₀ = (hA_h z).eigenvalues₀ :=
      eigenvalues₀_conj_unitary (hA_h z) (σ0 h z) (hA_h (z + (h, h))) (hA0_cov h z)
    have hsimple : Function.Injective (hA_h z).eigenvalues₀ := by
      intro a b hab
      by_contra hne
      have hgap := mingapM_le_gap hr (hA_h z) a b hne
      have hlo := hA_gap_lo z
      rw [hab, sub_self, abs_zero] at hgap
      linarith
    let idx_inv : Fin (Fintype.card (Fin r)) → Fin r := fun k => k.cast (Fintype.card_fin r)
    have hidx_inv : ∀ k, idx (idx_inv k) = k := fun k => by ext; simp [idx, idx_inv]
    have hinv_idx : ∀ k, idx_inv (idx k) = k := fun k => by ext; simp [idx, idx_inv]
    have hres := unitary_conj_eigenvec_phase (hA_h z) (hA_h (z + (h, h))) (σ0 h z)
      (hA0_cov h z) heig_eq hsimple (idx j)
      (fun k => uCol z (idx_inv k))
      (fun k => by simpa [hidx_inv k] using huCol_eig z (idx_inv k))
      (fun k l => by
        rw [huCol_ortho z (idx_inv k) (idx_inv l)]
        by_cases hkl : k = l
        · subst hkl; simp
        · have : idx_inv k ≠ idx_inv l := fun h => hkl (by rw [← hidx_inv k, ← hidx_inv l, h])
          simp [hkl, this])
      (fun k => uCol (z + (h, h)) (idx_inv k))
      (fun k => by simpa [hidx_inv k] using huCol_eig (z + (h, h)) (idx_inv k))
      (fun k l => by
        rw [huCol_ortho (z + (h, h)) (idx_inv k) (idx_inv l)]
        by_cases hkl : k = l
        · subst hkl; simp
        · have : idx_inv k ≠ idx_inv l := fun h => hkl (by rw [← hidx_inv k, ← hidx_inv l, h])
          simp [hkl, this])
    simpa [hinv_idx j] using hres
  have hU_diag : ∀ h z,
      (U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        (σ0 h z : Matrix (Fin r) (Fin r) ℂ) *
        (U z : Matrix (Fin r) (Fin r) ℂ) =
      Matrix.diagonal (fun j => sPhase j h z) := by
    intro h z
    ext k j
    simp only [Matrix.diagonal_apply]
    by_cases hkj : k = j
    · subst hkj; rw [ite_eq_left rfl]
    · rw [ite_eq_right hkj]
      obtain ⟨s, _, hs⟩ := hU_step h z j
      have hent : ((U (z + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
          (σ0 h z : Matrix (Fin r) (Fin r) ℂ) *
          (U z : Matrix (Fin r) (Fin r) ℂ)) k j =
          dotProduct (star (uCol (z + (h, h)) k))
            ((σ0 h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ uCol z j) := by
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
          Pi.star_apply, U, U_mat, Matrix.of_apply]
      rw [hent, hs, dotProduct_smul, huCol_ortho (z + (h, h)) k j, ite_eq_right hkj, smul_zero]
  have hsPhase_norm : ∀ j h z, ‖sPhase j h z‖ = 1 := by
    intro j h z
    obtain ⟨s, hs1, hseq⟩ := hU_step h z j
    have heq : sPhase j h z = s := by
      have hent : sPhase j h z =
          dotProduct (star (uCol (z + (h, h)) j))
            ((σ0 h z : Matrix (Fin r) (Fin r) ℂ) *ᵥ uCol z j) := by
        dsimp only [sPhase]
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
          Pi.star_apply, U, U_mat, Matrix.of_apply]
      rw [hent, hseq, dotProduct_smul, huCol_ortho (z + (h, h)) j j, ite_eq_left rfl, smul_eq_mul,
        mul_one]
    rw [heq, hs1]
  have hsPhase_coc : ∀ j h k z, sPhase j (h + k) z = sPhase j h (z + (k, k)) * sPhase j k z := by
    intro j h k z
    have hdiag : Matrix.diagonal (fun i => sPhase i (h + k) z) =
        Matrix.diagonal (fun i => sPhase i h (z + (k, k)) * sPhase i k z) := by
      rw [← hU_diag (h + k) z, ← Matrix.diagonal_mul_diagonal,
        ← hU_diag h (z + (k, k)), ← hU_diag k z]
      have hadd : z + (h + k, h + k) = z + (k, k) + (h, h) := by ext <;> dsimp <;> abel
      have hUUh : (U (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) *
          (U (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 := by
        rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self (U (z + (k, k)))
      rw [hadd, hσ0_coc h k z]
      calc (U (z + (k, k) + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
              ((σ0 h (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) *
                (σ0 k z : Matrix (Fin r) (Fin r) ℂ)) *
              (U z : Matrix (Fin r) (Fin r) ℂ)
          = (U (z + (k, k) + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
              (σ0 h (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) * 1 *
              (σ0 k z : Matrix (Fin r) (Fin r) ℂ) *
              (U z : Matrix (Fin r) (Fin r) ℂ) := by simp [Matrix.mul_assoc]
        _ = (U (z + (k, k) + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
              (σ0 h (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) *
              ((U (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) *
                (U (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ)ᴴ) *
              (σ0 k z : Matrix (Fin r) (Fin r) ℂ) *
              (U z : Matrix (Fin r) (Fin r) ℂ) := by rw [hUUh]
        _ = ((U (z + (k, k) + (h, h)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
              (σ0 h (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ) *
              (U (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ)) *
            ((U (z + (k, k)) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
              (σ0 k z : Matrix (Fin r) (Fin r) ℂ) *
              (U z : Matrix (Fin r) (Fin r) ℂ)) := by simp only [Matrix.mul_assoc]
    have hjj := congr_fun (congr_fun hdiag j) j
    simpa [Matrix.diagonal_apply] using hjj
  let W : G → Matrix.unitaryGroup (Fin r) ℂ := fun d => star (U (d, 0)) * Φ0 (d, 0)
  let ϕ : Fin r → G × G → ℂ := fun j z => sPhase j z.2 (z.1 - z.2, 0)
  have hϕ_norm : ∀ j z, ‖ϕ j z‖ = 1 := fun j z => hsPhase_norm j z.2 (z.1 - z.2, 0)
  have hϕ_trans : ∀ j h z, ϕ j (z + (h, h)) = sPhase j h z * ϕ j z := by
    intro j h z
    dsimp only [ϕ]
    have hsub : (z + (h, h)).1 - (z + (h, h)).2 = z.1 - z.2 := by
      simp only [Prod.fst_add, Prod.snd_add]; abel
    have hsnd : (z + (h, h)).2 = h + z.2 := by simp only [Prod.snd_add]; abel
    have hbase : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
    rw [hsub, hsnd, hsPhase_coc j h z.2 (z.1 - z.2, 0), hbase]
  have hρ_eq : ∀ j h z, star (ϕ j z) * ϕ j (z + (h, h)) = sPhase j h z := by
    intro j h z
    rw [hϕ_trans j h z]
    have h1 : star (ϕ j z) * ϕ j z = 1 := by
      rw [mul_comm, mul_star_self_eq_norm_sq, hϕ_norm j z]; simp
    calc star (ϕ j z) * (sPhase j h z * ϕ j z)
        = sPhase j h z * (star (ϕ j z) * ϕ j z) := by ring
      _ = sPhase j h z := by rw [h1, mul_one]
  have hΦ0_fac : ∀ z,
      (Φ0 z : Matrix (Fin r) (Fin r) ℂ) =
        (U z : Matrix (Fin r) (Fin r) ℂ) *
          Matrix.diagonal (fun j => ϕ j z) *
          (W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) := by
    intro z
    have hbase : (z.1 - z.2, (0 : G)) + (z.2, z.2) = z := by ext <;> simp
    have htr := hΦ0_trans z.2 (z.1 - z.2, 0)
    rw [hbase] at htr
    have hU0 : (U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *
        (U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self (U (z.1 - z.2, 0))
    have hUz : (U z : Matrix (Fin r) (Fin r) ℂ) *
        (U z : Matrix (Fin r) (Fin r) ℂ)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self (U z)
    have hdiag_z : (U z : Matrix (Fin r) (Fin r) ℂ)ᴴ *
        (σ0 z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *
        (U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) =
        Matrix.diagonal (fun j => ϕ j z) := by
      have hd := hU_diag z.2 (z.1 - z.2, 0)
      rwa [hbase] at hd
    have hWcoe : (W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) =
        (U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
          (Φ0 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) := by
      simp [W, Matrix.star_eq_conjTranspose]
    rw [hWcoe, ← hdiag_z]
    calc (Φ0 z : Matrix (Fin r) (Fin r) ℂ)
        = (σ0 z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *
            (Φ0 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) := htr
      _ = 1 * (σ0 z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) * 1 *
            (Φ0 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) := by simp
      _ = ((U z : Matrix (Fin r) (Fin r) ℂ) * (U z : Matrix (Fin r) (Fin r) ℂ)ᴴ) *
            (σ0 z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *
            ((U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *
              (U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ)ᴴ) *
            (Φ0 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) := by rw [hUz, hU0]
      _ = (U z : Matrix (Fin r) (Fin r) ℂ) *
            ((U z : Matrix (Fin r) (Fin r) ℂ)ᴴ *
              (σ0 z.2 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ) *
              (U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ)) *
            ((U (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ)ᴴ *
              (Φ0 (z.1 - z.2, 0) : Matrix (Fin r) (Fin r) ℂ)) := by simp only [Matrix.mul_assoc]
  -- Step 6: Good points and cellwise stability.
  let Good : G × G → Prop := fun z =>
    opNormM (A_star z - A_approx z) ≤ dstar ∧
    θg < |mingapM (A_star z) - v_star| ∧
    ∀ j i : Fin r, θp < |Y z j i - vp|
  have hGood_bad_prob :
      ravg (fun z : G × G => if Good z then (0 : ℝ) else 1) ≤ t ^ 2 / (1000 * (r : ℝ)) := by
    have hmarkov : ravg (fun z : G × G =>
        if dstar < opNormM (A_star z - A_approx z) then (1 : ℝ) else 0) ≤
        t ^ 2 / (2000 * (r : ℝ)) := by
      have h1 : ravg (fun z : G × G =>
          if dstar < opNormM (A_star z - A_approx z) then (1 : ℝ) else 0) ≤
          ravg (fun z : G × G =>
            if dstar ^ 2 ≤ frobSq (A_star z - A_approx z) then (1 : ℝ) else 0) := by
        refine ravg_mono fun z => ?_
        by_cases h : dstar < opNormM (A_star z - A_approx z)
        · have hop_le : opNormM (A_star z - A_approx z) ≤ frobNorm (A_star z - A_approx z) :=
            opNormM_le_frobNorm _
          have hsq : dstar ^ 2 ≤ frobSq (A_star z - A_approx z) := by
            rw [← frobNorm_sq]
            have hneg : -frobNorm (A_star z - A_approx z) ≤ dstar := by
              linarith [frobNorm_nonneg (A_star z - A_approx z)]
            exact sq_le_sq' hneg (h.le.trans hop_le)
          simp [h, hsq]
        · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
      have h2 := ravg_indicator_le_div (f := fun z : G × G => frobSq (A_star z - A_approx z))
        (fun z => frobSq_nonneg _) (sq_pos_of_pos hdstar)
      have h3 : ravg (fun z : G × G => frobSq (A_star z - A_approx z)) / dstar ^ 2 ≤
          a ^ 2 / dstar ^ 2 :=
        div_le_div_of_nonneg_right hA_approx_err (sq_nonneg dstar)
      exact h1.trans (h2.trans (h3.trans ha_div_d))
    have hunion : ∀ z : G × G,
        (if Good z then (0 : ℝ) else 1) ≤
          (if dstar < opNormM (A_star z - A_approx z) then (1 : ℝ) else 0) +
          (if |mingapM (A_star z) - v_star| ≤ θg then (1 : ℝ) else 0) +
          (if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then (1 : ℝ) else 0) := by
      intro z
      by_cases hG : Good z
      · simp only [hG, ↓reduceIte]
        have h1 : (0 : ℝ) ≤ if dstar < opNormM (A_star z - A_approx z) then 1 else 0 := by
          split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ if |mingapM (A_star z) - v_star| ≤ θg then 1 else 0 := by
          split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
      · simp only [hG, ↓reduceIte]
        by_cases h1 : dstar < opNormM (A_star z - A_approx z)
        · simp only [h1, ↓reduceIte]
          have h2 : (0 : ℝ) ≤ if |mingapM (A_star z) - v_star| ≤ θg then 1 else 0 := by
            split_ifs <;> norm_num
          have h3 : (0 : ℝ) ≤ if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then 1 else 0 := by
            split_ifs <;> norm_num
          linarith
        · by_cases h2 : |mingapM (A_star z) - v_star| ≤ θg
          · simp only [h1, h2, ↓reduceIte]
            have h3 : (0 : ℝ) ≤ if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then 1 else 0 := by
              split_ifs <;> norm_num
            linarith
          · have h3 : ∃ j i : Fin r, |Y z j i - vp| ≤ θp := by
              by_contra hno
              push Not at hno
              exact hG ⟨not_lt.mp h1, not_le.mp h2, hno⟩
            simp [h1, h2, h3]
    calc ravg (fun z : G × G => if Good z then (0 : ℝ) else 1)
        ≤ ravg (fun z : G × G =>
            (if dstar < opNormM (A_star z - A_approx z) then (1 : ℝ) else 0) +
            (if |mingapM (A_star z) - v_star| ≤ θg then (1 : ℝ) else 0) +
            (if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then (1 : ℝ) else 0)) := ravg_mono hunion
      _ = ravg (fun z : G × G => if dstar < opNormM (A_star z - A_approx z) then (1 : ℝ) else 0) +
          ravg (fun z : G × G => if |mingapM (A_star z) - v_star| ≤ θg then (1 : ℝ) else 0) +
          ravg (fun z : G × G => if ∃ j i : Fin r, |Y z j i - vp| ≤ θp then (1 : ℝ) else 0) := by
          rw [ravg_add, ravg_add]
      _ ≤ t ^ 2 / (2000 * (r : ℝ)) + t ^ 2 / (4000 * (r : ℝ)) + t ^ 2 / (4000 * (r : ℝ)) := by
          linarith [hmarkov, hgap_bad, hpiv_bad]
      _ = t ^ 2 / (1000 * (r : ℝ)) := by ring
  have hCell_stable : ∀ z z' : G × G, Good z → Good z' → A_approx z = A_approx z' →
      (E z ↔ E z') ∧
      frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U z' : Matrix (Fin r) (Fin r) ℂ)) ≤
        (t / 10) ^ 2 := by
    intro z z' hz hz' hcell
    have hdiff_A : opNormM (A_star z - A_star z') ≤ 2 * dstar := by
      have heq : A_star z - A_star z' = (A_star z - A_approx z) - (A_star z' - A_approx z') := by
        rw [hcell]; abel
      rw [heq]
      exact (opNormM_sub_le _ _).trans (add_le_add hz.1 hz'.1) |>.trans (by linarith)
    have hgap_diff : |mingapM (A_star z) - mingapM (A_star z')| ≤ 4 * dstar := by
      have hw : ∀ j, |(hA_herm z).eigenvalues₀ j - (hA_herm z').eigenvalues₀ j| ≤ 2 * dstar :=
        fun j => (weyl_eigenvalues₀ (hA_herm z) (hA_herm z') j).trans hdiff_A
      exact (abs_mingapM_sub_le hr (hA_herm z) (hA_herm z') hw).trans (by linarith)
    have hE_iff : E z ↔ E z' := by
      dsimp only [E]
      have h1 := hz.2.1
      have h2 := hz'.2.1
      constructor
      · intro hgt
        have hgt' : v_star + θg < mingapM (A_star z) := by
          rwa [abs_of_pos (sub_pos.mpr hgt), lt_sub_iff_add_lt'] at h1
        have hle := (abs_le.mp hgap_diff).2
        linarith
      · intro hgt
        have hgt' : v_star + θg < mingapM (A_star z') := by
          rwa [abs_of_pos (sub_pos.mpr hgt), lt_sub_iff_add_lt'] at h2
        have hle := (abs_le.mp hgap_diff).1
        linarith
    refine ⟨hE_iff, ?_⟩
    by_cases hEz : E z
    · have hEz' : E z' := hE_iff.mp hEz
      have hAz : A z = A_star z := ite_eq_left hEz
      have hAz' : A z' = A_star z' := ite_eq_left hEz'
      have hP_diff : ∀ j : Fin r, opNormM (P z j - P z' j) ≤ 32 * dstar / γ := by
        intro j
        have hsep : ∀ k : Fin (Fintype.card (Fin r)), k ≠ idx j →
            γ / 2 ≤ |(hA_h z).eigenvalues₀ k - (hA_h z).eigenvalues₀ (idx j)| := by
          intro k hk
          exact (hA_gap_lo z).trans (mingapM_le_gap hr (hA_h z) k (idx j) hk)
        have hdk := eigenproj₀_perturbation (hA_h z) (hA_h z') (idx j) (by positivity) hsep
        have hdiff_Az : opNormM (A z - A z') ≤ 2 * dstar := by rwa [hAz, hAz']
        calc opNormM (P z j - P z' j)
            ≤ 8 * opNormM (A z - A z') / (γ / 2) := hdk
          _ ≤ 8 * (2 * dstar) / (γ / 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_Az (by norm_num))
                (by positivity)
          _ = 32 * dstar / γ := by ring
      have hY_diff : ∀ j i : Fin r, |Y z j i - Y z' j i| ≤ 32 * dstar / γ := by
        intro j i
        have hcol : Real.sqrt (∑ a : Fin r, ‖P z j a i - P z' j a i‖ ^ 2) ≤ 32 * dstar / γ := by
          have h1 := col_norm_le_opNormM (P z j - P z' j) i
          simpa only [Matrix.sub_apply] using h1.trans (hP_diff j)
        have hrev : |Y z j i - Y z' j i| ≤
            Real.sqrt (∑ a : Fin r, ‖P z j a i - P z' j a i‖ ^ 2) := by
          let v1 : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (fun a => P z j a i)
          let v2 : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (fun a => P z' j a i)
          have h1 : ‖v1‖ = Y z j i := EuclideanSpace.norm_eq v1
          have h2 : ‖v2‖ = Y z' j i := EuclideanSpace.norm_eq v2
          have h12 : ‖v1 - v2‖ = Real.sqrt (∑ a : Fin r, ‖P z j a i - P z' j a i‖ ^ 2) :=
            EuclideanSpace.norm_eq (v1 - v2)
          rw [← h1, ← h2, ← h12]
          exact abs_norm_sub_norm_le v1 v2
        exact hrev.trans hcol
      have hpiv_eq : ∀ j : Fin r, piv z j = piv z' j := by
        intro j
        have hset : Finset.univ.filter (fun i : Fin r => vp < Y z j i) =
            Finset.univ.filter (fun i : Fin r => vp < Y z' j i) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := hz.2.2 j i
          have h2 := hz'.2.2 j i
          have hd := hY_diff j i
          constructor
          · intro hgt
            have hgt' : vp + θp < Y z j i := by
              rwa [abs_of_pos (sub_pos.mpr hgt), lt_sub_iff_add_lt'] at h1
            have hle := (abs_le.mp hd).2
            linarith
          · intro hgt
            have hgt' : vp + θp < Y z' j i := by
              rwa [abs_of_pos (sub_pos.mpr hgt), lt_sub_iff_add_lt'] at h2
            have hle := (abs_le.mp hd).1
            linarith
        dsimp only [piv]
        congr 1
      have hcol_err : ∀ j : Fin r,
          ∑ a : Fin r, ‖uCol z j a - uCol z' j a‖ ^ 2 ≤
            (192 * Real.sqrt (r : ℝ) * dstar / γ) ^ 2 := by
        intro j
        set i0 : Fin r := piv z j
        have hi0' : piv z' j = i0 := (hpiv_eq j).symm
        have hnorm_b := norm_normalize_sub_le
          (fun a => P z j a i0) (fun a => P z' j a i0)
          (b := 1 / (3 * Real.sqrt (r : ℝ))) (by positivity)
          (hvp_lo.trans (hpiv_gt z j).le)
          (by rw [← hi0']; exact hvp_lo.trans (hpiv_gt z' j).le)
        have hcol_le : Real.sqrt (∑ a : Fin r, ‖P z j a i0 - P z' j a i0‖ ^ 2) ≤
            32 * dstar / γ := by
          have h1 := col_norm_le_opNormM (P z j - P z' j) i0
          simpa only [Matrix.sub_apply] using h1.trans (hP_diff j)
        have hle_sqrt : Real.sqrt (∑ a : Fin r, ‖uCol z j a - uCol z' j a‖ ^ 2) ≤
            192 * Real.sqrt (r : ℝ) * dstar / γ := by
          have hrew : ∀ a : Fin r, uCol z j a - uCol z' j a =
              (((Real.sqrt (∑ b, ‖P z j b i0‖ ^ 2))⁻¹ : ℝ) : ℂ) * P z j a i0 -
                (((Real.sqrt (∑ b, ‖P z' j b i0‖ ^ 2))⁻¹ : ℝ) : ℂ) * P z' j a i0 := by
            intro a; dsimp only [uCol, Y]; rw [hi0']
          simp_rw [hrew]
          calc Real.sqrt (∑ a, ‖(((Real.sqrt (∑ b, ‖P z j b i0‖ ^ 2))⁻¹ : ℝ) : ℂ) *
                  P z j a i0 - (((Real.sqrt (∑ b, ‖P z' j b i0‖ ^ 2))⁻¹ : ℝ) : ℂ) *
                  P z' j a i0‖ ^ 2)
              ≤ (2 / (1 / (3 * Real.sqrt (r : ℝ)))) *
                  Real.sqrt (∑ a : Fin r, ‖P z j a i0 - P z' j a i0‖ ^ 2) := hnorm_b
            _ ≤ (2 / (1 / (3 * Real.sqrt (r : ℝ)))) * (32 * dstar / γ) :=
                mul_le_mul_of_nonneg_left hcol_le (by positivity)
            _ = 192 * Real.sqrt (r : ℝ) * dstar / γ := by
                field_simp [hsqrt_pos.ne', hγ.ne']; ring
        have hnn : 0 ≤ ∑ a : Fin r, ‖uCol z j a - uCol z' j a‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [← Real.sq_sqrt hnn]
        exact sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ a, ‖uCol z j a - uCol z' j a‖ ^ 2),
          show (0 : ℝ) ≤ 192 * Real.sqrt (r : ℝ) * dstar / γ by positivity]) hle_sqrt
      calc frobSq ((U z : Matrix (Fin r) (Fin r) ℂ) - (U z' : Matrix (Fin r) (Fin r) ℂ))
          = ∑ j : Fin r, ∑ a : Fin r, ‖uCol z j a - uCol z' j a‖ ^ 2 := by
            unfold frobSq
            rw [Finset.sum_comm]
            rfl
        _ ≤ ∑ _j : Fin r, (192 * Real.sqrt (r : ℝ) * dstar / γ) ^ 2 :=
            Finset.sum_le_sum fun j _ => hcol_err j
        _ = (192 * (r : ℝ) * dstar / γ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hrpos.le]
            ring
        _ ≤ (t / 10) ^ 2 :=
            sq_le_sq' (by linarith [show (0 : ℝ) ≤ 192 * (r : ℝ) * dstar / γ by positivity]) hd_t
    · have hEz' : ¬ E z' := fun h => hEz (hE_iff.mpr h)
      have hAeq : A z = A z' := by simp only [A, hEz, hEz', ↓reduceIte]
      have hUeq : (U z : Matrix (Fin r) (Fin r) ℂ) = (U z' : Matrix (Fin r) (Fin r) ℂ) := by
        ext a j
        dsimp only [U, U_mat, Matrix.of_apply, uCol, piv, Y, P]
        have hPeq : ∀ k, eigenproj₀ (hA_h z) k = eigenproj₀ (hA_h z') k := fun k => by
          congr 1
        simp only [hPeq]
      rw [hUeq, sub_self, frobSq_zero]
      exact sq_nonneg _
  -- Step 7 & 8: Build step approximants `U'`, `e'`, `c'`, `ρ'` via modular helpers.
  obtain ⟨U', e', hLA_pos, hUE_step, he'_err, hU'_err⟩ :=
    scalarize_approx_U_e hr ht E Good U A_approx hA_approx_step hGood_bad_prob hCell_stable
  obtain ⟨c', ρ', hc'_norm, hc'_step, hc'_err, hρ'_norm, hρ'_step, hρ'_err⟩ :=
    scalarize_build_c'_ρ' hLA_pos he hζ hζ_e E σ σ_tilde U U' e' R R' ϕ hρ_eq
      hR_norm hR'_step hR'_norm hR'_err hσ_tilde_step hσ_tilde_err hUE_step he'_err hU'_err
  -- Assemble all 12 conclusions.
  refine ⟨E, Classical.decPred E, U, ϕ, W, c', ρ',
    hE_inv, hE_bad, hϕ_norm, ?_, ?_, ?_, hc'_norm, hc'_step, hc'_err,
    hρ'_norm, hρ'_step, hρ'_err⟩
  · intro h z hEz
    have hdiag := hU_diag h z
    have hσeq : σ0 h z = σ h z := ite_eq_left hEz
    rw [hσeq] at hdiag
    rw [hdiag]
    congr 1; funext j; exact (hρ_eq j h z).symm
  · intro z hEz
    have hΦeq : Φ0 z = Φ z := ite_eq_left hEz
    rw [← hΦeq]
    exact hΦ0_fac z
  · intro u0 z hEz
    have hΦeq : (Φ z : Matrix (Fin r) (Fin r) ℂ) =
        (U z : Matrix (Fin r) (Fin r) ℂ) * Matrix.diagonal (fun j => ϕ j z) *
          (W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) := by
      rw [← show Φ0 z = Φ z from ite_eq_left hEz]; exact hΦ0_fac z
    set w : Fin r → ℂ := (W (z.1 - z.2) : Matrix (Fin r) (Fin r) ℂ) *ᵥ u0 (z.1 - z.2)
    have hmul : (Φ z : Matrix (Fin r) (Fin r) ℂ) *ᵥ u0 (z.1 - z.2) =
        (U z : Matrix (Fin r) (Fin r) ℂ) *ᵥ (Matrix.diagonal (fun j => ϕ j z) *ᵥ w) := by
      rw [hΦeq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hmul]
    simp_rw [Matrix.mulVec, dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring

end EigenbasisScalarization

end Green55
