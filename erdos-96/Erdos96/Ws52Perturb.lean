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

public import Erdos96.Defs
public import Erdos96.Ws52Support
public import Erdos96.Ws52PerturbCore

/-!
# Seed Perturbation to Convex-Independent Unit-Distance Families for Erdős Problem 96

This module proves that any bipartite seed configuration in $\mathbb{C}$ satisfying the strict
support-function margin and imaginary-part orientation conditions can be perturbed radially to
yield a convex-independent point set in $\mathbb{R}^2$ of size $|V| \cdot 2^{|E|}$ with at least
$|E| \cdot 2^{|E| - 1}$ unit distances.
-/

@[expose] public section

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos96

/-- Squared Euclidean distance identity in $\mathbb{C}$ in terms of `star z₁ * z₂`. -/
private lemma norm_sub_sq_eq (z₁ z₂ : ℂ) :
    ‖z₁ - z₂‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 - 2 * (star z₁ * z₂).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.mul_re]
  ring

/-- Unit norm of `Complex.exp (Complex.I * (x : ℂ))` for real `x`. -/
private lemma norm_exp_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

/-- Real part of `Complex.exp (-(Complex.I * (x : ℂ)))`. -/
private lemma exp_neg_I_mul_ofReal_re (x : ℝ) :
    (Complex.exp (-(Complex.I * (x : ℂ)))).re = Real.cos x := by
  have harg : -(Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Imaginary part of `Complex.exp (-(Complex.I * (x : ℂ)))`. -/
private lemma exp_neg_I_mul_ofReal_im (x : ℝ) :
    (Complex.exp (-(Complex.I * (x : ℂ)))).im = -Real.sin x := by
  have harg : -(Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

/-- Perturbing a bipartite seed configuration radially produces a convex-independent point set in
$\mathbb{R}^2$ of cardinality $|V| \cdot 2^{|E|}$ with at least $|E| \cdot 2^{|E| - 1}$
unit-distance pairs. -/
theorem perturb_seed_to_convex_family
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ℓ r : E → V)
    (hLR : ∀ e₁ e₂, ℓ e₁ ≠ r e₂)
    (hSimple : ∀ e₁ e₂, ℓ e₁ = ℓ e₂ → r e₁ = r e₂ → e₁ = e₂)
    (a : V → ℂ) (w : E → ℂ)
    (ha_ne : ∀ i, a i ≠ 0)
    (ha_lt : ∀ i, ‖a i‖ < 1)
    (ha_norm_inj : Function.Injective (fun i => ‖a i‖))
    (hw_unit : ∀ e, ‖w e‖ = 1)
    (hdist : ∀ e, ‖a (ℓ e) - a (r e) * w e‖ = 1)
    (him : ∀ e, (star (a (ℓ e)) * a (r e) * w e).im < 0)
    (hH : ∀ i j, i ≠ j → supportH (a i) (a j) < -2 * ∑ e : E, ‖w e - 1‖) :
    ∃ P : Finset ℝ²,
      ConvexIndep (P : Set ℝ²) ∧
      P.card = Fintype.card V * 2 ^ Fintype.card E ∧
      Fintype.card E * 2 ^ (Fintype.card E - 1) ≤ unitDistNum P := by
  let ρ₀ : V → ℝ := fun i => ‖a i‖
  have hρ₀_pos : ∀ i, 0 < ρ₀ i := fun i => norm_pos_iff.mpr (ha_ne i)
  let α : V → ℂ := fun i => a i / (ρ₀ i : ℂ)
  have hα_norm : ∀ i, ‖α i‖ = 1 := fun i => by
    dsimp [α, ρ₀]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (a i)),
      div_self (norm_ne_zero_iff.mpr (ha_ne i))]
  have hρ₀_mul_α : ∀ i, (ρ₀ i : ℂ) * α i = a i := fun i => by
    dsimp [α]
    exact mul_div_cancel₀ (a i) (Complex.ofReal_ne_zero.mpr (ne_of_gt (hρ₀_pos i)))
  let u : E → ℂ := fun e => α (ℓ e) * star (α (r e))
  have hu_norm : ∀ e, ‖u e‖ = 1 := fun e => by
    change ‖α (ℓ e) * star (α (r e))‖ = 1
    rw [norm_mul, norm_star, hα_norm, hα_norm, mul_one]
  let θ : E → ℝ := fun e => Complex.arg (u e)
  have hexp_θ : ∀ e, Complex.exp (Complex.I * (θ e : ℂ)) = u e := fun e => by
    have h := Complex.norm_mul_exp_arg_mul_I (u e)
    rw [hu_norm e, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  have hexp_neg_θ : ∀ e, Complex.exp (-(Complex.I * (θ e : ℂ))) = star (α (ℓ e)) * α (r e) := by
    intro e
    have hu_mul : (star (α (ℓ e)) * α (r e)) * u e = 1 := by
      have h1 : star (α (ℓ e)) * α (ℓ e) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', hα_norm (ℓ e)]
        norm_num
      have h2 : α (r e) * star (α (r e)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hα_norm (r e)]
        norm_num
      change (star (α (ℓ e)) * α (r e)) * (α (ℓ e) * star (α (r e))) = 1
      calc
        star (α (ℓ e)) * α (r e) * (α (ℓ e) * star (α (r e)))
            = (star (α (ℓ e)) * α (ℓ e)) * (α (r e) * star (α (r e))) := by ring
        _ = 1 * 1 := by rw [h1, h2]
        _ = 1 := by ring
    have hexp_mul : Complex.exp (-(Complex.I * (θ e : ℂ))) * u e = 1 := by
      rw [← hexp_θ e, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hu_ne : u e ≠ 0 := by
      intro h0
      have := hu_norm e
      rw [h0, norm_zero] at this
      norm_num at this
    exact mul_right_cancel₀ hu_ne (hexp_mul.trans hu_mul.symm)
  -- At the seed radii ρ₀, verify cosLaw bounds and the exact angle representation of w.
  have hρ₀_feas_and_w : ∀ e,
      (-1 < cosLaw (ρ₀ (ℓ e)) (ρ₀ (r e)) ∧ cosLaw (ρ₀ (ℓ e)) (ρ₀ (r e)) < 1) ∧
      w e = Complex.exp (Complex.I * (θ e - gammaAngle (ρ₀ (ℓ e)) (ρ₀ (r e)))) := by
    intro e
    let ze : ℂ := Complex.exp (-(Complex.I * (θ e : ℂ))) * w e
    have hze_norm : ‖ze‖ = 1 := by
      change ‖Complex.exp (-(Complex.I * (θ e : ℂ))) * w e‖ = 1
      rw [hexp_neg_θ e, norm_mul, norm_mul, norm_star, hα_norm, hα_norm, hw_unit, mul_one, mul_one]
    have hprod_eq :
        star (a (ℓ e)) * a (r e) * w e = ((ρ₀ (ℓ e) * ρ₀ (r e) : ℝ) : ℂ) * ze := by
      have haℓ : star (a (ℓ e)) = (ρ₀ (ℓ e) : ℂ) * star (α (ℓ e)) := by
        rw [← hρ₀_mul_α (ℓ e), star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        ring
      have har : a (r e) = (ρ₀ (r e) : ℂ) * α (r e) := (hρ₀_mul_α (r e)).symm
      rw [haℓ, har]
      change (ρ₀ (ℓ e) : ℂ) * star (α (ℓ e)) * ((ρ₀ (r e) : ℂ) * α (r e)) * w e =
        ((ρ₀ (ℓ e) * ρ₀ (r e) : ℝ) : ℂ) * (Complex.exp (-(Complex.I * (θ e : ℂ))) * w e)
      rw [hexp_neg_θ e]
      push_cast
      ring
    have hre_prod : (star (a (ℓ e)) * a (r e) * w e).re = (ρ₀ (ℓ e) * ρ₀ (r e)) * ze.re := by
      rw [hprod_eq]
      simp [Complex.mul_re]
    have him_prod : (star (a (ℓ e)) * a (r e) * w e).im = (ρ₀ (ℓ e) * ρ₀ (r e)) * ze.im := by
      rw [hprod_eq]
      simp [Complex.mul_im]
    have hdist_sq : (1 : ℝ) = ρ₀ (ℓ e) ^ 2 + ρ₀ (r e) ^ 2 -
        2 * (star (a (ℓ e)) * a (r e) * w e).re := by
      have h1 := norm_sub_sq_eq (a (ℓ e)) (a (r e) * w e)
      rw [hdist e, one_pow, norm_mul, hw_unit e, mul_one, ← mul_assoc] at h1
      exact h1
    have hpos_prod : 0 < ρ₀ (ℓ e) * ρ₀ (r e) := mul_pos (hρ₀_pos (ℓ e)) (hρ₀_pos (r e))
    have hze_re : ze.re = cosLaw (ρ₀ (ℓ e)) (ρ₀ (r e)) := by
      unfold cosLaw
      have h1 := hρ₀_pos (ℓ e)
      have h2 := hρ₀_pos (r e)
      have hne : 2 * ρ₀ (ℓ e) * ρ₀ (r e) ≠ 0 := by positivity
      rw [eq_div_iff hne]
      linarith [hdist_sq, hre_prod]
    have hze_im_neg : ze.im < 0 := by
      have h := him e
      rw [him_prod] at h
      nlinarith
    have hze_sq : ze.re ^ 2 + ze.im ^ 2 = 1 := by
      have h := congrArg (fun x : ℝ => x ^ 2) hze_norm
      rw [Complex.sq_norm, Complex.normSq_apply] at h
      nlinarith
    have hcos_bounds : -1 < cosLaw (ρ₀ (ℓ e)) (ρ₀ (r e)) ∧ cosLaw (ρ₀ (ℓ e)) (ρ₀ (r e)) < 1 := by
      rw [← hze_re]
      have hsq_lt : ze.re ^ 2 < 1 := by nlinarith
      constructor <;> nlinarith
    refine ⟨hcos_bounds, ?_⟩
    let γ : ℝ := gammaAngle (ρ₀ (ℓ e)) (ρ₀ (r e))
    have hcos_γ : Real.cos γ = ze.re := by
      dsimp [γ, gammaAngle]
      rw [Real.cos_arccos (le_of_lt hcos_bounds.1) (le_of_lt hcos_bounds.2), hze_re]
    have hsin_γ_nonneg : 0 ≤ Real.sin γ := by
      dsimp [γ, gammaAngle]
      rw [Real.sin_arccos]
      exact Real.sqrt_nonneg _
    have hsin_γ_sq : Real.sin γ ^ 2 = ze.im ^ 2 := by
      have hcs := Real.sin_sq_add_cos_sq γ
      rw [hcos_γ] at hcs
      linarith
    have hsin_γ : ze.im = -Real.sin γ := by
      nlinarith
    have hze_eq : ze = Complex.exp (-(Complex.I * (γ : ℂ))) := by
      apply Complex.ext
      · rw [exp_neg_I_mul_ofReal_re, hcos_γ]
      · rw [exp_neg_I_mul_ofReal_im, hsin_γ]
    calc
      w e = Complex.exp (Complex.I * (θ e : ℂ)) * ze := by
        dsimp [ze]
        rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = Complex.exp (Complex.I * (θ e : ℂ)) * Complex.exp (-(Complex.I * (γ : ℂ))) := by
        rw [hze_eq]
      _ = Complex.exp (Complex.I * (θ e - γ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
  let b : (V → ℝ) → V → ℂ := fun ρ i => (ρ i : ℂ) * α i
  let wFun : (V → ℝ) → E → ℂ := fun ρ e =>
    Complex.exp (Complex.I * (θ e - gammaAngle (ρ (ℓ e)) (ρ (r e))))
  let U : Set (V → ℝ) :=
    {ρ | (∀ i, 0 < ρ i ∧ ρ i < 1) ∧
         (∀ i j, i ≠ j → ρ i ≠ ρ j) ∧
         (∀ e, -1 < cosLaw (ρ (ℓ e)) (ρ (r e)) ∧ cosLaw (ρ (ℓ e)) (ρ (r e)) < 1) ∧
         (∀ i j, i ≠ j → supportH (b ρ i) (b ρ j) < -2 * ∑ e : E, ‖wFun ρ e - 1‖)}
  have hρ₀_mem : ρ₀ ∈ U := by
    refine ⟨fun i => ⟨hρ₀_pos i, ha_lt i⟩, fun i j hij heq => hij (ha_norm_inj heq),
      fun e => (hρ₀_feas_and_w e).1, fun i j hij => ?_⟩
    have hb₀ : ∀ k, b ρ₀ k = a k := hρ₀_mul_α
    have hw₀ : ∀ e, wFun ρ₀ e = w e := fun e => (hρ₀_feas_and_w e).2.symm
    simpa [hb₀, hw₀] using hH i j hij
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro ρ hρ
    have hcos_cont : ∀ e, ContinuousAt (fun ρ' : V → ℝ => cosLaw (ρ' (ℓ e)) (ρ' (r e))) ρ := by
      intro e
      unfold cosLaw
      have hℓ : ContinuousAt (fun ρ' : V → ℝ => ρ' (ℓ e)) ρ := (continuous_apply (ℓ e)).continuousAt
      have hr : ContinuousAt (fun ρ' : V → ℝ => ρ' (r e)) ρ := (continuous_apply (r e)).continuousAt
      have hnum : ContinuousAt (fun ρ' : V → ℝ => ρ' (ℓ e) ^ 2 + ρ' (r e) ^ 2 - 1) ρ :=
        ((hℓ.pow 2).add (hr.pow 2)).sub continuousAt_const
      have hden : ContinuousAt (fun ρ' : V → ℝ => 2 * ρ' (ℓ e) * ρ' (r e)) ρ :=
        (continuousAt_const.mul hℓ).mul hr
      have hne : 2 * ρ (ℓ e) * ρ (r e) ≠ 0 := by
        have h1 := (hρ.1 (ℓ e)).1
        have h2 := (hρ.1 (r e)).1
        positivity
      exact hnum.div hden hne
    have hw_cont : ∀ e, ContinuousAt (fun ρ' : V → ℝ => wFun ρ' e) ρ := by
      intro e
      dsimp [wFun, gammaAngle]
      have hγ : ContinuousAt (fun ρ' : V → ℝ => (Real.arccos (cosLaw (ρ' (ℓ e)) (ρ' (r e))) : ℂ)) ρ :=
        Complex.continuous_ofReal.continuousAt.comp
          (Real.continuous_arccos.continuousAt.comp (hcos_cont e))
      exact Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (continuousAt_const.sub hγ))
    have hb_cont : ∀ i, ContinuousAt (fun ρ' : V → ℝ => b ρ' i) ρ := fun i =>
      (Complex.continuous_ofReal.continuousAt.comp (continuous_apply i).continuousAt).mul
        continuousAt_const
    have h1 : ∀ᶠ ρ' in nhds ρ, ∀ i, 0 < ρ' i ∧ ρ' i < 1 := by
      rw [Filter.eventually_all]
      intro i
      have ha1 := (continuousAt_const : ContinuousAt (fun _ : V → ℝ => (0 : ℝ)) ρ).eventually_lt
        (continuous_apply i).continuousAt (hρ.1 i).1
      have ha2 := (continuous_apply i).continuousAt.eventually_lt
        (continuousAt_const : ContinuousAt (fun _ : V → ℝ => (1 : ℝ)) ρ) (hρ.1 i).2
      exact ha1.and ha2
    have h2 : ∀ᶠ ρ' in nhds ρ, ∀ i j, i ≠ j → ρ' i ≠ ρ' j := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h => absurd hij h
      · have hsub : ContinuousAt (fun ρ' : V → ℝ => ρ' i - ρ' j) ρ :=
          (continuous_apply i).continuousAt.sub (continuous_apply j).continuousAt
        exact (hsub.eventually_ne (sub_ne_zero.mpr (hρ.2.1 i j hij))).mono
          fun _ h _ => sub_ne_zero.mp h
    have h3 : ∀ᶠ ρ' in nhds ρ,
        ∀ e, -1 < cosLaw (ρ' (ℓ e)) (ρ' (r e)) ∧ cosLaw (ρ' (ℓ e)) (ρ' (r e)) < 1 := by
      rw [Filter.eventually_all]
      intro e
      have ha1 := (continuousAt_const : ContinuousAt (fun _ : V → ℝ => (-1 : ℝ)) ρ).eventually_lt
        (hcos_cont e) (hρ.2.2.1 e).1
      have ha2 := (hcos_cont e).eventually_lt
        (continuousAt_const : ContinuousAt (fun _ : V → ℝ => (1 : ℝ)) ρ) (hρ.2.2.1 e).2
      exact ha1.and ha2
    have h4 : ∀ᶠ ρ' in nhds ρ,
        ∀ i j, i ≠ j → supportH (b ρ' i) (b ρ' j) < -2 * ∑ e : E, ‖wFun ρ' e - 1‖ := by
      have hsum_cont : ∀ S : Finset E,
          ContinuousAt (fun ρ' : V → ℝ => ∑ e ∈ S, ‖wFun ρ' e - 1‖) ρ := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          simpa using (continuousAt_const : ContinuousAt (fun _ : V → ℝ => (0 : ℝ)) ρ)
        | @insert e S he ih =>
          have he_cont : ContinuousAt (fun ρ' : V → ℝ => ‖wFun ρ' e - 1‖) ρ :=
            continuous_norm.continuousAt.comp ((hw_cont e).sub continuousAt_const)
          simp_rw [Finset.sum_insert he]
          exact he_cont.fun_add ih
      have hrhs_cont : ContinuousAt (fun ρ' : V → ℝ => -2 * ∑ e : E, ‖wFun ρ' e - 1‖) ρ :=
        continuousAt_const.mul (hsum_cont Finset.univ)
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h => absurd hij h
      · have hlhs_cont : ContinuousAt (fun ρ' : V → ℝ => supportH (b ρ' i) (b ρ' j)) ρ :=
          continuous_supportH.continuousAt.comp ((hb_cont i).prodMk (hb_cont j))
        exact (hlhs_cont.eventually_lt hrhs_cont (hρ.2.2.2 i j hij)).mono fun _ h _ => h
    exact (h1.and (h2.and (h3.and h4))).mono fun ρ' h => h
  obtain ⟨ρ, hρU, hProd_inj⟩ :=
    exists_distinct_subset_products ℓ r hLR hSimple U hU_open ⟨ρ₀, hρ₀_mem⟩
      (fun ρ' hρ' i => (hρ'.1 i).1) (fun ρ' hρ' e => hρ'.2.2.1 e) θ
  have hb_norm : ∀ i, ‖b ρ i‖ = ρ i := fun i => by
    dsimp [b]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hρU.1 i).1), hα_norm i, mul_one]
  have hw_unit' : ∀ e, ‖wFun ρ e‖ = 1 := fun e => by
    dsimp [wFun]
    have harg : Complex.I * ((θ e : ℂ) - (gammaAngle (ρ (ℓ e)) (ρ (r e)) : ℂ)) =
        Complex.I * ((θ e - gammaAngle (ρ (ℓ e)) (ρ (r e)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg]
    exact norm_exp_I_mul_ofReal _
  have hdist' : ∀ e, ‖b ρ (ℓ e) - b ρ (r e) * wFun ρ e‖ = 1 := by
    intro e
    let r₁ : ℝ := ρ (ℓ e)
    let r₂ : ℝ := ρ (r e)
    let γ : ℝ := gammaAngle r₁ r₂
    have hr₁_pos : 0 < r₁ := (hρU.1 (ℓ e)).1
    have hr₂_pos : 0 < r₂ := (hρU.1 (r e)).1
    have hfeas_e := hρU.2.2.1 e
    have hprod_eq :
        star (b ρ (ℓ e)) * (b ρ (r e) * wFun ρ e) =
          ((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (γ : ℂ))) := by
      have hbℓ : star (b ρ (ℓ e)) = (r₁ : ℂ) * star (α (ℓ e)) := by
        show star ((r₁ : ℂ) * α (ℓ e)) = (r₁ : ℂ) * star (α (ℓ e))
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        ring
      have hrot : star (α (ℓ e)) * α (r e) * wFun ρ e = Complex.exp (-(Complex.I * (γ : ℂ))) := by
        rw [← hexp_neg_θ e]
        dsimp [wFun, γ, r₁, r₂]
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [hbℓ]
      change (r₁ : ℂ) * star (α (ℓ e)) * ((r₂ : ℂ) * α (r e) * wFun ρ e) =
        ((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (γ : ℂ)))
      calc
        (r₁ : ℂ) * star (α (ℓ e)) * ((r₂ : ℂ) * α (r e) * wFun ρ e)
            = ((r₁ * r₂ : ℝ) : ℂ) * (star (α (ℓ e)) * α (r e) * wFun ρ e) := by push_cast; ring
        _ = ((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (γ : ℂ))) := by rw [hrot]
    have hre_eq : (star (b ρ (ℓ e)) * (b ρ (r e) * wFun ρ e)).re = r₁ * r₂ * cosLaw r₁ r₂ := by
      rw [hprod_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        exp_neg_I_mul_ofReal_re, zero_mul, sub_zero]
      have hcos_γ : Real.cos γ = cosLaw r₁ r₂ := by
        dsimp [γ, gammaAngle]
        exact Real.cos_arccos (le_of_lt hfeas_e.1) (le_of_lt hfeas_e.2)
      rw [hcos_γ]
    have hsq : ‖b ρ (ℓ e) - b ρ (r e) * wFun ρ e‖ ^ 2 = 1 := by
      rw [norm_sub_sq_eq, hb_norm (ℓ e), norm_mul, hb_norm (r e), hw_unit' e, mul_one, hre_eq]
      change r₁ ^ 2 + r₂ ^ 2 - 2 * (r₁ * r₂ * cosLaw r₁ r₂) = 1
      unfold cosLaw
      have hne : 2 * r₁ * r₂ ≠ 0 := by positivity
      field_simp [hne]
      ring
    have hnn : 0 ≤ ‖b ρ (ℓ e) - b ρ (r e) * wFun ρ e‖ := norm_nonneg _
    nlinarith
  exact rotation_product_construction ℓ r hLR hSimple (b ρ) (wFun ρ)
    (fun i => norm_pos_iff.mp (by rw [hb_norm i]; exact (hρU.1 i).1))
    (fun i => by rw [hb_norm i]; exact le_of_lt (hρU.1 i).2)
    (fun i j hij => by
      dsimp only at hij
      by_contra hne
      rw [hb_norm i, hb_norm j] at hij
      exact hρU.2.1 i j hne hij)
    hw_unit' hdist' hρU.2.2.2 hProd_inj

end Erdos96
