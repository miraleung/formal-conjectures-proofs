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

/-!
# Perturbation Core for Erdős Problem 96

This file proves the strict mixed-difference positivity of the law-of-cosines angle
`gammaAngle r s = Real.arccos ((r ^ 2 + s ^ 2 - 1) / (2 * r * s))` and uses it to
establish a general subset-product perturbation lemma: for any simple bipartite edge set
with radii varying in a nonempty open feasible domain, there exists a parameter choice
making all subset products of the unit-modulus edge weights pairwise distinct.
-/

@[expose] public section

namespace Erdos96

/-- The law-of-cosines cosine `(r ^ 2 + s ^ 2 - 1) / (2 * r * s)` opposite side length `1`
in a triangle with side lengths `r`, `s`, and `1`. -/
noncomputable def cosLaw (r s : ℝ) : ℝ := (r ^ 2 + s ^ 2 - 1) / (2 * r * s)

/-- The law-of-cosines angle `arccos ((r ^ 2 + s ^ 2 - 1) / (2 * r * s))`. -/
noncomputable def gammaAngle (r s : ℝ) : ℝ := Real.arccos (cosLaw r s)

/-- The partial derivative `∂(gammaAngle)/∂r` at `(r, s)`. -/
noncomputable def dGammaDr (r s : ℝ) : ℝ :=
  -(r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s * Real.sqrt (1 - (cosLaw r s) ^ 2))

lemma one_sub_cosLaw_sq_pos {r s : ℝ} (h : -1 < cosLaw r s ∧ cosLaw r s < 1) :
    0 < 1 - (cosLaw r s) ^ 2 := by
  nlinarith

lemma hasDerivAt_cosLaw_left {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    HasDerivAt (fun x => cosLaw x s) ((r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s)) r := by
  unfold cosLaw
  have hnum : HasDerivAt (fun x : ℝ => x ^ 2 + s ^ 2 - 1) (2 * r) r := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact (h1.add_const (s ^ 2)).sub_const (1 : ℝ)
  have hden : HasDerivAt (fun x : ℝ => 2 * x * s) (2 * s) r := by
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) r := (hasDerivAt_id r).const_mul 2
    simpa using h1.mul_const s
  have hne : 2 * r * s ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hr) hs
  have hdiv : HasDerivAt (fun x : ℝ => (x ^ 2 + s ^ 2 - 1) / (2 * x * s))
      ((2 * r * (2 * r * s) - (r ^ 2 + s ^ 2 - 1) * (2 * s)) / (2 * r * s) ^ 2) r :=
    hnum.fun_div hden hne
  have heq : (2 * r * (2 * r * s) - (r ^ 2 + s ^ 2 - 1) * (2 * s)) / (2 * r * s) ^ 2 =
      (r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s) := by
    field_simp [hr, hs]
    ring
  rwa [heq] at hdiv

lemma hasDerivAt_cosLaw_right {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    HasDerivAt (fun y => cosLaw r y) ((s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2)) s := by
  unfold cosLaw
  have hnum : HasDerivAt (fun y : ℝ => r ^ 2 + y ^ 2 - 1) (2 * s) s := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    exact (h1.const_add (r ^ 2)).sub_const (1 : ℝ)
  have hden : HasDerivAt (fun y : ℝ => 2 * r * y) (2 * r) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * r)
  have hne : 2 * r * s ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hr) hs
  have hdiv : HasDerivAt (fun y : ℝ => (r ^ 2 + y ^ 2 - 1) / (2 * r * y))
      ((2 * s * (2 * r * s) - (r ^ 2 + s ^ 2 - 1) * (2 * r)) / (2 * r * s) ^ 2) s :=
    hnum.fun_div hden hne
  have heq : (2 * s * (2 * r * s) - (r ^ 2 + s ^ 2 - 1) * (2 * r)) / (2 * r * s) ^ 2 =
      (s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2) := by
    field_simp [hr, hs]
    ring
  rwa [heq] at hdiv

lemma hasDerivAt_gammaAngle_left {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0)
    (h : -1 < cosLaw r s ∧ cosLaw r s < 1) :
    HasDerivAt (fun x => gammaAngle x s) (dGammaDr r s) r := by
  unfold gammaAngle dGammaDr
  have hc := hasDerivAt_cosLaw_left hr hs
  have harc := Real.hasDerivAt_arccos (ne_of_gt h.1) (ne_of_lt h.2)
  have hcomp := harc.comp r hc
  have hsq : Real.sqrt (1 - (cosLaw r s) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (one_sub_cosLaw_sq_pos h))
  have heq : -(1 / Real.sqrt (1 - (cosLaw r s) ^ 2)) * ((r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s)) =
      -(r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s * Real.sqrt (1 - (cosLaw r s) ^ 2)) := by
    field_simp [hr, hs, hsq]
  rwa [heq] at hcomp

lemma hasDerivAt_dGammaDr_right {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0)
    (h : -1 < cosLaw r s ∧ cosLaw r s < 1) :
    HasDerivAt (fun y => dGammaDr r y)
      (1 / (r ^ 2 * s ^ 2 * (1 - (cosLaw r s) ^ 2) * Real.sqrt (1 - (cosLaw r s) ^ 2))) s := by
  have hpos : 0 < 1 - (cosLaw r s) ^ 2 := one_sub_cosLaw_sq_pos h
  have hsqpos : 0 < Real.sqrt (1 - (cosLaw r s) ^ 2) := Real.sqrt_pos.mpr hpos
  have hsqne : Real.sqrt (1 - (cosLaw r s) ^ 2) ≠ 0 := ne_of_gt hsqpos
  have hsq_sq : Real.sqrt (1 - (cosLaw r s) ^ 2) ^ 2 = 1 - (cosLaw r s) ^ 2 :=
    Real.sq_sqrt (le_of_lt hpos)
  have hcr : HasDerivAt (fun y : ℝ => -(r ^ 2 - y ^ 2 + 1) / (2 * r ^ 2 * y))
      ((r ^ 2 + s ^ 2 + 1) / (2 * r ^ 2 * s ^ 2)) s := by
    have hnum : HasDerivAt (fun y : ℝ => -(r ^ 2 - y ^ 2 + 1)) (2 * s) s := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have h2 : HasDerivAt (fun y : ℝ => r ^ 2 - y ^ 2 + 1) (-(2 * s)) s :=
        (h1.const_sub (r ^ 2)).add_const (1 : ℝ)
      simpa using h2.fun_neg
    have hden : HasDerivAt (fun y : ℝ => 2 * r ^ 2 * y) (2 * r ^ 2) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * r ^ 2)
    have hne : 2 * r ^ 2 * s ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr)) hs
    have hdiv := hnum.fun_div hden hne
    have heq : (2 * s * (2 * r ^ 2 * s) - -(r ^ 2 - s ^ 2 + 1) * (2 * r ^ 2)) /
        (2 * r ^ 2 * s) ^ 2 = (r ^ 2 + s ^ 2 + 1) / (2 * r ^ 2 * s ^ 2) := by
      field_simp [hr, hs]
      ring
    rwa [heq] at hdiv
  have hc := hasDerivAt_cosLaw_right hr hs
  have h1mc2 : HasDerivAt (fun y : ℝ => 1 - (cosLaw r y) ^ 2)
      (-(2 * cosLaw r s * ((s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2)))) s := by
    have hsqc : HasDerivAt (fun y : ℝ => (cosLaw r y) ^ 2)
        (2 * cosLaw r s * ((s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2))) s := by
      simpa using hc.fun_pow 2
    exact hsqc.const_sub (1 : ℝ)
  have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (1 - (cosLaw r y) ^ 2))
      (-(2 * cosLaw r s * ((s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2))) /
        (2 * Real.sqrt (1 - (cosLaw r s) ^ 2))) s := by
    have hs' := (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp s h1mc2
    have heq : 1 / (2 * Real.sqrt (1 - (cosLaw r s) ^ 2)) *
        -(2 * cosLaw r s * ((s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2))) =
        -(2 * cosLaw r s * ((s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2))) /
          (2 * Real.sqrt (1 - (cosLaw r s) ^ 2)) := by
      ring
    rwa [heq] at hs'
  have hdiv := hcr.fun_div hsqrt hsqne
  have heq_fn : (fun y : ℝ => dGammaDr r y) =
      (fun y : ℝ => (-(r ^ 2 - y ^ 2 + 1) / (2 * r ^ 2 * y)) /
        Real.sqrt (1 - (cosLaw r y) ^ 2)) := by
    ext y
    unfold dGammaDr
    ring
  rw [heq_fn]
  have h1ne : 1 - (cosLaw r s) ^ 2 ≠ 0 := ne_of_gt hpos
  have halg :
      ((r ^ 2 + s ^ 2 + 1) / (2 * r ^ 2 * s ^ 2) * (1 - (cosLaw r s) ^ 2) +
        (-(r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s)) *
          (cosLaw r s * ((s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2)))) =
      1 / (r ^ 2 * s ^ 2) := by
    unfold cosLaw
    field_simp [hr, hs]
    ring
  have hmul :
      ((r ^ 2 + s ^ 2 + 1) / (2 * r ^ 2 * s ^ 2) * Real.sqrt (1 - (cosLaw r s) ^ 2) -
        -(r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s) *
          (-(2 * cosLaw r s * ((s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2))) /
            (2 * Real.sqrt (1 - (cosLaw r s) ^ 2)))) *
        Real.sqrt (1 - (cosLaw r s) ^ 2) =
      1 / (r ^ 2 * s ^ 2) := by
    calc
      _ = (r ^ 2 + s ^ 2 + 1) / (2 * r ^ 2 * s ^ 2) *
            Real.sqrt (1 - (cosLaw r s) ^ 2) ^ 2 +
          (-(r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s)) *
            (cosLaw r s * ((s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2))) := by
        field_simp [hsqne]
        ring
      _ = (r ^ 2 + s ^ 2 + 1) / (2 * r ^ 2 * s ^ 2) * (1 - (cosLaw r s) ^ 2) +
          (-(r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s)) *
            (cosLaw r s * ((s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2))) := by
        rw [hsq_sq]
      _ = 1 / (r ^ 2 * s ^ 2) := halg
  have hderiv_eq :
      ((r ^ 2 + s ^ 2 + 1) / (2 * r ^ 2 * s ^ 2) * Real.sqrt (1 - (cosLaw r s) ^ 2) -
        -(r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s) *
          (-(2 * cosLaw r s * ((s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2))) /
            (2 * Real.sqrt (1 - (cosLaw r s) ^ 2)))) /
        Real.sqrt (1 - (cosLaw r s) ^ 2) ^ 2 =
      1 / (r ^ 2 * s ^ 2 * (1 - (cosLaw r s) ^ 2) * Real.sqrt (1 - (cosLaw r s) ^ 2)) := by
    rw [hsq_sq]
    have hnum_eq :
        (r ^ 2 + s ^ 2 + 1) / (2 * r ^ 2 * s ^ 2) * Real.sqrt (1 - (cosLaw r s) ^ 2) -
        -(r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s) *
          (-(2 * cosLaw r s * ((s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2))) /
            (2 * Real.sqrt (1 - (cosLaw r s) ^ 2))) =
        (1 / (r ^ 2 * s ^ 2)) / Real.sqrt (1 - (cosLaw r s) ^ 2) := by
      exact eq_div_of_mul_eq hsqne hmul
    rw [hnum_eq]
    field_simp [hr, hs, h1ne, hsqne]
  rwa [hderiv_eq] at hdiv

/-- Strict positivity of the mixed second difference of `gammaAngle` on any feasible rectangle. -/
theorem gammaAngle_rect_pos {r₁ r₂ s₁ s₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (hfeas : ∀ r ∈ Set.Icc r₁ r₂, ∀ s ∈ Set.Icc s₁ s₂,
      -1 < cosLaw r s ∧ cosLaw r s < 1) :
    0 < gammaAngle r₂ s₂ - gammaAngle r₁ s₂ - gammaAngle r₂ s₁ + gammaAngle r₁ s₁ := by
  have hd_lt : ∀ r ∈ Set.Icc r₁ r₂, dGammaDr r s₁ < dGammaDr r s₂ := by
    intro r hr_mem
    have hr_pos : 0 < r := lt_of_lt_of_le hr₁ hr_mem.1
    have hderiv : ∀ s ∈ Set.Icc s₁ s₂,
        HasDerivAt (fun y => dGammaDr r y)
          (1 / (r ^ 2 * s ^ 2 * (1 - (cosLaw r s) ^ 2) *
            Real.sqrt (1 - (cosLaw r s) ^ 2))) s := by
      intro s hs_mem
      have hs_pos : 0 < s := lt_of_lt_of_le hs₁ hs_mem.1
      exact hasDerivAt_dGammaDr_right (ne_of_gt hr_pos) (ne_of_gt hs_pos) (hfeas r hr_mem s hs_mem)
    have hcont : ContinuousOn (fun y => dGammaDr r y) (Set.Icc s₁ s₂) :=
      fun s hs_mem => (hderiv s hs_mem).continuousAt.continuousWithinAt
    have hpos_deriv : ∀ s ∈ interior (Set.Icc s₁ s₂), 0 < deriv (fun y => dGammaDr r y) s := by
      intro s hs_int
      have hs_mem : s ∈ Set.Icc s₁ s₂ := interior_subset hs_int
      have hs_pos : 0 < s := lt_of_lt_of_le hs₁ hs_mem.1
      rw [(hderiv s hs_mem).deriv]
      have h1 : 0 < 1 - (cosLaw r s) ^ 2 := one_sub_cosLaw_sq_pos (hfeas r hr_mem s hs_mem)
      positivity
    have hmono : StrictMonoOn (fun y => dGammaDr r y) (Set.Icc s₁ s₂) :=
      strictMonoOn_of_deriv_pos (convex_Icc s₁ s₂) hcont hpos_deriv
    exact hmono (Set.left_mem_Icc.mpr (le_of_lt hs)) (Set.right_mem_Icc.mpr (le_of_lt hs)) hs
  let φ : ℝ → ℝ := fun r => gammaAngle r s₂ - gammaAngle r s₁
  have hφ_deriv : ∀ r ∈ Set.Icc r₁ r₂, HasDerivAt φ (dGammaDr r s₂ - dGammaDr r s₁) r := by
    intro r hr_mem
    have hr_pos : 0 < r := lt_of_lt_of_le hr₁ hr_mem.1
    have hs₂_pos : 0 < s₂ := lt_trans hs₁ hs
    have h2 := hasDerivAt_gammaAngle_left (ne_of_gt hr_pos) (ne_of_gt hs₂_pos)
      (hfeas r hr_mem s₂ (Set.right_mem_Icc.mpr (le_of_lt hs)))
    have h1 := hasDerivAt_gammaAngle_left (ne_of_gt hr_pos) (ne_of_gt hs₁)
      (hfeas r hr_mem s₁ (Set.left_mem_Icc.mpr (le_of_lt hs)))
    exact h2.fun_sub h1
  have hφ_cont : ContinuousOn φ (Set.Icc r₁ r₂) :=
    fun r hr_mem => (hφ_deriv r hr_mem).continuousAt.continuousWithinAt
  have hφ_pos : ∀ r ∈ interior (Set.Icc r₁ r₂), 0 < deriv φ r := by
    intro r hr_int
    have hr_mem : r ∈ Set.Icc r₁ r₂ := interior_subset hr_int
    rw [(hφ_deriv r hr_mem).deriv]
    exact sub_pos.mpr (hd_lt r hr_mem)
  have hφ_mono : StrictMonoOn φ (Set.Icc r₁ r₂) :=
    strictMonoOn_of_deriv_pos (convex_Icc r₁ r₂) hφ_cont hφ_pos
  have hlt := hφ_mono (Set.left_mem_Icc.mpr (le_of_lt hr)) (Set.right_mem_Icc.mpr (le_of_lt hr)) hr
  dsimp [φ] at hlt
  linarith

lemma continuousOn_gammaAngle_edge
    {V E : Type*} (ℓ r : E → V)
    (U : Set (V → ℝ))
    (hU_pos : ∀ ρ ∈ U, ∀ i, 0 < ρ i)
    (e : E) :
    ContinuousOn (fun ρ : V → ℝ => gammaAngle (ρ (ℓ e)) (ρ (r e))) U := by
  unfold gammaAngle cosLaw
  refine Real.continuous_arccos.comp_continuousOn ?_
  have hℓ : ContinuousOn (fun ρ : V → ℝ => ρ (ℓ e)) U := (continuous_apply (ℓ e)).continuousOn
  have hr : ContinuousOn (fun ρ : V → ℝ => ρ (r e)) U := (continuous_apply (r e)).continuousOn
  have hnum : ContinuousOn (fun ρ : V → ℝ => ρ (ℓ e) ^ 2 + ρ (r e) ^ 2 - 1) U :=
    ((hℓ.pow 2).add (hr.pow 2)).sub continuousOn_const
  have hden : ContinuousOn (fun ρ : V → ℝ => 2 * ρ (ℓ e) * ρ (r e)) U :=
    (continuousOn_const.mul hℓ).mul hr
  refine hnum.div hden fun ρ hρ => ?_
  have h1 : 0 < ρ (ℓ e) := hU_pos ρ hρ (ℓ e)
  have h2 : 0 < ρ (r e) := hU_pos ρ hρ (r e)
  positivity

lemma continuousOn_subset_prod
    {V E : Type*} (ℓ r : E → V)
    (U : Set (V → ℝ))
    (hU_pos : ∀ ρ ∈ U, ∀ i, 0 < ρ i)
    (θ : E → ℝ) (S : Finset E) :
    ContinuousOn
      (fun ρ : V → ℝ =>
        ∏ e ∈ S, Complex.exp (Complex.I * (θ e - gammaAngle (ρ (ℓ e)) (ρ (r e))))) U := by
  refine continuousOn_finsetProd S fun e _ => ?_
  have hg : ContinuousOn (fun ρ : V → ℝ => (gammaAngle (ρ (ℓ e)) (ρ (r e)) : ℂ)) U :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_gammaAngle_edge ℓ r U hU_pos e)
  have hcomp : ContinuousOn
      (fun ρ : V → ℝ => Complex.I * ((θ e : ℂ) - (gammaAngle (ρ (ℓ e)) (ρ (r e)) : ℂ))) U :=
    continuousOn_const.mul (continuousOn_const.sub hg)
  exact Complex.continuous_exp.comp_continuousOn hcomp

lemma exists_open_avoiding_pair
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ℓ r : E → V)
    (hLR : ∀ e₁ e₂, ℓ e₁ ≠ r e₂)
    (hSimple : ∀ e₁ e₂, ℓ e₁ = ℓ e₂ → r e₁ = r e₂ → e₁ = e₂)
    (U : Set (V → ℝ))
    (hU_pos : ∀ ρ ∈ U, ∀ i, 0 < ρ i)
    (hU_feas : ∀ ρ ∈ U, ∀ e,
      -1 < cosLaw (ρ (ℓ e)) (ρ (r e)) ∧ cosLaw (ρ (ℓ e)) (ρ (r e)) < 1)
    (θ : E → ℝ)
    {W : Set (V → ℝ)} (hWU : W ⊆ U) (hW_open : IsOpen W) (hW_ne : W.Nonempty)
    {S₁ S₂ : Finset E} (hS : S₁ ≠ S₂) :
    ∃ W' ⊆ W, IsOpen W' ∧ W'.Nonempty ∧
      ∀ ρ ∈ W',
        (∏ e ∈ S₁, Complex.exp (Complex.I * (θ e - gammaAngle (ρ (ℓ e)) (ρ (r e))))) ≠
        (∏ e ∈ S₂, Complex.exp (Complex.I * (θ e - gammaAngle (ρ (ℓ e)) (ρ (r e))))) := by
  let w : E → (V → ℝ) → ℂ := fun e ρ =>
    Complex.exp (Complex.I * (θ e - gammaAngle (ρ (ℓ e)) (ρ (r e))))
  let W' : Set (V → ℝ) := {ρ ∈ W | ∏ e ∈ S₁, w e ρ ≠ ∏ e ∈ S₂, w e ρ}
  refine ⟨W', fun _ h => h.1, ?_, ?_, fun _ h => h.2⟩
  · have hc1 : ContinuousOn (fun ρ => ∏ e ∈ S₁, w e ρ) W :=
      (continuousOn_subset_prod ℓ r U hU_pos θ S₁).mono hWU
    have hc2 : ContinuousOn (fun ρ => ∏ e ∈ S₂, w e ρ) W :=
      (continuousOn_subset_prod ℓ r U hU_pos θ S₂).mono hWU
    have hdiff : ContinuousOn (fun ρ => (∏ e ∈ S₁, w e ρ) - (∏ e ∈ S₂, w e ρ)) W := hc1.sub hc2
    have hset : W' = W ∩ (fun ρ => (∏ e ∈ S₁, w e ρ) - (∏ e ∈ S₂, w e ρ)) ⁻¹' ({0}ᶜ) := by
      ext ρ
      simp [W', sub_ne_zero]
    rw [hset]
    exact hdiff.isOpen_inter_preimage hW_open isOpen_compl_singleton
  · by_contra hW'_empty
    have hall : ∀ ρ ∈ W, ∏ e ∈ S₁, w e ρ = ∏ e ∈ S₂, w e ρ := by
      intro ρ hρ
      by_contra hne
      exact hW'_empty ⟨ρ, hρ, hne⟩
    obtain ⟨ρ₀, hρ₀⟩ := hW_ne
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hW_open ρ₀ hρ₀
    have hex_e₀ : ∃ e₀ : E, ¬ (e₀ ∈ S₁ ↔ e₀ ∈ S₂) := by
      by_contra hall_iff
      push Not at hall_iff
      exact hS (Finset.ext hall_iff)
    obtain ⟨e₀, he₀⟩ := hex_e₀
    let coeff : E → ℝ := fun e => (if e ∈ S₁ then 1 else 0) - (if e ∈ S₂ then 1 else 0)
    have hcoeff_ne : coeff e₀ ≠ 0 := by
      dsimp [coeff]
      by_cases h1 : e₀ ∈ S₁ <;> by_cases h2 : e₀ ∈ S₂ <;> simp_all
    let α : E → (V → ℝ) → ℝ := fun e ρ => θ e - gammaAngle (ρ (ℓ e)) (ρ (r e))
    let Φ : (V → ℝ) → ℝ := fun ρ => ∑ e : E, coeff e * α e ρ
    have hΦ_int : ∀ ρ ∈ W, ∃ k : ℤ, Φ ρ / (2 * Real.pi) = (k : ℝ) := by
      intro ρ hρ
      have hΦ_eq : Φ ρ = (∑ e ∈ S₁, α e ρ) - (∑ e ∈ S₂, α e ρ) := by
        dsimp [Φ, coeff]
        simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_mem, Finset.univ_inter]
      have hexp1 : Complex.exp (Complex.I * (Φ ρ : ℂ)) = 1 := by
        rw [hΦ_eq]
        push_cast
        rw [mul_sub, Complex.exp_sub, Finset.mul_sum, Finset.mul_sum,
          Complex.exp_sum, Complex.exp_sum]
        have hEq : (∏ x ∈ S₁, Complex.exp (Complex.I * (α x ρ : ℂ))) =
            (∏ x ∈ S₂, Complex.exp (Complex.I * (α x ρ : ℂ))) := by
          simpa [w, α] using hall ρ hρ
        rw [hEq, div_self]
        exact Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hΦ_c : (Φ ρ : ℂ) = ((k : ℝ) * (2 * Real.pi) : ℝ) := by
        apply mul_left_cancel₀ hI
        calc
          Complex.I * (Φ ρ : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = Complex.I * ((k : ℝ) * (2 * Real.pi) : ℝ) := by push_cast; ring
      have hΦ_r : Φ ρ = (k : ℝ) * (2 * Real.pi) := Complex.ofReal_inj.mp hΦ_c
      refine ⟨k, ?_⟩
      rw [hΦ_r]
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [hpi]
    let f : ℝ × ℝ → V → ℝ := fun p =>
      Function.update (Function.update ρ₀ (ℓ e₀) p.1) (r e₀) p.2
    have hf_ℓ : ∀ p : ℝ × ℝ, f p (ℓ e₀) = p.1 := by
      intro p
      dsimp [f]
      rw [Function.update_of_ne (hLR e₀ e₀), Function.update_self]
    have hf_r : ∀ p : ℝ × ℝ, f p (r e₀) = p.2 := by
      intro p
      dsimp [f]
      rw [Function.update_self]
    let B : Set (ℝ × ℝ) :=
      Set.Ioo (ρ₀ (ℓ e₀) - δ) (ρ₀ (ℓ e₀) + δ) ×ˢ Set.Ioo (ρ₀ (r e₀) - δ) (ρ₀ (r e₀) + δ)
    have hf_mem_W : ∀ p ∈ B, f p ∈ W := by
      intro p hp
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
      intro v
      dsimp [f]
      by_cases hv1 : v = r e₀
      · subst hv1
        rw [Function.update_self, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      · rw [Function.update_of_ne hv1]
        by_cases hv2 : v = ℓ e₀
        · subst hv2
          rw [Function.update_self, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
        · rw [Function.update_of_ne hv2, dist_self]
          exact hδ_pos
    have hf_cont : Continuous f := by
      refine continuous_pi fun v => ?_
      by_cases hv1 : v = r e₀
      · subst hv1
        simpa [f] using continuous_snd
      · by_cases hv2 : v = ℓ e₀
        · subst hv2
          have hfun : (fun p : ℝ × ℝ => f p (ℓ e₀)) = Prod.fst := funext hf_ℓ
          rw [hfun]
          exact continuous_fst
        · have hfun : (fun p : ℝ × ℝ => f p v) = fun _ => ρ₀ v := by
            ext p
            dsimp [f]
            rw [Function.update_of_ne hv1, Function.update_of_ne hv2]
          rw [hfun]
          exact continuous_const
    let g : ℝ × ℝ → ℝ := fun p => Φ (f p) / (2 * Real.pi)
    have hΦ_cont : ContinuousOn Φ U := by
      refine continuousOn_finsetSum Finset.univ fun e _ => ?_
      refine continuousOn_const.mul (continuousOn_const.sub ?_)
      exact continuousOn_gammaAngle_edge ℓ r U hU_pos e
    have hg_cont : ContinuousOn g B := by
      have hcomp : ContinuousOn (Φ ∘ f) B :=
        hΦ_cont.comp hf_cont.continuousOn fun p hp => hWU (hf_mem_W p hp)
      exact hcomp.div_const (2 * Real.pi)
    have hg_preconn : IsPreconnected (g '' B) :=
      (isPreconnected_Ioo.prod isPreconnected_Ioo).image g hg_cont
    have hg_const : ∀ p₁ ∈ B, ∀ p₂ ∈ B, g p₁ = g p₂ := by
      intro p₁ hp₁ p₂ hp₂
      by_contra hne
      obtain ⟨k₁, hk₁⟩ := hΦ_int (f p₁) (hf_mem_W p₁ hp₁)
      obtain ⟨k₂, hk₂⟩ := hΦ_int (f p₂) (hf_mem_W p₂ hp₂)
      have hk_ne : k₁ ≠ k₂ := by
        intro hEq
        apply hne
        dsimp [g]
        rw [hk₁, hk₂, hEq]
      have hmid_in : ∀ {a b : ℤ}, a < b → (a : ℝ) ∈ g '' B → (b : ℝ) ∈ g '' B → False := by
        intro a b hab ha hb
        have hle1 : (a : ℝ) ≤ (a : ℝ) + 1 / 2 := by linarith
        have hle2 : (a : ℝ) + 1 / 2 ≤ (b : ℝ) := by
          have hab1 : (a + 1 : ℤ) ≤ b := Int.add_one_le_iff.mpr hab
          have hab1' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab1
          linarith
        have hmem : (a : ℝ) + 1 / 2 ∈ g '' B :=
          hg_preconn.ordConnected.out ha hb ⟨hle1, hle2⟩
        obtain ⟨q, hqB, hqg⟩ := hmem
        obtain ⟨k₃, hk₃⟩ := hΦ_int (f q) (hf_mem_W q hqB)
        have hEq : (k₃ : ℝ) = (a : ℝ) + 1 / 2 := by
          dsimp [g] at hqg
          linarith [hk₃, hqg]
        have hEq2 : (2 * k₃ : ℤ) = 2 * a + 1 := by
          have h2 : ((2 * k₃ : ℤ) : ℝ) = ((2 * a + 1 : ℤ) : ℝ) := by
            push_cast
            linarith
          exact_mod_cast h2
        omega
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · exact hmid_in hlt ⟨p₁, hp₁, hk₁⟩ ⟨p₂, hp₂, hk₂⟩
      · exact hmid_in hgt ⟨p₂, hp₂, hk₂⟩ ⟨p₁, hp₁, hk₁⟩
    let r₁ : ℝ := ρ₀ (ℓ e₀) - δ / 2
    let r₂ : ℝ := ρ₀ (ℓ e₀) + δ / 2
    let s₁ : ℝ := ρ₀ (r e₀) - δ / 2
    let s₂ : ℝ := ρ₀ (r e₀) + δ / 2
    have hr_lt : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
    have hs_lt : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
    have hrect_sub : ∀ x ∈ Set.Icc r₁ r₂, ∀ y ∈ Set.Icc s₁ s₂, (x, y) ∈ B := by
      intro x hx y hy
      exact ⟨⟨by dsimp [r₁] at hx; linarith [hx.1], by dsimp [r₂] at hx; linarith [hx.2]⟩,
             ⟨by dsimp [s₁] at hy; linarith [hy.1], by dsimp [s₂] at hy; linarith [hy.2]⟩⟩
    have hr₁_pos : 0 < r₁ := by
      have hmem := hWU (hf_mem_W (r₁, s₁) (hrect_sub r₁ (Set.left_mem_Icc.mpr (le_of_lt hr_lt))
        s₁ (Set.left_mem_Icc.mpr (le_of_lt hs_lt))))
      simpa [hf_ℓ] using hU_pos (f (r₁, s₁)) hmem (ℓ e₀)
    have hs₁_pos : 0 < s₁ := by
      have hmem := hWU (hf_mem_W (r₁, s₁) (hrect_sub r₁ (Set.left_mem_Icc.mpr (le_of_lt hr_lt))
        s₁ (Set.left_mem_Icc.mpr (le_of_lt hs_lt))))
      simpa [hf_r] using hU_pos (f (r₁, s₁)) hmem (r e₀)
    have hfeas_rect : ∀ x ∈ Set.Icc r₁ r₂, ∀ y ∈ Set.Icc s₁ s₂,
        -1 < cosLaw x y ∧ cosLaw x y < 1 := by
      intro x hx y hy
      have hmem := hWU (hf_mem_W (x, y) (hrect_sub x hx y hy))
      simpa [hf_ℓ, hf_r] using hU_feas (f (x, y)) hmem e₀
    have hΦ_const : ∀ p₁ ∈ B, ∀ p₂ ∈ B, Φ (f p₁) = Φ (f p₂) := by
      intro p₁ hp₁ p₂ hp₂
      have h := hg_const p₁ hp₁ p₂ hp₂
      dsimp [g] at h
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact (div_left_inj' hpi).mp h
    have hp11 : (r₁, s₁) ∈ B := hrect_sub r₁ (Set.left_mem_Icc.mpr (le_of_lt hr_lt))
      s₁ (Set.left_mem_Icc.mpr (le_of_lt hs_lt))
    have hp12 : (r₁, s₂) ∈ B := hrect_sub r₁ (Set.left_mem_Icc.mpr (le_of_lt hr_lt))
      s₂ (Set.right_mem_Icc.mpr (le_of_lt hs_lt))
    have hp21 : (r₂, s₁) ∈ B := hrect_sub r₂ (Set.right_mem_Icc.mpr (le_of_lt hr_lt))
      s₁ (Set.left_mem_Icc.mpr (le_of_lt hs_lt))
    have hp22 : (r₂, s₂) ∈ B := hrect_sub r₂ (Set.right_mem_Icc.mpr (le_of_lt hr_lt))
      s₂ (Set.right_mem_Icc.mpr (le_of_lt hs_lt))
    have hsum_zero :
        Φ (f (r₂, s₂)) - Φ (f (r₁, s₂)) - Φ (f (r₂, s₁)) + Φ (f (r₁, s₁)) = 0 := by
      rw [hΦ_const (r₂, s₂) hp22 (r₁, s₁) hp11, hΦ_const (r₁, s₂) hp12 (r₁, s₁) hp11,
        hΦ_const (r₂, s₁) hp21 (r₁, s₁) hp11]
      ring
    have hsum_expand :
        Φ (f (r₂, s₂)) - Φ (f (r₁, s₂)) - Φ (f (r₂, s₁)) + Φ (f (r₁, s₁)) =
        ∑ e : E, coeff e *
          (α e (f (r₂, s₂)) - α e (f (r₁, s₂)) - α e (f (r₂, s₁)) + α e (f (r₁, s₁))) := by
      dsimp [Φ]
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    have hsum_single :
        ∑ e : E, coeff e *
          (α e (f (r₂, s₂)) - α e (f (r₁, s₂)) - α e (f (r₂, s₁)) + α e (f (r₁, s₁))) =
        coeff e₀ *
          (α e₀ (f (r₂, s₂)) - α e₀ (f (r₁, s₂)) - α e₀ (f (r₂, s₁)) + α e₀ (f (r₁, s₁))) := by
      refine Finset.sum_eq_single e₀ (fun e _ he => ?_) (fun h => absurd (Finset.mem_univ e₀) h)
      have hterm_zero :
          α e (f (r₂, s₂)) - α e (f (r₁, s₂)) - α e (f (r₂, s₁)) + α e (f (r₁, s₁)) = 0 := by
        by_cases hℓ_ne : ℓ e ≠ ℓ e₀
        · have hr_ne : r e ≠ ℓ e₀ := Ne.symm (hLR e₀ e)
          have hfx : ∀ x₁ x₂ y, f (x₁, y) (ℓ e) = f (x₂, y) (ℓ e) ∧
              f (x₁, y) (r e) = f (x₂, y) (r e) := by
            intro x₁ x₂ y
            dsimp [f]
            constructor
            · by_cases h1 : ℓ e = r e₀
              · simp [h1]
              · simp [Function.update_of_ne h1, Function.update_of_ne hℓ_ne]
            · by_cases h2 : r e = r e₀
              · simp [h2]
              · simp [Function.update_of_ne h2, Function.update_of_ne hr_ne]
          have h1 := hfx r₂ r₁ s₂
          have h2 := hfx r₂ r₁ s₁
          dsimp [α]
          rw [h1.1, h1.2, h2.1, h2.2]
          ring
        · push Not at hℓ_ne
          have hr_ne : r e ≠ r e₀ := fun hEq => he (hSimple e e₀ hℓ_ne hEq)
          have hℓ_ne_r : ℓ e ≠ r e₀ := hLR e e₀
          have hfy : ∀ x y₁ y₂, f (x, y₁) (ℓ e) = f (x, y₂) (ℓ e) ∧
              f (x, y₁) (r e) = f (x, y₂) (r e) := by
            intro x y₁ y₂
            dsimp [f]
            exact ⟨by simp [Function.update_of_ne hℓ_ne_r], by simp [Function.update_of_ne hr_ne]⟩
          have h1 := hfy r₂ s₂ s₁
          have h2 := hfy r₁ s₂ s₁
          dsimp [α]
          rw [h1.1, h1.2, h2.1, h2.2]
          ring
      rw [hterm_zero, mul_zero]
    have hrect_zero :
        gammaAngle r₂ s₂ - gammaAngle r₁ s₂ - gammaAngle r₂ s₁ + gammaAngle r₁ s₁ = 0 := by
      have h0 : coeff e₀ *
          (-(gammaAngle r₂ s₂ - gammaAngle r₁ s₂ - gammaAngle r₂ s₁ + gammaAngle r₁ s₁)) = 0 := by
        have hterm_e₀ :
            α e₀ (f (r₂, s₂)) - α e₀ (f (r₁, s₂)) - α e₀ (f (r₂, s₁)) + α e₀ (f (r₁, s₁)) =
            -(gammaAngle r₂ s₂ - gammaAngle r₁ s₂ - gammaAngle r₂ s₁ + gammaAngle r₁ s₁) := by
          dsimp [α]
          rw [hf_ℓ, hf_r, hf_ℓ, hf_r, hf_ℓ, hf_r, hf_ℓ, hf_r]
          ring
        rw [← hterm_e₀, ← hsum_single, ← hsum_expand, hsum_zero]
      rcases mul_eq_zero.mp h0 with hc | hneg
      · exact absurd hc hcoeff_ne
      · linarith
    have hrect_pos := gammaAngle_rect_pos hr₁_pos hr_lt hs₁_pos hs_lt hfeas_rect
    linarith

/-- Perturbation theorem: on any nonempty open feasible domain of radii for a simple
bipartite edge set, there exists a parameter choice `ρ ∈ U` for which all subset products
of the unit-modulus edge weights `exp (I * (θ e - gammaAngle (ρ (ℓ e)) (ρ (r e))))`
are pairwise distinct. -/
theorem exists_distinct_subset_products
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ℓ r : E → V)
    (hLR : ∀ e₁ e₂, ℓ e₁ ≠ r e₂)
    (hSimple : ∀ e₁ e₂, ℓ e₁ = ℓ e₂ → r e₁ = r e₂ → e₁ = e₂)
    (U : Set (V → ℝ)) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_pos : ∀ ρ ∈ U, ∀ i, 0 < ρ i)
    (hU_feas : ∀ ρ ∈ U, ∀ e,
      -1 < cosLaw (ρ (ℓ e)) (ρ (r e)) ∧ cosLaw (ρ (ℓ e)) (ρ (r e)) < 1)
    (θ : E → ℝ) :
    ∃ ρ ∈ U, Function.Injective (fun S : Finset E =>
      ∏ e ∈ S, Complex.exp (Complex.I * (θ e - gammaAngle (ρ (ℓ e)) (ρ (r e))))) := by
  have hind : ∀ P : Finset (Finset E × Finset E),
      (∀ p ∈ P, p.1 ≠ p.2) →
      ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧
        ∀ ρ ∈ W, ∀ p ∈ P,
          (∏ e ∈ p.1, Complex.exp (Complex.I * (θ e - gammaAngle (ρ (ℓ e)) (ρ (r e))))) ≠
          (∏ e ∈ p.2, Complex.exp (Complex.I * (θ e - gammaAngle (ρ (ℓ e)) (ρ (r e))))) := by
    intro P
    refine Finset.induction_on P ?_ ?_
    · intro _
      exact ⟨U, Set.Subset.rfl, hU_open, hU_ne, fun _ _ _ hp => absurd hp (Finset.notMem_empty _)⟩
    · intro a P ha ih hne
      obtain ⟨W, hWU, hW_open, hW_ne, hW_avoid⟩ :=
        ih fun p hp => hne p (Finset.mem_insert_of_mem hp)
      obtain ⟨W', hW'W, hW'_open, hW'_ne, hW'_avoid⟩ :=
        exists_open_avoiding_pair ℓ r hLR hSimple U hU_pos hU_feas θ hWU hW_open hW_ne
          (hne a (Finset.mem_insert_self a P))
      refine ⟨W', hW'W.trans hWU, hW'_open, hW'_ne, fun ρ hρ p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hpP
      · exact hW'_avoid ρ hρ
      · exact hW_avoid ρ (hW'W hρ) p hpP
  let P : Finset (Finset E × Finset E) := (Finset.univ : Finset (Finset E)).offDiag
  have hP_ne : ∀ p ∈ P, p.1 ≠ p.2 := fun p hp => (Finset.mem_offDiag.mp hp).2.2
  obtain ⟨W, hWU, _, ⟨ρ, hρW⟩, hW_avoid⟩ := hind P hP_ne
  refine ⟨ρ, hWU hρW, fun S₁ S₂ hEq => ?_⟩
  by_contra hne
  have hmem : (S₁, S₂) ∈ P := Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
  exact hW_avoid ρ hρW (S₁, S₂) hmem hEq

end Erdos96
