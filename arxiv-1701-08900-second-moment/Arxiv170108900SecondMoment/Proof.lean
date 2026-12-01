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

public import Arxiv170108900SecondMoment.Defs
public import Mathlib

/-!
# Disproof of Pittel's Second-Moment Conjecture for Nearly Balanced Markets

Complete disproof of `Arxiv.«1701.08900».second_moment_one_extra_worker` and
`Arxiv.«1701.08900».second_moment`, following Tohid Atashbar (2026).
-/

section Helpers


open Filter MeasureTheory Finset
open scoped Topology BigOperators Nat

private lemma beta_integral_Icc (a b : ℕ) (t : ℝ) :
    ∫ x in (0 : ℝ)..t, x ^ a * (t - x) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) * t ^ (a + b + 1) := by
  induction a generalizing b with
  | zero =>
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x ↦ -((t - x) ^ (b + 1) / (b + 1 : ℝ))) ((t - x) ^ b) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ ↦ t - x) (0 - 1) x :=
        (hasDerivAt_const x t).sub (hasDerivAt_id x)
      have h2 := ((h1.pow (b + 1)).div_const (b + 1 : ℝ)).neg
      refine h2.congr_deriv ?_
      have hne : (b + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
      ring
    have hint : IntervalIntegrable (fun x : ℝ ↦ (t - x) ^ b) volume 0 t :=
      ((continuous_const.sub continuous_id).pow b).intervalIntegrable _ _
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [pow_zero, one_mul, zero_add] at hval ⊢
    rw [hval]
    have hfact : ((b + 1).factorial : ℝ) = (b + 1 : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hne : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hne1 : (b + 1 : ℝ) ≠ 0 := by positivity
    rw [hfact]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero b), sub_zero, Nat.factorial_zero,
      Nat.cast_one, one_mul]
    field_simp [hne, hne1]
    ring
  | succ a ih =>
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ x ^ (a + 1)) ((a + 1 : ℝ) * x ^ a) x := by
      intro x _
      simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (a + 1) x
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ -((t - x) ^ (b + 1) / (b + 1 : ℝ))) ((t - x) ^ b) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ ↦ t - x) (0 - 1) x :=
        (hasDerivAt_const x t).sub (hasDerivAt_id x)
      have h2 := ((h1.pow (b + 1)).div_const (b + 1 : ℝ)).neg
      refine h2.congr_deriv ?_
      have hne : (b + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
      ring
    have hiu : IntervalIntegrable (fun x : ℝ ↦ (a + 1 : ℝ) * x ^ a) volume 0 t :=
      (continuous_const.mul (continuous_id.pow a)).intervalIntegrable _ _
    have hiv : IntervalIntegrable (fun x : ℝ ↦ (t - x) ^ b) volume 0 t :=
      ((continuous_const.sub continuous_id).pow b).intervalIntegrable _ _
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hiu hiv
    have hsimp :
        ∫ x in (0 : ℝ)..t, ((a + 1 : ℝ) * x ^ a) * -((t - x) ^ (b + 1) / (b + 1 : ℝ)) =
          -((a + 1 : ℝ) / (b + 1 : ℝ)) * ∫ x in (0 : ℝ)..t, x ^ a * (t - x) ^ (b + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext x; ring
    rw [hparts, hsimp, ih (b + 1)]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero _), zero_div, neg_zero, mul_zero,
      zero_mul, sub_zero]
    have ha1 : ((a + 1).factorial : ℝ) = (a + 1 : ℝ) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hb1 : ((b + 1).factorial : ℝ) = (b + 1 : ℝ) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hab : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hab, ha1, hb1]
    have hne : (b + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    ring

private lemma beta_integral_unit (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  simpa using beta_integral_Icc a b 1

private lemma integral_one_sub_pow (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ k = 1 / (k + 1 : ℝ) := by
  have h := beta_integral_unit 0 k
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add] at h
  rw [h, Nat.factorial_succ]
  push_cast
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hne]

private lemma integral_mul_one_sub_pow (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x * (1 - x) ^ k = 1 / ((k + 1 : ℝ) * (k + 2 : ℝ)) := by
  have h := beta_integral_unit 1 k
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h
  rw [h]
  have h1 : 1 + k + 1 = k + 2 := by omega
  rw [h1, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hne]
  ring

private lemma hasDerivAt_exp_neg_mul (s t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-s * t)) (-s * Real.exp (-s * t)) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -s * t) (-s) t := by
    simpa using (hasDerivAt_id t).const_mul (-s)
  convert h1.exp using 1
  ring

private lemma integral_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    ∫ t in (0 : ℝ)..1, Real.exp (-s * t) = (1 - Real.exp (-s)) / s := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -(Real.exp (-s * t) / s)) (Real.exp (-s * t)) t := by
    intro t _
    have h2 := ((hasDerivAt_exp_neg_mul s t).div_const s).neg
    refine h2.congr_deriv ?_
    field_simp [hs.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-s * t)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, Real.exp_zero]
  ring

private lemma integral_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    ∫ t in (0 : ℝ)..1, t * Real.exp (-s * t) = (1 - (1 + s) * Real.exp (-s)) / s ^ 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -((t / s + 1 / s ^ 2) * Real.exp (-s * t)))
        (t * Real.exp (-s * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ t / s + 1 / s ^ 2) (1 / s) t := by
      simpa using ((hasDerivAt_id t).div_const s).add_const (1 / s ^ 2)
    have h2 := (h1.mul (hasDerivAt_exp_neg_mul s t)).neg
    refine h2.congr_deriv ?_
    field_simp [hs.ne']
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * Real.exp (-s * t)) volume 0 1 :=
    (continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, Real.exp_zero, zero_div, zero_add]
  field_simp [hs.ne']
  ring

private lemma integral_sq_mul_exp_neg_mul_le {s : ℝ} (hs : 0 < s) :
    ∫ t in (0 : ℝ)..1, t ^ 2 * Real.exp (-s * t) ≤ 2 / s ^ 3 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -((t ^ 2 / s + 2 * t / s ^ 2 + 2 / s ^ 3) * Real.exp (-s * t)))
        (t ^ 2 * Real.exp (-s * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / s + 2 * t / s ^ 2 + 2 / s ^ 3)
        (2 * t / s + 2 / s ^ 2) t := by
      have ha : HasDerivAt (fun t : ℝ ↦ t ^ 2 / s) (2 * t / s) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).div_const s
      have hb : HasDerivAt (fun t : ℝ ↦ 2 * t / s ^ 2) (2 / s ^ 2) t := by
        simpa using ((hasDerivAt_id t).const_mul 2).div_const (s ^ 2)
      exact (ha.add hb).add_const (2 / s ^ 3)
    have h2 := (h1.mul (hasDerivAt_exp_neg_mul s t)).neg
    refine h2.congr_deriv ?_
    field_simp [hs.ne']
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-s * t)) volume 0 1 :=
    ((continuous_id.pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero,
    zero_add, Real.exp_zero]
  have hpos : 0 ≤ (1 / s + 2 / s ^ 2 + 2 / s ^ 3) * Real.exp (-s) := by positivity
  linarith

private lemma integral_cube_mul_exp_neg_mul_le {s : ℝ} (hs : 0 < s) :
    ∫ t in (0 : ℝ)..1, t ^ 3 * Real.exp (-s * t) ≤ 6 / s ^ 4 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun t : ℝ ↦
          -((t ^ 3 / s + 3 * t ^ 2 / s ^ 2 + 6 * t / s ^ 3 + 6 / s ^ 4) * Real.exp (-s * t)))
        (t ^ 3 * Real.exp (-s * t)) t := by
    intro t _
    have h1 : HasDerivAt
        (fun t : ℝ ↦ t ^ 3 / s + 3 * t ^ 2 / s ^ 2 + 6 * t / s ^ 3 + 6 / s ^ 4)
        (3 * t ^ 2 / s + 6 * t / s ^ 2 + 6 / s ^ 3) t := by
      have ha : HasDerivAt (fun t : ℝ ↦ t ^ 3 / s) (3 * t ^ 2 / s) t := by
        simpa using (hasDerivAt_pow 3 t).div_const s
      have hb : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 / s ^ 2) (6 * t / s ^ 2) t := by
        refine (((hasDerivAt_pow 2 t).const_mul 3).div_const (s ^ 2)).congr_deriv ?_
        push_cast; ring
      have hc : HasDerivAt (fun t : ℝ ↦ 6 * t / s ^ 3) (6 / s ^ 3) t := by
        simpa using ((hasDerivAt_id t).const_mul 6).div_const (s ^ 3)
      exact ((ha.add hb).add hc).add_const (6 / s ^ 4)
    have h2 := (h1.mul (hasDerivAt_exp_neg_mul s t)).neg
    refine h2.congr_deriv ?_
    field_simp [hs.ne']
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ 3 * Real.exp (-s * t)) volume 0 1 :=
    ((continuous_id.pow 3).mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [one_pow, mul_one, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
    zero_div, mul_zero, zero_add, Real.exp_zero]
  have hpos : 0 ≤ (1 / s + 3 / s ^ 2 + 6 / s ^ 3 + 6 / s ^ 4) * Real.exp (-s) := by positivity
  linarith

private lemma exp_neg_sub_sq_le_one_sub {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    Real.exp (-w - w ^ 2) ≤ 1 - w := by
  let g : ℝ → ℝ := fun x ↦ (1 - x) * Real.exp (x + x ^ 2)
  have hderiv : ∀ x, HasDerivAt g (x * (1 - 2 * x) * Real.exp (x + x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun x : ℝ ↦ x + x ^ 2) (1 + 2 * x) x := by
      refine ((hasDerivAt_id x).add (hasDerivAt_pow 2 x)).congr_deriv ?_
      push_cast; ring
    refine (h1.mul h2.exp).congr_deriv ?_
    ring
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact ((continuous_const.sub continuous_id).mul
        (Real.continuous_exp.comp (continuous_id.add (continuous_id.pow 2)))).continuousOn
    · intro x _; exact (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      have h1 : 0 ≤ x := hx.1.le
      have h2 : 0 ≤ 1 - 2 * x := by linarith [hx.2]
      positivity
  have hg : g 0 ≤ g w := hmono ⟨le_rfl, by norm_num⟩ ⟨hw0, hw1⟩ hw0
  simp only [g, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.exp_zero, mul_one] at hg
  have hpos : 0 < Real.exp (w + w ^ 2) := Real.exp_pos _
  have hmul : Real.exp (-w - w ^ 2) * Real.exp (w + w ^ 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  nlinarith

private lemma one_sub_le_exp_neg (w : ℝ) : 1 - w ≤ Real.exp (-w) := by
  linarith [Real.add_one_le_exp (-w)]

private lemma one_sub_mul_le_pow {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast
      have : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
      nlinarith
    exact h3.trans h2

private lemma numDerangements_ge_factorial_div_three :
    ∀ a : ℕ, 2 ≤ a → (a.factorial : ℝ) / 3 ≤ (numDerangements a : ℝ) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    match a with
    | 0 | 1 => omega
    | 2 => simp [numDerangements]; norm_num
    | 3 => simp [numDerangements]; norm_num
    | k + 4 =>
      have hk2 : 2 ≤ k + 2 := by omega
      have hk3 : 2 ≤ k + 3 := by omega
      have h1 := ih (k + 2) (by omega) hk2
      have h2 := ih (k + 3) (by omega) hk3
      have hrec : (numDerangements (k + 4) : ℝ) =
          (k + 3 : ℝ) * ((numDerangements (k + 2) : ℝ) + (numDerangements (k + 3) : ℝ)) := by
        have := numDerangements_add_two (k + 2)
        have heq : numDerangements (k + 4) =
            (k + 3) * (numDerangements (k + 2) + numDerangements (k + 3)) := by
          simpa [Nat.add_assoc] using this
        exact_mod_cast heq
      rw [hrec]
      have hfact : ((k + 4).factorial : ℝ) =
          (k + 3 : ℝ) * (((k + 2).factorial : ℝ) + ((k + 3).factorial : ℝ)) := by
        have h3 : ((k + 3).factorial : ℝ) = (k + 3 : ℝ) * ((k + 2).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have h4 : ((k + 4).factorial : ℝ) = (k + 4 : ℝ) * ((k + 3).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [h4, h3]; ring
      rw [hfact]
      have hpos : (0 : ℝ) ≤ (k + 3 : ℝ) := by positivity
      nlinarith

/- ### Module 2: Inductive Orthant-Integral Identity -/

private def posOrthant (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Ioi (0 : ℝ))

private lemma measurableSet_posOrthant (n : ℕ) : MeasurableSet (posOrthant n) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioi)

private lemma lintegral_Ioo_beta (a b : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ t in Set.Ioo (0 : ℝ) s, ENNReal.ofReal (t ^ a * (s - t) ^ b) =
      ENNReal.ofReal ((a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ)) *
        ENNReal.ofReal (s ^ (a + b + 1)) := by
  have hcont : Continuous (fun t : ℝ ↦ t ^ a * (s - t) ^ b) :=
    (continuous_id.pow a).mul ((continuous_const.sub continuous_id).pow b)
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ a * (s - t) ^ b) (Set.Ioc 0 s) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 s)] (fun t : ℝ ↦ t ^ a * (s - t) ^ b) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 : 0 ≤ t := ht.1.le
    have h2 : 0 ≤ s - t := sub_nonneg.mpr ht.2
    positivity
  have h1 : ∫⁻ t in Set.Ioo (0 : ℝ) s, ENNReal.ofReal (t ^ a * (s - t) ^ b) =
      ∫⁻ t in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (t ^ a * (s - t) ^ b) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hs.le, beta_integral_Icc a b s, ENNReal.ofReal_mul]
  positivity

private lemma lintegral_conv_step (a b : ℕ) {f : ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ a) *
        (∫⁻ s' in Set.Ioi (0 : ℝ), f (t + s') * ENNReal.ofReal (s' ^ b)) =
      ENNReal.ofReal ((a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ)) *
        ∫⁻ s in Set.Ioi (0 : ℝ), f s * ENNReal.ofReal (s ^ (a + b + 1)) := by
  let g : ℝ → ℝ → ENNReal := fun t s ↦
    if 0 < t ∧ t < s then f s * ENNReal.ofReal (t ^ a * (s - t) ^ b) else 0
  have hg_meas : Measurable (Function.uncurry g) := by
    have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    have hval : Measurable (fun p : ℝ × ℝ ↦
        f p.2 * ENNReal.ofReal (p.1 ^ a * (p.2 - p.1) ^ b)) :=
      (hf.comp measurable_snd).mul
        (ENNReal.measurable_ofReal.comp
          ((measurable_fst.pow_const a).mul ((measurable_snd.sub measurable_fst).pow_const b)))
    exact Measurable.ite hset hval measurable_const
  have hlhs :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ a) *
          (∫⁻ s' in Set.Ioi (0 : ℝ), f (t + s') * ENNReal.ofReal (s' ^ b)) =
        ∫⁻ t, ∫⁻ s, g t s := by
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht : 0 < t
    · simp only [Set.indicator_of_mem (show t ∈ Set.Ioi 0 from ht)]
      have hshift :
          ∫⁻ s' in Set.Ioi (0 : ℝ), f (t + s') * ENNReal.ofReal (s' ^ b) =
            ∫⁻ s, (if t < s then f s * ENNReal.ofReal ((s - t) ^ b) else 0) := by
        rw [← lintegral_add_left_eq_self
          (fun s ↦ if t < s then f s * ENNReal.ofReal ((s - t) ^ b) else 0) t,
          ← lintegral_indicator measurableSet_Ioi]
        congr 1; ext s'
        by_cases hs' : 0 < s'
        · have hts : t < t + s' := by linarith
          simp [Set.indicator_of_mem (show s' ∈ Set.Ioi 0 from hs'), hts]
        · have hts : ¬ t < t + s' := by linarith
          simp [Set.indicator_of_notMem (show s' ∉ Set.Ioi 0 from hs'), hts]
      rw [hshift, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; ext s
      by_cases hts : t < s
      · simp only [g, ht, hts, and_self, ↓reduceIte]
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (t ^ a)), mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg ht.le a)]
      · simp [g, ht, hts]
    · simp only [Set.indicator_of_notMem (show t ∉ Set.Ioi 0 from ht)]
      symm
      convert lintegral_zero with s
      simp [g, ht]
  rw [hlhs, lintegral_lintegral_swap hg_meas.aemeasurable]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi]
  congr 1; ext s
  by_cases hs : 0 < s
  · simp only [Set.indicator_of_mem (show s ∈ Set.Ioi 0 from hs)]
    have hinner : ∫⁻ t, g t s =
        f s * ∫⁻ t in Set.Ioo (0 : ℝ) s, ENNReal.ofReal (t ^ a * (s - t) ^ b) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      have hmeas_ind : Measurable (Set.indicator (Set.Ioo (0 : ℝ) s)
          (fun t : ℝ ↦ ENNReal.ofReal (t ^ a * (s - t) ^ b))) :=
        (ENNReal.measurable_ofReal.comp
          ((measurable_id.pow_const a).mul ((measurable_const.sub measurable_id).pow_const b)))
          |>.indicator measurableSet_Ioo
      rw [← lintegral_const_mul _ hmeas_ind]
      congr 1; ext t
      by_cases hmem : t ∈ Set.Ioo (0 : ℝ) s
      · simp [g, hmem, hmem.1, hmem.2]
      · have hnot : ¬ (0 < t ∧ t < s) := hmem
        simp [g, hmem, hnot]
    rw [hinner, lintegral_Ioo_beta a b hs]
    ring
  · simp only [Set.indicator_of_notMem (show s ∉ Set.Ioi 0 from hs)]
    convert lintegral_zero with t
    have hnot : ¬ (0 < t ∧ t < s) := fun ⟨h1, h2⟩ ↦ hs (h1.trans h2)
    simp [g, hnot]

private lemma lintegral_posOrthant_sum_mul_pow :
    ∀ {n : ℕ} (_ : 1 ≤ n) (a : Fin n → ℕ) {f : ℝ → ENNReal} (_ : Measurable f),
      ∫⁻ x in posOrthant n, f (∑ i, x i) * ∏ i, ENNReal.ofReal (x i ^ a i) =
        ENNReal.ofReal
          ((∏ i, (a i).factorial : ℝ) / ((∑ i, (a i + 1) - 1).factorial : ℝ)) *
        ∫⁻ s in Set.Ioi (0 : ℝ), f s * ENNReal.ofReal (s ^ (∑ i, (a i + 1) - 1)) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ a f _
      have hmp := volume_preserving_funUnique (Fin 1) ℝ
      let e := MeasurableEquiv.funUnique (Fin 1) ℝ
      have hsub :
          ∫⁻ x in posOrthant 1, f (∑ i, x i) * ∏ i, ENNReal.ofReal (x i ^ a i) =
            ∫⁻ s in Set.Ioi (0 : ℝ), f s * ENNReal.ofReal (s ^ a 0) := by
        rw [← lintegral_indicator (measurableSet_posOrthant 1),
          ← lintegral_indicator measurableSet_Ioi]
        have hcomp := hmp.lintegral_comp_emb e.measurableEmbedding
          (Set.indicator (Set.Ioi (0 : ℝ)) (fun s ↦ f s * ENNReal.ofReal (s ^ a 0)))
        rw [← hcomp]
        congr 1; ext x
        have hmem : x ∈ posOrthant 1 ↔ e x ∈ Set.Ioi (0 : ℝ) := by
          simp [posOrthant, e, Fin.forall_fin_one]
        by_cases hx : x ∈ posOrthant 1
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
          simp [e]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]
      rw [hsub]
      have hsum : ∑ i : Fin 1, (a i + 1) - 1 = a 0 := by simp
      have hprod : (∏ i : Fin 1, ((a i).factorial : ℝ)) = ((a 0).factorial : ℝ) := by simp
      have hne : ((a 0).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hsum, hprod, div_self hne, ENNReal.ofReal_one, one_mul]
    | succ k =>
      intro _ a f hf
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      let a' : Fin (k + 1) → ℕ := fun i ↦ a i.succ
      let B : ℕ := ∑ i : Fin (k + 1), (a' i + 1) - 1
      have hBpos : 1 ≤ ∑ i : Fin (k + 1), (a' i + 1) := by
        calc 1 ≤ a' 0 + 1 := by omega
          _ ≤ ∑ i : Fin (k + 1), (a' i + 1) :=
            Finset.single_le_sum (f := fun i : Fin (k + 1) ↦ a' i + 1)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (k + 1)))
      have hsum_eq : ∑ i : Fin (k + 2), (a i + 1) - 1 = a 0 + B + 1 := by
        rw [Fin.sum_univ_succ]
        change a 0 + 1 + ∑ i : Fin (k + 1), (a' i + 1) - 1 =
          a 0 + (∑ i : Fin (k + 1), (a' i + 1) - 1) + 1
        omega
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) 0
      have hmp : MeasurePreserving e volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) 0
      let F : ℝ × (Fin (k + 1) → ℝ) → ENNReal := fun p ↦
        Set.indicator (Set.Ioi (0 : ℝ)) (fun t ↦ ENNReal.ofReal (t ^ a 0)) p.1 *
        Set.indicator (posOrthant (k + 1))
          (fun y ↦ f (p.1 + ∑ i, y i) * ∏ i, ENNReal.ofReal (y i ^ a' i)) p.2
      have hF_meas : Measurable F := by
        have h1 : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) ↦
            Set.indicator (Set.Ioi (0 : ℝ)) (fun t ↦ ENNReal.ofReal (t ^ a 0)) p.1) :=
          ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const (a 0))).indicator
            measurableSet_Ioi).comp measurable_fst
        have hsum_m : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) ↦ p.1 + ∑ i, p.2 i) :=
          measurable_fst.add (Finset.measurable_sum _ fun i _ ↦
            (measurable_pi_apply i).comp measurable_snd)
        have hprod_m : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) ↦
            ∏ i : Fin (k + 1), ENNReal.ofReal (p.2 i ^ a' i)) :=
          Finset.measurable_prod _ fun i _ ↦ ENNReal.measurable_ofReal.comp
            (((measurable_pi_apply i).comp measurable_snd).pow_const (a' i))
        have hset2 : MeasurableSet {p : ℝ × (Fin (k + 1) → ℝ) | p.2 ∈ posOrthant (k + 1)} :=
          (measurableSet_posOrthant (k + 1)).preimage measurable_snd
        have h2 : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) ↦
            Set.indicator (posOrthant (k + 1))
              (fun y ↦ f (p.1 + ∑ i, y i) * ∏ i, ENNReal.ofReal (y i ^ a' i)) p.2) := by
          have : (fun p : ℝ × (Fin (k + 1) → ℝ) ↦
              Set.indicator (posOrthant (k + 1))
                (fun y ↦ f (p.1 + ∑ i, y i) * ∏ i, ENNReal.ofReal (y i ^ a' i)) p.2) =
              Set.indicator {p | p.2 ∈ posOrthant (k + 1)}
                (fun p ↦ f (p.1 + ∑ i, p.2 i) * ∏ i, ENNReal.ofReal (p.2 i ^ a' i)) := by
            ext p; by_cases hp : p.2 ∈ posOrthant (k + 1) <;> simp [hp]
          rw [this]
          exact ((hf.comp hsum_m).mul hprod_m).indicator hset2
        exact h1.mul h2
      have hsplit :
          ∫⁻ x in posOrthant (k + 2), f (∑ i, x i) * ∏ i, ENNReal.ofReal (x i ^ a i) =
            ∫⁻ p, F p := by
        rw [← lintegral_indicator (measurableSet_posOrthant (k + 2)),
          ← hmp.lintegral_comp_emb e.measurableEmbedding F]
        congr 1; ext x
        have he : e x = (x 0, fun i ↦ x i.succ) := rfl
        have hmem : x ∈ posOrthant (k + 2) ↔ x 0 ∈ Set.Ioi (0 : ℝ) ∧
            (fun i ↦ x i.succ) ∈ posOrthant (k + 1) := by
          simp only [posOrthant, Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_succ]
        rw [he]
        by_cases hx : x ∈ posOrthant (k + 2)
        · obtain ⟨h0, h1⟩ := hmem.mp hx
          rw [Set.indicator_of_mem hx]
          dsimp only [F]
          rw [Set.indicator_of_mem h0, Set.indicator_of_mem h1,
            Fin.sum_univ_succ, Fin.prod_univ_succ]
          dsimp only [a']
          ring
        · rw [Set.indicator_of_notMem hx]
          dsimp only [F]
          by_cases h0 : x 0 ∈ Set.Ioi (0 : ℝ)
          · have h1 : (fun i ↦ x i.succ) ∉ posOrthant (k + 1) := fun h ↦ hx (hmem.mpr ⟨h0, h⟩)
            rw [Set.indicator_of_notMem h1, mul_zero]
          · rw [Set.indicator_of_notMem h0, zero_mul]
      rw [hsplit, Measure.volume_eq_prod, lintegral_prod F hF_meas.aemeasurable]
      have hstep :
          ∫⁻ t, ∫⁻ y, F (t, y) =
            ENNReal.ofReal ((∏ i, (a' i).factorial : ℝ) / (B.factorial : ℝ)) *
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ a 0) *
              ∫⁻ s' in Set.Ioi (0 : ℝ), f (t + s') * ENNReal.ofReal (s' ^ B) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator measurableSet_Ioi]
        congr 1; ext t
        by_cases ht : t ∈ Set.Ioi (0 : ℝ)
        · simp only [F, Set.indicator_of_mem ht]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_indicator (measurableSet_posOrthant (k + 1))]
          have hft : Measurable (fun s' : ℝ ↦ f (t + s')) :=
            hf.comp (measurable_const.add measurable_id)
          rw [ih hk1 a' hft]
          ring
        · simp only [F, Set.indicator_of_notMem ht, zero_mul, lintegral_zero]
      rw [hstep, lintegral_conv_step (a 0) B hf, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      rw [hsum_eq]
      congr 2
      have hprod : (∏ i : Fin (k + 2), ((a i).factorial : ℝ)) =
          ((a 0).factorial : ℝ) * ∏ i : Fin (k + 1), ((a' i).factorial : ℝ) :=
        Fin.prod_univ_succ (fun i : Fin (k + 2) ↦ ((a i).factorial : ℝ))
      rw [hprod]
      have hBne : (B.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)
      field_simp [hBne]

/- ### Module 3a: Permutation Counting and Worker Expectation Identities -/

private lemma card_perm_lt_finset {m : ℕ} (u : Fin m) (B : Finset (Fin m)) (hu : u ∉ B) :
    (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
      (fun π ↦ ∀ b ∈ B, π u < π b)).card : ℝ) / (m.factorial : ℝ) =
      1 / (B.card + 1 : ℝ) := by
  classical
  let S : Finset (Fin m) := insert u B
  let F : Fin m → Finset (Equiv.Perm (Fin m)) := fun x ↦
    Finset.univ.filter (fun π ↦ ∀ y ∈ S, y ≠ x → π x < π y)
  have hFu : F u = Finset.univ.filter (fun π ↦ ∀ b ∈ B, π u < π b) := by
    ext π
    simp only [F, S, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h b hb
      exact h b (Or.inr hb) (fun heq ↦ hu (heq ▸ hb))
    · rintro h y (rfl | hb) hne
      · exact (hne rfl).elim
      · exact h y hb
  have hdisj : (S : Set (Fin m)).PairwiseDisjoint F := by
    intro x hx y hy hxy
    show Disjoint (F x) (F y)
    rw [Finset.disjoint_left]
    intro π hπx hπy
    simp only [F, mem_filter, mem_univ, true_and] at hπx hπy
    exact lt_asymm (hπx y hy hxy.symm) (hπy x hx hxy)
  have hcov : S.biUnion F = Finset.univ := by
    ext π
    simp only [mem_biUnion, mem_univ, iff_true]
    have hne : S.Nonempty := ⟨u, mem_insert_self u B⟩
    obtain ⟨x, hxS, hmin⟩ := S.exists_min_image π hne
    refine ⟨x, hxS, ?_⟩
    simp only [F, mem_filter, mem_univ, true_and]
    intro y hyS hyx
    exact lt_of_le_of_ne (hmin y hyS) (fun heq ↦ hyx (π.injective heq).symm)
  have hcard_eq : ∀ x ∈ S, (F x).card = (F u).card := by
    intro x hx
    let sw := Equiv.swap u x
    refine Finset.card_bij (fun π _ ↦ π * sw) ?_ ?_ ?_
    · intro π hπ
      simp only [F, mem_filter, mem_univ, true_and] at hπ ⊢
      intro y hyS hyu
      have hswy : sw y ∈ S := by
        by_cases h1 : y = u
        · exact (hyu h1).elim
        · by_cases h2 : y = x
          · subst h2; simp [sw, S]
          · simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2, hyS]
      have hswne : sw y ≠ x := by
        intro heq
        have : y = u := by
          have := congrArg sw heq
          simpa [sw] using this
        exact hyu this
      simpa [sw, Equiv.Perm.mul_apply] using hπ (sw y) hswy hswne
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro π hπ
      refine ⟨π * sw, ?_, by simp [sw, mul_assoc]⟩
      simp only [F, mem_filter, mem_univ, true_and] at hπ ⊢
      intro y hyS hyx
      have hswy : sw y ∈ S := by
        by_cases h1 : y = u
        · subst h1; simpa [sw] using hx
        · by_cases h2 : y = x
          · exact (hyx h2).elim
          · simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2, hyS]
      have hswne : sw y ≠ u := by
        intro heq
        have : y = x := by
          have := congrArg sw heq
          simpa [sw] using this
        exact hyx this
      simpa [sw, Equiv.Perm.mul_apply] using hπ (sw y) hswy hswne
  have htot : S.card * (F u).card = m.factorial := by
    have h1 := Finset.card_biUnion hdisj
    rw [hcov, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul] at h1
    exact h1.symm
  rw [← hFu]
  have hScard : S.card = B.card + 1 := Finset.card_insert_of_notMem hu
  have htotR : (B.card + 1 : ℝ) * ((F u).card : ℝ) = (m.factorial : ℝ) := by
    have : (B.card + 1) * (F u).card = m.factorial := hScard ▸ htot
    exact_mod_cast this
  have hmne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hbne : (B.card + 1 : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hmne hbne, one_mul, mul_comm, htotR]

private lemma card_perm_lt_lt_finset {m : ℕ} {u v : Fin m} (huv : u ≠ v)
    (B : Finset (Fin m)) (hu : u ∉ B) (hv : v ∉ B) :
    (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
      (fun π ↦ π u < π v ∧ ∀ b ∈ B, π v < π b)).card : ℝ) / (m.factorial : ℝ) =
      1 / ((B.card + 1 : ℝ) * (B.card + 2 : ℝ)) := by
  classical
  let S : Finset (Fin m) := insert u (insert v B)
  have huS : u ∈ S := mem_insert_self u _
  have hvS : v ∈ S := mem_insert_of_mem (mem_insert_self v B)
  have hScard : S.card = B.card + 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hv]
    simp [huv, hu]
  let G : Fin m × Fin m → Finset (Equiv.Perm (Fin m)) := fun p ↦
    Finset.univ.filter (fun π ↦ π p.1 < π p.2 ∧ ∀ z ∈ S, z ≠ p.1 → z ≠ p.2 → π p.2 < π z)
  have hGuv : G (u, v) =
      Finset.univ.filter (fun π ↦ π u < π v ∧ ∀ b ∈ B, π v < π b) := by
    ext π
    simp only [G, S, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun b hb ↦ h2 b (Or.inr (Or.inr hb))
        (fun heq ↦ hu (heq ▸ hb)) (fun heq ↦ hv (heq ▸ hb))⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro z (rfl | rfl | hb) hz1 hz2
      · exact (hz1 rfl).elim
      · exact (hz2 rfl).elim
      · exact h2 z hb
  have hdisj : (S.offDiag : Set (Fin m × Fin m)).PairwiseDisjoint G := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_offDiag] at hp hq
    show Disjoint (G p) (G q)
    rw [Finset.disjoint_left]
    intro π hπp hπq
    simp only [G, mem_filter, mem_univ, true_and] at hπp hπq
    have hmin_p : ∀ z ∈ S, z ≠ p.1 → π p.1 < π z := by
      intro z hz hzp1
      by_cases hzp2 : z = p.2
      · exact hzp2 ▸ hπp.1
      · exact hπp.1.trans (hπp.2 z hz hzp1 hzp2)
    have hmin_q : ∀ z ∈ S, z ≠ q.1 → π q.1 < π z := by
      intro z hz hzq1
      by_cases hzq2 : z = q.2
      · exact hzq2 ▸ hπq.1
      · exact hπq.1.trans (hπq.2 z hz hzq1 hzq2)
    have h1 : p.1 = q.1 := by
      by_contra hne
      exact lt_asymm (hmin_p q.1 hq.1 (Ne.symm hne)) (hmin_q p.1 hp.1 hne)
    have h2 : p.2 = q.2 := by
      by_contra hne
      exact lt_asymm (hπp.2 q.2 hq.2.1 (h1 ▸ hq.2.2.symm) (Ne.symm hne))
        (hπq.2 p.2 hp.2.1 (h1 ▸ hp.2.2.symm) hne)
    exact hpq (Prod.ext h1 h2)
  have hcov : S.offDiag.biUnion G = Finset.univ := by
    ext π
    simp only [mem_biUnion, mem_univ, iff_true]
    obtain ⟨x, hxS, hmin1⟩ := S.exists_min_image π ⟨u, huS⟩
    have hne2 : (S.erase x).Nonempty := by
      by_cases hxu : x = u
      · exact ⟨v, mem_erase.mpr ⟨hxu ▸ huv.symm, hvS⟩⟩
      · exact ⟨u, mem_erase.mpr ⟨Ne.symm hxu, huS⟩⟩
    obtain ⟨y, hyE, hmin2⟩ := (S.erase x).exists_min_image π hne2
    have hyS : y ∈ S := mem_of_mem_erase hyE
    have hxy : x ≠ y := (ne_of_mem_erase hyE).symm
    refine ⟨(x, y), Finset.mem_offDiag.mpr ⟨hxS, hyS, hxy⟩, ?_⟩
    simp only [G, mem_filter, mem_univ, true_and]
    refine ⟨lt_of_le_of_ne (hmin1 y hyS) (fun h ↦ hxy (π.injective h)), ?_⟩
    intro z hzS hzx hzy
    exact lt_of_le_of_ne (hmin2 z (mem_erase.mpr ⟨hzx, hzS⟩))
      (fun h ↦ hzy (π.injective h).symm)
  have hcard_eq : ∀ p ∈ S.offDiag, (G p).card = (G (u, v)).card := by
    rintro ⟨x, y⟩ hp
    rw [Finset.mem_offDiag] at hp
    rcases hp with ⟨hxS, hyS, hxy⟩
    let τ₁ := Equiv.swap u x
    let v' := τ₁ v
    have hv'S : v' ∈ S := by
      by_cases h1 : v = u
      · exact (huv h1.symm).elim
      · by_cases h2 : v = x
        · simp [v', τ₁, h2, huS]
        · simp [v', τ₁, Equiv.swap_apply_of_ne_of_ne h1 h2, hvS]
    have hv'x : v' ≠ x := by
      intro h
      have : v = u := τ₁.injective (by simp [v', τ₁, h])
      exact huv this.symm
    let τ₂ := Equiv.swap v' y
    let τ : Equiv.Perm (Fin m) := τ₂ * τ₁
    have hτu : τ u = x := by
      simp [τ, τ₁, τ₂, Equiv.swap_apply_of_ne_of_ne hv'x.symm hxy]
    have hτv : τ v = y := by simp [τ, v', τ₂]
    have hτS : ∀ z, τ z ∈ S ↔ z ∈ S := by
      have h1 : ∀ z, τ₁ z ∈ S ↔ z ∈ S := fun z ↦ by
        by_cases hzu : z = u
        · simp [τ₁, hzu, huS, hxS]
        · by_cases hzx : z = x
          · simp [τ₁, hzx, huS, hxS]
          · simp [τ₁, Equiv.swap_apply_of_ne_of_ne hzu hzx]
      have h2 : ∀ z, τ₂ z ∈ S ↔ z ∈ S := fun z ↦ by
        by_cases hzv : z = v'
        · simp [τ₂, hzv, hv'S, hyS]
        · by_cases hzy : z = y
          · simp [τ₂, hzy, hv'S, hyS]
          · simp [τ₂, Equiv.swap_apply_of_ne_of_ne hzv hzy]
      intro z; exact (h2 (τ₁ z)).trans (h1 z)
    refine Finset.card_bij (fun π _ ↦ π * τ) ?_ ?_ ?_
    · intro π hπ
      simp only [G, mem_filter, mem_univ, true_and] at hπ ⊢
      refine ⟨by simpa [Equiv.Perm.mul_apply, hτu, hτv] using hπ.1, ?_⟩
      intro z hzS hzu hzv
      have h1 : τ z ≠ x := fun h ↦ hzu (τ.injective (h.trans hτu.symm))
      have h2 : τ z ≠ y := fun h ↦ hzv (τ.injective (h.trans hτv.symm))
      simpa [Equiv.Perm.mul_apply, hτv] using hπ.2 (τ z) ((hτS z).mpr hzS) h1 h2
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro π hπ
      refine ⟨π * τ⁻¹, ?_, by simp⟩
      simp only [G, mem_filter, mem_univ, true_and] at hπ ⊢
      have hτiu : τ⁻¹ x = u := by rw [← hτu]; simp
      have hτiv : τ⁻¹ y = v := by rw [← hτv]; simp
      refine ⟨by simpa [Equiv.Perm.mul_apply, hτiu, hτiv] using hπ.1, ?_⟩
      intro z hzS hzx hzy
      have hz'S : τ⁻¹ z ∈ S := (hτS (τ⁻¹ z)).mp (by simpa using hzS)
      have h1 : τ⁻¹ z ≠ u := fun h ↦ hzx (τ⁻¹.injective (h.trans hτiu.symm))
      have h2 : τ⁻¹ z ≠ v := fun h ↦ hzy (τ⁻¹.injective (h.trans hτiv.symm))
      simpa [Equiv.Perm.mul_apply, hτiv] using hπ.2 (τ⁻¹ z) hz'S h1 h2
  have htot : S.offDiag.card * (G (u, v)).card = m.factorial := by
    have h1 := Finset.card_biUnion hdisj
    rw [hcov, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul] at h1
    exact h1.symm
  have hoff : S.offDiag.card = (B.card + 1) * (B.card + 2) := by
    rw [Finset.offDiag_card, hScard]
    have h1 : (B.card + 2) * (B.card + 2) = (B.card + 1) * (B.card + 2) + (B.card + 2) := by ring
    omega
  rw [← hGuv]
  have htotR : ((B.card + 1 : ℝ) * (B.card + 2 : ℝ)) * ((G (u, v)).card : ℝ) =
      (m.factorial : ℝ) := by
    have : (B.card + 1) * (B.card + 2) * (G (u, v)).card = m.factorial := hoff ▸ htot
    exact_mod_cast this
  have hmne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hbne : (B.card + 1 : ℝ) * (B.card + 2 : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hmne hbne, one_mul, mul_comm, htotR]

private lemma card_perm_lt_set_eq {n : ℕ} (j : Fin n) (S : Finset (Fin n)) (hj : j ∉ S) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun τ ↦ Finset.univ.filter (fun i ↦ τ i < τ j) = S)).card =
      S.card.factorial * (n - 1 - S.card).factorial := by
  classical
  have hn : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  let k := S.card
  have hSsub : S ⊆ Finset.univ.erase j := fun x hx ↦ mem_erase.mpr ⟨fun h ↦ hj (h ▸ hx), mem_univ x⟩
  have hk_le : k ≤ n - 1 := by
    have := Finset.card_le_card hSsub
    rw [Finset.card_erase_of_mem (mem_univ j), Finset.card_univ, Fintype.card_fin] at this
    exact this
  let F : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) := fun T ↦
    Finset.univ.filter (fun τ ↦ Finset.univ.filter (fun i ↦ τ i < τ j) = T)
  let r : Fin n := ⟨k, by omega⟩
  let R : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun τ ↦ τ j = r)
  have hRcard : n * R.card = n.factorial := by
    let Q : Fin n → Finset (Equiv.Perm (Fin n)) := fun y ↦
      Finset.univ.filter (fun τ ↦ τ j = y)
    have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint Q := by
      intro x _ y _ hxy
      show Disjoint (Q x) (Q y)
      rw [Finset.disjoint_left]
      intro τ h1 h2
      simp only [Q, mem_filter, mem_univ, true_and] at h1 h2
      exact hxy (h1.symm.trans h2)
    have hcov : Finset.univ.biUnion Q = Finset.univ := by
      ext τ; simp [Q]
    have hqeq : ∀ y ∈ (Finset.univ : Finset (Fin n)), (Q y).card = R.card := by
      intro y _
      refine Finset.card_bij (fun τ _ ↦ Equiv.swap y r * τ) ?_ ?_ ?_
      · intro τ hτ
        simp only [Q, R, mem_filter, mem_univ, true_and] at hτ ⊢
        simp [Equiv.Perm.mul_apply, hτ]
      · intro τ₁ _ τ₂ _ h; exact mul_left_cancel h
      · intro τ hτ
        refine ⟨Equiv.swap y r * τ, ?_, by simp [← mul_assoc]⟩
        simp only [Q, R, mem_filter, mem_univ, true_and] at hτ ⊢
        simp [Equiv.Perm.mul_apply, hτ]
    have h1 := Finset.card_biUnion hdisj
    rw [hcov, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Finset.sum_congr rfl hqeq, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  have hRfact : R.card = (n - 1).factorial := by
    have hnf : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ m => exact Nat.factorial_succ m
    rw [hnf] at hRcard
    exact Nat.eq_of_mul_eq_mul_left (by omega) hRcard
  have hcard_lt : ∀ τ : Equiv.Perm (Fin n),
      (Finset.univ.filter (fun i ↦ τ i < τ j)).card = (τ j).val := by
    intro τ
    have hbij : (Finset.univ.filter (fun i ↦ τ i < τ j)).card =
        (Finset.univ.filter (fun y : Fin n ↦ y < τ j)).card := by
      refine Finset.card_bij (fun i _ ↦ τ i) ?_ ?_ ?_
      · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h; exact τ.injective h
      · intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        exact ⟨τ.symm y, by simp [hy], τ.apply_symm_apply y⟩
    rw [hbij]
    have hfin : Finset.univ.filter (fun y : Fin n ↦ y < τ j) = Finset.Iio (τ j) := by
      ext y; simp
    rw [hfin, Fin.card_Iio]
  let P := (Finset.univ.erase j).powersetCard k
  have hPdisj : (P : Set (Finset (Fin n))).PairwiseDisjoint F := by
    intro T₁ _ T₂ _ hne
    show Disjoint (F T₁) (F T₂)
    rw [Finset.disjoint_left]
    intro τ h1 h2
    simp only [F, mem_filter, mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  have hPcov : P.biUnion F = R := by
    ext τ
    simp only [P, F, R, mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨T, ⟨_, hTk⟩, hT⟩
      apply Fin.ext
      rw [← hcard_lt τ, hT, hTk]
    · intro hτj
      refine ⟨Finset.univ.filter (fun i ↦ τ i < τ j), ⟨?_, ?_⟩, rfl⟩
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        exact mem_erase.mpr ⟨fun heq ↦ lt_irrefl _ (heq ▸ hi), mem_univ i⟩
      · rw [hcard_lt τ, hτj]
  have hFeq : ∀ T ∈ P, (F T).card = (F S).card := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hjT : j ∉ T := fun h ↦ (mem_erase.mp (hT.1 h)).1 rfl
    have hcomp_card : (Finset.univ.erase j \ T).card = (Finset.univ.erase j \ S).card := by
      rw [Finset.card_sdiff_of_subset hT.1, Finset.card_sdiff_of_subset hSsub, hT.2]
    let e₁ : {x // x ∈ T} ≃ {x // x ∈ S} :=
      Fintype.equivOfCardEq (by simp [hT.2, k])
    let e₂ : {x // x ∈ Finset.univ.erase j \ T} ≃ {x // x ∈ Finset.univ.erase j \ S} :=
      Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcomp_card)
    let σfun : Fin n → Fin n := fun x ↦
      if hx : x = j then j
      else if hxT : x ∈ T then (e₁ ⟨x, hxT⟩).val
      else (e₂ ⟨x, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx, mem_univ x⟩, hxT⟩⟩).val
    let σinv : Fin n → Fin n := fun y ↦
      if hy : y = j then j
      else if hyS : y ∈ S then (e₁.symm ⟨y, hyS⟩).val
      else (e₂.symm ⟨y, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hy, mem_univ y⟩, hyS⟩⟩).val
    have hσ_left : Function.LeftInverse σinv σfun := by
      intro x
      by_cases hxj : x = j
      · simp [σfun, σinv, hxj]
      · by_cases hxT : x ∈ T
        · have hm : (e₁ ⟨x, hxT⟩).val ∈ S := (e₁ ⟨x, hxT⟩).property
          have hnej : (e₁ ⟨x, hxT⟩).val ≠ j := fun h ↦ hj (h ▸ hm)
          simp [σfun, σinv, hxj, hxT, hnej, hm]
        · let p : {z // z ∈ Finset.univ.erase j \ T} :=
            ⟨x, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxj, mem_univ x⟩, hxT⟩⟩
          have hm : (e₂ p).val ∈ Finset.univ.erase j \ S := (e₂ p).property
          have hnej : (e₂ p).val ≠ j := (mem_erase.mp (mem_sdiff.mp hm).1).1
          have hnotS : (e₂ p).val ∉ S := (mem_sdiff.mp hm).2
          simp [σfun, σinv, hxj, hxT, hnej, hnotS, p]
    have hσ_right : Function.RightInverse σinv σfun := by
      intro y
      by_cases hyj : y = j
      · simp [σfun, σinv, hyj]
      · by_cases hyS : y ∈ S
        · have hm : (e₁.symm ⟨y, hyS⟩).val ∈ T := (e₁.symm ⟨y, hyS⟩).property
          have hnej : (e₁.symm ⟨y, hyS⟩).val ≠ j := fun h ↦ hjT (h ▸ hm)
          simp [σfun, σinv, hyj, hyS, hnej, hm]
        · let p : {z // z ∈ Finset.univ.erase j \ S} :=
            ⟨y, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyj, mem_univ y⟩, hyS⟩⟩
          have hm : (e₂.symm p).val ∈ Finset.univ.erase j \ T := (e₂.symm p).property
          have hnej : (e₂.symm p).val ≠ j := (mem_erase.mp (mem_sdiff.mp hm).1).1
          have hnotT : (e₂.symm p).val ∉ T := (mem_sdiff.mp hm).2
          simp [σfun, σinv, hyj, hyS, hnej, hnotT, p]
    let σ : Equiv.Perm (Fin n) := ⟨σfun, σinv, hσ_left, hσ_right⟩
    have hσj : σ j = j := by simp [σ, σfun]
    have hσT : ∀ x, σ x ∈ S ↔ x ∈ T := by
      intro x
      by_cases hxj : x = j
      · simp [hxj, hσj, hj, hjT]
      · by_cases hxT : x ∈ T
        · simp [σ, σfun, hxj, hxT, (e₁ ⟨x, hxT⟩).property]
        · let p : {z // z ∈ Finset.univ.erase j \ T} :=
            ⟨x, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxj, mem_univ x⟩, hxT⟩⟩
          have hnotS : (e₂ p).val ∉ S := (mem_sdiff.mp (e₂ p).property).2
          simp [σ, σfun, hxj, hxT, hnotS, p]
    refine Finset.card_bij (fun τ _ ↦ τ * σ⁻¹) ?_ ?_ ?_
    · intro τ hτ
      simp only [F, mem_filter, mem_univ, true_and] at hτ ⊢
      ext y
      have hσij : σ⁻¹ j = j := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hσj.symm
      rw [Finset.mem_filter]
      simp only [mem_univ, true_and, Equiv.Perm.mul_apply, hσij]
      have hmem : σ⁻¹ y ∈ T ↔ y ∈ S := by
        simpa using (hσT (σ⁻¹ y)).symm
      rw [← hmem, ← hτ]
      simp
    · intro τ₁ _ τ₂ _ h; exact mul_right_cancel h
    · intro τ hτ
      refine ⟨τ * σ, ?_, by simp [mul_assoc]⟩
      simp only [F, mem_filter, mem_univ, true_and] at hτ ⊢
      ext x
      simp only [mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply, hσj]
      rw [← hσT x, ← hτ]
      simp
  have htot := Finset.card_biUnion hPdisj
  rw [hPcov, hRfact, Finset.sum_congr rfl hFeq, Finset.sum_const, smul_eq_mul] at htot
  have hPcard : P.card = (n - 1).choose k := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  rw [hPcard] at htot
  have hchoose := Nat.choose_mul_factorial_mul_factorial hk_le
  have hch_pos : 0 < (n - 1).choose k := Nat.choose_pos hk_le
  have hmul : (n - 1).choose k * (F S).card =
      (n - 1).choose k * (k.factorial * (n - 1 - k).factorial) := by
    rw [← htot, ← hchoose, mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left hch_pos hmul

private lemma worker_expectation_unmoved {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    (∑ τ : Equiv.Perm (Fin n),
        ∏ i ∈ Finset.univ.erase j, if τ i < τ j then 1 - x i else 1) / (n.factorial : ℝ) =
      ∫ t in (0 : ℝ)..1, ∏ i ∈ Finset.univ.erase j, (1 - x i * t) := by
  classical
  have hprod_eq : ∀ t : ℝ,
      ∏ i ∈ Finset.univ.erase j, (1 - x i * t) =
        ∑ S ∈ (Finset.univ.erase j).powerset,
          (∏ i ∈ S, (1 - x i)) * (t ^ S.card * (1 - t) ^ (n - 1 - S.card)) := by
    intro t
    have h1 : ∀ i ∈ Finset.univ.erase j, 1 - x i * t = t * (1 - x i) + (1 - t) := by
      intro i _; ring
    rw [Finset.prod_congr rfl h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_powerset] at hS
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
    have hsdiff : (Finset.univ.erase j \ S).card = n - 1 - S.card := by
      rw [Finset.card_sdiff_of_subset hS, Finset.card_erase_of_mem (mem_univ j),
        Finset.card_univ, Fintype.card_fin]
    rw [hsdiff]; ring
  have hrhs :
      ∫ t in (0 : ℝ)..1, ∏ i ∈ Finset.univ.erase j, (1 - x i * t) =
        ∑ S ∈ (Finset.univ.erase j).powerset,
          (∏ i ∈ S, (1 - x i)) *
            ((S.card.factorial * (n - 1 - S.card).factorial : ℝ) / (n.factorial : ℝ)) := by
    simp_rw [hprod_eq]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [intervalIntegral.integral_const_mul, beta_integral_unit]
      rw [Finset.mem_powerset] at hS
      have hcard_le : S.card ≤ n - 1 := by
        have := Finset.card_le_card hS
        rwa [Finset.card_erase_of_mem (mem_univ j), Finset.card_univ, Fintype.card_fin] at this
      have hn1 : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hadd : S.card + (n - 1 - S.card) + 1 = n := by omega
      rw [hadd]
    · intro S _
      exact (continuous_const.mul ((continuous_id.pow _).mul
        ((continuous_const.sub continuous_id).pow _))).intervalIntegrable _ _
  rw [hrhs]
  have hgroup :
      ∑ τ : Equiv.Perm (Fin n),
          ∏ i ∈ Finset.univ.erase j, (if τ i < τ j then 1 - x i else 1) =
        ∑ S ∈ (Finset.univ.erase j).powerset,
          (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun τ ↦ Finset.univ.filter (fun i ↦ τ i < τ j) = S)).card : ℝ) *
            ∏ i ∈ S, (1 - x i) := by
    have hterm : ∀ τ : Equiv.Perm (Fin n),
        ∏ i ∈ Finset.univ.erase j, (if τ i < τ j then 1 - x i else 1) =
          ∏ i ∈ Finset.univ.filter (fun i ↦ τ i < τ j), (1 - x i) := by
      intro τ
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      congr 1; ext i
      simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ lt_irrefl _ (heq ▸ h), h⟩⟩
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun τ : Equiv.Perm (Fin n) ↦ Finset.univ.filter (fun i ↦ τ i < τ j))
      (t := (Finset.univ.erase j).powerset)]
    · refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_congr rfl (fun τ hτ ↦ by rw [(mem_filter.mp hτ).2]),
        Finset.sum_const, nsmul_eq_mul]
    · intro τ _
      rw [Finset.mem_powerset]
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      exact mem_erase.mpr ⟨fun heq ↦ lt_irrefl _ (heq ▸ hi), mem_univ i⟩
  rw [hgroup, Finset.sum_div]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hjS : j ∉ S := fun h ↦ (mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
  rw [card_perm_lt_set_eq j S hjS]
  push_cast
  ring

private lemma worker_expectation_moved {n : ℕ} {u v : Fin n} (huv : u ≠ v) (x : Fin n → ℝ) :
    (∑ τ : Equiv.Perm (Fin n),
        if τ u < τ v then
          ∏ i ∈ (Finset.univ.erase v).erase u, if τ i < τ v then 1 - x i else 1
        else 0) / (n.factorial : ℝ) =
      ∫ t in (0 : ℝ)..1, t * ∏ i ∈ (Finset.univ.erase v).erase u, (1 - x i * t) := by
  classical
  let E : Finset (Fin n) := (Finset.univ.erase v).erase u
  have hu_mem : u ∈ Finset.univ.erase v := mem_erase.mpr ⟨huv, mem_univ u⟩
  have hEcard : E.card = n - 2 := by
    rw [Finset.card_erase_of_mem hu_mem, Finset.card_erase_of_mem (mem_univ v),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hn2 : 2 ≤ n := by
    have : 2 ≤ Fintype.card (Fin n) := by
      have hpair : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
      exact hpair ▸ Finset.card_le_univ _
    simpa using this
  have hprod_eq : ∀ t : ℝ,
      t * ∏ i ∈ E, (1 - x i * t) =
        ∑ S ∈ E.powerset,
          (∏ i ∈ S, (1 - x i)) * (t ^ (S.card + 1) * (1 - t) ^ (n - 2 - S.card)) := by
    intro t
    have h1 : ∀ i ∈ E, 1 - x i * t = t * (1 - x i) + (1 - t) := by
      intro i _; ring
    rw [Finset.prod_congr rfl h1, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_powerset] at hS
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
    have hsdiff : (E \ S).card = n - 2 - S.card := by
      rw [Finset.card_sdiff_of_subset hS, hEcard]
    rw [hsdiff, pow_succ]; ring
  have hrhs :
      ∫ t in (0 : ℝ)..1, t * ∏ i ∈ E, (1 - x i * t) =
        ∑ S ∈ E.powerset,
          (∏ i ∈ S, (1 - x i)) *
            (((S.card + 1).factorial * (n - 2 - S.card).factorial : ℝ) / (n.factorial : ℝ)) := by
    simp_rw [hprod_eq]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [intervalIntegral.integral_const_mul, beta_integral_unit]
      rw [Finset.mem_powerset] at hS
      have hcard_le : S.card ≤ n - 2 := hEcard ▸ Finset.card_le_card hS
      have hadd : S.card + 1 + (n - 2 - S.card) + 1 = n := by omega
      rw [hadd]
    · intro S _
      exact (continuous_const.mul ((continuous_id.pow _).mul
        ((continuous_const.sub continuous_id).pow _))).intervalIntegrable _ _
  rw [hrhs]
  have hgroup :
      ∑ τ : Equiv.Perm (Fin n),
          (if τ u < τ v then ∏ i ∈ E, (if τ i < τ v then 1 - x i else 1) else 0) =
        ∑ S ∈ E.powerset,
          (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun τ ↦ Finset.univ.filter (fun i ↦ τ i < τ v) = insert u S)).card : ℝ) *
            ∏ i ∈ S, (1 - x i) := by
    rw [← Finset.sum_filter]
    have hterm : ∀ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ u < τ v),
        ∏ i ∈ E, (if τ i < τ v then 1 - x i else 1) =
          ∏ i ∈ (Finset.univ.filter (fun i ↦ τ i < τ v)).erase u, (1 - x i) := by
      intro τ _
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      congr 1; ext i
      simp only [E, mem_filter, mem_erase, mem_univ, and_true, true_and]
      constructor
      · rintro ⟨⟨hiu, _⟩, hlt⟩; exact ⟨hiu, hlt⟩
      · rintro ⟨hiu, hlt⟩
        exact ⟨⟨hiu, fun heq ↦ lt_irrefl _ (heq ▸ hlt)⟩, hlt⟩
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun τ : Equiv.Perm (Fin n) ↦ (Finset.univ.filter (fun i ↦ τ i < τ v)).erase u)
      (t := E.powerset)]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have huS : u ∉ S := fun h ↦ (mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
      have hfil :
          (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ τ u < τ v)).filter
            (fun τ ↦ (Finset.univ.filter (fun i ↦ τ i < τ v)).erase u = S) =
          Finset.univ.filter
            (fun τ ↦ Finset.univ.filter (fun i ↦ τ i < τ v) = insert u S) := by
        ext τ
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hlt, herase⟩
          have hu_in : u ∈ Finset.univ.filter (fun i ↦ τ i < τ v) := by simpa using hlt
          rw [← herase, Finset.insert_erase hu_in]
        · intro heq
          have hu_in : u ∈ Finset.univ.filter (fun i ↦ τ i < τ v) := by
            rw [heq]; exact mem_insert_self u S
          refine ⟨by simpa using hu_in, ?_⟩
          rw [heq, Finset.erase_insert huS]
      rw [Finset.sum_congr rfl (fun τ hτ ↦ by rw [(mem_filter.mp hτ).2]),
        Finset.sum_const, nsmul_eq_mul, hfil]
    · intro τ _
      rw [Finset.mem_powerset]
      intro i hi
      simp only [E, mem_erase, mem_filter, mem_univ, true_and, and_true] at hi ⊢
      exact ⟨hi.1, fun heq ↦ lt_irrefl _ (heq ▸ hi.2)⟩
  rw [hgroup, Finset.sum_div]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have huS : u ∉ S := fun h ↦ (mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
  have hvS : v ∉ insert u S := by
    simp only [mem_insert, not_or]
    exact ⟨huv.symm, fun h ↦ (mem_erase.mp (mem_of_mem_erase (Finset.mem_powerset.mp hS h))).1 rfl⟩
  rw [card_perm_lt_set_eq v (insert u S) hvS, Finset.card_insert_of_notMem huS]
  have hsub : n - 1 - (S.card + 1) = n - 2 - S.card := by omega
  rw [hsub]
  push_cast
  ring

/- ### Module 3b: First Moment Integral Identity -/

private def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Ioc (0 : ℝ) 1)

private lemma integral_unitCube_prod {n : ℕ} (f : Fin n → ℝ → ℝ) :
    ∫ x in unitCube n, ∏ i, f i (x i) = ∏ i, ∫ t in (0 : ℝ)..1, f i t := by
  have hmeas : (volume : Measure (Fin n → ℝ)).restrict (unitCube n) =
      Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 1)) :=
    Measure.restrict_pi_pi (fun _ : Fin n ↦ (volume : Measure ℝ)) _
  rw [hmeas, integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

private noncomputable def A0 {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∏ i ∈ Finset.univ.erase j, (1 - x i * t)

private noncomputable def A1 {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∫ t in (0 : ℝ)..1, t * ∏ i ∈ Finset.univ.erase j, (1 - x i * t)

private noncomputable def integrandJ {n : ℕ} (D : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  (∏ i ∈ D, x i) * (∏ i, (1 - x i)) * (∏ j, if j ∈ D then A1 x j else A0 x j)

private noncomputable def Jval {n : ℕ} (D : Finset (Fin n)) : ℝ :=
  ∫ x in unitCube n, integrandJ D x

private lemma integrableOn_unitCube_of_continuous {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) : IntegrableOn f (unitCube n) volume := by
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  exact (hf.continuousOn.integrableOn_compact hcomp).mono_set
    (Set.pi_mono (fun _ _ ↦ Set.Ioc_subset_Icc_self))

private lemma integral_uniformProfile {n m : ℕ} (f : StableMarriage.Unbalanced.Profile n m → ℝ) :
    ∫ p, f p ∂((StableMarriage.Unbalanced.uniformProfile n m).toMeasure) =
      (∑ p : StableMarriage.Unbalanced.Profile n m, f p) /
        (Fintype.card (StableMarriage.Unbalanced.Profile n m) : ℝ) := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  have hreal : ∀ p : StableMarriage.Unbalanced.Profile n m,
      ((StableMarriage.Unbalanced.uniformProfile n m).toMeasure).real {p} =
        1 / (Fintype.card (StableMarriage.Unbalanced.Profile n m) : ℝ) := by
    intro p
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton p)]
    simp only [StableMarriage.Unbalanced.uniformProfile, PMF.uniformOfFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  simp_rw [hreal, smul_eq_mul, one_div]
  rw [← Finset.mul_sum, div_eq_inv_mul]

private lemma card_profile (n m : ℕ) :
    Fintype.card (StableMarriage.Unbalanced.Profile n m) =
      m.factorial ^ n * n.factorial ^ m := by
  let e : StableMarriage.Unbalanced.Profile n m ≃
      (Fin n → Equiv.Perm (Fin m)) × (Fin m → Equiv.Perm (Fin n)) :=
    { toFun := fun p ↦ (p.firmRank, p.workerRank)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

private lemma sum_profile {n m : ℕ} (f : StableMarriage.Unbalanced.Profile n m → ℝ) :
    ∑ p : StableMarriage.Unbalanced.Profile n m, f p =
      ∑ w : Fin m → Equiv.Perm (Fin n), ∑ r : Fin n → Equiv.Perm (Fin m), f ⟨r, w⟩ := by
  let e : (Fin m → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin m)) ≃
      StableMarriage.Unbalanced.Profile n m :=
    { toFun := fun q ↦ ⟨q.2, q.1⟩
      invFun := fun p ↦ (p.workerRank, p.firmRank)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

private def M0 (n : ℕ) : StableMarriage.Unbalanced.Matching n (n + 1) :=
  Fin.castSuccEmb

private def relabelWorkers {n m : ℕ} (e : Equiv.Perm (Fin m)) :
    StableMarriage.Unbalanced.Profile n m ≃ StableMarriage.Unbalanced.Profile n m where
  toFun p := ⟨fun i ↦ p.firmRank i * e⁻¹, fun j ↦ p.workerRank (e⁻¹ j)⟩
  invFun p := ⟨fun i ↦ p.firmRank i * e, fun j ↦ p.workerRank (e j)⟩
  left_inv p := by cases p; simp [mul_assoc]
  right_inv p := by cases p; simp [mul_assoc]

private lemma isStable_relabelWorkers {n m : ℕ} (e : Equiv.Perm (Fin m))
    (p : StableMarriage.Unbalanced.Profile n m) (μ : StableMarriage.Unbalanced.Matching n m) :
    StableMarriage.Unbalanced.IsStable (relabelWorkers e p) (μ.trans e.toEmbedding) ↔
      StableMarriage.Unbalanced.IsStable p μ := by
  constructor
  · intro hs i j hb
    apply hs i (e j)
    refine ⟨fun h ↦ hb.1 (e.injective h), ?_, ?_⟩
    · simpa [relabelWorkers, Equiv.Perm.mul_apply] using hb.2.1
    · intro k hk
      have hkj : μ k = j := e.injective hk
      simpa [relabelWorkers] using hb.2.2 k hkj
  · intro hs i j hb
    apply hs i (e⁻¹ j)
    refine ⟨fun h ↦ hb.1 (by simpa using congrArg e h), ?_, ?_⟩
    · simpa [relabelWorkers, Equiv.Perm.mul_apply] using hb.2.1
    · intro k hk
      have hkj : (μ.trans e.toEmbedding) k = j := by simpa using congrArg e hk
      simpa [relabelWorkers] using hb.2.2 k hkj

private lemma exists_perm_comp_M0 {n : ℕ} (μ : StableMarriage.Unbalanced.Matching n (n + 1)) :
    ∃ e : Equiv.Perm (Fin (n + 1)), (M0 n).trans e.toEmbedding = μ := by
  classical
  have hcard_img : (Finset.univ.image μ).card = n := by
    rw [Finset.card_image_of_injective _ μ.injective, Finset.card_univ, Fintype.card_fin]
  have hcompl : (Finset.univ \ Finset.univ.image μ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hcard_img]
    omega
  obtain ⟨u, hu⟩ := hcompl
  have hu_not : ∀ i : Fin n, μ i ≠ u := by
    intro i heq
    have : u ∈ Finset.univ.image μ := mem_image.mpr ⟨i, mem_univ i, heq⟩
    exact (mem_sdiff.mp hu).2 this
  let g : Fin (n + 1) → Fin (n + 1) := Fin.lastCases u μ
  have hg_inj : Function.Injective g := by
    intro a b
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · intro _; rfl
      · intro hab
        simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact (hu_not j hab.symm).elim
    · refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · intro hab
        simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact (hu_not i hab).elim
      · intro hab
        simp only [g, Fin.lastCases_castSucc] at hab
        exact congrArg Fin.castSucc (μ.injective hab)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), ?_⟩
  ext i
  simp [M0, g]

private lemma card_matching_succ (n : ℕ) :
    Fintype.card (StableMarriage.Unbalanced.Matching n (n + 1)) = (n + 1).factorial := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have h := Nat.descFactorial_eq_div (n := n + 1) (k := n) (Nat.le_succ n)
  simp only [Nat.add_sub_cancel_left, Nat.factorial_one, Nat.div_one] at h
  exact h

open Classical in
private lemma card_stable_eq_M0 {n : ℕ} (μ : StableMarriage.Unbalanced.Matching n (n + 1)) :
    ((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
        (fun p ↦ StableMarriage.Unbalanced.IsStable p μ)).card =
      ((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
        (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n))).card := by
  obtain ⟨e, rfl⟩ := exists_perm_comp_M0 μ
  refine Finset.card_bij (fun p _ ↦ (relabelWorkers e).symm p) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact (isStable_relabelWorkers e ((relabelWorkers e).symm p) (M0 n)).mp (by simpa using hp)
  · intro p₁ _ p₂ _ h; exact (relabelWorkers e).symm.injective h
  · intro p hp
    refine ⟨relabelWorkers e p, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact (isStable_relabelWorkers e p (M0 n)).mpr hp

private lemma isStable_M0_iff {n : ℕ} (r : Fin n → Equiv.Perm (Fin (n + 1)))
    (w : Fin (n + 1) → Equiv.Perm (Fin n)) :
    StableMarriage.Unbalanced.IsStable ⟨r, w⟩ (M0 n) ↔
      ∀ i : Fin n, ∀ b ∈ insert (Fin.last n)
        (((Finset.univ.erase i).filter (fun j ↦ w j.castSucc i < w j.castSucc j)).image
          Fin.castSucc),
        r i i.castSucc < r i b := by
  constructor
  · intro hs i b hb
    rcases mem_insert.mp hb with rfl | hb'
    · by_contra hle
      have hlt : r i (Fin.last n) < r i i.castSucc :=
        lt_of_le_of_ne (not_lt.mp hle) (fun heq ↦ Fin.castSucc_ne_last i ((r i).injective heq).symm)
      apply hs i (Fin.last n)
      refine ⟨Fin.castSucc_ne_last i, hlt, ?_⟩
      intro k hk; exact (Fin.castSucc_ne_last k hk).elim
    · rcases mem_image.mp hb' with ⟨j, hj, rfl⟩
      simp only [mem_filter, mem_erase, mem_univ, and_true] at hj
      by_contra hle
      have hlt : r i j.castSucc < r i i.castSucc :=
        lt_of_le_of_ne (not_lt.mp hle)
          (fun heq ↦ hj.1 (Fin.castSucc_injective n ((r i).injective heq)))
      apply hs i j.castSucc
      refine ⟨fun h ↦ hj.1 (Fin.castSucc_injective n h.symm), hlt, ?_⟩
      intro k hk
      have hkj : k = j := Fin.castSucc_injective n hk
      exact hkj ▸ hj.2
  · intro h i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rintro ⟨_, hlt_f, _⟩
      exact lt_asymm hlt_f (h i (Fin.last n) (mem_insert_self _ _))
    · rintro ⟨hne, hlt_f, hlt_w⟩
      have hki : k ≠ i := fun heq ↦ hne (congrArg Fin.castSucc heq.symm)
      have hwk : w k.castSucc i < w k.castSucc k := hlt_w k rfl
      have hmem : k.castSucc ∈ insert (Fin.last n)
          (((Finset.univ.erase i).filter (fun j ↦ w j.castSucc i < w j.castSucc j)).image
            Fin.castSucc) :=
        mem_insert_of_mem (mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_erase.mpr ⟨hki, mem_univ k⟩, hwk⟩,
          rfl⟩)
      exact lt_asymm hlt_f (h i k.castSucc hmem)

open Classical in
private lemma prob_isStable_M0 (n : ℕ) :
    (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
        (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n))).card : ℝ) /
        (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) =
      Jval (∅ : Finset (Fin n)) := by
  classical
  have hcard_sum :
      (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
          (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n))).card : ℝ) =
        ∑ p : StableMarriage.Unbalanced.Profile n (n + 1),
          if StableMarriage.Unbalanced.IsStable p (M0 n) then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [hcard_sum, sum_profile, card_profile]
  let B0 : (Fin (n + 1) → Equiv.Perm (Fin n)) → Fin n → Finset (Fin (n + 1)) := fun w i ↦
    insert (Fin.last n)
      (((Finset.univ.erase i).filter (fun j ↦ w j.castSucc i < w j.castSucc j)).image Fin.castSucc)
  have hB0_not : ∀ w i, i.castSucc ∉ B0 w i := by
    intro w i hmem
    rcases mem_insert.mp hmem with hlast | himg
    · exact Fin.castSucc_ne_last i hlast
    · rcases mem_image.mp himg with ⟨j, hj, heq⟩
      exact (mem_erase.mp (mem_filter.mp hj).1).1 (Fin.castSucc_injective n heq)
  have hB0_card : ∀ w i,
      (B0 w i).card =
        1 + ((Finset.univ.erase i).filter (fun j ↦ w j.castSucc i < w j.castSucc j)).card := by
    intro w i
    have hnot : Fin.last n ∉
        ((Finset.univ.erase i).filter (fun j ↦ w j.castSucc i < w j.castSucc j)).image
          Fin.castSucc := by
      intro hmem
      rcases mem_image.mp hmem with ⟨j, _, heq⟩
      exact Fin.castSucc_ne_last j heq
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (Fin.castSucc_injective n), Nat.add_comm]
  have hinner : ∀ w : Fin (n + 1) → Equiv.Perm (Fin n),
      (∑ r : Fin n → Equiv.Perm (Fin (n + 1)),
          if StableMarriage.Unbalanced.IsStable ⟨r, w⟩ (M0 n) then (1 : ℝ) else 0) /
          (((n + 1).factorial : ℝ) ^ n) =
        ∫ x in unitCube n,
          (∏ i : Fin n, (1 - x i)) *
            ∏ j : Fin n, ∏ i ∈ Finset.univ.erase j,
              if w j.castSucc i < w j.castSucc j then 1 - x i else 1 := by
    intro w
    have hfact_r :
        (∑ r : Fin n → Equiv.Perm (Fin (n + 1)),
            if StableMarriage.Unbalanced.IsStable ⟨r, w⟩ (M0 n) then (1 : ℝ) else 0) =
          ∏ i : Fin n,
            (((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
              (fun π ↦ ∀ b ∈ B0 w i, π i.castSucc < π b)).card : ℝ) := by
      have hterm : ∀ r : Fin n → Equiv.Perm (Fin (n + 1)),
          (if StableMarriage.Unbalanced.IsStable ⟨r, w⟩ (M0 n) then (1 : ℝ) else 0) =
            ∏ i : Fin n, if ∀ b ∈ B0 w i, r i i.castSucc < r i b then (1 : ℝ) else 0 := by
        intro r
        by_cases h : StableMarriage.Unbalanced.IsStable { firmRank := r, workerRank := w } (M0 n)
        · rw [if_pos h]
          rw [isStable_M0_iff] at h
          exact (Finset.prod_eq_one fun i _ ↦ if_pos (h i)).symm
        · rw [if_neg h]
          rw [isStable_M0_iff] at h
          push Not at h
          rcases h with ⟨i, b, hb, hlt⟩
          symm
          exact Finset.prod_eq_zero (mem_univ i)
            (by rw [if_neg]; push Not; exact ⟨b, hb, hlt⟩)
      simp_rw [hterm]
      symm
      have hcard_i : ∀ i : Fin n,
          (((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
              (fun π ↦ ∀ b ∈ B0 w i, π i.castSucc < π b)).card : ℝ) =
            ∑ π : Equiv.Perm (Fin (n + 1)),
              if ∀ b ∈ B0 w i, π i.castSucc < π b then (1 : ℝ) else 0 :=
        fun i ↦ by simp [Finset.sum_boole]
      simp_rw [hcard_i]
      exact Fintype.prod_sum _
    rw [hfact_r]
    have hpow : (((n + 1).factorial : ℝ) ^ n) = ∏ _i : Fin n, ((n + 1).factorial : ℝ) := by
      simp
    rw [hpow, ← Finset.prod_div_distrib]
    have hstep :
        ∏ i : Fin n,
            (((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
              (fun π ↦ ∀ b ∈ B0 w i, π i.castSucc < π b)).card : ℝ) /
              ((n + 1).factorial : ℝ) =
          ∏ i : Fin n, ∫ t in (0 : ℝ)..1, (1 - t) ^ (B0 w i).card := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [card_perm_lt_finset i.castSucc (B0 w i) (hB0_not w i), integral_one_sub_pow]
    rw [hstep, ← integral_unitCube_prod (fun i t ↦ (1 - t) ^ (B0 w i).card)]
    congr 1; ext x
    have hpow_i : ∀ i : Fin n,
        (1 - x i) ^ (B0 w i).card =
          (1 - x i) * ∏ j ∈ Finset.univ.erase i,
            if w j.castSucc i < w j.castSucc j then 1 - x i else 1 := by
      intro i
      rw [hB0_card w i, pow_add, pow_one, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
    simp_rw [hpow_i]
    rw [Finset.prod_mul_distrib]
    congr 1
    have hswap :
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
            if w j.castSucc i < w j.castSucc j then 1 - x i else 1) =
          ∏ j : Fin n, ∏ i ∈ Finset.univ.erase j,
            if w j.castSucc i < w j.castSucc j then 1 - x i else 1 := by
      have h1 : ∀ i : Fin n,
          (∏ j ∈ Finset.univ.erase i, if w j.castSucc i < w j.castSucc j then 1 - x i else 1) =
            ∏ j : Fin n, if i ≠ j then
              (if w j.castSucc i < w j.castSucc j then 1 - x i else 1) else 1 := by
        intro i
        symm
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
        ext j; simp [ne_comm]
      have h2 : ∀ j : Fin n,
          (∏ i ∈ Finset.univ.erase j, if w j.castSucc i < w j.castSucc j then 1 - x i else 1) =
            ∏ i : Fin n, if i ≠ j then
              (if w j.castSucc i < w j.castSucc j then 1 - x i else 1) else 1 := by
        intro j
        symm
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
        ext i; simp
      simp_rw [h1, h2]
      exact Finset.prod_comm
    exact hswap
  have hcast :
      (((n + 1).factorial ^ n * n.factorial ^ (n + 1) : ℕ) : ℝ) =
        (((n + 1).factorial : ℝ) ^ n) * ((n.factorial : ℝ) ^ (n + 1)) := by
    push_cast; rfl
  rw [hcast, ← div_div, Finset.sum_div]
  simp_rw [hinner]
  rw [← integral_finsetSum]
  · rw [← integral_div]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x _ ↦ ?_
    simp only [integrandJ, Finset.prod_empty, one_mul, Finset.notMem_empty, ↓reduceIte]
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    have hsplit :
        (∏ j : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
            Fin.lastCases (1 : ℝ)
              (fun k ↦ ∏ i ∈ Finset.univ.erase k, if τ i < τ k then 1 - x i else 1) j) =
          (∑ w : Fin (n + 1) → Equiv.Perm (Fin n),
            ∏ j : Fin n, ∏ i ∈ Finset.univ.erase j,
              if w j.castSucc i < w j.castSucc j then 1 - x i else 1) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Fin.prod_univ_castSucc]
      simp
    rw [← hsplit, Fin.prod_univ_castSucc]
    have hlast : (∑ _τ : Equiv.Perm (Fin n), (1 : ℝ)) = (n.factorial : ℝ) := by
      simp [Fintype.card_perm]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, hlast, pow_succ]
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [mul_div_mul_right _ _ hnf]
    have hpow_n : ((n.factorial : ℝ) ^ n) = ∏ _k : Fin n, (n.factorial : ℝ) := by simp
    rw [hpow_n, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact worker_expectation_unmoved k x
  · intro w _
    refine integrableOn_unitCube_of_continuous ?_
    refine Continuous.mul (continuous_finsetProd _ fun i _ ↦
      continuous_const.sub (continuous_apply i)) ?_
    refine continuous_finsetProd _ fun j _ ↦ continuous_finsetProd _ fun i _ ↦ ?_
    split_ifs
    · exact continuous_const.sub (continuous_apply i)
    · exact continuous_const

private lemma expectedNumStableMatchings_eq_Jval (n : ℕ) :
    StableMarriage.Unbalanced.expectedNumStableMatchings n (n + 1) =
      ((n + 1).factorial : ℝ) * Jval (∅ : Finset (Fin n)) := by
  classical
  rw [StableMarriage.Unbalanced.expectedNumStableMatchings, integral_uniformProfile]
  have hsum :
      ∑ p : StableMarriage.Unbalanced.Profile n (n + 1),
          (StableMarriage.Unbalanced.numStableMatchings p : ℝ) =
        ∑ μ : StableMarriage.Unbalanced.Matching n (n + 1),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ StableMarriage.Unbalanced.IsStable p μ)).card : ℝ) := by
    have hnum : ∀ p : StableMarriage.Unbalanced.Profile n (n + 1),
        (StableMarriage.Unbalanced.numStableMatchings p : ℝ) =
          ∑ μ : StableMarriage.Unbalanced.Matching n (n + 1),
            if StableMarriage.Unbalanced.IsStable p μ then (1 : ℝ) else 0 := by
      intro p
      simp only [StableMarriage.Unbalanced.numStableMatchings, Fintype.card_subtype,
        Finset.sum_boole]
    simp_rw [hnum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp [Finset.sum_boole]
  rw [hsum]
  have hconst : ∀ μ ∈ (Finset.univ : Finset (StableMarriage.Unbalanced.Matching n (n + 1))),
      (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
          (fun p ↦ StableMarriage.Unbalanced.IsStable p μ)).card : ℝ) =
        (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
          (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n))).card : ℝ) := by
    intro μ _; exact_mod_cast card_stable_eq_M0 μ
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    card_matching_succ, mul_div_assoc, prob_isStable_M0]

/- ### Module 3c: Second Moment Combinatorial Lower Bound -/

private def IsSplitDerangement {n : ℕ} (A B : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  Disjoint A B ∧
    (∀ i ∈ A, σ i ∈ A ∧ σ i ≠ i) ∧
    (∀ i ∈ B, σ i ∈ B ∧ σ i ≠ i) ∧
    (∀ i, i ∉ A → i ∉ B → σ i = i)

private lemma isSplitDerangement_mem_A_iff {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) (i : Fin n) :
    σ i ∈ A ↔ i ∈ A := by
  have himg : A.image σ = A := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases mem_image.mp hx with ⟨y, hy, rfl⟩
      exact (h.2.1 y hy).1
    · rw [Finset.card_image_of_injective A σ.injective]
  constructor
  · intro hi
    have : σ i ∈ A.image σ := himg.symm ▸ hi
    rcases mem_image.mp this with ⟨j, hj, hjeq⟩
    exact (σ.injective hjeq) ▸ hj
  · intro hi; exact (h.2.1 i hi).1

private lemma isSplitDerangement_mem_B_iff {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) (i : Fin n) :
    σ i ∈ B ↔ i ∈ B := by
  have himg : B.image σ = B := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases mem_image.mp hx with ⟨y, hy, rfl⟩
      exact (h.2.2.1 y hy).1
    · rw [Finset.card_image_of_injective B σ.injective]
  constructor
  · intro hi
    have : σ i ∈ B.image σ := himg.symm ▸ hi
    rcases mem_image.mp this with ⟨j, hj, hjeq⟩
    exact (σ.injective hjeq) ▸ hj
  · intro hi; exact (h.2.2.1 i hi).1

private lemma isSplitDerangement_symm_mem_A_iff {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) (i : Fin n) :
    σ.symm i ∈ A ↔ i ∈ A := by
  simpa using (isSplitDerangement_mem_A_iff h (σ.symm i)).symm

private lemma isSplitDerangement_symm_mem_B_iff {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) (i : Fin n) :
    σ.symm i ∈ B ↔ i ∈ B := by
  simpa using (isSplitDerangement_mem_B_iff h (σ.symm i)).symm

private lemma isSplitDerangement_symm_ne_of_A {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) {i : Fin n} (hi : i ∈ A) :
    σ.symm i ≠ i := by
  intro heq
  exact (h.2.1 i hi).2 (by simpa [heq] using σ.apply_symm_apply i)

private lemma isSplitDerangement_symm_ne_of_B {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) {i : Fin n} (hi : i ∈ B) :
    σ.symm i ≠ i := by
  intro heq
  exact (h.2.2.1 i hi).2 (by simpa [heq] using σ.apply_symm_apply i)

private lemma isSplitDerangement_symm_eq {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) {i : Fin n}
    (hA : i ∉ A) (hB : i ∉ B) : σ.symm i = i := by
  have h1 := h.2.2.2 i hA hB
  exact (σ.symm_apply_eq).mpr h1.symm

private lemma isSplitDerangement_ne_iff {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : IsSplitDerangement A B σ) (i : Fin n) :
    σ i ≠ i ↔ i ∈ A ∪ B := by
  constructor
  · intro hne
    by_contra hmem
    rw [mem_union, not_or] at hmem
    exact hne (h.2.2.2 i hmem.1 hmem.2)
  · intro hmem
    rcases mem_union.mp hmem with hA | hB
    · exact (h.2.1 i hA).2
    · exact (h.2.2.1 i hB).2

private def Mperm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    StableMarriage.Unbalanced.Matching n (n + 1) :=
  σ.toEmbedding.trans (M0 n)

private def worstFirm {n : ℕ} (B : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    Fin n :=
  if j ∈ B then σ.symm j else j

private def Bpair {n : ℕ} (B : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (w : Fin (n + 1) → Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin (n + 1)) :=
  insert (Fin.last n)
    ((((Finset.univ.erase i).erase (σ i)).filter
      (fun j ↦ w j.castSucc i < w j.castSucc (worstFirm B σ j))).image Fin.castSucc)

private def GoodW {n : ℕ} (A B : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (w : Fin (n + 1) → Equiv.Perm (Fin n)) : Prop :=
  (∀ j ∈ A, w j.castSucc (σ.symm j) < w j.castSucc j) ∧
  (∀ j ∈ B, w j.castSucc j < w j.castSucc (σ.symm j))

private def GoodF {n : ℕ} (A B : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (w : Fin (n + 1) → Equiv.Perm (Fin n)) (i : Fin n)
    (π : Equiv.Perm (Fin (n + 1))) : Prop :=
  if i ∈ A then
    π i.castSucc < π (σ i).castSucc ∧ ∀ b ∈ Bpair B σ w i, π (σ i).castSucc < π b
  else if i ∈ B then
    π (σ i).castSucc < π i.castSucc ∧ ∀ b ∈ Bpair B σ w i, π i.castSucc < π b
  else
    ∀ b ∈ Bpair B σ w i, π i.castSucc < π b

private def GoodPair {n : ℕ} (A B : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (p : StableMarriage.Unbalanced.Profile n (n + 1)) : Prop :=
  GoodW A B σ p.workerRank ∧ ∀ i : Fin n, GoodF A B σ p.workerRank i (p.firmRank i)

private lemma goodF_lt_Bpair {n : ℕ} {A B : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hs : IsSplitDerangement A B σ) {w : Fin (n + 1) → Equiv.Perm (Fin n)}
    {i : Fin n} {π : Equiv.Perm (Fin (n + 1))} (hf : GoodF A B σ w i π)
    {b : Fin (n + 1)} (hb : b ∈ Bpair B σ w i) :
    π i.castSucc < π b ∧ π (σ i).castSucc < π b := by
  unfold GoodF at hf
  by_cases hA : i ∈ A
  · rw [if_pos hA] at hf
    exact ⟨lt_trans hf.1 (hf.2 b hb), hf.2 b hb⟩
  · rw [if_neg hA] at hf
    by_cases hB : i ∈ B
    · rw [if_pos hB] at hf
      exact ⟨hf.2 b hb, lt_trans hf.1 (hf.2 b hb)⟩
    · rw [if_neg hB] at hf
      have hfix : σ i = i := hs.2.2.2 i hA hB
      exact ⟨hf b hb, by rw [hfix]; exact hf b hb⟩

private lemma goodW_le_worstFirm {n : ℕ} {A B : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hs : IsSplitDerangement A B σ) {w : Fin (n + 1) → Equiv.Perm (Fin n)}
    (hw : GoodW A B σ w) (k : Fin n) :
    w k.castSucc k ≤ w k.castSucc (worstFirm B σ k) ∧
      w k.castSucc (σ.symm k) ≤ w k.castSucc (worstFirm B σ k) := by
  unfold worstFirm
  by_cases hB : k ∈ B
  · rw [if_pos hB]
    exact ⟨le_of_lt (hw.2 k hB), le_rfl⟩
  · rw [if_neg hB]
    by_cases hA : k ∈ A
    · exact ⟨le_rfl, le_of_lt (hw.1 k hA)⟩
    · rw [isSplitDerangement_symm_eq hs hA hB]
      exact ⟨le_rfl, le_rfl⟩

private lemma goodPair_imp_isStable {n : ℕ} {A B : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hs : IsSplitDerangement A B σ) {p : StableMarriage.Unbalanced.Profile n (n + 1)}
    (hp : GoodPair A B σ p) :
    StableMarriage.Unbalanced.IsStable p (M0 n) ∧
      StableMarriage.Unbalanced.IsStable p (Mperm σ) := by
  constructor
  · intro i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rintro ⟨_, hlt, _⟩
      exact lt_asymm hlt (goodF_lt_Bpair hs (hp.2 i) (mem_insert_self _ _)).1
    · rintro ⟨hne, hlt_f, hlt_w⟩
      have hki : k ≠ i := fun heq ↦ hne (congrArg Fin.castSucc heq.symm)
      have hwk : p.workerRank k.castSucc i < p.workerRank k.castSucc k := hlt_w k rfl
      by_cases hkσ : k = σ i
      · subst hkσ
        have hiAB : i ∈ A ∪ B := (isSplitDerangement_ne_iff hs i).mp hki
        rcases mem_union.mp hiAB with hA | hB
        · have hf := hp.2 i
          unfold GoodF at hf; rw [if_pos hA] at hf
          exact lt_asymm hlt_f hf.1
        · have hσB : σ i ∈ B := (hs.2.2.1 i hB).1
          have hwB := hp.1.2 (σ i) hσB
          rw [Equiv.symm_apply_apply] at hwB
          exact lt_asymm hwk hwB
      · have hlt_worst :
            p.workerRank k.castSucc i < p.workerRank k.castSucc (worstFirm B σ k) :=
          lt_of_lt_of_le hwk (goodW_le_worstFirm hs hp.1 k).1
        have hmem : k.castSucc ∈ Bpair B σ p.workerRank i :=
          mem_insert_of_mem (mem_image.mpr ⟨k, mem_filter.mpr
            ⟨mem_erase.mpr ⟨hkσ, mem_erase.mpr ⟨hki, mem_univ k⟩⟩, hlt_worst⟩, rfl⟩)
        exact lt_asymm hlt_f (goodF_lt_Bpair hs (hp.2 i) hmem).1
  · intro i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rintro ⟨_, hlt, _⟩
      exact lt_asymm hlt (goodF_lt_Bpair hs (hp.2 i) (mem_insert_self _ _)).2
    · rintro ⟨hne, hlt_f, hlt_w⟩
      have hkσ : k ≠ σ i := fun heq ↦ hne (congrArg Fin.castSucc heq.symm)
      have hwk : p.workerRank k.castSucc i < p.workerRank k.castSucc (σ.symm k) :=
        hlt_w (σ.symm k) (by simp [Mperm, M0])
      by_cases hki : k = i
      · rcases hki with rfl
        have hiAB : k ∈ A ∪ B := (isSplitDerangement_ne_iff hs k).mp hkσ.symm
        rcases mem_union.mp hiAB with hA | hB
        · exact lt_asymm hwk (hp.1.1 k hA)
        · have hf := hp.2 k
          unfold GoodF at hf
          have hnotA : k ∉ A := Finset.disjoint_right.mp hs.1 hB
          rw [if_neg hnotA, if_pos hB] at hf
          exact lt_asymm hlt_f hf.1
      · have hlt_worst :
            p.workerRank k.castSucc i < p.workerRank k.castSucc (worstFirm B σ k) :=
          lt_of_lt_of_le hwk (goodW_le_worstFirm hs hp.1 k).2
        have hmem : k.castSucc ∈ Bpair B σ p.workerRank i :=
          mem_insert_of_mem (mem_image.mpr ⟨k, mem_filter.mpr
            ⟨mem_erase.mpr ⟨hkσ, mem_erase.mpr ⟨hki, mem_univ k⟩⟩, hlt_worst⟩, rfl⟩)
        exact lt_asymm hlt_f (goodF_lt_Bpair hs (hp.2 i) hmem).2

private lemma goodPair_disjoint {n : ℕ} {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (hs₁ : IsSplitDerangement A₁ B₁ σ)
    (hs₂ : IsSplitDerangement A₂ B₂ σ) (hne : (A₁, B₁) ≠ (A₂, B₂))
    (p : StableMarriage.Unbalanced.Profile n (n + 1)) :
    ¬ (GoodPair A₁ B₁ σ p ∧ GoodPair A₂ B₂ σ p) := by
  rintro ⟨hp₁, hp₂⟩
  have hunion : A₁ ∪ B₁ = A₂ ∪ B₂ := by
    ext i
    rw [← isSplitDerangement_ne_iff hs₁, ← isSplitDerangement_ne_iff hs₂]
  have hAne : A₁ ≠ A₂ := by
    intro hA
    apply hne
    have hB : B₁ = B₂ := by
      ext i
      constructor
      · intro hi
        have hu : i ∈ A₂ ∪ B₂ := hunion ▸ mem_union_right A₁ hi
        have hnotA : i ∉ A₂ := hA ▸ Finset.disjoint_right.mp hs₁.1 hi
        exact (mem_union.mp hu).resolve_left hnotA
      · intro hi
        have hu : i ∈ A₁ ∪ B₁ := hunion.symm ▸ mem_union_right A₂ hi
        have hnotA : i ∉ A₁ := hA.symm ▸ Finset.disjoint_right.mp hs₂.1 hi
        exact (mem_union.mp hu).resolve_left hnotA
    exact Prod.ext hA hB
  have hcontra : ∀ {X₁ Y₁ X₂ Y₂ : Finset (Fin n)},
      IsSplitDerangement X₁ Y₁ σ → IsSplitDerangement X₂ Y₂ σ →
      GoodPair X₁ Y₁ σ p → GoodPair X₂ Y₂ σ p →
      ∀ i ∈ X₁, i ∉ X₂ → False := by
    intro X₁ Y₁ X₂ Y₂ h1 h2 g1 g2 i hiX1 hiX2
    have hiU : i ∈ X₂ ∪ Y₂ :=
      (isSplitDerangement_ne_iff h2 i).mp ((isSplitDerangement_ne_iff h1 i).mpr
        (mem_union_left Y₁ hiX1))
    have hiY2 : i ∈ Y₂ := (mem_union.mp hiU).resolve_left hiX2
    have hf1 := g1.2 i
    unfold GoodF at hf1; rw [if_pos hiX1] at hf1
    have hf2 := g2.2 i
    unfold GoodF at hf2; rw [if_neg hiX2, if_pos hiY2] at hf2
    exact lt_asymm hf1.1 hf2.1
  by_cases hsub : A₁ ⊆ A₂
  · have hssub : A₁ ⊂ A₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hAne⟩
    obtain ⟨i, hiA2, hiA1⟩ := Finset.exists_of_ssubset hssub
    exact hcontra hs₂ hs₁ hp₂ hp₁ i hiA2 hiA1
  · rw [Finset.not_subset] at hsub
    obtain ⟨i, hiA1, hiA2⟩ := hsub
    exact hcontra hs₁ hs₂ hp₁ hp₂ i hiA1 hiA2

private lemma continuous_A0 {n : ℕ} (j : Fin n) : Continuous (fun x : Fin n → ℝ ↦ A0 x j) := by
  have heq : (fun x : Fin n → ℝ ↦ A0 x j) = fun x ↦
      (∑ τ : Equiv.Perm (Fin n), ∏ i ∈ Finset.univ.erase j, if τ i < τ j then 1 - x i else 1) /
        (n.factorial : ℝ) := by
    ext x; exact (worker_expectation_unmoved j x).symm
  rw [heq]
  refine Continuous.div_const (continuous_finsetSum _ fun τ _ ↦
    continuous_finsetProd _ fun i _ ↦ ?_) _
  split_ifs
  · exact continuous_const.sub (continuous_apply i)
  · exact continuous_const

private lemma continuous_A1 {n : ℕ} (j : Fin n) : Continuous (fun x : Fin n → ℝ ↦ A1 x j) := by
  have heq : (fun x : Fin n → ℝ ↦ A1 x j) = fun x ↦
      ∑ T ∈ (Finset.univ.erase j).powerset,
        (∏ i ∈ T, (-x i)) * ∫ t in (0 : ℝ)..1, t ^ (T.card + 1) := by
    ext x
    unfold A1
    have hpoly : ∀ t : ℝ,
        t * ∏ i ∈ Finset.univ.erase j, (1 - x i * t) =
          ∑ T ∈ (Finset.univ.erase j).powerset, (∏ i ∈ T, (-x i)) * t ^ (T.card + 1) := by
      intro t
      have h1 : ∀ i ∈ Finset.univ.erase j, 1 - x i * t = (-x i * t) + 1 := fun i _ ↦ by ring
      rw [Finset.prod_congr rfl h1, Finset.prod_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, pow_succ']
      ring
    simp_rw [hpoly]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun T _ ↦ ?_
      exact intervalIntegral.integral_const_mul _ _
    · intro T _
      exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  rw [heq]
  exact continuous_finsetSum _ fun T _ ↦
    (continuous_finsetProd _ fun i _ ↦ (continuous_apply i).neg).mul continuous_const

open Classical in
private lemma prob_goodPair_ge_Jval {n : ℕ} {A B : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} (hs : IsSplitDerangement A B σ) :
    Jval (A ∪ B) ≤
      (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
          (fun p ↦ GoodPair A B σ p)).card : ℝ) /
        (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) := by
  classical
  have hcard_sum :
      (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
          (fun p ↦ GoodPair A B σ p)).card : ℝ) =
        ∑ p : StableMarriage.Unbalanced.Profile n (n + 1),
          if GoodPair A B σ p then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [hcard_sum, sum_profile, card_profile]
  have hBpair_not_i : ∀ w i, i.castSucc ∉ Bpair B σ w i := by
    intro w i hmem
    rcases mem_insert.mp hmem with hlast | himg
    · exact Fin.castSucc_ne_last i hlast
    · rcases mem_image.mp himg with ⟨j, hj, hjeq⟩
      have hji : j = i := Fin.castSucc_injective n hjeq
      exact (mem_erase.mp (mem_of_mem_erase (mem_filter.mp hj).1)).1 hji
  have hBpair_not_σ : ∀ w i, (σ i).castSucc ∉ Bpair B σ w i := by
    intro w i hmem
    rcases mem_insert.mp hmem with hlast | himg
    · exact Fin.castSucc_ne_last (σ i) hlast
    · rcases mem_image.mp himg with ⟨j, hj, hjeq⟩
      have hjσ : j = σ i := Fin.castSucc_injective n hjeq
      exact (mem_erase.mp (mem_filter.mp hj).1).1 hjσ
  have hBpair_card : ∀ w i,
      (Bpair B σ w i).card =
        1 + (((Finset.univ.erase i).erase (σ i)).filter
          (fun j ↦ w j.castSucc i < w j.castSucc (worstFirm B σ j))).card := by
    intro w i
    unfold Bpair
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
    · omega
    · intro hmem
      rcases mem_image.mp hmem with ⟨j, _, hj⟩
      exact Fin.castSucc_ne_last j hj
  have hinner : ∀ w : Fin (n + 1) → Equiv.Perm (Fin n),
      (∑ r : Fin n → Equiv.Perm (Fin (n + 1)),
          if GoodPair A B σ ⟨r, w⟩ then (1 : ℝ) else 0) /
        (((n + 1).factorial : ℝ) ^ n) =
      (if GoodW A B σ w then (1 : ℝ) else 0) *
        ∫ x in unitCube n,
          (∏ i ∈ A ∪ B, x i) * (∏ i : Fin n, (1 - x i)) *
            ∏ j : Fin n, ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j),
              if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1 := by
    intro w
    by_cases hw : GoodW A B σ w
    · rw [if_pos hw, one_mul]
      have hfact_r :
          (∑ r : Fin n → Equiv.Perm (Fin (n + 1)),
              if GoodPair A B σ ⟨r, w⟩ then (1 : ℝ) else 0) =
            ∏ i : Fin n,
              (((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
                (fun π ↦ GoodF A B σ w i π)).card : ℝ) := by
        have hterm : ∀ r : Fin n → Equiv.Perm (Fin (n + 1)),
            (if GoodPair A B σ ⟨r, w⟩ then (1 : ℝ) else 0) =
              ∏ i : Fin n, if GoodF A B σ w i (r i) then (1 : ℝ) else 0 := by
          intro r
          by_cases h : ∀ i, GoodF A B σ w i (r i)
          · rw [if_pos ⟨hw, h⟩]
            exact (Finset.prod_eq_one fun i _ ↦ if_pos (h i)).symm
          · rw [if_neg (fun hp ↦ h hp.2)]
            push Not at h
            rcases h with ⟨i, hi⟩
            symm
            exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)
        simp_rw [hterm]
        symm
        have hci : ∀ i : Fin n,
            (((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
                (fun π ↦ GoodF A B σ w i π)).card : ℝ) =
              ∑ π : Equiv.Perm (Fin (n + 1)), if GoodF A B σ w i π then (1 : ℝ) else 0 :=
          fun i ↦ by simp [Finset.sum_boole]
        simp_rw [hci]
        exact Fintype.prod_sum _
      rw [hfact_r]
      have hpow : (((n + 1).factorial : ℝ) ^ n) =
          ∏ _i : Fin n, ((n + 1).factorial : ℝ) := by simp
      rw [hpow, ← Finset.prod_div_distrib]
      have hstep :
          ∏ i : Fin n,
              (((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
                (fun π ↦ GoodF A B σ w i π)).card : ℝ) / ((n + 1).factorial : ℝ) =
            ∏ i : Fin n, ∫ t in (0 : ℝ)..1,
              (if i ∈ A ∪ B then t else 1) * (1 - t) ^ (Bpair B σ w i).card := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hA : i ∈ A
        · have hiU : i ∈ A ∪ B := mem_union_left B hA
          simp only [hiU, ↓reduceIte]
          have hne : i.castSucc ≠ (σ i).castSucc :=
            fun h ↦ (hs.2.1 i hA).2 (Fin.castSucc_injective n h).symm
          have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
              (fun π ↦ GoodF A B σ w i π) =
              Finset.univ.filter (fun π ↦ π i.castSucc < π (σ i).castSucc ∧
                ∀ b ∈ Bpair B σ w i, π (σ i).castSucc < π b) := by
            ext π; simp [GoodF, hA]
          rw [hfilt, card_perm_lt_lt_finset hne (Bpair B σ w i) (hBpair_not_i w i)
            (hBpair_not_σ w i), integral_mul_one_sub_pow]
        · by_cases hB : i ∈ B
          · have hiU : i ∈ A ∪ B := mem_union_right A hB
            simp only [hiU, ↓reduceIte]
            have hne : (σ i).castSucc ≠ i.castSucc :=
              fun h ↦ (hs.2.2.1 i hB).2 (Fin.castSucc_injective n h)
            have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
                (fun π ↦ GoodF A B σ w i π) =
                Finset.univ.filter (fun π ↦ π (σ i).castSucc < π i.castSucc ∧
                  ∀ b ∈ Bpair B σ w i, π i.castSucc < π b) := by
              ext π; simp [GoodF, hA, hB]
            rw [hfilt, card_perm_lt_lt_finset hne (Bpair B σ w i) (hBpair_not_σ w i)
              (hBpair_not_i w i), integral_mul_one_sub_pow]
          · have hiU : i ∉ A ∪ B := by simp [hA, hB]
            simp only [hiU, ↓reduceIte, one_mul]
            have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
                (fun π ↦ GoodF A B σ w i π) =
                Finset.univ.filter (fun π ↦ ∀ b ∈ Bpair B σ w i, π i.castSucc < π b) := by
              ext π; simp [GoodF, hA, hB]
            rw [hfilt, card_perm_lt_finset i.castSucc (Bpair B σ w i) (hBpair_not_i w i),
              integral_one_sub_pow]
      rw [hstep, ← integral_unitCube_prod (fun i t ↦
        (if i ∈ A ∪ B then t else 1) * (1 - t) ^ (Bpair B σ w i).card)]
      congr 1; ext x
      rw [Finset.prod_mul_distrib]
      have hprod_D : (∏ i : Fin n, if i ∈ A ∪ B then x i else 1) = ∏ i ∈ A ∪ B, x i := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
        ext i; simp
      rw [hprod_D, mul_assoc]
      congr 1
      have hpow_i : ∀ i : Fin n,
          (1 - x i) ^ (Bpair B σ w i).card =
            (1 - x i) * ∏ j ∈ (Finset.univ.erase i).erase (σ i),
              if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1 := by
        intro i
        rw [hBpair_card w i, pow_add, pow_one, Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.prod_const]
      simp_rw [hpow_i]
      rw [Finset.prod_mul_distrib]
      congr 1
      have h1 : ∀ i : Fin n,
          (∏ j ∈ (Finset.univ.erase i).erase (σ i),
              if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1) =
            ∏ j : Fin n, if j ≠ i ∧ j ≠ σ i then
              (if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1)
            else 1 := by
        intro i; symm
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
        ext j; simp [and_comm]
      have h2 : ∀ j : Fin n,
          (∏ i ∈ (Finset.univ.erase j).erase (σ.symm j),
              if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1) =
            ∏ i : Fin n, if j ≠ i ∧ j ≠ σ i then
              (if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1)
            else 1 := by
        intro j; symm
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
        constructor
        · rintro ⟨hji, hjσ⟩
          exact ⟨fun heq ↦ hjσ (by rw [heq, Equiv.apply_symm_apply]), hji.symm⟩
        · rintro ⟨hiσ, hij⟩
          exact ⟨hij.symm, fun heq ↦ hiσ (by rw [heq, Equiv.symm_apply_apply])⟩
      simp_rw [h1, h2]
      exact Finset.prod_comm
    · rw [if_neg hw, zero_mul]
      have hzero : ∀ r : Fin n → Equiv.Perm (Fin (n + 1)),
          (if GoodPair A B σ ⟨r, w⟩ then (1 : ℝ) else 0) = 0 :=
        fun r ↦ if_neg (fun hp ↦ hw hp.1)
      simp_rw [hzero]
      simp
  have hcast :
      (((n + 1).factorial ^ n * n.factorial ^ (n + 1) : ℕ) : ℝ) =
        (((n + 1).factorial : ℝ) ^ n) * ((n.factorial : ℝ) ^ (n + 1)) := by
    push_cast; rfl
  rw [hcast, ← div_div, Finset.sum_div]
  simp_rw [hinner]
  have hmul_int : ∀ w : Fin (n + 1) → Equiv.Perm (Fin n),
      (if GoodW A B σ w then (1 : ℝ) else 0) *
        (∫ x in unitCube n,
          (∏ i ∈ A ∪ B, x i) * (∏ i : Fin n, (1 - x i)) *
            ∏ j : Fin n, ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j),
              if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1) =
      ∫ x in unitCube n,
        (if GoodW A B σ w then (1 : ℝ) else 0) *
          ((∏ i ∈ A ∪ B, x i) * (∏ i : Fin n, (1 - x i)) *
            ∏ j : Fin n, ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j),
              if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1) := by
    intro w; rw [← integral_const_mul]
  simp_rw [hmul_int]
  rw [← integral_finsetSum]
  · rw [← integral_div]
    unfold Jval
    refine setIntegral_mono_on ?_ ?_ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) ?_
    · refine integrableOn_unitCube_of_continuous ?_
      refine Continuous.mul (Continuous.mul (continuous_finsetProd _ fun i _ ↦ continuous_apply i)
        (continuous_finsetProd _ fun i _ ↦ continuous_const.sub (continuous_apply i))) ?_
      refine continuous_finsetProd _ fun j _ ↦ ?_
      split_ifs
      · exact continuous_A1 j
      · exact continuous_A0 j
    · refine Integrable.div_const ?_ _
      refine integrable_finsetSum _ fun w _ ↦ integrableOn_unitCube_of_continuous ?_
      refine continuous_const.mul (Continuous.mul
        (Continuous.mul (continuous_finsetProd _ fun i _ ↦ continuous_apply i)
          (continuous_finsetProd _ fun i _ ↦ continuous_const.sub (continuous_apply i))) ?_)
      refine continuous_finsetProd _ fun j _ ↦ continuous_finsetProd _ fun i _ ↦ ?_
      split_ifs
      · exact continuous_const.sub (continuous_apply i)
      · exact continuous_const
    · intro x hx
      have hx01 : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 := fun i ↦ hx i (Set.mem_univ i)
      let g : Fin n → Equiv.Perm (Fin n) → ℝ := fun j τ ↦
        (if j ∈ A then (if τ (σ.symm j) < τ j then (1 : ℝ) else 0)
         else if j ∈ B then (if τ j < τ (σ.symm j) then (1 : ℝ) else 0)
         else 1) *
        ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j),
          if τ i < τ (worstFirm B σ j) then 1 - x i else 1
      have hterm_w : ∀ w : Fin (n + 1) → Equiv.Perm (Fin n),
          (if GoodW A B σ w then (1 : ℝ) else 0) *
            ((∏ i ∈ A ∪ B, x i) * (∏ i : Fin n, (1 - x i)) *
              ∏ j : Fin n, ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j),
                if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1) =
          (∏ i ∈ A ∪ B, x i) * (∏ i : Fin n, (1 - x i)) *
            ∏ j : Fin n, g j (w j.castSucc) := by
        intro w
        have hind : (if GoodW A B σ w then (1 : ℝ) else 0) =
            ∏ j : Fin n,
              if j ∈ A then (if w j.castSucc (σ.symm j) < w j.castSucc j then (1 : ℝ) else 0)
              else if j ∈ B then
                (if w j.castSucc j < w j.castSucc (σ.symm j) then (1 : ℝ) else 0)
              else 1 := by
          by_cases hw : GoodW A B σ w
          · rw [if_pos hw]
            symm
            refine Finset.prod_eq_one fun j _ ↦ ?_
            by_cases hA : j ∈ A
            · rw [if_pos hA, if_pos (hw.1 j hA)]
            · rw [if_neg hA]
              by_cases hB : j ∈ B
              · rw [if_pos hB, if_pos (hw.2 j hB)]
              · rw [if_neg hB]
          · rw [if_neg hw]
            unfold GoodW at hw
            push Not at hw
            symm
            by_cases hA : ∃ j ∈ A, ¬ w j.castSucc (σ.symm j) < w j.castSucc j
            · rcases hA with ⟨j, hjA, hnot⟩
              exact Finset.prod_eq_zero (mem_univ j) (by rw [if_pos hjA, if_neg hnot])
            · push Not at hA
              rcases hw hA with ⟨j, hjB, hnot⟩
              have hjnotA : j ∉ A := Finset.disjoint_right.mp hs.1 hjB
              exact Finset.prod_eq_zero (mem_univ j)
                (by rw [if_neg hjnotA, if_pos hjB, if_neg (not_lt.mpr hnot)])
        rw [hind]
        have hpm : (∏ j : Fin n, g j (w j.castSucc)) =
            (∏ j : Fin n,
              if j ∈ A then (if w j.castSucc (σ.symm j) < w j.castSucc j then (1 : ℝ) else 0)
              else if j ∈ B then
                (if w j.castSucc j < w j.castSucc (σ.symm j) then (1 : ℝ) else 0)
              else 1) *
            (∏ j : Fin n, ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j),
              if w j.castSucc i < w j.castSucc (worstFirm B σ j) then 1 - x i else 1) :=
          Finset.prod_mul_distrib
        rw [hpm]; ring
      simp_rw [hterm_w]
      rw [← Finset.mul_sum, mul_div_assoc]
      have hsplit :
          (∏ j : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
              Fin.lastCases (1 : ℝ) (fun k ↦ g k τ) j) =
            ∑ w : Fin (n + 1) → Equiv.Perm (Fin n), ∏ j : Fin n, g j (w j.castSucc) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Fin.prod_univ_castSucc]; simp
      rw [← hsplit, Fin.prod_univ_castSucc]
      have hlast : (∑ _τ : Equiv.Perm (Fin n), (1 : ℝ)) = (n.factorial : ℝ) := by
        simp [Fintype.card_perm]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, hlast, pow_succ]
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [mul_div_mul_right _ _ hnf]
      have hpow_n : ((n.factorial : ℝ) ^ n) = ∏ _k : Fin n, (n.factorial : ℝ) := by simp
      rw [hpow_n, ← Finset.prod_div_distrib]
      unfold integrandJ
      refine mul_le_mul_of_nonneg_left ?_ ?_
      · refine Finset.prod_le_prod₀ ?_ ?_
        · intro j _
          split_ifs
          · refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
            refine mul_nonneg ht.1 (Finset.prod_nonneg fun i _ ↦ ?_)
            have := hx01 i; nlinarith [ht.1, ht.2]
          · refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
            refine Finset.prod_nonneg fun i _ ↦ ?_
            have := hx01 i; nlinarith [ht.1, ht.2]
        · intro j _
          by_cases hA : j ∈ A
          · rw [if_pos (mem_union_left B hA)]
            have hnotB : j ∉ B := Finset.disjoint_left.mp hs.1 hA
            have hne : σ.symm j ≠ j := isSplitDerangement_symm_ne_of_A hs hA
            have hsum_eq : (∑ τ : Equiv.Perm (Fin n), g j τ) / (n.factorial : ℝ) =
                ∫ t in (0 : ℝ)..1,
                  t * ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j), (1 - x i * t) := by
              rw [← worker_expectation_moved hne x]
              congr 1
              refine Finset.sum_congr rfl fun τ _ ↦ ?_
              simp [g, hA, worstFirm, hnotB]
            rw [hsum_eq]
            unfold A1
            refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun t ht ↦ ?_
            · exact continuous_id.mul (continuous_finsetProd _ fun i _ ↦
                continuous_const.sub (continuous_const.mul continuous_id)) |>.intervalIntegrable _ _
            · exact continuous_id.mul (continuous_finsetProd _ fun i _ ↦
                continuous_const.sub (continuous_const.mul continuous_id)) |>.intervalIntegrable _ _
            · refine mul_le_mul_of_nonneg_left ?_ ht.1
              have hmem : σ.symm j ∈ Finset.univ.erase j := mem_erase.mpr ⟨hne, mem_univ _⟩
              rw [← Finset.mul_prod_erase _ _ hmem]
              have hfac : 1 - x (σ.symm j) * t ≤ 1 := by
                have := (hx01 (σ.symm j)).1; nlinarith [ht.1]
              have hprod_nn : 0 ≤ ∏ i ∈ (Finset.univ.erase j).erase (σ.symm j), (1 - x i * t) :=
                Finset.prod_nonneg fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2]
              nlinarith
          · by_cases hB : j ∈ B
            · rw [if_pos (mem_union_right A hB)]
              have hne : j ≠ σ.symm j := (isSplitDerangement_symm_ne_of_B hs hB).symm
              have hsum_eq : (∑ τ : Equiv.Perm (Fin n), g j τ) / (n.factorial : ℝ) =
                  ∫ t in (0 : ℝ)..1,
                    t * ∏ i ∈ (Finset.univ.erase (σ.symm j)).erase j, (1 - x i * t) := by
                rw [← worker_expectation_moved hne x]
                congr 1
                refine Finset.sum_congr rfl fun τ _ ↦ ?_
                simp only [g, hA, ↓reduceIte, hB, worstFirm]
                split_ifs <;> simp [Finset.erase_right_comm]
              rw [hsum_eq]
              unfold A1
              refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun t ht ↦ ?_
              · exact continuous_id.mul (continuous_finsetProd _ fun i _ ↦
                  continuous_const.sub (continuous_const.mul continuous_id))
                    |>.intervalIntegrable _ _
              · exact continuous_id.mul (continuous_finsetProd _ fun i _ ↦
                  continuous_const.sub (continuous_const.mul continuous_id))
                    |>.intervalIntegrable _ _
              · refine mul_le_mul_of_nonneg_left ?_ ht.1
                have hmem : σ.symm j ∈ Finset.univ.erase j :=
                  mem_erase.mpr ⟨hne.symm, mem_univ _⟩
                rw [← Finset.mul_prod_erase _ _ hmem, Finset.erase_right_comm]
                have hfac : 1 - x (σ.symm j) * t ≤ 1 := by
                  have := (hx01 (σ.symm j)).1; nlinarith [ht.1]
                have hprod_nn :
                    0 ≤ ∏ i ∈ (Finset.univ.erase (σ.symm j)).erase j, (1 - x i * t) :=
                  Finset.prod_nonneg fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2]
                nlinarith
            · have hnotU : j ∉ A ∪ B := by simp [hA, hB]
              rw [if_neg hnotU]
              have hfix : σ.symm j = j := isSplitDerangement_symm_eq hs hA hB
              have hsum_eq : (∑ τ : Equiv.Perm (Fin n), g j τ) / (n.factorial : ℝ) = A0 x j := by
                unfold A0
                rw [← worker_expectation_unmoved j x]
                congr 1
                refine Finset.sum_congr rfl fun τ _ ↦ ?_
                simp only [g, hA, hB, ↓reduceIte, one_mul, worstFirm, hfix]
                congr 1
                exact Finset.erase_idem
              rw [hsum_eq]
      · exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ le_of_lt (hx01 i).1)
          (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hx01 i).2)
  · intro w _
    refine integrableOn_unitCube_of_continuous ?_
    refine continuous_const.mul (Continuous.mul
      (Continuous.mul (continuous_finsetProd _ fun i _ ↦ continuous_apply i)
        (continuous_finsetProd _ fun i _ ↦ continuous_const.sub (continuous_apply i))) ?_)
    refine continuous_finsetProd _ fun j _ ↦ continuous_finsetProd _ fun i _ ↦ ?_
    split_ifs
    · exact continuous_const.sub (continuous_apply i)
    · exact continuous_const

open Classical in
private lemma card_splitDerangements {n : ℕ} (A B : Finset (Fin n)) (hdisj : Disjoint A B) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ ↦ IsSplitDerangement A B σ)).card =
      numDerangements A.card * numDerangements B.card := by
  classical
  have h1 : Fintype.card (derangements {i : Fin n // i ∈ A}) = numDerangements A.card := by
    rw [card_derangements_eq_numDerangements, Fintype.card_coe]
  have h2 : Fintype.card (derangements {i : Fin n // i ∈ B}) = numDerangements B.card := by
    rw [card_derangements_eq_numDerangements, Fintype.card_coe]
  rw [← h1, ← h2, ← Fintype.card_prod]
  let S := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ ↦ IsSplitDerangement A B σ)
  change S.card = _
  rw [← Fintype.card_coe S]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨σ, hσ⟩ ↦
        have hs : IsSplitDerangement A B σ := (mem_filter.mp hσ).2
        (⟨⟨fun x ↦ ⟨σ x.1, (hs.2.1 x.1 x.2).1⟩,
           fun x ↦ ⟨σ.symm x.1, (isSplitDerangement_symm_mem_A_iff hs x.1).mpr x.2⟩,
           fun x ↦ Subtype.ext (σ.symm_apply_apply x.1),
           fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)⟩,
          fun x h ↦ (hs.2.1 x.1 x.2).2 (congrArg Subtype.val h)⟩,
         ⟨⟨fun x ↦ ⟨σ x.1, (hs.2.2.1 x.1 x.2).1⟩,
           fun x ↦ ⟨σ.symm x.1, (isSplitDerangement_symm_mem_B_iff hs x.1).mpr x.2⟩,
           fun x ↦ Subtype.ext (σ.symm_apply_apply x.1),
           fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)⟩,
          fun x h ↦ (hs.2.2.1 x.1 x.2).2 (congrArg Subtype.val h)⟩)
      invFun := fun ⟨⟨σA, hσA⟩, ⟨σB, hσB⟩⟩ ↦
        let e : Equiv.Perm (Fin n) :=
          { toFun := fun i ↦ if hA : i ∈ A then (σA ⟨i, hA⟩).1
                             else if hB : i ∈ B then (σB ⟨i, hB⟩).1 else i
            invFun := fun i ↦ if hA : i ∈ A then (σA.symm ⟨i, hA⟩).1
                              else if hB : i ∈ B then (σB.symm ⟨i, hB⟩).1 else i
            left_inv := fun i ↦ by
              by_cases hA : i ∈ A
              · simp [hA, (σA ⟨i, hA⟩).2]
              · by_cases hB : i ∈ B
                · have hnotA : (σB ⟨i, hB⟩).1 ∉ A :=
                    Finset.disjoint_right.mp hdisj (σB ⟨i, hB⟩).2
                  simp [hA, hB, hnotA, (σB ⟨i, hB⟩).2]
                · simp [hA, hB]
            right_inv := fun i ↦ by
              by_cases hA : i ∈ A
              · simp [hA, (σA.symm ⟨i, hA⟩).2]
              · by_cases hB : i ∈ B
                · have hnotA : (σB.symm ⟨i, hB⟩).1 ∉ A :=
                    Finset.disjoint_right.mp hdisj (σB.symm ⟨i, hB⟩).2
                  simp [hA, hB, hnotA, (σB.symm ⟨i, hB⟩).2]
                · simp [hA, hB] }
        ⟨e, mem_filter.mpr ⟨mem_univ e, hdisj,
          fun i hi ↦ ⟨by simp [e, hi, (σA ⟨i, hi⟩).2],
            fun heq ↦ hσA ⟨i, hi⟩ (Subtype.ext (by simpa [e, hi] using heq))⟩,
          fun i hi ↦
            have hnotA : i ∉ A := Finset.disjoint_right.mp hdisj hi
            ⟨by simp [e, hnotA, hi, (σB ⟨i, hi⟩).2],
             fun heq ↦ hσB ⟨i, hi⟩ (Subtype.ext (by simpa [e, hnotA, hi] using heq))⟩,
          fun i hA hB ↦ by simp [e, hA, hB]⟩⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        have hs : IsSplitDerangement A B σ := (mem_filter.mp hσ).2
        apply Subtype.ext; ext i
        by_cases hA : i ∈ A
        · simp [hA]
        · by_cases hB : i ∈ B
          · simp [hA, hB]
          · simp [hA, hB, hs.2.2.2 i hA hB]
      right_inv := fun ⟨⟨σA, hσA⟩, ⟨σB, hσB⟩⟩ ↦ by
        apply Prod.ext
        · apply Subtype.ext; ext ⟨i, hi⟩; simp
        · apply Subtype.ext; ext ⟨i, hi⟩
          have hnotA : i ∉ A := Finset.disjoint_right.mp hdisj hi
          simp [hnotA] }

open Classical in
private lemma card_stable_pair_eq_M0 {n : ℕ}
    (μ : StableMarriage.Unbalanced.Matching n (n + 1)) (σ : Equiv.Perm (Fin n)) :
    ∀ e : Equiv.Perm (Fin (n + 1)), μ = (M0 n).trans e.toEmbedding →
      ((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
        (fun p ↦ StableMarriage.Unbalanced.IsStable p μ ∧
          StableMarriage.Unbalanced.IsStable p ((Mperm σ).trans e.toEmbedding))).card =
      ((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
        (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n) ∧
          StableMarriage.Unbalanced.IsStable p (Mperm σ))).card := by
  intro e rfl
  refine Finset.card_bij (fun p _ ↦ (relabelWorkers e).symm p) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨(isStable_relabelWorkers e ((relabelWorkers e).symm p) (M0 n)).mp (by simpa using hp.1),
      (isStable_relabelWorkers e ((relabelWorkers e).symm p) (Mperm σ)).mp (by simpa using hp.2)⟩
  · intro p₁ _ p₂ _ h; exact (relabelWorkers e).symm.injective h
  · intro p hp
    refine ⟨relabelWorkers e p, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨(isStable_relabelWorkers e p (M0 n)).mpr hp.1,
      (isStable_relabelWorkers e p (Mperm σ)).mpr hp.2⟩

open Classical in
private lemma secondMomentNumStableMatchings_ge_sum (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ D : Finset (Fin n), D.card ≤ 2 * (Nat.sqrt n / 4) → f D.card ≤ Jval D) :
    ((n + 1).factorial : ℝ) *
      ∑ a ∈ Finset.Icc 2 (Nat.sqrt n / 4),
        ∑ b ∈ Finset.Icc 2 (Nat.sqrt n / 4),
          ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
            (numDerangements a : ℝ) * (numDerangements b : ℝ)) * f (a + b) ≤
      StableMarriage.Unbalanced.secondMomentNumStableMatchings n (n + 1) := by
  classical
  rw [StableMarriage.Unbalanced.secondMomentNumStableMatchings, integral_uniformProfile]
  have hsum2 :
      ∑ p : StableMarriage.Unbalanced.Profile n (n + 1),
          (StableMarriage.Unbalanced.numStableMatchings p : ℝ) ^ 2 =
        ∑ μ : StableMarriage.Unbalanced.Matching n (n + 1),
          ∑ ν : StableMarriage.Unbalanced.Matching n (n + 1),
            (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
              (fun p ↦ StableMarriage.Unbalanced.IsStable p μ ∧
                StableMarriage.Unbalanced.IsStable p ν)).card : ℝ) := by
    have hsq : ∀ p : StableMarriage.Unbalanced.Profile n (n + 1),
        (StableMarriage.Unbalanced.numStableMatchings p : ℝ) ^ 2 =
          ∑ μ : StableMarriage.Unbalanced.Matching n (n + 1),
            ∑ ν : StableMarriage.Unbalanced.Matching n (n + 1),
              if StableMarriage.Unbalanced.IsStable p μ ∧
                StableMarriage.Unbalanced.IsStable p ν then (1 : ℝ) else 0 := by
      intro p
      have hnum : (StableMarriage.Unbalanced.numStableMatchings p : ℝ) =
          ∑ μ : StableMarriage.Unbalanced.Matching n (n + 1),
            if StableMarriage.Unbalanced.IsStable p μ then (1 : ℝ) else 0 := by
        simp only [StableMarriage.Unbalanced.numStableMatchings, Fintype.card_subtype,
          Finset.sum_boole]
      rw [sq, hnum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      split_ifs <;> simp_all
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp [Finset.sum_boole]
  rw [hsum2, Finset.sum_div]
  have hper_μ : ∀ μ : StableMarriage.Unbalanced.Matching n (n + 1),
      ∑ σ : Equiv.Perm (Fin n),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n) ∧
              StableMarriage.Unbalanced.IsStable p (Mperm σ))).card : ℝ) /
            (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) ≤
        (∑ ν : StableMarriage.Unbalanced.Matching n (n + 1),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ StableMarriage.Unbalanced.IsStable p μ ∧
              StableMarriage.Unbalanced.IsStable p ν)).card : ℝ)) /
            (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) := by
    intro μ
    obtain ⟨e, he⟩ := exists_perm_comp_M0 μ
    rw [Finset.sum_div]
    refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s :=
      Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ (Mperm σ).trans e.toEmbedding))
      (fun ν ↦ by positivity))
    rw [Finset.sum_image]
    · refine le_of_eq (Finset.sum_congr rfl fun σ _ ↦ ?_)
      rw [card_stable_pair_eq_M0 μ σ e he.symm]
    · intro σ₁ _ σ₂ _ h
      apply Equiv.ext; intro i
      have hi := congrFun (congrArg DFunLike.coe h) i
      exact Fin.castSucc_injective n (e.injective hi)
  have hstep1 :
      ((n + 1).factorial : ℝ) *
        ∑ σ : Equiv.Perm (Fin n),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n) ∧
              StableMarriage.Unbalanced.IsStable p (Mperm σ))).card : ℝ) /
            (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) ≤
      ∑ μ : StableMarriage.Unbalanced.Matching n (n + 1),
        (∑ ν : StableMarriage.Unbalanced.Matching n (n + 1),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ StableMarriage.Unbalanced.IsStable p μ ∧
              StableMarriage.Unbalanced.IsStable p ν)).card : ℝ)) /
            (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) := by
    calc ((n + 1).factorial : ℝ) * _
        = ∑ _μ : StableMarriage.Unbalanced.Matching n (n + 1),
            ∑ σ : Equiv.Perm (Fin n),
              (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
                (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n) ∧
                  StableMarriage.Unbalanced.IsStable p (Mperm σ))).card : ℝ) /
                (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_matching_succ]
      _ ≤ _ := Finset.sum_le_sum fun μ _ ↦ hper_μ μ
  refine le_trans ?_ hstep1
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let pairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (Finset.Icc 2 (Nat.sqrt n / 4)).biUnion fun a ↦
      (Finset.Icc 2 (Nat.sqrt n / 4)).biUnion fun b ↦
        (Finset.univ.powersetCard a).biUnion fun A ↦
          ((Finset.univ \ A).powersetCard b).image fun B ↦ (A, B)
  have hσ_lb : ∀ σ : Equiv.Perm (Fin n),
      ∑ ab ∈ pairs.filter (fun ab ↦ IsSplitDerangement ab.1 ab.2 σ),
        (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
          (fun p ↦ GoodPair ab.1 ab.2 σ p)).card : ℝ) /
          (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) ≤
      (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
        (fun p ↦ StableMarriage.Unbalanced.IsStable p (M0 n) ∧
          StableMarriage.Unbalanced.IsStable p (Mperm σ))).card : ℝ) /
        (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) := by
    intro σ
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_cast
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun p hp ↦ ?_
      rcases Finset.mem_biUnion.mp hp with ⟨ab, hab, hpab⟩
      rw [mem_filter] at hab hpab ⊢
      exact ⟨mem_univ p, goodPair_imp_isStable hab.2 hpab.2⟩
    · intro ab₁ hab₁ ab₂ hab₂ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact goodPair_disjoint (mem_filter.mp hab₁).2 (mem_filter.mp hab₂).2 hne p
        ⟨(mem_filter.mp hp1).2, (mem_filter.mp hp2).2⟩
  refine le_trans ?_ (Finset.sum_le_sum fun σ _ ↦ hσ_lb σ)
  have hswap_ab :
      (∑ σ : Equiv.Perm (Fin n),
        ∑ ab ∈ pairs.filter (fun ab ↦ IsSplitDerangement ab.1 ab.2 σ),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ GoodPair ab.1 ab.2 σ p)).card : ℝ) /
            (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ)) =
      ∑ ab ∈ pairs,
        ∑ σ ∈ Finset.univ.filter (fun σ ↦ IsSplitDerangement ab.1 ab.2 σ),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ GoodPair ab.1 ab.2 σ p)).card : ℝ) /
            (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap_ab]
  have hpairs_lb :
      ∑ ab ∈ pairs,
        (numDerangements ab.1.card : ℝ) * (numDerangements ab.2.card : ℝ) *
          f (ab.1.card + ab.2.card) ≤
      ∑ ab ∈ pairs,
        ∑ σ ∈ Finset.univ.filter (fun σ ↦ IsSplitDerangement ab.1 ab.2 σ),
          (((Finset.univ : Finset (StableMarriage.Unbalanced.Profile n (n + 1))).filter
            (fun p ↦ GoodPair ab.1 ab.2 σ p)).card : ℝ) /
            (Fintype.card (StableMarriage.Unbalanced.Profile n (n + 1)) : ℝ) := by
    refine Finset.sum_le_sum fun ab hab ↦ ?_
    have hab_props : Disjoint ab.1 ab.2 ∧ ab.1.card + ab.2.card ≤ 2 * (Nat.sqrt n / 4) := by
      rcases Finset.mem_biUnion.mp hab with ⟨a, ha, hab⟩
      rcases Finset.mem_biUnion.mp hab with ⟨b, hb, hab⟩
      rcases Finset.mem_biUnion.mp hab with ⟨A, hA, hab⟩
      rcases mem_image.mp hab with ⟨B, hB, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [Finset.mem_powersetCard] at hA hB
      rw [Finset.mem_Icc] at ha hb
      refine ⟨Finset.disjoint_left.mpr fun x hxA hxB ↦ (mem_sdiff.mp (hB.1 hxB)).2 hxA, by omega⟩
    have hcard_u : (ab.1 ∪ ab.2).card = ab.1.card + ab.2.card :=
      Finset.card_union_of_disjoint hab_props.1
    have hJ : f (ab.1.card + ab.2.card) ≤ Jval (ab.1 ∪ ab.2) :=
      hcard_u ▸ hf (ab.1 ∪ ab.2) (hcard_u.symm ▸ hab_props.2)
    calc (numDerangements ab.1.card : ℝ) * (numDerangements ab.2.card : ℝ) *
            f (ab.1.card + ab.2.card)
        = (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun σ ↦ IsSplitDerangement ab.1 ab.2 σ)).card : ℝ) * f (ab.1.card + ab.2.card) := by
          rw [card_splitDerangements ab.1 ab.2 hab_props.1]; push_cast; rfl
      _ = ∑ _σ ∈ Finset.univ.filter (fun σ ↦ IsSplitDerangement ab.1 ab.2 σ),
            f (ab.1.card + ab.2.card) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun σ hσ ↦
          le_trans hJ (prob_goodPair_ge_Jval (mem_filter.mp hσ).2)
  refine le_trans ?_ hpairs_lb
  refine le_of_eq ?_
  symm
  dsimp only [pairs]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Finset.sum_biUnion]
      · have hconstA : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
            ∑ ab ∈ ((Finset.univ \ A).powersetCard b).image (fun B ↦ (A, B)),
              (numDerangements ab.1.card : ℝ) * (numDerangements ab.2.card : ℝ) *
                f (ab.1.card + ab.2.card) =
            ((n - a).choose b : ℝ) *
              ((numDerangements a : ℝ) * (numDerangements b : ℝ) * f (a + b)) := by
          intro A hA
          rw [Finset.sum_image (fun B₁ _ B₂ _ h ↦ (Prod.mk.inj h).2)]
          have hAc : A.card = a := (Finset.mem_powersetCard.mp hA).2
          have hterm : ∀ B ∈ (Finset.univ \ A).powersetCard b,
              (numDerangements A.card : ℝ) * (numDerangements B.card : ℝ) *
                f (A.card + B.card) =
              (numDerangements a : ℝ) * (numDerangements b : ℝ) * f (a + b) := by
            intro B hB
            rw [hAc, (Finset.mem_powersetCard.mp hB).2]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
            Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
            Finset.card_univ, Fintype.card_fin, hAc]
        rw [Finset.sum_congr rfl hconstA, Finset.sum_const, nsmul_eq_mul,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        ring
      · intro A₁ _ A₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro ab h1 h2
        rcases mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    · intro b₁ _ b₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro ab h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨A₁, _, h1⟩
      rcases mem_image.mp h1 with ⟨B₁, hB1, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨A₂, _, h2⟩
      rcases mem_image.mp h2 with ⟨B₂, hB2, heq⟩
      have hBeq : B₂ = B₁ := (Prod.mk.inj heq).2
      have hb1 : B₁.card = b₁ := (Finset.mem_powersetCard.mp hB1).2
      have hb2 : B₂.card = b₂ := (Finset.mem_powersetCard.mp hB2).2
      exact hne (by rw [← hb1, ← hBeq, hb2])
  · intro a₁ _ a₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro ab h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1⟩
    rcases Finset.mem_biUnion.mp h1 with ⟨A₁, hA1, h1⟩
    rcases mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨A₂, hA2, h2⟩
    rcases mem_image.mp h2 with ⟨_, _, heq⟩
    have hAeq : A₂ = A₁ := (Prod.mk.inj heq).1
    have ha1 : A₁.card = a₁ := (Finset.mem_powersetCard.mp hA1).2
    have ha2 : A₂.card = a₂ := (Finset.mem_powersetCard.mp hA2).2
    exact hne (by rw [← ha1, ← hAeq, ha2])

/- ### Module 4: First Moment Upper Bound -/

private lemma prod_A0_le {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ unitCube n) :
    ∏ j : Fin n, A0 x j ≤
      Real.exp 3 * ((1 - Real.exp (-(∑ i, x i))) / (∑ i, x i)) ^ n := by
  have hx01 : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 := fun i ↦ hx i (Set.mem_univ i)
  let s : ℝ := ∑ i : Fin n, x i
  have hs_pos : 0 < s := by
    have h0 : 0 < x ⟨0, hn⟩ := (hx01 ⟨0, hn⟩).1
    have hle : x ⟨0, hn⟩ ≤ s :=
      Finset.single_le_sum (f := x) (fun i _ ↦ le_of_lt (hx01 i).1) (mem_univ _)
    linarith
  let F : ℝ := (1 - Real.exp (-s)) / s
  have hF_nn : 0 ≤ F := by
    have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact div_nonneg (by linarith) (le_of_lt hs_pos)
  have hA0_le : ∀ j : Fin n,
      A0 x j ≤ (if x j ≤ s / 2 then 1 else Real.exp 1) * F * Real.exp (2 * x j / s) := by
    intro j
    have hsub_sum : ∑ i ∈ Finset.univ.erase j, x i = s - x j := by
      have h := Finset.add_sum_erase Finset.univ x (mem_univ j)
      linarith
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∏ i ∈ Finset.univ.erase j, (1 - x i * t) ≤ Real.exp (-(s - x j) * t) := by
      intro t ht
      have h1 : ∏ i ∈ Finset.univ.erase j, (1 - x i * t) ≤
          ∏ i ∈ Finset.univ.erase j, Real.exp (-(x i * t)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2])
          (fun i _ ↦ one_sub_le_exp_neg (x i * t))
      refine h1.trans (le_of_eq ?_)
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, hsub_sum]
      ring_nf
    have hA0_exp : A0 x j ≤ ∫ t in (0 : ℝ)..1, Real.exp (-(s - x j) * t) := by
      unfold A0
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ hpt
      · exact (continuous_finsetProd _ fun i _ ↦
          continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _
      · exact (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).intervalIntegrable _ _
    by_cases hhalf : x j ≤ s / 2
    · rw [if_pos hhalf, one_mul]
      have hsj_pos : 0 < s - x j := by linarith
      rw [integral_exp_neg_mul hsj_pos] at hA0_exp
      refine hA0_exp.trans ?_
      have hexp_le : Real.exp (-s) ≤ Real.exp (-(s - x j)) :=
        Real.exp_le_exp.mpr (by linarith [(hx01 j).1])
      have hnum_le : 1 - Real.exp (-(s - x j)) ≤ 1 - Real.exp (-s) := by linarith
      have hdiv1 : (1 - Real.exp (-(s - x j))) / (s - x j) ≤ (1 - Real.exp (-s)) / (s - x j) :=
        div_le_div_of_nonneg_right hnum_le (le_of_lt hsj_pos)
      refine hdiv1.trans ?_
      have hratio : (1 - Real.exp (-s)) / (s - x j) = F * (s / (s - x j)) := by
        dsimp only [F]; field_simp [hs_pos.ne', hsj_pos.ne']
      rw [hratio]
      refine mul_le_mul_of_nonneg_left ?_ hF_nn
      have hfrac : s / (s - x j) ≤ 1 + 2 * x j / s := by
        have h1 : s / (s - x j) = 1 + x j / (s - x j) := by
          field_simp [hsj_pos.ne']; ring
        rw [h1]
        have h2 : x j / (s - x j) ≤ x j / (s / 2) :=
          div_le_div_of_nonneg_left (le_of_lt (hx01 j).1) (by linarith) (by linarith)
        have h3 : x j / (s / 2) = 2 * x j / s := by field_simp [hs_pos.ne']
        linarith
      exact hfrac.trans (by linarith [Real.add_one_le_exp (2 * x j / s)])
    · rw [if_neg hhalf]
      have hA0_e : A0 x j ≤ Real.exp 1 * F := by
        refine hA0_exp.trans ?_
        have hle_int : ∫ t in (0 : ℝ)..1, Real.exp (-(s - x j) * t) ≤
            ∫ t in (0 : ℝ)..1, Real.exp 1 * Real.exp (-s * t) := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun t ht ↦ ?_
          · exact (Real.continuous_exp.comp
              (continuous_const.mul continuous_id)).intervalIntegrable _ _
          · exact (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).intervalIntegrable _ _
          · rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have := (hx01 j).2; nlinarith [ht.1, ht.2]
        refine hle_int.trans (le_of_eq ?_)
        rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul hs_pos]
      have hexp_ge1 : 1 ≤ Real.exp (2 * x j / s) :=
        Real.one_le_exp (div_nonneg (by linarith [(hx01 j).1]) (le_of_lt hs_pos))
      have hnn : 0 ≤ Real.exp 1 * F := by positivity
      nlinarith
  have hprod_le : ∏ j : Fin n, A0 x j ≤
      ∏ j : Fin n, ((if x j ≤ s / 2 then 1 else Real.exp 1) * F * Real.exp (2 * x j / s)) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ hA0_le j)
    unfold A0
    exact intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
      Finset.prod_nonneg fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2]
  refine hprod_le.trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  have hsum_exp : ∑ j : Fin n, 2 * x j / s = 2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
    change 2 * s / s = 2
    field_simp [hs_pos.ne']
  rw [hsum_exp]
  have hbig_card : ((Finset.univ : Finset (Fin n)).filter (fun j ↦ ¬ x j ≤ s / 2)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
    by_contra hne
    have h1 : s / 2 < x j₁ := not_le.mp (mem_filter.mp hj₁).2
    have h2 : s / 2 < x j₂ := not_le.mp (mem_filter.mp hj₂).2
    have hpair : x j₁ + x j₂ ≤ s := by
      have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ le_of_lt (hx01 i).1)
      rwa [Finset.sum_pair hne] at hle
    linarith
  have hprod_e : (∏ j : Fin n, if x j ≤ s / 2 then (1 : ℝ) else Real.exp 1) ≤ Real.exp 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hge1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    calc (Real.exp 1) ^ ((Finset.univ : Finset (Fin n)).filter (fun j ↦ ¬ x j ≤ s / 2)).card
        ≤ (Real.exp 1) ^ 1 := pow_le_pow_right₀ hge1 hbig_card
      _ = Real.exp 1 := pow_one _
  have h3 : Real.exp 1 * Real.exp 2 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
  have hFpow_nn : 0 ≤ F ^ n := pow_nonneg hF_nn n
  have he2_nn : 0 ≤ Real.exp 2 := le_of_lt (Real.exp_pos 2)
  change (∏ j : Fin n, if x j ≤ s / 2 then (1 : ℝ) else Real.exp 1) * F ^ n * Real.exp 2 ≤
    Real.exp 3 * F ^ n
  calc (∏ j : Fin n, if x j ≤ s / 2 then (1 : ℝ) else Real.exp 1) * F ^ n * Real.exp 2
      ≤ Real.exp 1 * F ^ n * Real.exp 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_e hFpow_nn) he2_nn
    _ = (Real.exp 1 * Real.exp 2) * F ^ n := by ring
    _ = Real.exp 3 * F ^ n := by rw [h3]

private lemma lintegral_Ioi_exp_mul_one_sub_pow_le (n : ℕ) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n) ≤
      ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) := by
  let g : ℝ → ENNReal := fun s ↦ ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n)
  have hsup : ∀ s : ℝ, Set.indicator (Set.Ioi (0 : ℝ)) g s =
      ⨆ k : ℕ, Set.indicator (Set.Ioc (0 : ℝ) (k : ℝ)) g s := by
    intro s
    by_cases hs : s ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hs]
      refine le_antisymm ?_ ?_
      · obtain ⟨k, hk⟩ := exists_nat_ge s
        refine le_iSup_of_le k ?_
        rw [Set.indicator_of_mem (show s ∈ Set.Ioc (0 : ℝ) (k : ℝ) from ⟨hs, hk⟩)]
      · refine iSup_le fun k ↦ ?_
        by_cases hsk : s ≤ (k : ℝ)
        · rw [Set.indicator_of_mem (show s ∈ Set.Ioc (0 : ℝ) (k : ℝ) from ⟨hs, hsk⟩)]
        · rw [Set.indicator_of_notMem (fun h ↦ hsk h.2)]; exact bot_le
    · rw [Set.indicator_of_notMem hs]
      symm
      refine eq_bot_iff.mpr (iSup_le fun k ↦ ?_)
      rw [Set.indicator_of_notMem (fun h ↦ hs h.1)]
      exact le_rfl
  rw [← lintegral_indicator measurableSet_Ioi]
  have hsup_fn : Set.indicator (Set.Ioi (0 : ℝ)) g =
      fun s ↦ ⨆ k : ℕ, Set.indicator (Set.Ioc (0 : ℝ) (k : ℝ)) g s := funext hsup
  rw [hsup_fn, lintegral_iSup]
  · refine iSup_le fun k ↦ ?_
    rw [lintegral_indicator measurableSet_Ioc]
    have hnn : ∀ s ∈ Set.Ioc (0 : ℝ) (k : ℝ),
        0 ≤ Real.exp (-s) * (1 - Real.exp (-s)) ^ n := by
      intro s hs
      have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (by linarith) n)
    have hint : IntegrableOn (fun s ↦ Real.exp (-s) * (1 - Real.exp (-s)) ^ n)
        (Set.Ioc (0 : ℝ) (k : ℝ)) volume :=
      ((Real.continuous_exp.comp continuous_neg).mul
        ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow n)).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg k)]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (k : ℝ),
        HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-s)) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
          (Real.exp (-s) * (1 - Real.exp (-s)) ^ n) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-s)) s := by
        have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-s)) s := by
          simpa using (hasDerivAt_neg s).exp
        exact ((hasDerivAt_const s (1 : ℝ)).sub he).congr_deriv (by ring)
      have h2 := ((h1.pow (n + 1)).div_const ((n + 1 : ℕ) : ℝ))
      refine h2.congr_deriv ?_
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      push_cast; field_simp [hne]
    have hint_iv : IntervalIntegrable
        (fun s ↦ Real.exp (-s) * (1 - Real.exp (-s)) ^ n) volume 0 (k : ℝ) :=
      ((Real.continuous_exp.comp continuous_neg).mul
        ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow n)).intervalIntegrable
        _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
    simp only [neg_zero, Real.exp_zero, sub_self, zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hle1 : 1 - Real.exp (-(k : ℝ)) ≤ 1 := by linarith [Real.exp_pos (-(k : ℝ))]
    have hge0 : 0 ≤ 1 - Real.exp (-(k : ℝ)) := by
      have : Real.exp (-(k : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    exact pow_le_one₀ hge0 hle1
  · intro k
    refine Measurable.indicator ?_ measurableSet_Ioc
    exact ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).mul
      ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow n)).measurable
  · intro k₁ k₂ hk s
    dsimp only
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) (k₁ : ℝ)
    · have hs2 : s ∈ Set.Ioc (0 : ℝ) (k₂ : ℝ) :=
        ⟨hs.1, hs.2.trans (Nat.cast_le.mpr hk)⟩
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs2]
    · rw [Set.indicator_of_notMem hs]; exact bot_le

private lemma Jval_empty_le {n : ℕ} (hn : 2 ≤ n) :
    Jval (∅ : Finset (Fin n)) ≤
      Real.exp 3 / ((n - 1).factorial : ℝ) *
        (2 / (((n + 1 : ℕ) : ℝ) * Real.log n) +
          Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) := by
  have hn1 : 1 ≤ n := by omega
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hnn_J : ∀ x ∈ unitCube n, 0 ≤ integrandJ (∅ : Finset (Fin n)) x := by
    intro x hx
    have hx01 : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 := fun i ↦ hx i (Set.mem_univ i)
    unfold integrandJ
    simp only [Finset.prod_empty, one_mul, Finset.notMem_empty, ↓reduceIte]
    refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hx01 i).2)
      (Finset.prod_nonneg fun j _ ↦ ?_)
    unfold A0
    exact intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
      Finset.prod_nonneg fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2]
  have hint_J : IntegrableOn (integrandJ (∅ : Finset (Fin n))) (unitCube n) volume := by
    refine integrableOn_unitCube_of_continuous ?_
    unfold integrandJ
    simp only [Finset.prod_empty, one_mul, Finset.notMem_empty, ↓reduceIte]
    exact (continuous_finsetProd _ fun i _ ↦ continuous_const.sub (continuous_apply i)).mul
      (continuous_finsetProd _ fun j _ ↦ continuous_A0 j)
  let g : ℝ → ENNReal := fun s ↦ ENNReal.ofReal (Real.exp (-s) * ((1 - Real.exp (-s)) / s) ^ n)
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.mul
      (((measurable_const.sub (Real.continuous_exp.comp continuous_neg).measurable).div
        measurable_id).pow_const n))
  have hofReal_le : ENNReal.ofReal (Jval (∅ : Finset (Fin n))) ≤
      ENNReal.ofReal (Real.exp 3 / ((n - 1).factorial : ℝ)) *
        ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s) := by
    unfold Jval
    rw [ofReal_integral_eq_lintegral_ofReal hint_J
      (ae_restrict_of_forall_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hnn_J)]
    have hpt : ∀ x ∈ unitCube n,
        ENNReal.ofReal (integrandJ (∅ : Finset (Fin n)) x) ≤
          ENNReal.ofReal (Real.exp 3) * g (∑ i, x i) := by
      intro x hx
      have hx01 : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 := fun i ↦ hx i (Set.mem_univ i)
      rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos 3))]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold integrandJ
      simp only [Finset.prod_empty, one_mul, Finset.notMem_empty, ↓reduceIte]
      have h1 : ∏ i : Fin n, (1 - x i) ≤ Real.exp (-(∑ i : Fin n, x i)) := by
        calc ∏ i : Fin n, (1 - x i)
            ≤ ∏ i : Fin n, Real.exp (-x i) :=
              Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hx01 i).2)
                (fun i _ ↦ one_sub_le_exp_neg (x i))
          _ = Real.exp (-(∑ i : Fin n, x i)) := by
              rw [← Real.exp_sum, Finset.sum_neg_distrib]
      have h2 := prod_A0_le hn1 hx
      have hA_nn : 0 ≤ ∏ j : Fin n, A0 x j :=
        Finset.prod_nonneg fun j _ ↦ intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
          Finset.prod_nonneg fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2]
      have hmul := mul_le_mul h1 h2 hA_nn (le_of_lt (Real.exp_pos _))
      linarith
    have hstep1 : ∫⁻ x in unitCube n, ENNReal.ofReal (integrandJ (∅ : Finset (Fin n)) x) ≤
        ENNReal.ofReal (Real.exp 3) * ∫⁻ x in unitCube n, g (∑ i, x i) := by
      have hm : Measurable (fun x : Fin n → ℝ ↦ g (∑ i, x i)) :=
        hg_meas.comp (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
      rw [← lintegral_const_mul _ hm]
      exact setLIntegral_mono' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hpt
    have hsub : unitCube n ⊆ posOrthant n := fun x hx i _ ↦ (hx i (Set.mem_univ i)).1
    have hstep2 : ∫⁻ x in unitCube n, g (∑ i, x i) ≤
        ∫⁻ x in posOrthant n, g (∑ i, x i) * ∏ _i : Fin n, ENNReal.ofReal (x _i ^ 0) := by
      have hprod1 : ∀ x : Fin n → ℝ,
          g (∑ i, x i) * ∏ _i : Fin n, ENNReal.ofReal (x _i ^ 0) = g (∑ i, x i) := by
        intro x; simp
      simp_rw [hprod1]
      exact lintegral_mono_set hsub
    have horth := lintegral_posOrthant_sum_mul_pow hn1 (fun _ : Fin n ↦ 0) hg_meas
    simp only [Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at horth
    calc ∫⁻ x in unitCube n, ENNReal.ofReal (integrandJ (∅ : Finset (Fin n)) x)
        ≤ ENNReal.ofReal (Real.exp 3) *
            ∫⁻ x in posOrthant n, g (∑ i, x i) * ∏ i : Fin n, ENNReal.ofReal (x i ^ 0) :=
          hstep1.trans (mul_le_mul_right hstep2 _)
      _ = ENNReal.ofReal (Real.exp 3) *
            (ENNReal.ofReal (1 / ((n - 1).factorial : ℝ)) *
              ∫⁻ s in Set.Ioi (0 : ℝ), g s * ENNReal.ofReal (s ^ (n - 1))) := by
          rw [horth]
      _ = ENNReal.ofReal (Real.exp 3 / ((n - 1).factorial : ℝ)) *
            ∫⁻ s in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos 3)), mul_one_div]
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          have hs_pos : 0 < s := hs
          dsimp only [g]
          have hnn1 : 0 ≤ Real.exp (-s) * ((1 - Real.exp (-s)) / s) ^ n := by
            have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            exact mul_nonneg (le_of_lt (Real.exp_pos _))
              (pow_nonneg (div_nonneg (by linarith) (le_of_lt hs_pos)) n)
          rw [← ENNReal.ofReal_mul hnn1]
          congr 1
          rw [div_pow, mul_assoc]
          have hpow : s ^ n = s ^ (n - 1) * s := by
            conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
          rw [hpow]
          field_simp [hs_pos.ne']
  let c : ℝ := Real.log n / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) c ∪ Set.Ioi c := by
    ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hs; by_cases hsc : s ≤ c; exact Or.inl ⟨hs, hsc⟩; exact Or.inr (lt_of_not_ge hsc)
    · rintro (⟨hs, _⟩ | hsc); exact hs; exact lt_trans hc_pos hsc
  have h1d :
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s) ≤
        ENNReal.ofReal (2 / (((n + 1 : ℕ) : ℝ) * Real.log n) +
          Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) := by
    rw [hsplit_set]
    refine (lintegral_union_le _ _ _).trans ?_
    have hlow :
        ∫⁻ s in Set.Ioc (0 : ℝ) c,
            ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s) ≤
          ENNReal.ofReal (Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) := by
      have hexpc : Real.exp (-c) = 1 / Real.sqrt n := by
        have hsq : Real.exp c ^ 2 = (n : ℝ) := by
          rw [← Real.exp_nat_mul]; dsimp only [c]; ring_nf
          exact Real.exp_log (by positivity)
        have hsqrt : Real.exp c = Real.sqrt n := by
          rw [← hsq, Real.sqrt_sq (le_of_lt (Real.exp_pos c))]
        rw [Real.exp_neg, hsqrt, one_div]
      have hpt_low : ∀ s ∈ Set.Ioc (0 : ℝ) c,
          ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s) ≤
            ENNReal.ofReal (Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) *
              ENNReal.ofReal (Real.exp (-s)) := by
        intro s hs
        rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_split : (1 - Real.exp (-s)) ^ n =
            (1 - Real.exp (-s)) * (1 - Real.exp (-s)) ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
        have h1 : (1 - Real.exp (-s)) / s ≤ 1 := by
          rw [div_le_one hs.1]; linarith [one_sub_le_exp_neg s]
        have h2 : 1 - Real.exp (-s) ≤ Real.exp (-(1 / Real.sqrt n)) := by
          have hexp_le : Real.exp (-c) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith [hs.2])
          rw [hexpc] at hexp_le
          linarith [one_sub_le_exp_neg (1 / Real.sqrt n)]
        have hnn_base : 0 ≤ 1 - Real.exp (-s) := by
          have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
          linarith
        have h3 : (1 - Real.exp (-s)) ^ (n - 1) ≤
            Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)) := by
          calc (1 - Real.exp (-s)) ^ (n - 1)
              ≤ (Real.exp (-(1 / Real.sqrt n))) ^ (n - 1) := pow_le_pow_left₀ hnn_base h2 _
            _ = Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
        have hrew : Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s =
            ((1 - Real.exp (-s)) / s) * (1 - Real.exp (-s)) ^ (n - 1) * Real.exp (-s) := by
          rw [hpow_split]; ring
        rw [hrew]
        have h4 : ((1 - Real.exp (-s)) / s) * (1 - Real.exp (-s)) ^ (n - 1) ≤
            1 * Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)) :=
          mul_le_mul h1 h3 (pow_nonneg hnn_base _) zero_le_one
        have he_nn : 0 ≤ Real.exp (-s) := le_of_lt (Real.exp_pos _)
        nlinarith
      calc ∫⁻ s in Set.Ioc (0 : ℝ) c,
              ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s)
          ≤ ENNReal.ofReal (Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) *
              ∫⁻ s in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (Real.exp (-s)) := by
            have hm : Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s))) :=
              ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_neg).measurable
            rw [← lintegral_const_mul _ hm]
            exact setLIntegral_mono' measurableSet_Ioc hpt_low
        _ ≤ ENNReal.ofReal (Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) * ENNReal.ofReal 1 := by
            refine mul_le_mul_right ?_ _
            have hint_e : IntegrableOn (fun s ↦ Real.exp (-s)) (Set.Ioc (0 : ℝ) c) volume :=
              (Real.continuous_exp.comp continuous_neg).integrableOn_Ioc
            rw [← ofReal_integral_eq_lintegral_ofReal hint_e
              (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ le_of_lt (Real.exp_pos _))]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← intervalIntegral.integral_of_le (le_of_lt hc_pos)]
            have hd : ∀ s ∈ Set.uIcc (0 : ℝ) c,
                HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-s)) s := by
              intro s _
              exact ((hasDerivAt_neg s).exp.neg).congr_deriv (by ring)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
            simp only [neg_zero, Real.exp_zero, sub_neg_eq_add]
            linarith [Real.exp_pos (-c)]
        _ = ENNReal.ofReal (Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) := by simp
    have hhigh :
        ∫⁻ s in Set.Ioi c, ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s) ≤
          ENNReal.ofReal (2 / (((n + 1 : ℕ) : ℝ) * Real.log n)) := by
      have hpt_high : ∀ s ∈ Set.Ioi c,
          ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s) ≤
            ENNReal.ofReal (2 / Real.log n) *
              ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n) := by
        intro s hs
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hs_pos : 0 < s := lt_trans hc_pos hs
        have hinv : 1 / s ≤ 2 / Real.log n := by
          have : 1 / s ≤ 1 / c := one_div_le_one_div_of_le hc_pos (le_of_lt hs)
          have heq : 1 / c = 2 / Real.log n := by dsimp only [c]; field_simp [hlog_pos.ne']
          linarith
        have hnn : 0 ≤ Real.exp (-s) * (1 - Real.exp (-s)) ^ n := by
          have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          exact mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (by linarith) n)
        calc Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s
            = (1 / s) * (Real.exp (-s) * (1 - Real.exp (-s)) ^ n) := by ring
          _ ≤ (2 / Real.log n) * (Real.exp (-s) * (1 - Real.exp (-s)) ^ n) :=
              mul_le_mul_of_nonneg_right hinv hnn
      calc ∫⁻ s in Set.Ioi c, ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s)
          ≤ ENNReal.ofReal (2 / Real.log n) *
              ∫⁻ s in Set.Ioi c, ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n) := by
            have hm : Measurable (fun s : ℝ ↦
                ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n)) :=
              ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).mul
                ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow n)).measurable
            rw [← lintegral_const_mul _ hm]
            exact setLIntegral_mono' measurableSet_Ioi hpt_high
        _ ≤ ENNReal.ofReal (2 / Real.log n) *
              ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n) :=
            mul_le_mul_right (lintegral_mono_set (Set.Ioi_subset_Ioi (le_of_lt hc_pos))) _
        _ ≤ ENNReal.ofReal (2 / Real.log n) * ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_right (lintegral_Ioi_exp_mul_one_sub_pow_le n) _
        _ = ENNReal.ofReal (2 / (((n + 1 : ℕ) : ℝ) * Real.log n)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    calc (∫⁻ s in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s)) +
          (∫⁻ s in Set.Ioi c, ENNReal.ofReal (Real.exp (-s) * (1 - Real.exp (-s)) ^ n / s))
        ≤ ENNReal.ofReal (Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) +
            ENNReal.ofReal (2 / (((n + 1 : ℕ) : ℝ) * Real.log n)) := add_le_add hlow hhigh
      _ = ENNReal.ofReal (2 / (((n + 1 : ℕ) : ℝ) * Real.log n) +
            Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
  have hfinal := hofReal_le.trans (mul_le_mul_right h1d _)
  rw [← ENNReal.ofReal_mul (by positivity)] at hfinal
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfinal

private lemma eventually_expectedNumStableMatchings_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      StableMarriage.Unbalanced.expectedNumStableMatchings n (n + 1) ≤
        C₁ * (n : ℝ) / Real.log n := by
  refine ⟨3 * Real.exp 3, by positivity, ?_⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt n / 2) ^ 4 * Real.exp (-(Real.sqrt n / 2)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt n / 2) Filter.atTop Filter.atTop := by
      have hsqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact hsqrt.atTop_div_const (by norm_num)
    exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp h1
  have hev_small : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.sqrt n / 2) ^ 4 * Real.exp (-(Real.sqrt n / 2)) ≤ (1 / 32 : ℝ) :=
    htend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))
  filter_upwards [Filter.eventually_ge_atTop 4, hev_small] with n hn hsmall
  have hn2 : 2 ≤ n := by omega
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hlog_le_n : Real.log n ≤ n := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n)]
  rw [expectedNumStableMatchings_eq_Jval]
  have hJ := Jval_empty_le hn2
  have hfac_ratio :
      ((n + 1).factorial : ℝ) / ((n - 1).factorial : ℝ) = (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    have h1 : (n + 1).factorial = (n + 1) * n * (n - 1).factorial := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.factorial_succ]
      ring
    rw [h1]
    have hne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [hne]
  have hbound1 :
      ((n + 1).factorial : ℝ) * Jval (∅ : Finset (Fin n)) ≤
        Real.exp 3 * (2 * (n : ℝ) / Real.log n +
          (n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n))) := by
    have hmul := mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ ((n + 1).factorial : ℝ))
    refine hmul.trans (le_of_eq ?_)
    have hrew : ((n + 1).factorial : ℝ) * (Real.exp 3 / ((n - 1).factorial : ℝ)) =
        Real.exp 3 * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      rw [← hfac_ratio]; ring
    rw [← mul_assoc, hrew]
    have hnp1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hnp1, hlog_pos.ne']
  refine hbound1.trans ?_
  have hexp_tail :
      (n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)) ≤ 1 := by
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    have harg : Real.sqrt n / 2 ≤ ((n - 1 : ℕ) : ℝ) / Real.sqrt n := by
      rw [div_le_div_iff₀ (by norm_num) hsqrt_pos, Real.mul_self_sqrt (by positivity)]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hexp_le : Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)) ≤
        Real.exp (-(Real.sqrt n / 2)) := Real.exp_le_exp.mpr (by linarith)
    have hpow4 : (Real.sqrt n / 2) ^ 4 = (n : ℝ) ^ 2 / 16 := by
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      calc (Real.sqrt n / 2) ^ 4 = (Real.sqrt n ^ 2) ^ 2 / 16 := by ring
        _ = (n : ℝ) ^ 2 / 16 := by rw [hsq]
    have hnn_poly : (n : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
      push_cast
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    have he_nn : 0 ≤ Real.exp (-(Real.sqrt n / 2)) := le_of_lt (Real.exp_pos _)
    have h1 : (n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)) ≤
        2 * (n : ℝ) ^ 2 * Real.exp (-(Real.sqrt n / 2)) :=
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right hnn_poly he_nn)
    rw [hpow4] at hsmall
    linarith
  have hone_le : (1 : ℝ) ≤ (n : ℝ) / Real.log n := (one_le_div hlog_pos).mpr hlog_le_n
  have he3_nn : 0 ≤ Real.exp 3 := le_of_lt (Real.exp_pos 3)
  have hsum_le :
      2 * (n : ℝ) / Real.log n +
        (n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)) ≤
      3 * ((n : ℝ) / Real.log n) := by
    have : 2 * (n : ℝ) / Real.log n = 2 * ((n : ℝ) / Real.log n) := by ring
    linarith
  calc Real.exp 3 * (2 * (n : ℝ) / Real.log n +
          (n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) / Real.sqrt n)))
      ≤ Real.exp 3 * (3 * ((n : ℝ) / Real.log n)) := mul_le_mul_of_nonneg_left hsum_le he3_nn
    _ = 3 * Real.exp 3 * (n : ℝ) / Real.log n := by ring

/- ### Module 5: Second Moment Asymptotic Lower Bound -/

private lemma tendsto_log_add_one_div_sqrt :
    Filter.Tendsto (fun n : ℕ ↦ (Real.log n + 1) / Real.sqrt n) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.sqrt_eq_rpow]
  have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds 0) :=
    hlog.comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  ring

private lemma integrandJ_lower_on_omega {n : ℕ} (hn : 300 ≤ n)
    (hL2 : (2 : ℝ) ≤ Real.log n)
    (hrat : (Real.log n + 1) / Real.sqrt n ≤ (1 / 400 : ℝ))
    (D : Finset (Fin n)) (hD : D.card ≤ 2 * (Nat.sqrt n / 4))
    {x : Fin n → ℝ} (hx_pos : x ∈ posOrthant n)
    (hx_sum : ∑ i, x i ∈ Set.Icc (Real.log n) (Real.log n + 1))
    (hx_sq : ∑ i, x i ^ 2 ≤ 16 * (Real.log n + 1) ^ 2 / (n : ℝ)) :
    (Real.exp (-260) / 2 / (n : ℝ)) *
        ((∏ i ∈ D, x i) / (∑ i, x i) ^ (n + D.card)) ≤
      integrandJ D x := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : 1 ≤ n := by omega
  let m : ℕ := D.card
  let L : ℝ := Real.log n
  have hL_pos : 0 < L := by linarith
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt n / 2 := by
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (le_of_lt hn_pos), sq]
      exact_mod_cast Nat.sqrt_le n
    have h3 : (m : ℝ) * 2 ≤ (Nat.sqrt n : ℝ) := by
      have : m * 2 ≤ Nat.sqrt n := by omega
      exact_mod_cast this
    linarith
  have hm_le_n : m ≤ n := by
    have hsq : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    omega
  let lam : ℝ := 16 * (L + 1) ^ 2 / (n : ℝ)
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hlam_le : lam ≤ 1 / 4 := by
    have hrew : lam = 16 * ((L + 1) / Real.sqrt n) ^ 2 := by
      dsimp only [lam]; rw [div_pow, hsqrt_sq]; ring
    rw [hrew]
    have hnn : 0 ≤ (L + 1) / Real.sqrt n := by positivity
    nlinarith [hrat]
  have hx_half : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 / 2 := by
    intro i
    have hpos : 0 < x i := hx_pos i (Set.mem_univ i)
    have hsq_le : x i ^ 2 ≤ 1 / 4 := by
      have hterm : x i ^ 2 ≤ ∑ j : Fin n, x j ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin n ↦ x j ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_univ i)
      linarith [hx_sq, hlam_le]
    exact ⟨hpos, by nlinarith⟩
  let s : ℝ := ∑ i : Fin n, x i
  let Q : ℝ := ∑ i : Fin n, x i ^ 2
  have hsL : L ≤ s := hx_sum.1
  have hsU : s ≤ L + 1 := hx_sum.2
  have hs_pos : 0 < s := by linarith
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hQ_le : Q ≤ lam := hx_sq
  have hprod_1x : Real.exp (-2) / (n : ℝ) ≤ ∏ i : Fin n, (1 - x i) := by
    have h1 : ∏ i : Fin n, Real.exp (-x i - x i ^ 2) ≤ ∏ i : Fin n, (1 - x i) :=
      Finset.prod_le_prod₀ (fun i _ ↦ le_of_lt (Real.exp_pos _))
        (fun i _ ↦ exp_neg_sub_sq_le_one_sub (le_of_lt (hx_half i).1) (hx_half i).2)
    refine le_trans ?_ h1
    rw [← Real.exp_sum]
    have hsum : ∑ i : Fin n, (-x i - x i ^ 2) = -s - Q := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]; rfl
    rw [hsum]
    have hexpL : Real.exp (-L) = 1 / (n : ℝ) := by
      rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
    have h2 : Real.exp (-2) / (n : ℝ) = Real.exp (-(L + 1) - 1) := by
      have : Real.exp (-(L + 1) - 1) = Real.exp (-2) * Real.exp (-L) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this, hexpL]; ring
    rw [h2]
    exact Real.exp_le_exp.mpr (by linarith [hlam_le])
  have hprod_t_lb : ∀ (j : Fin n) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      Real.exp (-s * t) * (1 - Q * t ^ 2) ≤ ∏ i ∈ Finset.univ.erase j, (1 - x i * t) := by
    intro j t ht
    have h1 : ∏ i : Fin n, (1 - x i * t) ≤ ∏ i ∈ Finset.univ.erase j, (1 - x i * t) := by
      rw [← Finset.mul_prod_erase _ _ (mem_univ j)]
      have hfac : 1 - x j * t ≤ 1 := by have := (hx_half j).1; nlinarith [ht.1]
      have hnn : 0 ≤ ∏ i ∈ Finset.univ.erase j, (1 - x i * t) :=
        Finset.prod_nonneg fun i _ ↦ by have := hx_half i; nlinarith [ht.1, ht.2]
      nlinarith
    refine le_trans ?_ h1
    have h2 : ∏ i : Fin n, Real.exp (-(x i * t) - (x i * t) ^ 2) ≤
        ∏ i : Fin n, (1 - x i * t) :=
      Finset.prod_le_prod₀ (fun i _ ↦ le_of_lt (Real.exp_pos _)) fun i _ ↦
        exp_neg_sub_sq_le_one_sub (by have := (hx_half i).1; nlinarith [ht.1])
          (by have := (hx_half i).2; nlinarith [ht.1, ht.2])
    refine le_trans ?_ h2
    rw [← Real.exp_sum]
    have hsum : ∑ i : Fin n, (-(x i * t) - (x i * t) ^ 2) = -s * t + -(Q * t ^ 2) := by
      have hterm : ∀ i : Fin n, -(x i * t) - (x i * t) ^ 2 = -(x i * t) + -(x i ^ 2 * t ^ 2) :=
        fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
      change -(s * t) + -(Q * t ^ 2) = _
      ring
    rw [hsum, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
    linarith [Real.add_one_le_exp (-(Q * t ^ 2))]
  have hexp_s : Real.exp (-s) ≤ 1 / (n : ℝ) := by
    calc Real.exp (-s) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
  have hQ_s2 : Q / s ^ 2 ≤ 64 / (n : ℝ) := by
    have hLs : (L + 1) / L ≤ 2 := by rw [div_le_iff₀ hL_pos]; linarith
    have h1 : Q / s ^ 2 ≤ lam / L ^ 2 :=
      div_le_div₀ (le_of_lt hlam_pos) hQ_le (sq_pos_of_pos hL_pos)
        (sq_le_sq' (by linarith) hsL)
    refine h1.trans ?_
    have h2 : lam / L ^ 2 = 16 * ((L + 1) / L) ^ 2 / (n : ℝ) := by
      dsimp only [lam]; field_simp [hn_pos.ne', hL_pos.ne']
    rw [h2]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
    have hnn : 0 ≤ (L + 1) / L := by positivity
    nlinarith
  have hA0_lb : ∀ j : Fin n, (1 - 129 / (n : ℝ)) / s ≤ A0 x j := by
    intro j
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-s * t) * (1 - Q * t ^ 2))
        volume 0 1 :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))).intervalIntegrable
        _ _
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ ∏ i ∈ Finset.univ.erase j, (1 - x i * t))
        volume 0 1 :=
      (continuous_finsetProd _ fun i _ ↦
        continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hmon : ∫ t in (0 : ℝ)..1, Real.exp (-s * t) * (1 - Q * t ^ 2) ≤ A0 x j :=
      intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 (hprod_t_lb j)
    refine le_trans ?_ hmon
    have hrew : (fun t : ℝ ↦ Real.exp (-s * t) * (1 - Q * t ^ 2)) =
        fun t ↦ Real.exp (-s * t) - Q * (t ^ 2 * Real.exp (-s * t)) := by ext t; ring
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-s * t)) volume 0 1 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ Q * (t ^ 2 * Real.exp (-s * t))) volume 0 1 :=
      (continuous_const.mul ((continuous_id.pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      integral_exp_neg_mul hs_pos]
    have hsq := integral_sq_mul_exp_neg_mul_le hs_pos
    have hstep : (1 - Real.exp (-s)) / s - Q * (2 / s ^ 3) ≤
        (1 - Real.exp (-s)) / s - Q * ∫ t in (0 : ℝ)..1, t ^ 2 * Real.exp (-s * t) := by
      nlinarith
    refine le_trans ?_ hstep
    have hcomb : (1 - Real.exp (-s)) / s - Q * (2 / s ^ 3) =
        (1 - Real.exp (-s) - 2 * (Q / s ^ 2)) / s := by field_simp [hs_pos.ne']
    rw [hcomb]
    have h129 : (1 : ℝ) / (n : ℝ) + 2 * (64 / (n : ℝ)) = 129 / (n : ℝ) := by ring
    exact div_le_div_of_nonneg_right (by linarith only [hexp_s, hQ_s2, h129]) (le_of_lt hs_pos)
  have hA1_lb : ∀ j : Fin n, (1 - 400 * (L + 1) / (n : ℝ)) / s ^ 2 ≤ A1 x j := by
    intro j
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ t * (Real.exp (-s * t) * (1 - Q * t ^ 2)))
        volume 0 1 :=
      (continuous_id.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))))).intervalIntegrable
        _ _
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ t * ∏ i ∈ Finset.univ.erase j, (1 - x i * t))
        volume 0 1 :=
      (continuous_id.mul (continuous_finsetProd _ fun i _ ↦
        continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hmon : ∫ t in (0 : ℝ)..1, t * (Real.exp (-s * t) * (1 - Q * t ^ 2)) ≤ A1 x j :=
      intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun t ht ↦
        mul_le_mul_of_nonneg_left (hprod_t_lb j t ht) ht.1
    refine le_trans ?_ hmon
    have hrew : (fun t : ℝ ↦ t * (Real.exp (-s * t) * (1 - Q * t ^ 2))) =
        fun t ↦ t * Real.exp (-s * t) - Q * (t ^ 3 * Real.exp (-s * t)) := by ext t; ring
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ t * Real.exp (-s * t)) volume 0 1 :=
      (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ Q * (t ^ 3 * Real.exp (-s * t))) volume 0 1 :=
      (continuous_const.mul ((continuous_id.pow 3).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      integral_mul_exp_neg_mul hs_pos]
    have hcube := integral_cube_mul_exp_neg_mul_le hs_pos
    have hstep : (1 - (1 + s) * Real.exp (-s)) / s ^ 2 - Q * (6 / s ^ 4) ≤
        (1 - (1 + s) * Real.exp (-s)) / s ^ 2 -
          Q * ∫ t in (0 : ℝ)..1, t ^ 3 * Real.exp (-s * t) := by
      nlinarith
    refine le_trans ?_ hstep
    have hcomb : (1 - (1 + s) * Real.exp (-s)) / s ^ 2 - Q * (6 / s ^ 4) =
        (1 - (1 + s) * Real.exp (-s) - 6 * (Q / s ^ 2)) / s ^ 2 := by field_simp [hs_pos.ne']
    rw [hcomb]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg s)
    have h1s_exp : (1 + s) * Real.exp (-s) ≤ 2 * (L + 1) / (n : ℝ) := by
      have h1s : 1 + s ≤ 2 * (L + 1) := by linarith only [hsU, hL2]
      have hmul := mul_le_mul h1s hexp_s (le_of_lt (Real.exp_pos _)) (by linarith only [hL2])
      have hmul_eq : 2 * (L + 1) * (1 / (n : ℝ)) = 2 * (L + 1) / (n : ℝ) := by ring
      linarith only [hmul, hmul_eq]
    have h6Q : 6 * (Q / s ^ 2) ≤ 384 * (L + 1) / (n : ℝ) := by
      have h384_eq : 6 * (64 / (n : ℝ)) = 384 / (n : ℝ) := by ring
      have h6le : 6 * (Q / s ^ 2) ≤ 384 / (n : ℝ) := by linarith only [hQ_s2, h384_eq]
      have h384 : 384 / (n : ℝ) ≤ 384 * (L + 1) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hL2]) (le_of_lt hn_pos)
      linarith only [h6le, h384]
    have h400 : 2 * (L + 1) / (n : ℝ) + 384 * (L + 1) / (n : ℝ) ≤ 400 * (L + 1) / (n : ℝ) := by
      have hnn : 0 ≤ (L + 1) / (n : ℝ) := by positivity
      have ha : 2 * (L + 1) / (n : ℝ) + 384 * (L + 1) / (n : ℝ) =
          386 * ((L + 1) / (n : ℝ)) := by ring
      have hb : 400 * (L + 1) / (n : ℝ) = 400 * ((L + 1) / (n : ℝ)) := by ring
      linarith only [hnn, ha, hb]
    linarith only [h1s_exp, h6Q, h400]
  have hA0_prod : Real.exp (-258) / s ^ (n - m) ≤ ∏ j ∈ Finset.univ \ D, A0 x j := by
    have hw_nn : 0 ≤ 129 / (n : ℝ) := by positivity
    have hw_le : 129 / (n : ℝ) ≤ 1 / 2 := by
      have hn300 : (300 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
    have hbase_nn : 0 ≤ (1 - 129 / (n : ℝ)) / s :=
      div_nonneg (by linarith only [hw_le]) (le_of_lt hs_pos)
    have h1 : ∏ _j ∈ Finset.univ \ D, ((1 - 129 / (n : ℝ)) / s) ≤
        ∏ j ∈ Finset.univ \ D, A0 x j :=
      Finset.prod_le_prod₀ (fun _ _ ↦ hbase_nn) (fun j _ ↦ hA0_lb j)
    refine le_trans ?_ h1
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ, Fintype.card_fin, div_pow]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg (le_of_lt hs_pos) _)
    have hbase_ge : Real.exp (-258 / (n : ℝ)) ≤ 1 - 129 / (n : ℝ) := by
      have h2 := exp_neg_sub_sq_le_one_sub hw_nn hw_le
      refine le_trans ?_ h2
      refine Real.exp_le_exp.mpr ?_
      have hsq : (129 / (n : ℝ)) ^ 2 ≤ 129 / (n : ℝ) := by nlinarith only [hw_le, hw_nn]
      have h2x : -258 / (n : ℝ) = -2 * (129 / (n : ℝ)) := by ring
      linarith only [hsq, h2x]
    calc Real.exp (-258) = Real.exp (-258 / (n : ℝ)) ^ n := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne']
      _ ≤ (1 - 129 / (n : ℝ)) ^ n :=
          pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hbase_ge n
      _ ≤ (1 - 129 / (n : ℝ)) ^ (n - m) :=
          pow_le_pow_of_le_one (by linarith only [hw_le]) (by linarith only [hw_nn])
            (Nat.sub_le n m)
  have hA1_prod : (1 / 2 : ℝ) / s ^ (2 * m) ≤ ∏ j ∈ D, A1 x j := by
    have hw_le : 400 * (L + 1) / (n : ℝ) ≤ 1 := by
      have h1 : 400 * (L + 1) / (n : ℝ) = 400 * ((L + 1) / Real.sqrt n) / Real.sqrt n := by
        have : 400 * ((L + 1) / Real.sqrt n) / Real.sqrt n =
            400 * (L + 1) / Real.sqrt n ^ 2 := by ring
        rw [this, hsqrt_sq]
      rw [h1]
      have hsqrt1 : 1 ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hn_pos)]
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      rw [div_le_one hsqrt_pos]
      linarith [hrat]
    have hbase_nn : 0 ≤ (1 - 400 * (L + 1) / (n : ℝ)) / s ^ 2 :=
      div_nonneg (by linarith) (sq_nonneg s)
    have h1 : ∏ _j ∈ D, ((1 - 400 * (L + 1) / (n : ℝ)) / s ^ 2) ≤ ∏ j ∈ D, A1 x j :=
      Finset.prod_le_prod₀ (fun _ _ ↦ hbase_nn) (fun j _ ↦ hA1_lb j)
    refine le_trans ?_ h1
    rw [Finset.prod_const, div_pow, ← pow_mul]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg (le_of_lt hs_pos) _)
    have hber := one_sub_mul_le_pow hw_le m
    refine le_trans ?_ hber
    have hm_err : (m : ℝ) * (400 * (L + 1) / (n : ℝ)) ≤ 1 / 2 := by
      calc (m : ℝ) * (400 * (L + 1) / (n : ℝ))
          ≤ (Real.sqrt n / 2) * (400 * (L + 1) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hm_le_sqrt (by positivity)
        _ = 200 * ((L + 1) / Real.sqrt n) := by
            field_simp [hsqrt_pos.ne', hn_pos.ne']
            rw [hsqrt_sq]; ring
        _ ≤ 1 / 2 := by linarith [hrat]
    linarith
  have hprod_A : Real.exp (-258) / 2 / s ^ (n + m) ≤
      ∏ j : Fin n, if j ∈ D then A1 x j else A0 x j := by
    have hsplit_prod :
        (∏ j : Fin n, if j ∈ D then A1 x j else A0 x j) =
          (∏ j ∈ D, A1 x j) * (∏ j ∈ Finset.univ \ D, A0 x j) := by
      rw [Finset.prod_ite]
      congr 1
      · refine Finset.prod_congr ?_ (fun _ _ ↦ rfl); ext j; simp
      · refine Finset.prod_congr ?_ (fun _ _ ↦ rfl); ext j; simp
    rw [hsplit_prod]
    have hA0_nn : 0 ≤ Real.exp (-258) / s ^ (n - m) :=
      div_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (le_of_lt hs_pos) _)
    have hA1_nn : 0 ≤ ∏ j ∈ D, A1 x j :=
      le_trans (div_nonneg (by norm_num) (pow_nonneg (le_of_lt hs_pos) _)) hA1_prod
    have hmul := mul_le_mul hA1_prod hA0_prod hA0_nn hA1_nn
    refine le_trans (le_of_eq ?_) hmul
    have hpow : s ^ (2 * m) * s ^ (n - m) = s ^ (n + m) := by
      rw [← pow_add]; congr 1; omega
    rw [div_mul_div_comm, hpow]; ring
  unfold integrandJ
  have hxD_nn : 0 ≤ ∏ i ∈ D, x i := Finset.prod_nonneg fun i _ ↦ le_of_lt (hx_half i).1
  have hPA_nn : 0 ≤ Real.exp (-258) / 2 / s ^ (n + m) :=
    div_nonneg (by positivity) (pow_nonneg (le_of_lt hs_pos) _)
  have h1x_nn : 0 ≤ ∏ i : Fin n, (1 - x i) :=
    le_trans (by positivity) hprod_1x
  have hcomb1 := mul_le_mul hprod_1x hprod_A hPA_nn h1x_nn
  have hcomb2 := mul_le_mul_of_nonneg_left hcomb1 hxD_nn
  have hexp260 : Real.exp (-2) * Real.exp (-258) = Real.exp (-260) := by
    rw [← Real.exp_add]; norm_num
  have hlhs_eq :
      (Real.exp (-260) / 2 / (n : ℝ)) * ((∏ i ∈ D, x i) / s ^ (n + m)) =
        (∏ i ∈ D, x i) * ((Real.exp (-2) / (n : ℝ)) * (Real.exp (-258) / 2 / s ^ (n + m))) := by
    rw [← hexp260]; ring
  rw [hlhs_eq]
  simpa only [mul_assoc] using hcomb2

private lemma omega_mass_lower {n : ℕ} (hn1 : 1 ≤ n) (hL_pos : 0 < Real.log n)
    (D : Finset (Fin n)) :
    let L := Real.log n
    let lam := 16 * (L + 1) ^ 2 / (n : ℝ)
    let Ω : Set (Fin n → ℝ) :=
      {x | (x ∈ posOrthant n ∧ ∑ i, x i ∈ Set.Icc L (L + 1)) ∧ ∑ i, x i ^ 2 ≤ lam}
    ENNReal.ofReal ((5 / 8 : ℝ) / (((n + D.card - 1).factorial : ℝ) * (L + 1))) ≤
      ∫⁻ x in Ω, ENNReal.ofReal ((∏ i ∈ D, x i) / (∑ i, x i) ^ (n + D.card)) := by
  intro L lam Ω
  have hn_pos : (0 : ℝ) < n := by positivity
  have hLp1_pos : 0 < L + 1 := by linarith
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  let m : ℕ := D.card
  let R : Set (Fin n → ℝ) := {x | x ∈ posOrthant n ∧ ∑ i, x i ∈ Set.Icc L (L + 1)}
  have hR_meas : MeasurableSet R :=
    (measurableSet_posOrthant n).inter
      (measurableSet_Icc.preimage (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))
  have hΩ_meas : MeasurableSet Ω :=
    hR_meas.inter (measurableSet_Iic.preimage
      (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2))
  let h_w : (Fin n → ℝ) → ENNReal := fun x ↦
    ENNReal.ofReal ((∏ i ∈ D, x i) / (∑ i, x i) ^ (n + m))
  let I_inv : ENNReal := ∫⁻ s in Set.Icc L (L + 1), ENNReal.ofReal (1 / s)
  have hI_inv_ge : ENNReal.ofReal (1 / (L + 1)) ≤ I_inv := by
    have hvol : volume (Set.Icc L (L + 1)) = 1 := by rw [Real.volume_Icc]; norm_num
    calc ENNReal.ofReal (1 / (L + 1))
        = ENNReal.ofReal (1 / (L + 1)) * volume (Set.Icc L (L + 1)) := by rw [hvol, mul_one]
      _ = ∫⁻ _s in Set.Icc L (L + 1), ENNReal.ofReal (1 / (L + 1)) := by rw [setLIntegral_const]
      _ ≤ I_inv := setLIntegral_mono' measurableSet_Icc fun s hs ↦
          ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by linarith [hs.1]) hs.2)
  have hI_inv_lt_top : I_inv < ⊤ := by
    have hle : I_inv ≤ ENNReal.ofReal (1 / L) * volume (Set.Icc L (L + 1)) := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_Icc fun s hs ↦
        ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hL_pos hs.1)
    rw [Real.volume_Icc] at hle
    exact lt_of_le_of_lt hle (by simp [ENNReal.ofReal_lt_top])
  let f_s : ℝ → ENNReal := Set.indicator (Set.Icc L (L + 1))
    (fun s ↦ ENNReal.ofReal (1 / s ^ (n + m)))
  have hf_s_meas : Measurable f_s :=
    (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_id.pow_const _))).indicator
      measurableSet_Icc
  let aD : Fin n → ℕ := fun i ↦ if i ∈ D then 1 else 0
  have haD_sum : ∑ i : Fin n, (aD i + 1) - 1 = n + m - 1 := by
    have h1 : ∑ i : Fin n, aD i = m := by dsimp only [aD, m]; rw [Finset.sum_boole]; simp
    have h2 : ∑ i : Fin n, (aD i + 1) = (∑ i : Fin n, aD i) + n := by
      rw [Finset.sum_add_distrib]; simp
    rw [h2, h1]; omega
  have haD_fac : (∏ i : Fin n, ((aD i).factorial : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    dsimp only [aD]; split_ifs <;> simp
  have hR_main : ∫⁻ x in R, h_w x =
      ENNReal.ofReal (1 / ((n + m - 1).factorial : ℝ)) * I_inv := by
    have hrew_R : ∫⁻ x in R, h_w x =
        ∫⁻ x in posOrthant n, f_s (∑ i, x i) * ∏ i, ENNReal.ofReal (x i ^ aD i) := by
      rw [← lintegral_indicator hR_meas, ← lintegral_indicator (measurableSet_posOrthant n)]
      congr 1; ext x
      by_cases hx : x ∈ posOrthant n
      · rw [Set.indicator_of_mem hx]
        by_cases hs : ∑ i, x i ∈ Set.Icc L (L + 1)
        · rw [Set.indicator_of_mem (show x ∈ R from ⟨hx, hs⟩)]
          dsimp only [f_s, h_w]
          rw [Set.indicator_of_mem hs]
          have hs_pos : 0 < ∑ i, x i := by linarith [hs.1]
          have hprod_eq : (∏ i : Fin n, ENNReal.ofReal (x i ^ aD i)) =
              ENNReal.ofReal (∏ i ∈ D, x i) := by
            rw [← ENNReal.ofReal_prod_of_nonneg
              (fun i _ ↦ pow_nonneg (le_of_lt (hx i (Set.mem_univ i))) _)]
            congr 1
            have hterm : ∀ i : Fin n, x i ^ aD i = if i ∈ D then x i else 1 := by
              intro i; dsimp only [aD]; split_ifs <;> simp
            simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one]
            refine Finset.prod_congr ?_ (fun _ _ ↦ rfl); ext i; simp
          rw [hprod_eq, ← ENNReal.ofReal_mul
            (div_nonneg zero_le_one (pow_nonneg (le_of_lt hs_pos) _))]
          congr 1; ring
        · rw [Set.indicator_of_notMem (fun h ↦ hs h.2)]
          dsimp only [f_s]; rw [Set.indicator_of_notMem hs, zero_mul]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h ↦ hx h.1)]
    rw [hrew_R, lintegral_posOrthant_sum_mul_pow hn1 aD hf_s_meas, haD_sum, haD_fac]
    congr 1
    dsimp only [I_inv]
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Icc]
    congr 1; ext s
    by_cases hs : s ∈ Set.Icc L (L + 1)
    · have hs_pos : 0 < s := by linarith [hs.1]
      rw [Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from hs_pos), Set.indicator_of_mem hs]
      dsimp only [f_s]
      rw [Set.indicator_of_mem hs,
        ← ENNReal.ofReal_mul (div_nonneg zero_le_one (pow_nonneg (le_of_lt hs_pos) _))]
      congr 1
      have hpow : s ^ (n + m) = s ^ (n + m - 1) * s := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n + m), pow_succ]
      rw [hpow]; field_simp [hs_pos.ne']
    · by_cases hs0 : s ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hs0, Set.indicator_of_notMem hs]
        dsimp only [f_s]; rw [Set.indicator_of_notMem hs, zero_mul]
      · rw [Set.indicator_of_notMem hs0, Set.indicator_of_notMem hs]
  have hR_sq : ∀ k : Fin n,
      ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x ≤
        ENNReal.ofReal (6 * (L + 1) ^ 2 / ((n + m + 1).factorial : ℝ)) * I_inv := by
    intro k
    let ak : Fin n → ℕ := fun i ↦ aD i + if i = k then 2 else 0
    have hak_sum : ∑ i : Fin n, (ak i + 1) - 1 = n + m + 1 := by
      have h1 : ∑ i : Fin n, (ak i + 1) = (∑ i : Fin n, (aD i + 1)) + 2 := by
        have hterm : ∀ i : Fin n, ak i + 1 = (aD i + 1) + if i = k then 2 else 0 :=
          fun i ↦ by dsimp only [ak]; omega
        simp_rw [hterm, Finset.sum_add_distrib]
        simp
      have h2 : ∑ i : Fin n, (aD i + 1) = n + m := by
        have hsum_aD : ∑ i : Fin n, aD i = m := by dsimp only [aD, m]; rw [Finset.sum_boole]; simp
        rw [Finset.sum_add_distrib, hsum_aD]; simp [add_comm]
      rw [h1, h2]; omega
    have hak_fac : (∏ i : Fin n, ((ak i).factorial : ℝ)) ≤ 6 := by
      have hsplit := Finset.mul_prod_erase Finset.univ (fun i ↦ ((ak i).factorial : ℝ)) (mem_univ k)
      rw [← hsplit]
      have hrest : ∏ i ∈ Finset.univ.erase k, ((ak i).factorial : ℝ) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hne : i ≠ k := (mem_erase.mp hi).1
        dsimp only [ak, aD]; rw [if_neg hne, add_zero]; split_ifs <;> simp
      rw [hrest, mul_one]
      dsimp only [ak, aD]; rw [if_pos rfl]
      split_ifs <;> norm_num
    have hrew_k : ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x =
        ∫⁻ x in posOrthant n, f_s (∑ i, x i) * ∏ i, ENNReal.ofReal (x i ^ ak i) := by
      rw [← lintegral_indicator hR_meas, ← lintegral_indicator (measurableSet_posOrthant n)]
      congr 1; ext x
      by_cases hx : x ∈ posOrthant n
      · rw [Set.indicator_of_mem hx]
        by_cases hs : ∑ i, x i ∈ Set.Icc L (L + 1)
        · rw [Set.indicator_of_mem (show x ∈ R from ⟨hx, hs⟩)]
          dsimp only [f_s, h_w]
          rw [Set.indicator_of_mem hs]
          have hs_pos : 0 < ∑ i, x i := by linarith [hs.1]
          have hprod_eq : (∏ i : Fin n, ENNReal.ofReal (x i ^ ak i)) =
              ENNReal.ofReal (x k ^ 2 * ∏ i ∈ D, x i) := by
            rw [← ENNReal.ofReal_prod_of_nonneg
              (fun i _ ↦ pow_nonneg (le_of_lt (hx i (Set.mem_univ i))) _)]
            congr 1
            have hterm : ∀ i : Fin n,
                x i ^ ak i = (if i = k then x i ^ 2 else 1) * (if i ∈ D then x i else 1) := by
              intro i
              by_cases hik : i = k
              · subst hik
                by_cases hkD : i ∈ D
                · simp [ak, aD, hkD]; ring
                · simp [ak, aD, hkD]
              · by_cases hiD : i ∈ D <;> simp [ak, aD, hik, hiD]
            simp_rw [hterm, Finset.prod_mul_distrib]
            congr 1
            · simp
            · rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
              refine Finset.prod_congr ?_ (fun _ _ ↦ rfl); ext i; simp
          rw [hprod_eq, ← ENNReal.ofReal_mul (sq_nonneg _),
            ← ENNReal.ofReal_mul (div_nonneg zero_le_one (pow_nonneg (le_of_lt hs_pos) _))]
          congr 1; ring
        · rw [Set.indicator_of_notMem (fun h ↦ hs h.2)]
          dsimp only [f_s]; rw [Set.indicator_of_notMem hs, zero_mul]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h ↦ hx h.1)]
    rw [hrew_k, lintegral_posOrthant_sum_mul_pow hn1 ak hf_s_meas, hak_sum]
    have hfac_le : ENNReal.ofReal ((∏ i : Fin n, ((ak i).factorial : ℝ)) /
        ((n + m + 1).factorial : ℝ)) ≤ ENNReal.ofReal (6 / ((n + m + 1).factorial : ℝ)) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hak_fac (by positivity))
    have hs_int_le :
        ∫⁻ s in Set.Ioi (0 : ℝ), f_s s * ENNReal.ofReal (s ^ (n + m + 1)) ≤
          ENNReal.ofReal ((L + 1) ^ 2) * I_inv := by
      have hm_inv : Measurable (fun s : ℝ ↦ ENNReal.ofReal (1 / s)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.div measurable_id)
      dsimp only [I_inv]
      rw [← lintegral_const_mul _ hm_inv, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun s ↦ ?_
      by_cases hs : s ∈ Set.Icc L (L + 1)
      · have hs_pos : 0 < s := by linarith [hs.1]
        rw [Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from hs_pos), Set.indicator_of_mem hs]
        dsimp only [f_s]
        rw [Set.indicator_of_mem hs,
          ← ENNReal.ofReal_mul (div_nonneg zero_le_one (pow_nonneg (le_of_lt hs_pos) _)),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hrew : 1 / s ^ (n + m) * s ^ (n + m + 1) = s := by
          rw [pow_succ]; field_simp [hs_pos.ne']
        rw [hrew]
        have hs_eq : s = s ^ 2 * (1 / s) := by field_simp [hs_pos.ne']
        have hle : s ^ 2 * (1 / s) ≤ (L + 1) ^ 2 * (1 / s) :=
          mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith only [hs.1, hL_pos]) hs.2)
            (by positivity)
        linarith only [hs_eq, hle]
      · by_cases hs0 : s ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hs0, Set.indicator_of_notMem hs]
          dsimp only [f_s]; rw [Set.indicator_of_notMem hs, zero_mul]
        · rw [Set.indicator_of_notMem hs0, Set.indicator_of_notMem hs]
    calc ENNReal.ofReal ((∏ i, ((ak i).factorial : ℝ)) / ((n + m + 1).factorial : ℝ)) *
            ∫⁻ s in Set.Ioi (0 : ℝ), f_s s * ENNReal.ofReal (s ^ (n + m + 1))
        ≤ ENNReal.ofReal (6 / ((n + m + 1).factorial : ℝ)) *
            (ENNReal.ofReal ((L + 1) ^ 2) * I_inv) := mul_le_mul' hfac_le hs_int_le
      _ = ENNReal.ofReal (6 * (L + 1) ^ 2 / ((n + m + 1).factorial : ℝ)) * I_inv := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  have hmarkov : ∫⁻ x in R, h_w x ≤
      (∫⁻ x in Ω, h_w x) +
        ENNReal.ofReal (1 / lam) * ∑ k : Fin n, ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x := by
    have hpt : ∀ x ∈ R, h_w x ≤ Set.indicator Ω h_w x +
        ENNReal.ofReal (1 / lam) * ∑ k : Fin n, (ENNReal.ofReal (x k ^ 2) * h_w x) := by
      intro x hx
      by_cases hxΩ : x ∈ Ω
      · rw [Set.indicator_of_mem hxΩ]; exact le_self_add
      · rw [Set.indicator_of_notMem hxΩ, zero_add]
        have hgt : lam < ∑ k : Fin n, x k ^ 2 := not_le.mp fun hle ↦ hxΩ ⟨hx, hle⟩
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ sq_nonneg _),
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have hge1 : (1 : ENNReal) ≤ ENNReal.ofReal (1 / lam * ∑ k : Fin n, x k ^ 2) := by
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [one_div, inv_mul_eq_div, one_le_div hlam_pos]
          exact le_of_lt hgt
        calc h_w x = 1 * h_w x := (one_mul _).symm
          _ ≤ ENNReal.ofReal (1 / lam * ∑ k : Fin n, x k ^ 2) * h_w x :=
              mul_le_mul_left hge1 _
    have hhw_meas : Measurable h_w :=
      ENNReal.measurable_ofReal.comp ((Finset.measurable_prod _ fun i _ ↦
        measurable_pi_apply i).div
        ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).pow_const _))
    have hsum_meas : ∀ k : Fin n,
        Measurable (fun x : Fin n → ℝ ↦ ENNReal.ofReal (x k ^ 2) * h_w x) :=
      fun k ↦ (ENNReal.measurable_ofReal.comp ((measurable_pi_apply k).pow_const 2)).mul hhw_meas
    calc ∫⁻ x in R, h_w x
        ≤ ∫⁻ x in R, (Set.indicator Ω h_w x +
            ENNReal.ofReal (1 / lam) * ∑ k : Fin n, (ENNReal.ofReal (x k ^ 2) * h_w x)) :=
          setLIntegral_mono' hR_meas hpt
      _ = (∫⁻ x in R, Set.indicator Ω h_w x) +
            ENNReal.ofReal (1 / lam) *
              ∑ k : Fin n, ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x := by
          rw [lintegral_add_left (hhw_meas.indicator hΩ_meas),
            lintegral_const_mul _ (Finset.measurable_sum _ fun k _ ↦ hsum_meas k),
            lintegral_finsetSum _ fun k _ ↦ hsum_meas k]
      _ = (∫⁻ x in Ω, h_w x) +
            ENNReal.ofReal (1 / lam) *
              ∑ k : Fin n, ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x := by
          congr 1
          rw [lintegral_indicator hΩ_meas, Measure.restrict_restrict hΩ_meas,
            Set.inter_eq_left.mpr (fun x hx ↦ hx.1)]
  have htail_le :
      ENNReal.ofReal (1 / lam) * ∑ k : Fin n, ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x ≤
        ENNReal.ofReal ((3 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) * I_inv := by
    have hsum_le : ∑ k : Fin n, ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x ≤
        ∑ _k : Fin n, ENNReal.ofReal (6 * (L + 1) ^ 2 / ((n + m + 1).factorial : ℝ)) * I_inv :=
      Finset.sum_le_sum fun k _ ↦ hR_sq k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hcoeff : (1 / lam) * ((n : ℝ) * (6 * (L + 1) ^ 2 / ((n + m + 1).factorial : ℝ))) ≤
        (3 / 8 : ℝ) / ((n + m - 1).factorial : ℝ) := by
      have hfac_ge :
          (n : ℝ) ^ 2 * ((n + m - 1).factorial : ℝ) ≤ ((n + m + 1).factorial : ℝ) := by
        have hnat : n * n * (n + m - 1).factorial ≤ (n + m + 1).factorial := by
          obtain ⟨q, hq⟩ : ∃ q, n + m = q + 1 := ⟨n + m - 1, by omega⟩
          rw [hq, Nat.add_sub_cancel, Nat.factorial_succ, Nat.factorial_succ]
          have h1 : n ≤ q + 1 := by omega
          have h2 : n ≤ q + 2 := by omega
          have hmul : n * n ≤ (q + 2) * (q + 1) := Nat.mul_le_mul h2 h1
          calc n * n * q.factorial
              ≤ (q + 2) * (q + 1) * q.factorial := Nat.mul_le_mul_right _ hmul
            _ = (q + 1 + 1) * ((q + 1) * q.factorial) := by ring
        rw [sq]
        exact_mod_cast hnat
      have h1 : 1 / lam * ((n : ℝ) * (6 * (L + 1) ^ 2 / ((n + m + 1).factorial : ℝ))) =
          (3 / 8 : ℝ) * ((n : ℝ) ^ 2 / ((n + m + 1).factorial : ℝ)) := by
        dsimp only [lam]; field_simp [hn_pos.ne', hLp1_pos.ne']; ring
      rw [h1]
      have hdiv : (n : ℝ) ^ 2 / ((n + m + 1).factorial : ℝ) ≤
          1 / ((n + m - 1).factorial : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hfac_ge]
      calc (3 / 8 : ℝ) * ((n : ℝ) ^ 2 / ((n + m + 1).factorial : ℝ))
          ≤ (3 / 8 : ℝ) * (1 / ((n + m - 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = (3 / 8 : ℝ) / ((n + m - 1).factorial : ℝ) := by ring
    calc ENNReal.ofReal (1 / lam) * ∑ k : Fin n, ∫⁻ x in R, ENNReal.ofReal (x k ^ 2) * h_w x
        ≤ ENNReal.ofReal (1 / lam) *
            ((n : ENNReal) * (ENNReal.ofReal (6 * (L + 1) ^ 2 / ((n + m + 1).factorial : ℝ)) *
              I_inv)) := mul_le_mul_right hsum_le _
      _ = ENNReal.ofReal (1 / lam * ((n : ℝ) *
            (6 * (L + 1) ^ 2 / ((n + m + 1).factorial : ℝ)))) * I_inv := by
          rw [← ENNReal.ofReal_natCast n, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
      _ ≤ ENNReal.ofReal ((3 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) * I_inv :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoeff) _
  have hineq : ENNReal.ofReal (1 / ((n + m - 1).factorial : ℝ)) * I_inv ≤
      (∫⁻ x in Ω, h_w x) +
        ENNReal.ofReal ((3 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) * I_inv :=
    hR_main ▸ hmarkov.trans (add_le_add_right htail_le _)
  have hsplit : ENNReal.ofReal (1 / ((n + m - 1).factorial : ℝ)) * I_inv =
      ENNReal.ofReal ((5 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) * I_inv +
        ENNReal.ofReal ((3 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) * I_inv := by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; ring
  rw [hsplit] at hineq
  have hfin : ENNReal.ofReal ((3 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) * I_inv ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_inv_lt_top.ne
  have hsub := (ENNReal.add_le_add_iff_right hfin).mp hineq
  calc ENNReal.ofReal ((5 / 8 : ℝ) / (((n + m - 1).factorial : ℝ) * (L + 1)))
      = ENNReal.ofReal ((5 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) *
          ENNReal.ofReal (1 / (L + 1)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        have hfac_ne : ((n + m - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hfac_ne, hLp1_pos.ne']
    _ ≤ ENNReal.ofReal ((5 / 8 : ℝ) / ((n + m - 1).factorial : ℝ)) * I_inv :=
        mul_le_mul_right hI_inv_ge _
    _ ≤ ∫⁻ x in Ω, h_w x := hsub

private lemma eventually_Jval_lower :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ D : Finset (Fin n), D.card ≤ 2 * (Nat.sqrt n / 4) →
        c₀ / (((n + D.card - 1).factorial : ℝ) * (n : ℝ) * (Real.log n + 1)) ≤ Jval D := by
  refine ⟨5 * Real.exp (-260) / 16, by positivity, ?_⟩
  have hev_log : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 2)
  have hev_rat : ∀ᶠ n : ℕ in Filter.atTop, (Real.log n + 1) / Real.sqrt n ≤ (1 / 400 : ℝ) :=
    tendsto_log_add_one_div_sqrt.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 400))
  filter_upwards [Filter.eventually_ge_atTop 300, hev_log, hev_rat] with n hn hL2 hrat D hD
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : 1 ≤ n := by omega
  let L : ℝ := Real.log n
  have hL_pos : 0 < L := by linarith
  let lam : ℝ := 16 * (L + 1) ^ 2 / (n : ℝ)
  have hsqrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have hlam_le : lam ≤ 1 / 4 := by
    have hrew : lam = 16 * ((L + 1) / Real.sqrt n) ^ 2 := by
      dsimp only [lam]; rw [div_pow, hsqrt_sq]; ring
    rw [hrew]
    have hnn : 0 ≤ (L + 1) / Real.sqrt n := by positivity
    nlinarith [hrat]
  let Ω : Set (Fin n → ℝ) :=
    {x | (x ∈ posOrthant n ∧ ∑ i, x i ∈ Set.Icc L (L + 1)) ∧ ∑ i, x i ^ 2 ≤ lam}
  have hΩ_meas : MeasurableSet Ω :=
    ((measurableSet_posOrthant n).inter
      (measurableSet_Icc.preimage (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))).inter
      (measurableSet_Iic.preimage
        (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2))
  have hΩ_sub : Ω ⊆ unitCube n := by
    intro x hx i _
    have hpos : 0 < x i := hx.1.1 i (Set.mem_univ i)
    have hsq_le : x i ^ 2 ≤ 1 / 4 := by
      have hterm : x i ^ 2 ≤ ∑ j : Fin n, x j ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin n ↦ x j ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_univ i)
      linarith [hx.2, hlam_le]
    exact ⟨hpos, by nlinarith⟩
  have hnn_J : ∀ x ∈ unitCube n, 0 ≤ integrandJ D x := by
    intro x hx
    have hx01 : ∀ i : Fin n, 0 < x i ∧ x i ≤ 1 := fun i ↦ hx i (Set.mem_univ i)
    unfold integrandJ
    refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ ↦ le_of_lt (hx01 i).1)
      (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hx01 i).2))
      (Finset.prod_nonneg fun j _ ↦ ?_)
    split_ifs
    · unfold A1
      exact intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
        mul_nonneg ht.1 (Finset.prod_nonneg fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2])
    · unfold A0
      exact intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
        Finset.prod_nonneg fun i _ ↦ by have := hx01 i; nlinarith [ht.1, ht.2]
  have hint_J : IntegrableOn (integrandJ D) (unitCube n) volume := by
    refine integrableOn_unitCube_of_continuous ?_
    unfold integrandJ
    refine Continuous.mul (Continuous.mul (continuous_finsetProd _ fun i _ ↦ continuous_apply i)
      (continuous_finsetProd _ fun i _ ↦ continuous_const.sub (continuous_apply i))) ?_
    refine continuous_finsetProd _ fun j _ ↦ ?_
    split_ifs
    · exact continuous_A1 j
    · exact continuous_A0 j
  let h_w : (Fin n → ℝ) → ENNReal := fun x ↦
    ENNReal.ofReal ((∏ i ∈ D, x i) / (∑ i, x i) ^ (n + D.card))
  have hhw_meas : Measurable h_w :=
    ENNReal.measurable_ofReal.comp ((Finset.measurable_prod _ fun i _ ↦
      measurable_pi_apply i).div
      ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).pow_const _))
  have hΩ_mass := omega_mass_lower hn1 hL_pos D
  have hJ_ofReal :
      ENNReal.ofReal (5 * Real.exp (-260) / 16 /
          (((n + D.card - 1).factorial : ℝ) * (n : ℝ) * (L + 1))) ≤
        ENNReal.ofReal (Jval D) := by
    unfold Jval
    rw [ofReal_integral_eq_lintegral_ofReal hint_J
      (ae_restrict_of_forall_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hnn_J)]
    calc ENNReal.ofReal (5 * Real.exp (-260) / 16 /
            (((n + D.card - 1).factorial : ℝ) * (n : ℝ) * (L + 1)))
        = ENNReal.ofReal (Real.exp (-260) / 2 / (n : ℝ)) *
            ENNReal.ofReal ((5 / 8 : ℝ) / (((n + D.card - 1).factorial : ℝ) * (L + 1))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hfac_ne : ((n + D.card - 1).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hLp1_ne : L + 1 ≠ 0 := by linarith only [hL_pos]
          field_simp [hn_pos.ne', hfac_ne, hLp1_ne]; ring
      _ ≤ ENNReal.ofReal (Real.exp (-260) / 2 / (n : ℝ)) * ∫⁻ x in Ω, h_w x :=
          mul_le_mul_right hΩ_mass _
      _ = ∫⁻ x in Ω, ENNReal.ofReal (Real.exp (-260) / 2 / (n : ℝ)) * h_w x := by
          rw [lintegral_const_mul _ hhw_meas]
      _ ≤ ∫⁻ x in Ω, ENNReal.ofReal (integrandJ D x) := by
          refine setLIntegral_mono' hΩ_meas fun x hx ↦ ?_
          dsimp only [h_w]
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal
            (integrandJ_lower_on_omega hn hL2 hrat D hD hx.1.1 hx.1.2 hx.2)
      _ ≤ ∫⁻ x in unitCube n, ENNReal.ofReal (integrandJ D x) :=
          lintegral_mono_set hΩ_sub
  exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hnn_J)).mp hJ_ofReal

private lemma factorial_ratio_ge {n m : ℕ} (hn : 1 ≤ n) (hm : 4 * m ^ 2 ≤ n) :
    (1 / 2 : ℝ) * (n : ℝ) ^ 2 ≤
      ((n + 1).factorial : ℝ) * (n.factorial : ℝ) /
        (((n - m).factorial : ℝ) * ((n + m - 1).factorial : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm2_le : 2 * m ≤ n := by nlinarith
  have hm_le : m ≤ n := by omega
  have hind : ∀ k : ℕ, k ≤ m →
      (n : ℝ) ^ 2 * (1 - 2 * (m : ℝ) / (n : ℝ)) ^ k ≤
        ((n + 1).factorial : ℝ) * (n.factorial : ℝ) /
          (((n - k).factorial : ℝ) * ((n + k - 1).factorial : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, Nat.sub_zero, add_zero]
      have hfac : (n + 1).factorial = (n + 1) * n * (n - 1).factorial := by
        obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel, Nat.factorial_succ]; ring
      rw [hfac]
      have hne1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      have hrew : ((n : ℝ) + 1) * (n : ℝ) * ((n - 1).factorial : ℝ) * (n.factorial : ℝ) /
          ((n.factorial : ℝ) * ((n - 1).factorial : ℝ)) = ((n : ℝ) + 1) * (n : ℝ) := by
        field_simp [hne1, hne2]
      rw [hrew]
      nlinarith
    | succ k ih =>
      intro hk1
      have hih := ih (by omega)
      have hstep_eq :
          ((n + 1).factorial : ℝ) * (n.factorial : ℝ) /
              (((n - (k + 1)).factorial : ℝ) * ((n + (k + 1) - 1).factorial : ℝ)) =
            (((n + 1).factorial : ℝ) * (n.factorial : ℝ) /
              (((n - k).factorial : ℝ) * ((n + k - 1).factorial : ℝ))) *
              (((n - k : ℕ) : ℝ) / ((n + k : ℕ) : ℝ)) := by
        have hf1 : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
          have : n - k = (n - (k + 1)) + 1 := by omega
          conv_lhs => rw [this, Nat.factorial_succ]
          rw [← this]
        have hf2 : (n + (k + 1) - 1).factorial = (n + k) * (n + k - 1).factorial := by
          have : n + (k + 1) - 1 = (n + k - 1) + 1 := by omega
          rw [this, Nat.factorial_succ]
          have : n + k - 1 + 1 = n + k := by omega
          rw [this]
        rw [hf1, hf2]
        have hne1 : ((n - (k + 1)).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne2 : ((n + k - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne3 : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hne4 : ((n + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hne1, hne2, hne3, hne4]
      rw [hstep_eq, pow_succ (1 - 2 * (m : ℝ) / (n : ℝ)) k, ← mul_assoc]
      have hbase_nn : 0 ≤ 1 - 2 * (m : ℝ) / (n : ℝ) := by
        have hle : 2 * (m : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]; exact_mod_cast hm2_le
        linarith only [hle]
      have hfac_ge : 1 - 2 * (m : ℝ) / (n : ℝ) ≤ ((n - k : ℕ) : ℝ) / ((n + k : ℕ) : ℝ) := by
        have hnk_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
        have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        have hadd : ((n + k : ℕ) : ℝ) = (n : ℝ) + (k : ℝ) := Nat.cast_add n k
        rw [hsub, hadd]
        have hrew : ((n : ℝ) - (k : ℝ)) / ((n : ℝ) + (k : ℝ)) =
            1 - 2 * (k : ℝ) / ((n : ℝ) + (k : ℝ)) := by
          have hne : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
          field_simp [hne]; ring
        rw [hrew]
        have hdiv : 2 * (k : ℝ) / ((n : ℝ) + (k : ℝ)) ≤ 2 * (m : ℝ) / (n : ℝ) := by
          have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
          have hden : (n : ℝ) ≤ (n : ℝ) + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
          exact div_le_div₀ (by positivity) (by linarith only [hkm]) hn_pos hden
        linarith only [hdiv]
      exact mul_le_mul hih hfac_ge hbase_nn (by positivity)
  have hbase_le : 2 * (m : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast hm2_le
  have hber := one_sub_mul_le_pow hbase_le m
  have herr : (m : ℝ) * (2 * (m : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
    have h4 : 4 * (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hm
    have hrew : (m : ℝ) * (2 * (m : ℝ) / (n : ℝ)) = 2 * (m : ℝ) ^ 2 / (n : ℝ) := by ring
    rw [hrew, div_le_div_iff₀ hn_pos (by norm_num)]
    linarith only [h4]
  have hhalf : (1 / 2 : ℝ) ≤ (1 - 2 * (m : ℝ) / (n : ℝ)) ^ m := by linarith only [hber, herr]
  calc (1 / 2 : ℝ) * (n : ℝ) ^ 2
      = (n : ℝ) ^ 2 * (1 / 2 : ℝ) := by ring
    _ ≤ (n : ℝ) ^ 2 * (1 - 2 * (m : ℝ) / (n : ℝ)) ^ m :=
        mul_le_mul_of_nonneg_left hhalf (sq_nonneg _)
    _ ≤ _ := hind m le_rfl

private lemma eventually_secondMoment_ge :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c₂ * (n : ℝ) ^ 2 / Real.log n ≤
        StableMarriage.Unbalanced.secondMomentNumStableMatchings n (n + 1) := by
  obtain ⟨c₀, hc₀_pos, hev_J⟩ := eventually_Jval_lower
  refine ⟨c₀ / 2304, by positivity, ?_⟩
  have hev_log : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 1)
  filter_upwards [Filter.eventually_ge_atTop 1024, hev_log, hev_J] with n hn hL1 hJ
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := by linarith only [hL1]
  have hLp1_pos : 0 < Real.log n + 1 := by linarith only [hL1]
  let f : ℕ → ℝ := fun m ↦
    c₀ / (((n + m - 1).factorial : ℝ) * (n : ℝ) * (Real.log n + 1))
  have hsum_lb := secondMomentNumStableMatchings_ge_sum n f hJ
  refine le_trans ?_ hsum_lb
  have hsqrt_ge : 32 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hterm_lb : ∀ a ∈ Finset.Icc 2 (Nat.sqrt n / 4),
      ∀ b ∈ Finset.Icc 2 (Nat.sqrt n / 4),
        c₀ / 18 * (n : ℝ) / (Real.log n + 1) ≤
          ((n + 1).factorial : ℝ) *
            ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
              (numDerangements a : ℝ) * (numDerangements b : ℝ) * f (a + b)) := by
    intro a ha b hb
    rw [Finset.mem_Icc] at ha hb
    have hab_le_half : 2 * (a + b) ≤ Nat.sqrt n := by omega
    have h4m2 : 4 * (a + b) ^ 2 ≤ n := by
      have hsq : (2 * (a + b)) ^ 2 ≤ Nat.sqrt n ^ 2 := Nat.pow_le_pow_left hab_le_half 2
      have hle : Nat.sqrt n ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
      nlinarith
    have hab_le_n : a + b ≤ n := by nlinarith
    have hchoose : (n.choose a : ℝ) * ((n - a).choose b : ℝ) =
        (n.factorial : ℝ) /
          ((a.factorial : ℝ) * (b.factorial : ℝ) * ((n - (a + b)).factorial : ℝ)) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ n by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show b ≤ n - a by omega)
      have h3 : n - a - b = n - (a + b) := by omega
      rw [h3] at h2
      have hnat : n.choose a * (n - a).choose b *
          (a.factorial * b.factorial * (n - (a + b)).factorial) = n.factorial := by
        calc n.choose a * (n - a).choose b *
              (a.factorial * b.factorial * (n - (a + b)).factorial)
            = n.choose a * a.factorial *
                ((n - a).choose b * b.factorial * (n - (a + b)).factorial) := by ring
          _ = n.choose a * a.factorial * (n - a).factorial := by rw [h2]
          _ = n.factorial := h1
      have hcast : ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) *
          ((a.factorial : ℝ) * (b.factorial : ℝ) * ((n - (a + b)).factorial : ℝ)) =
          (n.factorial : ℝ) := by exact_mod_cast hnat
      have hden : (a.factorial : ℝ) * (b.factorial : ℝ) * ((n - (a + b)).factorial : ℝ) ≠ 0 := by
        positivity
      exact eq_div_of_mul_eq hden hcast
    have hda : (a.factorial : ℝ) / 3 ≤ (numDerangements a : ℝ) :=
      numDerangements_ge_factorial_div_three a ha.1
    have hdb : (b.factorial : ℝ) / 3 ≤ (numDerangements b : ℝ) :=
      numDerangements_ge_factorial_div_three b hb.1
    have hda_div : (1 / 3 : ℝ) ≤ (numDerangements a : ℝ) / (a.factorial : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (a.factorial : ℝ))]
      linarith only [hda]
    have hdb_div : (1 / 3 : ℝ) ≤ (numDerangements b : ℝ) / (b.factorial : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (b.factorial : ℝ))]
      linarith only [hdb]
    have hrat := factorial_ratio_ge hn1 h4m2
    have hrew :
        ((n + 1).factorial : ℝ) *
            ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
              (numDerangements a : ℝ) * (numDerangements b : ℝ) * f (a + b)) =
          (((n + 1).factorial : ℝ) * (n.factorial : ℝ) /
            (((n - (a + b)).factorial : ℝ) * ((n + (a + b) - 1).factorial : ℝ))) *
          ((numDerangements a : ℝ) / (a.factorial : ℝ)) *
          ((numDerangements b : ℝ) / (b.factorial : ℝ)) *
          (c₀ / ((n : ℝ) * (Real.log n + 1))) := by
      rw [hchoose]; dsimp only [f]
      have hfa : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfb : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfnm : ((n - (a + b)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfnp : ((n + (a + b) - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfa, hfb, hfnm, hfnp, hn_pos.ne', hLp1_pos.ne']
    rw [hrew]
    have hprod3 :
        (1 / 2 : ℝ) * (n : ℝ) ^ 2 * (1 / 3 : ℝ) * (1 / 3 : ℝ) ≤
          (((n + 1).factorial : ℝ) * (n.factorial : ℝ) /
            (((n - (a + b)).factorial : ℝ) * ((n + (a + b) - 1).factorial : ℝ))) *
          ((numDerangements a : ℝ) / (a.factorial : ℝ)) *
          ((numDerangements b : ℝ) / (b.factorial : ℝ)) := by
      have h12 := mul_le_mul hrat hda_div (by norm_num) (by positivity)
      exact mul_le_mul h12 hdb_div (by norm_num) (by positivity)
    have hprod4 := mul_le_mul_of_nonneg_right hprod3
      (by positivity : 0 ≤ c₀ / ((n : ℝ) * (Real.log n + 1)))
    refine le_trans (le_of_eq ?_) hprod4
    field_simp [hn_pos.ne', hLp1_pos.ne']; ring
  let K : ℕ := (Finset.Icc 2 (Nat.sqrt n / 4)).card
  have hK_eq : K = Nat.sqrt n / 4 - 1 := by
    dsimp only [K]; rw [Nat.card_Icc]; omega
  have hK_sq : (n : ℝ) / 64 ≤ (K : ℝ) ^ 2 := by
    have hnat : n ≤ 64 * K ^ 2 := by
      have h1 : Nat.sqrt n + 1 ≤ 8 * K := by omega
      have h2 : n < (Nat.sqrt n + 1) ^ 2 := by
        rw [sq]; exact Nat.lt_succ_sqrt n
      have h3 : (Nat.sqrt n + 1) ^ 2 ≤ (8 * K) ^ 2 := Nat.pow_le_pow_left h1 2
      nlinarith
    have hreal : (n : ℝ) ≤ 64 * (K : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith only [hreal]
  have hsum_ge :
      (K : ℝ) ^ 2 * (c₀ / 18 * (n : ℝ) / (Real.log n + 1)) ≤
        ((n + 1).factorial : ℝ) *
          ∑ a ∈ Finset.Icc 2 (Nat.sqrt n / 4),
            ∑ b ∈ Finset.Icc 2 (Nat.sqrt n / 4),
              ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
                (numDerangements a : ℝ) * (numDerangements b : ℝ)) * f (a + b) := by
    rw [Finset.mul_sum]
    calc (K : ℝ) ^ 2 * (c₀ / 18 * (n : ℝ) / (Real.log n + 1))
        = ∑ _a ∈ Finset.Icc 2 (Nat.sqrt n / 4),
            ∑ _b ∈ Finset.Icc 2 (Nat.sqrt n / 4),
              (c₀ / 18 * (n : ℝ) / (Real.log n + 1)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, K]; ring
      _ ≤ ∑ a ∈ Finset.Icc 2 (Nat.sqrt n / 4),
            ((n + 1).factorial : ℝ) *
              ∑ b ∈ Finset.Icc 2 (Nat.sqrt n / 4),
                ((n.choose a : ℝ) * ((n - a).choose b : ℝ) *
                  (numDerangements a : ℝ) * (numDerangements b : ℝ)) * f (a + b) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun b hb ↦ hterm_lb a ha b hb
  refine le_trans ?_ hsum_ge
  have hL_double : Real.log n + 1 ≤ 2 * Real.log n := by linarith only [hL1]
  have h1 : (n : ℝ) / 64 * (c₀ / 18 * (n : ℝ) / (Real.log n + 1)) ≤
      (K : ℝ) ^ 2 * (c₀ / 18 * (n : ℝ) / (Real.log n + 1)) :=
    mul_le_mul_of_nonneg_right hK_sq (by positivity)
  refine le_trans ?_ h1
  have h2 : c₀ / 2304 * (n : ℝ) ^ 2 / Real.log n =
      (n : ℝ) / 64 * (c₀ / 18 * (n : ℝ) / (2 * Real.log n)) := by
    field_simp [hlog_pos.ne']; ring
  rw [h2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hLp1_pos hL_double

end Helpers

@[expose] public section

open Filter
open scoped Topology

namespace Arxiv.«1701.08900»

open StableMarriage.Unbalanced

/--
Pittel's second-moment conjecture for a market with exactly one more worker than firm is false:
$\mathbb{E}[S_n] = O(n / \log n)$ while $\mathbb{E}[S_n^2] = \Omega(n^2 / \log n)$, so
$\mathbb{E}[S_n^2] / (\mathbb{E}[S_n])^2 \to \infty$ (Atashbar, 2026).
-/
theorem second_moment_one_extra_worker_proof :
    ¬ (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      secondMomentNumStableMatchings n (n + 1) ≤
        C * (expectedNumStableMatchings n (n + 1)) ^ 2) := by
  rintro ⟨C, hC_pos, hev_conj⟩
  obtain ⟨C₁, hC₁_pos, hev_first⟩ := eventually_expectedNumStableMatchings_le
  obtain ⟨c₂, hc₂_pos, hev_second⟩ := eventually_secondMoment_ge
  have hev_log : ∀ᶠ n : ℕ in atTop, C * C₁ ^ 2 / c₂ + 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (C * C₁ ^ 2 / c₂ + 1))
  have hev_all :=
    ((hev_conj.and hev_first).and (hev_second.and hev_log)).and (Filter.eventually_ge_atTop 3)
  obtain ⟨n, ⟨⟨hconj, hfirst⟩, ⟨hsecond, hlog_big⟩⟩, hn3⟩ := hev_all.exists
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hE_nn : 0 ≤ expectedNumStableMatchings n (n + 1) := by
    unfold expectedNumStableMatchings
    exact MeasureTheory.integral_nonneg fun p ↦ Nat.cast_nonneg _
  have hsq : (expectedNumStableMatchings n (n + 1)) ^ 2 ≤ (C₁ * (n : ℝ) / Real.log n) ^ 2 :=
    pow_le_pow_left₀ hE_nn hfirst 2
  have hchain : c₂ * (n : ℝ) ^ 2 / Real.log n ≤ C * (C₁ * (n : ℝ) / Real.log n) ^ 2 :=
    hsecond.trans (hconj.trans (mul_le_mul_of_nonneg_left hsq (le_of_lt hC_pos)))
  have hmul_pos : 0 < (Real.log n) ^ 2 / (n : ℝ) ^ 2 := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hchain (le_of_lt hmul_pos)
  have hlhs : c₂ * (n : ℝ) ^ 2 / Real.log n * ((Real.log n) ^ 2 / (n : ℝ) ^ 2) =
      c₂ * Real.log n := by
    field_simp [hn_pos.ne', hlog_pos.ne']
  have hrhs : C * (C₁ * (n : ℝ) / Real.log n) ^ 2 * ((Real.log n) ^ 2 / (n : ℝ) ^ 2) =
      C * C₁ ^ 2 := by
    field_simp [hn_pos.ne', hlog_pos.ne']
  rw [hlhs, hrhs] at hscaled
  have hcontra : C * C₁ ^ 2 / c₂ + 1 ≤ C * C₁ ^ 2 / c₂ := by
    have : Real.log n ≤ C * C₁ ^ 2 / c₂ := (le_div_iff₀ hc₂_pos).mpr (by linarith only [hscaled])
    linarith only [hlog_big, this]
  linarith only [hcontra]

/--
Pittel's second-moment conjecture is false: taking $d_n \equiv 1$ gives $d_n \ge 1$ and
$d_n / n \to 0$, contradicting `second_moment_one_extra_worker`.
-/
theorem second_moment_proof :
    ¬ (∀ (d : ℕ → ℕ), (∀ n, 1 ≤ d n) →
      Tendsto (fun n ↦ (d n : ℝ) / n) atTop (𝓝 0) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        secondMomentNumStableMatchings n (n + d n) ≤
          C * (expectedNumStableMatchings n (n + d n)) ^ 2) := by
  intro h
  exact second_moment_one_extra_worker_proof
    (h (fun _ ↦ 1) (fun _ ↦ le_rfl)
      (by
        simpa using
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop (R := ℝ))))


end Arxiv.«1701.08900»
