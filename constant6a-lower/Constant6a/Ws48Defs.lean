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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Shared Definitions for WS48 (Union-Closed Sets Lower Bound `0.38272 < C6a`)

Parameters and elementary properties for the Costa–Sadhu two-protocol proof with
$\ell_0 = 7/10$, $c_0 = 1531/4000 = 0.38275 > 0.38272$, $m_0 = 2469/4000 = 0.61725$.
-/

@[expose] public section

namespace Ws48

/-- Coupling parameter $\ell_0 = 7/10$. -/
noncomputable def ell0 : ℝ := 7 / 10

/-- Squared coupling parameter $\tau_0 = \ell_0^2 = 49/100$. -/
noncomputable def tau0 : ℝ := 49 / 100

/-- Target frequency threshold $c_0 = 1531/4000 = 0.38275 > 0.38272$. -/
noncomputable def c0 : ℝ := 1531 / 4000

/-- Complement mean threshold $m_0 = 1 - c_0 = 2469/4000 = 0.61725$. -/
noncomputable def m0 : ℝ := 2469 / 4000

/-- Weight on the independent protocol: $\alpha_0 = 1 / (2 m_0) = 2000/2469$. -/
noncomputable def alpha0 : ℝ := 2000 / 2469

/-- Weight on the Example 5 protocol: $\beta_0 = 1 - \alpha_0 = 469/2469$. -/
noncomputable def beta0 : ℝ := 469 / 2469

lemma tau0_eq : tau0 = ell0 ^ 2 := by
  unfold tau0 ell0; norm_num

lemma m0_eq : m0 = 1 - c0 := by
  unfold m0 c0; norm_num

lemma alpha0_eq : alpha0 = 1 / (2 * m0) := by
  unfold alpha0 m0; norm_num

lemma alpha0_add_beta0 : alpha0 + beta0 = 1 := by
  unfold alpha0 beta0; norm_num

lemma c0_gt_target : (0.38272 : ℝ) < c0 := by
  unfold c0; norm_num

lemma ell0_pos : (0 : ℝ) < ell0 := by unfold ell0; norm_num
lemma ell0_lt_one : ell0 < 1 := by unfold ell0; norm_num
lemma tau0_pos : (0 : ℝ) < tau0 := by unfold tau0; norm_num
lemma tau0_lt_one : tau0 < 1 := by unfold tau0; norm_num
lemma m0_pos : (0 : ℝ) < m0 := by unfold m0; norm_num
lemma alpha0_pos : (0 : ℝ) < alpha0 := by unfold alpha0; norm_num
lemma beta0_pos : (0 : ℝ) < beta0 := by unfold beta0; norm_num

/-- Natural-logarithm binary entropy $H(p) = -p \log p - (1 - p) \log(1 - p)$. -/
noncomputable def H (p : ℝ) : ℝ :=
  -p * Real.log p - (1 - p) * Real.log (1 - p)

lemma H_zero : H 0 = 0 := by simp [H]

lemma H_one : H 1 = 0 := by simp [H]

lemma H_symm (p : ℝ) : H (1 - p) = H p := by
  unfold H; ring_nf

lemma H_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ H p := by
  unfold H
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · simp
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · simp
  have h1 : Real.log p ≤ 0 := Real.log_nonpos hp0 hp1
  have h2 : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  nlinarith

lemma H_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < H p := by
  unfold H
  have h1 : Real.log p < 0 := Real.log_neg hp0 hp1
  have h2 : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
  nlinarith

lemma continuous_H : Continuous H := by
  unfold H
  have h1 : Continuous (fun p : ℝ => -(p * Real.log p)) := Real.continuous_mul_log.neg
  have h2 : Continuous (fun p : ℝ => (1 - p) * Real.log (1 - p)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have h3 : (fun p : ℝ => -p * Real.log p - (1 - p) * Real.log (1 - p)) =
      (fun p : ℝ => -(p * Real.log p) - (1 - p) * Real.log (1 - p)) := by
    ext p; ring
  rw [h3]
  exact h1.sub h2

lemma concaveOn_H : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) H := by
  have h1 : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.negMulLog :=
    Real.strictConcaveOn_negMulLog.concaveOn
  have h1' : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.negMulLog :=
    h1.subset (fun x hx => hx.1) (convex_Icc 0 1)
  have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun p => Real.negMulLog (1 - p)) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : 1 - x ∈ Set.Ici (0 : ℝ) := by simp; linarith [hx.2]
    have hy' : 1 - y ∈ Set.Ici (0 : ℝ) := by simp; linarith [hy.2]
    have hcomb : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul]; nlinarith
    dsimp only
    rw [hcomb]
    exact h1.2 hx' hy' ha hb hab
  have hsum : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun p => Real.negMulLog p + Real.negMulLog (1 - p)) :=
    h1'.add h2
  have heq : H = fun p => Real.negMulLog p + Real.negMulLog (1 - p) := by
    ext p; simp [H, Real.negMulLog]; ring
  rw [heq]
  exact hsum

/-- Perturbation function $f_0(x) = \ell_0 x (1 - x)$ for Example 5. -/
noncomputable def f0 (x : ℝ) : ℝ := ell0 * x * (1 - x)

/-- Joint zero-zero probability $r_0(x, y) = xy(1 + \tau_0 (1 - x)(1 - y))$. -/
noncomputable def r0 (x y : ℝ) : ℝ := x * y * (1 + tau0 * (1 - x) * (1 - y))

/-- Diagonal zero-zero probability $g_0(x) = r_0(x, x)$. -/
noncomputable def g0 (x : ℝ) : ℝ := r0 x x

lemma r0_eq_add_f0 (x y : ℝ) : r0 x y = x * y + f0 x * f0 y := by
  unfold r0 f0 tau0 ell0; ring

lemma r0_symm (x y : ℝ) : r0 x y = r0 y x := by
  unfold r0; ring

lemma g0_eq (x : ℝ) : g0 x = x ^ 2 * (1 + tau0 * (1 - x) ^ 2) := by
  unfold g0 r0; ring

lemma r0_mem_Icc {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    r0 x y ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · unfold r0 tau0
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : 0 ≤ 1 - y := by linarith
    positivity
  · rw [r0_eq_add_f0]
    unfold f0 ell0
    have h1 : (7 / 10 : ℝ) * x * (1 - x) ≤ (1 - x) := by nlinarith
    have h2 : (7 / 10 : ℝ) * y * (1 - y) ≤ (1 - y) := by nlinarith
    have h3 : (0 : ℝ) ≤ (7 / 10 : ℝ) * x * (1 - x) := by nlinarith
    have h4 : (0 : ℝ) ≤ (7 / 10 : ℝ) * y * (1 - y) := by nlinarith
    have h5 : ((7 / 10 : ℝ) * x * (1 - x)) * ((7 / 10 : ℝ) * y * (1 - y)) ≤
        (1 - x) * (1 - y) := mul_le_mul h1 h2 h4 (by linarith)
    nlinarith

lemma r0_mem_Ioo {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    r0 x y ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · unfold r0 tau0
    have h1 : 0 < 1 - x := by linarith
    have h2 : 0 < 1 - y := by linarith
    positivity
  · rw [r0_eq_add_f0]
    unfold f0 ell0
    have h1 : (7 / 10 : ℝ) * x * (1 - x) < 1 - x := by nlinarith
    have h2 : (7 / 10 : ℝ) * y * (1 - y) < 1 - y := by nlinarith
    have h3 : (0 : ℝ) < (7 / 10 : ℝ) * x * (1 - x) := by nlinarith
    have h4 : (0 : ℝ) < (7 / 10 : ℝ) * y * (1 - y) := by nlinarith
    have h5 : ((7 / 10 : ℝ) * x * (1 - x)) * ((7 / 10 : ℝ) * y * (1 - y)) <
        (1 - x) * (1 - y) := mul_lt_mul'' h1 h2 h3.le h4.le
    nlinarith

lemma g0_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : g0 x ∈ Set.Icc (0 : ℝ) 1 :=
  r0_mem_Icc hx0 hx1 hx0 hx1

lemma g0_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : g0 x ∈ Set.Ioo (0 : ℝ) 1 :=
  r0_mem_Ioo hx0 hx1 hx0 hx1

/-- Rescaled entropy function $G(u) = u - (e^u - 1) \log(1 - e^{-u}) = e^u H(e^{-u})$. -/
noncomputable def G (u : ℝ) : ℝ :=
  u - (Real.exp u - 1) * Real.log (1 - Real.exp (-u))

/-- Derivative of $G$: $G'(u) = -e^u \log(1 - e^{-u})$. -/
noncomputable def Gp (u : ℝ) : ℝ :=
  -Real.exp u * Real.log (1 - Real.exp (-u))

/-- Diagonal coupling probability in log-coordinates: $q_0(u) = g_0(e^{-u})$. -/
noncomputable def q0 (u : ℝ) : ℝ := g0 (Real.exp (-u))

/-- Rescaled Example-5 entropy function $W_0(u) = e^{2u} H(g_0(e^{-u}))$. -/
noncomputable def W0 (u : ℝ) : ℝ := Real.exp (2 * u) * H (q0 u)

/-- Objective function $F_0(s, \sigma)$ in log-coordinates. -/
noncomputable def F0 (s σ : ℝ) : ℝ :=
  alpha0 * G (s + σ) - (G s + G σ) / (2 * m0) + beta0 * Real.sqrt (W0 s * W0 σ)

end Ws48
