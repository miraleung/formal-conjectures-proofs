/-
Copyright 2025 The Formal Conjectures Authors.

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

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-!
# Large Numerators Bound for the Classical Theta Function Sum

This file adapts Section 5 of Robert Renneson ([hexagon:2611.01493v1](https://hexagonmath.org/2611.01493)),
proving Conjecture 4.4 of Berndt–Bhat–Meyer–Xie–Zaharescu ([arXiv:2501.03234](https://arxiv.org/abs/2501.03234)):
discrepancy-energy inequality, single-column bound, $\omega(n)$ divisor-energy split,
and the bound on $|\Phi_{\mathrm{mid}} - T_{\mathrm{small}}|$ for $Z < n < p$.
-/

@[expose] public section


namespace Arxiv.«2501.03234».LargeNum

open Nat Finset BigOperators

section Defs

/-- Odd integers in $[1, p)$. -/
def O_p (p : ℕ) : Finset ℕ := (Finset.Ico 1 p).filter Odd

/-- Parity sign of $t \bmod p$. -/
def lam (p t : ℕ) : ℝ := if Odd (t % p) then 1 else -1

/-- Sign matrix $E_p(u, n) = \lambda_p(u n^{-1})$. -/
def E_p (p u n : ℕ) : ℝ := lam p (u * (n : ZMod p)⁻¹.val)

/-- Representative $c_n = [-p^{-1}]_n \in [0, n)$. -/
def c_n (p n : ℕ) : ℕ := (-(p : ZMod n)⁻¹).val

/-- Periodic sign $\epsilon_n(v) = (-1)^{[v c_n]_n}$. -/
def eps (p n v : ℕ) : ℝ := if Even ((v * c_n p n) % n) then 1 else -1

/-- Regularized digamma tail $\theta(y) = \sum_{k \ge 1} \frac{y}{k(k + y)}$. -/
noncomputable def theta (y : ℝ) : ℝ :=
  ∑' k : ℕ+, y / ((k : ℝ) * ((k : ℝ) + y))

/-- Normalized digamma $\psi(y) + \gamma = -\frac{1}{y} + \theta(y)$. -/
noncomputable def rpsi0 (y : ℝ) : ℝ := -1 / y + theta y

/-- Middle-range fluctuation $\Phi_{\mathrm{mid}}(p, Z)$ over odd $Z < n < p$. -/
noncomputable def Phi_mid (p Z : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc Z (p - 1)).filter Odd,
    (-(1 / (2 * (n : ℝ) ^ 2)) *
      ∑ v ∈ (Finset.Ico 1 (2 * n)).filter Odd,
        eps p n v * rpsi0 ((v : ℝ) / (2 * n)))

/-- Small-numerator pole contribution $T_{\mathrm{small}}(p, Z, B)$. -/
noncomputable def T_small (p Z B : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc Z (p - 1)).filter Odd,
    (1 / (n : ℝ)) *
      ∑ v ∈ (Finset.Ioc 0 B).filter Odd, eps p n v / (v : ℝ)

end Defs

section DiscrepancyEnergy

open MeasureTheory Set

private noncomputable def discF {L : ℕ} (z : Fin L → ℝ) (t : ℝ) : ℝ :=
  ((L : ℝ)⁻¹) * ∑ j : Fin L, if z j < t then (1 : ℝ) else 0

private lemma discF_mono {L : ℕ} (z : Fin L → ℝ) : Monotone (discF z) := by
  intro s t hst
  unfold discF
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hst) h2
  · norm_num
  · exact le_rfl

private lemma discF_nonneg {L : ℕ} (z : Fin L → ℝ) (t : ℝ) : 0 ≤ discF z t := by
  unfold discF
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
  split_ifs <;> norm_num

private lemma discF_le_one {L : ℕ} (hL : 0 < L) (z : Fin L → ℝ) (t : ℝ) :
    discF z t ≤ 1 := by
  unfold discF
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [inv_mul_le_one₀ hL']
  calc ∑ j : Fin L, (if z j < t then (1 : ℝ) else 0)
      ≤ ∑ _j : Fin L, (1 : ℝ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
    _ = L := by simp

private lemma discF_measurable {L : ℕ} (z : Fin L → ℝ) : Measurable (discF z) := by
  unfold discF
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

private lemma intervalIntegrable_discG {L : ℕ} (hL : 0 < L) (z : Fin L → ℝ) :
    IntervalIntegrable (fun t => discF z t - t) volume 0 1 := by
  have h1 : IntervalIntegrable (discF z) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (MemLp.of_bound (p := ⊤) (discF_measurable z).aestronglyMeasurable 1 ?_).integrable
      le_top
    filter_upwards with t
    rw [Real.norm_of_nonneg (discF_nonneg z t)]
    exact discF_le_one hL z t
  exact h1.sub (Continuous.intervalIntegrable continuous_id 0 1)

private lemma abs_discG_sub_le_one {L : ℕ} (hL : 0 < L) (z : Fin L → ℝ)
    {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    |(discF z t - t) - (discF z x - x)| ≤ 1 := by
  rw [abs_le]
  rcases le_total t x with htx | hxt
  · have hF : discF z t ≤ discF z x := discF_mono z htx
    constructor
    · linarith [discF_nonneg z t, discF_le_one hL z x, ht.1, ht.2, hx.1, hx.2]
    · linarith [ht.1, ht.2, hx.1, hx.2]
  · have hF : discF z x ≤ discF z t := discF_mono z hxt
    constructor
    · linarith [ht.1, ht.2, hx.1, hx.2]
    · linarith [discF_nonneg z x, discF_le_one hL z t, ht.1, ht.2, hx.1, hx.2]

private lemma abs_g_le_one {L : ℕ} (hL : 0 < L) (z : Fin L → ℝ)
    (c : ℝ) (hc : c = ∫ x in (0 : ℝ)..1, (discF z x - x))
    {t0 : ℝ} (ht0 : t0 ∈ Icc (0 : ℝ) 1) :
    |discF z t0 - t0 - c| ≤ 1 := by
  have hG : IntervalIntegrable (fun x => discF z x - x) volume 0 1 :=
    intervalIntegrable_discG hL z
  have heq : discF z t0 - t0 - c =
      ∫ x in (0 : ℝ)..1, ((discF z t0 - t0) - (discF z x - x)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hG,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, ← hc]
  rw [heq]
  calc |∫ x in (0 : ℝ)..1, ((discF z t0 - t0) - (discF z x - x))|
      ≤ ∫ x in (0 : ℝ)..1, |(discF z t0 - t0) - (discF z x - x)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _x in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (intervalIntegrable_const.sub hG).abs intervalIntegrable_const fun x hx => ?_
        exact abs_discG_sub_le_one hL z ht0 hx
    _ = 1 := by simp

private lemma intervalIntegrable_g_sq {L : ℕ} (hL : 0 < L) (z : Fin L → ℝ) (c : ℝ) :
    IntervalIntegrable (fun t => (discF z t - t - c) ^ 2) volume 0 1 := by
  have hm : Measurable (fun t => (discF z t - t - c) ^ 2) :=
    (((discF_measurable z).sub measurable_id).sub (measurable_const (a := c))).pow_const 2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (MemLp.of_bound (p := ⊤) hm.aestronglyMeasurable ((1 + 1 + |c|) ^ 2) ?_).integrable
    le_top
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with t ht
  have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hF : |discF z t| ≤ 1 := abs_le.mpr
    ⟨by linarith [discF_nonneg z t], discF_le_one hL z t⟩
  have hbd : |discF z t - t - c| ≤ 1 + 1 + |c| := by
    calc |discF z t - t - c| ≤ |discF z t - t| + |c| := abs_sub _ _
      _ ≤ |discF z t| + |t| + |c| := by gcongr; exact abs_sub _ _
      _ ≤ 1 + 1 + |c| := by gcongr
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hbd 2

private lemma uIcc_sub_01 {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
  exact Icc_subset_Icc ha0 hb1

private lemma integral_sub_sq_eq (p a b : ℝ) :
    ∫ t in a..b, (p - t) ^ 2 = ((p - a) ^ 3 - (p - b) ^ 3) / 3 := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s => -((p - s) ^ 3) / 3) ((p - t) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun s => p - s) (-1) t := (hasDerivAt_id t).const_sub p
    have h2 := (h1.pow 3).neg.div_const 3
    rw [show -(((3 : ℕ) : ℝ) * (p - t) ^ (3 - 1) * -1) / 3 = (p - t) ^ 2 by norm_num] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by continuity) _ _)]
  ring

private lemma integral_sq_ge_of_nonneg_point {L : ℕ} (hL : 0 < L) (z : Fin L → ℝ)
    (c : ℝ) (hc : c = ∫ x in (0 : ℝ)..1, (discF z x - x))
    {t0 : ℝ} (ht0 : t0 ∈ Icc (0 : ℝ) 1)
    (hg0 : 0 ≤ discF z t0 - t0 - c) :
    (discF z t0 - t0 - c) ^ 3 / 3 ≤
      ∫ t in (0 : ℝ)..1, (discF z t - t - c) ^ 2 := by
  set g := fun t => discF z t - t - c
  set a := g t0
  have ha1 : a ≤ 1 := (abs_le.mp (abs_g_le_one hL z c hc ht0)).2
  have hg_int : IntervalIntegrable (fun t => (g t) ^ 2) volume 0 1 :=
    intervalIntegrable_g_sq hL z c
  set u := max (0 : ℝ) (t0 + a - 1)
  set v := min (1 : ℝ) (t0 + a)
  have hu0 : 0 ≤ u := le_max_left _ _
  have hut0 : u ≤ t0 := max_le ht0.1 (by linarith)
  have ht0v : t0 ≤ v := le_min ht0.2 (by linarith)
  have hv1 : v ≤ 1 := min_le_left _ _
  have hI1 : ∫ t in (0 : ℝ)..u, (a + t0 - 1 - t) ^ 2 ≤ ∫ t in (0 : ℝ)..u, (g t) ^ 2 := by
    by_cases hu_zero : u = 0
    · simp [hu_zero]
    · have hu_eq : u = t0 + a - 1 := max_eq_right (by
        by_contra hneg
        push Not at hneg
        exact hu_zero (max_eq_left hneg.le))
      refine intervalIntegral.integral_mono_on hu0
        (Continuous.intervalIntegrable (by continuity) _ _)
        (hg_int.mono_set (uIcc_sub_01 le_rfl hu0 (hut0.trans ht0.2))) fun t ht => ?_
      have hlow : 0 ≤ a + t0 - 1 - t := by linarith [ht.2, hu_eq]
      have hle : a + t0 - 1 - t ≤ g t := by
        have hF0 : 0 ≤ discF z t := discF_nonneg z t
        have hFt0 : discF z t0 ≤ 1 := discF_le_one hL z t0
        dsimp [g, a]; linarith
      nlinarith
  have hI2 : ∫ t in t0..v, (a + t0 - t) ^ 2 ≤ ∫ t in t0..v, (g t) ^ 2 := by
    refine intervalIntegral.integral_mono_on ht0v
      (Continuous.intervalIntegrable (by continuity) _ _)
      (hg_int.mono_set (uIcc_sub_01 ht0.1 ht0v hv1)) fun t ht => ?_
    have hlow : 0 ≤ a + t0 - t := by
      have : v ≤ t0 + a := min_le_right _ _
      linarith [ht.2]
    have hle : a + t0 - t ≤ g t := by
      have hFm : discF z t0 ≤ discF z t := discF_mono z ht.1
      dsimp [g, a]; linarith
    nlinarith
  have hsplit : (∫ t in (0 : ℝ)..u, (g t) ^ 2) + (∫ t in t0..v, (g t) ^ 2) ≤
      ∫ t in (0 : ℝ)..1, (g t) ^ 2 := by
    have h0u : ∫ t in (0 : ℝ)..u, (g t) ^ 2 ≤ ∫ t in (0 : ℝ)..t0, (g t) ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_int.mono_set (uIcc_sub_01 le_rfl hu0 (hut0.trans ht0.2)))
        (hg_int.mono_set (uIcc_sub_01 hu0 hut0 ht0.2))]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hut0 fun t _ => sq_nonneg _)
    have ht01 : ∫ t in t0..v, (g t) ^ 2 ≤ ∫ t in t0..1, (g t) ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_int.mono_set (uIcc_sub_01 ht0.1 ht0v hv1))
        (hg_int.mono_set (uIcc_sub_01 (ht0.1.trans ht0v) hv1 le_rfl))]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hv1 fun t _ => sq_nonneg _)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_int.mono_set (uIcc_sub_01 le_rfl ht0.1 ht0.2))
      (hg_int.mono_set (uIcc_sub_01 ht0.1 ht0.2 le_rfl))
    calc (∫ t in (0 : ℝ)..u, (g t) ^ 2) + (∫ t in t0..v, (g t) ^ 2)
        ≤ (∫ t in (0 : ℝ)..t0, (g t) ^ 2) + (∫ t in t0..1, (g t) ^ 2) :=
          add_le_add h0u ht01
      _ = ∫ t in (0 : ℝ)..1, (g t) ^ 2 := hadd
  rw [integral_sub_sq_eq (a + t0 - 1) 0 u] at hI1
  rw [integral_sub_sq_eq (a + t0) t0 v] at hI2
  have hsum_val : ((a + t0 - 1 - 0) ^ 3 - (a + t0 - 1 - u) ^ 3) / 3 +
      ((a + t0 - t0) ^ 3 - (a + t0 - v) ^ 3) / 3 = a ^ 3 / 3 := by
    by_cases hcase : t0 + a ≤ 1
    · have hu_eq : u = 0 := max_eq_left (by linarith)
      have hv_eq : v = t0 + a := min_eq_right hcase
      rw [hu_eq, hv_eq]; ring
    · have hu_eq : u = t0 + a - 1 := max_eq_right (by linarith)
      have hv_eq : v = 1 := min_eq_left (by linarith)
      rw [hu_eq, hv_eq]; ring
  calc (discF z t0 - t0 - c) ^ 3 / 3
      = ((a + t0 - 1 - 0) ^ 3 - (a + t0 - 1 - u) ^ 3) / 3 +
          ((a + t0 - t0) ^ 3 - (a + t0 - v) ^ 3) / 3 := hsum_val.symm
    _ ≤ (∫ t in (0 : ℝ)..u, (g t) ^ 2) + (∫ t in t0..v, (g t) ^ 2) := add_le_add hI1 hI2
    _ ≤ ∫ t in (0 : ℝ)..1, (g t) ^ 2 := hsplit

private lemma integral_sq_ge_of_neg_point {L : ℕ} (hL : 0 < L) (z : Fin L → ℝ)
    (c : ℝ) (hc : c = ∫ x in (0 : ℝ)..1, (discF z x - x))
    {t0 : ℝ} (ht0 : t0 ∈ Icc (0 : ℝ) 1)
    (hg0 : discF z t0 - t0 - c ≤ 0) :
    (-(discF z t0 - t0 - c)) ^ 3 / 3 ≤
      ∫ t in (0 : ℝ)..1, (discF z t - t - c) ^ 2 := by
  set g := fun t => discF z t - t - c
  set a := -g t0
  have ha0 : 0 ≤ a := neg_nonneg.mpr hg0
  have ha1 : a ≤ 1 := by
    have := (abs_le.mp (abs_g_le_one hL z c hc ht0)).1
    dsimp [a, g]; linarith
  have hg_int : IntervalIntegrable (fun t => (g t) ^ 2) volume 0 1 :=
    intervalIntegrable_g_sq hL z c
  set u := max (0 : ℝ) (t0 - a)
  set v := min (1 : ℝ) (1 + t0 - a)
  have hu0 : 0 ≤ u := le_max_left _ _
  have hut0 : u ≤ t0 := max_le ht0.1 (by linarith)
  have ht0v : t0 ≤ v := le_min ht0.2 (by linarith)
  have hv1 : v ≤ 1 := min_le_left _ _
  have hI1 : ∫ t in u..t0, (a - t0 + t) ^ 2 ≤ ∫ t in u..t0, (g t) ^ 2 := by
    refine intervalIntegral.integral_mono_on hut0
      (Continuous.intervalIntegrable (by continuity) _ _)
      (hg_int.mono_set (uIcc_sub_01 hu0 hut0 ht0.2)) fun t ht => ?_
    have hlow : 0 ≤ a - t0 + t := by
      have : t0 - a ≤ u := le_max_right _ _
      linarith [ht.1]
    have hge : g t ≤ -(a - t0 + t) := by
      have hFm : discF z t ≤ discF z t0 := discF_mono z ht.2
      dsimp [g, a]; linarith
    nlinarith
  have hI2 : ∫ t in v..1, (a - 1 - t0 + t) ^ 2 ≤ ∫ t in v..1, (g t) ^ 2 := by
    by_cases hv_one : v = 1
    · simp [hv_one]
    · have hv_eq : v = 1 + t0 - a := min_eq_right (by
        by_contra hneg
        push Not at hneg
        exact hv_one (min_eq_left hneg.le))
      refine intervalIntegral.integral_mono_on hv1
        (Continuous.intervalIntegrable (by continuity) _ _)
        (hg_int.mono_set (uIcc_sub_01 (ht0.1.trans ht0v) hv1 le_rfl)) fun t ht => ?_
      have hlow : 0 ≤ a - 1 - t0 + t := by linarith [ht.1, hv_eq]
      have hge : g t ≤ -(a - 1 - t0 + t) := by
        have hF1 : discF z t ≤ 1 := discF_le_one hL z t
        have hFt0 : 0 ≤ discF z t0 := discF_nonneg z t0
        dsimp [g, a]; linarith
      nlinarith
  have hsplit : (∫ t in u..t0, (g t) ^ 2) + (∫ t in v..1, (g t) ^ 2) ≤
      ∫ t in (0 : ℝ)..1, (g t) ^ 2 := by
    have hut0' : ∫ t in u..t0, (g t) ^ 2 ≤ ∫ t in (0 : ℝ)..t0, (g t) ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_int.mono_set (uIcc_sub_01 le_rfl hu0 (hut0.trans ht0.2)))
        (hg_int.mono_set (uIcc_sub_01 hu0 hut0 ht0.2))]
      exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hu0 fun t _ => sq_nonneg _)
    have hv1' : ∫ t in v..1, (g t) ^ 2 ≤ ∫ t in t0..1, (g t) ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_int.mono_set (uIcc_sub_01 ht0.1 ht0v hv1))
        (hg_int.mono_set (uIcc_sub_01 (ht0.1.trans ht0v) hv1 le_rfl))]
      exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ht0v fun t _ => sq_nonneg _)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_int.mono_set (uIcc_sub_01 le_rfl ht0.1 ht0.2))
      (hg_int.mono_set (uIcc_sub_01 ht0.1 ht0.2 le_rfl))
    calc (∫ t in u..t0, (g t) ^ 2) + (∫ t in v..1, (g t) ^ 2)
        ≤ (∫ t in (0 : ℝ)..t0, (g t) ^ 2) + (∫ t in t0..1, (g t) ^ 2) :=
          add_le_add hut0' hv1'
      _ = ∫ t in (0 : ℝ)..1, (g t) ^ 2 := hadd
  have hcalc1 : ∫ t in u..t0, (a - t0 + t) ^ 2 = ∫ t in u..t0, (t0 - a - t) ^ 2 := by
    congr 1; ext t; ring
  have hcalc2 : ∫ t in v..1, (a - 1 - t0 + t) ^ 2 = ∫ t in v..1, (1 + t0 - a - t) ^ 2 := by
    congr 1; ext t; ring
  rw [hcalc1, integral_sub_sq_eq (t0 - a) u t0] at hI1
  rw [hcalc2, integral_sub_sq_eq (1 + t0 - a) v 1] at hI2
  have hsum_val : ((t0 - a - u) ^ 3 - (t0 - a - t0) ^ 3) / 3 +
      ((1 + t0 - a - v) ^ 3 - (1 + t0 - a - 1) ^ 3) / 3 = a ^ 3 / 3 := by
    by_cases hcase : a ≤ t0
    · have hu_eq : u = t0 - a := max_eq_right (by linarith)
      have hv_eq : v = 1 := min_eq_left (by linarith)
      rw [hu_eq, hv_eq]; ring
    · have hu_eq : u = 0 := max_eq_left (by linarith)
      have hv_eq : v = 1 + t0 - a := min_eq_right (by linarith)
      rw [hu_eq, hv_eq]; ring
  calc (-(discF z t0 - t0 - c)) ^ 3 / 3
      = ((t0 - a - u) ^ 3 - (t0 - a - t0) ^ 3) / 3 +
          ((1 + t0 - a - v) ^ 3 - (1 + t0 - a - 1) ^ 3) / 3 := hsum_val.symm
    _ ≤ (∫ t in u..t0, (g t) ^ 2) + (∫ t in v..1, (g t) ^ 2) := add_le_add hI1 hI2
    _ ≤ ∫ t in (0 : ℝ)..1, (g t) ^ 2 := hsplit

private lemma abs_g_cube_le {L : ℕ} (hL : 0 < L) (z : Fin L → ℝ)
    (c : ℝ) (hc : c = ∫ x in (0 : ℝ)..1, (discF z x - x))
    {t0 : ℝ} (ht0 : t0 ∈ Icc (0 : ℝ) 1) :
    |discF z t0 - t0 - c| ^ 3 ≤ 3 * ∫ t in (0 : ℝ)..1, (discF z t - t - c) ^ 2 := by
  by_cases h0 : 0 ≤ discF z t0 - t0 - c
  · rw [abs_of_nonneg h0]
    linarith [integral_sq_ge_of_nonneg_point hL z c hc ht0 h0]
  · push Not at h0
    rw [abs_of_neg h0]
    linarith [integral_sq_ge_of_neg_point hL z c hc ht0 h0.le]

private lemma integral_cexp_mul {α : ℂ} (hα : α ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Complex.exp (α * (x : ℂ)) =
      (Complex.exp (α * (b : ℂ)) - Complex.exp (α * (a : ℂ))) / α := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun s : ℝ => Complex.exp (α * (s : ℂ)) / α)
        (Complex.exp (α * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => α * (s : ℂ)) α x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul α
    have h2 := (h1.cexp).div_const α
    rwa [mul_div_cancel_right₀ _ hα] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by continuity) _ _)]
  ring

private lemma fourierCoeffOn_disc_eq {L : ℕ} (hL : 0 < L) (z : Fin L → ℝ)
    (hz0 : ∀ j, 0 ≤ z j) (hz1 : ∀ j, z j < 1)
    (c : ℝ) (hc : c = ∫ x in (0 : ℝ)..1, (discF z x - x)) (i : ℤ) (hi : i ≠ 0) :
    fourierCoeffOn zero_lt_one (fun t => ((discF z t - t - c : ℝ) : ℂ)) i =
      (∑ j : Fin L, Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (z j : ℂ))) /
        (2 * Real.pi * Complex.I * (i : ℂ) * (L : ℂ)) := by
  have hiC : (i : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hi
  set α : ℂ := -2 * Real.pi * Complex.I * (i : ℂ)
  have hα : α ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hiC
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul, fourier_coe_apply, Complex.ofReal_one,
    Int.cast_neg]
  have hrew : (fun x : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * -(i : ℂ) * (x : ℂ)) *
        ((discF z x - x - c : ℝ) : ℂ)) =
      fun x : ℝ => Complex.exp (α * (x : ℂ)) * ((discF z x - x : ℝ) : ℂ) -
        (c : ℂ) * Complex.exp (α * (x : ℂ)) := by
    ext x
    simp only [Complex.ofReal_sub, α]
    ring
  rw [hrew]
  have hG_int : IntervalIntegrable (fun x : ℝ =>
      Complex.exp (α * (x : ℂ)) * ((discF z x - x : ℝ) : ℂ)) volume 0 1 := by
    have hGc : IntervalIntegrable (fun x : ℝ => ((discF z x - x : ℝ) : ℂ)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact Complex.ofRealCLM.integrable_comp
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegrable_discG hL z))
    exact hGc.continuousOn_mul (Continuous.continuousOn (by continuity))
  have hc_int : IntervalIntegrable (fun x : ℝ =>
      (c : ℂ) * Complex.exp (α * (x : ℂ))) volume 0 1 :=
    Continuous.intervalIntegrable (by continuity) _ _
  rw [intervalIntegral.integral_sub hG_int hc_int]
  have hc_zero : ∫ x in (0 : ℝ)..1, (c : ℂ) * Complex.exp (α * (x : ℂ)) = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_cexp_mul hα]
    have hexp : Complex.exp (α * (1 : ℝ)) = Complex.exp (α * (0 : ℝ)) := by
      simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [show α = (-i : ℤ) * (2 * Real.pi * Complex.I) by simp [α]; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-i)
    rw [hexp, sub_self, zero_div, mul_zero]
  rw [hc_zero, sub_zero]
  have hsplit : (fun x : ℝ => Complex.exp (α * (x : ℂ)) * ((discF z x - x : ℝ) : ℂ)) =
      fun x : ℝ => ((L : ℂ)⁻¹) * ∑ j : Fin L,
        (if z j < x then Complex.exp (α * (x : ℂ)) else 0) -
        (x : ℂ) * Complex.exp (α * (x : ℂ)) := by
    ext x
    simp only [discF, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum]
    rw [mul_sub, mul_left_comm (Complex.exp (α * (x : ℂ))) ((L : ℂ)⁻¹), Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · ring
  rw [hsplit]
  have hind_int : ∀ j : Fin L, IntervalIntegrable
      (fun x : ℝ => if z j < x then Complex.exp (α * (x : ℂ)) else 0) volume 0 1 := by
    intro j
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (MemLp.of_bound (p := ⊤) ?_ 1 ?_).integrable le_top
    · refine Measurable.aestronglyMeasurable ?_
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (by fun_prop) measurable_const
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with x _
      split_ifs
      · rw [Complex.norm_exp]
        have hre : (α * (x : ℂ)).re = 0 := by
          simp [α, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        simp [hre]
      · simp
  have hsum_int : IntervalIntegrable (fun x : ℝ => ((L : ℂ)⁻¹) *
      ∑ j : Fin L, if z j < x then Complex.exp (α * (x : ℂ)) else 0) volume 0 1 := by
    simpa only [Finset.sum_apply] using
      (IntervalIntegrable.sum Finset.univ fun j _ => hind_int j).const_mul ((L : ℂ)⁻¹)
  have hx_int : IntervalIntegrable (fun x : ℝ => (x : ℂ) * Complex.exp (α * (x : ℂ)))
      volume 0 1 := Continuous.intervalIntegrable (by continuity) _ _
  rw [intervalIntegral.integral_sub hsum_int hx_int, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun j _ => hind_int j)]
  have hj_val : ∀ j : Fin L,
      ∫ x in (0 : ℝ)..1, (if z j < x then Complex.exp (α * (x : ℂ)) else 0) =
        (1 - Complex.exp (α * (z j : ℂ))) / α := by
    intro j
    have hz0j : 0 ≤ z j := hz0 j
    have hz1j : z j ≤ 1 := (hz1 j).le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hind_int j).mono_set (uIcc_sub_01 le_rfl hz0j hz1j))
      ((hind_int j).mono_set (uIcc_sub_01 hz0j hz1j le_rfl))]
    have h0z : ∫ x in (0 : ℝ)..z j, (if z j < x then Complex.exp (α * (x : ℂ)) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hz0j]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      rw [ite_eq_right (not_lt.mpr hx.2)]
    have hz1_int : ∫ x in z j..1, (if z j < x then Complex.exp (α * (x : ℂ)) else 0) =
        ∫ x in z j..1, Complex.exp (α * (x : ℂ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [uIoc_of_le hz1j] at hx
      rw [ite_eq_left hx.1]
    rw [h0z, zero_add, hz1_int, integral_cexp_mul hα]
    have hexp1 : Complex.exp (α * (1 : ℝ)) = 1 := by
      simp only [Complex.ofReal_one, mul_one]
      rw [show α = (-i : ℤ) * (2 * Real.pi * Complex.I) by simp [α]; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-i)
    rw [hexp1]
  have hx_val : ∫ x in (0 : ℝ)..1, (x : ℂ) * Complex.exp (α * (x : ℂ)) = 1 / α := by
    have hu : ContinuousOn (fun x : ℝ => (x : ℂ)) (uIcc 0 1) := by fun_prop
    have hv : ContinuousOn (fun x : ℝ => Complex.exp (α * (x : ℂ)) / α) (uIcc 0 1) := by fun_prop
    have hu' : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
        HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) x := fun x _ =>
      Complex.ofRealCLM.hasDerivAt
    have hv' : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
        HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ)) / α)
          (Complex.exp (α * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ => α * (x : ℂ)) α x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul α
      have h2 := (h1.cexp).div_const α
      rwa [mul_div_cancel_right₀ _ hα] at h2
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv hu' hv'
      (Continuous.intervalIntegrable (by continuity) _ _)
      (Continuous.intervalIntegrable (by continuity) _ _)]
    have hexp1 : Complex.exp (α * (1 : ℝ)) = 1 := by
      simp only [Complex.ofReal_one, mul_one]
      rw [show α = (-i : ℤ) * (2 * Real.pi * Complex.I) by simp [α]; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-i)
    have hrem : ∫ x in (0 : ℝ)..1, (1 : ℂ) * (Complex.exp (α * (x : ℂ)) / α) = 0 := by
      simp only [one_mul]
      rw [intervalIntegral.integral_div, integral_cexp_mul hα, hexp1]
      simp
    rw [hrem, sub_zero, hexp1, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, sub_zero]
    ring
  simp_rw [hj_val, hx_val]
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hsum_split : (∑ j : Fin L, (1 - Complex.exp (α * (z j : ℂ)))) =
      (L : ℂ) - ∑ j : Fin L, Complex.exp (α * (z j : ℂ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  -- Simplify algebraically
  calc (L : ℂ)⁻¹ * (∑ j : Fin L, (1 - Complex.exp (α * (z j : ℂ))) / α) - 1 / α
      = (L : ℂ)⁻¹ * (∑ j : Fin L, (1 - Complex.exp (α * (z j : ℂ)))) / α - 1 / α := by
          rw [← Finset.sum_div, mul_div_assoc]
    _ = (L : ℂ)⁻¹ * ((L : ℂ) - ∑ j : Fin L, Complex.exp (α * (z j : ℂ))) / α - 1 / α := by
          rw [hsum_split]
    _ = (∑ j : Fin L, Complex.exp (α * (z j : ℂ))) / (-α * (L : ℂ)) := by
          field_simp [hL_ne, hα]
          ring
    _ = (∑ j : Fin L, Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (z j : ℂ))) /
          (2 * Real.pi * Complex.I * (i : ℂ) * (L : ℂ)) := by
          simp only [α, neg_mul, neg_neg]

private lemma parseval_disc_g {L : ℕ} (hL : 0 < L) (z : Fin L → ℝ)
    (hz0 : ∀ j, 0 ≤ z j) (hz1 : ∀ j, z j < 1)
    (c : ℝ) (hc : c = ∫ x in (0 : ℝ)..1, (discF z x - x)) :
    ∫ t in (0 : ℝ)..1, (discF z t - t - c) ^ 2 =
      (1 / (2 * Real.pi ^ 2 * (L : ℝ) ^ 2)) *
        ∑' h : ℕ+, ‖∑ j : Fin L,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ ^ 2 /
            (h : ℝ) ^ 2 := by
  set g : ℝ → ℝ := fun t => discF z t - t - c
  set gc : ℝ → ℂ := fun t => (g t : ℂ)
  have hL2 : MemLp gc 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have hg_meas : AEStronglyMeasurable gc (volume.restrict (Ioc (0 : ℝ) 1)) := by
      have hm : Measurable g :=
        ((discF_measurable z).sub measurable_id).sub (measurable_const (a := c))
      exact (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    refine MemLp.of_bound hg_meas (1 + 1 + |c|) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    rw [Complex.norm_real, Real.norm_eq_abs]
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hF : |discF z t| ≤ 1 := abs_le.mpr
      ⟨by linarith [discF_nonneg z t], discF_le_one hL z t⟩
    calc |discF z t - t - c| ≤ |discF z t - t| + |c| := abs_sub _ _
      _ ≤ |discF z t| + |t| + |c| := by gcongr; exact abs_sub _ _
      _ ≤ 1 + 1 + |c| := by gcongr
  have hparseval := hasSum_sq_fourierCoeffOn zero_lt_one hL2
  simp only [sub_zero, inv_one, one_smul] at hparseval
  have hlhs : ∫ x in (0 : ℝ)..1, ‖gc x‖ ^ 2 = ∫ t in (0 : ℝ)..1, (g t) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hlhs] at hparseval
  have h0 : fourierCoeffOn zero_lt_one gc 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul, neg_zero, fourier_zero, smul_eq_mul,
      one_mul, gc, g]
    rw [intervalIntegral.integral_ofReal]
    have h0_eq : ∫ x in (0 : ℝ)..1, (discF z x - x - c) = 0 := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_discG hL z) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, ← hc, sub_self]
    rw [h0_eq, Complex.ofReal_zero]
  have hnorm_symm : ∀ h : ℕ+,
      ‖fourierCoeffOn zero_lt_one gc (h : ℤ)‖ ^ 2 =
        ‖∑ j : Fin L, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ ^ 2 /
          (4 * Real.pi ^ 2 * (h : ℝ) ^ 2 * (L : ℝ) ^ 2) := by
    intro h
    rw [fourierCoeffOn_disc_eq hL z hz0 hz1 c hc (h : ℤ) (Int.natCast_ne_zero.mpr h.ne_zero)]
    simp only [Int.cast_natCast]
    rw [norm_div, div_pow]
    congr 1
    · have hconj : ∑ j : Fin L,
          Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ)) =
          star (∑ j : Fin L, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))) := by
        simp only [Complex.star_def, map_sum, ← Complex.exp_conj]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.conj_natCast]
        ring
      rw [hconj, norm_star]
    · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_natCast]
      ring
  have hnorm_neg : ∀ h : ℕ+,
      ‖fourierCoeffOn zero_lt_one gc (-(h : ℤ))‖ ^ 2 =
        ‖fourierCoeffOn zero_lt_one gc (h : ℤ)‖ ^ 2 := by
    intro h
    rw [fourierCoeffOn_disc_eq hL z hz0 hz1 c hc (-(h : ℤ))
        (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr h.ne_zero)),
      fourierCoeffOn_disc_eq hL z hz0 hz1 c hc (h : ℤ) (Int.natCast_ne_zero.mpr h.ne_zero)]
    simp only [Int.cast_neg, Int.cast_natCast]
    rw [norm_div, norm_div, div_pow, div_pow]
    congr 1
    · have hconj : ∑ j : Fin L,
          Complex.exp (-2 * Real.pi * Complex.I * (-(h : ℂ)) * (z j : ℂ)) =
          star (∑ j : Fin L,
            Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))) := by
        simp only [Complex.star_def, map_sum, ← Complex.exp_conj]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
          Complex.conj_natCast]
        ring
      rw [hconj, norm_star]
    · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, norm_neg, Complex.norm_natCast]
  have htsum_final : ∫ t in (0 : ℝ)..1, (g t) ^ 2 =
      2 * ∑' h : ℕ+, ‖fourierCoeffOn zero_lt_one gc (h : ℤ)‖ ^ 2 := by
    have hs := hparseval.summable
    have htsum_eq := tsum_int_eq_zero_add_tsum_pnat
      (f := fun i : ℤ => ‖fourierCoeffOn zero_lt_one gc i‖ ^ 2) hs
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_add] at htsum_eq
    simp_rw [hnorm_neg] at htsum_eq
    rw [← two_mul] at htsum_eq
    rw [← hparseval.tsum_eq, htsum_eq]
  rw [htsum_final]
  simp_rw [hnorm_symm]
  have hconst : (fun h : ℕ+ =>
      ‖∑ j : Fin L, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ ^ 2 /
        (4 * Real.pi ^ 2 * (h : ℝ) ^ 2 * (L : ℝ) ^ 2)) =
      fun h : ℕ+ => (1 / (4 * Real.pi ^ 2 * (L : ℝ) ^ 2)) *
        (‖∑ j : Fin L, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ ^ 2 /
          (h : ℝ) ^ 2) := by
    ext h; ring
  rw [hconst, tsum_mul_left]
  ring

/-- **Discrepancy-energy inequality** (Section 5.1, eq. 37). -/
theorem discrepancy_energy_bound (L : ℕ) (z : Fin L → ℝ)
    (hz0 : ∀ j, 0 ≤ z j) (hz1 : ∀ j, z j < 1) :
    |∑ j : Fin L, (if z j < 1 / 2 then (1 : ℝ) else -1)| ≤
      3 * (L : ℝ) ^ (1 / 3 : ℝ) *
        (∑' h : ℕ+, ‖∑ j : Fin L,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ ^ 2 /
            (h : ℝ) ^ 2) ^ (1 / 3 : ℝ) := by
  by_cases hL0 : L = 0
  · subst hL0; simp
  have hL : 0 < L := Nat.pos_of_ne_zero hL0
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  set c : ℝ := ∫ x in (0 : ℝ)..1, (discF z x - x)
  set I : ℝ := ∫ t in (0 : ℝ)..1, (discF z t - t - c) ^ 2
  set E : ℝ := ∑' h : ℕ+, ‖∑ j : Fin L,
    Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ ^ 2 / (h : ℝ) ^ 2
  have hI_eq : I = (1 / (2 * Real.pi ^ 2 * (L : ℝ) ^ 2)) * E :=
    parseval_disc_g hL z hz0 hz1 c rfl
  have hF0 : discF z 0 = 0 := by
    unfold discF
    have hsum0 : ∑ j : Fin L, (if z j < 0 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => ite_eq_right (not_lt.mpr (hz0 j))
    rw [hsum0, mul_zero]
  have hsum_eq : ∑ j : Fin L, (if z j < 1 / 2 then (1 : ℝ) else -1) =
      2 * (L : ℝ) * ((discF z (1 / 2) - 1 / 2 - c) - (discF z 0 - 0 - c)) := by
    have h1 : ∑ j : Fin L, (if z j < 1 / 2 then (1 : ℝ) else -1) =
        2 * (∑ j : Fin L, (if z j < 1 / 2 then (1 : ℝ) else 0)) - L := by
      have : ∀ j : Fin L, (if z j < 1 / 2 then (1 : ℝ) else -1) =
          2 * (if z j < 1 / 2 then (1 : ℝ) else 0) - 1 := by
        intro j; split_ifs <;> norm_num
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_one]
    rw [h1, hF0]
    unfold discF
    field_simp [hL_pos.ne']
    ring
  have h12 : |discF z (1 / 2) - 1 / 2 - c| ^ 3 ≤ 3 * I :=
    abs_g_cube_le hL z c rfl ⟨by norm_num, by norm_num⟩
  have h0 : |discF z 0 - 0 - c| ^ 3 ≤ 3 * I :=
    abs_g_cube_le hL z c rfl ⟨le_rfl, zero_le_one⟩
  have hI_nonneg : 0 ≤ I :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have hE_nonneg : 0 ≤ E := tsum_nonneg fun h => by positivity
  have hdiff_cube : |∑ j : Fin L, (if z j < 1 / 2 then (1 : ℝ) else -1)| ^ 3 ≤
      27 * (L : ℝ) * E := by
    have htri : |(discF z (1 / 2) - 1 / 2 - c) - (discF z 0 - 0 - c)| ^ 3 ≤
        8 * (3 * I) := by
      have hle : |(discF z (1 / 2) - 1 / 2 - c) - (discF z 0 - 0 - c)| ≤
          2 * (3 * I) ^ (1 / 3 : ℝ) := by
        have h12' : |discF z (1 / 2) - 1 / 2 - c| ≤ (3 * I) ^ (1 / 3 : ℝ) := by
          rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
          exact (@Real.le_rpow_inv_iff_of_pos _ (3 * I) 3 (abs_nonneg _) (by positivity)
            (by norm_num)).mpr (by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h12)
        have h0' : |discF z 0 - 0 - c| ≤ (3 * I) ^ (1 / 3 : ℝ) := by
          rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
          exact (@Real.le_rpow_inv_iff_of_pos _ (3 * I) 3 (abs_nonneg _) (by positivity)
            (by norm_num)).mpr (by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h0)
        calc |(discF z (1 / 2) - 1 / 2 - c) - (discF z 0 - 0 - c)|
            ≤ |discF z (1 / 2) - 1 / 2 - c| + |discF z 0 - 0 - c| := abs_sub _ _
          _ ≤ 2 * (3 * I) ^ (1 / 3 : ℝ) := by linarith
      calc |(discF z (1 / 2) - 1 / 2 - c) - (discF z 0 - 0 - c)| ^ 3
          ≤ (2 * (3 * I) ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hle 3
        _ = 8 * ((3 * I) ^ (1 / 3 : ℝ)) ^ 3 := by ring
        _ = 8 * (3 * I) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith)]
            norm_num
    rw [hsum_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * L), mul_pow]
    have h8L : (2 * (L : ℝ)) ^ 3 * (8 * (3 * I)) = (96 / Real.pi ^ 2) * (L : ℝ) * E := by
      rw [hI_eq]
      field_simp [hL_pos.ne', Real.pi_ne_zero]
      ring
    have hpi : 96 / Real.pi ^ 2 ≤ 27 := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc (2 * (L : ℝ)) ^ 3 * |(discF z (1 / 2) - 1 / 2 - c) - (discF z 0 - 0 - c)| ^ 3
        ≤ (2 * (L : ℝ)) ^ 3 * (8 * (3 * I)) := by gcongr
      _ = (96 / Real.pi ^ 2) * (L : ℝ) * E := h8L
      _ ≤ 27 * (L : ℝ) * E := by gcongr
  have hfinal : |∑ j : Fin L, (if z j < 1 / 2 then (1 : ℝ) else -1)| ≤
      (27 * (L : ℝ) * E) ^ (1 / 3 : ℝ) := by
    rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
    exact (@Real.le_rpow_inv_iff_of_pos _ (27 * (L : ℝ) * E) 3 (abs_nonneg _) (by positivity)
      (by norm_num)).mpr (by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hdiff_cube)
  calc |∑ j : Fin L, (if z j < 1 / 2 then (1 : ℝ) else -1)|
      ≤ (27 * (L : ℝ) * E) ^ (1 / 3 : ℝ) := hfinal
    _ = 27 ^ (1 / 3 : ℝ) * (L : ℝ) ^ (1 / 3 : ℝ) * E ^ (1 / 3 : ℝ) := by
        rw [Real.mul_rpow (by positivity) hE_nonneg, Real.mul_rpow (by norm_num) hL_pos.le]
    _ = 3 * (L : ℝ) ^ (1 / 3 : ℝ) * E ^ (1 / 3 : ℝ) := by
        have h27 : (27 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
          rw [show (27 : ℝ) = 3 ^ 3 by norm_num, ← Real.rpow_natCast (3 : ℝ) 3,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h27]

end DiscrepancyEnergy

section ColumnBound

/-- Distance of $h c_n \bmod n$ to the nearest multiple of $n$. -/
def s_n (p n h : ℕ) : ℕ :=
  min ((h * c_n p n) % n) (n - (h * c_n p n) % n)

/-- Column energy majorant $\Gamma_n$ (Section 5.2, eq. 40). -/
noncomputable def Gamma_n (p N V n : ℕ) : ℝ :=
  2 / (N : ℝ) +
    (1 / (V : ℝ) ^ 2) * ∑ h ∈ Finset.Icc 1 (N / 2),
      (1 / (h : ℝ) ^ 2) * min ((V : ℝ) ^ 2) ((N : ℝ) ^ 2 / (s_n p n h : ℝ) ^ 2)

lemma c_n_spec {p n : ℕ} (hp : p.Prime) (hn1 : 1 ≤ n) (hnp : n < p) :
    n ∣ p * c_n p n + 1 := by
  have : NeZero n := ⟨by omega⟩
  have hcop : Nat.Coprime p n :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn1 hnp)
  have hunit : IsUnit (p : ZMod n) := (ZMod.isUnit_iff_coprime p n).mpr hcop
  have hz : ((p * c_n p n + 1 : ℕ) : ZMod n) = 0 := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, c_n, ZMod.natCast_zmod_val]
    rw [mul_neg, ZMod.mul_inv_of_unit _ hunit, neg_add_cancel]
  exact (ZMod.natCast_eq_zero_iff (p * c_n p n + 1) n).mp hz

lemma c_n_coprime {p n : ℕ} (hp : p.Prime) (hn1 : 1 ≤ n) (hnp : n < p) :
    Nat.Coprime (c_n p n) n := by
  have hdvd : n ∣ p * c_n p n + 1 := c_n_spec hp hn1 hnp
  refine Nat.coprime_of_dvd fun q hq hqc hqn => ?_
  have h1 : q ∣ p * c_n p n + 1 := hqn.trans hdvd
  have h2 : q ∣ p * c_n p n := hqc.mul_left p
  exact hq.not_dvd_one ((Nat.dvd_add_right h2).mp h1)

lemma s_n_pos {p N n h : ℕ} (hp : p.Prime) (hN : 2 ≤ N) (hn1 : N < n) (hn2 : n ≤ 2 * N)
    (hnp : n < p) (hnodd : Odd n) (hh1 : 1 ≤ h) (hh2 : h ≤ N / 2) :
    1 ≤ s_n p n h ∧ s_n p n h < N := by
  have hcop : Nat.Coprime (c_n p n) n := c_n_coprime hp (by omega) hnp
  have hn_lt : h < n := by omega
  have hndvd : ¬ n ∣ h * c_n p n := by
    intro hdiv
    have hdiv' : n ∣ h := hcop.symm.dvd_of_dvd_mul_right hdiv
    exact Nat.not_dvd_of_pos_of_lt hh1 hn_lt hdiv'
  have hmod_pos : 0 < (h * c_n p n) % n :=
    Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
  have hmod_lt : (h * c_n p n) % n < n := Nat.mod_lt _ (by omega)
  have hs_pos : 1 ≤ s_n p n h := by
    unfold s_n
    omega
  have hs_lt : s_n p n h < N := by
    unfold s_n
    obtain ⟨m, hm⟩ := hnodd
    have : 2 * min ((h * c_n p n) % n) (n - (h * c_n p n) % n) ≤ n := by omega
    omega
  exact ⟨hs_pos, hs_lt⟩

private noncomputable def z_v (p n v : ℕ) : ℝ :=
  (((v * c_n p n * ((n + 1) / 2)) % n : ℕ) : ℝ) / (n : ℝ)

private lemma z_v_bounds {p n v : ℕ} (hn : 1 ≤ n) :
    0 ≤ z_v p n v ∧ z_v p n v < 1 := by
  unfold z_v
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity : (0 : ℝ) < n)]
  exact_mod_cast Nat.mod_lt _ hn

private lemma eps_eq_half_sign {p n v : ℕ} (hnodd : Odd n) :
    eps p n v = if z_v p n v < 1 / 2 then (1 : ℝ) else -1 := by
  unfold eps z_v
  obtain ⟨m, hm⟩ := hnodd
  have hn_pos : 0 < n := by omega
  have hhalf : (n + 1) / 2 = m + 1 := by omega
  set r := (v * c_n p n) % n
  have hr_lt : r < n := Nat.mod_lt _ hn_pos
  have hmod_eq : (v * c_n p n * ((n + 1) / 2)) % n = (r * (m + 1)) % n := by
    rw [hhalf, Nat.mul_mod _ (m + 1), Nat.mul_mod r (m + 1), Nat.mod_mod]
  rw [hmod_eq]
  by_cases hev : Even r
  · rw [ite_eq_left hev]
    obtain ⟨k, hk⟩ := hev
    have hk_le : k ≤ m := by omega
    have hrm : (r * (m + 1)) % n = k := by
      have : r * (m + 1) = n * k + k := by rw [hk, hm]; ring
      rw [this, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hrm, ite_eq_left]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by omega : k * 2 < 1 * n)
  · rw [ite_eq_right hev]
    have hodd_r : Odd r := Nat.not_even_iff_odd.mp hev
    obtain ⟨k, hk⟩ := hodd_r
    have hk_lt : k < m := by omega
    have hrm : (r * (m + 1)) % n = k + m + 1 := by
      have : r * (m + 1) = n * k + (k + m + 1) := by rw [hk, hm]; ring
      rw [this, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hrm, ite_eq_right]
    push Not
    rw [le_div_iff₀ (by positivity)]
    have h2 : (n : ℝ) ≤ 2 * ((k + m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (k + m + 1))
    linarith

private lemma z_v_arith_prog {p n v0 j : ℕ} (hnodd : Odd n) :
    ∃ a : ℕ, ((v0 + 2 * j) * c_n p n * ((n + 1) / 2)) % n =
      (a + j * c_n p n) % n := by
  refine ⟨v0 * c_n p n * ((n + 1) / 2), ?_⟩
  obtain ⟨m, hm⟩ := hnodd
  have h2half : 2 * ((n + 1) / 2) = n + 1 := by omega
  have heq : (v0 + 2 * j) * c_n p n * ((n + 1) / 2) =
      n * (j * c_n p n) + (v0 * c_n p n * ((n + 1) / 2) + j * c_n p n) := by
    calc (v0 + 2 * j) * c_n p n * ((n + 1) / 2)
        = v0 * c_n p n * ((n + 1) / 2) + j * c_n p n * (2 * ((n + 1) / 2)) := by ring
      _ = v0 * c_n p n * ((n + 1) / 2) + j * c_n p n * (n + 1) := by rw [h2half]
      _ = n * (j * c_n p n) + (v0 * c_n p n * ((n + 1) / 2) + j * c_n p n) := by ring
  rw [heq, Nat.mul_add_mod]

private lemma exp_two_pi_I_mod {n m : ℕ} (hn : 0 < n) (h : ℕ+) :
    Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((m % n : ℕ) : ℂ) / (n : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((m : ℂ) / (n : ℂ))) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdiv : (m : ℂ) / (n : ℂ) = ((m % n : ℕ) : ℂ) / (n : ℂ) + ((m / n : ℕ) : ℂ) := by
    have hnat : (m : ℂ) = ((m / n : ℕ) : ℂ) * (n : ℂ) + ((m % n : ℕ) : ℂ) := by
      exact_mod_cast (Nat.div_add_mod' m n).symm
    rw [hnat, add_div, mul_div_cancel_right₀ _ hnC, add_comm]
  have hdiff : 2 * Real.pi * Complex.I * (h : ℂ) * ((m : ℂ) / (n : ℂ)) =
      2 * Real.pi * Complex.I * (h : ℂ) * (((m % n : ℕ) : ℂ) / (n : ℂ)) +
        ((((h : ℕ) * (m / n) : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hz : ((((h : ℕ) * (m / n) : ℕ) : ℤ) : ℂ) = (h : ℂ) * ((m / n : ℕ) : ℂ) := by
      rw [Int.cast_natCast, Nat.cast_mul]
    rw [hdiv, hz]
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_exp_sub_one_eq {θ : ℝ} :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha : Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) := by push_cast; ring
    have hb : Complex.I * ((θ / 2 : ℝ) : ℂ) + -Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 := by ring
    rw [ha, hb, Complex.exp_zero]
  have h2 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I by ring,
      show -Complex.I * ((θ / 2 : ℝ) : ℂ) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [h1, h2, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma sum_Ioc_telescope (m M : ℕ) (hmM : m ≤ M) (_hm : 1 ≤ m) :
    ∑ k ∈ Finset.Ioc m M, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
      1 / (m : ℝ) - 1 / (M : ℝ) := by
  induction M, hmM using Nat.le_induction with
  | base => simp
  | succ M hle ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih]
    have hM1 : M + 1 - 1 = M := by omega
    rw [hM1]
    ring

private lemma sum_tail_inv_sq_le {m : ℕ} (hm : 1 ≤ m) :
    ∑' h : ℕ+, (if m < (h : ℕ) then (1 : ℝ) / (h : ℝ) ^ 2 else 0) ≤ 1 / (m : ℝ) := by
  have hs : Summable (fun h : ℕ+ => if m < (h : ℕ) then (1 : ℝ) / (h : ℝ) ^ 2 else 0) := by
    refine Summable.of_nonneg_of_le (fun h => by split_ifs <;> positivity)
      (fun h => by split_ifs <;> [exact le_rfl; positivity]) ?_
    have hsNat : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    exact hsNat.comp_injective (fun a b hab => PNat.coe_injective hab)
  refine hs.tsum_le_of_sum_le ?_
  intro s
  let M := max m (Finset.sup s (fun h : ℕ+ => (h : ℕ)))
  let sNat : Finset ℕ := s.image (fun h : ℕ+ => (h : ℕ))
  have hsub : sNat ⊆ Finset.Ioc 0 M := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨h, hh, rfl⟩
    exact Finset.mem_Ioc.mpr ⟨h.pos, le_trans (Finset.le_sup hh) (le_max_right _ _)⟩
  calc ∑ h ∈ s, (if m < (h : ℕ) then (1 : ℝ) / (h : ℝ) ^ 2 else 0)
      = ∑ k ∈ sNat, (if m < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) := by
        rw [Finset.sum_image (fun a _ b _ hab => PNat.coe_injective hab)]
    _ ≤ ∑ k ∈ Finset.Ioc 0 M, (if m < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity
    _ = ∑ k ∈ Finset.Ioc m M, (1 : ℝ) / (k : ℝ) ^ 2 := by
        have hfilt : (Finset.Ioc 0 M).filter (fun k => m < k) = Finset.Ioc m M := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
        rw [← hfilt, Finset.sum_filter]
    _ ≤ ∑ k ∈ Finset.Ioc m M, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_Ioc] at hk
        have hk2 : 2 ≤ k := by omega
        have hk1 : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
        have hk0 : (0 : ℝ) < k := by positivity
        have hsub1 : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
          have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
          linarith
        have hdiff : 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) =
            1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
          field_simp [hk1.ne', hk0.ne']
          linarith
        rw [hdiff]
        refine div_le_div_of_nonneg_left zero_le_one (mul_pos hk1 hk0) ?_
        have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
        nlinarith
    _ = 1 / (m : ℝ) - 1 / (M : ℝ) := sum_Ioc_telescope m M (le_max_left _ _) hm
    _ ≤ 1 / (m : ℝ) := sub_le_self _ (by positivity)

private lemma abel_summation_decreasing {m : ℕ} (f : ℕ → ℝ) (v : ℕ → ℕ)
    (hv_mono : ∀ i j, i < j → j < m → v i < v j)
    (V : ℕ) (hV : 1 ≤ V) (hv_gt : ∀ i, i < m → V < v i)
    (M : ℝ) (hM : 0 ≤ M)
    (hpref : ∀ k ≤ m, |∑ i ∈ Finset.range k, f i| ≤ M) :
    |∑ i ∈ Finset.range m, f i / (v i : ℝ)| ≤ M / (V : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0; simp; positivity
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
  set S : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), f i
  have hS : ∀ k < m, |S k| ≤ M := fun k hk => hpref (k + 1) hk
  have hid : ∑ i ∈ Finset.range m, f i / (v i : ℝ) =
      S (m - 1) / (v (m - 1) : ℝ) +
        ∑ i ∈ Finset.range (m - 1), S i * (1 / (v i : ℝ) - 1 / (v (i + 1) : ℝ)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    clear hm hm0
    induction k with
    | zero => simp [S]
    | succ k ih =>
      have ih' := ih (fun i j hij hj => hv_mono i j hij (by omega))
        (fun i hi => hv_gt i (by omega)) (fun r hr => hpref r (by omega))
        (fun r hr => hS r (by omega))
      rw [Finset.sum_range_succ, ih']
      simp only [Nat.add_one_sub_one]
      rw [Finset.sum_range_succ]
      have hfk : f (k + 1) = S (k + 1) - S k := by
        dsimp [S]
        rw [Finset.sum_range_succ]
        ring
      rw [hfk]
      ring
  rw [hid]
  have htri : |S (m - 1) / (v (m - 1) : ℝ) +
      ∑ i ∈ Finset.range (m - 1), S i * (1 / (v i : ℝ) - 1 / (v (i + 1) : ℝ))| ≤
      M * (1 / (v (m - 1) : ℝ) +
        ∑ i ∈ Finset.range (m - 1), (1 / (v i : ℝ) - 1 / (v (i + 1) : ℝ))) := by
    calc |S (m - 1) / (v (m - 1) : ℝ) +
          ∑ i ∈ Finset.range (m - 1), S i * (1 / (v i : ℝ) - 1 / (v (i + 1) : ℝ))|
        ≤ |S (m - 1) / (v (m - 1) : ℝ)| +
            |∑ i ∈ Finset.range (m - 1), S i * (1 / (v i : ℝ) - 1 / (v (i + 1) : ℝ))| :=
          abs_add_le _ _
      _ ≤ M / (v (m - 1) : ℝ) +
            ∑ i ∈ Finset.range (m - 1), |S i * (1 / (v i : ℝ) - 1 / (v (i + 1) : ℝ))| := by
          gcongr
          · have hvm_pos : (0 : ℝ) < (v (m - 1) : ℝ) := by
              exact_mod_cast lt_of_lt_of_le (by omega : 0 < V) (hv_gt (m - 1) (by omega)).le
            rw [abs_div, abs_of_pos hvm_pos]
            exact div_le_div_of_nonneg_right (hS (m - 1) (by omega)) (by positivity)
          · exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ M / (v (m - 1) : ℝ) +
            ∑ i ∈ Finset.range (m - 1), M * (1 / (v i : ℝ) - 1 / (v (i + 1) : ℝ)) := by
          gcongr with i hi
          rw [Finset.mem_range] at hi
          have hvi : (0 : ℝ) < v i := by
            exact_mod_cast lt_of_lt_of_le (by omega : 0 < V) (hv_gt i (by omega)).le
          have hvi1 : (0 : ℝ) < v (i + 1) := by
            exact_mod_cast lt_of_lt_of_le (by omega : 0 < V) (hv_gt (i + 1) (by omega)).le
          have hvle : (v i : ℝ) ≤ v (i + 1) := by
            exact_mod_cast (hv_mono i (i + 1) (by omega) (by omega)).le
          have hdiff_nonneg : 0 ≤ 1 / (v i : ℝ) - 1 / (v (i + 1) : ℝ) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hvi hvle)
          rw [abs_mul, abs_of_nonneg hdiff_nonneg]
          exact mul_le_mul_of_nonneg_right (hS i (by omega)) hdiff_nonneg
      _ = M * (1 / (v (m - 1) : ℝ) +
            ∑ i ∈ Finset.range (m - 1), (1 / (v i : ℝ) - 1 / (v (i + 1) : ℝ))) := by
          rw [← Finset.mul_sum]; ring
  have htel : 1 / (v (m - 1) : ℝ) +
      ∑ i ∈ Finset.range (m - 1), (1 / (v i : ℝ) - 1 / (v (i + 1) : ℝ)) = 1 / (v 0 : ℝ) := by
    have : ∀ d : ℕ, 1 / (v d : ℝ) +
        ∑ i ∈ Finset.range d, (1 / (v i : ℝ) - 1 / (v (i + 1) : ℝ)) = 1 / (v 0 : ℝ) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ]
        linarith
    exact this (m - 1)
  rw [htel] at htri
  calc |S (m - 1) / (v (m - 1) : ℝ) +
        ∑ i ∈ Finset.range (m - 1), S i * (1 / (v i : ℝ) - 1 / (v (i + 1) : ℝ))|
      ≤ M * (1 / (v 0 : ℝ)) := htri
    _ ≤ M * (1 / (V : ℝ)) := by
        gcongr
        exact_mod_cast (hv_gt 0 hm).le
    _ = M / (V : ℝ) := by ring

/-- **Single-column bound** (Section 5.2, eq. 41). -/
theorem column_bound (p N V n a b : ℕ) (hp : p.Prime) (hN : 2 ≤ N) (hNeven : Even N)
    (hV : 1 ≤ V) (hn1 : N < n) (hn2 : n ≤ 2 * N) (hnp : n < p) (hnodd : Odd n)
    (ha : V ≤ a) (hb : b ≤ 2 * V) :
    |∑ v ∈ (Finset.Ioc a b).filter Odd, eps p n v / (v : ℝ)| ≤
      3 * (Gamma_n p N V n) ^ (1 / 3 : ℝ) := by
  have hGamma_nonneg : 0 ≤ Gamma_n p N V n := by
    unfold Gamma_n
    refine add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun h _ => ?_))
    exact mul_nonneg (by positivity) (le_min (by positivity) (by positivity))
  set J := (Finset.Ioc a b).filter Odd
  by_cases hJ : J = ∅
  · rw [hJ, Finset.sum_empty, abs_zero]
    positivity
  obtain ⟨v0, hv0_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
  let L := J.card
  -- Express J as {v0_min + 2 * i | i < L}
  let v0_min := J.min' (Finset.nonempty_iff_ne_empty.mpr hJ)
  have hv0_min_mem : v0_min ∈ J := Finset.min'_mem J _
  have hv0_min_odd : Odd v0_min := (Finset.mem_filter.mp hv0_min_mem).2
  have hv0_min_Ioc : v0_min ∈ Finset.Ioc a b := (Finset.mem_filter.mp hv0_min_mem).1
  have hJ_eq : J = (Finset.range L).image (fun i => v0_min + 2 * i) := by
    -- Every element of J is v0_min + 2 * i for some i, and J has no gaps of odd numbers in
    -- [v0_min, b]
    have hmax_mem : J.max' (Finset.nonempty_iff_ne_empty.mpr hJ) ∈ J := Finset.max'_mem J _
    set vmax := J.max' (Finset.nonempty_iff_ne_empty.mpr hJ)
    have hvmax_odd : Odd vmax := (Finset.mem_filter.mp hmax_mem).2
    have hvmax_Ioc : vmax ∈ Finset.Ioc a b := (Finset.mem_filter.mp hmax_mem).1
    have hJ_sub : J = (Finset.range ((vmax - v0_min) / 2 + 1)).image (fun i => v0_min + 2 * i) := by
      ext v
      simp only [J, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hv
        have hv_min : v0_min ≤ v :=
          Finset.min'_le J v (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hv.1, hv.2⟩)
        have hv_max : v ≤ vmax :=
          Finset.le_max' J v (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hv.1, hv.2⟩)
        refine ⟨(v - v0_min) / 2, ?_, ?_⟩
        · obtain ⟨k1, hk1⟩ := hv0_min_odd
          obtain ⟨k2, hk2⟩ := hv.2
          obtain ⟨k3, hk3⟩ := hvmax_odd
          omega
        · obtain ⟨k1, hk1⟩ := hv0_min_odd
          obtain ⟨k2, hk2⟩ := hv.2
          omega
      · rintro ⟨i, hi, rfl⟩
        have hv_min_ge : a < v0_min := (Finset.mem_Ioc.mp hv0_min_Ioc).1
        have hv_max_le : vmax ≤ b := (Finset.mem_Ioc.mp hvmax_Ioc).2
        have hv_le_max : v0_min ≤ vmax := Finset.min'_le J vmax hmax_mem
        obtain ⟨k1, hk1⟩ := hv0_min_odd
        obtain ⟨k3, hk3⟩ := hvmax_odd
        refine ⟨⟨by omega, by omega⟩, ⟨k1 + i, by omega⟩⟩
    have hcard : L = (vmax - v0_min) / 2 + 1 := by
      dsimp [L]
      rw [hJ_sub, Finset.card_image_of_injective _ (fun x y hxy => by omega), Finset.card_range]
    rw [hcard]
    exact hJ_sub
  have hL_le_V : L ≤ V := by
    have hsub : J ⊆ Finset.Ioc a b := Finset.filter_subset _ _
    have hc1 : L ≤ (Finset.Ioc a b).card := Finset.card_le_card hsub
    -- Better: J has odd numbers in (a, b], so 2 * L - 1 ≤ b - a? Actually b - a ≤ V, and L ≤
    -- (b - a + 1) / 2 ≤ V!
    -- Even simpler: every v0_min + 2 * i ≤ b ≤ 2 * V and v0_min ≥ V + 1, so 2 * (L - 1) ≤ V -
    -- 1, hence L ≤ V!
    have hL0 : 0 < L := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ)
    have hlast : v0_min + 2 * (L - 1) ∈ J := by
      rw [hJ_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have hlast_le : v0_min + 2 * (L - 1) ≤ b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hlast).1).2
    have hv0_gt : a < v0_min := (Finset.mem_Ioc.mp hv0_min_Ioc).1
    omega
  rw [hJ_eq, Finset.sum_image (fun x _ y _ hxy => by omega)]
  have hpref : ∀ k ≤ L,
      |∑ i ∈ Finset.range k, eps p n (v0_min + 2 * i)| ≤
        3 * (V : ℝ) * (Gamma_n p N V n) ^ (1 / 3 : ℝ) := by
    intro k hk
    have hk_le_V : k ≤ V := hk.trans hL_le_V
    let z : Fin k → ℝ := fun j => z_v p n (v0_min + 2 * j)
    have hz0 : ∀ j, 0 ≤ z j := fun j => (z_v_bounds (by omega : 1 ≤ n)).1
    have hz1 : ∀ j, z j < 1 := fun j => (z_v_bounds (by omega : 1 ≤ n)).2
    have heps_sum : ∑ i ∈ Finset.range k, eps p n (v0_min + 2 * i) =
        ∑ j : Fin k, (if z j < 1 / 2 then (1 : ℝ) else -1) := by
      rw [Finset.sum_range (fun i : ℕ => eps p n (v0_min + 2 * i))]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact eps_eq_half_sign hnodd
    rw [heps_sum]
    have hdisc := discrepancy_energy_bound k z hz0 hz1
    -- Bound the energy E_k by V^2 * Gamma_n
    set E := ∑' h : ℕ+,
      ‖∑ j : Fin k, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ ^ 2 /
        (h : ℝ) ^ 2
    have hE_le : E ≤ (V : ℝ) ^ 2 * Gamma_n p N V n := by
      have hterm_le : ∀ h : ℕ+,
          ‖∑ j : Fin k, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ ^ 2 /
            (h : ℝ) ^ 2 ≤
            (if (h : ℕ) ≤ N / 2 then
              (1 / (h : ℝ) ^ 2) * min ((V : ℝ) ^ 2) ((N : ℝ) ^ 2 / (s_n p n h : ℝ) ^ 2)
            else (V : ℝ) ^ 2 / (h : ℝ) ^ 2) := by
        intro h
        have htriv : ‖∑ j : Fin k, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ ≤
            (V : ℝ) := by
          calc ‖∑ j : Fin k, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖
              ≤ ∑ j : Fin k, ‖Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ :=
                norm_sum_le _ _
            _ = ∑ _j : Fin k, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [show 2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ) =
                    Complex.I * ((2 * Real.pi * (h : ℝ) * z j : ℝ) : ℂ) by push_cast; ring,
                  Complex.norm_exp_I_mul_ofReal]
            _ = k := by simp
            _ ≤ V := by exact_mod_cast hk_le_V
        by_cases hh : (h : ℕ) ≤ N / 2
        · rw [ite_eq_left hh]
          have hs_bd := s_n_pos hp hN hn1 hn2 hnp hnodd h.pos hh
          have hs_pos : (0 : ℝ) < s_n p n h := by exact_mod_cast hs_bd.1
          have hgeom : ‖∑ j : Fin k, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ ≤
              (N : ℝ) / (s_n p n h : ℝ) := by
            obtain ⟨a0, ha0⟩ := z_v_arith_prog (p := p) (n := n) (v0 := v0_min) hnodd (j := 0)
            have hn_pos_N : 0 < n := by omega
            have hn_pos_R : (0 : ℝ) < n := by exact_mod_cast hn_pos_N
            have hn_ne_R : (n : ℝ) ≠ 0 := hn_pos_R.ne'
            have hexp_prog : ∀ j : Fin k,
                Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ)) =
                  Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
                    (((v0_min * c_n p n * ((n + 1) / 2) : ℕ) : ℂ) / (n : ℂ))) *
                    (Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
                      ((c_n p n : ℂ) / (n : ℂ)))) ^ (j : ℕ) := by
              intro j
              have h2half : 2 * ((n + 1) / 2) = n + 1 := by obtain ⟨m, hm⟩ := hnodd; omega
              have hmod : ((v0_min + 2 * (j : ℕ)) * c_n p n * ((n + 1) / 2)) % n =
                  (v0_min * c_n p n * ((n + 1) / 2) + (j : ℕ) * c_n p n) % n := by
                have heq : (v0_min + 2 * (j : ℕ)) * c_n p n * ((n + 1) / 2) =
                    n * ((j : ℕ) * c_n p n) +
                      (v0_min * c_n p n * ((n + 1) / 2) + (j : ℕ) * c_n p n) := by
                  calc (v0_min + 2 * (j : ℕ)) * c_n p n * ((n + 1) / 2)
                      = v0_min * c_n p n * ((n + 1) / 2) +
                          (j : ℕ) * c_n p n * (2 * ((n + 1) / 2)) := by ring
                    _ = v0_min * c_n p n * ((n + 1) / 2) +
                          (j : ℕ) * c_n p n * (n + 1) := by rw [h2half]
                    _ = n * ((j : ℕ) * c_n p n) +
                          (v0_min * c_n p n * ((n + 1) / 2) + (j : ℕ) * c_n p n) := by ring
                rw [heq, Nat.mul_add_mod]
              simp only [z, z_v, hmod]
              push_cast
              rw [exp_two_pi_I_mod hn_pos_N h, ← Complex.exp_nat_mul, ← Complex.exp_add]
              congr 1
              push_cast
              ring
            simp_rw [hexp_prog, ← Finset.mul_sum]
            rw [norm_mul, Complex.norm_exp, show (2 * Real.pi * Complex.I * (h : ℂ) *
                (((v0_min * c_n p n * ((n + 1) / 2) : ℕ) : ℂ) / (n : ℂ))).re = 0 by
                simp [Complex.mul_re, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im,
                  Complex.I_re, Complex.I_im], Real.exp_zero, one_mul]
            set w := Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((c_n p n : ℂ) / (n : ℂ)))
            have hw_norm : ‖w‖ = 1 := by
              dsimp [w]
              rw [show 2 * Real.pi * Complex.I * (h : ℂ) * ((c_n p n : ℂ) / (n : ℂ)) =
                  Complex.I * ((2 * Real.pi * (h : ℝ) * (c_n p n : ℝ) / (n : ℝ) : ℝ) : ℂ) by
                  push_cast; ring, Complex.norm_exp_I_mul_ofReal]
            have hw_ne : w ≠ 1 := by
              intro heq1
              have hsin0 : ‖w - 1‖ = 0 := by rw [heq1, sub_self, norm_zero]
              -- Instead show via norm_exp_sub_one_eq
              have hw_rew : w = Complex.exp (Complex.I *
                  ((2 * Real.pi * (((h * c_n p n) % n : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
                dsimp [w]
                rw [show 2 * Real.pi * Complex.I * (h : ℂ) * ((c_n p n : ℂ) / (n : ℂ)) =
                    2 * Real.pi * Complex.I * (1 : ℕ+) * (((h * c_n p n : ℕ) : ℂ) / (n : ℂ)) by
                    push_cast; ring, ← exp_two_pi_I_mod (by omega) 1]
                congr 1; push_cast; ring
              rw [hw_rew, norm_exp_sub_one_eq] at hsin0
              have hsin_pos : 0 < Real.sin (Real.pi * (((h * c_n p n) % n : ℕ) : ℝ) / (n : ℝ)) := by
                have hr_eq : Real.sin (Real.pi * (((h * c_n p n) % n : ℕ) : ℝ) / (n : ℝ)) =
                    Real.sin (Real.pi * (s_n p n h : ℝ) / (n : ℝ)) := by
                  unfold s_n
                  rcases le_total ((h * c_n p n) % n) (n - (h * c_n p n) % n) with hmin | hmin
                  · rw [min_eq_left hmin]
                  · rw [min_eq_right hmin]
                    have hsub : Real.pi * ((n - (h * c_n p n) % n : ℕ) : ℝ) / (n : ℝ) =
                        Real.pi - Real.pi * (((h * c_n p n) % n : ℕ) : ℝ) / (n : ℝ) := by
                      have hle : (h * c_n p n) % n ≤ n := (Nat.mod_lt _ hn_pos_N).le
                      rw [Nat.cast_sub hle]
                      field_simp [hn_ne_R]
                    rw [hsub, Real.sin_pi_sub]
                rw [hr_eq]
                have harg0 : 0 < Real.pi * (s_n p n h : ℝ) / (n : ℝ) := by
                  exact div_pos (mul_pos Real.pi_pos hs_pos) hn_pos_R
                have harg1 : Real.pi * (s_n p n h : ℝ) / (n : ℝ) ≤ Real.pi / 2 := by
                  rw [div_le_div_iff₀ hn_pos_R (by norm_num)]
                  have : 2 * s_n p n h ≤ n := by
                    have := hs_bd.2
                    unfold s_n
                    omega
                  nlinarith [Real.pi_pos, show (2 * s_n p n h : ℝ) ≤ n by exact_mod_cast this]
                have := Real.mul_le_sin harg0.le harg1
                linarith [show 0 < 2 / Real.pi * (Real.pi * (s_n p n h : ℝ) / (n : ℝ))
                    by positivity]
              have : 2 * |Real.sin (2 * Real.pi * (((h *
                  c_n p n) % n : ℕ) : ℝ) / (n : ℝ) / 2)| > 0 := by
                rw [show 2 * Real.pi * (((h * c_n p n) % n : ℕ) : ℝ) / (n : ℝ) / 2 =
                    Real.pi * (((h * c_n p n) % n : ℕ) : ℝ) / (n : ℝ) by ring,
                  abs_of_pos hsin_pos]
                linarith
              linarith
            have hgeom_id : (∑ j : Fin k, w ^ (j : ℕ)) * (w - 1) = w ^ k - 1 := by
              rw [← Finset.sum_range (fun i : ℕ => w ^ i), geom_sum_mul]
            have hnorm_prod : ‖∑ j : Fin k, w ^ (j : ℕ)‖ * ‖w - 1‖ ≤ 2 := by
              rw [← norm_mul, hgeom_id]
              calc ‖w ^ k - 1‖ ≤ ‖w ^ k‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                _ = 1 ^ k + 1 := by rw [norm_pow, hw_norm, norm_one]
                _ = 2 := by norm_num
            have hw_lb : 4 * (s_n p n h : ℝ) / (n : ℝ) ≤ ‖w - 1‖ := by
              have hw_rew : w = Complex.exp (Complex.I *
                  ((2 * Real.pi * (((h * c_n p n) % n : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
                dsimp [w]
                rw [show 2 * Real.pi * Complex.I * (h : ℂ) * ((c_n p n : ℂ) / (n : ℂ)) =
                    2 * Real.pi * Complex.I * (1 : ℕ+) * (((h * c_n p n : ℕ) : ℂ) / (n : ℂ)) by
                    push_cast; ring, ← exp_two_pi_I_mod (by omega) 1]
                congr 1; push_cast; ring
              rw [hw_rew, norm_exp_sub_one_eq,
                show 2 * Real.pi * (((h * c_n p n) % n : ℕ) : ℝ) / (n : ℝ) / 2 =
                  Real.pi * (((h * c_n p n) % n : ℕ) : ℝ) / (n : ℝ) by ring]
              have hr_eq : Real.sin (Real.pi * (((h * c_n p n) % n : ℕ) : ℝ) / (n : ℝ)) =
                  Real.sin (Real.pi * (s_n p n h : ℝ) / (n : ℝ)) := by
                unfold s_n
                rcases le_total ((h * c_n p n) % n) (n - (h * c_n p n) % n) with hmin | hmin
                · rw [min_eq_left hmin]
                · rw [min_eq_right hmin]
                  have hle : (h * c_n p n) % n ≤ n := (Nat.mod_lt _ hn_pos_N).le
                  rw [show Real.pi * ((n - (h * c_n p n) % n : ℕ) : ℝ) / (n : ℝ) =
                      Real.pi - Real.pi * (((h * c_n p n) % n : ℕ) : ℝ) / (n : ℝ) by
                      rw [Nat.cast_sub hle]; field_simp [hn_ne_R],
                    Real.sin_pi_sub]
              rw [hr_eq]
              have harg0 : 0 ≤ Real.pi * (s_n p n h : ℝ) / (n : ℝ) := by
                exact div_nonneg (mul_nonneg Real.pi_pos.le hs_pos.le) hn_pos_R.le
              have harg1 : Real.pi * (s_n p n h : ℝ) / (n : ℝ) ≤ Real.pi / 2 := by
                rw [div_le_div_iff₀ hn_pos_R (by norm_num)]
                have : 2 * s_n p n h ≤ n := by unfold s_n; omega
                nlinarith [Real.pi_pos, show (2 * s_n p n h : ℝ) ≤ n by exact_mod_cast this]
              have hsin_ge := Real.mul_le_sin harg0 harg1
              have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (s_n p n h : ℝ) / (n : ℝ)) :=
                le_trans (by positivity) hsin_ge
              rw [abs_of_nonneg hsin_nonneg]
              calc 4 * (s_n p n h : ℝ) / (n : ℝ)
                  = 2 * (2 / Real.pi * (Real.pi * (s_n p n h : ℝ) / (n : ℝ))) := by
                    field_simp [Real.pi_ne_zero]; ring
                _ ≤ 2 * Real.sin (Real.pi * (s_n p n h : ℝ) / (n : ℝ)) := by gcongr
            have hw_pos : 0 < ‖w - 1‖ := lt_of_lt_of_le (by positivity) hw_lb
            calc ‖∑ j : Fin k, w ^ (j : ℕ)‖
                ≤ 2 / ‖w - 1‖ := (le_div_iff₀ hw_pos).mpr hnorm_prod
              _ ≤ 2 / (4 * (s_n p n h : ℝ) / (n : ℝ)) := by gcongr
              _ = (n : ℝ) / (2 * (s_n p n h : ℝ)) := by
                  field_simp [hs_pos.ne', hn_ne_R]; ring
              _ ≤ (2 * (N : ℝ)) / (2 * (s_n p n h : ℝ)) := by
                  gcongr
                  exact_mod_cast hn2
              _ = (N : ℝ) / (s_n p n h : ℝ) := by ring
          have hsq : ‖∑ j : Fin k,
              Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ ^ 2 ≤
              min ((V : ℝ) ^ 2) ((N : ℝ) ^ 2 / (s_n p n h : ℝ) ^ 2) := by
            refine le_min ?_ ?_
            · exact pow_le_pow_left₀ (norm_nonneg _) htriv 2
            · rw [← div_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) hgeom 2
          calc ‖∑ j : Fin k, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ ^ 2 /
                (h : ℝ) ^ 2
              = (1 / (h : ℝ) ^ 2) *
                  ‖∑ j : Fin k,
                      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ ^ 2 := by
                ring
            _ ≤ (1 / (h : ℝ) ^ 2) * min ((V : ℝ) ^ 2) ((N : ℝ) ^ 2 / (s_n p n h : ℝ) ^ 2) := by
                gcongr
        · rw [ite_eq_right hh]
          have hsq : ‖∑ j : Fin k,
              Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ ^ 2 ≤
              (V : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htriv 2
          gcongr
      -- Now sum over h : ℕ+
      let sN : Finset ℕ+ := (Finset.Icc 1 (N / 2)).subtype (fun m => 0 < m)
      have hsumm1 : Summable (fun h : ℕ+ =>
          if (h : ℕ) ≤ N / 2 then
            (1 / (h : ℝ) ^ 2) * min ((V : ℝ) ^ 2) ((N : ℝ) ^ 2 / (s_n p n h : ℝ) ^ 2)
          else 0) := by
        refine summable_of_ne_finset_zero (s := sN) fun h hh => ?_
        rw [ite_eq_right]
        intro hle
        apply hh
        exact Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨h.pos, hle⟩)
      have hsumm2 : Summable (fun h : ℕ+ =>
          if N / 2 < (h : ℕ) then (V : ℝ) ^ 2 / (h : ℝ) ^ 2 else 0) := by
        refine Summable.of_nonneg_of_le (fun h => by split_ifs <;> positivity)
          (fun h => by split_ifs <;> [exact le_rfl; positivity]) ?_
        have hsNat : Summable (fun k : ℕ => (V : ℝ) ^ 2 / (k : ℝ) ^ 2) :=
          (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left ((V : ℝ) ^ 2) |>.congr
            fun k => by ring
        exact hsNat.comp_injective (fun a b hab => PNat.coe_injective hab)
      have hsplit_maj : ∀ h : ℕ+,
          (if (h : ℕ) ≤ N / 2 then
            (1 / (h : ℝ) ^ 2) * min ((V : ℝ) ^ 2) ((N : ℝ) ^ 2 / (s_n p n h : ℝ) ^ 2)
          else (V : ℝ) ^ 2 / (h : ℝ) ^ 2) =
          (if (h : ℕ) ≤ N / 2 then
            (1 / (h : ℝ) ^ 2) * min ((V : ℝ) ^ 2) ((N : ℝ) ^ 2 / (s_n p n h : ℝ) ^ 2)
          else 0) +
          (if N / 2 < (h : ℕ) then (V : ℝ) ^ 2 / (h : ℝ) ^ 2 else 0) := by
        intro h
        by_cases hh : (h : ℕ) ≤ N / 2
        · simp [hh, not_lt.mpr hh]
        · have hh' : N / 2 < (h : ℕ) := lt_of_not_ge hh
          simp [hh, hh']
      have hE_summ : Summable (fun h : ℕ+ =>
          ‖∑ j : Fin k, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z j : ℂ))‖ ^ 2 /
            (h : ℝ) ^ 2) := by
        refine Summable.of_nonneg_of_le (fun h => by positivity) hterm_le ?_
        simp_rw [hsplit_maj]
        exact hsumm1.add hsumm2
      have htsum1 : ∑' h : ℕ+, (if (h : ℕ) ≤ N / 2 then
            (1 / (h : ℝ) ^ 2) * min ((V : ℝ) ^ 2) ((N : ℝ) ^ 2 / (s_n p n h : ℝ) ^ 2)
          else 0) =
          ∑ h ∈ Finset.Icc 1 (N / 2),
            (1 / (h : ℝ) ^ 2) * min ((V : ℝ) ^ 2) ((N : ℝ) ^ 2 / (s_n p n h : ℝ) ^ 2) := by
        rw [tsum_eq_sum (s := sN)]
        · refine Finset.sum_bij (fun h _ => (h : ℕ)) ?_ ?_ ?_ ?_
          · intro h hh; exact Finset.mem_subtype.mp hh
          · intro a _ b _ hab; exact PNat.coe_injective hab
          · intro m hm; exact ⟨⟨m, (Finset.mem_Icc.mp hm).1⟩, Finset.mem_subtype.mpr hm, rfl⟩
          · intro h hh
            split_ifs with hle
            · rfl
            · exact absurd (Finset.mem_Icc.mp (Finset.mem_subtype.mp hh)).2 hle
        · intro h hh
          rw [ite_eq_right]
          intro hle
          apply hh
          exact Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨h.pos, hle⟩)
      have htsum2 : ∑' h : ℕ+, (if N / 2 < (h : ℕ) then (V : ℝ) ^ 2 / (h : ℝ) ^ 2 else 0) ≤
          (V : ℝ) ^ 2 * (2 / (N : ℝ)) := by
        have hrew : (fun h : ℕ+ => if N / 2 < (h : ℕ) then (V : ℝ) ^ 2 / (h : ℝ) ^ 2 else 0) =
            fun h : ℕ+ => (V : ℝ) ^ 2 * (if N / 2 < (h : ℕ) then 1 / (h : ℝ) ^ 2 else 0) := by
          ext h; split_ifs <;> ring
        rw [hrew, tsum_mul_left]
        have hm1 : 1 ≤ N / 2 := by omega
        have htail := sum_tail_inv_sq_le hm1
        obtain ⟨M, hM⟩ := hNeven
        have hN_eq : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
          have hN2 : 2 * (N / 2) = N := by omega
          have hN2R : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hN2
          linarith
        have h1m : 1 / ((N / 2 : ℕ) : ℝ) = 2 / (N : ℝ) := by
          rw [hN_eq]; ring
        rw [h1m] at htail
        exact mul_le_mul_of_nonneg_left htail (by positivity)
      calc E ≤ ∑' h : ℕ+,
            ((if (h : ℕ) ≤ N / 2 then
              (1 / (h : ℝ) ^ 2) * min ((V : ℝ) ^ 2) ((N : ℝ) ^ 2 / (s_n p n h : ℝ) ^ 2)
            else 0) +
            (if N / 2 < (h : ℕ) then (V : ℝ) ^ 2 / (h : ℝ) ^ 2 else 0)) := by
            refine hE_summ.tsum_le_tsum (fun h => by rw [← hsplit_maj]; exact hterm_le h)
              (hsumm1.add hsumm2)
        _ = (∑' h : ℕ+, if (h : ℕ) ≤ N / 2 then
              (1 / (h : ℝ) ^ 2) * min ((V : ℝ) ^ 2) ((N : ℝ) ^ 2 / (s_n p n h : ℝ) ^ 2)
            else 0) +
            (∑' h : ℕ+, if N / 2 < (h : ℕ) then (V : ℝ) ^ 2 / (h : ℝ) ^ 2 else 0) :=
            hsumm1.tsum_add hsumm2
        _ ≤ (∑ h ∈ Finset.Icc 1 (N / 2),
              (1 / (h : ℝ) ^ 2) * min ((V : ℝ) ^ 2) ((N : ℝ) ^ 2 / (s_n p n h : ℝ) ^ 2)) +
              (V : ℝ) ^ 2 * (2 / (N : ℝ)) := by
            rw [htsum1]; exact add_le_add le_rfl htsum2
        _ = (V : ℝ) ^ 2 * Gamma_n p N V n := by
            unfold Gamma_n
            field_simp [show (V : ℝ) ≠ 0 by positivity]
            ring
    calc |∑ j : Fin k, (if z j < 1 / 2 then (1 : ℝ) else -1)|
        ≤ 3 * (k : ℝ) ^ (1 / 3 : ℝ) * E ^ (1 / 3 : ℝ) := hdisc
      _ ≤ 3 * (V : ℝ) ^ (1 / 3 : ℝ) * ((V : ℝ) ^ 2 * Gamma_n p N V n) ^ (1 / 3 : ℝ) := by
          gcongr
      _ = 3 * (V : ℝ) ^ (1 / 3 : ℝ) * ((V : ℝ) ^ (2 / 3 : ℝ) *
            (Gamma_n p N V n) ^ (1 / 3 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hGamma_nonneg]
          congr 2
          rw [← Real.rpow_natCast (V : ℝ) 2, ← Real.rpow_mul (by positivity)]
          norm_num
      _ = 3 * (V : ℝ) * (Gamma_n p N V n) ^ (1 / 3 : ℝ) := by
          have hV1 : (V : ℝ) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (2 / 3 : ℝ) = (V : ℝ) := by
            rw [← Real.rpow_add (by positivity)]
            norm_num
          calc 3 * (V : ℝ) ^ (1 / 3 : ℝ) * ((V : ℝ) ^ (2 / 3 : ℝ) *
                (Gamma_n p N V n) ^ (1 / 3 : ℝ))
              = 3 * ((V : ℝ) ^ (1 / 3 : ℝ) * (V : ℝ) ^ (2 / 3 : ℝ)) *
                  (Gamma_n p N V n) ^ (1 / 3 : ℝ) := by ring
            _ = 3 * (V : ℝ) * (Gamma_n p N V n) ^ (1 / 3 : ℝ) := by rw [hV1]
  have habel := abel_summation_decreasing (fun i => eps p n (v0_min + 2 * i))
    (fun i => v0_min + 2 * i) (fun i j hij _ => by omega) V hV
    (fun i _ => by have := (Finset.mem_Ioc.mp hv0_min_Ioc).1; omega)
    (3 * (V : ℝ) * (Gamma_n p N V n) ^ (1 / 3 : ℝ)) (by positivity) hpref
  calc |∑ i ∈ Finset.range L, eps p n (v0_min + 2 * i) / ((v0_min + 2 * i : ℕ) : ℝ)|
      ≤ 3 * (V : ℝ) * (Gamma_n p N V n) ^ (1 / 3 : ℝ) / (V : ℝ) := habel
    _ = 3 * (Gamma_n p N V n) ^ (1 / 3 : ℝ) := by
        field_simp [show (V : ℝ) ≠ 0 by positivity]

end ColumnBound

section DivisorEnergy

open Classical in
/-- Weighted divisor energy $K_{N, V}$ (Section 5.3, eq. 43), restricted to $n < p$. -/
noncomputable def K_NV (p N V : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 (N / 2), (1 / (h : ℝ) ^ 2) *
    ∑ s ∈ Finset.Icc 1 N, min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2)) *
      ∑ σ ∈ ({-1, 1} : Finset ℤ),
        ∑ n ∈ ((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
          (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ)),
          (1 : ℝ) / (n : ℝ)

lemma divisor_charge {p n h : ℕ} (hp : p.Prime) (hn1 : 1 ≤ n) (hnp : n < p) :
    (n : ℤ) ∣ (s_n p n h : ℤ) * (p : ℤ) + (h : ℤ) ∨
      (n : ℤ) ∣ (s_n p n h : ℤ) * (p : ℤ) - (h : ℤ) := by
  have hdvd : (n : ℤ) ∣ (p : ℤ) * (c_n p n : ℤ) + 1 := by
    exact_mod_cast c_n_spec hp hn1 hnp
  set r := (h * c_n p n) % n
  have hr_le : r ≤ n := (Nat.mod_lt _ hn1).le
  have hr_dvd : (n : ℤ) ∣ (h : ℤ) * (c_n p n : ℤ) - (r : ℤ) := by
    have hdiv : (h * c_n p n : ℕ) = n * (h * c_n p n / n) + r := (Nat.div_add_mod _ _).symm
    refine ⟨(h * c_n p n / n : ℕ), ?_⟩
    have hdivZ : (h : ℤ) * (c_n p n : ℤ) = (n : ℤ) * (h * c_n p n / n : ℕ) + (r : ℤ) := by
      exact_mod_cast hdiv
    linarith
  unfold s_n
  rcases le_total r (n - r) with hmin | hmin
  · rw [min_eq_left hmin]
    left
    have h1 : (n : ℤ) ∣ (p : ℤ) * ((h : ℤ) * (c_n p n : ℤ) - (r : ℤ)) :=
      hr_dvd.mul_left (p : ℤ)
    have h2 : (n : ℤ) ∣ (h : ℤ) * ((p : ℤ) * (c_n p n : ℤ) + 1) := hdvd.mul_left (h : ℤ)
    have h3 : (r : ℤ) * (p : ℤ) + (h : ℤ) =
        (h : ℤ) * ((p : ℤ) * (c_n p n : ℤ) + 1) -
          (p : ℤ) * ((h : ℤ) * (c_n p n : ℤ) - (r : ℤ)) := by ring
    rw [h3]
    exact dvd_sub h2 h1
  · rw [min_eq_right hmin]
    right
    have h1 : (n : ℤ) ∣ (p : ℤ) * ((h : ℤ) * (c_n p n : ℤ) - (r : ℤ)) :=
      hr_dvd.mul_left (p : ℤ)
    have h2 : (n : ℤ) ∣ (h : ℤ) * ((p : ℤ) * (c_n p n : ℤ) + 1) := hdvd.mul_left (h : ℤ)
    have h3 : ((n - r : ℕ) : ℤ) * (p : ℤ) - (h : ℤ) =
        (n : ℤ) * (p : ℤ) -
          ((h : ℤ) * ((p : ℤ) * (c_n p n : ℤ) + 1) -
            (p : ℤ) * ((h : ℤ) * (c_n p n : ℤ) - (r : ℤ))) := by
      rw [Nat.cast_sub hr_le]
      ring
    rw [h3]
    exact dvd_sub (dvd_mul_right _ _) (dvd_sub h2 h1)

private lemma sum_Icc_one_div_sq_le (M : ℕ) :
    ∑ h ∈ Finset.Icc 1 M, (1 : ℝ) / (h : ℝ) ^ 2 ≤ 2 := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  have h1 : Finset.Icc 1 M = insert 1 (Finset.Ioc 1 M) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp)]
  have htail : ∑ h ∈ Finset.Ioc 1 M, (1 : ℝ) / (h : ℝ) ^ 2 ≤ 1 := by
    calc ∑ h ∈ Finset.Ioc 1 M, (1 : ℝ) / (h : ℝ) ^ 2
        ≤ ∑ h ∈ Finset.Ioc 1 M, (1 / ((h - 1 : ℕ) : ℝ) - 1 / (h : ℝ)) := by
          refine Finset.sum_le_sum fun h hh => ?_
          rw [Finset.mem_Ioc] at hh
          have h0 : (0 : ℝ) < (h - 1 : ℕ) := by exact_mod_cast (by omega : 0 < h - 1)
          have h0' : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
          have hsub : (h : ℝ) - ((h - 1 : ℕ) : ℝ) = 1 := by
            have : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by exact_mod_cast (by omega : h - 1 + 1 = h)
            linarith
          have hdiff : 1 / ((h - 1 : ℕ) : ℝ) - 1 / (h : ℝ) =
              1 / (((h - 1 : ℕ) : ℝ) * (h : ℝ)) := by
            field_simp [h0.ne', h0'.ne']
            linarith
          rw [hdiff]
          refine div_le_div_of_nonneg_left zero_le_one (mul_pos h0 h0') ?_
          have hle : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : h - 1 ≤ h)
          nlinarith
      _ = 1 / (1 : ℝ) - 1 / (M : ℝ) := by
          simpa using sum_Ioc_telescope 1 M (by omega) le_rfl
      _ ≤ 1 := by simp
  norm_num at *
  linarith

private lemma sum_Icc_min_one_div_sq_le (N : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∑ s ∈ Finset.Icc 1 N, min 1 (A ^ 2 / (s : ℝ) ^ 2) ≤ 3 * A := by
  by_cases hA1 : A < 1
  · calc ∑ s ∈ Finset.Icc 1 N, min 1 (A ^ 2 / (s : ℝ) ^ 2)
        ≤ ∑ s ∈ Finset.Icc 1 N, (A ^ 2 / (s : ℝ) ^ 2) :=
          Finset.sum_le_sum fun s _ => min_le_right _ _
      _ = A ^ 2 * ∑ s ∈ Finset.Icc 1 N, (1 : ℝ) / (s : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ A ^ 2 * 2 := mul_le_mul_of_nonneg_left (sum_Icc_one_div_sq_le N) (sq_nonneg A)
      _ ≤ 3 * A := by nlinarith
  · push Not at hA1
    set K := Nat.floor A
    have hK1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hA1 : ((1 : ℕ) : ℝ) ≤ A)
    have hKA : (K : ℝ) ≤ A := Nat.floor_le hA
    have hAK1 : A < (K : ℝ) + 1 := Nat.lt_floor_add_one A
    have hAK2 : A ≤ 2 * (K : ℝ) := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      linarith
    have hsplit : Finset.Icc 1 N = (Finset.Icc 1 N).filter (· ≤ K) ∪
        (Finset.Icc 1 N).filter (K < ·) := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_filter.mpr fun s _ h1 h2 => by omega)]
    have hpart1 : ∑ s ∈ (Finset.Icc 1 N).filter (· ≤ K), min 1 (A ^ 2 / (s : ℝ) ^ 2) ≤ A := by
      calc ∑ s ∈ (Finset.Icc 1 N).filter (· ≤ K), min 1 (A ^ 2 / (s : ℝ) ^ 2)
          ≤ ∑ _s ∈ (Finset.Icc 1 N).filter (· ≤ K), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => min_le_left _ _
        _ ≤ ∑ _s ∈ Finset.Icc 1 K, (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun s hs => by simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢; omega)
              (fun _ _ _ => zero_le_one)
        _ = K := by simp
        _ ≤ A := hKA
    have hpart2 : ∑ s ∈ (Finset.Icc 1 N).filter (K < ·), min 1 (A ^ 2 / (s : ℝ) ^ 2) ≤ 2 * A := by
      calc ∑ s ∈ (Finset.Icc 1 N).filter (K < ·), min 1 (A ^ 2 / (s : ℝ) ^ 2)
          ≤ ∑ s ∈ (Finset.Icc 1 N).filter (K < ·), (A ^ 2 / (s : ℝ) ^ 2) :=
            Finset.sum_le_sum fun _ _ => min_le_right _ _
        _ ≤ ∑ s ∈ Finset.Ioc K (max K N), (A ^ 2 / (s : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun s hs => by
                simp only [Finset.mem_filter, Finset.mem_Icc] at hs
                exact Finset.mem_Ioc.mpr ⟨hs.2, hs.1.2.trans (le_max_right _ _)⟩)
              (fun _ _ _ => by positivity)
        _ ≤ ∑ s ∈ Finset.Ioc K (max K N), A ^ 2 * (1 / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ)) := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [Finset.mem_Ioc] at hs
            have hs2 : 2 ≤ s := by omega
            have h0 : (0 : ℝ) < (s - 1 : ℕ) := by exact_mod_cast (by omega : 0 < s - 1)
            have h0' : (0 : ℝ) < s := by positivity
            have hsub : (s : ℝ) - ((s - 1 : ℕ) : ℝ) = 1 := by
              have : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
                exact_mod_cast (by omega : s - 1 + 1 = s)
              linarith
            have hdiff : 1 / ((s - 1 : ℕ) : ℝ) - 1 / (s : ℝ) =
                1 / (((s - 1 : ℕ) : ℝ) * (s : ℝ)) := by
              field_simp [h0.ne', h0'.ne']
              linarith
            rw [hdiff, mul_one_div]
            refine div_le_div_of_nonneg_left (sq_nonneg A) (mul_pos h0 h0') ?_
            have hle : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : s - 1 ≤ s)
            nlinarith
        _ = A ^ 2 * (1 / (K : ℝ) - 1 / ((max K N : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum, sum_Ioc_telescope K (max K N) (le_max_left _ _) hK1]
        _ ≤ A ^ 2 / (K : ℝ) := by
            have hle : 1 / (K : ℝ) - 1 / ((max K N : ℕ) : ℝ) ≤ 1 / (K : ℝ) :=
              sub_le_self _ (by positivity)
            rw [div_eq_mul_one_div (A ^ 2)]
            exact mul_le_mul_of_nonneg_left hle (sq_nonneg A)
        _ ≤ 2 * A := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < K)]
            nlinarith
    linarith

private lemma low_omega_divisors_card_le (Q r p : ℕ) (hQ0 : 0 < Q) (hQp : Q < p ^ 2)
    (_hp : 2 ≤ p) :
    (((Nat.divisors Q).filter (fun n => n.primeFactors.card ≤ r)).card : ℝ) ≤
      (1 + 2 * Real.log p / Real.log 2) ^ r := by
  let S_Q := Q.primeFactors.sigma (fun q => Finset.Icc 1 (Q.factorization q))
  have hS_pow : 2 ^ S_Q.card ≤ Q := by
    have hcard : S_Q.card = ∑ q ∈ Q.primeFactors, Q.factorization q := by
      simp [S_Q, Finset.card_sigma]
    rw [hcard, ← Finset.prod_pow_eq_pow_sum]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hQ0.ne']
    rw [Finsupp.prod]
    rw [Nat.support_factorization]
    refine Finset.prod_le_prod fun q hq => ?_
    exact Nat.pow_le_pow_left (Nat.mem_primeFactors.mp hq).1.two_le _
  have hS_log : (S_Q.card : ℝ) ≤ 2 * Real.log p / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [le_div_iff₀ hlog2]
    have h2 : ((2 ^ S_Q.card : ℕ) : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hS_pow.trans_lt hQp
    have hlog := Real.log_lt_log (by positivity) h2
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog
    linarith
  -- Inject filtered divisors into (Fin r → Option S_Q)
  let enc : ℕ → (Fin r → Option S_Q) := fun n i =>
    let L := n.primeFactors.sort (· ≤ ·)
    if hi : (i : ℕ) < L.length then
      let q := L[(i : ℕ)]
      if hmem : ⟨q, n.factorization q⟩ ∈ S_Q then some ⟨⟨q, n.factorization q⟩, hmem⟩ else none
    else none
  have henc_inj : Set.InjOn enc
      (↑((Nat.divisors Q).filter (fun n => n.primeFactors.card ≤ r)) : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hn1 hn2
    have hn1_pos : 0 < n1 := Nat.pos_of_ne_zero (fun h0 => hQ0.ne' (by simpa [h0] using hn1.1.1))
    have hn2_pos : 0 < n2 := Nat.pos_of_ne_zero (fun h0 => hQ0.ne' (by simpa [h0] using hn2.1.1))
    have hrec_fwd : ∀ n, n ∣ Q → 0 < n → n.primeFactors.card ≤ r →
        ∀ q ∈ n.primeFactors,
          ∃ i : Fin r, (enc n i).map Subtype.val = some ⟨q, n.factorization q⟩ := by
      intro n hndvd hn0 hcard q hq
      have hq_mem : ⟨q, n.factorization q⟩ ∈ S_Q := by
        simp only [S_Q, Finset.mem_sigma, Finset.mem_Icc]
        have hqP := (Nat.mem_primeFactors.mp hq).1
        refine ⟨Nat.mem_primeFactors.mpr ⟨hqP, (Nat.dvd_of_mem_primeFactors hq).trans hndvd,
            hQ0.ne'⟩,
          Nat.Prime.factorization_pos_of_dvd hqP hn0.ne' (Nat.dvd_of_mem_primeFactors hq), ?_⟩
        exact (Nat.factorization_le_iff_dvd hn0.ne' hQ0.ne').mpr hndvd q
      have hq_sort : q ∈ n.primeFactors.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hq
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hq_sort
      have hlen : (n.primeFactors.sort (· ≤ ·)).length ≤ r := by
        rwa [Finset.length_sort]
      refine ⟨⟨idx, hidx_lt.trans_le hlen⟩, ?_⟩
      simp only [enc, hidx_lt, dite_eq_left, hidx_eq, hq_mem, Option.map_some]
    have hrec_bwd : ∀ n (i : Fin r) (qe : Σ _q : ℕ, ℕ),
        (enc n i).map Subtype.val = some qe →
          qe.1 ∈ n.primeFactors ∧ qe.2 = n.factorization qe.1 := by
      intro n i qe hmap
      simp only [enc] at hmap
      split_ifs at hmap with hi hmem
      · simp only [Option.map_some, Option.some.injEq] at hmap
        subst hmap
        refine ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _), rfl⟩
      · simp at hmap
      · simp at hmap
    refine Nat.factorization_inj hn1_pos.ne' hn2_pos.ne' (Finsupp.ext fun q => ?_)
    by_cases hq1 : q ∈ n1.primeFactors
    · obtain ⟨i, hi1⟩ := hrec_fwd n1 hn1.1.1 hn1_pos hn1.2 q hq1
      have hi2 : (enc n2 i).map Subtype.val = some ⟨q, n1.factorization q⟩ := by
        rw [← heq]; exact hi1
      simpa using (hrec_bwd n2 i ⟨q, n1.factorization q⟩ hi2).2
    · by_cases hq2 : q ∈ n2.primeFactors
      · obtain ⟨i, hi2⟩ := hrec_fwd n2 hn2.1.1 hn2_pos hn2.2 q hq2
        have hi1 : (enc n1 i).map Subtype.val = some ⟨q, n2.factorization q⟩ := by
          rw [heq]; exact hi2
        simpa using (hrec_bwd n1 i ⟨q, n2.factorization q⟩ hi1).2.symm
      · have h1 : n1.factorization q = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hq1)
        have h2 : n2.factorization q = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hq2)
        rw [h1, h2]
  have hcard_le : ((Nat.divisors Q).filter (fun n => n.primeFactors.card ≤ r)).card ≤
      Fintype.card (Fin r → Option S_Q) :=
    Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) henc_inj
  have hcard_opt : (Fintype.card (Fin r → Option S_Q) : ℝ) = (1 + (S_Q.card : ℝ)) ^ r := by
    simp [Fintype.card_option, Fintype.card_fin]
    ring
  calc (((Nat.divisors Q).filter (fun n => n.primeFactors.card ≤ r)).card : ℝ)
      ≤ (Fintype.card (Fin r → Option S_Q) : ℝ) := by exact_mod_cast hcard_le
    _ = (1 + (S_Q.card : ℝ)) ^ r := hcard_opt
    _ ≤ (1 + 2 * Real.log p / Real.log 2) ^ r := by
        gcongr

private lemma sum_Icc_one_div_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  have h1 : Finset.Icc 1 M = insert 1 (Finset.Ioc 1 M) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp)]
  have htail : ∑ d ∈ Finset.Ioc 1 M, (1 : ℝ) / (d : ℝ) ≤ Real.log (M : ℝ) := by
    calc ∑ d ∈ Finset.Ioc 1 M, (1 : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ Finset.Ioc 1 M, (Real.log (d : ℝ) - Real.log ((d - 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mem_Ioc] at hd
          have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
          have hd1 : (0 : ℝ) < (d - 1 : ℕ) := by exact_mod_cast (by omega : 0 < d - 1)
          have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            have : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast (by omega : d - 1 + 1 = d)
            linarith
          have hlog := Real.log_le_sub_one_of_pos (div_pos hd1 hd0)
          rw [Real.log_div hd1.ne' hd0.ne'] at hlog
          have hlog' : Real.log ((d - 1 : ℕ) : ℝ) - Real.log (d : ℝ) ≤ -(1 / (d : ℝ)) := by
            have hle : ((d - 1 : ℕ) : ℝ) / (d : ℝ) - 1 = -(1 / (d : ℝ)) := by
              rw [hsub]; field_simp [hd0.ne']; ring
            linarith
          linarith
      _ = Real.log (M : ℝ) - Real.log (1 : ℝ) := by
          clear h1
          induction M, hM using Nat.le_induction with
          | base => simp
          | succ M hle ih =>
            rw [Finset.sum_Ioc_succ_top (by omega), ih]
            have hM1 : M + 1 - 1 = M := by omega
            rw [hM1]
            ring
      _ = Real.log (M : ℝ) := by simp
  norm_num at *
  linarith

private lemma high_omega_sum_le (N r : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n => r < n.primeFactors.card),
      (1 : ℝ) / (n : ℝ) ≤
      (1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ)) := by
  have h2pow : ∀ n ∈ (Finset.Ioc N (2 * N)).filter (fun n => r < n.primeFactors.card),
      (1 : ℝ) ≤ (n.divisors.card : ℝ) / (2 : ℝ) ^ (r + 1) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    have hn0 : 0 < n := by omega
    rw [one_le_div (by positivity)]
    have hinj : Set.InjOn (fun S : Finset ℕ => ∏ q ∈ S, q)
        (↑n.primeFactors.powerset : Set (Finset ℕ)) := by
      intro S1 hS1 S2 hS2 heq
      simp only [Finset.mem_coe, Finset.mem_powerset] at hS1 hS2
      ext q
      have hq_iff : ∀ S ⊆ n.primeFactors, q ∈ S ↔ q.Prime ∧ q ∣ ∏ p ∈ S, p := by
        intro S hS
        constructor
        · intro hq
          have hqP := (Nat.mem_primeFactors.mp (hS hq)).1
          exact ⟨hqP, Finset.dvd_prod_of_mem _ hq⟩
        · rintro ⟨hqP, hdvd⟩
          obtain ⟨p, hpS, hqp⟩ := hqP.prime.dvd_finsetProd_iff _ |>.mp hdvd
          have hpP := (Nat.mem_primeFactors.mp (hS hpS)).1
          rwa [(Nat.prime_dvd_prime_iff_eq hqP hpP).mp hqp]
      dsimp only at heq
      rw [hq_iff S1 hS1, heq, ← hq_iff S2 hS2]
    have hsub : (n.primeFactors.powerset.image (fun S => ∏ q ∈ S, q)) ⊆ n.divisors := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨S, hS, rfl⟩
      rw [Finset.mem_powerset] at hS
      rw [Nat.mem_divisors]
      refine ⟨?_, hn0.ne'⟩
      -- Product of distinct prime factors divides n
      have hsqf : Squarefree (∏ q ∈ S, q) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hpP hp2
        have hpdvd : p ∣ ∏ q ∈ S, q := dvd_trans (dvd_mul_right p p) hp2
        obtain ⟨q, hqS, hqp⟩ := hpP.prime.dvd_finsetProd_iff _ |>.mp hpdvd
        have hqP := (Nat.mem_primeFactors.mp (hS hqS)).1
        obtain rfl := (Nat.prime_dvd_prime_iff_eq hpP hqP).mp hqp
        have hndvd : ¬ p ∣ ∏ r ∈ S.erase p, r := by
          intro hdvd2
          obtain ⟨r, hrS, hpr⟩ := hpP.prime.dvd_finsetProd_iff _ |>.mp hdvd2
          have hrP := (Nat.mem_primeFactors.mp (hS (Finset.mem_of_mem_erase hrS))).1
          exact (Finset.ne_of_mem_erase hrS) ((Nat.prime_dvd_prime_iff_eq hpP hrP).mp hpr).symm
        rw [← Finset.mul_prod_erase S _ hqS] at hp2
        exact hndvd ((mul_dvd_mul_iff_left hpP.ne_zero).mp hp2)
      -- Any prime dividing ∏ q ∈ S, q divides n, and since squarefree, ∏ q ∈ S, q ∣ n
      have hprod_pos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq =>
        (Nat.mem_primeFactors.mp (hS hq)).1.pos
      refine (Nat.factorization_le_iff_dvd hprod_pos.ne' hn0.ne').mp fun q => ?_
      by_cases hqP : q.Prime
      · by_cases hqS : q ∈ S
        · have hq_n : q ∈ n.primeFactors := hS hqS
          have h1 : (∏ r ∈ S, r).factorization q ≤ 1 := by
            by_contra hgt
            push Not at hgt
            have hq2 : q * q ∣ ∏ r ∈ S, r := by
              rw [← sq]
              exact (hqP.pow_dvd_iff_le_factorization hprod_pos.ne').mpr hgt
            exact (Nat.squarefree_iff_prime_squarefree.mp hsqf q hqP) hq2
          exact h1.trans (Nat.Prime.factorization_pos_of_dvd hqP hn0.ne'
            (Nat.dvd_of_mem_primeFactors hq_n))
        · have hndvd : ¬ q ∣ ∏ r ∈ S, r := by
            intro hdvd
            obtain ⟨r, hrS, hqr⟩ := hqP.prime.dvd_finsetProd_iff _ |>.mp hdvd
            have hrP := (Nat.mem_primeFactors.mp (hS hrS)).1
            exact hqS ((Nat.prime_dvd_prime_iff_eq hqP hrP).mp hqr ▸ hrS)
          rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
          exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hqP]
        exact Nat.zero_le _
    have hcard_le : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
      rw [← Finset.card_powerset, ← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hr1 : 2 ^ (r + 1) ≤ 2 ^ n.primeFactors.card :=
      Nat.pow_le_pow_right (by norm_num) hn.2
    exact_mod_cast hr1.trans hcard_le
  calc ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n => r < n.primeFactors.card),
        (1 : ℝ) / (n : ℝ)
      ≤ ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n => r < n.primeFactors.card),
          (n.divisors.card : ℝ) / ((N : ℝ) * (2 : ℝ) ^ (r + 1)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have h1 := h2pow n hn
        rw [Finset.mem_filter, Finset.mem_Ioc] at hn
        have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.1.le
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
        calc (1 : ℝ) / (n : ℝ) ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hN_pos hnN
          _ ≤ ((n.divisors.card : ℝ) / (2 : ℝ) ^ (r + 1)) / (N : ℝ) :=
              div_le_div_of_nonneg_right h1 hN_pos.le
          _ = (n.divisors.card : ℝ) / ((N : ℝ) * (2 : ℝ) ^ (r + 1)) := by ring
    _ ≤ ∑ n ∈ Finset.Ioc N (2 * N),
          (n.divisors.card : ℝ) / ((N : ℝ) * (2 : ℝ) ^ (r + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = (1 / ((N : ℝ) * (2 : ℝ) ^ (r + 1))) *
          ∑ n ∈ Finset.Ioc N (2 * N), ∑ _d ∈ n.divisors, (1 : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          ring
    _ = (1 / ((N : ℝ) * (2 : ℝ) ^ (r + 1))) *
          ∑ d ∈ Finset.Icc 1 (2 * N),
            (((Finset.Ioc N (2 * N)).filter (fun n => d ∣ n)).card : ℝ) := by
        congr 1
        have hswap : ∀ n ∈ Finset.Ioc N (2 * N),
            ∑ _d ∈ n.divisors, (1 : ℝ) =
              ∑ d ∈ Finset.Icc 1 (2 * N), (if d ∣ n then (1 : ℝ) else 0) := by
          intro n hn
          rw [Finset.mem_Ioc] at hn
          rw [← Finset.sum_filter]
          have hsub : (Finset.Icc 1 (2 * N)).filter (fun d => d ∣ n) = n.divisors := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
            constructor
            · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
            · rintro ⟨hd, hn0⟩
              have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => hn0 (by simpa [h0] using hd))
              exact ⟨⟨hd_pos, (Nat.le_of_dvd (by omega) hd).trans hn.2⟩, hd⟩
          rw [hsub]
        rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => by simp [Finset.sum_boole]
    _ ≤ (1 / ((N : ℝ) * (2 : ℝ) ^ (r + 1))) *
          ∑ d ∈ Finset.Icc 1 (2 * N), (2 * (N : ℝ) / (d : ℝ)) := by
        gcongr with d hd
        rw [Finset.mem_Icc] at hd
        have hd_pos : 0 < d := hd.1
        have hsub_dvd : (Finset.Ioc N (2 * N)).filter (fun n => d ∣ n) ⊆
            (Finset.Icc 1 (2 * N / d)).image (fun k => d * k) := by
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_Icc] at hn ⊢
          rcases hn.2 with ⟨k, rfl⟩
          refine ⟨k, ⟨?_, ?_⟩, rfl⟩
          · by_contra hk0
            have : k = 0 := by omega
            subst this; simp at hn
          · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith [hn.1.2])
        have hcard_dvd : ((Finset.Ioc N (2 * N)).filter (fun n => d ∣ n)).card ≤ 2 * N / d := by
          calc ((Finset.Ioc N (2 * N)).filter (fun n => d ∣ n)).card
              ≤ ((Finset.Icc 1 (2 * N / d)).image (fun k => d * k)).card :=
                Finset.card_le_card hsub_dvd
            _ ≤ (Finset.Icc 1 (2 * N / d)).card := Finset.card_image_le
            _ = 2 * N / d := by simp
        calc (((Finset.Ioc N (2 * N)).filter (fun n => d ∣ n)).card : ℝ)
            ≤ ((2 * N / d : ℕ) : ℝ) := by exact_mod_cast hcard_dvd
          _ ≤ 2 * (N : ℝ) / (d : ℝ) := by
              rw [le_div_iff₀ (by exact_mod_cast hd_pos)]
              exact_mod_cast Nat.div_mul_le_self (2 * N) d
    _ = (1 / (2 : ℝ) ^ r) * ∑ d ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / (d : ℝ) := by
        have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        calc (1 / ((N : ℝ) * (2 : ℝ) ^ (r + 1))) *
              ∑ d ∈ Finset.Icc 1 (2 * N), (2 * (N : ℝ) / (d : ℝ))
            = ∑ d ∈ Finset.Icc 1 (2 * N),
                (1 / ((N : ℝ) * (2 : ℝ) ^ (r + 1))) * (2 * (N : ℝ) / (d : ℝ)) := by
              rw [Finset.mul_sum]
          _ = ∑ d ∈ Finset.Icc 1 (2 * N), (1 / (2 : ℝ) ^ r) * (1 / (d : ℝ)) := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [pow_succ]
              field_simp [hN_ne]
          _ = (1 / (2 : ℝ) ^ r) * ∑ d ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / (d : ℝ) := by
              rw [← Finset.mul_sum]
    _ ≤ (1 / (2 : ℝ) ^ r) * (1 + Real.log (2 * (N : ℝ))) := by
        gcongr
        simpa [Nat.cast_mul, Nat.cast_ofNat] using
          sum_Icc_one_div_le_one_add_log (2 * N) (by omega)
    _ = (1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        ring

open Classical in
/-- **Divisor-energy split** (Section 5.3, Lemma 3, eq. 44). -/
theorem divisor_energy_split (p N V r : ℕ) (hp : p.Prime) (hN : 2 ≤ N) (hV : 1 ≤ V) :
    K_NV p N V ≤
      12 * (1 + 2 * Real.log p / Real.log 2) ^ r / (V : ℝ) +
        8 * (1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp_ge_2 : 2 ≤ p := hp.two_le
  have h1p : 0 ≤ 1 + 2 * Real.log p / Real.log 2 := by
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    positivity
  have h1N : 0 ≤ 1 + Real.log (2 * (N : ℝ)) := by
    have : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
      exact this)
    linarith
  by_cases hNp : N < p
  · -- Main case N < p
    have hsplit_inner : ∀ h s : ℕ, ∀ σ : ℤ,
        ∑ n ∈ ((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
          (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ)), (1 : ℝ) / (n : ℝ) =
        (∑ n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
          (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
            (fun n => n.primeFactors.card ≤ r), (1 : ℝ) / (n : ℝ)) +
        (∑ n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
          (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
            (fun n => r < n.primeFactors.card), (1 : ℝ) / (n : ℝ)) := by
      intro h s σ
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun n : ℕ => n.primeFactors.card ≤ r)]
      congr 2
      ext n; simp only [Finset.mem_filter, not_le]
    -- Bound K_NV ≤ K_low + K_high
    have hK_split : K_NV p N V =
        (∑ h ∈ Finset.Icc 1 (N / 2), (1 / (h : ℝ) ^ 2) *
          ∑ s ∈ Finset.Icc 1 N, min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2)) *
            ∑ σ ∈ ({-1, 1} : Finset ℤ),
              ∑ n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
                (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
                  (fun n => n.primeFactors.card ≤ r), (1 : ℝ) / (n : ℝ)) +
        (∑ h ∈ Finset.Icc 1 (N / 2), (1 / (h : ℝ) ^ 2) *
          ∑ s ∈ Finset.Icc 1 N, min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2)) *
            ∑ σ ∈ ({-1, 1} : Finset ℤ),
              ∑ n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
                (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
                  (fun n => r < n.primeFactors.card), (1 : ℝ) / (n : ℝ)) := by
      unfold K_NV
      simp_rw [hsplit_inner, Finset.sum_add_distrib, mul_add]
      simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    rw [hK_split]
    have hK_low :
        (∑ h ∈ Finset.Icc 1 (N / 2), (1 / (h : ℝ) ^ 2) *
          ∑ s ∈ Finset.Icc 1 N, min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2)) *
            ∑ σ ∈ ({-1, 1} : Finset ℤ),
              ∑ n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
                (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
                  (fun n => n.primeFactors.card ≤ r), (1 : ℝ) / (n : ℝ)) ≤
          12 * (1 + 2 * Real.log p / Real.log 2) ^ r / (V : ℝ) := by
      have hterm_low : ∀ h ∈ Finset.Icc 1 (N / 2), ∀ s ∈ Finset.Icc 1 N,
          ∀ σ ∈ ({-1, 1} : Finset ℤ),
            ∑ n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
              (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
                (fun n => n.primeFactors.card ≤ r), (1 : ℝ) / (n : ℝ) ≤
              (1 + 2 * Real.log p / Real.log 2) ^ r / (N : ℝ) := by
        intro h hh s hs σ hσ
        rw [Finset.mem_Icc] at hh hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
        let Qint : ℤ := (s : ℤ) * (p : ℤ) + σ * (h : ℤ)
        have hQint_pos : 0 < Qint := by
          dsimp [Qint]
          have hsp : (p : ℤ) ≤ (s : ℤ) * (p : ℤ) :=
            le_mul_of_one_le_left (by positivity) (by omega)
          rcases hσ with rfl | rfl <;> omega
        have hQint_lt : Qint < (p : ℤ) ^ 2 := by
          dsimp [Qint]
          have hs_p : (s : ℤ) ≤ (p : ℤ) - 1 := by omega
          have hh_p : (h : ℤ) ≤ (p : ℤ) - 1 := by omega
          rcases hσ with rfl | rfl <;> nlinarith
        let Q := Qint.natAbs
        have hQ0 : 0 < Q := Int.natAbs_pos.mpr hQint_pos.ne'
        have hQp : Q < p ^ 2 := by
          have : (Q : ℤ) = Qint := Int.natAbs_of_nonneg hQint_pos.le
          exact_mod_cast (this ▸ hQint_lt)
        have hsub : (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
            (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
              (fun n => n.primeFactors.card ≤ r) ⊆
            (Nat.divisors Q).filter (fun n => n.primeFactors.card ≤ r) := by
          intro n hn
          have hn1 := Finset.mem_filter.mp hn
          have hn2 := Finset.mem_filter.mp hn1.1
          have hdvdQ : n ∣ Q := Int.natCast_dvd.mp hn2.2
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvdQ, hQ0.ne'⟩, hn1.2⟩
        calc ∑ n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
              (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
                (fun n => n.primeFactors.card ≤ r), (1 : ℝ) / (n : ℝ)
            ≤ ∑ _n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
                (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
                  (fun n => n.primeFactors.card ≤ r), (1 : ℝ) / (N : ℝ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hnIoc := Finset.mem_Ioc.mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
              exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < N))
                (by exact_mod_cast hnIoc.1.le)
          _ ≤ ∑ _n ∈ (Nat.divisors Q).filter (fun n => n.primeFactors.card ≤ r),
                (1 : ℝ) / (N : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                div_nonneg zero_le_one (Nat.cast_nonneg N)
          _ = (((Nat.divisors Q).filter (fun n => n.primeFactors.card ≤ r)).card : ℝ) /
                (N : ℝ) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              ring
          _ ≤ (1 + 2 * Real.log p / Real.log 2) ^ r / (N : ℝ) := by
              gcongr
              exact low_omega_divisors_card_le Q r p hQ0 hQp hp_ge_2
      calc ∑ h ∈ Finset.Icc 1 (N / 2), (1 / (h : ℝ) ^ 2) *
            ∑ s ∈ Finset.Icc 1 N, min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2)) *
              ∑ σ ∈ ({-1, 1} : Finset ℤ),
                ∑ n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
                  (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
                    (fun n : ℕ => n.primeFactors.card ≤ r), (1 : ℝ) / (n : ℝ)
          ≤ ∑ h ∈ Finset.Icc 1 (N / 2), (1 / (h : ℝ) ^ 2) *
              ∑ s ∈ Finset.Icc 1 N, min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2)) *
                (2 * ((1 + 2 * Real.log p / Real.log 2) ^ r / (N : ℝ))) := by
            gcongr with h hh s hs
            calc ∑ σ ∈ ({-1, 1} : Finset ℤ), _
                ≤ ∑ _σ ∈ ({-1, 1} : Finset ℤ),
                    (1 + 2 * Real.log p / Real.log 2) ^ r / (N : ℝ) :=
                  Finset.sum_le_sum fun σ hσ => hterm_low h hh s hs σ hσ
              _ = 2 * ((1 + 2 * Real.log p / Real.log 2) ^ r / (N : ℝ)) := by simp
        _ = (2 * ((1 + 2 * Real.log p / Real.log 2) ^ r / (N : ℝ))) *
              (∑ h ∈ Finset.Icc 1 (N / 2), (1 : ℝ) / (h : ℝ) ^ 2) *
              (∑ s ∈ Finset.Icc 1 N, min 1 (((N : ℝ) / (V : ℝ)) ^ 2 / (s : ℝ) ^ 2)) := by
            have hrew : ∀ s : ℕ, (N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2) =
                ((N : ℝ) / (V : ℝ)) ^ 2 / (s : ℝ) ^ 2 := fun s => by ring
            simp_rw [hrew, ← Finset.sum_mul]
            ring
        _ ≤ (2 * ((1 + 2 * Real.log p / Real.log 2) ^ r / (N : ℝ))) * 2 *
              (3 * ((N : ℝ) / (V : ℝ))) := by
            gcongr
            · exact sum_Icc_one_div_sq_le (N / 2)
            · exact sum_Icc_min_one_div_sq_le N ((N : ℝ) / (V : ℝ)) (by positivity)
        _ = 12 * (1 + 2 * Real.log p / Real.log 2) ^ r / (V : ℝ) := by
            have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
            field_simp [hN_ne, show (V : ℝ) ≠ 0 by positivity]
            ring
    have hK_high :
        (∑ h ∈ Finset.Icc 1 (N / 2), (1 / (h : ℝ) ^ 2) *
          ∑ s ∈ Finset.Icc 1 N, min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2)) *
            ∑ σ ∈ ({-1, 1} : Finset ℤ),
              ∑ n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
                (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
                  (fun n => r < n.primeFactors.card), (1 : ℝ) / (n : ℝ)) ≤
          8 * (1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ)) := by
      have hterm_high : ∀ h ∈ Finset.Icc 1 (N / 2), ∀ σ ∈ ({-1, 1} : Finset ℤ),
          ∑ s ∈ Finset.Icc 1 N, min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2)) *
            ∑ n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
              (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
                (fun n => r < n.primeFactors.card), (1 : ℝ) / (n : ℝ) ≤
            (1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ)) := by
        intro h _hh σ _hσ
        calc ∑ s ∈ Finset.Icc 1 N, min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2)) *
              ∑ n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
                (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
                  (fun n => r < n.primeFactors.card), (1 : ℝ) / (n : ℝ)
            ≤ ∑ s ∈ Finset.Icc 1 N,
                ∑ n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
                  (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
                    (fun n => r < n.primeFactors.card), (1 : ℝ) / (n : ℝ) := by
              refine Finset.sum_le_sum fun s _ => ?_
              exact mul_le_of_le_one_left
                (Finset.sum_nonneg fun (n : ℕ) _ => div_nonneg zero_le_one (Nat.cast_nonneg n))
                (min_le_left _ _)
          _ ≤ ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => r < n.primeFactors.card),
                (1 : ℝ) / (n : ℝ) := by
              -- Swap sums and show each n divides s*p + σ*h for at most one s ∈ Icc 1 N
              have hswap : ∀ s ∈ Finset.Icc 1 N,
                  ∑ n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
                    (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
                      (fun n : ℕ => r < n.primeFactors.card), (1 : ℝ) / (n : ℝ) =
                  ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => r < n.primeFactors.card),
                    (if (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ) ∧ Odd n ∧ n ≤ p - 1
                      then (1 : ℝ) / (n : ℝ) else 0) := by
                intro s _
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext n
                simp only [Finset.mem_filter, Finset.mem_Ioc, le_min_iff]
                tauto
              rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
              refine Finset.sum_le_sum fun n hn => ?_
              simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
              have huniq : ∀ s1 ∈ Finset.Icc 1 N, ∀ s2 ∈ Finset.Icc 1 N,
                  ((n : ℤ) ∣ (s1 : ℤ) * (p : ℤ) + σ * (h : ℤ) ∧ Odd n ∧ n ≤ p - 1) →
                  ((n : ℤ) ∣ (s2 : ℤ) * (p : ℤ) + σ * (h : ℤ) ∧ Odd n ∧ n ≤ p - 1) →
                  s1 = s2 := by
                intro s1 hs1 s2 hs2 ⟨hd1, _, hnp1⟩ ⟨hd2, _, _⟩
                rw [Finset.mem_Icc] at hs1 hs2
                have hdsub : (n : ℤ) ∣ ((s1 : ℤ) - (s2 : ℤ)) * (p : ℤ) := by
                  have : ((s1 : ℤ) - (s2 : ℤ)) * (p : ℤ) =
                      ((s1 : ℤ) * (p : ℤ) + σ * (h : ℤ)) -
                        ((s2 : ℤ) * (p : ℤ) + σ * (h : ℤ)) := by ring
                  rw [this]
                  exact dvd_sub hd1 hd2
                have hnp_lt : n < p := by have := hp.two_le; omega
                have hcop : Nat.Coprime n p :=
                  (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hnp_lt) |>.symm
                have hd_nat : n ∣ (s1 - s2 : ℤ).natAbs * p := by
                  have h := Int.natCast_dvd.mp hdsub
                  simpa [Int.natAbs_mul] using h
                have hd_s : n ∣ (s1 - s2 : ℤ).natAbs := hcop.dvd_of_dvd_mul_right hd_nat
                have hlt : (s1 - s2 : ℤ).natAbs < n := by omega
                have h0 : (s1 - s2 : ℤ).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hd_s hlt
                omega
              by_cases hex : ∃ s ∈ Finset.Icc 1 N,
                  (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ) ∧ Odd n ∧ n ≤ p - 1
              · obtain ⟨s0, hs0, hcond0⟩ := hex
                have hsum_s0 : ∑ s ∈ Finset.Icc 1 N,
                    (if (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ) ∧ Odd n ∧ n ≤ p - 1
                      then (1 : ℝ) / (n : ℝ) else 0) = (1 : ℝ) / (n : ℝ) := by
                  rw [Finset.sum_eq_single s0]
                  · exact ite_eq_left hcond0
                  · intro s hs hne
                    exact ite_eq_right fun hcond => hne (huniq s hs s0 hs0 hcond hcond0)
                  · intro hnot; exact absurd hs0 hnot
                rw [hsum_s0]
              · push Not at hex
                have hsum_0 : ∑ s ∈ Finset.Icc 1 N,
                    (if (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ) ∧ Odd n ∧ n ≤ p - 1
                      then (1 : ℝ) / (n : ℝ) else 0) = 0 :=
                  Finset.sum_eq_zero fun s hs =>
                    ite_eq_right fun ⟨h1, h2, h3⟩ => (hex s hs h1 h2).not_ge h3
                rw [hsum_0]
                positivity
          _ ≤ (1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ)) :=
              high_omega_sum_le N r (by omega)
      calc ∑ h ∈ Finset.Icc 1 (N / 2), (1 / (h : ℝ) ^ 2) *
            ∑ s ∈ Finset.Icc 1 N, min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2)) *
              ∑ σ ∈ ({-1, 1} : Finset ℤ),
                ∑ n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
                  (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
                    (fun n => r < n.primeFactors.card), (1 : ℝ) / (n : ℝ)
          = ∑ h ∈ Finset.Icc 1 (N / 2), (1 / (h : ℝ) ^ 2) *
              ∑ σ ∈ ({-1, 1} : Finset ℤ),
                ∑ s ∈ Finset.Icc 1 N, min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2)) *
                  ∑ n ∈ (((Finset.Ioc N (min (2 * N) (p - 1))).filter Odd).filter
                    (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ))).filter
                      (fun n => r < n.primeFactors.card), (1 : ℝ) / (n : ℝ) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            congr 1
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
        _ ≤ ∑ h ∈ Finset.Icc 1 (N / 2), (1 / (h : ℝ) ^ 2) *
              (2 * ((1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ)))) := by
            gcongr with h hh
            calc ∑ σ ∈ ({-1, 1} : Finset ℤ), _
                ≤ ∑ _σ ∈ ({-1, 1} : Finset ℤ),
                    (1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ)) :=
                  Finset.sum_le_sum fun σ hσ => hterm_high h hh σ hσ
              _ = 2 * ((1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ))) := by simp
        _ = (2 * ((1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ)))) *
              ∑ h ∈ Finset.Icc 1 (N / 2), (1 : ℝ) / (h : ℝ) ^ 2 := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ (2 * ((1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ)))) * 2 := by
            gcongr
            exact sum_Icc_one_div_sq_le (N / 2)
        _ ≤ 8 * (1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ)) := by
            have h2nonneg : 0 ≤ (1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ)) := by
              positivity
            linarith
    exact add_le_add hK_low hK_high
  · -- Degenerate case p ≤ N: inner Finset.Ioc is empty
    have hK0 : K_NV p N V = 0 := by
      unfold K_NV
      refine Finset.sum_eq_zero fun h _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ =>
        mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun n hn => ?_))
      have hnIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      exfalso
      have := hnIoc.1
      have := hnIoc.2
      omega
    rw [hK0]
    positivity

end DivisorEnergy

section MiddleRange

private lemma young_cube_root (x C : ℝ) (hx : 0 ≤ x) (hC : 0 < C) :
    x ^ (1 / 3 : ℝ) ≤ C ^ (1 / 3 : ℝ) * (2 / 3 + x / (3 * C)) := by
  let u : ℝ := (x / C) ^ (1 / 3 : ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg (div_nonneg hx hC.le) _
  have hu3 : u ^ 3 = x / C := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hx hC.le)]
    norm_num
  have hpoly : 0 ≤ (u - 1) ^ 2 * (u + 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have hu_le : u ≤ 2 / 3 + (x / C) / 3 := by
    rw [← hu3]
    nlinarith
  have hmul : x ^ (1 / 3 : ℝ) = C ^ (1 / 3 : ℝ) * u := by
    dsimp [u]
    rw [← Real.mul_rpow hC.le (div_nonneg hx hC.le)]
    congr 1
    field_simp [hC.ne']
  rw [hmul]
  calc C ^ (1 / 3 : ℝ) * u
      ≤ C ^ (1 / 3 : ℝ) * (2 / 3 + (x / C) / 3) :=
        mul_le_mul_of_nonneg_left hu_le (Real.rpow_nonneg hC.le _)
    _ = C ^ (1 / 3 : ℝ) * (2 / 3 + x / (3 * C)) := by ring

private lemma sum_Ioc_odd_one_div_le_one (N M : ℕ) (hN : 1 ≤ N) (hM : M ≤ 2 * N) :
    ∑ n ∈ (Finset.Ioc N M).filter Odd, (1 : ℝ) / (n : ℝ) ≤ 1 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  calc ∑ n ∈ (Finset.Ioc N M).filter Odd, (1 : ℝ) / (n : ℝ)
      ≤ ∑ _n ∈ (Finset.Ioc N M).filter Odd, (1 : ℝ) / (N : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
        exact one_div_le_one_div_of_le hN_pos (by exact_mod_cast hIoc.1.le)
    _ = (((Finset.Ioc N M).filter Odd).card : ℝ) / (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (N : ℝ) / (N : ℝ) := by
        gcongr
        have hc : ((Finset.Ioc N M).filter Odd).card ≤ (Finset.Ioc N (2 * N)).card := by
          refine Finset.card_le_card ?_
          intro n hn
          have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
          exact Finset.mem_Ioc.mpr ⟨hIoc.1, hIoc.2.trans hM⟩
        have hc2 : (Finset.Ioc N (2 * N)).card = N := by simp; omega
        exact_mod_cast hc.trans_eq hc2
    _ = 1 := div_self hN_pos.ne'

open Classical in
private lemma cell_gamma_sum_le (p N V : ℕ) (hp : p.Prime) (hN : 2 ≤ N)
    (hV : 1 ≤ V) :
    ∑ n ∈ (Finset.Ioc N (min (2 * N) (p - 1))).filter Odd, Gamma_n p N V n / (n : ℝ) ≤
      2 / (N : ℝ) + K_NV p N V := by
  set D := (Finset.Ioc N (min (2 * N) (p - 1))).filter Odd
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hV_ne : (V : ℝ) ≠ 0 := by exact_mod_cast (by omega : V ≠ 0)
  have hrew : ∀ n ∈ D, Gamma_n p N V n / (n : ℝ) =
      (2 / (N : ℝ)) * (1 / (n : ℝ)) +
        ∑ h ∈ Finset.Icc 1 (N / 2), (1 / (h : ℝ) ^ 2) *
          min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s_n p n h : ℝ) ^ 2)) * (1 / (n : ℝ)) := by
    intro n _
    unfold Gamma_n
    rw [add_div, Finset.mul_sum, Finset.sum_div]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun h _ => ?_
      have hmin : (1 / (V : ℝ) ^ 2) * min ((V : ℝ) ^ 2) ((N : ℝ) ^ 2 / (s_n p n h : ℝ) ^ 2) =
          min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s_n p n h : ℝ) ^ 2)) := by
        rw [mul_min_of_nonneg _ _ (by positivity)]
        congr 1
        · field_simp [hV_ne]
        · ring
      calc (1 / (V : ℝ) ^ 2) * ((1 / (h : ℝ) ^ 2) *
              min ((V : ℝ) ^ 2) ((N : ℝ) ^ 2 / (s_n p n h : ℝ) ^ 2)) / (n : ℝ)
          = (1 / (h : ℝ) ^ 2) * ((1 / (V : ℝ) ^ 2) *
              min ((V : ℝ) ^ 2) ((N : ℝ) ^ 2 / (s_n p n h : ℝ) ^ 2)) * (1 / (n : ℝ)) := by ring
        _ = (1 / (h : ℝ) ^ 2) *
              min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s_n p n h : ℝ) ^ 2)) * (1 / (n : ℝ)) := by
            rw [hmin]
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.mul_sum]
    calc (2 / (N : ℝ)) * ∑ n ∈ D, (1 : ℝ) / (n : ℝ)
        ≤ (2 / (N : ℝ)) * 1 := by
          gcongr
          exact sum_Ioc_odd_one_div_le_one N (min (2 * N) (p - 1)) (by omega) (min_le_left _ _)
      _ = 2 / (N : ℝ) := mul_one _
  · rw [Finset.sum_comm]
    unfold K_NV
    refine Finset.sum_le_sum fun h hh => ?_
    rw [Finset.mul_sum]
    calc ∑ n ∈ D, (1 / (h : ℝ) ^ 2) *
          min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s_n p n h : ℝ) ^ 2)) * (1 / (n : ℝ))
        ≤ ∑ n ∈ D, (1 / (h : ℝ) ^ 2) *
            ∑ s ∈ Finset.Icc 1 N, min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2)) *
              ∑ σ ∈ ({-1, 1} : Finset ℤ),
                (if (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ) then (1 : ℝ) / (n : ℝ) else 0) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_mem := Finset.mem_filter.mp hn
          have hn_Ioc := Finset.mem_Ioc.mp hn_mem.1
          have hn_odd : Odd n := hn_mem.2
          have hnp : n < p := by have := hp.two_le; omega
          have hs_bd := s_n_pos hp hN hn_Ioc.1 (hn_Ioc.2.trans (min_le_left _ _)) hnp hn_odd
            (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2
          have hs_mem : s_n p n h ∈ Finset.Icc 1 N :=
            Finset.mem_Icc.mpr ⟨hs_bd.1, hs_bd.2.le⟩
          have hdvd := divisor_charge hp (by omega) hnp (h := h)
          have hσ_sum : (1 : ℝ) / (n : ℝ) ≤ ∑ σ ∈ ({-1, 1} : Finset ℤ),
              (if (n : ℤ) ∣ (s_n p n h : ℤ) * (p : ℤ) + σ * (h : ℤ)
                then (1 : ℝ) / (n : ℝ) else 0) := by
            let g : ℤ → ℝ := fun σ =>
              if (n : ℤ) ∣ (s_n p n h : ℤ) * (p : ℤ) + σ * (h : ℤ)
              then (1 : ℝ) / (n : ℝ) else 0
            change (1 : ℝ) / (n : ℝ) ≤ ∑ σ ∈ ({-1, 1} : Finset ℤ), g σ
            rcases hdvd with hplus | hminus
            · calc (1 : ℝ) / (n : ℝ) = g 1 := by
                    dsimp [g]; rw [ite_eq_left (by simpa using hplus)]
                _ ≤ ∑ σ ∈ ({-1, 1} : Finset ℤ), g σ :=
                    Finset.single_le_sum (fun _ _ => by dsimp [g]; split_ifs <;> positivity)
                      (by simp)
            · calc (1 : ℝ) / (n : ℝ) = g (-1) := by
                    dsimp [g]; rw [ite_eq_left (by simpa [sub_eq_add_neg] using hminus)]
                _ ≤ ∑ σ ∈ ({-1, 1} : Finset ℤ), g σ :=
                    Finset.single_le_sum (fun _ _ => by dsimp [g]; split_ifs <;> positivity)
                      (by simp)
          have hs_term : min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s_n p n h : ℝ) ^ 2)) *
                ((1 : ℝ) / (n : ℝ)) ≤
              ∑ s ∈ Finset.Icc 1 N, min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2)) *
                ∑ σ ∈ ({-1, 1} : Finset ℤ),
                  (if (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ)
                    then (1 : ℝ) / (n : ℝ) else 0) := by
            let f : ℕ → ℝ := fun s =>
              min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2)) *
                ∑ σ ∈ ({-1, 1} : Finset ℤ),
                  (if (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ)
                    then (1 : ℝ) / (n : ℝ) else 0)
            change min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s_n p n h : ℝ) ^ 2)) *
                ((1 : ℝ) / (n : ℝ)) ≤ ∑ s ∈ Finset.Icc 1 N, f s
            calc min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s_n p n h : ℝ) ^ 2)) * ((1 : ℝ) / (n : ℝ))
                ≤ f (s_n p n h) :=
                  mul_le_mul_of_nonneg_left hσ_sum (le_min zero_le_one (by positivity))
              _ ≤ ∑ s ∈ Finset.Icc 1 N, f s :=
                  Finset.single_le_sum (fun s _ => mul_nonneg (le_min zero_le_one (by positivity))
                    (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)) hs_mem
          calc (1 / (h : ℝ) ^ 2) *
                min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s_n p n h : ℝ) ^ 2)) * (1 / (n : ℝ))
              = (1 / (h : ℝ) ^ 2) *
                  (min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s_n p n h : ℝ) ^ 2)) *
                    ((1 : ℝ) / (n : ℝ))) := by ring
            _ ≤ (1 / (h : ℝ) ^ 2) * ∑ s ∈ Finset.Icc 1 N, _ :=
                mul_le_mul_of_nonneg_left hs_term (by positivity)
      _ = ∑ s ∈ Finset.Icc 1 N, (1 / (h : ℝ) ^ 2) *
            (min 1 ((N : ℝ) ^ 2 / ((V : ℝ) ^ 2 * (s : ℝ) ^ 2)) *
              ∑ σ ∈ ({-1, 1} : Finset ℤ),
                ∑ n ∈ D.filter (fun n : ℕ => (n : ℤ) ∣ (s : ℤ) * (p : ℤ) + σ * (h : ℤ)),
                  (1 : ℝ) / (n : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 1
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          conv_rhs => rw [Finset.sum_filter]

open Classical in
private lemma cell_holder_bound (p N V : ℕ) (hp : p.Prime) (hN : 2 ≤ N)
    (hV : 1 ≤ V) :
    ∑ n ∈ (Finset.Ioc N (min (2 * N) (p - 1))).filter Odd,
      (1 / (n : ℝ)) * (Gamma_n p N V n) ^ (1 / 3 : ℝ) ≤
        (2 / (N : ℝ) + K_NV p N V) ^ (1 / 3 : ℝ) := by
  set D := (Finset.Ioc N (min (2 * N) (p - 1))).filter Odd
  set C := 2 / (N : ℝ) + K_NV p N V
  have hK_nonneg : 0 ≤ K_NV p N V := by
    unfold K_NV
    refine Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (le_min zero_le_one (by positivity))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
  have hC_pos : 0 < C := by
    have : (0 : ℝ) < 2 / (N : ℝ) := by exact div_pos two_pos (by exact_mod_cast (by omega : 0 < N))
    linarith
  have hG_nonneg : ∀ n, 0 ≤ Gamma_n p N V n := by
    intro n; unfold Gamma_n
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (le_min (by positivity)
          (by positivity))))
  calc ∑ n ∈ D, (1 / (n : ℝ)) * (Gamma_n p N V n) ^ (1 / 3 : ℝ)
      ≤ ∑ n ∈ D, (1 / (n : ℝ)) * (C ^ (1 / 3 : ℝ) * (2 / 3 + Gamma_n p N V n / (3 * C))) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact mul_le_mul_of_nonneg_left (young_cube_root _ C (hG_nonneg n) hC_pos) (by positivity)
    _ = C ^ (1 / 3 : ℝ) * ((2 / 3) * (∑ n ∈ D, (1 : ℝ) / (n : ℝ)) +
          (1 / (3 * C)) * (∑ n ∈ D, Gamma_n p N V n / (n : ℝ))) := by
        calc ∑ n ∈ D, (1 / (n : ℝ)) * (C ^ (1 / 3 : ℝ) * (2 / 3 + Gamma_n p N V n / (3 * C)))
            = ∑ n ∈ D, (C ^ (1 / 3 : ℝ) * ((2 / 3) * (1 / (n : ℝ))) +
                C ^ (1 / 3 : ℝ) * ((1 / (3 * C)) * (Gamma_n p N V n / (n : ℝ)))) :=
              Finset.sum_congr rfl fun n _ => by ring
          _ = C ^ (1 / 3 : ℝ) * ((2 / 3) * (∑ n ∈ D, (1 : ℝ) / (n : ℝ)) +
                (1 / (3 * C)) * (∑ n ∈ D, Gamma_n p N V n / (n : ℝ))) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    _ ≤ C ^ (1 / 3 : ℝ) * ((2 / 3) * 1 + (1 / (3 * C)) * C) := by
        gcongr
        · exact sum_Ioc_odd_one_div_le_one N (min (2 * N) (p - 1)) (by omega) (min_le_left _ _)
        · exact cell_gamma_sum_le p N V hp hN hV
    _ = C ^ (1 / 3 : ℝ) := by
        have hC_ne : C ≠ 0 := hC_pos.ne'
        field_simp [hC_ne]
        ring

private lemma tsum_pnat_one_div_sq_le : ∑' k : ℕ+, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  have hs : Summable (fun k : ℕ+ => (1 : ℝ) / (k : ℝ) ^ 2) := by
    have hsNat : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    exact hsNat.comp_injective (fun a b hab => PNat.coe_injective hab)
  refine hs.tsum_le_of_sum_le fun s => ?_
  let M := Finset.sup s (fun k : ℕ+ => (k : ℕ))
  let sNat : Finset ℕ := s.image (fun k : ℕ+ => (k : ℕ))
  have hsub : sNat ⊆ Finset.Icc 1 M := fun k hk => by
    rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
    exact Finset.mem_Icc.mpr ⟨a.pos, Finset.le_sup ha⟩
  calc ∑ k ∈ s, (1 : ℝ) / (k : ℝ) ^ 2
      = ∑ k ∈ sNat, (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ hab => PNat.coe_injective hab)]
    _ ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 2 := sum_Icc_one_div_sq_le M

private lemma theta_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ theta y := by
  unfold theta
  exact tsum_nonneg fun k => div_nonneg hy (by positivity)

private lemma theta_le_two_mul {y : ℝ} (hy : 0 ≤ y) : theta y ≤ 2 * y := by
  unfold theta
  have hs2 : Summable (fun k : ℕ+ => y / (k : ℝ) ^ 2) := by
    have hsNat : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    exact (hsNat.comp_injective (fun a b hab => PNat.coe_injective hab)).mul_left y |>.congr
      fun k => by dsimp; ring
  have hle : ∑' k : ℕ+, y / ((k : ℝ) * ((k : ℝ) + y)) ≤ ∑' k : ℕ+, y / (k : ℝ) ^ 2 := by
    refine Summable.tsum_le_tsum (fun k => ?_) ?_ hs2
    · refine div_le_div_of_nonneg_left hy (by positivity) ?_
      have hk : (0 : ℝ) < k := by positivity
      nlinarith
    · refine Summable.of_nonneg_of_le (fun k => div_nonneg hy (by positivity)) (fun k => ?_) hs2
      refine div_le_div_of_nonneg_left hy (by positivity) ?_
      have hk : (0 : ℝ) < k := by positivity
      nlinarith
  calc theta y ≤ ∑' k : ℕ+, y / (k : ℝ) ^ 2 := hle
    _ = y * ∑' k : ℕ+, (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [← tsum_mul_left]; refine tsum_congr fun k => by ring
    _ ≤ y * 2 := mul_le_mul_of_nonneg_left tsum_pnat_one_div_sq_le hy
    _ = 2 * y := by ring

private noncomputable def w_fn (y : ℝ) : ℝ := y * theta y

private lemma w_fn_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ w_fn y :=
  mul_nonneg hy (theta_nonneg hy)

private lemma w_fn_le_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : w_fn y ≤ 1 := by
  unfold w_fn theta
  rw [← tsum_mul_left]
  have hs1 : Summable (fun k : ℕ+ => (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) := by
    have hs2 : Summable (fun k : ℕ+ => (1 : ℝ) / (k : ℝ) ^ 2) := by
      have hsNat : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      exact hsNat.comp_injective (fun a b hab => PNat.coe_injective hab)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hs2
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    nlinarith [show (0 : ℝ) < k by positivity]
  have hterm : ∀ k : ℕ+, y * (y / ((k : ℝ) * ((k : ℝ) + y))) ≤
      1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
    intro k
    have hk : (0 : ℝ) < k := by positivity
    rw [show y * (y / ((k : ℝ) * ((k : ℝ) + y))) = y ^ 2 / ((k : ℝ) * ((k : ℝ) + y)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : ((k : ℝ) + 1) * y ^ 2 - y - (k : ℝ) = (y - 1) * (((k : ℝ) + 1) * y + (k : ℝ)) := by
      ring
    have hneg : ((k : ℝ) + 1) * y ^ 2 - y - (k : ℝ) ≤ 0 := by
      rw [hpoly]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy1) (by positivity)
    nlinarith
  have htsum_1 : ∑' k : ℕ+, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 := by
    refine hs1.tsum_le_of_sum_le fun s => ?_
    let M := Finset.sup s (fun k : ℕ+ => (k : ℕ))
    let sNat : Finset ℕ := s.image (fun k : ℕ+ => (k : ℕ))
    have hsub : sNat ⊆ Finset.Icc 1 M := fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
      exact Finset.mem_Icc.mpr ⟨a.pos, Finset.le_sup ha⟩
    calc ∑ k ∈ s, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))
        = ∑ k ∈ sNat, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
          rw [Finset.sum_image (fun a _ b _ hab => PNat.coe_injective hab)]
      _ ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ k ∈ Finset.Icc 1 M, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          field_simp [hk0.ne']
          ring
      _ ≤ 1 := by
          by_cases hM0 : M = 0
          · rw [hM0]; simp
          · have htel : ∀ M0 : ℕ, 1 ≤ M0 →
                ∑ k ∈ Finset.Icc 1 M0, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
                  1 - 1 / ((M0 : ℝ) + 1) := by
              intro M0 hM1
              induction M0, hM1 using Nat.le_induction with
              | base => simp
              | succ M0 hle ih =>
                rw [show Finset.Icc 1 (M0 + 1) = insert (M0 + 1) (Finset.Icc 1 M0) by
                    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
                  Finset.sum_insert (by simp), ih]
                push_cast; ring
            rw [htel M (Nat.pos_of_ne_zero hM0)]
            exact sub_le_self _ (by positivity)
  calc ∑' k : ℕ+, y * (y / ((k : ℝ) * ((k : ℝ) + y)))
      ≤ ∑' k : ℕ+, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
        refine Summable.tsum_le_tsum hterm ?_ hs1
        exact Summable.of_nonneg_of_le (fun _ => by positivity) hterm hs1
    _ ≤ 1 := htsum_1

private lemma w_fn_mono {y1 y2 : ℝ} (hy1 : 0 ≤ y1) (hy12 : y1 ≤ y2) :
    w_fn y1 ≤ w_fn y2 := by
  have hy2 : 0 ≤ y2 := hy1.trans hy12
  unfold w_fn theta
  rw [← tsum_mul_left, ← tsum_mul_left]
  have hs2 : Summable (fun k : ℕ+ => y2 * (y2 / ((k : ℝ) * ((k : ℝ) + y2)))) := by
    have hsNat : Summable (fun k : ℕ+ => y2 ^ 2 / (k : ℝ) ^ 2) := by
      have hNat : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      exact (hNat.comp_injective (fun a b hab => PNat.coe_injective hab)).mul_left (y2 ^ 2) |>.congr
        fun k => by dsimp; ring
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hsNat
    rw [show y2 * (y2 / ((k : ℝ) * ((k : ℝ) + y2))) = y2 ^ 2 / ((k : ℝ) * ((k : ℝ) + y2)) by ring]
    refine div_le_div_of_nonneg_left (sq_nonneg y2) (by positivity) ?_
    nlinarith [show (0 : ℝ) < k by positivity]
  have hterm : ∀ k : ℕ+, y1 * (y1 / ((k : ℝ) * ((k : ℝ) + y1))) ≤
      y2 * (y2 / ((k : ℝ) * ((k : ℝ) + y2))) := by
    intro k
    have hk : (0 : ℝ) < k := by positivity
    rw [show y1 * (y1 / ((k : ℝ) * ((k : ℝ) + y1))) = y1 ^ 2 / ((k : ℝ) * ((k : ℝ) + y1)) by ring,
      show y2 * (y2 / ((k : ℝ) * ((k : ℝ) + y2))) = y2 ^ 2 / ((k : ℝ) * ((k : ℝ) + y2)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : y2 ^ 2 * ((k : ℝ) * ((k : ℝ) + y1)) - y1 ^ 2 * ((k : ℝ) * ((k : ℝ) + y2)) =
        (k : ℝ) * (y2 - y1) * ((k : ℝ) * (y2 + y1) + y1 * y2) := by ring
    have hpos : 0 ≤ (k : ℝ) * (y2 - y1) * ((k : ℝ) * (y2 + y1) + y1 * y2) := by
      exact mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hy12)) (by positivity)
    linarith
  refine Summable.tsum_le_tsum hterm ?_ hs2
  exact Summable.of_nonneg_of_le (fun _ => by positivity) hterm hs2

private lemma abel_summation_increasing {m : ℕ} (a w : ℕ → ℝ)
    (hw0 : 0 ≤ w 0) (hw_mono : ∀ i, i + 1 < m → w i ≤ w (i + 1))
    (hw_le : ∀ i, i < m → w i ≤ 1)
    (M : ℝ) (hM : 0 ≤ M)
    (hS : ∀ k ≤ m, |∑ i ∈ Finset.range k, a i| ≤ M) :
    |∑ i ∈ Finset.range m, a i * w i| ≤ 2 * M := by
  by_cases hm : m = 0
  · subst hm; simp; linarith
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  let S : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, a i
  have hid : ∑ i ∈ Finset.range m, a i * w i =
      S m * w (m - 1) - ∑ i ∈ Finset.range (m - 1), S (i + 1) * (w (i + 1) - w i) := by
    have ha : ∀ i, a i = S (i + 1) - S i := fun i => by
      dsimp [S]; rw [Finset.sum_range_succ]; ring
    simp_rw [ha, sub_mul]
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ i ∈ Finset.range m, S (i + 1) * w i =
        S m * w (m - 1) + ∑ i ∈ Finset.range (m - 1), S (i + 1) * w i := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, Finset.sum_range_succ]
      have : m - 1 + 1 = m := by omega
      rw [this]
      ring
    have hshift2 : ∑ i ∈ Finset.range m, S i * w i =
        ∑ i ∈ Finset.range (m - 1), S (i + 1) * w (i + 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, Finset.sum_range_succ']
      simp [S]
    rw [hshift, hshift2]
    have hdiff : ∑ i ∈ Finset.range (m - 1), S (i + 1) * (w (i + 1) - w i) =
        ∑ i ∈ Finset.range (m - 1), S (i + 1) * w (i + 1) -
          ∑ i ∈ Finset.range (m - 1), S (i + 1) * w i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    ring
  rw [hid]
  have hw_m1_nonneg : 0 ≤ w (m - 1) := by
    have h0_le : ∀ k < m, w 0 ≤ w k := by
      intro k hk
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (ih (by omega)).trans (hw_mono k (by omega))
    exact hw0.trans (h0_le (m - 1) (by omega))
  calc |S m * w (m - 1) - ∑ i ∈ Finset.range (m - 1), S (i + 1) * (w (i + 1) - w i)|
      ≤ |S m * w (m - 1)| + |∑ i ∈ Finset.range (m - 1), S (i + 1) * (w (i + 1) - w i)| :=
        abs_sub _ _
    _ ≤ M * 1 + ∑ i ∈ Finset.range (m - 1), |S (i + 1) * (w (i + 1) - w i)| := by
        gcongr
        · rw [abs_mul, abs_of_nonneg hw_m1_nonneg]
          exact mul_le_mul (hS m le_rfl) (hw_le (m - 1) (by omega)) hw_m1_nonneg hM
        · exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ M + ∑ i ∈ Finset.range (m - 1), M * (w (i + 1) - w i) := by
        rw [mul_one]
        gcongr with i hi
        rw [Finset.mem_range] at hi
        have hdiff_nonneg : 0 ≤ w (i + 1) - w i := sub_nonneg.mpr (hw_mono i (by omega))
        rw [abs_mul, abs_of_nonneg hdiff_nonneg]
        exact mul_le_mul_of_nonneg_right (hS (i + 1) (by omega)) hdiff_nonneg
    _ = M + M * (w (m - 1) - w 0) := by
        rw [← Finset.mul_sum]
        congr 2
        have htel : ∀ d : ℕ, ∑ i ∈ Finset.range d, (w (i + 1) - w i) = w d - w 0 := by
          intro d
          induction d with
          | zero => simp
          | succ d ih => rw [Finset.sum_range_succ, ih]; ring
        exact htel (m - 1)
    _ ≤ M + M * 1 := by
        gcongr
        linarith [hw_le (m - 1) (by omega)]
    _ = 2 * M := by ring

private lemma dyadic_partition_Ioc (B M J : ℕ) (hM : M ≤ B * 2 ^ J) :
    Finset.Ioc B M = (Finset.range J).biUnion
      (fun j => Finset.Ioc (B * 2 ^ j) (min M (2 * (B * 2 ^ j)))) := by
  induction J generalizing M with
  | zero =>
    simp only [pow_zero, mul_one] at hM
    simp only [Finset.range_zero, Finset.biUnion_empty]
    ext x
    simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false, not_and, not_le]
    intro hx
    omega
  | succ J ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert]
    by_cases hMJ : M ≤ B * 2 ^ J
    · have h_last_empty : Finset.Ioc (B * 2 ^ J) (min M (2 * (B * 2 ^ J))) = ∅ := by
        ext x
        simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false, not_and, not_le]
        intro hx
        omega
      rw [h_last_empty, Finset.empty_union]
      exact ih M hMJ
    · have hJM : B * 2 ^ J < M := lt_of_not_ge hMJ
      have h_last_eq : min M (2 * (B * 2 ^ J)) = M := by
        rw [min_eq_left]
        simpa [pow_succ, mul_assoc, mul_comm 2] using hM
      have h_split : Finset.Ioc B M =
          Finset.Ioc (B * 2 ^ J) M ∪ Finset.Ioc B (B * 2 ^ J) := by
        ext x
        simp only [Finset.mem_Ioc, Finset.mem_union]
        have h1 : B ≤ B * 2 ^ J := Nat.le_mul_of_pos_right B (pow_pos (by decide) J)
        omega
      rw [h_split, h_last_eq]
      congr 1
      rw [ih (B * 2 ^ J) le_rfl]
      refine Finset.biUnion_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h2j : 2 * (B * 2 ^ j) ≤ B * 2 ^ J := by
        have hpow : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by decide) (by omega)
        calc 2 * (B * 2 ^ j) = B * 2 ^ (j + 1) := by rw [pow_succ]; ring
          _ ≤ B * 2 ^ J := Nat.mul_le_mul_left B hpow
      rw [min_eq_right (h2j.trans hJM.le), min_eq_right h2j]

private lemma dyadic_partition_disjoint (B M J : ℕ) :
    Set.PairwiseDisjoint (Finset.range J : Set ℕ)
      (fun j => Finset.Ioc (B * 2 ^ j) (min M (2 * (B * 2 ^ j)))) := by
  intro j1 _ j2 _ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_Ioc] at hx1 hx2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hpow : 2 ^ (j1 + 1) ≤ 2 ^ j2 := Nat.pow_le_pow_right (by decide) (by omega)
    have hle : 2 * (B * 2 ^ j1) ≤ B * 2 ^ j2 := by
      calc 2 * (B * 2 ^ j1) = B * 2 ^ (j1 + 1) := by rw [pow_succ]; ring
        _ ≤ B * 2 ^ j2 := Nat.mul_le_mul_left B hpow
    omega
  · have hpow : 2 ^ (j2 + 1) ≤ 2 ^ j1 := Nat.pow_le_pow_right (by decide) (by omega)
    have hle : 2 * (B * 2 ^ j2) ≤ B * 2 ^ j1 := by
      calc 2 * (B * 2 ^ j2) = B * 2 ^ (j2 + 1) := by rw [pow_succ]; ring
        _ ≤ B * 2 ^ j1 := Nat.mul_le_mul_left B hpow
    omega

private lemma log_two_gt_div_two : (10 : ℝ) / 16 < Real.log 2 := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp10 : Real.exp 10 < (2 : ℝ) ^ 16 := by
    calc Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 10 := by gcongr
      _ < (2 : ℝ) ^ 16 := by norm_num
  have hlog : (10 : ℝ) < 16 * Real.log 2 := by
    rw [← Real.log_exp 10]
    calc Real.log (Real.exp 10) < Real.log ((2 : ℝ) ^ 16) :=
          Real.log_lt_log (Real.exp_pos 10) hexp10
      _ = 16 * Real.log 2 := by rw [Real.log_pow]; norm_num
  linarith

private lemma two_div_log_two_lt_three : 2 / Real.log 2 < 3 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 2.72 ^ 2 := by gcongr
      _ < (2 : ℝ) ^ 3 := by norm_num
  have hlog : (2 : ℝ) < 3 * Real.log 2 := by
    conv_lhs => rw [← Real.log_exp 2]
    calc Real.log (Real.exp 2) < Real.log ((2 : ℝ) ^ 3) :=
          Real.log_lt_log (Real.exp_pos 2) hexp2
      _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
  exact (div_lt_iff₀ hlog2_pos).mpr (by linarith)

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) hexp1
    _ = 1 := Real.log_exp 1

private lemma dyadic_cell_param_bound (p N V : ℕ) (hp : p.Prime)
    (hℓ : 250 ≤ Real.log (Real.log (p : ℝ)))
    (hN_lo : (2 ^ ⌈32 * (Real.log (Real.log (p : ℝ))) ^ 2 / Real.log 2⌉₊) ^ 2 ≤ N)
    (hN_hi : N < p)
    (hV_lo : 2 ^ ⌈32 * (Real.log (Real.log (p : ℝ))) ^ 2 / Real.log 2⌉₊ ≤ V) :
    3 * (2 / (N : ℝ) + K_NV p N V) ^ (1 / 3 : ℝ) ≤
      9 * (Real.log (p : ℝ)) ^ (-3 : ℤ) := by
  set x : ℝ := Real.log (p : ℝ)
  set ℓ : ℝ := Real.log x
  set B : ℕ := 2 ^ ⌈32 * ℓ ^ 2 / Real.log 2⌉₊
  set r : ℕ := ⌈16 * ℓ⌉₊
  have hx_ge : Real.exp 250 ≤ x := by
    have hp1 : 1 < Real.log (p : ℝ) := by
      have hx0 : 0 < ℓ := by linarith
      have : 1 < Real.exp ℓ := Real.one_lt_exp_iff.mpr hx0
      have hx_pos : 0 < x := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        exact Real.log_pos (by linarith)
      rwa [Real.exp_log hx_pos] at this
    calc Real.exp 250 ≤ Real.exp ℓ := Real.exp_le_exp.mpr hℓ
      _ = x := Real.exp_log (by linarith)
  have hx_gt_16 : (16 : ℝ) ≤ x := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
    have hexp250 : (16 : ℝ) ≤ Real.exp 250 := by
      calc (16 : ℝ) ≤ (2 : ℝ) ^ 250 := by norm_num
        _ ≤ (Real.exp 1) ^ 250 := by gcongr
        _ = Real.exp 250 := by rw [← Real.exp_nat_mul]; norm_num
    exact hexp250.trans hx_ge
  have hx_pos : 0 < x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr_pos : 1 ≤ r := Nat.ceil_pos.mpr (by linarith)
  have hB_exp : Real.exp (32 * ℓ ^ 2) ≤ (B : ℝ) := by
    have hlogB : 32 * ℓ ^ 2 ≤ Real.log (B : ℝ) := by
      dsimp [B]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hceil : 32 * ℓ ^ 2 / Real.log 2 ≤ (⌈32 * ℓ ^ 2 / Real.log 2⌉₊ : ℝ) :=
        Nat.le_ceil _
      calc 32 * ℓ ^ 2 = (32 * ℓ ^ 2 / Real.log 2) * Real.log 2 := by
            field_simp [hlog2_pos.ne']
        _ ≤ (⌈32 * ℓ ^ 2 / Real.log 2⌉₊ : ℝ) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hceil hlog2_pos.le
    calc Real.exp (32 * ℓ ^ 2) ≤ Real.exp (Real.log (B : ℝ)) := Real.exp_le_exp.mpr hlogB
      _ = (B : ℝ) := Real.exp_log (by positivity)
  have hB_ge_2 : 2 ≤ B := by
    have h1 : 0 < 32 * ℓ ^ 2 / Real.log 2 := div_pos (by positivity) hlog2_pos
    have hceil1 : 1 ≤ ⌈32 * ℓ ^ 2 / Real.log 2⌉₊ := Nat.ceil_pos.mpr h1
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ ⌈32 * ℓ ^ 2 / Real.log 2⌉₊ := Nat.pow_le_pow_right (by decide) hceil1
  have hN2 : 2 ≤ N := by
    have : 2 ≤ B ^ 2 := by nlinarith
    exact this.trans hN_lo
  have hV1 : 1 ≤ V := (by omega : 1 ≤ B).trans hV_lo
  have hdiv := divisor_energy_split p N V r hp hN2 hV1
  have hx_inv10 : Real.exp (-10 * ℓ) = x ^ (-10 : ℤ) := by
    rw [show (-10 : ℝ) * ℓ = (-10 : ℤ) * Real.log x by push_cast; rfl,
      ← Real.rpow_intCast, Real.rpow_def_of_pos hx_pos]
    congr 1; ring
  have hx_inv9 : Real.exp (-9 * ℓ) = x ^ (-9 : ℤ) := by
    rw [show (-9 : ℝ) * ℓ = (-9 : ℤ) * Real.log x by push_cast; rfl,
      ← Real.rpow_intCast, Real.rpow_def_of_pos hx_pos]
    congr 1; ring
  have hB_inv : (1 : ℝ) / (B : ℝ) ≤ Real.exp (-32 * ℓ ^ 2) := by
    rw [one_div, show (-32 : ℝ) * ℓ ^ 2 = -(32 * ℓ ^ 2) by ring, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hB_exp
  have hexp_32_10 : Real.exp (-32 * ℓ ^ 2) ≤ x ^ (-10 : ℤ) := by
    rw [← hx_inv10, Real.exp_le_exp]
    nlinarith
  have hN_term : 2 / (N : ℝ) ≤ 2 * x ^ (-10 : ℤ) := by
    have hBN : (B : ℝ) ≤ (N : ℝ) := by
      have : B ≤ B ^ 2 := Nat.le_self_pow (by decide) B
      exact_mod_cast this.trans hN_lo
    calc 2 / (N : ℝ) ≤ 2 / (B : ℝ) := by gcongr
      _ = 2 * (1 / (B : ℝ)) := by ring
      _ ≤ 2 * Real.exp (-32 * ℓ ^ 2) := by gcongr
      _ ≤ 2 * x ^ (-10 : ℤ) := by gcongr
  have hlow_term : 12 * (1 + 2 * x / Real.log 2) ^ r / (V : ℝ) ≤ 12 * x ^ (-10 : ℤ) := by
    have h4x : 1 + 2 * x / Real.log 2 ≤ 4 * x := by
      have h1 : 2 * x / Real.log 2 = (2 / Real.log 2) * x := by ring
      rw [h1]
      nlinarith [two_div_log_two_lt_three]
    have h4_exp : (4 : ℝ) ≤ Real.exp 2 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := by gcongr
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h4x_exp : 4 * x ≤ Real.exp (ℓ + 2) := by
      calc 4 * x ≤ Real.exp 2 * Real.exp ℓ := by
            gcongr
            exact le_of_eq (Real.exp_log hx_pos).symm
        _ = Real.exp (ℓ + 2) := by rw [← Real.exp_add]; ring_nf
    have hr_le : (r : ℝ) ≤ 16 * ℓ + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hpow_exp : (1 + 2 * x / Real.log 2) ^ r ≤ Real.exp ((16 * ℓ + 1) * (ℓ + 2)) := by
      calc (1 + 2 * x / Real.log 2) ^ r ≤ (4 * x) ^ r := by gcongr
        _ ≤ (Real.exp (ℓ + 2)) ^ r := by gcongr
        _ = Real.exp ((r : ℝ) * (ℓ + 2)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((16 * ℓ + 1) * (ℓ + 2)) := by gcongr
    have hBV : (B : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV_lo
    calc 12 * (1 + 2 * x / Real.log 2) ^ r / (V : ℝ)
        ≤ 12 * Real.exp ((16 * ℓ + 1) * (ℓ + 2)) / (B : ℝ) := by gcongr
      _ = 12 * (Real.exp ((16 * ℓ + 1) * (ℓ + 2)) * (1 / (B : ℝ))) := by ring
      _ ≤ 12 * (Real.exp ((16 * ℓ + 1) * (ℓ + 2)) * Real.exp (-32 * ℓ ^ 2)) := by gcongr
      _ = 12 * Real.exp ((16 * ℓ + 1) * (ℓ + 2) - 32 * ℓ ^ 2) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ 12 * Real.exp (-10 * ℓ) := by
          gcongr
          nlinarith
      _ = 12 * x ^ (-10 : ℤ) := by rw [hx_inv10]
  have hhigh_term : 8 * (1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ)) ≤
      16 * x ^ (-9 : ℤ) := by
    have hlog2N : 1 + Real.log (2 * (N : ℝ)) ≤ 2 * x := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hNp : (2 * (N : ℝ)) ≤ 2 * (p : ℝ) := by exact_mod_cast (by omega : 2 * N ≤ 2 * p)
      have hlog_le : Real.log (2 * (N : ℝ)) ≤ Real.log 2 + x := by
        calc Real.log (2 * (N : ℝ)) ≤ Real.log (2 * (p : ℝ)) :=
              Real.log_le_log (by positivity) hNp
          _ = Real.log 2 + x := Real.log_mul (by norm_num) hp_pos.ne'
      linarith [log_two_lt_one]
    have h2r : (2 : ℝ) ^ (-(r : ℤ)) ≤ x ^ (-10 : ℤ) := by
      rw [← hx_inv10, ← Real.rpow_intCast (2 : ℝ) (-(r : ℤ))]
      have hpow_rw : (2 : ℝ) ^ ((-(r : ℤ) : ℤ) : ℝ) = Real.exp (-(r : ℝ) * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        push_cast
        ring_nf
      rw [hpow_rw, Real.exp_le_exp]
      have hr_ge : 16 * ℓ ≤ (r : ℝ) := Nat.le_ceil (16 * ℓ)
      have h10_le : 10 ≤ 16 * Real.log 2 := by linarith [log_two_gt_div_two]
      calc -(r : ℝ) * Real.log 2 ≤ -(16 * ℓ) * Real.log 2 := by
            nlinarith [hlog2_pos]
        _ = -(16 * Real.log 2) * ℓ := by ring
        _ ≤ -10 * ℓ := by nlinarith
    have h9_rw : x * x ^ (-10 : ℤ) = x ^ (-9 : ℤ) := by
      rw [← Real.rpow_intCast x (-10), ← Real.rpow_intCast x (-9)]
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]
      norm_num
    calc 8 * (1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ))
        ≤ 8 * (2 * x) * x ^ (-10 : ℤ) := by gcongr
      _ = 16 * (x * x ^ (-10 : ℤ)) := by ring
      _ = 16 * x ^ (-9 : ℤ) := by rw [h9_rw]
  have hsum_le : 2 / (N : ℝ) + K_NV p N V ≤ 27 * x ^ (-9 : ℤ) := by
    have h14 : 14 * x ^ (-10 : ℤ) ≤ x ^ (-9 : ℤ) := by
      have h10_eq : x ^ (-9 : ℤ) = x * x ^ (-10 : ℤ) := by
        rw [← Real.rpow_intCast x (-10), ← Real.rpow_intCast x (-9)]
        conv_rhs => lhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hx_pos]
        norm_num
      rw [h10_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hdiv' : K_NV p N V ≤ 12 * (1 + 2 * x / Real.log 2) ^ r / (V : ℝ) +
        8 * (1 + Real.log (2 * (N : ℝ))) * (2 : ℝ) ^ (-(r : ℤ)) := hdiv
    have hx9_nonneg : 0 ≤ x ^ (-9 : ℤ) := by positivity
    linarith [hdiv', hN_term, hlow_term, hhigh_term, h14, hx9_nonneg]
  have h27_rpow : (27 * x ^ (-9 : ℤ)) ^ (1 / 3 : ℝ) = 3 * x ^ (-3 : ℤ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have h27 : (27 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hx9 : (x ^ (-9 : ℤ)) ^ (1 / 3 : ℝ) = x ^ (-3 : ℤ) := by
      rw [← Real.rpow_intCast x (-9), ← Real.rpow_intCast x (-3),
        ← Real.rpow_mul hx_pos.le]
      norm_num
    rw [h27, hx9]
  calc 3 * (2 / (N : ℝ) + K_NV p N V) ^ (1 / 3 : ℝ)
      ≤ 3 * (27 * x ^ (-9 : ℤ)) ^ (1 / 3 : ℝ) := by
        gcongr
        have : 0 ≤ K_NV p N V := by
          unfold K_NV
          refine Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (le_min zero_le_one (by positivity))
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
        linarith [show (0 : ℝ) ≤ 2 / (N : ℝ) by positivity]
    _ = 9 * x ^ (-3 : ℤ) := by rw [h27_rpow]; ring

private lemma abs_eps_le_one (p n v : ℕ) : |eps p n v| ≤ 1 := by
  unfold eps
  split_ifs <;> norm_num

private lemma small_smooth_bound (p B : ℕ) (hB : 1 ≤ B) :
    |∑ n ∈ (Finset.Ioc (B ^ 2) (p - 1)).filter Odd,
      (1 / (2 * (n : ℝ) ^ 2)) *
        ∑ v ∈ (Finset.Ioc 0 B).filter Odd, eps p n v * theta ((v : ℝ) / (2 * n))| ≤ 1 / 2 := by
  set Z := B ^ 2
  have hZ1 : 1 ≤ Z := one_le_pow₀ hB
  set D := (Finset.Ioc Z (p - 1)).filter Odd
  have hinner : ∀ n ∈ D,
      |∑ v ∈ (Finset.Ioc 0 B).filter Odd, eps p n v * theta ((v : ℝ) / (2 * n))| ≤
        (Z : ℝ) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
      exact_mod_cast (by omega : 0 < n)
    calc |∑ v ∈ (Finset.Ioc 0 B).filter Odd, eps p n v * theta ((v : ℝ) / (2 * n))|
        ≤ ∑ v ∈ (Finset.Ioc 0 B).filter Odd, |eps p n v * theta ((v : ℝ) / (2 * n))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ (Finset.Ioc 0 B).filter Odd, (B : ℝ) / (n : ℝ) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hv_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1
          have hv_nonneg : 0 ≤ (v : ℝ) / (2 * (n : ℝ)) := by positivity
          have hth_nonneg : 0 ≤ theta ((v : ℝ) / (2 * (n : ℝ))) := theta_nonneg hv_nonneg
          have hth_le : theta ((v : ℝ) / (2 * (n : ℝ))) ≤ (B : ℝ) / (n : ℝ) := by
            calc theta ((v : ℝ) / (2 * (n : ℝ))) ≤ 2 * ((v : ℝ) / (2 * (n : ℝ))) :=
                  theta_le_two_mul hv_nonneg
              _ = (v : ℝ) / (n : ℝ) := by ring
              _ ≤ (B : ℝ) / (n : ℝ) := by
                  gcongr
                  exact_mod_cast hv_Ioc.2
          rw [abs_mul, abs_of_nonneg hth_nonneg]
          calc |eps p n v| * theta ((v : ℝ) / (2 * (n : ℝ)))
              ≤ 1 * ((B : ℝ) / (n : ℝ)) :=
                mul_le_mul (abs_eps_le_one p n v) hth_le hth_nonneg zero_le_one
            _ = (B : ℝ) / (n : ℝ) := one_mul _
      _ = (((Finset.Ioc 0 B).filter Odd).card : ℝ) * ((B : ℝ) / (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B : ℝ) * ((B : ℝ) / (n : ℝ)) := by
          gcongr
          have hc : ((Finset.Ioc 0 B).filter Odd).card ≤ (Finset.Ioc 0 B).card :=
            Finset.card_filter_le _ _
          have hc2 : (Finset.Ioc 0 B).card = B := by simp
          exact_mod_cast hc.trans_eq hc2
      _ = (Z : ℝ) / (n : ℝ) := by
          dsimp [Z]; push_cast; ring
  have htel_sum : ∑ n ∈ Finset.Ioc Z (max Z (p - 1)), (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (Z : ℝ) := by
    have hterm_tel : ∀ n ∈ Finset.Ioc Z (max Z (p - 1)),
        (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      have hnZ : Z < n := (Finset.mem_Ioc.mp hn).1
      have hn2 : 2 ≤ n := by omega
      have h0 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
      have h0' : (0 : ℝ) < n := by positivity
      have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
      have hdiff : 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) = 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
        field_simp [h0.ne', h0'.ne']
        linarith
      rw [hdiff]
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      nlinarith
    calc ∑ n ∈ Finset.Ioc Z (max Z (p - 1)), (1 : ℝ) / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Ioc Z (max Z (p - 1)), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum hterm_tel
      _ = 1 / (Z : ℝ) - 1 / ((max Z (p - 1) : ℕ) : ℝ) := by
          have htel : ∀ M0 : ℕ, Z ≤ M0 →
              ∑ n ∈ Finset.Ioc Z M0, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
                1 / (Z : ℝ) - 1 / (M0 : ℝ) := by
            intro M0 hZM
            induction M0, hZM using Nat.le_induction with
            | base => simp
            | succ M0 hle ih =>
              rw [show Finset.Ioc Z (M0 + 1) = insert (M0 + 1) (Finset.Ioc Z M0) by
                  ext k; simp only [Finset.mem_insert, Finset.mem_Ioc]; omega,
                Finset.sum_insert (by simp), ih]
              simp only [Nat.add_sub_cancel]
              push_cast
              ring
          exact htel (max Z (p - 1)) (le_max_left _ _)
      _ ≤ 1 / (Z : ℝ) := sub_le_self _ (by positivity)
  calc |∑ n ∈ D, (1 / (2 * (n : ℝ) ^ 2)) *
        ∑ v ∈ (Finset.Ioc 0 B).filter Odd, eps p n v * theta ((v : ℝ) / (2 * n))|
      ≤ ∑ n ∈ D, |(1 / (2 * (n : ℝ) ^ 2)) *
          ∑ v ∈ (Finset.Ioc 0 B).filter Odd, eps p n v * theta ((v : ℝ) / (2 * n))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ D, (1 / (2 * (n : ℝ) ^ 2)) * ((Z : ℝ) / (n : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hinner n hn) (by positivity)
    _ ≤ ∑ n ∈ D, (1 / 2 : ℝ) * ((1 : ℝ) / (n : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnZ : Z < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
        have hZn : (Z : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnZ.le
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hZn_div : (Z : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hZn
        calc (1 / (2 * (n : ℝ) ^ 2)) * ((Z : ℝ) / (n : ℝ))
            ≤ (1 / (2 * (n : ℝ) ^ 2)) * 1 :=
              mul_le_mul_of_nonneg_left hZn_div (by positivity)
          _ = (1 / 2 : ℝ) * ((1 : ℝ) / (n : ℝ) ^ 2) := by ring
    _ ≤ (1 / 2 : ℝ) * ∑ n ∈ Finset.Ioc Z (max Z (p - 1)), (1 : ℝ) / (n : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
        gcongr
        intro n hn
        have hn_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
        exact Finset.mem_Ioc.mpr ⟨hn_Ioc.1, hn_Ioc.2.trans (le_max_right _ _)⟩
    _ ≤ (1 / 2 : ℝ) * (1 / (Z : ℝ)) := by gcongr
    _ ≤ (1 / 2 : ℝ) * 1 := by
        gcongr
        exact div_le_one_of_le₀ (by exact_mod_cast hZ1) (by positivity)
    _ = 1 / 2 := mul_one _

/-- **Section 5 main bound** (Section 5.4, eqs. 47–51): for an odd prime `p` with
`ℓ = log (log p) ≥ 250`, `B = 2 ^ ⌈32 ℓ² / log 2⌉₊`, and `Z = B ^ 2`, we have
`|Phi_mid p Z - T_small p Z B| ≤ 10`. -/
theorem phi_mid_sub_T_small_bound (p : ℕ) (hp : p.Prime)
    (hℓ : 250 ≤ Real.log (Real.log (p : ℝ))) :
    let ℓ := Real.log (Real.log (p : ℝ))
    let B := 2 ^ ⌈32 * ℓ ^ 2 / Real.log 2⌉₊
    let Z := B ^ 2
    |Phi_mid p Z - T_small p Z B| ≤ 10 := by
  intro ℓ B Z
  set x : ℝ := Real.log (p : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx_ge : Real.exp 250 ≤ x := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hx_pos : 0 < x := Real.log_pos (by linarith)
    calc Real.exp 250 ≤ Real.exp ℓ := Real.exp_le_exp.mpr hℓ
      _ = x := Real.exp_log hx_pos
  have hx_ge_54 : (54 : ℝ) ≤ x := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
    have hexp250 : (54 : ℝ) ≤ Real.exp 250 := by
      calc (54 : ℝ) ≤ (2 : ℝ) ^ 250 := by norm_num
        _ ≤ (Real.exp 1) ^ 250 := by gcongr
        _ = Real.exp 250 := by rw [← Real.exp_nat_mul]; norm_num
    exact hexp250.trans hx_ge
  have hx_pos : 0 < x := by linarith
  have hB_ge_2 : 2 ≤ B := by
    have h1 : 0 < 32 * ℓ ^ 2 / Real.log 2 := div_pos (by positivity) hlog2_pos
    have hceil1 : 1 ≤ ⌈32 * ℓ ^ 2 / Real.log 2⌉₊ := Nat.ceil_pos.mpr h1
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ ⌈32 * ℓ ^ 2 / Real.log 2⌉₊ := Nat.pow_le_pow_right (by decide) hceil1
  have hB1 : 1 ≤ B := by omega
  have hZ1 : 1 ≤ Z := one_le_pow₀ hB1
  have hZ_even : Even Z := by
    have hB_even : Even B := by
      have h1 : 0 < 32 * ℓ ^ 2 / Real.log 2 := div_pos (by positivity) hlog2_pos
      have hceil1 : 1 ≤ ⌈32 * ℓ ^ 2 / Real.log 2⌉₊ := Nat.ceil_pos.mpr h1
      dsimp [B]
      exact (even_two.pow_of_ne_zero (by omega))
    exact hB_even.pow_of_ne_zero (by decide)
  -- Split Phi_mid p Z - T_small p Z B into pole_tail - smooth_tail - smooth_head
  set D := (Finset.Ioc Z (p - 1)).filter Odd
  have hBZ : B ≤ Z := Nat.le_self_pow (by decide) B
  have hsplit_v : ∀ n ∈ D,
      (Finset.Ico 1 (2 * n)).filter Odd =
        (Finset.Ioc 0 B).filter Odd ∪ (Finset.Ioc B (2 * n - 1)).filter Odd := by
    intro n hn
    have hnZ : Z < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    have hBn : B < 2 * n := by omega
    ext v
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_union]
    constructor
    · rintro ⟨⟨hv1, hv2⟩, hvodd⟩
      by_cases hvB : v ≤ B
      · exact Or.inl ⟨⟨hv1, hvB⟩, hvodd⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hvodd⟩
    · rintro (⟨⟨hv1, hv2⟩, hvodd⟩ | ⟨⟨hv1, hv2⟩, hvodd⟩)
      · exact ⟨⟨hv1, by omega⟩, hvodd⟩
      · exact ⟨⟨by omega, by omega⟩, hvodd⟩
  have hdisj_v : ∀ n ∈ D,
      Disjoint ((Finset.Ioc 0 B).filter Odd) ((Finset.Ioc B (2 * n - 1)).filter Odd) := by
    intro n _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hv1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hv2).1).1
    omega
  set pole_tail : ℝ := ∑ n ∈ D, (1 / (n : ℝ)) *
    ∑ v ∈ (Finset.Ioc B (2 * n - 1)).filter Odd, eps p n v / (v : ℝ)
  set smooth_tail : ℝ := ∑ n ∈ D, (1 / (n : ℝ)) *
    ∑ v ∈ (Finset.Ioc B (2 * n - 1)).filter Odd,
      (eps p n v / (v : ℝ)) * w_fn ((v : ℝ) / (2 * n))
  set smooth_head : ℝ := ∑ n ∈ D, (1 / (2 * (n : ℝ) ^ 2)) *
    ∑ v ∈ (Finset.Ioc 0 B).filter Odd, eps p n v * theta ((v : ℝ) / (2 * n))
  have hdecomp : Phi_mid p Z - T_small p Z B = pole_tail - smooth_tail - smooth_head := by
    have hPhi_rew : Phi_mid p Z =
        (T_small p Z B + pole_tail) - (smooth_head + smooth_tail) := by
      unfold Phi_mid T_small
      dsimp only [pole_tail, smooth_tail, smooth_head]
      have hterm : ∀ n ∈ D,
          -(1 / (2 * (n : ℝ) ^ 2)) *
            ∑ v ∈ (Finset.Ico 1 (2 * n)).filter Odd, eps p n v * rpsi0 ((v : ℝ) / (2 * n)) =
            ((1 / (n : ℝ)) * ∑ v ∈ (Finset.Ioc 0 B).filter Odd, eps p n v / (v : ℝ) +
             (1 / (n : ℝ)) *
               ∑ v ∈ (Finset.Ioc B (2 * n - 1)).filter Odd, eps p n v / (v : ℝ)) -
            ((1 / (2 * (n : ℝ) ^ 2)) *
               ∑ v ∈ (Finset.Ioc 0 B).filter Odd, eps p n v * theta ((v : ℝ) / (2 * n)) +
             (1 / (n : ℝ)) *
               ∑ v ∈ (Finset.Ioc B (2 * n - 1)).filter Odd,
                 (eps p n v / (v : ℝ)) * w_fn ((v : ℝ) / (2 * n))) := by
        intro n hn
        have hn_pos : (0 : ℝ) < n := by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
          exact_mod_cast (by omega : 0 < n)
        have hrpsi_rew : ∀ v ∈ (Finset.Ico 1 (2 * n)).filter Odd,
            -(1 / (2 * (n : ℝ) ^ 2)) * (eps p n v * rpsi0 ((v : ℝ) / (2 * n))) =
              (1 / (n : ℝ)) * (eps p n v / (v : ℝ)) -
              (1 / (2 * (n : ℝ) ^ 2)) * (eps p n v * theta ((v : ℝ) / (2 * n))) := by
          intro v hv
          have hv_pos : (0 : ℝ) < v := by
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1).1
            exact_mod_cast (by omega : 0 < v)
          unfold rpsi0
          field_simp [hn_pos.ne', hv_pos.ne']
          ring
        rw [Finset.mul_sum, Finset.sum_congr rfl hrpsi_rew, Finset.sum_sub_distrib,
          hsplit_v n hn, Finset.sum_union (hdisj_v n hn), Finset.sum_union (hdisj_v n hn)]
        have hw_tail : ∑ v ∈ (Finset.Ioc B (2 * n - 1)).filter Odd,
            (1 / (2 * (n : ℝ) ^ 2)) * (eps p n v * theta ((v : ℝ) / (2 * n))) =
            (1 / (n : ℝ)) * ∑ v ∈ (Finset.Ioc B (2 * n - 1)).filter Odd,
              (eps p n v / (v : ℝ)) * w_fn ((v : ℝ) / (2 * n)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hv_pos : (0 : ℝ) < v := by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1).1
            exact_mod_cast (by omega : 0 < v)
          unfold w_fn
          field_simp [hn_pos.ne', hv_pos.ne']
        rw [hw_tail]
        conv_lhs =>
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib]
    rw [hPhi_rew]
    ring
  -- Dyadic grid parameters K, J
  set K : ℕ := ⌈x / Real.log 2⌉₊
  set J : ℕ := ⌈(x + Real.log 2) / Real.log 2⌉₊
  have hp_le_Z2K : p - 1 ≤ Z * 2 ^ K := by
    have hlog_le : x ≤ (K : ℝ) * Real.log 2 := by
      have := Nat.le_ceil (x / Real.log 2)
      calc x = (x / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (K : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right this hlog2_pos.le
    have hp_le_2K : (p : ℝ) ≤ (2 : ℝ) ^ K := by
      calc (p : ℝ) = Real.exp x := (Real.exp_log (by exact_mod_cast hp.pos)).symm
        _ ≤ Real.exp ((K : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog_le
        _ = (2 : ℝ) ^ K := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hp_nat : p ≤ 2 ^ K := by exact_mod_cast hp_le_2K
    have h1 : 2 ^ K ≤ Z * 2 ^ K := Nat.le_mul_of_pos_left (2 ^ K) hZ1
    omega
  have hp2_le_B2J : 2 * p ≤ B * 2 ^ J := by
    have hlog_le : x + Real.log 2 ≤ (J : ℝ) * Real.log 2 := by
      have := Nat.le_ceil ((x + Real.log 2) / Real.log 2)
      calc x + Real.log 2 = ((x + Real.log 2) / Real.log 2) * Real.log 2 := by
            field_simp [hlog2_pos.ne']
        _ ≤ (J : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right this hlog2_pos.le
    have hp2_le_2J : (2 * (p : ℝ)) ≤ (2 : ℝ) ^ J := by
      calc (2 * (p : ℝ)) = Real.exp (x + Real.log 2) := by
            rw [Real.exp_add, Real.exp_log (by exact_mod_cast hp.pos), Real.exp_log (by norm_num)]
            ring
        _ ≤ Real.exp ((J : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog_le
        _ = (2 : ℝ) ^ J := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hp2_nat : 2 * p ≤ 2 ^ J := by exact_mod_cast hp2_le_2J
    exact hp2_nat.trans (Nat.le_mul_of_pos_left (2 ^ J) hB1)
  have hcol_sum : ∀ (k : ℕ) (hk : k < K) (n : ℕ)
      (hn : n ∈ (Finset.Ioc (Z * 2 ^ k) (min (p - 1) (2 * (Z * 2 ^ k)))).filter Odd)
      (vmax : ℕ) (hvmax : vmax ≤ 2 * n - 1),
      |∑ v ∈ (Finset.Ioc B vmax).filter Odd, eps p n v / (v : ℝ)| ≤
        ∑ j ∈ Finset.range J, 3 * (Gamma_n p (Z * 2 ^ k) (B * 2 ^ j) n) ^ (1 / 3 : ℝ) := by
    intro k _ n hn vmax hvmax
    have hn_mem := Finset.mem_filter.mp hn
    have hn_Ioc := Finset.mem_Ioc.mp hn_mem.1
    have hnp : n < p := by have := hp.two_le; omega
    have hvmax_le : vmax ≤ B * 2 ^ J := by omega
    have hpart := dyadic_partition_Ioc B vmax J hvmax_le
    have hdisj := dyadic_partition_disjoint B vmax J
    have hfilt_eq : (Finset.Ioc B vmax).filter Odd =
        (Finset.range J).biUnion
          (fun j => (Finset.Ioc (B * 2 ^ j) (min vmax (2 * (B * 2 ^ j)))).filter Odd) := by
      rw [hpart, Finset.filter_biUnion]
    have hdisj_odd : Set.PairwiseDisjoint (Finset.range J : Set ℕ)
        (fun j => (Finset.Ioc (B * 2 ^ j) (min vmax (2 * (B * 2 ^ j)))).filter Odd) := by
      intro j1 hj1 j2 hj2 hne
      exact (hdisj hj1 hj2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hfilt_eq, Finset.sum_biUnion hdisj_odd]
    calc |∑ j ∈ Finset.range J,
          ∑ v ∈ (Finset.Ioc (B * 2 ^ j) (min vmax (2 * (B * 2 ^ j)))).filter Odd,
            eps p n v / (v : ℝ)|
        ≤ ∑ j ∈ Finset.range J,
            |∑ v ∈ (Finset.Ioc (B * 2 ^ j) (min vmax (2 * (B * 2 ^ j)))).filter Odd,
              eps p n v / (v : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range J, 3 * (Gamma_n p (Z * 2 ^ k) (B * 2 ^ j) n) ^ (1 / 3 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hN2 : 2 ≤ Z * 2 ^ k := by
            have : Z ≤ Z * 2 ^ k := Nat.le_mul_of_pos_right Z (pow_pos (by decide) k)
            have : 2 ≤ Z := by nlinarith
            omega
          have hNeven : Even (Z * 2 ^ k) := hZ_even.mul_right _
          have hV1 : 1 ≤ B * 2 ^ j := Nat.mul_pos hB1 (pow_pos (by decide) j)
          exact column_bound p (Z * 2 ^ k) (B * 2 ^ j) n (B * 2 ^ j)
            (min vmax (2 * (B * 2 ^ j))) hp hN2 hNeven hV1 hn_Ioc.1
            (hn_Ioc.2.trans (min_le_right _ _)) hnp hn_mem.2 le_rfl (min_le_right _ _)
  have hD_part : D = (Finset.range K).biUnion
      (fun k => (Finset.Ioc (Z * 2 ^ k) (min (p - 1) (2 * (Z * 2 ^ k)))).filter Odd) := by
    dsimp [D]
    rw [dyadic_partition_Ioc Z (p - 1) K hp_le_Z2K, Finset.filter_biUnion]
  have hD_disj : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
      (fun k => (Finset.Ioc (Z * 2 ^ k) (min (p - 1) (2 * (Z * 2 ^ k)))).filter Odd) := by
    intro k1 hk1 k2 hk2 hne
    exact (dyadic_partition_disjoint Z (p - 1) K hk1 hk2 hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcell_bd : ∀ k < K, ∀ j < J,
      3 * ∑ n ∈ (Finset.Ioc (Z * 2 ^ k) (min (p - 1) (2 * (Z * 2 ^ k)))).filter Odd,
        (1 / (n : ℝ)) * (Gamma_n p (Z * 2 ^ k) (B * 2 ^ j) n) ^ (1 / 3 : ℝ) ≤
        9 * x ^ (-3 : ℤ) := by
    intro k hk j hj
    set Nk := Z * 2 ^ k
    set Vj := B * 2 ^ j
    by_cases hNk_lt_p : Nk < p
    · have hN2 : 2 ≤ Nk := by
        have : Z ≤ Nk := Nat.le_mul_of_pos_right Z (pow_pos (by decide) k)
        have : 2 ≤ Z := by nlinarith
        omega
      have hV1 : 1 ≤ Vj := Nat.mul_pos hB1 (pow_pos (by decide) j)
      have hhold : ∑ n ∈ (Finset.Ioc Nk (min (2 * Nk) (p - 1))).filter Odd,
          (1 / (n : ℝ)) * (Gamma_n p Nk Vj n) ^ (1 / 3 : ℝ) ≤
            (2 / (Nk : ℝ) + K_NV p Nk Vj) ^ (1 / 3 : ℝ) :=
        cell_holder_bound p Nk Vj hp hN2 hV1
      have hmin_comm : (Finset.Ioc Nk (min (p - 1) (2 * Nk))).filter Odd =
          (Finset.Ioc Nk (min (2 * Nk) (p - 1))).filter Odd := by
        rw [min_comm]
      rw [hmin_comm]
      have hparam := dyadic_cell_param_bound p Nk Vj hp hℓ
        (Nat.le_mul_of_pos_right Z (pow_pos (by decide) k)) hNk_lt_p
        (Nat.le_mul_of_pos_right B (pow_pos (by decide) j))
      linarith
    · have h_empty : (Finset.Ioc Nk (min (p - 1) (2 * Nk))).filter Odd = ∅ := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false, not_and]
        intro hn _
        omega
      rw [h_empty, Finset.sum_empty, mul_zero]
      positivity
  have hKJ_bound : (K : ℝ) * (J : ℝ) * (9 * x ^ (-3 : ℤ)) ≤ 1 := by
    have hK_le : (K : ℝ) ≤ 2 * x := by
      have hceil : (K : ℝ) < x / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h23 : x / Real.log 2 = (1 / 2) * (2 * x / Real.log 2) := by ring
      have hlog : x / Real.log 2 < (3 / 2) * x := by
        have := two_div_log_two_lt_three
        calc x / Real.log 2 = (1 / 2) * ((2 / Real.log 2) * x) := by ring
          _ < (1 / 2) * (3 * x) := by gcongr
          _ = (3 / 2) * x := by ring
      linarith
    have hJ_le : (J : ℝ) ≤ 3 * x := by
      have hceil : (J : ℝ) < (x + Real.log 2) / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hlog : x / Real.log 2 < (3 / 2) * x := by
        calc x / Real.log 2 = (1 / 2) * ((2 / Real.log 2) * x) := by ring
          _ < (1 / 2) * (3 * x) := by gcongr; exact two_div_log_two_lt_three
          _ = (3 / 2) * x := by ring
      have hsplit : (x + Real.log 2) / Real.log 2 = x / Real.log 2 + 1 := by
        field_simp [hlog2_pos.ne']
      linarith [log_two_lt_one]
    have hKJ_prod : (K : ℝ) * (J : ℝ) ≤ 6 * x ^ 2 := by
      calc (K : ℝ) * (J : ℝ) ≤ (2 * x) * (3 * x) :=
            mul_le_mul hK_le hJ_le (by positivity) (by positivity)
        _ = 6 * x ^ 2 := by ring
    have hx_inv_rw : x ^ 2 * x ^ (-3 : ℤ) = x⁻¹ := by
      rw [← Real.rpow_intCast x (-3), show x ^ 2 = x ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_add hx_pos]
      norm_num
      exact Real.rpow_neg_one x
    calc (K : ℝ) * (J : ℝ) * (9 * x ^ (-3 : ℤ))
        ≤ (6 * x ^ 2) * (9 * x ^ (-3 : ℤ)) := by gcongr
      _ = 54 * (x ^ 2 * x ^ (-3 : ℤ)) := by ring
      _ = 54 * x⁻¹ := by rw [hx_inv_rw]
      _ ≤ 54 * (54 : ℝ)⁻¹ := by gcongr
      _ = 1 := by norm_num
  have hpole_bd : |pole_tail| ≤ 1 := by
    dsimp only [pole_tail]
    rw [hD_part, Finset.sum_biUnion hD_disj]
    calc |∑ k ∈ Finset.range K,
          ∑ n ∈ (Finset.Ioc (Z * 2 ^ k) (min (p - 1) (2 * (Z * 2 ^ k)))).filter Odd,
            (1 / (n : ℝ)) *
              ∑ v ∈ (Finset.Ioc B (2 * n - 1)).filter Odd, eps p n v / (v : ℝ)|
        ≤ ∑ k ∈ Finset.range K,
            ∑ n ∈ (Finset.Ioc (Z * 2 ^ k) (min (p - 1) (2 * (Z * 2 ^ k)))).filter Odd,
              (1 / (n : ℝ)) *
                |∑ v ∈ (Finset.Ioc B (2 * n - 1)).filter Odd, eps p n v / (v : ℝ)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ∑ k ∈ Finset.range K,
            ∑ n ∈ (Finset.Ioc (Z * 2 ^ k) (min (p - 1) (2 * (Z * 2 ^ k)))).filter Odd,
              (1 / (n : ℝ)) *
                ∑ j ∈ Finset.range J, 3 * (Gamma_n p (Z * 2 ^ k) (B * 2 ^ j) n) ^ (1 / 3 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun n hn => ?_
          exact mul_le_mul_of_nonneg_left
            (hcol_sum k (Finset.mem_range.mp hk) n hn (2 * n - 1) le_rfl) (by positivity)
      _ = ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range J,
            3 * ∑ n ∈ (Finset.Ioc (Z * 2 ^ k) (min (p - 1) (2 * (Z * 2 ^ k)))).filter Odd,
              (1 / (n : ℝ)) * (Gamma_n p (Z * 2 ^ k) (B * 2 ^ j) n) ^ (1 / 3 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range J, 9 * x ^ (-3 : ℤ) :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j hj =>
            hcell_bd k (Finset.mem_range.mp hk) j (Finset.mem_range.mp hj)
      _ = (K : ℝ) * (J : ℝ) * (9 * x ^ (-3 : ℤ)) := by simp [mul_assoc]
      _ ≤ 1 := hKJ_bound
  have hsmooth_tail_bd : |smooth_tail| ≤ 2 := by
    have habel_n : ∀ (k : ℕ) (hk : k < K) (n : ℕ)
        (hn : n ∈ (Finset.Ioc (Z * 2 ^ k) (min (p - 1) (2 * (Z * 2 ^ k)))).filter Odd),
        |∑ v ∈ (Finset.Ioc B (2 * n - 1)).filter Odd,
            (eps p n v / (v : ℝ)) * w_fn ((v : ℝ) / (2 * n))| ≤
          2 * ∑ j ∈ Finset.range J,
            3 * (Gamma_n p (Z * 2 ^ k) (B * 2 ^ j) n) ^ (1 / 3 : ℝ) := by
      intro k hk n hn
      have hn_mem := Finset.mem_filter.mp hn
      have hnZ : Z < n := by
        have := (Finset.mem_Ioc.mp hn_mem.1).1
        have : Z ≤ Z * 2 ^ k := Nat.le_mul_of_pos_right Z (pow_pos (by decide) k)
        omega
      let m := (2 * n - 1) - B
      let a : ℕ → ℝ := fun i =>
        if Odd (B + 1 + i) then eps p n (B + 1 + i) / ((B + 1 + i : ℕ) : ℝ) else 0
      let w : ℕ → ℝ := fun i => w_fn (((B + 1 + i : ℕ) : ℝ) / (2 * (n : ℝ)))
      have hsum_eq : ∑ v ∈ (Finset.Ioc B (2 * n - 1)).filter Odd,
            (eps p n v / (v : ℝ)) * w_fn ((v : ℝ) / (2 * n)) =
          ∑ i ∈ Finset.range m, a i * w i := by
        rw [Finset.sum_filter]
        refine Finset.sum_bij (fun v _ => v - (B + 1)) ?_ ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_Ioc] at hv
          rw [Finset.mem_range]
          omega
        · intro v1 hv1 v2 hv2 heq
          rw [Finset.mem_Ioc] at hv1 hv2
          omega
        · intro i hi
          rw [Finset.mem_range] at hi
          refine ⟨B + 1 + i, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro v hv
          rw [Finset.mem_Ioc] at hv
          have hv_eq : B + 1 + (v - (B + 1)) = v := by omega
          dsimp [a, w]
          rw [hv_eq]
          split_ifs <;> ring
      rw [hsum_eq]
      have hM_nonneg : 0 ≤ ∑ j ∈ Finset.range J,
          3 * (Gamma_n p (Z * 2 ^ k) (B * 2 ^ j) n) ^ (1 / 3 : ℝ) := by
        refine Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (Real.rpow_nonneg ?_ _)
        unfold Gamma_n
        refine add_nonneg (by positivity) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
            (le_min (by positivity) (by positivity))))
      have hS_bd : ∀ t ≤ m, |∑ i ∈ Finset.range t, a i| ≤
          ∑ j ∈ Finset.range J,
            3 * (Gamma_n p (Z * 2 ^ k) (B * 2 ^ j) n) ^ (1 / 3 : ℝ) := by
        intro t ht
        have ht_eq : ∑ i ∈ Finset.range t, a i =
            ∑ v ∈ (Finset.Ioc B (B + t)).filter Odd, eps p n v / (v : ℝ) := by
          rw [Finset.sum_filter]
          symm
          refine Finset.sum_bij (fun v _ => v - (B + 1)) ?_ ?_ ?_ ?_
          · intro v hv; rw [Finset.mem_Ioc] at hv; rw [Finset.mem_range]; omega
          · intro v1 hv1 v2 hv2 heq; rw [Finset.mem_Ioc] at hv1 hv2; omega
          · intro i hi; rw [Finset.mem_range] at hi
            exact ⟨B + 1 + i, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro v hv; rw [Finset.mem_Ioc] at hv
            have hv_eq : B + 1 + (v - (B + 1)) = v := by omega
            dsimp [a]; rw [hv_eq]
        rw [ht_eq]
        exact hcol_sum k hk n hn (B + t) (by omega)
      refine abel_summation_increasing a w
        (w_fn_nonneg (by positivity))
        (fun i _ => w_fn_mono (by positivity) (by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by omega : B + 1 + i ≤ B + 1 + (i + 1))))
        (fun i hi => w_fn_le_one (by positivity) (by
          rw [div_le_one (by exact_mod_cast (by omega : 0 < 2 * n))]
          exact_mod_cast (by omega : B + 1 + i ≤ 2 * n)))
        _ hM_nonneg hS_bd
    dsimp only [smooth_tail]
    rw [hD_part, Finset.sum_biUnion hD_disj]
    calc |∑ k ∈ Finset.range K,
          ∑ n ∈ (Finset.Ioc (Z * 2 ^ k) (min (p - 1) (2 * (Z * 2 ^ k)))).filter Odd,
            (1 / (n : ℝ)) *
              ∑ v ∈ (Finset.Ioc B (2 * n - 1)).filter Odd,
                (eps p n v / (v : ℝ)) * w_fn ((v : ℝ) / (2 * n))|
        ≤ ∑ k ∈ Finset.range K,
            ∑ n ∈ (Finset.Ioc (Z * 2 ^ k) (min (p - 1) (2 * (Z * 2 ^ k)))).filter Odd,
              (1 / (n : ℝ)) *
                |∑ v ∈ (Finset.Ioc B (2 * n - 1)).filter Odd,
                  (eps p n v / (v : ℝ)) * w_fn ((v : ℝ) / (2 * n))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ∑ k ∈ Finset.range K,
            ∑ n ∈ (Finset.Ioc (Z * 2 ^ k) (min (p - 1) (2 * (Z * 2 ^ k)))).filter Odd,
              (1 / (n : ℝ)) * (2 * ∑ j ∈ Finset.range J,
                3 * (Gamma_n p (Z * 2 ^ k) (B * 2 ^ j) n) ^ (1 / 3 : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun n hn => ?_
          exact mul_le_mul_of_nonneg_left
            (habel_n k (Finset.mem_range.mp hk) n hn) (by positivity)
      _ = 2 * ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range J,
            3 * ∑ n ∈ (Finset.Ioc (Z * 2 ^ k) (min (p - 1) (2 * (Z * 2 ^ k)))).filter Odd,
              (1 / (n : ℝ)) * (Gamma_n p (Z * 2 ^ k) (B * 2 ^ j) n) ^ (1 / 3 : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ 2 * ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range J, 9 * x ^ (-3 : ℤ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j hj =>
              hcell_bd k (Finset.mem_range.mp hk) j (Finset.mem_range.mp hj))
            (by norm_num)
      _ = 2 * ((K : ℝ) * (J : ℝ) * (9 * x ^ (-3 : ℤ))) := by simp [mul_assoc]
      _ ≤ 2 * 1 := by gcongr
      _ = 2 := mul_one 2
  have hsmooth_head_bd : |smooth_head| ≤ 1 / 2 := small_smooth_bound p B hB1
  rw [hdecomp]
  calc |pole_tail - smooth_tail - smooth_head|
      ≤ |pole_tail - smooth_tail| + |smooth_head| := abs_sub _ _
    _ ≤ (|pole_tail| + |smooth_tail|) + |smooth_head| := by gcongr; exact abs_sub _ _
    _ ≤ (1 + 2) + 1 / 2 := by linarith
    _ ≤ 10 := by norm_num

end MiddleRange

end Arxiv.«2501.03234».LargeNum
