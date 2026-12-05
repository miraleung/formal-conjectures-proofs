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

public import Erdos620.Defs

/-!
# Information-Theoretic Inequalities and Finite Shared Rejection Sampling

This module provides a self-contained, measure-theory-free toolkit for finite probability
distributions used in the AEKS-style proof for Erdős Problem 620:
1. Probability vectors `IsProbVec`, total variation distance `tvDist`, KL divergence `klDiv`,
   and weighted entropy `weightedEntropy` over finite types.
2. Elementary properties of `tvDist` (nonnegativity, symmetry, triangle inequality, `min`/`max`
   identities), nonnegativity of `klDiv`, and the Pinsker–Hellinger bound
   `tvDist a b ≤ Real.sqrt (klDiv a b)`.
3. Weighted entropy bounds: lower bound under a uniform density upper bound, support-weight
   upper bound, conditioning split bound on a subset $D$ and its complement, and the mixture
   entropy increment identity.
4. Finite-support shared rejection sampling (`exists_shared_rejection_law`), constructed by exact
   finite-horizon recursion over an adaptive partition of $[0, 1]$ without invoking `MeasureTheory`.
-/

@[expose] public section

namespace Erdos620.AEKS

/-! ### Part 1: Finite Probability Vectors, Total Variation, KL Divergence, Weighted Entropy -/

/-- A nonnegative real-valued function on a finite type whose entries sum to `1`. -/
def IsProbVec {α : Type*} [Fintype α] (a : α → ℝ) : Prop :=
  (∀ y, 0 ≤ a y) ∧ ∑ y, a y = 1

/-- Total variation distance between two real-valued functions on a finite type. -/
noncomputable def tvDist {α : Type*} [Fintype α] (a b : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y, |a y - b y|

/-- Relative entropy (KL divergence) `∑ y, a y * Real.log (a y / b y)` on a finite type. -/
noncomputable def klDiv {α : Type*} [Fintype α] (a b : α → ℝ) : ℝ :=
  ∑ y, a y * Real.log (a y / b y)

/-- Weighted entropy `∑ y, a y * Real.log (w y / a y)` on a finite type. -/
noncomputable def weightedEntropy {α : Type*} [Fintype α] (w a : α → ℝ) : ℝ :=
  ∑ y, a y * Real.log (w y / a y)

private lemma isProbVec_le_one {α : Type*} [Fintype α] {a : α → ℝ}
    (ha : IsProbVec a) (y : α) : a y ≤ 1 := by
  rw [← ha.2]
  exact Finset.single_le_sum (fun x _ => ha.1 x) (Finset.mem_univ y)

private lemma isProbVec_exists_pos {α : Type*} [Fintype α] {a : α → ℝ}
    (ha : IsProbVec a) : ∃ y, 0 < a y := by
  by_contra h
  push Not at h
  have hzero : ∀ y, a y = 0 := fun y => le_antisymm (h y) (ha.1 y)
  have hsum : ∑ y, a y = 0 := Finset.sum_eq_zero fun y _ => hzero y
  linarith [ha.2]

theorem tvDist_nonneg {α : Type*} [Fintype α] (a b : α → ℝ) : 0 ≤ tvDist a b :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem tvDist_comm {α : Type*} [Fintype α] (a b : α → ℝ) : tvDist a b = tvDist b a := by
  simp only [tvDist]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem tvDist_triangle {α : Type*} [Fintype α] (a b c : α → ℝ) :
    tvDist a c ≤ tvDist a b + tvDist b c := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y _ => abs_sub_le (a y) (b y) (c y)) (by positivity)

theorem tvDist_le_one {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) : tvDist a b ≤ 1 := by
  unfold tvDist
  have hsum : ∑ y, |a y - b y| ≤ 2 := by
    calc ∑ y, |a y - b y|
        ≤ ∑ y, (a y + b y) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have h1 : |a y - b y| ≤ |a y| + |b y| := abs_sub _ _
          rwa [abs_of_nonneg (ha.1 y), abs_of_nonneg (hb.1 y)] at h1
      _ = (∑ y, a y) + ∑ y, b y := Finset.sum_add_distrib
      _ = 2 := by rw [ha.2, hb.2]; norm_num
  linarith

theorem sum_min_eq_one_sub_tvDist {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) :
    (∑ y, min (a y) (b y)) = 1 - tvDist a b := by
  have hpt : ∀ y, min (a y) (b y) = (1 / 2 : ℝ) * (a y + b y - |a y - b y|) := fun y => by
    rcases le_total (a y) (b y) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  calc ∑ y, min (a y) (b y)
      = ∑ y, (1 / 2 : ℝ) * (a y + b y - |a y - b y|) := Finset.sum_congr rfl fun y _ => hpt y
    _ = (1 / 2 : ℝ) * ∑ y, (a y + b y - |a y - b y|) := (Finset.mul_sum ..).symm
    _ = (1 / 2 : ℝ) * ((∑ y, a y) + (∑ y, b y) - ∑ y, |a y - b y|) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = 1 - tvDist a b := by
        rw [ha.2, hb.2, tvDist]
        ring

theorem sum_max_eq_one_add_tvDist {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) :
    (∑ y, max (a y) (b y)) = 1 + tvDist a b := by
  have hpt : ∀ y, max (a y) (b y) = (1 / 2 : ℝ) * (a y + b y + |a y - b y|) := fun y => by
    rcases le_total (a y) (b y) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  calc ∑ y, max (a y) (b y)
      = ∑ y, (1 / 2 : ℝ) * (a y + b y + |a y - b y|) := Finset.sum_congr rfl fun y _ => hpt y
    _ = (1 / 2 : ℝ) * ∑ y, (a y + b y + |a y - b y|) := (Finset.mul_sum ..).symm
    _ = (1 / 2 : ℝ) * ((∑ y, a y) + (∑ y, b y) + ∑ y, |a y - b y|) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = 1 + tvDist a b := by
        rw [ha.2, hb.2, tvDist]
        ring

theorem klDiv_nonneg {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) (hab : ∀ y, 0 < a y → 0 < b y) :
    0 ≤ klDiv a b := by
  have hpt : ∀ y, a y - b y ≤ a y * Real.log (a y / b y) := fun y => by
    rcases (ha.1 y).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_sub]
      linarith [hb.1 y]
    · have hbpos : 0 < b y := hab y hpos
      have hlog : Real.log (b y / a y) ≤ b y / a y - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hbpos hpos)
      have hneg : Real.log (b y / a y) = -Real.log (a y / b y) := by
        rw [Real.log_div hbpos.ne' hpos.ne', Real.log_div hpos.ne' hbpos.ne']
        ring
      have hmul : a y * Real.log (b y / a y) ≤ a y * (b y / a y - 1) :=
        mul_le_mul_of_nonneg_left hlog hpos.le
      have hrhs : a y * (b y / a y - 1) = b y - a y := by
        field_simp
      rw [hneg] at hmul
      linarith
  have hsum : ∑ y, (a y - b y) ≤ klDiv a b := Finset.sum_le_sum fun y _ => hpt y
  rw [Finset.sum_sub_distrib, ha.2, hb.2, sub_self] at hsum
  exact hsum

theorem tvDist_le_sqrt_klDiv {α : Type*} [Fintype α] {a b : α → ℝ}
    (ha : IsProbVec a) (hb : IsProbVec b) (hab : ∀ y, 0 < a y → 0 < b y) :
    tvDist a b ≤ Real.sqrt (klDiv a b) := by
  have hpt : ∀ y, 2 * a y - 2 * Real.sqrt (a y * b y) ≤ a y * Real.log (a y / b y) := fun y => by
    rcases (ha.1 y).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · have hbpos : 0 < b y := hab y hpos
      have hratio : 0 < b y / a y := div_pos hbpos hpos
      have hsqrt_pos : 0 < Real.sqrt (b y / a y) := Real.sqrt_pos.mpr hratio
      have hlog : Real.log (Real.sqrt (b y / a y)) ≤ Real.sqrt (b y / a y) - 1 :=
        Real.log_le_sub_one_of_pos hsqrt_pos
      have h2log : 2 * Real.log (Real.sqrt (b y / a y)) = -Real.log (a y / b y) := by
        rw [Real.log_sqrt hratio.le, Real.log_div hbpos.ne' hpos.ne',
          Real.log_div hpos.ne' hbpos.ne']
        ring
      have hmul :
          a y * (2 * Real.log (Real.sqrt (b y / a y))) ≤
            a y * (2 * (Real.sqrt (b y / a y) - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos.le
      have hsqrt_mul : a y * Real.sqrt (b y / a y) = Real.sqrt (a y * b y) := by
        rw [Real.sqrt_div hbpos.le, ← mul_div_assoc]
        have ha_sq : a y = Real.sqrt (a y) * Real.sqrt (a y) := (Real.mul_self_sqrt hpos.le).symm
        have hsq_pos : Real.sqrt (a y) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        calc a y * Real.sqrt (b y) / Real.sqrt (a y)
            = (Real.sqrt (a y) * Real.sqrt (a y)) * Real.sqrt (b y) / Real.sqrt (a y) := by
                rw [← ha_sq]
          _ = Real.sqrt (a y) * Real.sqrt (b y) := by field_simp
          _ = Real.sqrt (a y * b y) := (Real.sqrt_mul hpos.le (b y)).symm
      rw [h2log] at hmul
      have hrhs : a y * (2 * (Real.sqrt (b y / a y) - 1)) =
          2 * Real.sqrt (a y * b y) - 2 * a y := by
        have : a y * (2 * (Real.sqrt (b y / a y) - 1)) =
            2 * (a y * Real.sqrt (b y / a y)) - 2 * a y := by ring
        rw [this, hsqrt_mul]
      linarith
  have hhell : ∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2 ≤ klDiv a b := by
    have hsum1 :
        ∑ y, (2 * a y - 2 * Real.sqrt (a y * b y)) ≤ klDiv a b :=
      Finset.sum_le_sum fun y _ => hpt y
    have hsum2 :
        ∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2 =
          ∑ y, (2 * a y - 2 * Real.sqrt (a y * b y)) := by
      have hexp : ∀ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2 =
          a y + b y - 2 * Real.sqrt (a y * b y) := fun y => by
        rw [sub_sq, Real.sq_sqrt (ha.1 y), Real.sq_sqrt (hb.1 y),
          mul_assoc, ← Real.sqrt_mul (ha.1 y) (b y)]
        ring
      calc ∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2
          = ∑ y, (a y + b y - 2 * Real.sqrt (a y * b y)) :=
              Finset.sum_congr rfl fun y _ => hexp y
        _ = (∑ y, a y) + (∑ y, b y) - 2 * ∑ y, Real.sqrt (a y * b y) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 2 * (∑ y, a y) - 2 * ∑ y, Real.sqrt (a y * b y) := by rw [ha.2, hb.2]; ring
        _ = ∑ y, (2 * a y - 2 * Real.sqrt (a y * b y)) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hplus : ∑ y, (Real.sqrt (a y) + Real.sqrt (b y)) ^ 2 ≤ 4 := by
    have hpt_plus : ∀ y, (Real.sqrt (a y) + Real.sqrt (b y)) ^ 2 ≤ 2 * (a y + b y) := fun y => by
      have hsq : 0 ≤ (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (a y) ^ 2 = a y := Real.sq_sqrt (ha.1 y)
      have h2 : Real.sqrt (b y) ^ 2 = b y := Real.sq_sqrt (hb.1 y)
      nlinarith
    calc ∑ y, (Real.sqrt (a y) + Real.sqrt (b y)) ^ 2
        ≤ ∑ y, 2 * (a y + b y) := Finset.sum_le_sum fun y _ => hpt_plus y
      _ = 2 * ((∑ y, a y) + ∑ y, b y) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 4 := by rw [ha.2, hb.2]; norm_num
  have habs_eq : ∀ y, |a y - b y| =
      |Real.sqrt (a y) - Real.sqrt (b y)| * (Real.sqrt (a y) + Real.sqrt (b y)) := fun y => by
    have hdiff : a y - b y =
        (Real.sqrt (a y) - Real.sqrt (b y)) * (Real.sqrt (a y) + Real.sqrt (b y)) := by
      have hsq := sq_sub_sq (Real.sqrt (a y)) (Real.sqrt (b y))
      rw [Real.sq_sqrt (ha.1 y), Real.sq_sqrt (hb.1 y)] at hsq
      linarith
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs :
      (∑ y, |a y - b y|) ^ 2 ≤
        (∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2) *
          (∑ y, (Real.sqrt (a y) + Real.sqrt (b y)) ^ 2) := by
    have hrewrite :
        ∑ y, |a y - b y| =
          ∑ y, |Real.sqrt (a y) - Real.sqrt (b y)| * (Real.sqrt (a y) + Real.sqrt (b y)) :=
      Finset.sum_congr rfl fun y _ => habs_eq y
    rw [hrewrite]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y => |Real.sqrt (a y) - Real.sqrt (b y)|)
      (fun y => Real.sqrt (a y) + Real.sqrt (b y))
    simpa only [sq_abs] using h
  have hhell_nonneg : 0 ≤ ∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_le : (tvDist a b) ^ 2 ≤ klDiv a b := by
    have h4 : (∑ y, |a y - b y|) ^ 2 ≤ klDiv a b * 4 := by
      calc (∑ y, |a y - b y|) ^ 2
          ≤ (∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2) *
              (∑ y, (Real.sqrt (a y) + Real.sqrt (b y)) ^ 2) := hcs
        _ ≤ (∑ y, (Real.sqrt (a y) - Real.sqrt (b y)) ^ 2) * 4 :=
              mul_le_mul_of_nonneg_left hplus hhell_nonneg
        _ ≤ klDiv a b * 4 := mul_le_mul_of_nonneg_right hhell (by positivity)
    unfold tvDist
    nlinarith
  exact Real.le_sqrt_of_sq_le hsq_le

theorem weightedEntropy_ge_neg_log {α : Type*} [Fintype α] {w a : α → ℝ} {x : ℝ}
    (ha : IsProbVec a) (_hw : ∀ y, 0 < w y) (hx : 0 < x) (hax : ∀ y, a y ≤ x * w y) :
    -Real.log x ≤ weightedEntropy w a := by
  have hpt : ∀ y, a y * (-Real.log x) ≤ a y * Real.log (w y / a y) := fun y => by
    rcases (ha.1 y).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hinv : x⁻¹ ≤ w y / a y := by
        rw [inv_eq_one_div, div_le_div_iff₀ hx hpos]
        linarith [hax y]
      have hlog : -Real.log x ≤ Real.log (w y / a y) := by
        rw [← Real.log_inv]
        exact Real.log_le_log (inv_pos.mpr hx) hinv
      exact mul_le_mul_of_nonneg_left hlog hpos.le
  calc -Real.log x
      = (∑ y, a y) * (-Real.log x) := by rw [ha.2, one_mul]
    _ = ∑ y, a y * (-Real.log x) := Finset.sum_mul ..
    _ ≤ ∑ y, a y * Real.log (w y / a y) := Finset.sum_le_sum fun y _ => hpt y
    _ = weightedEntropy w a := rfl

private lemma sum_weightedEntropy_le_sub {α : Type*} {w a : α → ℝ} {S : Finset α} {M : ℝ}
    (ha_nonneg : ∀ y ∈ S, 0 ≤ a y) (hw : ∀ y ∈ S, 0 < w y)
    (hM : 0 < M) (hW : ∑ y ∈ S, w y ≤ M) :
    ∑ y ∈ S, a y * Real.log (w y / a y) ≤
      (∑ y ∈ S, a y) * Real.log M - (∑ y ∈ S, a y) * Real.log (∑ y ∈ S, a y) := by
  set p := ∑ y ∈ S, a y
  have hp_nonneg : 0 ≤ p := Finset.sum_nonneg ha_nonneg
  rcases hp_nonneg.eq_or_lt with hp0 | hp_pos
  · have hzero : ∀ y ∈ S, a y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg ha_nonneg).mp hp0.symm
    have hlhs : ∑ y ∈ S, a y * Real.log (w y / a y) = 0 :=
      Finset.sum_eq_zero fun y hy => by rw [hzero y hy, zero_mul]
    rw [hlhs, ← hp0]
    simp
  · have hpt : ∀ y ∈ S,
        a y * Real.log (w y / a y) - a y * (Real.log M - Real.log p) ≤
          (p / M) * w y - a y := fun y hy => by
      rcases (ha_nonneg y hy).eq_or_lt with h0 | hpos
      · rw [← h0]
        simp only [zero_mul, sub_self, sub_zero]
        exact mul_nonneg (div_nonneg hp_pos.le hM.le) (hw y hy).le
      · have harg : 0 < (p * w y) / (M * a y) :=
          div_pos (mul_pos hp_pos (hw y hy)) (mul_pos hM hpos)
        have hlog : Real.log ((p * w y) / (M * a y)) ≤ (p * w y) / (M * a y) - 1 :=
          Real.log_le_sub_one_of_pos harg
        have hlog_eq :
            Real.log ((p * w y) / (M * a y)) =
              Real.log (w y / a y) - (Real.log M - Real.log p) := by
          rw [Real.log_div (mul_pos hp_pos (hw y hy)).ne' (mul_pos hM hpos).ne',
            Real.log_mul hp_pos.ne' (hw y hy).ne',
            Real.log_mul hM.ne' hpos.ne',
            Real.log_div (hw y hy).ne' hpos.ne']
          ring
        have hmul :
            a y * Real.log ((p * w y) / (M * a y)) ≤
              a y * ((p * w y) / (M * a y) - 1) :=
          mul_le_mul_of_nonneg_left hlog hpos.le
        have hrhs : a y * ((p * w y) / (M * a y) - 1) = (p / M) * w y - a y := by
          field_simp
        rw [hlog_eq, mul_sub] at hmul
        linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hbound : (p / M) * (∑ y ∈ S, w y) ≤ p := by
      calc (p / M) * (∑ y ∈ S, w y)
          ≤ (p / M) * M := mul_le_mul_of_nonneg_left hW (div_nonneg hp_pos.le hM.le)
        _ = p := div_mul_cancel₀ p hM.ne'
    linarith

theorem weightedEntropy_le_log_weight {α : Type*} [Fintype α] {w a : α → ℝ} {D : Finset α}
    (ha : IsProbVec a) (hw : ∀ y, 0 < w y) (hsupp : ∀ y, 0 < a y → y ∈ D) :
    0 < ∑ y ∈ D, w y ∧ weightedEntropy w a ≤ Real.log (∑ y ∈ D, w y) := by
  obtain ⟨y₀, hy₀⟩ := isProbVec_exists_pos ha
  have hM : 0 < ∑ y ∈ D, w y :=
    lt_of_lt_of_le (hw y₀) (Finset.single_le_sum (fun y _ => (hw y).le) (hsupp y₀ hy₀))
  refine ⟨hM, ?_⟩
  have hzero_out : ∀ y, y ∉ D → a y = 0 := fun y hy => by
    rcases (ha.1 y).eq_or_lt with h0 | hpos
    · exact h0.symm
    · exact (hy (hsupp y hpos)).elim
  have hsum_a : ∑ y ∈ D, a y = 1 := by
    rw [← ha.2]
    exact Finset.sum_subset (Finset.subset_univ D) fun y _ hy => hzero_out y hy
  have hent_eq : weightedEntropy w a = ∑ y ∈ D, a y * Real.log (w y / a y) := by
    unfold weightedEntropy
    symm
    exact Finset.sum_subset (Finset.subset_univ D) fun y _ hy => by
      rw [hzero_out y hy, zero_mul]
  rw [hent_eq]
  have h := sum_weightedEntropy_le_sub (S := D) (M := ∑ y ∈ D, w y)
    (fun y _ => ha.1 y) (fun y _ => hw y) hM le_rfl
  rw [hsum_a, one_mul, Real.log_one, mul_zero, sub_zero] at h
  exact h

private lemma binary_entropy_le_log_two {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    -(1 - δ) * Real.log (1 - δ) - δ * Real.log δ ≤ Real.log 2 := by
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases h0.eq_or_lt with rfl | hδ0
  · simp [hlog2_nonneg]
  rcases h1.eq_or_lt with rfl | hδ1
  · simp [hlog2_nonneg]
  have h1δ : 0 < 1 - δ := by linarith
  have hA : Real.log (1 / (2 * (1 - δ))) ≤ 1 / (2 * (1 - δ)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hB : Real.log (1 / (2 * δ)) ≤ 1 / (2 * δ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hA_eq : Real.log (1 / (2 * (1 - δ))) = -Real.log 2 - Real.log (1 - δ) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1δ.ne']
    ring
  have hB_eq : Real.log (1 / (2 * δ)) = -Real.log 2 - Real.log δ := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hδ0.ne']
    ring
  have hAmul : (1 - δ) * (-Real.log 2 - Real.log (1 - δ)) ≤ 1 / 2 - (1 - δ) := by
    have := mul_le_mul_of_nonneg_left (hA_eq ▸ hA) h1δ.le
    have hrhs : (1 - δ) * (1 / (2 * (1 - δ)) - 1) = 1 / 2 - (1 - δ) := by
      field_simp
    linarith
  have hBmul : δ * (-Real.log 2 - Real.log δ) ≤ 1 / 2 - δ := by
    have := mul_le_mul_of_nonneg_left (hB_eq ▸ hB) hδ0.le
    have hrhs : δ * (1 / (2 * δ) - 1) = 1 / 2 - δ := by
      field_simp
    linarith
  linarith

theorem weightedEntropy_split_le {α : Type*} [Fintype α] [DecidableEq α]
    {w a : α → ℝ} {D : Finset α} {mD mAll : ℝ}
    (ha : IsProbVec a) (hw : ∀ y, 0 < w y)
    (hmD : 0 < mD) (hmAll : 0 < mAll)
    (hWD : ∑ y ∈ D, w y ≤ mD) (hWAll : ∑ y : α, w y ≤ mAll) :
    weightedEntropy w a ≤
      Real.log 2 + (1 - ∑ y ∈ Dᶜ, a y) * Real.log mD + (∑ y ∈ Dᶜ, a y) * Real.log mAll := by
  set δ := ∑ y ∈ Dᶜ, a y
  have hsplit_a : (∑ y ∈ D, a y) + δ = 1 := by
    rw [Finset.sum_add_sum_compl D a, ha.2]
  have hD_a : ∑ y ∈ D, a y = 1 - δ := by linarith
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg fun y _ => ha.1 y
  have hδ1 : δ ≤ 1 := by
    have : 0 ≤ ∑ y ∈ D, a y := Finset.sum_nonneg fun y _ => ha.1 y
    linarith
  have hW_compl : ∑ y ∈ Dᶜ, w y ≤ mAll :=
    (Finset.sum_le_univ_sum_of_nonneg fun y => (hw y).le).trans hWAll
  have h1 := sum_weightedEntropy_le_sub (S := D) (M := mD)
    (fun y _ => ha.1 y) (fun y _ => hw y) hmD hWD
  have h2 := sum_weightedEntropy_le_sub (S := Dᶜ) (M := mAll)
    (fun y _ => ha.1 y) (fun y _ => hw y) hmAll hW_compl
  have hbin := binary_entropy_le_log_two hδ0 hδ1
  have hsplit_ent :
      weightedEntropy w a =
        (∑ y ∈ D, a y * Real.log (w y / a y)) + ∑ y ∈ Dᶜ, a y * Real.log (w y / a y) := by
    unfold weightedEntropy
    exact (Finset.sum_add_sum_compl D (fun y => a y * Real.log (w y / a y))).symm
  rw [hD_a] at h1
  linarith

theorem isProbVec_mixture {α β : Type*} [Fintype α] [Fintype β]
    {q : β → ℝ} {p : β → α → ℝ} {m : α → ℝ}
    (hq : IsProbVec q) (hp : ∀ z, IsProbVec (p z)) (hm : ∀ y, m y = ∑ z, q z * p z y) :
    IsProbVec m := by
  refine ⟨fun y => ?_, ?_⟩
  · rw [hm y]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hq.1 z) ((hp z).1 y)
  · calc ∑ y, m y
        = ∑ y, ∑ z, q z * p z y := Finset.sum_congr rfl fun y _ => hm y
      _ = ∑ z, ∑ y, q z * p z y := Finset.sum_comm
      _ = ∑ z, q z * ∑ y, p z y := Finset.sum_congr rfl fun z _ => (Finset.mul_sum ..).symm
      _ = ∑ z, q z := Finset.sum_congr rfl fun z _ => by rw [(hp z).2, mul_one]
      _ = 1 := hq.2

theorem mixture_pos_of_pos {α β : Type*} [Fintype α] [Fintype β]
    {q : β → ℝ} {p : β → α → ℝ} {m : α → ℝ}
    (hq : IsProbVec q) (hp : ∀ z, IsProbVec (p z)) (hm : ∀ y, m y = ∑ z, q z * p z y)
    {z : β} {y : α} (hqz : 0 < q z) (hpzy : 0 < p z y) :
    0 < m y := by
  rw [hm y]
  exact lt_of_lt_of_le (mul_pos hqz hpzy)
    (Finset.single_le_sum (fun z' _ => mul_nonneg (hq.1 z') ((hp z').1 y)) (Finset.mem_univ z))

theorem weightedEntropy_mixture_sub {α β : Type*} [Fintype α] [Fintype β]
    {w : α → ℝ} {q : β → ℝ} {p : β → α → ℝ} {m : α → ℝ}
    (hq : IsProbVec q) (hp : ∀ z, IsProbVec (p z)) (hw : ∀ y, 0 < w y)
    (hm : ∀ y, m y = ∑ z, q z * p z y) :
    (∑ z, q z * klDiv (p z) m) = weightedEntropy w m - ∑ z, q z * weightedEntropy w (p z) := by
  have hpt : ∀ z y,
      q z * (p z y * Real.log (p z y / m y)) + q z * (p z y * Real.log (w y / p z y)) =
        q z * p z y * Real.log (w y / m y) := fun z y => by
    rcases (hq.1 z).eq_or_lt with hq0 | hqpos
    · rw [← hq0]; simp
    rcases ((hp z).1 y).eq_or_lt with hp0 | hppos
    · rw [← hp0]; simp
    have hmpos : 0 < m y := mixture_pos_of_pos hq hp hm hqpos hppos
    have hlog : Real.log (p z y / m y) + Real.log (w y / p z y) = Real.log (w y / m y) := by
      rw [← Real.log_mul (div_pos hppos hmpos).ne' (div_pos (hw y) hppos).ne']
      congr 1
      field_simp
    calc q z * (p z y * Real.log (p z y / m y)) + q z * (p z y * Real.log (w y / p z y))
        = q z * p z y * (Real.log (p z y / m y) + Real.log (w y / p z y)) := by ring
      _ = q z * p z y * Real.log (w y / m y) := by rw [hlog]
  have hadd :
      (∑ z, q z * klDiv (p z) m) + (∑ z, q z * weightedEntropy w (p z)) =
        weightedEntropy w m := by
    calc (∑ z, q z * klDiv (p z) m) + (∑ z, q z * weightedEntropy w (p z))
        = ∑ z, (q z * klDiv (p z) m + q z * weightedEntropy w (p z)) :=
            Finset.sum_add_distrib.symm
      _ = ∑ z, ∑ y,
            (q z * (p z y * Real.log (p z y / m y)) +
              q z * (p z y * Real.log (w y / p z y))) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            unfold klDiv weightedEntropy
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ z, ∑ y, q z * p z y * Real.log (w y / m y) :=
            Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => hpt z y
      _ = ∑ y, ∑ z, q z * p z y * Real.log (w y / m y) := Finset.sum_comm
      _ = ∑ y, (∑ z, q z * p z y) * Real.log (w y / m y) :=
            Finset.sum_congr rfl fun y _ => (Finset.sum_mul ..).symm
      _ = weightedEntropy w m := by
            unfold weightedEntropy
            exact Finset.sum_congr rfl fun y _ => by rw [← hm y]
  linarith

/-! ### Part 2: Finite-Support Shared Rejection Sampling (Zero MeasureTheory) -/

/-- One-step rejection update: every index `i` that accepts `(y, k)` adopts `y`, and all others
keep their recursive value `g i`. -/
private def stepUpdate {I J : Type*} {K : ℕ}
    (acc : I → J → Fin K → Bool) (y : J) (k : Fin K) (g : I → J) : I → J :=
  fun i => if acc i y k then y else g i

/-- Exact `T`-step finite-horizon shared rejection law on `I → J`. -/
private noncomputable def rejLaw {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {K : ℕ}
    (p : I → J → ℝ) (Δ : Fin K → ℝ) (acc : I → J → Fin K → Bool) : ℕ → (I → J) → ℝ
  | 0, f => ∏ i, p i (f i)
  | T + 1, f =>
      ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
        ∑ g : I → J, if stepUpdate acc y k g = f then rejLaw p Δ acc T g else 0

private lemma sum_rejLaw_succ_mul {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {K : ℕ}
    (p : I → J → ℝ) (Δ : Fin K → ℝ) (acc : I → J → Fin K → Bool)
    (T : ℕ) (φ : (I → J) → ℝ) :
    ∑ f : I → J, rejLaw p Δ acc (T + 1) f * φ f =
      ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
        ∑ g : I → J, rejLaw p Δ acc T g * φ (stepUpdate acc y k g) := by
  calc ∑ f : I → J, rejLaw p Δ acc (T + 1) f * φ f
      = ∑ f : I → J, ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J,
            (if stepUpdate acc y k g = f then rejLaw p Δ acc T g * φ f else 0) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          simp only [rejLaw, Finset.sum_mul, mul_assoc]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs <;> ring
    _ = ∑ y : J, ∑ f : I → J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J,
            (if stepUpdate acc y k g = f then rejLaw p Δ acc T g * φ f else 0) :=
          Finset.sum_comm
    _ = ∑ y : J, ∑ k : Fin K, ∑ f : I → J, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J,
            (if stepUpdate acc y k g = f then rejLaw p Δ acc T g * φ f else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ f : I → J, ∑ g : I → J,
            (if stepUpdate acc y k g = f then rejLaw p Δ acc T g * φ f else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    _ = ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J, ∑ f : I → J,
            (if stepUpdate acc y k g = f then rejLaw p Δ acc T g * φ f else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]
    _ = ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J, rejLaw p Δ acc T g * φ (stepUpdate acc y k g) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          simp

private lemma rejLaw_isProbVec {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] {K : ℕ}
    {p : I → J → ℝ} (hp : ∀ i, IsProbVec (p i))
    {Δ : Fin K → ℝ} (hΔ_nonneg : ∀ k, 0 ≤ Δ k) (hΔ_sum : ∑ k : Fin K, Δ k = 1)
    (acc : I → J → Fin K → Bool) (T : ℕ) :
    IsProbVec (rejLaw p Δ acc T) := by
  have hm : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  induction T with
  | zero =>
    refine ⟨fun f => Finset.prod_nonneg fun i _ => (hp i).1 (f i), ?_⟩
    change ∑ f : I → J, ∏ i : I, p i (f i) = 1
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (hp i).2
  | succ T ih =>
    refine ⟨fun f => ?_, ?_⟩
    · refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (div_nonneg (hΔ_nonneg k) hm.le)
          (Finset.sum_nonneg fun g _ => ?_)
      split_ifs
      · exact ih.1 g
      · exact le_rfl
    · have h := sum_rejLaw_succ_mul p Δ acc T (fun _ => (1 : ℝ))
      simp only [mul_one] at h
      rw [h]
      simp only [ih.2, mul_one]
      have hinner : ∑ k : Fin K, Δ k / (Fintype.card J : ℝ) = 1 / (Fintype.card J : ℝ) := by
        rw [← Finset.sum_div, hΔ_sum]
      simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

private lemma rejLaw_marginal {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] {K : ℕ}
    {p : I → J → ℝ} (hp : ∀ i, IsProbVec (p i))
    {Δ : Fin K → ℝ} (hΔ_nonneg : ∀ k, 0 ≤ Δ k) (hΔ_sum : ∑ k : Fin K, Δ k = 1)
    {acc : I → J → Fin K → Bool}
    (hacc : ∀ i y, (∑ k : Fin K, if acc i y k then Δ k else 0) = p i y)
    (T : ℕ) (i : I) (z : J) :
    (∑ f : I → J, if f i = z then rejLaw p Δ acc T f else 0) = p i z := by
  have hm : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  induction T with
  | zero =>
    have hrewrite :
        ∀ f : I → J,
          (if f i = z then rejLaw p Δ acc 0 f else 0) =
            ∏ j : I, (if j = i then (if f j = z then p j (f j) else 0) else p j (f j)) := by
      intro f
      by_cases hfz : f i = z
      · rw [ite_eq_left hfz]
        change ∏ j, p j (f j) = _
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [hfz]
        · simp [hji]
      · rw [ite_eq_right hfz]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hfz])
    calc ∑ f : I → J, (if f i = z then rejLaw p Δ acc 0 f else 0)
        = ∑ f : I → J,
            ∏ j : I, (if j = i then (if f j = z then p j (f j) else 0) else p j (f j)) :=
            Finset.sum_congr rfl fun f _ => hrewrite f
      _ = ∏ j : I, ∑ y : J,
            (if j = i then (if y = z then p j y else 0) else p j y) :=
            (Fintype.prod_sum (fun j y =>
              if j = i then (if y = z then p j y else 0) else p j y)).symm
      _ = ∏ j : I, (if j = i then p i z else 1) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji, (hp j).2]
      _ = p i z := by simp
  | succ T ih =>
    have hprob := rejLaw_isProbVec hp hΔ_nonneg hΔ_sum acc T
    have hstep := sum_rejLaw_succ_mul p Δ acc T (fun f => if f i = z then (1 : ℝ) else 0)
    have hlhs :
        (∑ f : I → J, if f i = z then rejLaw p Δ acc (T + 1) f else 0) =
          ∑ f : I → J, rejLaw p Δ acc (T + 1) f * (if f i = z then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
    rw [hlhs, hstep]
    have hinner : ∀ (y : J) (k : Fin K),
        (∑ g : I → J,
          rejLaw p Δ acc T g * (if stepUpdate acc y k g i = z then (1 : ℝ) else 0)) =
        (if acc i y k then (if y = z then (1 : ℝ) else 0) else p i z) := fun y k => by
      unfold stepUpdate
      cases hacc_val : acc i y k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        calc ∑ g : I → J, rejLaw p Δ acc T g * (if g i = z then (1 : ℝ) else 0)
            = ∑ g : I → J, if g i = z then rejLaw p Δ acc T g else 0 :=
                Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
          _ = p i z := ih
      · simp only [↓reduceIte]
        rw [← Finset.sum_mul, hprob.2, one_mul]
    have hsum_eq :
        (∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          ∑ g : I → J,
            rejLaw p Δ acc T g * (if stepUpdate acc y k g i = z then (1 : ℝ) else 0)) =
        (∑ y : J, ∑ k : Fin K,
          ((if acc i y k then (if y = z then Δ k / (Fintype.card J : ℝ) else 0) else 0) +
            (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z))) := by
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hinner y k]
      cases acc i y k <;> split_ifs <;> ring
    rw [hsum_eq]
    have hsplit :
        (∑ y : J, ∑ k : Fin K,
          ((if acc i y k then (if y = z then Δ k / (Fintype.card J : ℝ) else 0) else 0) +
            (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z))) =
        (∑ y : J, ∑ k : Fin K,
          (if acc i y k then (if y = z then Δ k / (Fintype.card J : ℝ) else 0) else 0)) +
        (∑ y : J, ∑ k : Fin K,
          (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_add_distrib
    rw [hsplit]
    have hpart1 :
        (∑ y : J, ∑ k : Fin K,
          (if acc i y k then (if y = z then Δ k / (Fintype.card J : ℝ) else 0) else 0)) =
          p i z / (Fintype.card J : ℝ) := by
      have hswap : ∀ y : J,
          (∑ k : Fin K,
            (if acc i y k then (if y = z then Δ k / (Fintype.card J : ℝ) else 0) else 0)) =
          (if y = z then (∑ k : Fin K, if acc i y k then Δ k else 0) / (Fintype.card J : ℝ)
            else 0) := fun y => by
        by_cases hyz : y = z
        · subst hyz
          simp only [↓reduceIte, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
        · simp [hyz]
      simp only [hswap, hacc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpart2 :
        (∑ y : J, ∑ k : Fin K,
          (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z)) =
          ((Fintype.card J : ℝ) - 1) / (Fintype.card J : ℝ) * p i z := by
      have hcomp : ∀ y : J,
          (∑ k : Fin K, if acc i y k then (0 : ℝ) else Δ k) = 1 - p i y := fun y => by
        have htot :
            (∑ k : Fin K, if acc i y k then Δ k else 0) +
              (∑ k : Fin K, if acc i y k then 0 else Δ k) = ∑ k : Fin K, Δ k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
        rw [hacc i y, hΔ_sum] at htot
        linarith
      have hrow : ∀ y : J,
          (∑ k : Fin K, (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z)) =
            (1 - p i y) / (Fintype.card J : ℝ) * p i z := fun y => by
        have hfact : ∀ k : Fin K,
            (if acc i y k then (0 : ℝ) else Δ k / (Fintype.card J : ℝ) * p i z) =
              (if acc i y k then (0 : ℝ) else Δ k) * (p i z / (Fintype.card J : ℝ)) := fun k => by
          split_ifs <;> ring
        calc ∑ k : Fin K, (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z)
            = ∑ k : Fin K, (if acc i y k then (0 : ℝ) else Δ k) *
                (p i z / (Fintype.card J : ℝ)) := Finset.sum_congr rfl fun k _ => hfact k
          _ = (∑ k : Fin K, if acc i y k then (0 : ℝ) else Δ k) *
                (p i z / (Fintype.card J : ℝ)) := (Finset.sum_mul ..).symm
          _ = (1 - p i y) / (Fintype.card J : ℝ) * p i z := by rw [hcomp y]; ring
      calc ∑ y : J, ∑ k : Fin K, (if acc i y k then 0 else Δ k / (Fintype.card J : ℝ) * p i z)
          = ∑ y : J, (1 - p i y) / (Fintype.card J : ℝ) * p i z :=
              Finset.sum_congr rfl fun y _ => hrow y
        _ = (∑ y : J, (1 - p i y)) / (Fintype.card J : ℝ) * p i z := by
              rw [← Finset.sum_mul, Finset.sum_div]
        _ = ((Fintype.card J : ℝ) - 1) / (Fintype.card J : ℝ) * p i z := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_one, (hp i).2]
    rw [hpart1, hpart2]
    field_simp
    ring

private lemma rejLaw_disagree_step {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] {K : ℕ}
    {p : I → J → ℝ} (hp : ∀ i, IsProbVec (p i))
    {Δ : Fin K → ℝ} (hΔ_nonneg : ∀ k, 0 ≤ Δ k) (hΔ_sum : ∑ k : Fin K, Δ k = 1)
    {acc : I → J → Fin K → Bool}
    (hboth : ∀ i i' y, (∑ k : Fin K, if acc i y k && acc i' y k then Δ k else 0) =
      min (p i y) (p i' y))
    (heither : ∀ i i' y, (∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0) =
      max (p i y) (p i' y))
    (T : ℕ) (i i' : I) :
    (∑ f : I → J, if f i ≠ f i' then rejLaw p Δ acc (T + 1) f else 0) ≤
      2 * tvDist (p i) (p i') / (Fintype.card J : ℝ) +
        (1 - (1 + tvDist (p i) (p i')) / (Fintype.card J : ℝ)) *
          (∑ g : I → J, if g i ≠ g i' then rejLaw p Δ acc T g else 0) := by
  have hm : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hprob := rejLaw_isProbVec hp hΔ_nonneg hΔ_sum acc T
  set D := ∑ g : I → J, if g i ≠ g i' then rejLaw p Δ acc T g else 0
  have hstep := sum_rejLaw_succ_mul p Δ acc T (fun f => if f i ≠ f i' then (1 : ℝ) else 0)
  have hlhs :
      (∑ f : I → J, if f i ≠ f i' then rejLaw p Δ acc (T + 1) f else 0) =
        ∑ f : I → J, rejLaw p Δ acc (T + 1) f * (if f i ≠ f i' then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
  rw [hlhs, hstep]
  have hinner : ∀ (y : J) (k : Fin K),
      (∑ g : I → J,
        rejLaw p Δ acc T g * (if stepUpdate acc y k g i ≠ stepUpdate acc y k g i' then (1 : ℝ)
          else 0)) ≤
      (if acc i y k && acc i' y k then (0 : ℝ)
        else if acc i y k || acc i' y k then 1 else D) := fun y k => by
    unfold stepUpdate
    cases ha1 : acc i y k <;> cases ha2 : acc i' y k
    · simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have : (∑ g : I → J, rejLaw p Δ acc T g * (if g i ≠ g i' then (1 : ℝ) else 0)) = D :=
        Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
      exact le_of_eq this
    · simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      calc ∑ g : I → J, rejLaw p Δ acc T g * (if g i ≠ y then (1 : ℝ) else 0)
          ≤ ∑ g : I → J, rejLaw p Δ acc T g * 1 := by
              refine Finset.sum_le_sum fun g _ =>
                mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hprob.1 g)
        _ = 1 := by simp [hprob.2]
    · simp only [Bool.and_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
      calc ∑ g : I → J, rejLaw p Δ acc T g * (if y ≠ g i' then (1 : ℝ) else 0)
          ≤ ∑ g : I → J, rejLaw p Δ acc T g * 1 := by
              refine Finset.sum_le_sum fun g _ =>
                mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hprob.1 g)
        _ = 1 := by simp [hprob.2]
    · simp
  have hle :
      (∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
        ∑ g : I → J,
          rejLaw p Δ acc T g * (if stepUpdate acc y k g i ≠ stepUpdate acc y k g i' then (1 : ℝ)
            else 0)) ≤
      ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
        (if acc i y k && acc i' y k then (0 : ℝ)
          else if acc i y k || acc i' y k then 1 else D) :=
    Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hinner y k) (div_nonneg (hΔ_nonneg k) hm.le)
  have hrhs_eq :
      (∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
        (if acc i y k && acc i' y k then (0 : ℝ)
          else if acc i y k || acc i' y k then 1 else D)) =
      2 * tvDist (p i) (p i') / (Fintype.card J : ℝ) +
        (1 - (1 + tvDist (p i) (p i')) / (Fintype.card J : ℝ)) * D := by
    have hrow : ∀ y : J,
        (∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
          (if acc i y k && acc i' y k then (0 : ℝ)
            else if acc i y k || acc i' y k then 1 else D)) =
        (max (p i y) (p i' y) - min (p i y) (p i' y)) / (Fintype.card J : ℝ) +
          ((1 - max (p i y) (p i' y)) / (Fintype.card J : ℝ)) * D := fun y => by
      have hpt : ∀ k : Fin K,
          (Δ k / (Fintype.card J : ℝ)) *
            (if acc i y k && acc i' y k then (0 : ℝ)
              else if acc i y k || acc i' y k then 1 else D) =
          ((if acc i y k || acc i' y k then Δ k else 0) -
            (if acc i y k && acc i' y k then Δ k else 0)) / (Fintype.card J : ℝ) +
          ((Δ k - (if acc i y k || acc i' y k then Δ k else 0)) / (Fintype.card J : ℝ)) * D :=
        fun k => by
          cases acc i y k <;> cases acc i' y k <;> simp
      calc ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
              (if acc i y k && acc i' y k then (0 : ℝ)
                else if acc i y k || acc i' y k then 1 else D)
          = (∑ k : Fin K, ((if acc i y k || acc i' y k then Δ k else 0) -
              (if acc i y k && acc i' y k then Δ k else 0)) / (Fintype.card J : ℝ)) +
            (∑ k : Fin K, ((Δ k - (if acc i y k || acc i' y k then Δ k else 0)) /
              (Fintype.card J : ℝ)) * D) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ => hpt k
        _ = ((∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0) -
              (∑ k : Fin K, if acc i y k && acc i' y k then Δ k else 0)) / (Fintype.card J : ℝ) +
            (((∑ k : Fin K, Δ k) -
              (∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0)) /
                (Fintype.card J : ℝ)) * D := by
              rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div,
                Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        _ = (max (p i y) (p i' y) - min (p i y) (p i' y)) / (Fintype.card J : ℝ) +
            ((1 - max (p i y) (p i' y)) / (Fintype.card J : ℝ)) * D := by
              rw [heither i i' y, hboth i i' y, hΔ_sum]
    calc ∑ y : J, ∑ k : Fin K, (Δ k / (Fintype.card J : ℝ)) *
            (if acc i y k && acc i' y k then (0 : ℝ)
              else if acc i y k || acc i' y k then 1 else D)
        = (∑ y : J, (max (p i y) (p i' y) - min (p i y) (p i' y)) / (Fintype.card J : ℝ)) +
          (∑ y : J, ((1 - max (p i y) (p i' y)) / (Fintype.card J : ℝ)) * D) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => hrow y
      _ = ((∑ y : J, max (p i y) (p i' y)) - (∑ y : J, min (p i y) (p i' y))) /
            (Fintype.card J : ℝ) +
          (((∑ _y : J, (1 : ℝ)) - (∑ y : J, max (p i y) (p i' y))) / (Fintype.card J : ℝ)) * D := by
            rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div,
              Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ = 2 * tvDist (p i) (p i') / (Fintype.card J : ℝ) +
          (1 - (1 + tvDist (p i) (p i')) / (Fintype.card J : ℝ)) * D := by
            rw [sum_max_eq_one_add_tvDist (hp i) (hp i'),
              sum_min_eq_one_sub_tvDist (hp i) (hp i'),
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            field_simp
            ring
  exact hle.trans_eq hrhs_eq

private lemma rejLaw_disagree_le {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] {K : ℕ}
    {p : I → J → ℝ} (hp : ∀ i, IsProbVec (p i))
    {Δ : Fin K → ℝ} (hΔ_nonneg : ∀ k, 0 ≤ Δ k) (hΔ_sum : ∑ k : Fin K, Δ k = 1)
    {acc : I → J → Fin K → Bool}
    (hboth : ∀ i i' y, (∑ k : Fin K, if acc i y k && acc i' y k then Δ k else 0) =
      min (p i y) (p i' y))
    (heither : ∀ i i' y, (∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0) =
      max (p i y) (p i' y))
    (T : ℕ) (i i' : I) :
    (∑ f : I → J, if f i ≠ f i' then rejLaw p Δ acc T f else 0) ≤
      2 * tvDist (p i) (p i') / (1 + tvDist (p i) (p i')) +
        (1 - 1 / (Fintype.card J : ℝ)) ^ T := by
  set m : ℝ := (Fintype.card J : ℝ)
  set d : ℝ := tvDist (p i) (p i')
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr Fintype.card_pos
  have hm0 : 0 < m := by linarith
  have hd0 : 0 ≤ d := tvDist_nonneg (p i) (p i')
  have hd1 : d ≤ 1 := tvDist_le_one (hp i) (hp i')
  have h1d : 0 < 1 + d := by linarith
  have hr_nonneg : 0 ≤ 1 - (1 + d) / m := by
    have hsum_nonneg :
        0 ≤ ∑ y : J, ∑ k : Fin K, (if acc i y k || acc i' y k then (0 : ℝ) else Δ k) :=
      Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun k _ => by
        split_ifs
        · exact le_rfl
        · exact hΔ_nonneg k
    have hsum_eq :
        (∑ y : J, ∑ k : Fin K, (if acc i y k || acc i' y k then (0 : ℝ) else Δ k)) =
          m - (1 + d) := by
      have hrow : ∀ y : J,
          (∑ k : Fin K, (if acc i y k || acc i' y k then (0 : ℝ) else Δ k)) =
            1 - max (p i y) (p i' y) := fun y => by
        have htot :
            (∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0) +
              (∑ k : Fin K, if acc i y k || acc i' y k then 0 else Δ k) = ∑ k : Fin K, Δ k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
        rw [heither i i' y, hΔ_sum] at htot
        linarith
      calc ∑ y : J, ∑ k : Fin K, (if acc i y k || acc i' y k then (0 : ℝ) else Δ k)
          = ∑ y : J, (1 - max (p i y) (p i' y)) := Finset.sum_congr rfl fun y _ => hrow y
        _ = m - (1 + d) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              sum_max_eq_one_add_tvDist (hp i) (hp i')]
    rw [hsum_eq] at hsum_nonneg
    rw [sub_nonneg, div_le_one hm0]
    linarith
  have hr_le : 1 - (1 + d) / m ≤ 1 - 1 / m := by
    have : 1 / m ≤ (1 + d) / m := div_le_div_of_nonneg_right (by linarith) hm0.le
    linarith
  have hbase_nonneg : 0 ≤ 1 - 1 / m := by
    rw [sub_nonneg, div_le_one hm0]
    exact hm1
  induction T with
  | zero =>
    have hprob0 := rejLaw_isProbVec hp hΔ_nonneg hΔ_sum acc 0
    have hle1 : (∑ f : I → J, if f i ≠ f i' then rejLaw p Δ acc 0 f else 0) ≤ 1 := by
      calc ∑ f : I → J, (if f i ≠ f i' then rejLaw p Δ acc 0 f else 0)
          ≤ ∑ f : I → J, rejLaw p Δ acc 0 f := by
              refine Finset.sum_le_sum fun f _ => ?_
              split_ifs
              · exact le_rfl
              · exact hprob0.1 f
        _ = 1 := hprob0.2
    have hfrac : 0 ≤ 2 * d / (1 + d) := by positivity
    rw [pow_zero]
    linarith
  | succ T ih =>
    have hstep := rejLaw_disagree_step hp hΔ_nonneg hΔ_sum hboth heither T i i'
    have hfix :
        2 * d / m + (1 - (1 + d) / m) * (2 * d / (1 + d)) = 2 * d / (1 + d) := by
      field_simp
      ring
    calc (∑ f : I → J, if f i ≠ f i' then rejLaw p Δ acc (T + 1) f else 0)
        ≤ 2 * d / m + (1 - (1 + d) / m) *
            (∑ g : I → J, if g i ≠ g i' then rejLaw p Δ acc T g else 0) := hstep
      _ ≤ 2 * d / m + (1 - (1 + d) / m) * (2 * d / (1 + d) + (1 - 1 / m) ^ T) := by
            linarith [mul_le_mul_of_nonneg_left ih hr_nonneg]
      _ = (2 * d / m + (1 - (1 + d) / m) * (2 * d / (1 + d))) +
            (1 - (1 + d) / m) * (1 - 1 / m) ^ T := by ring
      _ = 2 * d / (1 + d) + (1 - (1 + d) / m) * (1 - 1 / m) ^ T := by rw [hfix]
      _ ≤ 2 * d / (1 + d) + (1 - 1 / m) * (1 - 1 / m) ^ T := by
            linarith [mul_le_mul_of_nonneg_right hr_le (pow_nonneg hbase_nonneg T)]
      _ = 2 * d / (1 + d) + (1 - 1 / m) ^ (T + 1) := by rw [pow_succ']

private lemma sum_fin_telescope {K : ℕ} (f : Fin (K + 1) → ℝ) :
    ∀ (n : ℕ) (hn : n ≤ K),
      (∑ k : Fin K, if k.val < n then f k.succ - f k.castSucc else 0) =
        f ⟨n, Nat.lt_succ_of_le hn⟩ - f 0
  | 0, _ => by simp
  | n + 1, hn => by
    have hsplit : ∀ k : Fin K,
        (if k.val < n + 1 then f k.succ - f k.castSucc else 0) =
          (if k.val < n then f k.succ - f k.castSucc else 0) +
            (if k = ⟨n, Nat.lt_of_succ_le hn⟩ then f k.succ - f k.castSucc else 0) := fun k => by
      by_cases hlt : k.val < n
      · have hne : k ≠ ⟨n, Nat.lt_of_succ_le hn⟩ := fun h => by
          have := congrArg Fin.val h
          simp only at this
          omega
        rw [ite_eq_left (by omega), ite_eq_left hlt, ite_eq_right hne, add_zero]
      · by_cases heq : k = ⟨n, Nat.lt_of_succ_le hn⟩
        · subst heq
          simp
        · have hne : k.val ≠ n := fun h => heq (Fin.ext h)
          rw [ite_eq_right (by omega), ite_eq_right hlt, ite_eq_right heq, add_zero]
    calc ∑ k : Fin K, (if k.val < n + 1 then f k.succ - f k.castSucc else 0)
        = (∑ k : Fin K, if k.val < n then f k.succ - f k.castSucc else 0) +
          (∑ k : Fin K, if k = ⟨n, Nat.lt_of_succ_le hn⟩ then f k.succ - f k.castSucc else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => hsplit k
      _ = (f ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ - f 0) +
          (f ⟨n + 1, Nat.lt_succ_of_le hn⟩ - f ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩) := by
            rw [sum_fin_telescope f n (Nat.le_of_succ_le hn), Finset.sum_ite_eq']
            simp [Fin.succ, Fin.castSucc]
      _ = f ⟨n + 1, Nat.lt_succ_of_le hn⟩ - f 0 := by ring

/-- **Finite-support shared rejection sampling** (cf. Kleinberg–Tardos, Angel–Spinka, and Lemma 5.1
of the AEKS argument): given any finite family of probability distributions `(p i)_{i ∈ I}` on a
finite nonempty set `J` and any `ε > 0`, there exists a joint probability law `ν` on `I → J` with
exact marginals `p i` and pairwise disagreement probability at most `2 * tvDist (p i) (p i') + ε`. -/
theorem exists_shared_rejection_law
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    (p : I → J → ℝ) (hp : ∀ i, IsProbVec (p i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ ν : (I → J) → ℝ, IsProbVec ν ∧
      (∀ i y, (∑ f : I → J, if f i = y then ν f else 0) = p i y) ∧
      (∀ i i', (∑ f : I → J, if f i ≠ f i' then ν f else 0) ≤ 2 * tvDist (p i) (p i') + ε) := by
  classical
  -- Step A: Build the sorted partition of `[0, 1]` containing `0`, `1`, and all values `p i y`.
  let S : Finset ℝ := insert 0 (insert 1 (Finset.univ.image fun z : I × J => p z.1 z.2))
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have h1S : (1 : ℝ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hpS : ∀ i y, p i y ∈ S := fun i y =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(i, y), Finset.mem_univ _, rfl⟩))
  have hS_bounds : ∀ x ∈ S, (0 : ℝ) ≤ x ∧ x ≤ 1 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨⟨i, y⟩, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(hp i).1 y, isProbVec_le_one (hp i) y⟩
  have hcard_ge2 : 2 ≤ S.card := by
    have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0S
      · exact h1S
    have h2 : ({(0 : ℝ), 1} : Finset ℝ).card = 2 := by norm_num
    linarith [Finset.card_le_card hsub]
  let K : ℕ := S.card - 1
  have hK1 : S.card = K + 1 := by omega
  let e : Fin (K + 1) ↪o ℝ := S.orderEmbOfFin hK1
  have he_mem : ∀ r : Fin (K + 1), e r ∈ S := fun r => Finset.orderEmbOfFin_mem S hK1 r
  have he_surj : ∀ x ∈ S, ∃ r : Fin (K + 1), e r = x := fun x hx => by
    have hrange : Set.range e = (S : Set ℝ) := Finset.range_orderEmbOfFin S hK1
    have : x ∈ Set.range e := hrange.symm ▸ hx
    exact this
  have he0 : e 0 = 0 := by
    obtain ⟨r0, hr0⟩ := he_surj 0 h0S
    have hle1 : e 0 ≤ e r0 := e.monotone (Fin.zero_le r0)
    have hle2 : 0 ≤ e 0 := (hS_bounds _ (he_mem 0)).1
    linarith
  let Δ : Fin K → ℝ := fun k => e k.succ - e k.castSucc
  have hΔ_nonneg : ∀ k : Fin K, 0 ≤ Δ k := fun k =>
    sub_nonneg.mpr (e.monotone (Fin.castSucc_le_succ k))
  have hΔ_hit_mem : ∀ x ∈ S, (∑ k : Fin K, if e k.succ ≤ x then Δ k else 0) = x := by
    intro x hx
    obtain ⟨r, rfl⟩ := he_surj x hx
    have hiff : ∀ k : Fin K, (e k.succ ≤ e r) ↔ k.val < r.val := fun k => by
      rw [e.le_iff_le]
      simp [Fin.le_def, Fin.succ]
    calc ∑ k : Fin K, (if e k.succ ≤ e r then Δ k else 0)
        = ∑ k : Fin K, (if k.val < r.val then e k.succ - e k.castSucc else 0) :=
            Finset.sum_congr rfl fun k _ => by simp only [hiff k, Δ]
      _ = e ⟨r.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ r.isLt)⟩ - e 0 :=
            sum_fin_telescope (fun j => e j) r.val (Nat.le_of_lt_succ r.isLt)
      _ = e r := by rw [he0, sub_zero]
  have hΔ_sum : ∑ k : Fin K, Δ k = 1 := by
    have h1 := hΔ_hit_mem 1 h1S
    have hall : ∀ k : Fin K, e k.succ ≤ 1 := fun k => (hS_bounds _ (he_mem k.succ)).2
    simpa only [hall, ↓reduceIte] using h1
  let acc : I → J → Fin K → Bool := fun i y k => decide (e k.succ ≤ p i y)
  have hacc_marg : ∀ i y, (∑ k : Fin K, if acc i y k then Δ k else 0) = p i y := fun i y => by
    simpa [acc] using hΔ_hit_mem (p i y) (hpS i y)
  have hacc_both : ∀ i i' y,
      (∑ k : Fin K, if acc i y k && acc i' y k then Δ k else 0) = min (p i y) (p i' y) := by
    intro i i' y
    have hmem : min (p i y) (p i' y) ∈ S := by
      rcases min_choice (p i y) (p i' y) with h | h <;> rw [h]
      · exact hpS i y
      · exact hpS i' y
    have hiff : ∀ k : Fin K,
        ((acc i y k && acc i' y k) = true) ↔ e k.succ ≤ min (p i y) (p i' y) := fun k => by
      simp [acc]
    calc ∑ k : Fin K, (if acc i y k && acc i' y k then Δ k else 0)
        = ∑ k : Fin K, (if e k.succ ≤ min (p i y) (p i' y) then Δ k else 0) :=
            Finset.sum_congr rfl fun k _ => by simp only [hiff k]
      _ = min (p i y) (p i' y) := hΔ_hit_mem _ hmem
  have hacc_either : ∀ i i' y,
      (∑ k : Fin K, if acc i y k || acc i' y k then Δ k else 0) = max (p i y) (p i' y) := by
    intro i i' y
    have hmem : max (p i y) (p i' y) ∈ S := by
      rcases max_choice (p i y) (p i' y) with h | h <;> rw [h]
      · exact hpS i y
      · exact hpS i' y
    have hiff : ∀ k : Fin K,
        ((acc i y k || acc i' y k) = true) ↔ e k.succ ≤ max (p i y) (p i' y) := fun k => by
      simp [acc]
    calc ∑ k : Fin K, (if acc i y k || acc i' y k then Δ k else 0)
        = ∑ k : Fin K, (if e k.succ ≤ max (p i y) (p i' y) then Δ k else 0) :=
            Finset.sum_congr rfl fun k _ => by simp only [hiff k]
      _ = max (p i y) (p i' y) := hΔ_hit_mem _ hmem
  -- Step D: Choose horizon `T` so `(1 - 1 / |J|)^T < ε`.
  have hm0 : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt1 : 1 - 1 / (Fintype.card J : ℝ) < 1 := by
    have : 0 < 1 / (Fintype.card J : ℝ) := div_pos zero_lt_one hm0
    linarith
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one hε hlt1
  refine ⟨rejLaw p Δ acc T, rejLaw_isProbVec hp hΔ_nonneg hΔ_sum acc T,
    fun i y => rejLaw_marginal hp hΔ_nonneg hΔ_sum hacc_marg T i y, fun i i' => ?_⟩
  have hdis := rejLaw_disagree_le hp hΔ_nonneg hΔ_sum hacc_both hacc_either T i i'
  have hd0 : 0 ≤ tvDist (p i) (p i') := tvDist_nonneg (p i) (p i')
  have hfrac : 2 * tvDist (p i) (p i') / (1 + tvDist (p i) (p i')) ≤ 2 * tvDist (p i) (p i') := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end Erdos620.AEKS
