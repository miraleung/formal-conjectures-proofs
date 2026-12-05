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
public import Erdos995.Defs

/-!
# Spike functions for Erdős Problem 995

Helper definitions and lemmas for dyadic spike functions on `[0, 1)`.
-/


@[expose] public section

namespace Ws50Spike

open MeasureTheory

noncomputable def spike (d : ℕ) (x : ℝ) : ℝ :=
  if Int.fract x < (2 : ℝ) ^ (-(d : ℤ)) then Real.sqrt ((2 : ℝ) ^ d - 1)
  else -(1 / Real.sqrt ((2 : ℝ) ^ d - 1))

theorem spike_periodic (d : ℕ) : Function.Periodic (spike d) 1 := by
  intro x
  simp only [spike, Int.fract_add_one]

theorem spike_measurable (d : ℕ) : Measurable (spike d) :=
  Measurable.ite (measurableSet_lt measurable_fract measurable_const)
    measurable_const measurable_const

private lemma two_pow_div_two_le_sub_one {d : ℕ} (hd : 1 ≤ d) :
    (2 : ℝ) ^ d / 2 ≤ (2 : ℝ) ^ d - 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ d := by gcongr; norm_num
  linarith

private lemma two_pow_sub_one_pos {d : ℕ} (hd : 1 ≤ d) : (0 : ℝ) < (2 : ℝ) ^ d - 1 := by
  have h1 := two_pow_div_two_le_sub_one hd
  have h2 : (0 : ℝ) < (2 : ℝ) ^ d / 2 := by positivity
  linarith

theorem spike_lower (d : ℕ) (hd : 1 ≤ d) (x : ℝ) :
    -(Real.sqrt 2 * (2 : ℝ) ^ (-(d : ℝ) / 2)) ≤ spike d x := by
  have hsub_pos : 0 < (2 : ℝ) ^ d - 1 := two_pow_sub_one_pos hd
  unfold spike
  split_ifs
  · have h1 : 0 ≤ Real.sqrt ((2 : ℝ) ^ d - 1) := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt 2 * (2 : ℝ) ^ (-(d : ℝ) / 2) := by positivity
    linarith
  · rw [neg_le_neg_iff]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, one_pow, Real.sq_sqrt hsub_pos.le, mul_pow, Real.sq_sqrt (by norm_num)]
    have hrpow : ((2 : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ d)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      have hexp : -(d : ℝ) / 2 * (2 : ℕ) = -(d : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [hrpow]
    have hle : (2 : ℝ) ^ d / 2 ≤ (2 : ℝ) ^ d - 1 := two_pow_div_two_le_sub_one hd
    have hdiv_pos : 0 < (2 : ℝ) ^ d / 2 := by positivity
    calc 1 / ((2 : ℝ) ^ d - 1) ≤ 1 / ((2 : ℝ) ^ d / 2) :=
          one_div_le_one_div_of_le hdiv_pos hle
      _ = 2 * ((2 : ℝ) ^ d)⁻¹ := by ring

theorem spike_upper_of_lt (d : ℕ) (hd : 1 ≤ d) (x : ℝ)
    (hx : Int.fract x < (2 : ℝ) ^ (-(d : ℤ))) :
    (2 : ℝ) ^ ((d : ℝ) / 2) / Real.sqrt 2 ≤ spike d x := by
  simp only [spike, hx, ↓reduceIte]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  have hsub_pos : 0 < (2 : ℝ) ^ d - 1 := two_pow_sub_one_pos hd
  rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hsub_pos.le]
  have hrpow : ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ d := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) d]
    ring_nf
  rw [hrpow]
  exact two_pow_div_two_le_sub_one hd

theorem spike_memLp (d v : ℕ) :
    MemLp (fun x => spike d ((2 : ℝ) ^ v * x)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  let C : ℝ := max (Real.sqrt ((2 : ℝ) ^ d - 1)) (1 / Real.sqrt ((2 : ℝ) ^ d - 1))
  refine MemLp.of_bound ?_ C ?_
  · exact ((spike_measurable d).comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs]
    unfold spike
    split_ifs
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact le_max_left _ _
    · rw [abs_neg, abs_of_nonneg (by positivity)]
      exact le_max_right _ _

private lemma periodic_intervalIntegrable {g : ℝ → ℝ} (hg_per : Function.Periodic g 1)
    (hg_int : IntervalIntegrable g volume 0 1) :
    ∀ a b : ℝ, IntervalIntegrable g volume a b := by
  have h_nat : ∀ n : ℕ, IntervalIntegrable g volume 0 n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      have h1 : IntervalIntegrable (fun x => g (x - n)) volume n (n + 1 : ℕ) := by
        have := hg_int.comp_sub_right (n : ℝ)
        simpa [add_comm] using this
      have heq : (fun x => g (x - (n : ℝ))) = g := funext fun x => by
        have := hg_per.nat_mul n (x - n)
        simp only [mul_one] at this
        rw [← this, sub_add_cancel]
      rwa [heq] at h1
  have h_nonneg : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable g volume 0 b := by
    intro b hb
    obtain ⟨n, hn⟩ := exists_nat_ge b
    exact (h_nat n).mono_set
      (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hb, hn⟩)))
  have h_neg : ∀ b : ℝ, b < 0 → IntervalIntegrable g volume b 0 := by
    intro b hb
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    have hcomp : IntervalIntegrable (fun x => g (x + n)) volume (-n : ℝ) 0 := by
      simpa using (h_nat n).comp_add_right (n : ℝ)
    have heq : (fun x => g (x + (n : ℝ))) = g := funext fun x => by
      have := hg_per.nat_mul n x
      simpa [mul_one] using this
    rw [heq] at hcomp
    exact hcomp.mono_set
      (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hb.le⟩)) Set.right_mem_uIcc)
  intro a b
  have ha : IntervalIntegrable g volume 0 a := by
    rcases le_or_gt 0 a with ha | ha
    · exact h_nonneg a ha
    · exact (h_neg a ha).symm
  have hb : IntervalIntegrable g volume 0 b := by
    rcases le_or_gt 0 b with hb | hb
    · exact h_nonneg b hb
    · exact (h_neg b hb).symm
  exact ha.symm.trans hb

private lemma integral_two_mul_eq {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_int : IntervalIntegrable f volume 0 1) :
    ∫ x in (0 : ℝ)..1, f (2 * x) = ∫ x in (0 : ℝ)..1, f x := by
  have hf_all := periodic_intervalIntegrable hf_per hf_int
  have h_int1 : IntervalIntegrable (fun x => f (2 * x)) volume 0 (1 / 2) := by
    simpa using (hf_all 0 1).comp_mul_left (c := 2)
  have h_int2 : IntervalIntegrable (fun x => f (2 * x)) volume (1 / 2) 1 := by
    simpa using (hf_all 1 2).comp_mul_left (c := 2)
  rw [← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2]
  have h1 : ∫ x in (0 : ℝ)..(1 / 2), f (2 * x) = (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..1, f y := by
    rw [intervalIntegral.integral_comp_mul_left f (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have h2 : ∫ x in (1 / 2 : ℝ)..1, f (2 * x) = (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..1, f y := by
    rw [intervalIntegral.integral_comp_mul_left f (by norm_num : (2 : ℝ) ≠ 0)]
    have h12 : ∫ y in (1 : ℝ)..2, f y = ∫ y in (0 : ℝ)..1, f y := by
      have := intervalIntegral.integral_comp_add_right f 1 (a := 0) (b := 1)
      simp only [zero_add, one_add_one_eq_two] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun y _ => ?_
      exact hf_per y
    norm_num [h12]
  rw [h1, h2]
  ring

theorem integral_dilate_eq (g : ℝ → ℝ) (hg_per : Function.Periodic g 1)
    (hg_int : IntervalIntegrable g volume 0 1) (v : ℕ) :
    ∫ x in (0 : ℝ)..1, g ((2 : ℝ) ^ v * x) = ∫ x in (0 : ℝ)..1, g x := by
  induction v with
  | zero => simp
  | succ v ih =>
    have hg_all := periodic_intervalIntegrable hg_per hg_int
    let h : ℝ → ℝ := fun x => g ((2 : ℝ) ^ v * x)
    have hh_per : Function.Periodic h 1 := by
      intro x
      dsimp [h]
      rw [mul_add, mul_one]
      have := hg_per.nat_mul (2 ^ v) ((2 : ℝ) ^ v * x)
      simpa [nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] using this
    have hh_int : IntervalIntegrable h volume 0 1 := by
      simpa [h] using (hg_all 0 ((2 : ℝ) ^ v)).comp_mul_left (c := (2 : ℝ) ^ v)
    have h_eq : ∫ x in (0 : ℝ)..1, g ((2 : ℝ) ^ (v + 1) * x) =
        ∫ x in (0 : ℝ)..1, h (2 * x) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [h, pow_succ, mul_assoc]
    rw [h_eq, integral_two_mul_eq hh_per hh_int]
    exact ih

private lemma spike_intervalIntegrable (d : ℕ) (a b : ℝ) :
    IntervalIntegrable (spike d) volume a b := by
  let C : ℝ := max (Real.sqrt ((2 : ℝ) ^ d - 1)) (1 / Real.sqrt ((2 : ℝ) ^ d - 1))
  have : IsFiniteMeasure (volume.restrict (Set.uIcc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_uIcc.measure_lt_top⟩
  have hmem : MemLp (spike d) 1 (volume.restrict (Set.uIcc a b)) := by
    refine MemLp.of_bound (spike_measurable d).aestronglyMeasurable C ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    unfold spike
    split_ifs
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact le_max_left _ _
    · rw [abs_neg, abs_of_nonneg (by positivity)]
      exact le_max_right _ _
  exact IntegrableOn.intervalIntegrable (hmem.integrable le_rfl)

private lemma integral_spike_Ioo_left (d : ℕ) :
    ∫ x in (0 : ℝ)..(2 : ℝ) ^ (-(d : ℤ)), spike d x =
      (2 : ℝ) ^ (-(d : ℤ)) * Real.sqrt ((2 : ℝ) ^ d - 1) := by
  let p : ℝ := (2 : ℝ) ^ (-(d : ℤ))
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.one_le_pow d 2 (by norm_num)
      linarith)
  rw [intervalIntegral.integral_of_le hp0, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hcongr : ∫ x in Set.Ioo (0 : ℝ) p, spike d x =
      ∫ _ in Set.Ioo (0 : ℝ) p, Real.sqrt ((2 : ℝ) ^ d - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.1.le, hx.2.trans_le hp1⟩
    simp only [spike, hfr, show x < (2 : ℝ) ^ (-(d : ℤ)) from hx.2, ↓reduceIte]
  rw [hcongr, setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hp0, smul_eq_mul]

private lemma integral_spike_Ioo_right (d : ℕ) :
    ∫ x in (2 : ℝ) ^ (-(d : ℤ))..1, spike d x =
      (1 - (2 : ℝ) ^ (-(d : ℤ))) * (-(1 / Real.sqrt ((2 : ℝ) ^ d - 1))) := by
  let p : ℝ := (2 : ℝ) ^ (-(d : ℤ))
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.one_le_pow d 2 (by norm_num)
      linarith)
  rw [intervalIntegral.integral_of_le hp1, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hcongr : ∫ x in Set.Ioo p 1, spike d x =
      ∫ _ in Set.Ioo p 1, -(1 / Real.sqrt ((2 : ℝ) ^ d - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hp0.trans hx.1.le, hx.2⟩
    have hnot : ¬ (Int.fract x < (2 : ℝ) ^ (-(d : ℤ))) := by
      rw [hfr]; exact not_lt.mpr hx.1.le
    simp only [spike, hnot, ↓reduceIte]
  rw [hcongr, setIntegral_const, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), smul_eq_mul]

theorem integral_spike (d : ℕ) (hd : 1 ≤ d) : ∫ x in (0 : ℝ)..1, spike d x = 0 := by
  let p : ℝ := (2 : ℝ) ^ (-(d : ℤ))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (spike_intervalIntegrable d 0 p) (spike_intervalIntegrable d p 1)]
  rw [integral_spike_Ioo_left d, integral_spike_Ioo_right d]
  have hsub_pos : 0 < (2 : ℝ) ^ d - 1 := two_pow_sub_one_pos hd
  have hp_eq : (2 : ℝ) ^ (-(d : ℤ)) = ((2 : ℝ) ^ d)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [hp_eq]
  have hsqrt_ne : Real.sqrt ((2 : ℝ) ^ d - 1) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  calc ((2 : ℝ) ^ d)⁻¹ * Real.sqrt ((2 : ℝ) ^ d - 1) +
        (1 - ((2 : ℝ) ^ d)⁻¹) * -(1 / Real.sqrt ((2 : ℝ) ^ d - 1))
      = (((2 : ℝ) ^ d - 1) - (Real.sqrt ((2 : ℝ) ^ d - 1)) ^ 2) /
          ((2 : ℝ) ^ d * Real.sqrt ((2 : ℝ) ^ d - 1)) * (-1) := by
          field_simp; ring
    _ = 0 := by rw [Real.sq_sqrt hsub_pos.le]; simp

theorem integral_spike_sq (d : ℕ) (hd : 1 ≤ d) : ∫ x in (0 : ℝ)..1, (spike d x) ^ 2 = 1 := by
  let p : ℝ := (2 : ℝ) ^ (-(d : ℤ))
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.one_le_pow d 2 (by norm_num)
      linarith)
  have h_sq_int : ∀ a b : ℝ, IntervalIntegrable (fun x => (spike d x) ^ 2) volume a b := by
    intro a b
    let C : ℝ := max (Real.sqrt ((2 : ℝ) ^ d - 1)) (1 / Real.sqrt ((2 : ℝ) ^ d - 1))
    have : IsFiniteMeasure (volume.restrict (Set.uIcc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_uIcc.measure_lt_top⟩
    have hmem : MemLp (fun x => (spike d x) ^ 2) 1 (volume.restrict (Set.uIcc a b)) := by
      refine MemLp.of_bound ((spike_measurable d).pow_const 2).aestronglyMeasurable (C ^ 2) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_sq]
      have hle : |spike d x| ≤ C := by
        unfold spike; split_ifs
        · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact le_max_left _ _
        · rw [abs_neg, abs_of_nonneg (by positivity)]; exact le_max_right _ _
      rw [← sq_abs (spike d x)]
      exact sq_le_sq' (by linarith [abs_nonneg (spike d x)]) hle
    exact IntegrableOn.intervalIntegrable (hmem.integrable le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h_sq_int 0 p) (h_sq_int p 1)]
  have hsub_pos : 0 < (2 : ℝ) ^ d - 1 := two_pow_sub_one_pos hd
  have hL : ∫ x in (0 : ℝ)..p, (spike d x) ^ 2 = p * ((2 : ℝ) ^ d - 1) := by
    rw [intervalIntegral.integral_of_le hp0, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : ∫ x in Set.Ioo (0 : ℝ) p, (spike d x) ^ 2 =
        ∫ _ in Set.Ioo (0 : ℝ) p, (2 : ℝ) ^ d - 1 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.1.le, hx.2.trans_le hp1⟩
      simp only [spike, hfr, show x < (2 : ℝ) ^ (-(d : ℤ)) from hx.2, ↓reduceIte,
        Real.sq_sqrt hsub_pos.le]
    rw [hcongr, setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hp0, smul_eq_mul]
  have hR : ∫ x in p..1, (spike d x) ^ 2 = (1 - p) * (1 / ((2 : ℝ) ^ d - 1)) := by
    rw [intervalIntegral.integral_of_le hp1, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : ∫ x in Set.Ioo p 1, (spike d x) ^ 2 =
        ∫ _ in Set.Ioo p 1, 1 / ((2 : ℝ) ^ d - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hp0.trans hx.1.le, hx.2⟩
      have hnot : ¬ (Int.fract x < (2 : ℝ) ^ (-(d : ℤ))) := by
        rw [hfr]; exact not_lt.mpr hx.1.le
      simp only [spike, hnot, ↓reduceIte, neg_sq, div_pow, one_pow, Real.sq_sqrt hsub_pos.le]
    rw [hcongr, setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), smul_eq_mul]
  rw [hL, hR]
  have hp_eq : p = ((2 : ℝ) ^ d)⁻¹ := by simp [p, zpow_neg, zpow_natCast]
  rw [hp_eq]
  have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  have hsub_ne : (2 : ℝ) ^ d - 1 ≠ 0 := hsub_pos.ne'
  field_simp
  ring

theorem integral_spike_dilate_mul_zero (d₁ d₂ v₁ v₂ : ℕ) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hv : v₁ + d₁ ≤ v₂) :
    ∫ x in (0 : ℝ)..1, spike d₁ ((2 : ℝ) ^ v₁ * x) * spike d₂ ((2 : ℝ) ^ v₂ * x) = 0 := by
  let k : ℕ := v₂ - v₁
  have hk_add : v₁ + k = v₂ := Nat.add_sub_of_le (by omega)
  have hd₁_le_k : d₁ ≤ k := by omega
  let f : ℝ → ℝ := fun x => spike d₁ x * spike d₂ ((2 : ℝ) ^ k * x)
  have hf_eq : ∀ x, spike d₁ ((2 : ℝ) ^ v₁ * x) * spike d₂ ((2 : ℝ) ^ v₂ * x) =
      f ((2 : ℝ) ^ v₁ * x) := by
    intro x
    dsimp [f]
    congr 2
    rw [← mul_assoc, ← pow_add, add_comm k v₁, hk_add]
  simp_rw [hf_eq]
  have hf_per : Function.Periodic f 1 := by
    intro x
    dsimp [f]
    rw [spike_periodic d₁ x, mul_add, mul_one]
    have := (spike_periodic d₂).nat_mul (2 ^ k) ((2 : ℝ) ^ k * x)
    simp only [mul_one, Nat.cast_pow, Nat.cast_ofNat] at this
    rw [this]
  have hf_int : IntervalIntegrable f volume 0 1 := by
    have h1 : IntervalIntegrable (spike d₁) volume 0 1 := spike_intervalIntegrable d₁ 0 1
    have h2 : IntervalIntegrable (fun x => spike d₂ ((2 : ℝ) ^ k * x)) volume 0 1 := by
      simpa using (spike_intervalIntegrable d₂ 0 ((2 : ℝ) ^ k)).comp_mul_left (c := (2 : ℝ) ^ k)
    have hmem1 : MemLp (spike d₁) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      let C₁ : ℝ := max (Real.sqrt ((2 : ℝ) ^ d₁ - 1)) (1 / Real.sqrt ((2 : ℝ) ^ d₁ - 1))
      refine MemLp.of_bound (spike_measurable d₁).aestronglyMeasurable C₁ ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]; unfold spike; split_ifs
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact le_max_left _ _
      · rw [abs_neg, abs_of_nonneg (by positivity)]; exact le_max_right _ _
    have hmem2 : MemLp (fun x => spike d₂ ((2 : ℝ) ^ k * x)) 2
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      let C₂ : ℝ := max (Real.sqrt ((2 : ℝ) ^ d₂ - 1)) (1 / Real.sqrt ((2 : ℝ) ^ d₂ - 1))
      refine MemLp.of_bound
        ((spike_measurable d₂).comp (measurable_const.mul measurable_id)).aestronglyMeasurable
        C₂ ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]; unfold spike; split_ifs
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact le_max_left _ _
      · rw [abs_neg, abs_of_nonneg (by positivity)]; exact le_max_right _ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact hmem1.integrable_mul hmem2
  rw [integral_dilate_eq f hf_per hf_int v₁]
  let p : ℝ := (2 : ℝ) ^ (-(d₁ : ℤ))
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ d₁ := by exact_mod_cast Nat.one_le_pow d₁ 2 (by norm_num)
      linarith)
  have hf_all := periodic_intervalIntegrable hf_per hf_int
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf_all 0 p) (hf_all p 1)]
  have h2k_int : ∀ a b : ℝ, IntervalIntegrable (fun x => spike d₂ ((2 : ℝ) ^ k * x)) volume a b := by
    intro a b
    simpa using (spike_intervalIntegrable d₂ ((2 : ℝ) ^ k * a) ((2 : ℝ) ^ k * b)).comp_mul_left
      (c := (2 : ℝ) ^ k)
  let m : ℕ := k - d₁
  have hm_add : d₁ + m = k := Nat.add_sub_of_le hd₁_le_k
  have h_zero_p : ∫ x in (0 : ℝ)..p, spike d₂ ((2 : ℝ) ^ k * x) = 0 := by
    have heq : ∀ x, spike d₂ ((2 : ℝ) ^ k * x) =
        (fun u => spike d₂ ((2 : ℝ) ^ m * u)) ((2 : ℝ) ^ d₁ * x) := by
      intro x
      dsimp
      rw [← mul_assoc, ← pow_add, add_comm m d₁, hm_add]
    simp_rw [heq]
    rw [intervalIntegral.integral_comp_mul_left (fun u => spike d₂ ((2 : ℝ) ^ m * u))
      (by positivity : (2 : ℝ) ^ d₁ ≠ 0)]
    have hp_mul : (2 : ℝ) ^ d₁ * p = 1 := by
      simp only [p, zpow_neg, zpow_natCast]
      exact mul_inv_cancel₀ (by positivity)
    rw [mul_zero, hp_mul, integral_dilate_eq (spike d₂) (spike_periodic d₂)
      (spike_intervalIntegrable d₂ 0 1) m, integral_spike d₂ hd₂, smul_zero]
  have h_zero_1 : ∫ x in (0 : ℝ)..1, spike d₂ ((2 : ℝ) ^ k * x) = 0 := by
    rw [integral_dilate_eq (spike d₂) (spike_periodic d₂) (spike_intervalIntegrable d₂ 0 1) k,
      integral_spike d₂ hd₂]
  have h_p_1 : ∫ x in p..1, spike d₂ ((2 : ℝ) ^ k * x) = 0 := by
    have := intervalIntegral.integral_add_adjacent_intervals (h2k_int 0 p) (h2k_int p 1)
    linarith
  have hL : ∫ x in (0 : ℝ)..p, f x = 0 := by
    rw [intervalIntegral.integral_of_le hp0, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : ∫ x in Set.Ioo (0 : ℝ) p, f x =
        ∫ x in Set.Ioo (0 : ℝ) p,
          Real.sqrt ((2 : ℝ) ^ d₁ - 1) * spike d₂ ((2 : ℝ) ^ k * x) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.1.le, hx.2.trans_le hp1⟩
      simp only [f, spike, hfr, show x < (2 : ℝ) ^ (-(d₁ : ℤ)) from hx.2, ↓reduceIte]
    rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hp0,
      intervalIntegral.integral_const_mul, h_zero_p, mul_zero]
  have hR : ∫ x in p..1, f x = 0 := by
    rw [intervalIntegral.integral_of_le hp1, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcongr : ∫ x in Set.Ioo p 1, f x =
        ∫ x in Set.Ioo p 1,
          (-(1 / Real.sqrt ((2 : ℝ) ^ d₁ - 1))) * spike d₂ ((2 : ℝ) ^ k * x) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hp0.trans hx.1.le, hx.2⟩
      have hnot : ¬ (Int.fract x < (2 : ℝ) ^ (-(d₁ : ℤ))) := by
        rw [hfr]; exact not_lt.mpr hx.1.le
      simp only [f, spike, hnot, ↓reduceIte]
    rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hp1,
      intervalIntegral.integral_const_mul, h_p_1, mul_zero]
  rw [hL, hR, add_zero]

end Ws50Spike
