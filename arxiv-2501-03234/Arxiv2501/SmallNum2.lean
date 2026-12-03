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
public import Arxiv2501.SmallNum1

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Arxiv.«2501.03234».SmallNum

section SmallNum

lemma exp_010_gt {ℓ : ℝ} (hℓ : 250 ≤ ℓ) :
    2000 * ℓ ^ 2 * (70 * Real.log ℓ + 50) < Real.exp (0.10 * ℓ) := by
  have hℓ_pos : 0 < ℓ := by linarith
  have hlog_le : Real.log ℓ ≤ ℓ / 40 := by
    rw [← Real.exp_le_exp, Real.exp_log hℓ_pos]
    set d := ℓ - 250
    have hd : 0 ≤ d := by linarith
    have hsplit : ℓ / 40 = 6.25 + d / 40 := by simp [d]; ring
    rw [hsplit, Real.exp_add]
    have h6 : 250 ≤ Real.exp 6.25 := by
      have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have he6 : (2.718 : ℝ) ^ 6 ≤ Real.exp 6 := by
        calc (2.718 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he1 6
          _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
      have he025 : 1 ≤ Real.exp 0.25 := Real.one_le_exp (by norm_num)
      have h625 : Real.exp 6.25 = Real.exp 6 * Real.exp 0.25 := by
        rw [← Real.exp_add]; norm_num
      rw [h625]
      nlinarith [show (2.718 : ℝ) ^ 6 ≥ 250 by norm_num]
    have hd_exp : 1 + d / 40 ≤ Real.exp (d / 40) := by
      linarith [Real.add_one_le_exp (d / 40)]
    have hmul : 250 * (1 + d / 40) ≤ Real.exp 6.25 * Real.exp (d / 40) :=
      mul_le_mul h6 hd_exp (by positivity) (by positivity)
    have hℓ_eq : ℓ = 250 + d := by simp [d]
    nlinarith
  have hpoly : 2000 * ℓ ^ 2 * (70 * Real.log ℓ + 50) ≤ 4000 * ℓ ^ 3 := by
    have : 70 * Real.log ℓ + 50 ≤ 2 * ℓ := by linarith
    nlinarith
  refine hpoly.trans_lt ?_
  set d := ℓ - 250
  have hd : 0 ≤ d := by linarith
  have hℓ_eq : ℓ = 250 + d := by simp [d]
  have hexp25 : (2.718 : ℝ) ^ 25 ≤ Real.exp 25 := by
    have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    calc (2.718 : ℝ) ^ 25 ≤ (Real.exp 1) ^ 25 := pow_le_pow_left₀ (by norm_num) he1 25
      _ = Real.exp 25 := by rw [← Real.exp_nat_mul]; norm_num
  have hsum : 1 + (0.10 * d) + (0.10 * d) ^ 2 / 2 + (0.10 * d) ^ 3 / 6 ≤
      Real.exp (0.10 * d) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 0.10 * d) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h
    norm_num at h
    linarith
  have hsplit : 0.10 * ℓ = 25 + 0.10 * d := by rw [hℓ_eq]; ring
  rw [hsplit, Real.exp_add]
  have hmul : (2.718 : ℝ) ^ 25 *
        (1 + (0.10 * d) + (0.10 * d) ^ 2 / 2 + (0.10 * d) ^ 3 / 6) ≤
      Real.exp 25 * Real.exp (0.10 * d) :=
    mul_le_mul hexp25 hsum (by positivity) (by positivity)
  rw [hℓ_eq]
  have h25 : (7.18 * 10 ^ 10 : ℝ) ≤ (2.718 : ℝ) ^ 25 := by norm_num
  nlinarith [sq_nonneg d, pow_nonneg hd 3]

lemma exp_007_gt {ℓ : ℝ} (hℓ : 250 ≤ ℓ) : 16000 * ℓ < Real.exp (0.07 * ℓ) := by
  set d := ℓ - 250
  have hd : 0 ≤ d := by linarith
  have hℓ_eq : ℓ = 250 + d := by simp [d]
  have hexp175 : (2.718 : ℝ) ^ 17 * 1.5 ≤ Real.exp 17.5 := by
    have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have he17 : (2.718 : ℝ) ^ 17 ≤ Real.exp 17 := by
      calc (2.718 : ℝ) ^ 17 ≤ (Real.exp 1) ^ 17 := pow_le_pow_left₀ (by norm_num) he1 17
        _ = Real.exp 17 := by rw [← Real.exp_nat_mul]; norm_num
    have he05 : (1.5 : ℝ) ≤ Real.exp 0.5 := by linarith [Real.add_one_le_exp (0.5 : ℝ)]
    have hadd : Real.exp 17.5 = Real.exp 17 * Real.exp 0.5 := by
      rw [← Real.exp_add]; norm_num
    rw [hadd]
    exact mul_le_mul he17 he05 (by norm_num) (by positivity)
  have hd_exp : 1 + 0.07 * d ≤ Real.exp (0.07 * d) := by
    linarith [Real.add_one_le_exp (0.07 * d)]
  have hsplit : 0.07 * ℓ = 17.5 + 0.07 * d := by rw [hℓ_eq]; ring
  rw [hsplit, Real.exp_add]
  have hmul : ((2.718 : ℝ) ^ 17 * 1.5) * (1 + 0.07 * d) ≤
      Real.exp 17.5 * Real.exp (0.07 * d) :=
    mul_le_mul hexp175 hd_exp (by positivity) (by positivity)
  rw [hℓ_eq]
  have h17 : (3.6 * 10 ^ 7 : ℝ) ≤ (2.718 : ℝ) ^ 17 * 1.5 := by norm_num
  nlinarith

lemma cmp_fourier_coeff_le {M : ℕ} [NeZero M] (w : ℕ) (hw : w < M) (k : ZMod M) :
    ‖(1 / (M : ℂ)) * ∑ j ∈ Finset.Icc 0 w, ep M (-k * (j : ZMod M))‖ ≤
      if k = 0 then (1 : ℝ) else 1 / (2 * (min (k.val : ℝ) ((M : ℝ) - k.val))) := by
  have hM : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left rfl]
    simp only [neg_zero, zero_mul, ep_zero, Finset.sum_const, Nat.card_Icc,
      tsub_zero, nsmul_eq_mul, mul_one, one_div, norm_mul, norm_inv, Complex.norm_natCast]
    rw [inv_mul_le_iff₀ hM_pos]
    have hw1 : ((w + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hw
    simpa using hw1
  · rw [ite_eq_right hk]
    have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h0 => hk ((ZMod.val_eq_zero k).mp h0))
    have hk_lt : k.val < M := ZMod.val_lt k
    have hep_pow : ∀ j : ℕ, ep M (-k * (j : ZMod M)) = ep M (-k) ^ j := by
      intro j; induction j with
      | zero => simp [ep_zero]
      | succ j ih => rw [Nat.cast_succ, mul_add, mul_one, ep_add, ih, pow_succ]
    have hgeom : (1 - ep M (-k)) * ∑ j ∈ Finset.Icc 0 w, ep M (-k * (j : ZMod M)) =
        1 - ep M (-k) ^ (w + 1) := by
      have hrange : Finset.Icc 0 w = Finset.range (w + 1) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega
      rw [hrange, Finset.sum_congr rfl fun j _ => hep_pow j]
      have hmul := geom_sum_mul_neg (ep M (-k)) (w + 1)
      linear_combination hmul
    have hnorm_sub_eq : ‖1 - ep M (-k)‖ = ‖1 - ep M (k.val : ZMod M)‖ := by
      rw [ZMod.natCast_zmod_val]
      have hstar : 1 - ep M (-k) = star (1 - ep M k) := by simp [ep_neg]
      rw [hstar, norm_star]
    have hnorm_lb : 4 * ((min (k.val : ℝ) ((M : ℝ) - k.val)) / M) ≤ ‖1 - ep M (-k)‖ := by
      rw [hnorm_sub_eq]
      simpa [Nat.cast_sub hk_lt.le] using norm_one_sub_ep_ge hM hk_pos hk_lt
    have hmin_pos : (0 : ℝ) < min (k.val : ℝ) ((M : ℝ) - k.val) :=
      lt_min (by exact_mod_cast hk_pos) (sub_pos.mpr (by exact_mod_cast hk_lt))
    have hnorm_den_pos : 0 < ‖1 - ep M (-k)‖ :=
      lt_of_lt_of_le (mul_pos (by norm_num) (div_pos hmin_pos hM_pos)) hnorm_lb
    have hnorm_num : ‖1 - ep M (-k) ^ (w + 1)‖ ≤ 2 := by
      calc ‖1 - ep M (-k) ^ (w + 1)‖
          ≤ ‖(1 : ℂ)‖ + ‖ep M (-k) ^ (w + 1)‖ := norm_sub_le _ _
        _ = 2 := by simp [ep_norm]; norm_num
    have hsum_le : ‖∑ j ∈ Finset.Icc 0 w, ep M (-k * (j : ZMod M))‖ ≤ 2 / ‖1 - ep M (-k)‖ := by
      rw [le_div_iff₀ hnorm_den_pos, mul_comm, ← norm_mul, hgeom]; exact hnorm_num
    calc ‖(1 / (M : ℂ)) * ∑ j ∈ Finset.Icc 0 w, ep M (-k * (j : ZMod M))‖
        = (1 / M) * ‖∑ j ∈ Finset.Icc 0 w, ep M (-k * (j : ZMod M))‖ := by
          simp [one_div]
      _ ≤ (1 / M) * (2 / ‖1 - ep M (-k)‖) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / M) * (2 / (4 * ((min (k.val : ℝ) ((M : ℝ) - k.val)) / M))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_left (by norm_num)
            (mul_pos (by norm_num) (div_pos hmin_pos hM_pos)) hnorm_lb
      _ = 1 / (2 * (min (k.val : ℝ) ((M : ℝ) - k.val))) := by
          field_simp [hM_pos.ne', hmin_pos.ne']; ring

lemma cmp_weight_sum_le {M : ℕ} [NeZero M] :
    ∑ k : ZMod M, (if k = 0 then (1 : ℝ) else 1 / (2 * (min (k.val : ℝ) ((M : ℝ) - k.val)))) ≤
      2 + Real.log M := by
  have hM : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hsplit : ∑ k : ZMod M,
        (if k = 0 then (1 : ℝ) else 1 / (2 * (min (k.val : ℝ) ((M : ℝ) - k.val)))) =
      1 + ∑ k ∈ Finset.univ.filter (fun k : ZMod M => k ≠ 0),
        1 / (2 * (min (k.val : ℝ) ((M : ℝ) - k.val))) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod M))]
    rw [ite_eq_left rfl]
    congr 1
    refine Finset.sum_congr (by ext k; simp [Finset.mem_erase]) fun k hk => ?_
    rw [ite_eq_right (Finset.mem_filter.mp hk).2]
  rw [hsplit]
  have hnz : ∑ k ∈ Finset.univ.filter (fun k : ZMod M => k ≠ 0),
        1 / (2 * (min (k.val : ℝ) ((M : ℝ) - k.val))) ≤ 1 + Real.log M := by
    have hbij : ∑ k ∈ Finset.univ.filter (fun k : ZMod M => k ≠ 0),
          1 / (2 * (min (k.val : ℝ) ((M : ℝ) - k.val))) =
        ∑ d ∈ Finset.Ico 1 M, (1 : ℝ) / (2 * (min (d : ℝ) ((M : ℝ) - d))) := by
      refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun h0 => (Finset.mem_filter.mp hk).2
          ((ZMod.val_eq_zero k).mp h0)), ZMod.val_lt k⟩
      · intro k₁ _ k₂ _ h; exact ZMod.val_injective M h
      · intro d hd
        have hd_mem := Finset.mem_Ico.mp hd
        refine ⟨(d : ZMod M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          ZMod.val_cast_of_lt hd_mem.2⟩
        intro h0; have := congrArg ZMod.val h0
        rw [ZMod.val_cast_of_lt hd_mem.2, ZMod.val_zero] at this; omega
      · intro _ _; rfl
    rw [hbij]
    have hsplit_ico : Finset.Ico 1 M = Finset.Icc 1 (M / 2) ∪ Finset.Ioc (M / 2) (M - 1) := by
      ext d; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (M / 2)) (Finset.Ioc (M / 2) (M - 1)) := by
      rw [Finset.disjoint_left]; intro d hd1 hd2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2; omega
    have hpart1 : ∑ d ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / (2 * (min (d : ℝ) ((M : ℝ) - d))) =
        ∑ d ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / (2 * d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd2 := (Finset.mem_Icc.mp hd).2
      have h2d : (2 : ℝ) * d ≤ M := by exact_mod_cast (by omega : 2 * d ≤ M)
      rw [min_eq_left (by linarith)]
    have hpart2 : ∑ d ∈ Finset.Ioc (M / 2) (M - 1),
          (1 : ℝ) / (2 * (min (d : ℝ) ((M : ℝ) - d))) ≤
        ∑ d ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / (2 * d) := by
      have hcongr : ∑ d ∈ Finset.Ioc (M / 2) (M - 1),
            (1 : ℝ) / (2 * (min (d : ℝ) ((M : ℝ) - d))) =
          ∑ d ∈ Finset.Ioc (M / 2) (M - 1), (1 : ℝ) / (2 * ((M - d : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_mem := Finset.mem_Ioc.mp hd
        have h2d : (M : ℝ) < 2 * d := by exact_mod_cast (by omega : M < 2 * d)
        rw [min_eq_right (by linarith), Nat.cast_sub (by omega : d ≤ M)]
      rw [hcongr]
      calc ∑ d ∈ Finset.Ioc (M / 2) (M - 1), (1 : ℝ) / (2 * ((M - d : ℕ) : ℝ))
          = ∑ r ∈ (Finset.Ioc (M / 2) (M - 1)).image (fun d => M - d),
              (1 : ℝ) / (2 * (r : ℝ)) := by
            symm; refine Finset.sum_image fun a ha b hb hab => ?_
            have := (Finset.mem_Ioc.mp ha).2; have := (Finset.mem_Ioc.mp hb).2; omega
        _ ≤ ∑ r ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / (2 * (r : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro r hr; rcases Finset.mem_image.mp hr with ⟨d, hd, rfl⟩
            have := Finset.mem_Ioc.mp hd; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_half : ∑ d ∈ Finset.Ico 1 M, (1 : ℝ) / (2 * (min (d : ℝ) ((M : ℝ) - d))) ≤
        ∑ d ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / d := by
      rw [hsplit_ico, Finset.sum_union hdisj, hpart1]
      calc ∑ d ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / (2 * d) +
            ∑ d ∈ Finset.Ioc (M / 2) (M - 1), (1 : ℝ) / (2 * (min (d : ℝ) ((M : ℝ) - d)))
          ≤ 2 * ∑ d ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / (2 * d) := by linarith
        _ = ∑ d ∈ Finset.Icc 1 (M / 2), (1 : ℝ) / d := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
    have hharm := harmonic_Icc_upper (M / 2)
    have hlog_le : Real.log (max ((M / 2 : ℕ) : ℝ) 1 : ℝ) ≤ Real.log M := by
      refine Real.log_le_log (by positivity) (max_le ?_ (by exact_mod_cast hM))
      exact_mod_cast Nat.div_le_self M 2
    exact hsum_half.trans (hharm.trans (by linarith))
  linarith

private lemma exists_prime_dvd_div_maxP {P : Finset ℕ} (hP_prime : ∀ q ∈ P, q.Prime)
    {n p₁ p₂ : ℕ} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hp12 : p₁ * p₂ ∣ n) :
    ∃ q ∈ P, q ∣ n / maxP P n := by
  have ha_md := maxP_mem_dvd ⟨p₁, hp₁, (dvd_mul_right p₁ p₂).trans hp12⟩
  set a := maxP P n
  have ha_prime : a.Prime := hP_prime a ha_md.1
  have ha_pos : 0 < a := ha_prime.pos
  rcases ha_md.2 with ⟨t, ht⟩
  have hdiv : n / a = t := by rw [ht, Nat.mul_div_cancel_left t ha_pos]
  rw [hdiv]
  by_cases h1 : p₁ = a
  · rw [h1] at hp12
    by_cases h2 : p₂ = a
    · rw [h2] at hp12
      rcases hp12 with ⟨k, hk⟩
      have htk : t = a * k := by
        have h' : a * t = a * (a * k) := by rw [← ht, hk, mul_assoc]
        exact Nat.mul_left_cancel ha_pos h'
      exact ⟨a, ha_md.1, k, htk⟩
    · have hcop : Nat.Coprime p₂ a :=
        (hP_prime p₂ hp₂).coprime_iff_not_dvd.mpr fun hdvd =>
          h2 ((ha_prime.dvd_iff_eq (hP_prime p₂ hp₂).ne_one).mp hdvd).symm
      have hdvd_t : p₂ ∣ a * t := ht ▸ (dvd_mul_left p₂ a).trans hp12
      exact ⟨p₂, hp₂, hcop.dvd_of_dvd_mul_left hdvd_t⟩
  · have hcop : Nat.Coprime p₁ a :=
      (hP_prime p₁ hp₁).coprime_iff_not_dvd.mpr fun hdvd =>
        h1 ((ha_prime.dvd_iff_eq (hP_prime p₁ hp₁).ne_one).mp hdvd).symm
    have hdvd_t : p₁ ∣ a * t := ht ▸ (dvd_mul_right p₁ p₂).trans hp12
    exact ⟨p₁, hp₁, hcop.dvd_of_dvd_mul_left hdvd_t⟩

private lemma maxP_two_factor_dvd {P : Finset ℕ} (hP_prime : ∀ q ∈ P, q.Prime)
    {n p₁ p₂ : ℕ} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hp12 : p₁ * p₂ ∣ n) :
    maxP P n * maxP P (n / maxP P n) ∣ n := by
  have ha_md := maxP_mem_dvd ⟨p₁, hp₁, (dvd_mul_right p₁ p₂).trans hp12⟩
  have hb_md := maxP_mem_dvd (exists_prime_dvd_div_maxP hP_prime hp₁ hp₂ hp12)
  set a := maxP P n
  have ha_pos : 0 < a := (hP_prime a ha_md.1).pos
  rcases ha_md.2 with ⟨t, ht⟩
  have hdiv : n / a = t := by rw [ht, Nat.mul_div_cancel_left t ha_pos]
  rw [hdiv] at hb_md ⊢
  rw [ht]
  exact mul_dvd_mul_left a hb_md.2

private lemma B4_good_bijection {P : Finset ℕ} (hP_prime : ∀ q ∈ P, q.Prime)
    (N : ℕ) (term : ℕ → ℂ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∃ a ∈ P, ∃ b ∈ P, a * b ∣ n), term n =
      ∑ p_abm ∈ (Finset.Icc 1 N).sigma (fun m =>
          (P ×ˢ P).filter (fun ab =>
            maxP P m ≤ ab.2 ∧ ab.2 ≤ ab.1 ∧ ab.2 ≤ N / (ab.1 * m))),
        term (p_abm.2.1 * p_abm.2.2 * p_abm.1) := by
  let R := (Finset.Icc 1 N).sigma fun m =>
    (P ×ˢ P).filter (fun ab => maxP P m ≤ ab.2 ∧ ab.2 ≤ ab.1 ∧ ab.2 ≤ N / (ab.1 * m))
  refine Finset.sum_bij (fun n _ =>
      let a := maxP P n
      let b := maxP P (n / a)
      ⟨n / (a * b), (a, b)⟩) ?_ ?_ ?_ ?_
  · intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hn_icc := Finset.mem_Icc.mp hnf.1
    rcases hnf.2 with ⟨p₁, hp₁, p₂, hp₂, hp12⟩
    have ha_md := maxP_mem_dvd ⟨p₁, hp₁, (dvd_mul_right p₁ p₂).trans hp12⟩
    have hb_md := maxP_mem_dvd (exists_prime_dvd_div_maxP hP_prime hp₁ hp₂ hp12)
    have hab_dvd := maxP_two_factor_dvd hP_prime hp₁ hp₂ hp12
    set a := maxP P n
    set b := maxP P (n / a)
    have ha_pos : 0 < a := (hP_prime a ha_md.1).pos
    have hb_pos : 0 < b := (hP_prime b hb_md.1).pos
    have hm_pos : 1 ≤ n / (a * b) :=
      Nat.div_pos (Nat.le_of_dvd hn_icc.1 hab_dvd) (Nat.mul_pos ha_pos hb_pos)
    have hm_le : n / (a * b) ≤ N := (Nat.div_le_self n (a * b)).trans hn_icc.2
    have hba : b ≤ a := maxP_le P n hb_md.1 (hb_md.2.trans (Nat.div_dvd_of_dvd ha_md.2))
    have hmb : maxP P (n / (a * b)) ≤ b := by
      refine Finset.sup_le fun q hq => ?_
      have hqf := Finset.mem_filter.mp hq
      have hq_div : q ∣ (n / a) / b := by rw [Nat.div_div_eq_div_mul]; exact hqf.2
      exact maxP_le P (n / a) hqf.1 (hq_div.trans (Nat.div_dvd_of_dvd hb_md.2))
    have hb_div : b ≤ N / (a * (n / (a * b))) := by
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos ha_pos hm_pos)]
      have hmul_eq : b * (a * (n / (a * b))) = a * b * (n / (a * b)) := by ring
      rw [hmul_eq, Nat.mul_div_cancel' hab_dvd]
      exact hn_icc.2
    simp only [R, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hm_pos, hm_le⟩, ⟨ha_md.1, hb_md.1⟩, hmb, hba, hb_div⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    rcases (Finset.mem_filter.mp hn₁).2 with ⟨p₁, hp₁, p₂, hp₂, hp12⟩
    rcases (Finset.mem_filter.mp hn₂).2 with ⟨q₁, hq₁, q₂, hq₂, hq12⟩
    have hdvd1 := maxP_two_factor_dvd hP_prime hp₁ hp₂ hp12
    have hdvd2 := maxP_two_factor_dvd hP_prime hq₁ hq₂ hq12
    simp only [Sigma.mk.inj_iff] at heq
    rcases heq with ⟨hm_eq, hab_eq⟩
    have hab_eq' : (maxP P n₁, maxP P (n₁ / maxP P n₁)) =
        (maxP P n₂, maxP P (n₂ / maxP P n₂)) := eq_of_heq hab_eq
    rcases Prod.mk.inj hab_eq' with ⟨ha_eq, hb_eq⟩
    have h1 := Nat.mul_div_cancel' hdvd1
    have h2 := Nat.mul_div_cancel' hdvd2
    rw [← h1, ← h2, hm_eq, hb_eq, ha_eq]
  · rintro ⟨m, ⟨a, b⟩⟩ hmem
    simp only [R, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_product] at hmem
    rcases hmem with ⟨⟨hm1, _⟩, ⟨haP, hbP⟩, hmb, hba, hb_div⟩
    have ha_pos : 0 < a := (hP_prime a haP).pos
    have hb_pos : 0 < b := (hP_prime b hbP).pos
    have habm_le : a * b * m ≤ N := by
      have h1 := (Nat.le_div_iff_mul_le (Nat.mul_pos ha_pos hm1)).mp hb_div
      nlinarith
    refine ⟨a * b * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), habm_le⟩, ⟨a, haP, b, hbP, ⟨m, rfl⟩⟩⟩, ?_⟩
    have ha_eq : maxP P (a * b * m) = a := maxP_mul_prime_eq hP_prime haP hbP hba hmb
    have hdiv_a : (a * b * m) / a = b * m := by
      rw [mul_assoc, Nat.mul_div_cancel_left (b * m) ha_pos]
    have hb_eq : maxP P ((a * b * m) / a) = b := by
      rw [hdiv_a]; exact maxP_mul_prime_eq' hP_prime hbP hmb
    have hdiv_ab : (a * b * m) / (a * b) = m :=
      Nat.mul_div_cancel_left m (Nat.mul_pos ha_pos hb_pos)
    simp only [Sigma.mk.inj_iff]
    refine ⟨?_, ?_⟩
    · rw [ha_eq, hb_eq, hdiv_ab]
    · rw [ha_eq, hb_eq]
  · intro n hn
    rcases (Finset.mem_filter.mp hn).2 with ⟨p₁, hp₁, p₂, hp₂, hp12⟩
    have hdvd := maxP_two_factor_dvd hP_prime hp₁ hp₂ hp12
    dsimp only
    rw [Nat.mul_div_cancel' hdvd]

private lemma B4_box_bound {p : ℕ} (hp : p.Prime)
    (hℓ : 250 ≤ Real.log (Real.log (p : ℝ)))
    {T : ℝ} (hT_nn : 0 ≤ T) (hT_hi : T < (p : ℝ))
    {v : ℕ} (hv : (v : ZMod p) ≠ 0)
    (P : Finset ℕ) (k_of : ℕ → ℕ)
    (hP_prop : ∀ q ∈ P, q.Prime ∧ 100 < q ∧ (q : ℝ) ≤ Real.exp ((Real.log p) ^ (0.90 : ℝ)) ∧
      (Real.log p) ^ (0.10 : ℝ) ≤ (k_of q : ℝ) ∧ (k_of q : ℝ) ≤ (Real.log p) ^ (0.31 : ℝ) ∧
      let X := (2 : ℝ) ^ ⌈Real.log (q : ℝ) / Real.log 2⌉₊
      X / 2 < (q : ℝ) ∧ (q : ℝ) ≤ X ∧
      Real.log p / (2 * (k_of q : ℝ) - 0.02) ≤ Real.log X ∧
      Real.log X ≤ Real.log p / (2 * (k_of q : ℝ) - 0.98))
    {qa qb : ℕ} (hqa : qa ∈ P) (hqb : qb ∈ P) :
    let m_box : ℕ → ℕ := fun q => ⌈Real.log (q : ℝ) / Real.log 2⌉₊
    let term : ℕ → ℂ := fun n =>
      Complex.exp (2 * Real.pi * Complex.I * (v : ℝ) * (((n : ZMod p)⁻¹).val : ℝ) / (p : ℝ))
    ‖∑ m ∈ Finset.Icc 1 ⌊T⌋₊,
      ∑ a ∈ P.filter (fun q => m_box q = m_box qa),
      ∑ b ∈ P.filter (fun q => m_box q = m_box qb),
        (if maxP P m ≤ b then (1 : ℂ) else 0) *
        (if b ≤ a then (1 : ℂ) else 0) *
        (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) *
        term (a * b * m)‖ ≤
      4 * T * (16 * (2 + Real.log (2 * p + 1)) ^ 2 *
        Real.exp (-(Real.log (p : ℝ)) ^ (0.07 : ℝ) / 1600)) := by
  intro m_box term
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  set x := Real.log (p : ℝ)
  set Δ := Real.exp (-x ^ (0.07 : ℝ) / 1600)
  have hΔ_pos : 0 < Δ := Real.exp_pos _
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hx_ge : Real.exp 250 ≤ x := by
    have : x = Real.exp (Real.log x) :=
      (Real.exp_log (Real.log_pos (by exact_mod_cast hp.one_lt))).symm
    rw [this]; exact Real.exp_le_exp.mpr hℓ
  set X := (2 : ℝ) ^ m_box qa
  set Y := (2 : ℝ) ^ m_box qb
  have hX_pos : 0 < X := by positivity
  have hY_pos : 0 < Y := by positivity
  let A := P.filter (fun q => m_box q = m_box qa)
  let B := P.filter (fun q => m_box q = m_box qb)
  have hP_lt_p : ∀ q ∈ P, q.Prime ∧ q < p := by
    intro q hq
    refine ⟨(hP_prop q hq).1, ?_⟩
    have h90 := (hP_prop q hq).2.2.1
    have hx90 : x ^ (0.90 : ℝ) < x := by
      have h1 : 1 < x := by linarith [Real.add_one_le_exp (250 : ℝ), hx_ge]
      exact Real.rpow_lt_self_of_one_lt h1 (by norm_num)
    have hq_lt : (q : ℝ) < p :=
      h90.trans_lt ((Real.exp_lt_exp.mpr hx90).trans_eq (Real.exp_log hp_pos))
    exact_mod_cast hq_lt
  have hA_p : ∀ a ∈ A, a.Prime ∧ a < p := fun a ha => hP_lt_p a (Finset.mem_filter.mp ha).1
  have hB_p : ∀ b ∈ B, b.Prime ∧ b < p := fun b hb => hP_lt_p b (Finset.mem_filter.mp hb).1
  have hA_box : ∀ a ∈ A, X / 2 < (a : ℝ) ∧ (a : ℝ) ≤ X := by
    intro a ha
    have haF := Finset.mem_filter.mp ha
    have hdy := (hP_prop a haF.1).2.2.2.2.2
    dsimp only at hdy
    have hX_eq : (2 : ℝ) ^ m_box a = X := by rw [haF.2]
    rw [hX_eq] at hdy
    exact ⟨hdy.1, hdy.2.1⟩
  have hB_box : ∀ b ∈ B, Y / 2 < (b : ℝ) ∧ (b : ℝ) ≤ Y := by
    intro b hb
    have hbF := Finset.mem_filter.mp hb
    have hdy := (hP_prop b hbF.1).2.2.2.2.2
    dsimp only at hdy
    have hY_eq : (2 : ℝ) ^ m_box b = Y := by rw [hbF.2]
    rw [hY_eq] at hdy
    exact ⟨hdy.1, hdy.2.1⟩
  have hqa_prop := hP_prop qa hqa
  have hqb_prop := hP_prop qb hqb
  let M_mod : ℕ := 2 * p + 1
  have : NeZero M_mod := ⟨by omega⟩
  let M_filt := (Finset.Icc 1 ⌊T⌋₊).filter (fun (m : ℕ) => (m : ℝ) < 4 * T / (X * Y))
  have hzero_out : ∀ m ∈ Finset.Icc 1 ⌊T⌋₊, m ∉ M_filt →
      ∑ a ∈ A, ∑ b ∈ B,
        (if maxP P m ≤ b then (1 : ℂ) else 0) *
        (if b ≤ a then (1 : ℂ) else 0) *
        (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) *
        term (a * b * m) = 0 := by
    intro m hm hm_not
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    by_cases hle : b ≤ ⌊T⌋₊ / (a * m)
    · exfalso
      apply hm_not
      refine Finset.mem_filter.mpr ⟨hm, ?_⟩
      have ha_pos : 0 < a := (hA_p a ha).1.pos
      have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
      have hmul : b * (a * m) ≤ ⌊T⌋₊ :=
        (Nat.le_div_iff_mul_le (Nat.mul_pos ha_pos hm_pos)).mp hle
      have hmulR : (a : ℝ) * b * m ≤ T := by
        have : ((b * (a * m) : ℕ) : ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast hmul
        push_cast at this
        nlinarith [Nat.floor_le hT_nn]
      have ha_gt := (hA_box a ha).1
      have hb_gt := (hB_box b hb).1
      have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      rw [lt_div_iff₀ (mul_pos hX_pos hY_pos)]
      have h1 : (X / 2) * (Y / 2) < (a : ℝ) * b :=
        mul_lt_mul'' ha_gt hb_gt (by positivity) (by positivity)
      have h2 : (X / 2) * (Y / 2) * (m : ℝ) < (a : ℝ) * b * m :=
        mul_lt_mul_of_pos_right h1 hm_posR
      linarith
    · simp [hle]
  have hsum_filt : ∑ m ∈ Finset.Icc 1 ⌊T⌋₊,
        ∑ a ∈ A, ∑ b ∈ B,
          (if maxP P m ≤ b then (1 : ℂ) else 0) *
          (if b ≤ a then (1 : ℂ) else 0) *
          (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) *
          term (a * b * m) =
      ∑ m ∈ M_filt,
        ∑ a ∈ A, ∑ b ∈ B,
          (if maxP P m ≤ b then (1 : ℂ) else 0) *
          (if b ≤ a then (1 : ℂ) else 0) *
          (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) *
          term (a * b * m) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊T⌋₊)
      (fun (m : ℕ) => (m : ℝ) < 4 * T / (X * Y))]
    have h0 : ∑ m ∈ (Finset.Icc 1 ⌊T⌋₊).filter (fun (m : ℕ) => ¬ (m : ℝ) < 4 * T / (X * Y)),
        ∑ a ∈ A, ∑ b ∈ B,
          (if maxP P m ≤ b then (1 : ℂ) else 0) *
          (if b ≤ a then (1 : ℂ) else 0) *
          (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) *
          term (a * b * m) = 0 := by
      refine Finset.sum_eq_zero fun m hm => hzero_out m (Finset.mem_filter.mp hm).1 ?_
      intro hm'; exact (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hm').2
    rw [h0, add_zero]
  rw [hsum_filt]
  have hm_bound : ∀ m ∈ M_filt,
      ‖∑ a ∈ A, ∑ b ∈ B,
        (if maxP P m ≤ b then (1 : ℂ) else 0) *
        (if b ≤ a then (1 : ℂ) else 0) *
        (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) *
        term (a * b * m)‖ ≤
        16 * (2 + Real.log (2 * p + 1)) ^ 2 * (X * Y * Δ) := by
    intro m hm
    have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hm_lt_p : m < p := by
      have : (m : ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast hm_icc.2
      exact_mod_cast (this.trans (Nat.floor_le hT_nn)).trans_lt hT_hi
    have hm_ne0 : (m : ZMod p) ≠ 0 := by
      intro h0
      have := congrArg ZMod.val h0
      rw [ZMod.val_cast_of_lt hm_lt_p, ZMod.val_zero] at this
      omega
    let t : ZMod p := (v : ZMod p) * (m : ZMod p)⁻¹
    have ht_ne0 : t ≠ 0 := mul_ne_zero hv (inv_ne_zero hm_ne0)
    have hB2 : ∀ A' ⊆ A, ∀ B' ⊆ B,
        ‖∑ a ∈ A', ∑ b ∈ B', ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹)‖ ≤
          X * Y * Δ := by
      intro A' hA' B' hB'
      exact B2_bound p (k_of qa) (k_of qb) hp hℓ
        hqa_prop.2.2.2.1 hqa_prop.2.2.2.2.1
        hqb_prop.2.2.2.1 hqb_prop.2.2.2.2.1
        X Y hX_pos hY_pos
        hqa_prop.2.2.2.2.2.2.2.1 hqa_prop.2.2.2.2.2.2.2.2
        hqb_prop.2.2.2.2.2.2.2.1 hqb_prop.2.2.2.2.2.2.2.2
        A' B'
        (fun a ha => ⟨(hA_p a (hA' ha)).1, (hA_box a (hA' ha)).1, (hA_box a (hA' ha)).2⟩)
        (fun b hb => ⟨(hB_p b (hB' hb)).1, (hB_box b (hB' hb)).1, (hB_box b (hB' hb)).2⟩)
        t ht_ne0
    have hterm_eq : ∀ a ∈ A, ∀ b ∈ B,
        term (a * b * m) = ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹) := by
      intro a ha b hb
      have hm_inv : ((a * b * m : ℕ) : ZMod p)⁻¹ =
          (m : ZMod p)⁻¹ * ((a : ZMod p) * (b : ZMod p))⁻¹ := by
        push_cast; rw [mul_inv, mul_comm]
      have hcast : term (a * b * m) = ep p ((v : ZMod p) * ((a * b * m : ℕ) : ZMod p)⁻¹) := by
        dsimp [term]; rw [ep_mul_nat_val]; simp only [Complex.ofReal_natCast]
      rw [hcast]
      congr 1
      rw [hm_inv]; dsimp [t]; ring
    let c1 : ZMod M_mod → ℕ → ℂ := fun k₁ a =>
      (1 / (M_mod : ℂ)) * ∑ j ∈ Finset.Icc 0 a, ep M_mod (-k₁ * (j : ZMod M_mod))
    let c2 : ZMod M_mod → ℕ → ℂ := fun k₂ a =>
      (1 / (M_mod : ℂ)) * ∑ j ∈ Finset.Icc 0 (⌊T⌋₊ / (a * m)), ep M_mod (-k₂ * (j : ZMod M_mod))
    have hfour : ∀ a ∈ A, ∀ b ∈ B,
        (if maxP P m ≤ b then (1 : ℂ) else 0) *
        (if b ≤ a then (1 : ℂ) else 0) *
        (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) * term (a * b * m) =
        ∑ k₁ : ZMod M_mod, ∑ k₂ : ZMod M_mod,
          (c1 k₁ a * c2 k₂ a) *
          ((if maxP P m ≤ b then (1 : ℂ) else 0) *
            ep M_mod ((k₁ + k₂) * (b : ZMod M_mod))) *
          ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹) := by
      intro a ha b hb
      have ha_lt := (hA_p a ha).2
      have hb_lt := (hB_p b hb).2
      have hdiv_lt : ⌊T⌋₊ / (a * m) < M_mod := by
        have hT_lt : ⌊T⌋₊ < p := by
          have : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT_nn
          exact_mod_cast this.trans_lt hT_hi
        exact (Nat.div_le_self _ _).trans_lt (hT_lt.trans (by omega))
      have hf1 : (if b ≤ a then (1 : ℂ) else 0) =
          ∑ k₁ : ZMod M_mod, c1 k₁ a * ep M_mod (k₁ * (b : ZMod M_mod)) :=
        cmp_fourier_expansion (M := M_mod) b a (hb_lt.trans (by omega)) (ha_lt.trans (by omega))
      have hf2 : (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) =
          ∑ k₂ : ZMod M_mod, c2 k₂ a * ep M_mod (k₂ * (b : ZMod M_mod)) :=
        cmp_fourier_expansion (M := M_mod) b (⌊T⌋₊ / (a * m)) (hb_lt.trans (by omega)) hdiv_lt
      rw [hf1, hf2, hterm_eq a ha b hb]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      have hep_sum : ep M_mod (k₁ * (b : ZMod M_mod)) * ep M_mod (k₂ * (b : ZMod M_mod)) =
          ep M_mod ((k₁ + k₂) * (b : ZMod M_mod)) := by
        rw [← ep_add]; congr 2; ring
      calc (if maxP P m ≤ b then (1 : ℂ) else 0) *
            (c1 k₁ a * ep M_mod (k₁ * (b : ZMod M_mod))) *
            (c2 k₂ a * ep M_mod (k₂ * (b : ZMod M_mod))) *
            ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹)
          = c1 k₁ a * c2 k₂ a *
            ((if maxP P m ≤ b then (1 : ℂ) else 0) *
              (ep M_mod (k₁ * (b : ZMod M_mod)) * ep M_mod (k₂ * (b : ZMod M_mod)))) *
            ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹) := by ring
        _ = _ := by rw [hep_sum]
    have hswap : ∑ a ∈ A, ∑ b ∈ B,
          (if maxP P m ≤ b then (1 : ℂ) else 0) *
          (if b ≤ a then (1 : ℂ) else 0) *
          (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) * term (a * b * m) =
        ∑ k₁ : ZMod M_mod, ∑ k₂ : ZMod M_mod,
          ∑ a ∈ A, ∑ b ∈ B,
            (c1 k₁ a * c2 k₂ a) *
            ((if maxP P m ≤ b then (1 : ℂ) else 0) *
              ep M_mod ((k₁ + k₂) * (b : ZMod M_mod))) *
            ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹) := by
      rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hfour a ha b hb]
      calc ∑ a ∈ A, ∑ b ∈ B, ∑ k₁ : ZMod M_mod, ∑ k₂ : ZMod M_mod,
              (c1 k₁ a * c2 k₂ a) *
              ((if maxP P m ≤ b then (1 : ℂ) else 0) *
                ep M_mod ((k₁ + k₂) * (b : ZMod M_mod))) *
              ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹)
          = ∑ a ∈ A, ∑ k₁ : ZMod M_mod, ∑ b ∈ B, ∑ k₂ : ZMod M_mod,
              (c1 k₁ a * c2 k₂ a) *
              ((if maxP P m ≤ b then (1 : ℂ) else 0) *
                ep M_mod ((k₁ + k₂) * (b : ZMod M_mod))) *
              ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k₁ : ZMod M_mod, ∑ a ∈ A, ∑ b ∈ B, ∑ k₂ : ZMod M_mod,
              (c1 k₁ a * c2 k₂ a) *
              ((if maxP P m ≤ b then (1 : ℂ) else 0) *
                ep M_mod ((k₁ + k₂) * (b : ZMod M_mod))) *
              ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹) := Finset.sum_comm
        _ = ∑ k₁ : ZMod M_mod, ∑ a ∈ A, ∑ k₂ : ZMod M_mod, ∑ b ∈ B,
              (c1 k₁ a * c2 k₂ a) *
              ((if maxP P m ≤ b then (1 : ℂ) else 0) *
                ep M_mod ((k₁ + k₂) * (b : ZMod M_mod))) *
              ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    let w_M : ZMod M_mod → ℝ := fun k =>
      if k = 0 then (1 : ℝ) else 1 / (2 * (min (k.val : ℝ) ((M_mod : ℝ) - k.val)))
    have hw_M_pos : ∀ k : ZMod M_mod, 0 < w_M k := by
      intro k
      by_cases hk : k = 0
      · simp [w_M, hk]
      · dsimp only [w_M]; rw [ite_eq_right hk]
        have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h0 => hk ((ZMod.val_eq_zero k).mp h0))
        have hk_lt : k.val < M_mod := ZMod.val_lt k
        have hmin : 0 < min (k.val : ℝ) ((M_mod : ℝ) - k.val) :=
          lt_min (by exact_mod_cast hk_pos) (sub_pos.mpr (by exact_mod_cast hk_lt))
        positivity
    have hterm_b : ∀ k₁ k₂ : ZMod M_mod,
        ‖∑ a ∈ A, ∑ b ∈ B,
          (c1 k₁ a * c2 k₂ a) *
          ((if maxP P m ≤ b then (1 : ℂ) else 0) *
            ep M_mod ((k₁ + k₂) * (b : ZMod M_mod))) *
          ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹)‖ ≤
          w_M k₁ * w_M k₂ * (16 * (X * Y * Δ)) := by
      intro k₁ k₂
      have hw12_pos : 0 < w_M k₁ * w_M k₂ := mul_pos (hw_M_pos k₁) (hw_M_pos k₂)
      let α : ℕ → ℂ := fun a => (c1 k₁ a * c2 k₂ a) / ((w_M k₁ * w_M k₂ : ℝ) : ℂ)
      let β : ℕ → ℂ := fun b =>
        (if maxP P m ≤ b then (1 : ℂ) else 0) * ep M_mod ((k₁ + k₂) * (b : ZMod M_mod))
      have hα : ∀ a ∈ A, ‖α a‖ ≤ 1 := by
        intro a ha
        have ha_lt := (hA_p a ha).2
        have hdiv_lt : ⌊T⌋₊ / (a * m) < M_mod := by
          have hT_lt : ⌊T⌋₊ < p := by
            have : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT_nn
            exact_mod_cast this.trans_lt hT_hi
          exact (Nat.div_le_self _ _).trans_lt (hT_lt.trans (by omega))
        have hc1_le := cmp_fourier_coeff_le (M := M_mod) a (ha_lt.trans (by omega)) k₁
        have hc2_le := cmp_fourier_coeff_le (M := M_mod) (⌊T⌋₊ / (a * m)) hdiv_lt k₂
        dsimp [α]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw12_pos.le,
          div_le_one hw12_pos, norm_mul]
        exact mul_le_mul hc1_le hc2_le (norm_nonneg _) (hw_M_pos k₁).le
      have hβ : ∀ b ∈ B, ‖β b‖ ≤ 1 := by
        intro b _
        dsimp [β]
        rw [norm_mul, ep_norm, mul_one]
        split_ifs <;> simp
      have hbil := bilinear_level_set_bound
        (fun a b => ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹))
        (by positivity) hB2 α β hα hβ
      have hfact : ∑ a ∈ A, ∑ b ∈ B,
            (c1 k₁ a * c2 k₂ a) *
            ((if maxP P m ≤ b then (1 : ℂ) else 0) *
              ep M_mod ((k₁ + k₂) * (b : ZMod M_mod))) *
            ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹) =
          ((w_M k₁ * w_M k₂ : ℝ) : ℂ) * ∑ a ∈ A, ∑ b ∈ B,
            α a * β b * ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        dsimp [α, β]
        have hw_ne : ((w_M k₁ * w_M k₂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw12_pos.ne'
        field_simp [hw_ne]
      rw [hfact, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw12_pos.le]
      exact mul_le_mul_of_nonneg_left hbil hw12_pos.le
    calc ‖∑ k₁ : ZMod M_mod, ∑ k₂ : ZMod M_mod,
            ∑ a ∈ A, ∑ b ∈ B,
              (c1 k₁ a * c2 k₂ a) *
              ((if maxP P m ≤ b then (1 : ℂ) else 0) *
                ep M_mod ((k₁ + k₂) * (b : ZMod M_mod))) *
              ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹)‖
        ≤ ∑ k₁ : ZMod M_mod, ‖∑ k₂ : ZMod M_mod,
            ∑ a ∈ A, ∑ b ∈ B,
              (c1 k₁ a * c2 k₂ a) *
              ((if maxP P m ≤ b then (1 : ℂ) else 0) *
                ep M_mod ((k₁ + k₂) * (b : ZMod M_mod))) *
              ep p (t * ((a : ZMod p) * (b : ZMod p))⁻¹)‖ := norm_sum_le _ _
      _ ≤ ∑ k₁ : ZMod M_mod, ∑ k₂ : ZMod M_mod,
            w_M k₁ * w_M k₂ * (16 * (X * Y * Δ)) := by
          refine Finset.sum_le_sum fun k₁ _ => (norm_sum_le _ _).trans ?_
          exact Finset.sum_le_sum fun k₂ _ => hterm_b k₁ k₂
      _ = (∑ k₁ : ZMod M_mod, w_M k₁) * (∑ k₂ : ZMod M_mod, w_M k₂) * (16 * (X * Y * Δ)) := by
          have h1 : ∑ k₁ : ZMod M_mod, ∑ k₂ : ZMod M_mod, w_M k₁ * w_M k₂ =
              (∑ k₁ : ZMod M_mod, w_M k₁) * (∑ k₂ : ZMod M_mod, w_M k₂) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => by rw [Finset.mul_sum]
          simp_rw [← Finset.sum_mul]
          rw [h1]
      _ ≤ (2 + Real.log (2 * p + 1)) ^ 2 * (16 * (X * Y * Δ)) := by
          have hwsum := cmp_weight_sum_le (M := M_mod)
          have hnn : 0 ≤ ∑ k : ZMod M_mod, w_M k :=
            Finset.sum_nonneg fun k _ => (hw_M_pos k).le
          have hsq : (∑ k : ZMod M_mod, w_M k) ^ 2 ≤ (2 + Real.log (2 * p + 1)) ^ 2 := by
            have hcast : ((M_mod : ℕ) : ℝ) = 2 * (p : ℝ) + 1 := by push_cast [M_mod]; ring
            have hwsum' : ∑ k : ZMod M_mod, w_M k ≤ 2 + Real.log (2 * (p : ℝ) + 1) := by
              simpa only [w_M, ← hcast] using hwsum
            exact pow_le_pow_left₀ hnn hwsum' 2
          rw [← sq]
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = 16 * (2 + Real.log (2 * p + 1)) ^ 2 * (X * Y * Δ) := by ring
  have hM_filt_card : (M_filt.card : ℝ) ≤ 4 * T / (X * Y) := by
    have hsub : M_filt ⊆ Finset.Icc 1 ⌊4 * T / (X * Y)⌋₊ := by
      intro m hm
      have hf := Finset.mem_filter.mp hm
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hf.1).1, Nat.le_floor hf.2.le⟩
    have h1 : (M_filt.card : ℝ) ≤ ⌊4 * T / (X * Y)⌋₊ := by
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      exact_mod_cast hle
    exact h1.trans (Nat.floor_le (by positivity))
  calc ‖∑ m ∈ M_filt, ∑ a ∈ A, ∑ b ∈ B,
          (if maxP P m ≤ b then (1 : ℂ) else 0) *
          (if b ≤ a then (1 : ℂ) else 0) *
          (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) *
          term (a * b * m)‖
      ≤ ∑ m ∈ M_filt, ‖∑ a ∈ A, ∑ b ∈ B,
          (if maxP P m ≤ b then (1 : ℂ) else 0) *
          (if b ≤ a then (1 : ℂ) else 0) *
          (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) *
          term (a * b * m)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ M_filt, (16 * (2 + Real.log (2 * p + 1)) ^ 2 * (X * Y * Δ)) :=
        Finset.sum_le_sum hm_bound
    _ = (M_filt.card : ℝ) * (16 * (2 + Real.log (2 * p + 1)) ^ 2 * (X * Y * Δ)) := by simp
    _ ≤ (4 * T / (X * Y)) * (16 * (2 + Real.log (2 * p + 1)) ^ 2 * (X * Y * Δ)) :=
        mul_le_mul_of_nonneg_right hM_filt_card (by positivity)
    _ = 4 * T * (16 * (2 + Real.log (2 * p + 1)) ^ 2 * Δ) := by
        field_simp [hX_pos.ne', hY_pos.ne']

private lemma B4_tail_num {x T lam : ℝ} {P_card m_ce : ℕ}
    (hx_pos : 0 < x)
    (hℓ : 250 ≤ Real.log x)
    (hT_lo : Real.exp (x / (1000 * (Real.log x) ^ 2)) ≤ T)
    (hlam_lo : 4 * Real.log (Real.log x) + 2 ≤ lam)
    (hlam_hi : lam ≤ 4 * Real.log (Real.log x) + 2.01)
    (hm_ce_le : (2 * (m_ce : ℝ) + 1) ≤ 32 * Real.log (Real.log x) + 20)
    (hP_card : (P_card : ℝ) ≤ Real.exp (x ^ (0.90 : ℝ))) :
    (1 + lam) * T * (Real.exp (-lam) + Real.exp (-2 * lam)) +
      (1 + (P_card : ℝ)) ^ (2 * m_ce + 1) +
      2304 * x ^ 4 * T * Real.exp (-x ^ (0.07 : ℝ) / 1600) ≤
      (3 / 4) * ((1 + Real.log (Real.log x)) / (Real.log x) ^ 4) * T := by
  set ℓ := Real.log x
  set g := x / (1000 * ℓ ^ 2)
  set Δ := Real.exp (-x ^ (0.07 : ℝ) / 1600)
  have hℓ_pos : 0 < ℓ := by linarith
  have hΔ_pos : 0 < Δ := Real.exp_pos _
  have hx_ge : Real.exp 250 ≤ x := by
    rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr hℓ
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos g) hT_lo
  have hT_nn : 0 ≤ T := hT_pos.le
  have h1pP : (1 + (P_card : ℝ)) ≤ Real.exp (2 * x ^ (0.90 : ℝ)) := by
    have hexp_ge2 : 2 ≤ Real.exp (x ^ (0.90 : ℝ)) := by
      have : 1 ≤ x ^ (0.90 : ℝ) := Real.one_le_rpow
        (by linarith [Real.add_one_le_exp (250 : ℝ), hx_ge]) (by norm_num)
      calc (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        _ ≤ Real.exp (x ^ (0.90 : ℝ)) := Real.exp_le_exp.mpr this
    calc (1 + (P_card : ℝ)) ≤ 2 * Real.exp (x ^ (0.90 : ℝ)) := by linarith
      _ ≤ Real.exp (x ^ (0.90 : ℝ)) * Real.exp (x ^ (0.90 : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp_ge2 (Real.exp_pos _).le
      _ = Real.exp (2 * x ^ (0.90 : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hfloor_err : (1 + (P_card : ℝ)) ^ (2 * m_ce + 1) ≤ T / ℓ ^ 5 := by
    have hexp_pow : (1 + (P_card : ℝ)) ^ (2 * m_ce + 1) ≤
        Real.exp ((2 * (m_ce : ℝ) + 1) * (2 * x ^ (0.90 : ℝ))) := by
      calc (1 + (P_card : ℝ)) ^ (2 * m_ce + 1)
          ≤ (Real.exp (2 * x ^ (0.90 : ℝ))) ^ (2 * m_ce + 1) :=
            pow_le_pow_left₀ (by positivity) h1pP _
        _ = Real.exp ((2 * (m_ce : ℝ) + 1) * (2 * x ^ (0.90 : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hgt1 := exp_010_gt hℓ
    have hx010 : x ^ (0.10 : ℝ) = Real.exp (0.10 * ℓ) := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
    have hlog_bd : (2 * (m_ce : ℝ) + 1) * (2 * x ^ (0.90 : ℝ)) ≤ g / 2 := by
      have h70 : (2 * (m_ce : ℝ) + 1) * 2 ≤ 70 * Real.log ℓ + 50 := by linarith
      have hx_eq : x = x ^ (0.10 : ℝ) * x ^ (0.90 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hmul : (2 * (m_ce : ℝ) + 1) * 2 * (2000 * ℓ ^ 2) < x ^ (0.10 : ℝ) := by
        rw [hx010]
        nlinarith [hgt1]
      have hmul2 : (2 * (m_ce : ℝ) + 1) * 2 * (2000 * ℓ ^ 2) * x ^ (0.90 : ℝ) ≤
          x ^ (0.10 : ℝ) * x ^ (0.90 : ℝ) :=
        mul_le_mul_of_nonneg_right hmul.le (Real.rpow_nonneg hx_pos.le _)
      rw [← hx_eq] at hmul2
      have hden_pos : 0 < 2000 * ℓ ^ 2 := by positivity
      rw [show g / 2 = x / (2000 * ℓ ^ 2) by simp [g]; ring, le_div_iff₀ hden_pos]
      calc (2 * (m_ce : ℝ) + 1) * (2 * x ^ (0.90 : ℝ)) * (2000 * ℓ ^ 2)
          = (2 * (m_ce : ℝ) + 1) * 2 * (2000 * ℓ ^ 2) * x ^ (0.90 : ℝ) := by ring
        _ ≤ x := hmul2
    have hg2_gt : 5 * Real.log ℓ ≤ g / 2 := by
      have hx010_ge : 2000 * ℓ ^ 2 * (5 * Real.log ℓ) ≤ x := by
        have h90_ge : 1 ≤ x ^ (0.90 : ℝ) := Real.one_le_rpow
          (by linarith [Real.add_one_le_exp (250 : ℝ), hx_ge]) (by norm_num)
        have hlog_le : 5 * Real.log ℓ ≤ 70 * Real.log ℓ + 50 := by
          have : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
          linarith
        have hx_eq : x = x ^ (0.10 : ℝ) * x ^ (0.90 : ℝ) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        rw [hx_eq]
        calc 2000 * ℓ ^ 2 * (5 * Real.log ℓ)
            ≤ 2000 * ℓ ^ 2 * (70 * Real.log ℓ + 50) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ ≤ x ^ (0.10 : ℝ) := by rw [hx010]; exact hgt1.le
          _ ≤ x ^ (0.10 : ℝ) * x ^ (0.90 : ℝ) := le_mul_of_one_le_right (by positivity) h90_ge
      rw [show g / 2 = x / (2000 * ℓ ^ 2) by simp [g]; ring, le_div_iff₀ (by positivity)]
      linarith
    have hT_ge_exp : Real.exp (g / 2) * Real.exp (g / 2) ≤ T := by
      rw [← Real.exp_add, show g / 2 + g / 2 = g by ring]
      exact hT_lo
    have hℓ5_le : ℓ ^ 5 ≤ Real.exp (g / 2) := by
      have : ℓ ^ 5 = Real.exp (5 * Real.log ℓ) := by
        rw [show (5 : ℝ) * Real.log ℓ = ((5 : ℕ) : ℝ) * Real.log ℓ by norm_num,
          Real.exp_nat_mul, Real.exp_log hℓ_pos]
      rw [this]
      exact Real.exp_le_exp.mpr hg2_gt
    calc (1 + (P_card : ℝ)) ^ (2 * m_ce + 1)
        ≤ Real.exp ((2 * (m_ce : ℝ) + 1) * (2 * x ^ (0.90 : ℝ))) := hexp_pow
      _ ≤ Real.exp (g / 2) := Real.exp_le_exp.mpr hlog_bd
      _ ≤ T / ℓ ^ 5 := by
          rw [le_div_iff₀ (by positivity)]
          exact (mul_le_mul_of_nonneg_left hℓ5_le (Real.exp_pos _).le).trans hT_ge_exp
  have hbox_err : 2304 * x ^ 4 * T * Δ ≤ T / ℓ ^ 5 := by
    have hgt2 := exp_007_gt hℓ
    have hx007 : x ^ (0.07 : ℝ) = Real.exp (0.07 * ℓ) := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
    have h10ℓ : 10 * ℓ ≤ x ^ (0.07 : ℝ) / 1600 := by
      rw [hx007]; linarith
    have hlog2304 : Real.log 2304 + 4 * ℓ + 5 * Real.log ℓ ≤ 10 * ℓ := by
      have h1 : Real.log 2304 ≤ 8 := by
        rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
        have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have he8 : (2.718 : ℝ) ^ 8 ≤ Real.exp 8 := by
          calc (2.718 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) he1 8
            _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
        linarith [show (2304 : ℝ) ≤ (2.718 : ℝ) ^ 8 by norm_num]
      have hlog_le_ℓ : Real.log ℓ ≤ ℓ := by linarith [Real.log_le_sub_one_of_pos hℓ_pos]
      linarith
    have hprod_le : 2304 * x ^ 4 * ℓ ^ 5 * Δ ≤ 1 := by
      have hpos : 0 < 2304 * x ^ 4 * ℓ ^ 5 * Δ := by positivity
      rw [← Real.exp_log hpos]
      calc Real.exp (Real.log (2304 * x ^ 4 * ℓ ^ 5 * Δ))
          ≤ Real.exp 0 := by
            refine Real.exp_le_exp.mpr ?_
            rw [Real.log_mul (by positivity) hΔ_pos.ne',
              Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
              Real.log_pow, Real.log_pow, Real.log_exp]
            push_cast
            have : Real.log x = ℓ := rfl
            linarith
        _ = 1 := Real.exp_zero
    calc 2304 * x ^ 4 * T * Δ
        = (2304 * x ^ 4 * ℓ ^ 5 * Δ) * (T / ℓ ^ 5) := by field_simp [hℓ_pos.ne']
      _ ≤ 1 * (T / ℓ ^ 5) := mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = T / ℓ ^ 5 := one_mul _
  have hexp_lam : Real.exp (-lam) ≤ 1 / (7 * ℓ ^ 4) := by
    have h2 : Real.exp (-lam) ≤ Real.exp (-(4 * Real.log ℓ + 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-(4 * Real.log ℓ + 2)) = Real.exp (-2) / ℓ ^ 4 := by
      have h4 : Real.exp (4 * Real.log ℓ) = ℓ ^ 4 := by
        rw [show (4 : ℝ) * Real.log ℓ = ((4 : ℕ) : ℝ) * Real.log ℓ by norm_num,
          Real.exp_nat_mul, Real.exp_log hℓ_pos]
      rw [show -(4 * Real.log ℓ + 2) = -2 + -(4 * Real.log ℓ) by ring, Real.exp_add,
        Real.exp_neg (4 * Real.log ℓ), h4, div_eq_mul_inv]
    have he2 : Real.exp (-2 : ℝ) ≤ 1 / 7 := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 2) (by norm_num)]
      have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have he2' : (2.718 : ℝ) ^ 2 ≤ Real.exp 2 := by
        calc (2.718 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith [show (7 : ℝ) ≤ (2.718 : ℝ) ^ 2 by norm_num]
    rw [h3] at h2
    calc Real.exp (-lam) ≤ Real.exp (-2) / ℓ ^ 4 := h2
      _ ≤ (1 / 7) / ℓ ^ 4 := div_le_div_of_nonneg_right he2 (by positivity)
      _ = 1 / (7 * ℓ ^ 4) := by ring
  have hexp_2lam : Real.exp (-2 * lam) ≤ (1 / 10) * Real.exp (-lam) := by
    have h1 : Real.exp (-2 * lam) = Real.exp (-lam) * Real.exp (-lam) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-lam) ≤ 1 / 10 := by
      have hℓ4 : (1 : ℝ) ≤ ℓ ^ 4 := one_le_pow₀ (by linarith)
      have : 7 * ℓ ^ 4 ≥ 10 := by
        have : (250 : ℝ) ^ 4 ≤ ℓ ^ 4 := pow_le_pow_left₀ (by norm_num) hℓ 4
        linarith [show (10 : ℝ) ≤ 7 * (250 : ℝ) ^ 4 by norm_num]
      exact hexp_lam.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) this)
    rw [h1]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hmain_num : (1 + lam) * (Real.exp (-lam) + Real.exp (-2 * lam)) + 2 / ℓ ^ 5 ≤
      (3 / 4) * ((1 + Real.log ℓ) / ℓ ^ 4) := by
    have hsum1 : Real.exp (-lam) + Real.exp (-2 * lam) ≤ 1.1 / (7 * ℓ ^ 4) := by
      have h11 : (1.1 : ℝ) * (1 / (7 * ℓ ^ 4)) = 1.1 / (7 * ℓ ^ 4) := by ring
      linarith
    have h1lam : 1 + lam ≤ 4 * Real.log ℓ + 3.01 := by linarith
    have hlog_ge5 : 5 ≤ Real.log ℓ := by
      have : Real.exp 5 ≤ ℓ := by
        have h5 : Real.exp 5 ≤ (2.719 : ℝ) ^ 5 := by
          rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 5
        linarith [show (2.719 : ℝ) ^ 5 ≤ 250 by norm_num]
      calc (5 : ℝ) = Real.log (Real.exp 5) := (Real.log_exp 5).symm
        _ ≤ Real.log ℓ := Real.log_le_log (Real.exp_pos 5) this
    have hmul : (1 + lam) * (Real.exp (-lam) + Real.exp (-2 * lam)) ≤
        (4 * Real.log ℓ + 3.01) * (1.1 / (7 * ℓ ^ 4)) :=
      mul_le_mul h1lam hsum1 (by positivity) (by linarith)
    have h2ℓ5 : 2 / ℓ ^ 5 ≤ 0.008 / ℓ ^ 4 := by
      have : 2 ≤ 0.008 * ℓ := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : ℓ ^ 5 = ℓ * ℓ ^ 4 := by ring
      rw [h5]
      nlinarith [pow_pos hℓ_pos 4]
    have hcomb : (1 + lam) * (Real.exp (-lam) + Real.exp (-2 * lam)) + 2 / ℓ ^ 5 ≤
        ((4 * Real.log ℓ + 3.01) * (1.1 / 7) + 0.008) / ℓ ^ 4 := by
      have heq : (4 * Real.log ℓ + 3.01) * (1.1 / (7 * ℓ ^ 4)) =
          (4 * Real.log ℓ + 3.01) * (1.1 / 7) / ℓ ^ 4 := by ring
      rw [add_div]
      linarith
    refine hcomb.trans ?_
    rw [show (3 / 4 : ℝ) * ((1 + Real.log ℓ) / ℓ ^ 4) =
        ((3 / 4) * (1 + Real.log ℓ)) / ℓ ^ 4 by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  calc (1 + lam) * T * (Real.exp (-lam) + Real.exp (-2 * lam)) +
        (1 + (P_card : ℝ)) ^ (2 * m_ce + 1) + 2304 * x ^ 4 * T * Δ
      ≤ (1 + lam) * T * (Real.exp (-lam) + Real.exp (-2 * lam)) + T / ℓ ^ 5 + T / ℓ ^ 5 := by
        linarith [hfloor_err, hbox_err]
    _ = ((1 + lam) * (Real.exp (-lam) + Real.exp (-2 * lam)) + 2 / ℓ ^ 5) * T := by ring
    _ ≤ ((3 / 4) * ((1 + Real.log ℓ) / ℓ ^ 4)) * T :=
        mul_le_mul_of_nonneg_right hmain_num hT_nn

lemma B4_bound {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hℓ : 250 ≤ Real.log (Real.log (p : ℝ)))
    {T : ℝ}
    (hT_lo : Real.exp (Real.log (p : ℝ) / (1000 * (Real.log (Real.log (p : ℝ))) ^ 2)) ≤ T)
    (hT_hi : T < (p : ℝ))
    {v : ℕ} (hv : (v : ZMod p) ≠ 0) :
    ‖∑ n ∈ Finset.Icc 1 ⌊T⌋₊,
        Complex.exp (2 * Real.pi * Complex.I * (v : ℝ) *
          (((n : ZMod p)⁻¹).val : ℝ) / (p : ℝ))‖ ≤
      (3 / 4) * ((1 + Real.log (Real.log (Real.log (p : ℝ)))) /
        (Real.log (Real.log (p : ℝ))) ^ 4) * T := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set x := Real.log (p : ℝ)
  set ℓ := Real.log x
  set g := x / (1000 * ℓ ^ 2)
  have hℓ_pos : 0 < ℓ := by linarith
  have hx_ge : Real.exp 250 ≤ x := by
    have : x = Real.exp ℓ := (Real.exp_log (Real.log_pos (by exact_mod_cast hp.one_lt))).symm
    rw [this]; exact Real.exp_le_exp.mpr hℓ
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 250) hx_ge
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos g) hT_lo
  have hT_nn : 0 ≤ T := hT_pos.le
  rcases B3_prime_selection p hp hℓ with ⟨P, k_of, hP_prop, hlam_lo, hlam_hi⟩
  have hP_prime : ∀ q ∈ P, q.Prime := fun q hq => (hP_prop q hq).1
  set lam := ∑ q ∈ P, (1 : ℝ) / q
  have hlam_lo' : 4 * Real.log ℓ + 2 ≤ lam := hlam_lo
  have hlam_hi' : lam ≤ 4 * Real.log ℓ + 2.01 := hlam_hi
  set m_ce := ⌈4 * lam⌉₊
  have hm_ce : 8 * lam ≤ 2 * (m_ce : ℝ) := by
    have : 4 * lam ≤ (m_ce : ℝ) := Nat.le_ceil _
    linarith
  have hlam_pos : 0 < lam := by
    have hlog_ge : 1 ≤ Real.log ℓ := by
      have : Real.exp 1 ≤ ℓ := by linarith only [Real.exp_one_lt_d9, hℓ]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ℓ := Real.log_le_log (Real.exp_pos 1) this
    linarith
  have hm_ce_le : (2 * (m_ce : ℝ) + 1) ≤ 32 * Real.log ℓ + 20 := by
    have hlt : (m_ce : ℝ) < 4 * lam + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  set S_bad := (Finset.Icc 1 ⌊T⌋₊).filter (fun n => ¬ ∃ a ∈ P, ∃ b ∈ P, a * b ∣ n)
  set S_good := (Finset.Icc 1 ⌊T⌋₊).filter (fun n => ∃ a ∈ P, ∃ b ∈ P, a * b ∣ n)
  let term : ℕ → ℂ := fun n =>
    Complex.exp (2 * Real.pi * Complex.I * (v : ℝ) * (((n : ZMod p)⁻¹).val : ℝ) / (p : ℝ))
  have hsplit_sum : ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, term n =
      (∑ n ∈ S_bad, term n) + ∑ n ∈ S_good, term n := by
    symm
    exact Finset.sum_filter_not_add_sum_filter (Finset.Icc 1 ⌊T⌋₊)
      (fun n => ∃ a ∈ P, ∃ b ∈ P, a * b ∣ n) term
  have hbad_norm : ‖∑ n ∈ S_bad, term n‖ ≤ (S_bad.card : ℝ) := by
    calc ‖∑ n ∈ S_bad, term n‖
        ≤ ∑ n ∈ S_bad, ‖term n‖ := norm_sum_le _ _
      _ = ∑ _n ∈ S_bad, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have hcast : term n = ep p ((v : ZMod p) * (n : ZMod p)⁻¹) := by
            dsimp [term]; rw [ep_mul_nat_val]; simp only [Complex.ofReal_natCast]
          rw [hcast, ep_norm]
      _ = (S_bad.card : ℝ) := by simp
  have hbad_card := bonferroni_lt_two_card P hP_prime T hT_nn m_ce hm_ce
  have hgood_eq := B4_good_bijection hP_prime ⌊T⌋₊ term
  let m_box : ℕ → ℕ := fun q => ⌈Real.log (q : ℝ) / Real.log 2⌉₊
  let M_set : Finset ℕ := P.image m_box
  have hM_card : (M_set.card : ℝ) ≤ 2 * x := by
    have hsub : M_set ⊆ Finset.Icc 0 ⌈x / Real.log 2⌉₊ := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
      refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.ceil_mono ?_⟩
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (hP_prime q hq).pos
      have hq_le : (q : ℝ) ≤ p := by
        have h90 := (hP_prop q hq).2.2.1
        have hx90 : x ^ (0.90 : ℝ) ≤ x := by
          have : 1 ≤ x := by linarith [Real.add_one_le_exp (250 : ℝ), hx_ge]
          exact Real.rpow_le_self_of_one_le this (by norm_num)
        exact h90.trans ((Real.exp_le_exp.mpr hx90).trans_eq (Real.exp_log hp_pos))
      exact div_le_div_of_nonneg_right (Real.log_le_log hq_pos hq_le)
        (Real.log_pos (by norm_num)).le
    have hcard_nat : M_set.card ≤ ⌈x / Real.log 2⌉₊ + 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc, tsub_zero] at h1
      exact h1
    have hcardR : (M_set.card : ℝ) ≤ ⌈x / Real.log 2⌉₊ + 1 := by exact_mod_cast hcard_nat
    have hceil : (⌈x / Real.log 2⌉₊ : ℝ) < x / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hx_pos.le (Real.log_pos (by norm_num)).le)
    have hlog2 : (0.6 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hx_ge10 : 10 ≤ x := by linarith [Real.add_one_le_exp (250 : ℝ), hx_ge]
    nlinarith [div_mul_cancel₀ x (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
  set Δ := Real.exp (-x ^ (0.07 : ℝ) / 1600)
  have hΔ_pos : 0 < Δ := Real.exp_pos _
  have hgood_norm : ‖∑ n ∈ S_good, term n‖ ≤ 2304 * x ^ 4 * T * Δ := by
    rw [hgood_eq]
    have hP_part : ∀ (f : ℕ → ℂ), ∑ q ∈ P, f q =
        ∑ m_q ∈ M_set, ∑ q ∈ P.filter (fun q => m_box q = m_q), f q := by
      intro f
      rw [← Finset.sum_biUnion]
      · congr 1; ext q; simp only [Finset.mem_biUnion, Finset.mem_filter, M_set,
          Finset.mem_image]
        exact ⟨fun hq => ⟨m_box q, ⟨q, hq, rfl⟩, hq, rfl⟩, fun ⟨_, _, hq, _⟩ => hq⟩
      · intro i _ j _ hij; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro q hqi hqj
        exact hij ((Finset.mem_filter.mp hqi).2.symm.trans (Finset.mem_filter.mp hqj).2)
    have hR_sum : ∑ p_abm ∈ (Finset.Icc 1 ⌊T⌋₊).sigma (fun m =>
            (P ×ˢ P).filter (fun ab =>
              maxP P m ≤ ab.2 ∧ ab.2 ≤ ab.1 ∧ ab.2 ≤ ⌊T⌋₊ / (ab.1 * m))),
          term (p_abm.2.1 * p_abm.2.2 * p_abm.1) =
        ∑ m ∈ Finset.Icc 1 ⌊T⌋₊, ∑ a ∈ P, ∑ b ∈ P,
          (if maxP P m ≤ b then (1 : ℂ) else 0) *
          (if b ≤ a then (1 : ℂ) else 0) *
          (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) *
          term (a * b * m) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h1 : maxP P m ≤ b <;> by_cases h2 : b ≤ a <;>
        by_cases h3 : b ≤ ⌊T⌋₊ / (a * m) <;> simp [h1, h2, h3]
    have hR_eq : ∑ p_abm ∈ (Finset.Icc 1 ⌊T⌋₊).sigma (fun m =>
            (P ×ˢ P).filter (fun ab =>
              maxP P m ≤ ab.2 ∧ ab.2 ≤ ab.1 ∧ ab.2 ≤ ⌊T⌋₊ / (ab.1 * m))),
          term (p_abm.2.1 * p_abm.2.2 * p_abm.1) =
        ∑ m_a ∈ M_set, ∑ m_b ∈ M_set,
          ∑ m ∈ Finset.Icc 1 ⌊T⌋₊,
          ∑ a ∈ P.filter (fun q => m_box q = m_a),
          ∑ b ∈ P.filter (fun q => m_box q = m_b),
            (if maxP P m ≤ b then (1 : ℂ) else 0) *
            (if b ≤ a then (1 : ℂ) else 0) *
            (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) *
            term (a * b * m) := by
      rw [hR_sum]
      calc ∑ m ∈ Finset.Icc 1 ⌊T⌋₊, ∑ a ∈ P, ∑ b ∈ P,
              (if maxP P m ≤ b then (1 : ℂ) else 0) *
              (if b ≤ a then (1 : ℂ) else 0) *
              (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) *
              term (a * b * m)
          = ∑ m ∈ Finset.Icc 1 ⌊T⌋₊, ∑ m_a ∈ M_set, ∑ m_b ∈ M_set,
              ∑ a ∈ P.filter (fun q => m_box q = m_a),
              ∑ b ∈ P.filter (fun q => m_box q = m_b),
                (if maxP P m ≤ b then (1 : ℂ) else 0) *
                (if b ≤ a then (1 : ℂ) else 0) *
                (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) *
                term (a * b * m) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [hP_part]
            refine Finset.sum_congr rfl fun m_a _ => ?_
            trans ∑ a ∈ P.filter (fun q => m_box q = m_a), ∑ m_b ∈ M_set,
                ∑ b ∈ P.filter (fun q => m_box q = m_b),
                  (if maxP P m ≤ b then (1 : ℂ) else 0) *
                  (if b ≤ a then (1 : ℂ) else 0) *
                  (if b ≤ ⌊T⌋₊ / (a * m) then (1 : ℂ) else 0) *
                  term (a * b * m)
            · exact Finset.sum_congr rfl fun a _ => hP_part _
            · exact Finset.sum_comm
        _ = _ := by
            rw [Finset.sum_comm (s := Finset.Icc 1 ⌊T⌋₊) (t := M_set)]
            refine Finset.sum_congr rfl fun m_a _ => ?_
            exact Finset.sum_comm
    rw [hR_eq]
    have hlog2p_nn : 0 ≤ Real.log (2 * (p : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hlog_le : 2 + Real.log (2 * (p : ℝ) + 1) ≤ 3 * x := by
      have h2p : (2 * (p : ℝ) + 1) ≤ (p : ℝ) ^ 2 := by
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
        nlinarith
      have hlog2p : Real.log (2 * (p : ℝ) + 1) ≤ 2 * x := by
        calc Real.log (2 * (p : ℝ) + 1) ≤ Real.log ((p : ℝ) ^ 2) :=
              Real.log_le_log (by positivity) h2p
          _ = 2 * x := by rw [Real.log_pow]; simp [x]
      have hx10 : 10 ≤ x := by linarith [Real.add_one_le_exp (250 : ℝ), hx_ge]
      linarith
    calc ‖∑ m_a ∈ M_set, ∑ m_b ∈ M_set, _‖
        ≤ ∑ m_a ∈ M_set, ∑ m_b ∈ M_set, ‖_‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ m_a ∈ M_set, ∑ m_b ∈ M_set,
            (4 * T * (16 * (2 + Real.log (2 * (p : ℝ) + 1)) ^ 2 * Δ)) := by
          refine Finset.sum_le_sum fun m_a hm_a => Finset.sum_le_sum fun m_b hm_b => ?_
          rcases Finset.mem_image.mp hm_a with ⟨qa, hqa, rfl⟩
          rcases Finset.mem_image.mp hm_b with ⟨qb, hqb, rfl⟩
          exact B4_box_bound hp hℓ hT_nn hT_hi hv P k_of hP_prop hqa hqb
      _ = (M_set.card : ℝ) ^ 2 *
            (4 * T * (16 * (2 + Real.log (2 * (p : ℝ) + 1)) ^ 2 * Δ)) := by
          simp [sq]; ring
      _ ≤ (2 * x) ^ 2 * (4 * T * (16 * (3 * x) ^ 2 * Δ)) := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) hM_card 2) ?_
            (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hΔ_pos.le)
            (by positivity)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith) hlog_le 2) (by norm_num)
      _ = 2304 * x ^ 4 * T * Δ := by ring
  have hP_card_le : (P.card : ℝ) ≤ Real.exp (x ^ (0.90 : ℝ)) := by
    have hsub : P ⊆ Finset.Icc 1 ⌊Real.exp (x ^ (0.90 : ℝ))⌋₊ := by
      intro q hq
      exact Finset.mem_Icc.mpr ⟨(hP_prime q hq).pos, Nat.le_floor (hP_prop q hq).2.2.1⟩
    have h1 : (P.card : ℝ) ≤ ⌊Real.exp (x ^ (0.90 : ℝ))⌋₊ := by
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      exact_mod_cast hle
    exact h1.trans (Nat.floor_le (Real.exp_pos _).le)
  have htail := B4_tail_num hx_pos hℓ hT_lo hlam_lo' hlam_hi' hm_ce_le hP_card_le
  calc ‖∑ n ∈ Finset.Icc 1 ⌊T⌋₊, term n‖
      = ‖(∑ n ∈ S_bad, term n) + ∑ n ∈ S_good, term n‖ := by rw [hsplit_sum]
    _ ≤ ‖∑ n ∈ S_bad, term n‖ + ‖∑ n ∈ S_good, term n‖ := norm_add_le _ _
    _ ≤ ((1 + lam) * T * (Real.exp (-lam) + Real.exp (-2 * lam)) +
          (1 + (P.card : ℝ)) ^ (2 * m_ce + 1)) + 2304 * x ^ 4 * T * Δ :=
        add_le_add (hbad_norm.trans hbad_card) hgood_norm
    _ ≤ (3 / 4) * ((1 + Real.log ℓ) / ℓ ^ 4) * T := htail

end SmallNum

end Arxiv.«2501.03234».SmallNum
