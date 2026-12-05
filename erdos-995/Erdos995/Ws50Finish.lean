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
# Helper lemmas for Erdős Problem 995 (probabilistic construction)

Three standalone lemmas supporting the probabilistic lower bound argument:
1. `stage_fail_prob_le`: upper bound on the failure probability of a stage.
2. `pos_measure_iInter`: positive Lebesgue measure of a countable intersection of subsets of `[0, 1)`.
3. `not_isLittleO_of_large_seq`: negating `g =o f` from a sequence where `g` exceeds `(k + 2) * f`.
-/


@[expose] public section

namespace Erdos50

open MeasureTheory

lemma stage_fail_prob_le (k B L d : ℕ) (_hB : 100 ≤ B) (_hL : 1 ≤ L)
    (hd1 : (2 : ℝ) ^ d < 128 * (B : ℝ) ^ 2 * L * (2 : ℝ) ^ (k + 2))
    (T : ℕ) (hT : T = 150 * (k + 2) * 2 ^ (k + 2) * B ^ 2)
    (n_c : ℕ) (hnc : 7 * L ≤ 8 * n_c) :
    (1 - (2 : ℝ) ^ (-(d : ℤ))) ^ (n_c * T) ≤ (2 : ℝ) ^ (-(k + 2 : ℤ)) := by
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h2d_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ d := by
    exact_mod_cast Nat.one_le_two_pow
  have hp_le_one : (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ h2d_ge_one
  have hbase_nonneg : 0 ≤ 1 - (2 : ℝ) ^ (-(d : ℤ)) := sub_nonneg.mpr hp_le_one
  have hbase_le : 1 - (2 : ℝ) ^ (-(d : ℤ)) ≤ Real.exp (-((2 : ℝ) ^ (-(d : ℤ)))) :=
    Real.one_sub_le_exp_neg _
  have hpow_le : (1 - (2 : ℝ) ^ (-(d : ℤ))) ^ (n_c * T) ≤
      (Real.exp (-((2 : ℝ) ^ (-(d : ℤ))))) ^ (n_c * T) :=
    pow_le_pow_left₀ hbase_nonneg hbase_le _
  rw [← Real.exp_nat_mul] at hpow_le
  have hexp_bound : ((k + 2 : ℕ) : ℝ) ≤ ((n_c * T : ℕ) : ℝ) * (2 : ℝ) ^ (-(d : ℤ)) := by
    rw [zpow_neg, zpow_natCast, le_mul_inv_iff₀ h2d_pos]
    have hnc_real : (7 : ℝ) * L ≤ 8 * n_c := by exact_mod_cast hnc
    have hT_real : (T : ℝ) = 150 * ((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2) * (B : ℝ) ^ 2 := by
      rw [hT]
      push_cast
      ring
    have hk2_nonneg : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by positivity
    have h1 : ((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ d ≤
        ((k + 2 : ℕ) : ℝ) * (128 * (B : ℝ) ^ 2 * L * (2 : ℝ) ^ (k + 2)) :=
      mul_le_mul_of_nonneg_left hd1.le hk2_nonneg
    have h2 : ((k + 2 : ℕ) : ℝ) * (128 * (B : ℝ) ^ 2 * L * (2 : ℝ) ^ (k + 2)) ≤
        ((n_c * T : ℕ) : ℝ) := by
      rw [Nat.cast_mul, hT_real]
      have hBL_nonneg : (0 : ℝ) ≤ (B : ℝ) ^ 2 * (2 : ℝ) ^ (k + 2) * ((k + 2 : ℕ) : ℝ) := by
        positivity
      nlinarith
    exact h1.trans h2
  have h_exp_le : Real.exp (((n_c * T : ℕ) : ℝ) * -((2 : ℝ) ^ (-(d : ℤ)))) ≤
      Real.exp (-((k + 2 : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have h_two_le_exp : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h_exp_le_two : Real.exp (-((k + 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-(k + 2 : ℤ)) := by
    have hexp_nat : Real.exp ((k + 2 : ℕ) : ℝ) = (Real.exp 1) ^ (k + 2) := by
      rw [← Real.exp_nat_mul, mul_one]
    have h2_zpow : (2 : ℝ) ^ (-(k + 2 : ℤ)) = ((2 : ℝ) ^ (k + 2))⁻¹ := by
      rw [zpow_neg]
      norm_cast
    rw [Real.exp_neg, hexp_nat, h2_zpow]
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by norm_num) h_two_le_exp _
  exact hpow_le.trans (h_exp_le.trans h_exp_le_two)

lemma pos_measure_iInter (S : ℕ → Set ℝ) (_hSm : ∀ k, MeasurableSet (S k))
    (_hSsub : ∀ k, S k ⊆ Set.Ico (0 : ℝ) 1)
    (hSprob : ∀ k, volume (Set.Ico (0 : ℝ) 1 \ S k) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k + 2 : ℤ)))) :
    volume (⋂ k, S k) ≠ 0 := by
  have hI_vol : volume (Set.Ico (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Ico]
    norm_num
  have h_diff_eq : Set.Ico (0 : ℝ) 1 \ ⋂ k, S k = ⋃ k, (Set.Ico (0 : ℝ) 1 \ S k) :=
    Set.sdiff_iInter _ _
  have h_eq : ∀ k : ℕ, (2 : ℝ) ^ (-(k + 2 : ℤ)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [zpow_neg]
    norm_cast
    push_cast
    rw [pow_add, mul_inv, ← inv_pow, one_div]
    norm_num
    ring
  have h_summable : Summable (fun k : ℕ => (2 : ℝ) ^ (-(k + 2 : ℤ))) := by
    simp_rw [h_eq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h_tsum_val : ∑' k : ℕ, (2 : ℝ) ^ (-(k + 2 : ℤ)) = 1 / 2 := by
    simp_rw [h_eq]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have h_diff_le : volume (Set.Ico (0 : ℝ) 1 \ ⋂ k, S k) ≤ ENNReal.ofReal (1 / 2) := by
    rw [h_diff_eq]
    calc volume (⋃ k, (Set.Ico (0 : ℝ) 1 \ S k))
        ≤ ∑' k, volume (Set.Ico (0 : ℝ) 1 \ S k) := measure_iUnion_le _
      _ ≤ ∑' (k : ℕ), ENNReal.ofReal ((2 : ℝ) ^ (-(k + 2 : ℤ))) := ENNReal.tsum_le_tsum hSprob
      _ = ENNReal.ofReal (∑' k : ℕ, (2 : ℝ) ^ (-(k + 2 : ℤ))) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h_summable]
      _ = ENNReal.ofReal (1 / 2) := by rw [h_tsum_val]
  have h_cover : Set.Ico (0 : ℝ) 1 ⊆ (⋂ k, S k) ∪ (Set.Ico (0 : ℝ) 1 \ ⋂ k, S k) := by
    intro x hx
    by_cases hmem : x ∈ ⋂ k, S k
    · exact Or.inl hmem
    · exact Or.inr ⟨hx, hmem⟩
  have h_le_sum : volume (Set.Ico (0 : ℝ) 1) ≤
      volume (⋂ k, S k) + volume (Set.Ico (0 : ℝ) 1 \ ⋂ k, S k) :=
    (measure_mono h_cover).trans (measure_union_le _ _)
  intro hzero
  rw [hI_vol, hzero, zero_add] at h_le_sum
  have h_lt : ENNReal.ofReal (1 / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  exact not_lt_of_ge (h_le_sum.trans h_diff_le) h_lt

lemma not_isLittleO_of_large_seq (g : ℕ → ℝ) (N_seq : ℕ → ℕ)
    (hN : Filter.Tendsto N_seq Filter.atTop Filter.atTop)
    (hg : ∀ k : ℕ, ((k : ℝ) + 2) * ((N_seq k : ℝ) * Real.sqrt (Real.log (Real.log (N_seq k)))) ≤ g (N_seq k))
    (hpos : ∀ᶠ N : ℕ in Filter.atTop, 0 < (N : ℝ) * Real.sqrt (Real.log (Real.log N))) :
    ¬ (g =o[Filter.atTop] fun N : ℕ => (N : ℝ) * Real.sqrt (Real.log (Real.log N))) := by
  intro ho
  rw [Asymptotics.isLittleO_iff] at ho
  have h1 : ∀ᶠ N in Filter.atTop,
      ‖g N‖ ≤ (1 : ℝ) * ‖(N : ℝ) * Real.sqrt (Real.log (Real.log N))‖ := ho one_pos
  have h_ev1 : ∀ᶠ k in Filter.atTop,
      ‖g (N_seq k)‖ ≤ (1 : ℝ) * ‖(N_seq k : ℝ) * Real.sqrt (Real.log (Real.log (N_seq k)))‖ :=
    hN.eventually h1
  have h_ev2 : ∀ᶠ k in Filter.atTop,
      0 < (N_seq k : ℝ) * Real.sqrt (Real.log (Real.log (N_seq k))) :=
    hN.eventually hpos
  obtain ⟨k, hk_norm, hk_pos⟩ := (h_ev1.and h_ev2).exists
  have hk_g : g (N_seq k) ≤ (N_seq k : ℝ) * Real.sqrt (Real.log (Real.log (N_seq k))) := by
    calc g (N_seq k) ≤ ‖g (N_seq k)‖ := le_abs_self _
      _ ≤ 1 * ‖(N_seq k : ℝ) * Real.sqrt (Real.log (Real.log (N_seq k)))‖ := hk_norm
      _ = (N_seq k : ℝ) * Real.sqrt (Real.log (Real.log (N_seq k))) := by
          rw [one_mul, Real.norm_of_nonneg hk_pos.le]
  have hk_hg := hg k
  nlinarith

end Erdos50
