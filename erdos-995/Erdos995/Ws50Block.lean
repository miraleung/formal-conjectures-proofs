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
# Erdős Problem 995: Block-Level Algebraic and Amplification Lemmas

This file provides the local spike and block definitions along with the
block-level lower floor and local amplification lemmas.
-/


@[expose] public section

namespace Erdos50Block

noncomputable def spikeLocal (d : ℕ) (x : ℝ) : ℝ :=
  if Int.fract x < (2 : ℝ) ^ (-(d : ℤ)) then Real.sqrt ((2 : ℝ) ^ d - 1)
  else -(1 / Real.sqrt ((2 : ℝ) ^ d - 1))

noncomputable def block (lam : ℝ) (L d D U : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (lam / L) * ∑ q ∈ Finset.Icc 1 L, spikeLocal d ((2 : ℝ) ^ (U + q * D) * x)

private lemma spikeLocal_ge (d : ℕ) (x : ℝ) :
    -(1 / Real.sqrt ((2 : ℝ) ^ d - 1)) ≤ spikeLocal d x := by
  unfold spikeLocal
  split_ifs
  · have h1 : 0 ≤ Real.sqrt ((2 : ℝ) ^ d - 1) := Real.sqrt_nonneg _
    have h2 : -(1 / Real.sqrt ((2 : ℝ) ^ d - 1)) ≤ 0 := by
      rw [neg_nonpos]
      exact div_nonneg zero_le_one h1
    exact h2.trans h1
  · exact le_rfl

private lemma two_pow_sub_one_ge_half {d : ℕ} (hd : 1 ≤ d) :
    (2 : ℝ) ^ d / 2 ≤ (2 : ℝ) ^ d - 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  linarith

private lemma sqrt_lam_mul_L_div_sqrt_le (lam : ℝ) (hlam : 0 < lam) (B L d : ℕ)
    (hB : 100 ≤ B) (hL : 1 ≤ L) (hd1 : 1 ≤ d)
    (hd : (64 : ℝ) * B ^ 2 * L / lam ≤ (2 : ℝ) ^ d) :
    Real.sqrt (lam / L) * L / Real.sqrt ((2 : ℝ) ^ d - 1) ≤ lam / (4 * B) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hL
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hB
  have h_sub_pos : 0 < (2 : ℝ) ^ d - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
    linarith
  have h_sqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ d - 1) := Real.sqrt_pos.mpr h_sub_pos
  have h_lhs_nonneg : 0 ≤ Real.sqrt (lam / L) * L / Real.sqrt ((2 : ℝ) ^ d - 1) := by
    positivity
  have h_rhs_nonneg : 0 ≤ lam / (4 * B) := by positivity
  rw [← Real.sqrt_sq h_lhs_nonneg, ← Real.sqrt_sq h_rhs_nonneg]
  apply Real.sqrt_le_sqrt
  rw [div_pow, mul_pow, Real.sq_sqrt (div_nonneg hlam.le hL_pos.le),
    Real.sq_sqrt h_sub_pos.le, div_pow]
  have h_eq : lam / (L : ℝ) * (L : ℝ) ^ 2 = lam * L := by field_simp
  rw [h_eq]
  rw [div_le_div_iff₀ h_sub_pos (by positivity)]
  have h_half : (32 : ℝ) * B ^ 2 * L / lam ≤ (2 : ℝ) ^ d - 1 := by
    have h2d := two_pow_sub_one_ge_half hd1
    have h_eq32 : (32 : ℝ) * B ^ 2 * L / lam = (64 * B ^ 2 * L / lam) / 2 := by ring
    linarith
  have h_mul : 16 * (B : ℝ) ^ 2 * (lam * L) ≤ lam ^ 2 * ((2 : ℝ) ^ d - 1) := by
    have h1 : 16 * (B : ℝ) ^ 2 * L / lam ≤ (2 : ℝ) ^ d - 1 := by
      have h_nonneg : 0 ≤ (B : ℝ) ^ 2 * L / lam := by positivity
      have h_eq16 : (16 : ℝ) * B ^ 2 * L / lam = (32 * B ^ 2 * L / lam) / 2 := by ring
      linarith
    have h2 : 16 * (B : ℝ) ^ 2 * L ≤ ((2 : ℝ) ^ d - 1) * lam :=
      (div_le_iff₀ hlam).mp h1
    nlinarith [hlam.le]
  nlinarith

theorem block_lower_floor (lam : ℝ) (hlam : 0 < lam) (B L d D U : ℕ)
    (hB : 100 ≤ B) (hL : 1 ≤ L) (hd : (64 : ℝ) * B ^ 2 * L / lam ≤ (2 : ℝ) ^ d)
    (x : ℝ) : -(lam / (4 * B)) ≤ block lam L d D U x := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hB
  by_cases hd0 : d = 0
  · subst hd0
    have h_spike : ∀ y, spikeLocal 0 y = 0 := by
      intro y
      unfold spikeLocal
      norm_num
    unfold block
    simp [h_spike]
    positivity
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have h_sum : -(L : ℝ) * (1 / Real.sqrt ((2 : ℝ) ^ d - 1)) ≤
        ∑ q ∈ Finset.Icc 1 L, spikeLocal d ((2 : ℝ) ^ (U + q * D) * x) := by
      calc -(L : ℝ) * (1 / Real.sqrt ((2 : ℝ) ^ d - 1))
          = ∑ _q ∈ Finset.Icc 1 L, -(1 / Real.sqrt ((2 : ℝ) ^ d - 1)) := by
            simp [Nat.card_Icc]
        _ ≤ ∑ q ∈ Finset.Icc 1 L, spikeLocal d ((2 : ℝ) ^ (U + q * D) * x) := by
            apply Finset.sum_le_sum
            intro q _
            exact spikeLocal_ge d _
    have h_sqrt_nn : 0 ≤ Real.sqrt (lam / L) := Real.sqrt_nonneg _
    have h_block : -(Real.sqrt (lam / L) * L / Real.sqrt ((2 : ℝ) ^ d - 1)) ≤
        block lam L d D U x := by
      unfold block
      calc -(Real.sqrt (lam / L) * L / Real.sqrt ((2 : ℝ) ^ d - 1))
          = Real.sqrt (lam / L) * (-(L : ℝ) * (1 / Real.sqrt ((2 : ℝ) ^ d - 1))) := by ring
        _ ≤ Real.sqrt (lam / L) * ∑ q ∈ Finset.Icc 1 L, spikeLocal d ((2 : ℝ) ^ (U + q * D) * x) :=
            mul_le_mul_of_nonneg_left h_sum h_sqrt_nn
    have h_bound := sqrt_lam_mul_L_div_sqrt_le lam hlam B L d hB hL hd1 hd
    linarith

theorem local_amplification (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (B L d D U M ℓ : ℕ) (x : ℝ) (hB : 100 ≤ B) (hℓ1 : 1 ≤ ℓ) (hℓL : 8 * ℓ ≤ L)
    (hd : (64 : ℝ) * B ^ 2 * L / lam ≤ (2 : ℝ) ^ d)
    (h_hit : ∃ h ∈ Finset.Icc (ℓ + 1) (L + 1),
      Int.fract ((2 : ℝ) ^ (U + M + h * D) * x) < (2 : ℝ) ^ (-(d : ℤ))) :
    2 * (B : ℝ) * ℓ ≤ ∑ r ∈ Finset.Icc 1 ℓ, block lam L d D U ((2 : ℝ) ^ (M + r * D) * x) := by
  have hL : 1 ≤ L := by omega
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hB
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hL
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ1
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hdz : d = 0 := by omega
    subst hdz
    have h1 : (64 : ℝ) * B ^ 2 * L / lam ≤ 1 := by simpa using hd
    have hB1 : (100 : ℝ) ≤ B := by exact_mod_cast hB
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h2 : (64 : ℝ) * 100 ^ 2 * 1 ≤ (64 : ℝ) * B ^ 2 * L := by nlinarith
    have h3 : (64 : ℝ) * B ^ 2 * L ≤ lam := (div_le_one hlam0).mp h1
    linarith
  obtain ⟨h₀, hh₀_mem, hh₀_hit⟩ := h_hit
  rw [Finset.mem_Icc] at hh₀_mem
  have h_sub_pos : 0 < (2 : ℝ) ^ d - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
    linarith
  have h_sqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ d - 1) := Real.sqrt_pos.mpr h_sub_pos
  have h_spike_hit : spikeLocal d ((2 : ℝ) ^ (U + M + h₀ * D) * x) =
      Real.sqrt ((2 : ℝ) ^ d - 1) := by
    simp only [spikeLocal, hh₀_hit, ↓reduceIte]
  have h_inner : ∀ r ∈ Finset.Icc 1 ℓ,
      Real.sqrt ((2 : ℝ) ^ d - 1) - L / Real.sqrt ((2 : ℝ) ^ d - 1) ≤
      ∑ q ∈ Finset.Icc 1 L, spikeLocal d ((2 : ℝ) ^ (U + q * D) * ((2 : ℝ) ^ (M + r * D) * x)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hq_mem : h₀ - r ∈ Finset.Icc 1 L := by
      rw [Finset.mem_Icc]
      omega
    have h_split := Finset.add_sum_erase (Finset.Icc 1 L)
      (fun q => spikeLocal d ((2 : ℝ) ^ (U + q * D) * ((2 : ℝ) ^ (M + r * D) * x))) hq_mem
    have h_term : spikeLocal d ((2 : ℝ) ^ (U + (h₀ - r) * D) * ((2 : ℝ) ^ (M + r * D) * x)) =
        Real.sqrt ((2 : ℝ) ^ d - 1) := by
      have h_exp : (2 : ℝ) ^ (U + (h₀ - r) * D) * ((2 : ℝ) ^ (M + r * D) * x) =
          (2 : ℝ) ^ (U + M + h₀ * D) * x := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        have : (h₀ - r) * D + r * D = h₀ * D := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      rw [h_exp, h_spike_hit]
    have h_rest : -((L : ℝ) / Real.sqrt ((2 : ℝ) ^ d - 1)) ≤
        ∑ q ∈ (Finset.Icc 1 L).erase (h₀ - r),
          spikeLocal d ((2 : ℝ) ^ (U + q * D) * ((2 : ℝ) ^ (M + r * D) * x)) := by
      have h_card : ((Finset.Icc 1 L).erase (h₀ - r)).card ≤ L := by
        calc ((Finset.Icc 1 L).erase (h₀ - r)).card
            ≤ (Finset.Icc 1 L).card := Finset.card_erase_le
          _ = L := by simp
      calc -((L : ℝ) / Real.sqrt ((2 : ℝ) ^ d - 1))
          ≤ -((((Finset.Icc 1 L).erase (h₀ - r)).card : ℝ) / Real.sqrt ((2 : ℝ) ^ d - 1)) := by
            apply neg_le_neg
            apply div_le_div_of_nonneg_right _ h_sqrt_pos.le
            exact_mod_cast h_card
        _ = ∑ _q ∈ (Finset.Icc 1 L).erase (h₀ - r), -(1 / Real.sqrt ((2 : ℝ) ^ d - 1)) := by
            simp
            ring
        _ ≤ ∑ q ∈ (Finset.Icc 1 L).erase (h₀ - r),
              spikeLocal d ((2 : ℝ) ^ (U + q * D) * ((2 : ℝ) ^ (M + r * D) * x)) := by
            apply Finset.sum_le_sum
            intro q _
            exact spikeLocal_ge d _
    linarith
  have h_sum_r : (ℓ : ℝ) * (Real.sqrt ((2 : ℝ) ^ d - 1) - L / Real.sqrt ((2 : ℝ) ^ d - 1)) ≤
      ∑ r ∈ Finset.Icc 1 ℓ,
        ∑ q ∈ Finset.Icc 1 L, spikeLocal d ((2 : ℝ) ^ (U + q * D) * ((2 : ℝ) ^ (M + r * D) * x)) := by
    calc (ℓ : ℝ) * (Real.sqrt ((2 : ℝ) ^ d - 1) - L / Real.sqrt ((2 : ℝ) ^ d - 1))
        = ∑ _r ∈ Finset.Icc 1 ℓ,
            (Real.sqrt ((2 : ℝ) ^ d - 1) - L / Real.sqrt ((2 : ℝ) ^ d - 1)) := by
          simp; ring
      _ ≤ ∑ r ∈ Finset.Icc 1 ℓ,
            ∑ q ∈ Finset.Icc 1 L,
              spikeLocal d ((2 : ℝ) ^ (U + q * D) * ((2 : ℝ) ^ (M + r * D) * x)) := by
          apply Finset.sum_le_sum
          exact h_inner
  have h_sqrt_nn : 0 ≤ Real.sqrt (lam / L) := Real.sqrt_nonneg _
  have h_amp : 5 * (B : ℝ) ≤ Real.sqrt (lam / L) * Real.sqrt ((2 : ℝ) ^ d - 1) := by
    rw [← Real.sqrt_mul (div_nonneg hlam0.le hL_pos.le)]
    have h_nonneg : 0 ≤ 5 * (B : ℝ) := by positivity
    rw [← Real.sqrt_sq h_nonneg]
    apply Real.sqrt_le_sqrt
    have h_half := two_pow_sub_one_ge_half hd1
    have h_ge : (32 : ℝ) * B ^ 2 * L / lam ≤ (2 : ℝ) ^ d - 1 := by
      have h_eq32 : (32 : ℝ) * B ^ 2 * L / lam = (64 * B ^ 2 * L / lam) / 2 := by ring
      linarith
    have h_div : (32 : ℝ) * B ^ 2 ≤ lam / L * ((2 : ℝ) ^ d - 1) := by
      have h1 : (32 : ℝ) * B ^ 2 * L ≤ ((2 : ℝ) ^ d - 1) * lam :=
        (div_le_iff₀ hlam0).mp h_ge
      rw [div_mul_eq_mul_div, le_div_iff₀ hL_pos]
      linarith
    nlinarith
  have h_err := sqrt_lam_mul_L_div_sqrt_le lam hlam0 B L d hB hL hd1 hd
  have h_err_le_1 : Real.sqrt (lam / L) * L / Real.sqrt ((2 : ℝ) ^ d - 1) ≤ 1 := by
    have hB1 : (100 : ℝ) ≤ B := by exact_mod_cast hB
    have h2 : lam / (4 * B) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact h_err.trans h2
  have h_block_sum : ∑ r ∈ Finset.Icc 1 ℓ, block lam L d D U ((2 : ℝ) ^ (M + r * D) * x) =
      Real.sqrt (lam / L) * ∑ r ∈ Finset.Icc 1 ℓ,
        ∑ q ∈ Finset.Icc 1 L, spikeLocal d ((2 : ℝ) ^ (U + q * D) * ((2 : ℝ) ^ (M + r * D) * x)) := by
    unfold block
    rw [Finset.mul_sum]
  rw [h_block_sum]
  calc 2 * (B : ℝ) * ℓ
      ≤ (ℓ : ℝ) * (5 * (B : ℝ) - 1) := by
        have hB1 : (100 : ℝ) ≤ B := by exact_mod_cast hB
        nlinarith [hℓ_pos.le]
    _ ≤ (ℓ : ℝ) * (Real.sqrt (lam / L) * Real.sqrt ((2 : ℝ) ^ d - 1) -
          Real.sqrt (lam / L) * L / Real.sqrt ((2 : ℝ) ^ d - 1)) := by
        apply mul_le_mul_of_nonneg_left _ hℓ_pos.le
        linarith
    _ = Real.sqrt (lam / L) *
          ((ℓ : ℝ) * (Real.sqrt ((2 : ℝ) ^ d - 1) - L / Real.sqrt ((2 : ℝ) ^ d - 1))) := by
        ring
    _ ≤ Real.sqrt (lam / L) * ∑ r ∈ Finset.Icc 1 ℓ,
          ∑ q ∈ Finset.Icc 1 L, spikeLocal d ((2 : ℝ) ^ (U + q * D) * ((2 : ℝ) ^ (M + r * D) * x)) :=
        mul_le_mul_of_nonneg_left h_sum_r h_sqrt_nn

end Erdos50Block
