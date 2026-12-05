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
# Independence of dyadic spike events on `[0, 1)`

This file defines `dyadicSpikeEvent v d` on `[0, 1)` and proves its measurability,
Lebesgue measure, and mutual independence under the separation condition `v i + d i ≤ v j`
for `i < j`.
-/


@[expose] public section

namespace Ws50Indep

open MeasureTheory

/-- The dyadic spike event at scale `v` and depth `d` on `[0, 1)`. -/
def dyadicSpikeEvent (v d : ℕ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | Int.fract ((2 : ℝ) ^ v * x) < (2 : ℝ) ^ (-(d : ℤ))}

lemma dyadicSpikeEvent_eq_biUnion (v d : ℕ) :
    dyadicSpikeEvent v d =
      ⋃ k ∈ Finset.range (2 ^ v),
        Set.Ico ((k : ℝ) / (2 : ℝ) ^ v) (((k : ℝ) + (2 : ℝ) ^ (-(d : ℤ))) / (2 : ℝ) ^ v) := by
  ext x
  simp only [dyadicSpikeEvent, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_iUnion, Finset.mem_range,
    exists_prop]
  have h2v_pos : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
  have h2d_le : (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
    simpa using zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(d : ℤ) ≤ 0)
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hfract⟩
    have hmul0 : 0 ≤ (2 : ℝ) ^ v * x := mul_nonneg h2v_pos.le hx0
    have hmul1 : (2 : ℝ) ^ v * x < ((2 ^ v : ℕ) : ℝ) := by
      simpa using mul_lt_mul_of_pos_left hx1 h2v_pos
    let k : ℕ := Nat.floor ((2 : ℝ) ^ v * x)
    have hk_lt : k < 2 ^ v := Nat.floor_lt hmul0 |>.mpr hmul1
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ v * x := Nat.floor_le hmul0
    have h_lt_k1 : (2 : ℝ) ^ v * x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfloor : ⌊(2 : ℝ) ^ v * x⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast hk_le, by exact_mod_cast h_lt_k1⟩
    have hfract_eq : Int.fract ((2 : ℝ) ^ v * x) = (2 : ℝ) ^ v * x - (k : ℝ) := by
      rw [Int.fract, hfloor, Int.cast_natCast]
    rw [hfract_eq] at hfract
    refine ⟨k, hk_lt, ?_, ?_⟩
    · exact (div_le_iff₀ h2v_pos).mpr (by linarith)
    · exact (lt_div_iff₀ h2v_pos).mpr (by linarith)
  · rintro ⟨k, hk_lt, hkx0, hkx1⟩
    have hk_le' : (k : ℝ) + 1 ≤ ((2 ^ v : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hk_lt
    have hmul0 : (k : ℝ) ≤ (2 : ℝ) ^ v * x := by
      have := (div_le_iff₀ h2v_pos).mp hkx0
      linarith
    have hmul1 : (2 : ℝ) ^ v * x < (k : ℝ) + (2 : ℝ) ^ (-(d : ℤ)) := by
      have := (lt_div_iff₀ h2v_pos).mp hkx1
      linarith
    have hx0 : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg k) h2v_pos.le) hkx0
    have hx1 : x < 1 := by
      refine lt_of_lt_of_le hkx1 ?_
      rw [div_le_one h2v_pos]
      have : ((2 ^ v : ℕ) : ℝ) = (2 : ℝ) ^ v := by norm_cast
      linarith
    have hfloor : ⌊(2 : ℝ) ^ v * x⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      refine ⟨by exact_mod_cast hmul0, ?_⟩
      have : (2 : ℝ) ^ v * x < (k : ℝ) + 1 := by linarith
      exact_mod_cast this
    refine ⟨⟨hx0, hx1⟩, ?_⟩
    rw [Int.fract, hfloor, Int.cast_natCast]
    linarith

lemma dyadicSpikeEvent_measurableSet (v d : ℕ) : MeasurableSet (dyadicSpikeEvent v d) := by
  rw [dyadicSpikeEvent_eq_biUnion]
  exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico

lemma volume_dyadicSpikeEvent (v d : ℕ) (_hd : 1 ≤ d) :
    volume (dyadicSpikeEvent v d) = ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ))) := by
  rw [dyadicSpikeEvent_eq_biUnion]
  have h2v_pos : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
  have h2d_le : (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
    simpa using zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(d : ℤ) ≤ 0)
  have hdisj : (Finset.range (2 ^ v) : Set ℕ).PairwiseDisjoint
      (fun k => Set.Ico ((k : ℝ) / (2 : ℝ) ^ v)
        (((k : ℝ) + (2 : ℝ) ^ (-(d : ℤ))) / (2 : ℝ) ^ v)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hk12 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hle : ((k₁ : ℝ) + (2 : ℝ) ^ (-(d : ℤ))) / (2 : ℝ) ^ v ≤ (k₂ : ℝ) / (2 : ℝ) ^ v :=
        div_le_div_of_nonneg_right (by linarith) h2v_pos.le
      linarith [hx₁.2, hx₂.1]
    · have hk21 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hle : ((k₂ : ℝ) + (2 : ℝ) ^ (-(d : ℤ))) / (2 : ℝ) ^ v ≤ (k₁ : ℝ) / (2 : ℝ) ^ v :=
        div_le_div_of_nonneg_right (by linarith) h2v_pos.le
      linarith [hx₂.2, hx₁.1]
  rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ico)]
  have hterm : ∀ k : ℕ,
      volume (Set.Ico ((k : ℝ) / (2 : ℝ) ^ v)
        (((k : ℝ) + (2 : ℝ) ^ (-(d : ℤ))) / (2 : ℝ) ^ v)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℤ)) / (2 : ℝ) ^ v) := by
    intro k
    rw [Real.volume_Ico]
    congr 1
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpow_eq : ((2 ^ v : ℕ) : ENNReal) = ENNReal.ofReal ((2 : ℝ) ^ v) := by
    rw [← ENNReal.ofReal_natCast (2 ^ v)]
    norm_cast
  rw [hpow_eq, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

private def dyadicInterval (a j : ℕ) : Set ℝ :=
  Set.Ico ((j : ℝ) / (2 : ℝ) ^ a) (((j : ℝ) + 1) / (2 : ℝ) ^ a)

private lemma volume_dyadicInterval (a j : ℕ) :
    volume (dyadicInterval a j) = ENNReal.ofReal ((2 : ℝ) ^ (-(a : ℤ))) := by
  rw [dyadicInterval, Real.volume_Ico]
  congr 1
  rw [zpow_neg, zpow_natCast]
  field_simp
  ring

private lemma dyadicInterval_pairwise_disjoint (a : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (dyadicInterval a) := by
  intro j₁ _ j₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hj12 : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hle : ((j₁ : ℝ) + 1) / (2 : ℝ) ^ a ≤ (j₂ : ℝ) / (2 : ℝ) ^ a :=
      div_le_div_of_nonneg_right hj12 h2a_pos.le
    linarith [hx₁.2, hx₂.1]
  · have hj21 : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hle : ((j₂ : ℝ) + 1) / (2 : ℝ) ^ a ≤ (j₁ : ℝ) / (2 : ℝ) ^ a :=
      div_le_div_of_nonneg_right hj21 h2a_pos.le
    linarith [hx₂.2, hx₁.1]

private lemma dyadicInterval_zero_zero : dyadicInterval 0 0 = Set.Ico (0 : ℝ) 1 := by
  simp [dyadicInterval]

private lemma dyadicInterval_split (a b j : ℕ) (hab : a ≤ b) :
    dyadicInterval a j =
      ⋃ q ∈ Finset.range (2 ^ (b - a)), dyadicInterval b (j * 2 ^ (b - a) + q) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  ext x
  simp only [dyadicInterval, Set.mem_Ico, Set.mem_iUnion, Finset.mem_range, exists_prop]
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have h2c_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
  have h2ac_pos : (0 : ℝ) < (2 : ℝ) ^ (a + c) := by positivity
  have hpow : (2 : ℝ) ^ (a + c) = (2 : ℝ) ^ a * (2 : ℝ) ^ c := by rw [pow_add]
  constructor
  · rintro ⟨hx0, hx1⟩
    have hmul0 : (j : ℝ) * (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (a + c) * x := by
      have := (div_le_iff₀ h2a_pos).mp hx0
      rw [hpow]
      nlinarith
    have hmul1 : (2 : ℝ) ^ (a + c) * x < ((j : ℝ) + 1) * (2 : ℝ) ^ c := by
      have := (lt_div_iff₀ h2a_pos).mp hx1
      rw [hpow]
      nlinarith
    have hnonneg : 0 ≤ (2 : ℝ) ^ (a + c) * x :=
      le_trans (mul_nonneg (Nat.cast_nonneg j) h2c_pos.le) hmul0
    let k : ℕ := Nat.floor ((2 : ℝ) ^ (a + c) * x)
    have hjk_le : j * 2 ^ c ≤ k := by
      apply Nat.le_floor
      exact_mod_cast hmul0
    have hk_lt : k < j * 2 ^ c + 2 ^ c := by
      have hk_lt0 : k < (j + 1) * 2 ^ c := by
        apply (Nat.floor_lt hnonneg).mpr
        push_cast
        exact hmul1
      simpa [Nat.add_mul] using hk_lt0
    refine ⟨k - j * 2 ^ c, by omega, ?_, ?_⟩
    · have h1 : ((j * 2 ^ c + (k - j * 2 ^ c) : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Nat.add_sub_cancel' hjk_le
      rw [h1, div_le_iff₀ h2ac_pos]
      linarith [Nat.floor_le hnonneg]
    · have h1 : ((j * 2 ^ c + (k - j * 2 ^ c) : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Nat.add_sub_cancel' hjk_le
      rw [h1, lt_div_iff₀ h2ac_pos]
      linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ (a + c) * x)]
  · rintro ⟨q, hq_lt, hqx0, hqx1⟩
    have hq_succ : (q : ℝ) + 1 ≤ (2 : ℝ) ^ c := by
      exact_mod_cast Nat.succ_le_of_lt hq_lt
    have h0 : (j : ℝ) * (2 : ℝ) ^ c ≤ ((j * 2 ^ c + q : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) q]
    have h1 : ((j * 2 ^ c + q : ℕ) : ℝ) + 1 ≤ ((j : ℝ) + 1) * (2 : ℝ) ^ c := by
      push_cast
      linarith
    refine ⟨?_, ?_⟩
    · have := (div_le_iff₀ h2ac_pos).mp hqx0
      rw [div_le_iff₀ h2a_pos]
      rw [hpow] at this
      nlinarith
    · have := (lt_div_iff₀ h2ac_pos).mp hqx1
      rw [lt_div_iff₀ h2a_pos]
      rw [hpow] at this
      nlinarith

private lemma dyadicInterval_inter_compl_dyadicSpikeEvent (v d k : ℕ) (hk : k < 2 ^ v) :
    dyadicInterval v k ∩ (dyadicSpikeEvent v d)ᶜ =
      ⋃ r ∈ Finset.Ico 1 (2 ^ d), dyadicInterval (v + d) (k * 2 ^ d + r) := by
  have h2v_pos : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h2vd_pos : (0 : ℝ) < (2 : ℝ) ^ (v + d) := by positivity
  have hpow : (2 : ℝ) ^ (v + d) = (2 : ℝ) ^ v * (2 : ℝ) ^ d := by rw [pow_add]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, dyadicSpikeEvent, Set.mem_ofPred_eq,
    dyadicInterval, Set.mem_Ico, Set.mem_iUnion, Finset.mem_Ico, exists_prop, not_and, not_lt]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hnot⟩
    have hx_nonneg : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg k) h2v_pos.le) hx0
    have hk_succ : (k : ℝ) + 1 ≤ (2 : ℝ) ^ v := by exact_mod_cast Nat.succ_le_of_lt hk
    have hx_lt1 : x < 1 := lt_of_lt_of_le hx1 ((div_le_one h2v_pos).mpr hk_succ)
    have hfract_ge : (2 : ℝ) ^ (-(d : ℤ)) ≤ Int.fract ((2 : ℝ) ^ v * x) := hnot ⟨hx_nonneg, hx_lt1⟩
    have hmul0 : (k : ℝ) ≤ (2 : ℝ) ^ v * x := by
      have := (div_le_iff₀ h2v_pos).mp hx0
      linarith
    have hmul1 : (2 : ℝ) ^ v * x < (k : ℝ) + 1 := by
      have := (lt_div_iff₀ h2v_pos).mp hx1
      linarith
    have hfloor : ⌊(2 : ℝ) ^ v * x⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast hmul0, by exact_mod_cast hmul1⟩
    rw [Int.fract, hfloor, Int.cast_natCast] at hfract_ge
    have hmul_vd0 : ((k * 2 ^ d + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (v + d) * x := by
      push_cast
      rw [hpow]
      have h2d_inv : (2 : ℝ) ^ (-(d : ℤ)) * (2 : ℝ) ^ d = 1 := by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ h2d_pos.ne']
      nlinarith
    have hmul_vd1 : (2 : ℝ) ^ (v + d) * x < ((k * 2 ^ d + 2 ^ d : ℕ) : ℝ) := by
      push_cast
      rw [hpow]
      nlinarith
    have hnonneg : 0 ≤ (2 : ℝ) ^ (v + d) * x :=
      le_trans (Nat.cast_nonneg _) hmul_vd0
    let n : ℕ := Nat.floor ((2 : ℝ) ^ (v + d) * x)
    have hn_ge : k * 2 ^ d + 1 ≤ n := by
      apply Nat.le_floor
      exact_mod_cast hmul_vd0
    have hn_lt : n < k * 2 ^ d + 2 ^ d := by
      apply (Nat.floor_lt hnonneg).mpr
      exact_mod_cast hmul_vd1
    refine ⟨n - k * 2 ^ d, ⟨by omega, by omega⟩, ?_, ?_⟩
    · have h1 : ((k * 2 ^ d + (n - k * 2 ^ d) : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.add_sub_cancel' (by omega : k * 2 ^ d ≤ n)
      rw [h1, div_le_iff₀ h2vd_pos]
      linarith [Nat.floor_le hnonneg]
    · have h1 : ((k * 2 ^ d + (n - k * 2 ^ d) : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.add_sub_cancel' (by omega : k * 2 ^ d ≤ n)
      rw [h1, lt_div_iff₀ h2vd_pos]
      linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ (v + d) * x)]
  · rintro ⟨r, ⟨hr1, hr_lt⟩, hrx0, hrx1⟩
    have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hr_succ : (r : ℝ) + 1 ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.succ_le_of_lt hr_lt
    have hmul0 : (k : ℝ) + (2 : ℝ) ^ (-(d : ℤ)) ≤ (2 : ℝ) ^ v * x := by
      have := (div_le_iff₀ h2vd_pos).mp hrx0
      rw [hpow] at this
      have h2d_inv : (2 : ℝ) ^ (-(d : ℤ)) * (2 : ℝ) ^ d = 1 := by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ h2d_pos.ne']
      have hsub : (k : ℝ) * (2 : ℝ) ^ d + 1 ≤ ((k * 2 ^ d + r : ℕ) : ℝ) := by
        push_cast
        linarith
      nlinarith
    have hmul1 : (2 : ℝ) ^ v * x < (k : ℝ) + 1 := by
      have := (lt_div_iff₀ h2vd_pos).mp hrx1
      rw [hpow] at this
      have hsub : ((k * 2 ^ d + r : ℕ) : ℝ) + 1 ≤ (k : ℝ) * (2 : ℝ) ^ d + (2 : ℝ) ^ d := by
        push_cast
        linarith
      nlinarith
    have h2d_inv_pos : (0 : ℝ) < (2 : ℝ) ^ (-(d : ℤ)) := by positivity
    have hx0 : (k : ℝ) / (2 : ℝ) ^ v ≤ x := by
      rw [div_le_iff₀ h2v_pos]
      linarith
    have hx1 : x < ((k : ℝ) + 1) / (2 : ℝ) ^ v := by
      rw [lt_div_iff₀ h2v_pos]
      linarith
    refine ⟨⟨hx0, hx1⟩, fun _ => ?_⟩
    have hfloor : ⌊(2 : ℝ) ^ v * x⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, by exact_mod_cast hmul1⟩
      have : (k : ℝ) ≤ (2 : ℝ) ^ v * x := by linarith
      exact_mod_cast this
    rw [Int.fract, hfloor, Int.cast_natCast]
    linarith

private lemma dyadic_step (a v' d' : ℕ) (hav : a ≤ v')
    (J : Finset ℕ) (hJ : ∀ j ∈ J, j < 2 ^ a) :
    ∃ J' : Finset ℕ, (∀ j' ∈ J', j' < 2 ^ (v' + d')) ∧
      (⋃ j ∈ J, dyadicInterval a j) ∩ (dyadicSpikeEvent v' d')ᶜ =
        (⋃ j' ∈ J', dyadicInterval (v' + d') j') ∧
      volume ((⋃ j ∈ J, dyadicInterval a j) ∩ (dyadicSpikeEvent v' d')ᶜ) =
        volume (⋃ j ∈ J, dyadicInterval a j) * ENNReal.ofReal (1 - (2 : ℝ) ^ (-(d' : ℤ))) := by
  let B : ℕ := 2 ^ (v' - a)
  let C : ℕ := 2 ^ d'
  let f : ℕ × ℕ × ℕ → ℕ := fun p => (p.1 * B + p.2.1) * C + p.2.2
  let P : Finset (ℕ × ℕ × ℕ) := J ×ˢ Finset.range B ×ˢ Finset.Ico 1 C
  have h_eq_set : (⋃ j ∈ J, dyadicInterval a j) ∩ (dyadicSpikeEvent v' d')ᶜ =
      (⋃ j' ∈ P.image f, dyadicInterval (v' + d') j') := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_image, P, Finset.mem_product,
      Finset.mem_range, Finset.mem_Ico, exists_prop]
    constructor
    · rintro ⟨⟨j, hj, hxj⟩, hxnot⟩
      rw [dyadicInterval_split a v' j hav, Set.mem_iUnion] at hxj
      rcases hxj with ⟨q, hq⟩
      rw [Set.mem_iUnion] at hq
      rcases hq with ⟨hq_mem, hxq⟩
      rw [Finset.mem_range] at hq_mem
      have hja : j < 2 ^ a := hJ j hj
      have hk : j * B + q < 2 ^ v' := by
        have hmul : j * B + B ≤ 2 ^ a * B := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right B hja
        have hpow : 2 ^ a * B = 2 ^ v' := by
          simp only [B]
          rw [← pow_add, Nat.add_sub_cancel' hav]
        omega
      have hmem : x ∈ dyadicInterval v' (j * B + q) ∩ (dyadicSpikeEvent v' d')ᶜ := ⟨hxq, hxnot⟩
      rw [dyadicInterval_inter_compl_dyadicSpikeEvent v' d' (j * B + q) hk, Set.mem_iUnion] at hmem
      rcases hmem with ⟨r, hr⟩
      rw [Set.mem_iUnion] at hr
      rcases hr with ⟨hr_mem, hxr⟩
      rw [Finset.mem_Ico] at hr_mem
      exact ⟨f (j, q, r), ⟨⟨j, q, r⟩, ⟨hj, hq_mem, hr_mem⟩, rfl⟩, hxr⟩
    · rintro ⟨j', ⟨⟨j, q, r⟩, ⟨hj, hq, hr1, hr2⟩, rfl⟩, hxr⟩
      dsimp only at hj hq hr1 hr2
      have hja : j < 2 ^ a := hJ j hj
      have hk : j * B + q < 2 ^ v' := by
        have hmul : j * B + B ≤ 2 ^ a * B := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right B hja
        have hpow : 2 ^ a * B = 2 ^ v' := by
          simp only [B]
          rw [← pow_add, Nat.add_sub_cancel' hav]
        omega
      have hmem : x ∈ dyadicInterval v' (j * B + q) ∩ (dyadicSpikeEvent v' d')ᶜ := by
        rw [dyadicInterval_inter_compl_dyadicSpikeEvent v' d' (j * B + q) hk, Set.mem_iUnion]
        refine ⟨r, ?_⟩
        rw [Set.mem_iUnion]
        exact ⟨Finset.mem_Ico.mpr ⟨hr1, hr2⟩, hxr⟩
      refine ⟨⟨j, hj, ?_⟩, hmem.2⟩
      rw [dyadicInterval_split a v' j hav, Set.mem_iUnion]
      refine ⟨q, ?_⟩
      rw [Set.mem_iUnion]
      exact ⟨Finset.mem_range.mpr hq, hmem.1⟩
  refine ⟨P.image f, ?_, h_eq_set, ?_⟩
  · intro j' hj'
    rw [Finset.mem_image] at hj'
    rcases hj' with ⟨⟨j, q, r⟩, hp, rfl⟩
    simp only [P, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp
    rcases hp with ⟨hj, hq, _, hr⟩
    have hja : j < 2 ^ a := hJ j hj
    have h1 : j * B + q < 2 ^ v' := by
      have hmul : j * B + B ≤ 2 ^ a * B := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right B hja
      have hpow : 2 ^ a * B = 2 ^ v' := by
        simp only [B]
        rw [← pow_add, Nat.add_sub_cancel' hav]
      omega
    have h2 : (j * B + q) * C + r < 2 ^ (v' + d') := by
      have hmul : (j * B + q) * C + C ≤ 2 ^ v' * C := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right C h1
      have hpow : 2 ^ v' * C = 2 ^ (v' + d') := by
        simp only [C]
        rw [← pow_add]
      omega
    exact h2
  · rw [h_eq_set]
    have hdisj1 : (P.image f : Set ℕ).PairwiseDisjoint (dyadicInterval (v' + d')) :=
      (dyadicInterval_pairwise_disjoint (v' + d')).subset (Set.subset_univ _)
    have hdisj2 : (J : Set ℕ).PairwiseDisjoint (dyadicInterval a) :=
      (dyadicInterval_pairwise_disjoint a).subset (Set.subset_univ _)
    rw [measure_biUnion_finset hdisj1 (fun _ _ => measurableSet_Ico),
        measure_biUnion_finset hdisj2 (fun _ _ => measurableSet_Ico)]
    simp_rw [volume_dyadicInterval, Finset.sum_const, nsmul_eq_mul]
    have hinj : Set.InjOn f P := by
      rintro ⟨j₁, q₁, r₁⟩ hp₁ ⟨j₂, q₂, r₂⟩ hp₂ heq
      simp only [P, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
        Finset.mem_Ico] at hp₁ hp₂
      rcases hp₁ with ⟨_, hq₁, _, hr₁⟩
      rcases hp₂ with ⟨_, hq₂, _, hr₂⟩
      dsimp only [f] at heq
      have hr_eq : r₁ = r₂ := by
        have h1 := congrArg (· % C) heq
        simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] using h1
      have hdiv : j₁ * B + q₁ = j₂ * B + q₂ := by
        have hC_pos : 0 < C := Nat.pos_of_ne_zero (by positivity)
        exact Nat.eq_of_mul_eq_mul_right hC_pos (by omega)
      have hq_eq : q₁ = q₂ := by
        have h1 := congrArg (· % B) hdiv
        simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] using h1
      have hj_eq : j₁ = j₂ := by
        have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
        exact Nat.eq_of_mul_eq_mul_right hB_pos (by omega)
      simp [hj_eq, hq_eq, hr_eq]
    rw [Finset.card_image_of_injOn hinj]
    simp only [P, Finset.card_product, Finset.card_range, Nat.card_Ico]
    have h1C : 1 ≤ C := Nat.one_le_pow d' 2 (by norm_num)
    have hsub : ((C - 1 : ℕ) : ENNReal) = ENNReal.ofReal ((2 : ℝ) ^ d' - 1) := by
      rw [← ENNReal.ofReal_natCast (C - 1), Nat.cast_sub h1C]
      simp [C]
    have hB_eq : ((B : ℕ) : ENNReal) = ENNReal.ofReal ((2 : ℝ) ^ (v' - a)) := by
      rw [← ENNReal.ofReal_natCast B]
      simp [B]
    rw [Nat.cast_mul, Nat.cast_mul, hB_eq, hsub]
    have h_assoc : (J.card : ENNReal) * (ENNReal.ofReal ((2 : ℝ) ^ (v' - a)) *
        ENNReal.ofReal ((2 : ℝ) ^ d' - 1)) * ENNReal.ofReal ((2 : ℝ) ^ (-((v' + d' : ℕ) : ℤ))) =
        (J.card : ENNReal) * ENNReal.ofReal ((2 : ℝ) ^ (-(a : ℤ))) *
          ENNReal.ofReal (1 - (2 : ℝ) ^ (-(d' : ℤ))) := by
      rw [mul_assoc (J.card : ENNReal), mul_assoc (J.card : ENNReal)]
      congr 1
      have h2d_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d' := by
        exact_mod_cast h1C
      rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (sub_nonneg.mpr h2d_ge1)),
          ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow_va : (2 : ℝ) ^ (v' - a) * (2 : ℝ) ^ a = (2 : ℝ) ^ v' := by
        rw [← pow_add, Nat.sub_add_cancel hav]
      have h2vd_pos : (0 : ℝ) < (2 : ℝ) ^ (v' + d') := by positivity
      have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d' := by positivity
      have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
      rw [zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
      rw [pow_add (2 : ℝ) v' d']
      field_simp
      nlinarith
    exact h_assoc

private def spikeLevel (m : ℕ) (v d : Fin m → ℕ) : ℕ :=
  match m with
  | 0 => 0
  | k + 1 => v (Fin.last k) + d (Fin.last k)

private lemma volume_inter_compl_dyadicSpikeEvent_aux (m : ℕ) (v d : Fin m → ℕ)
    (hd : ∀ i, 1 ≤ d i) (hsep : ∀ i j : Fin m, i < j → v i + d i ≤ v j) :
    ∃ J : Finset ℕ, (∀ j ∈ J, j < 2 ^ spikeLevel m v d) ∧
      Set.Ico (0 : ℝ) 1 ∩ ⋂ i, (dyadicSpikeEvent (v i) (d i))ᶜ =
        (⋃ j ∈ J, dyadicInterval (spikeLevel m v d) j) ∧
      volume (Set.Ico (0 : ℝ) 1 ∩ ⋂ i, (dyadicSpikeEvent (v i) (d i))ᶜ) =
        ∏ i, ENNReal.ofReal (1 - (2 : ℝ) ^ (-(d i : ℤ))) := by
  induction m with
  | zero =>
    refine ⟨{0}, ?_, ?_, ?_⟩
    · intro j hj
      simp only [Finset.mem_singleton] at hj
      subst hj
      simp [spikeLevel]
    · simp [spikeLevel, dyadicInterval_zero_zero]
    · simp
  | succ k ih =>
    let v₀ : Fin k → ℕ := fun i => v i.castSucc
    let d₀ : Fin k → ℕ := fun i => d i.castSucc
    have hd₀ : ∀ i, 1 ≤ d₀ i := fun i => hd i.castSucc
    have hsep₀ : ∀ i j : Fin k, i < j → v₀ i + d₀ i ≤ v₀ j := by
      intro i j hij
      exact hsep i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
    rcases ih v₀ d₀ hd₀ hsep₀ with ⟨J, hJ, hS_eq, hvol_eq⟩
    have h_inter : Set.Ico (0 : ℝ) 1 ∩ ⋂ i : Fin (k + 1), (dyadicSpikeEvent (v i) (d i))ᶜ =
        (Set.Ico (0 : ℝ) 1 ∩ ⋂ i : Fin k, (dyadicSpikeEvent (v₀ i) (d₀ i))ᶜ) ∩
          (dyadicSpikeEvent (v (Fin.last k)) (d (Fin.last k)))ᶜ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨⟨hx, fun i => h i.castSucc⟩, h (Fin.last k)⟩
      · rintro ⟨⟨hx, h₀⟩, hlast⟩
        exact ⟨hx, fun i => Fin.lastCases hlast h₀ i⟩
    have hav : spikeLevel k v₀ d₀ ≤ v (Fin.last k) := by
      cases k with
      | zero => simp [spikeLevel]
      | succ k' =>
        simp only [spikeLevel]
        exact hsep (Fin.last k').castSucc (Fin.last (k' + 1)) (Fin.castSucc_lt_last _)
    rcases dyadic_step (spikeLevel k v₀ d₀) (v (Fin.last k)) (d (Fin.last k))
        hav J hJ with ⟨J', hJ', hS', hvol'⟩
    refine ⟨J', hJ', ?_, ?_⟩
    · rw [h_inter, hS_eq]
      exact hS'
    · rw [h_inter, hS_eq, hvol', ← hS_eq, hvol_eq, Fin.prod_univ_castSucc]

theorem volume_inter_compl_dyadicSpikeEvent (m : ℕ) (v d : Fin m → ℕ) (hd : ∀ i, 1 ≤ d i)
    (hsep : ∀ i j : Fin m, i < j → v i + d i ≤ v j) :
    volume (Set.Ico (0 : ℝ) 1 ∩ ⋂ i, (dyadicSpikeEvent (v i) (d i))ᶜ) =
      ∏ i, ENNReal.ofReal (1 - (2 : ℝ) ^ (-(d i : ℤ))) := by
  obtain ⟨_, _, _, h⟩ := volume_inter_compl_dyadicSpikeEvent_aux m v d hd hsep
  exact h

end Ws50Indep
