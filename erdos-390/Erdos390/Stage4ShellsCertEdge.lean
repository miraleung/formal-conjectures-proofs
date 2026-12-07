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
public import Erdos390.Stage4ShellsCertGeom

/-!
# Stage 4.2 Shell Solver — Edge-Aligned Binning, Hole-Error Bounds, and `S3`/`H34`/`finMarginal`

This module defines the edge-aligned fine-bin map `qOf` (which assigns the `≤ 260` shells in
`Ico (A0 + 228 * hf) (25 * T0 / 100)` to fine bin `227` so that `finCut T0 ≤ k ↔ 228 ≤ qOf k`
holds identically on `U_good`), proves all partner/triple/difference/regime/cardinality lemmas
for `qOf`, and connects `ordConv` on `U_good` directly to `combinedBSplineSum` with explicit
`O(1 / T0)` error bounds for `S3_actual`, `H34_actual`, and `finMarginal`.
-/

@[expose] public section

open scoped Nat BigOperators
open Finset Erdos390Stage4ShellsCore Erdos390Stage4ShellsBin Erdos390Stage4ShellsBridge
open Erdos390Stage4ShellsPeel Erdos390Stage4ShellsCertCommon Erdos390Stage4ShellsCertGeom

namespace Erdos390Stage4ShellsCertEdge

/-! ### Part 1: Edge-Aligned Binning (`finCut`, `qOf`, `cOf`, `regOf'`, `S_bdy`) -/

/-- Canonical finishing-shell cutoff `⌊0.25 T0⌋`. -/
def finCut (T0 : ℕ) : ℕ := 25 * T0 / 100

/-- Edge-aligned fine-bin index: reassigns the `≤ 260` shells with `fineBin k = 228` and
`k < finCut T0` to fine bin `227`, making `finCut T0 ≤ k ↔ 228 ≤ qOf T0 k_split k` exact. -/
def qOf (T0 k_split k : ℕ) : ℕ :=
  if k < finCut T0 ∧ fineBin T0 k_split k = 228 then 227 else fineBin T0 k_split k

/-- Edge-aligned coarse-bin index `i ∈ [0, 118)`. -/
def cOf (T0 k_split k : ℕ) : ℕ := qOf T0 k_split k / 6

/-- Exact 4-regime classification aligned to `finCut T0`:
`0` if `T - k ∉ Icc A B`, `1` if `k_split ≤ T - k ≤ B`,
`2` if `finCut T0 ≤ T - k < k_split`, `3` if `A ≤ T - k < finCut T0`. -/
def regOf' (T0 T A B k_split k : ℕ) : Fin 4 :=
  if T < k + A ∨ B < T - k then 0
  else if k_split ≤ T - k then 1
  else if finCut T0 ≤ T - k then 2
  else 3

/-- Boundary strip of half-width `2000` around every fine-bin endpoint `A0 + q * hf` (`q ≤ 708`). -/
def S_bdy (T0 k_split : ℕ) : Finset ℕ :=
  (Finset.range 709).biUnion fun q =>
    Finset.Ico (A0 T0 k_split + q * hf T0 - 2000) (A0 T0 k_split + q * hf T0 + 2000)

/-- Tighter `ℤ` grid-point sandwich `|19200 * (A0 + m * hf) - 16 * (72 + m) * T0| ≤ 10^6`. -/
lemma grid_point_19200_tight {T0 k_split m : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hm : m ≤ 708) :
    16 * (72 + (m : ℤ)) * (T0 : ℤ) - 15 * 10 ^ 6 ≤
      19200 * ((A0 T0 k_split : ℤ) + (m : ℤ) * (hf T0 : ℤ)) ∧
    19200 * ((A0 T0 k_split : ℤ) + (m : ℤ) * (hf T0 : ℤ)) ≤
      16 * (72 + (m : ℤ)) * (T0 : ℤ) + 15 * 10 ^ 6 := by
  have h348 : (A0 T0 k_split : ℤ) + 348 * (hf T0 : ℤ) = (k_split : ℤ) := by
    exact_mod_cast A0_add_348_hf hT0 hks_lo
  have hhf_lo : (T0 : ℤ) + 1201 ≤ 1200 * (hf T0 : ℤ) := by unfold hf; omega
  have hhf_hi : 1200 * (hf T0 : ℤ) ≤ (T0 : ℤ) + 2400 := by unfold hf; omega
  have hrew : 19200 * ((A0 T0 k_split : ℤ) + (m : ℤ) * (hf T0 : ℤ)) =
      19200 * (k_split : ℤ) + 16 * ((m : ℤ) - 348) * (1200 * (hf T0 : ℤ)) := by
    rw [← h348]; ring
  rw [hrew]
  have hks1 : 192 * (35 * (T0 : ℤ)) - 60000 ≤ 19200 * (k_split : ℤ) := by omega
  have hks2 : 19200 * (k_split : ℤ) ≤ 192 * (35 * (T0 : ℤ)) + 60000 := by omega
  have hm1 : -360 ≤ (m : ℤ) - 348 := by omega
  have hm2 : (m : ℤ) - 348 ≤ 360 := by omega
  have hdiff_lo : ((m : ℤ) - 348) * (1200 * (hf T0 : ℤ)) ≥
      ((m : ℤ) - 348) * (T0 : ℤ) - 360 * 2400 := by nlinarith only [hhf_lo, hhf_hi, hm1, hm2]
  have hdiff_hi : ((m : ℤ) - 348) * (1200 * (hf T0 : ℤ)) ≤
      ((m : ℤ) - 348) * (T0 : ℤ) + 360 * 2400 := by nlinarith only [hhf_lo, hhf_hi, hm1, hm2]
  constructor <;> linarith only [hks1, hks2, hdiff_lo, hdiff_hi]

lemma A0_add_228_le_finCut {T0 k_split : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hks_hi : k_split ≤ 35 * T0 / 100 + 2) :
    A0 T0 k_split + 228 * hf T0 < finCut T0 := by
  unfold A0 hf finCut; omega

lemma finCut_lt_A0_add_229 {T0 k_split : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) :
    finCut T0 < A0 T0 k_split + 229 * hf T0 := by
  unfold A0 hf finCut; omega

lemma qOf_lt_708 {T0 B k_split k : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hB_hi : B ≤ 65 * T0 / 100 + 2) (hks_lo : 35 * T0 / 100 - 2 ≤ k_split)
    (hkB : k ≤ B) :
    qOf T0 k_split k < 708 := by
  have h := fineBin_lt_708 hT0 hB_hi hks_lo hkB
  unfold qOf
  split_ifs <;> omega

lemma cOf_lt_118 {T0 B k_split k : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hB_hi : B ≤ 65 * T0 / 100 + 2) (hks_lo : 35 * T0 / 100 - 2 ≤ k_split)
    (hkB : k ≤ B) :
    cOf T0 k_split k < 118 := by
  have h := qOf_lt_708 hT0 hB_hi hks_lo hkB
  unfold cOf; omega

lemma qOf_mono {T0 A k_split k l : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A)
    (_hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (_hAk : A ≤ k) (hkl : k ≤ l) :
    qOf T0 k_split k ≤ qOf T0 k_split l := by
  have hA0 := A0_lt_A hT0 hA_lo hks_hi
  have hhf : 0 < hf T0 := by unfold hf; omega
  have hfb : fineBin T0 k_split k ≤ fineBin T0 k_split l :=
    Nat.div_le_div_right (Nat.sub_le_sub_right hkl _)
  unfold qOf
  split_ifs with h1 h2 h3
  · omega
  · omega
  · have hlt228 : fineBin T0 k_split k ≤ 228 := by omega
    by_cases h228 : fineBin T0 k_split k = 228
    · exfalso; exact h1 ⟨by omega, h228⟩
    · omega
  · exact hfb

lemma finCut_le_iff_qOf {T0 A k_split k : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hAk : A ≤ k) :
    finCut T0 ≤ k ↔ 228 ≤ qOf T0 k_split k := by
  have hA0 := A0_lt_A hT0 hA_lo hks_hi
  have h228 := A0_add_228_le_finCut hT0 hks_hi
  have h229 := finCut_lt_A0_add_229 hT0 hks_lo
  have hhf : 0 < hf T0 := by unfold hf; omega
  unfold qOf
  split_ifs with h
  · constructor <;> intro <;> omega
  · constructor
    · intro hge
      have hge' : 228 * hf T0 ≤ k - A0 T0 k_split := by omega
      exact (Nat.le_div_iff_mul_le hhf).mpr hge'
    · intro hq
      by_contra hlt
      push Not at hlt
      have hlt229 : fineBin T0 k_split k < 229 := by
        unfold fineBin
        exact (Nat.div_lt_iff_lt_mul hhf).mpr (by omega)
      have heq : fineBin T0 k_split k = 228 := by omega
      exact h ⟨hlt, heq⟩

lemma qOf_lt_348_iff {T0 A k_split k : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hAk : A ≤ k) :
    qOf T0 k_split k < 348 ↔ k < k_split := by
  have h := fineBin_lt_348_iff hT0 hA_lo hks_lo hks_hi hAk
  unfold qOf
  split_ifs with h1
  · constructor
    · intro _; exact h.mp (by omega)
    · intro _; omega
  · exact h

lemma qOf_coord_bounds {T0 A B k_split k : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hAk : A ≤ k) (hkB : k ≤ B) :
    let q := qOf T0 k_split k
    ((72 + (q : ℝ)) / 1200) - 2000 / (T0 : ℝ) ≤ (k : ℝ) / (T0 : ℝ) ∧
    (k : ℝ) / (T0 : ℝ) ≤ ((72 + (q : ℝ) + 1) / 1200) + 2000 / (T0 : ℝ) := by
  intro q
  by_cases h : k < finCut T0 ∧ fineBin T0 k_split k = 228
  · have hq_eq : q = 227 := by dsimp only [q, qOf]; rw [ite_eq_left h]
    rw [hq_eq]
    have hfb := fineBin_coord_bounds hT0 hA_lo hB_hi hks_lo hks_hi hAk hkB
    rw [h.2] at hfb
    have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_le : (k : ℝ) / (T0 : ℝ) ≤ (72 + (227 : ℝ) + 1) / 1200 := by
      rw [div_le_iff₀ hT0_pos]
      have hnat : 4 * k ≤ T0 := by unfold finCut at h; omega
      have hR : 4 * (k : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hnat
      linarith
    constructor
    · linarith [hfb.1]
    · have : (0 : ℝ) ≤ 2000 / (T0 : ℝ) := by positivity
      linarith
  · have hq_eq : q = fineBin T0 k_split k := by dsimp only [q, qOf]; rw [ite_eq_right h]
    rw [hq_eq]
    exact fineBin_coord_bounds hT0 hA_lo hB_hi hks_lo hks_hi hAk hkB

lemma qOf_int_19200_bounds {T0 A B k_split k : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hAk : A ≤ k) (hkB : k ≤ B) :
    let q := qOf T0 k_split k
    16 * (72 + (q : ℤ)) * (T0 : ℤ) - 15 * 10 ^ 6 ≤ 19200 * (k : ℤ) ∧
    19200 * (k : ℤ) ≤ 16 * (73 + (q : ℤ)) * (T0 : ℤ) + 15 * 10 ^ 6 := by
  intro q
  have hA0 := A0_lt_A hT0 hA_lo hks_hi
  have hhf : 0 < hf T0 := by unfold hf; omega
  have hfb_lt : fineBin T0 k_split k < 708 := fineBin_lt_708 hT0 hB_hi hks_lo hkB
  have hlo_n : A0 T0 k_split + fineBin T0 k_split k * hf T0 ≤ k := by
    have := Nat.div_mul_le_self (k - A0 T0 k_split) (hf T0)
    unfold fineBin; omega
  have hhi_n : k < A0 T0 k_split + (fineBin T0 k_split k + 1) * hf T0 := by
    have := Nat.lt_mul_div_succ (k - A0 T0 k_split) hhf
    rw [Nat.mul_comm] at this
    unfold fineBin; omega
  have hlo_z : (A0 T0 k_split : ℤ) + (fineBin T0 k_split k : ℤ) * (hf T0 : ℤ) ≤ (k : ℤ) := by
    exact_mod_cast hlo_n
  have hhi_z : (k : ℤ) < (A0 T0 k_split : ℤ) + ((fineBin T0 k_split k : ℤ) + 1) * (hf T0 : ℤ) := by
    have : k < A0 T0 k_split + (fineBin T0 k_split k + 1) * hf T0 := hhi_n
    exact_mod_cast this
  by_cases h : k < finCut T0 ∧ fineBin T0 k_split k = 228
  · have hq_eq : q = 227 := by dsimp only [q, qOf]; rw [ite_eq_left h]
    rw [hq_eq]
    have hgp := grid_point_19200_tight hT0 hks_lo hks_hi (m := 228) (by omega)
    rw [h.2] at hlo_z
    simp only [Nat.cast_ofNat] at hgp hlo_z ⊢
    have hk_fin : 19200 * (k : ℤ) ≤ 16 * 300 * (T0 : ℤ) := by unfold finCut at h; omega
    constructor
    · have : 16 * (72 + (227 : ℤ)) * (T0 : ℤ) ≤ 16 * (72 + (228 : ℤ)) * (T0 : ℤ) := by omega
      linarith only [hlo_z, hgp.1, this]
    · linarith only [hk_fin]
  · have hq_eq : q = fineBin T0 k_split k := by dsimp only [q, qOf]; rw [ite_eq_right h]
    rw [hq_eq]
    have hgp1 := grid_point_19200_tight hT0 hks_lo hks_hi (m := fineBin T0 k_split k) (by omega)
    have hgp2 := grid_point_19200_tight hT0 hks_lo hks_hi (m := fineBin T0 k_split k + 1) (by omega)
    push_cast at hgp2
    constructor
    · linarith only [hlo_z, hgp1.1]
    · linarith only [hhi_z, hgp2.2]

/-- Every `k ∈ U_good` has `regOf' k` contained in `regMask tL_num tR_num (qOf k)`. -/
theorem qOf_regOf'_mem_regMask {T0 T A B k_split k tL_num tR_num : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ tR_num * T0)
    (htL_lo : 4800 ≤ tL_num) (ht_le : tL_num ≤ tR_num)
    (hkU : k ∈ U_good T0 T A B k_split) :
    regMask tL_num tR_num (qOf T0 k_split k) (regOf' T0 T A B k_split k) = true := by
  have hkI : k ∈ Finset.Icc A B := (Finset.mem_sdiff.mp hkU).1
  have ⟨hAk, hkB⟩ := Finset.mem_Icc.mp hkI
  have hT_ge75 : 75 * T0 / 100 ≤ T := by
    have := le_trans (Nat.mul_le_mul_right T0 htL_lo) hT_lo; omega
  have hT_lo_z : 3 * (tL_num : ℤ) * (T0 : ℤ) ≤ 19200 * (T : ℤ) := by
    have : (tL_num : ℤ) * (T0 : ℤ) ≤ 6400 * (T : ℤ) := by exact_mod_cast hT_lo
    linarith
  have hT_hi_z : 19200 * (T : ℤ) ≤ 3 * (tR_num : ℤ) * (T0 : ℤ) := by
    have : 6400 * (T : ℤ) ≤ (tR_num : ℤ) * (T0 : ℤ) := by exact_mod_cast hT_hi
    linarith
  by_cases hedge : k < finCut T0 ∧ fineBin T0 k_split k = 228
  · -- Edge case `k ∈ I_edge`: `qOf k = 227`, and `T - k > 0.50 T0 > k_split`.
    have hq_eq : qOf T0 k_split k = 227 := by unfold qOf; rw [ite_eq_left hedge]
    rw [hq_eq]
    have hTk_gt_ks : k_split ≤ T - k := by unfold finCut at hedge; omega
    have hTk_gt_A : k + A ≤ T := by unfold finCut at hedge; omega
    unfold regOf'
    by_cases hBT : B < T - k
    · have h0 : T < k + A ∨ B < T - k := Or.inr hBT
      rw [ite_eq_left h0]
      simp only [regMask, Fin.val_zero, decide_eq_true_eq]
      left
      by_contra hlt
      push Not at hlt
      have hyhi1 : 3 * (tR_num : ℤ) ≤ 16 * 1079 - 1 := by omega
      have h1_z : 19200 * (T : ℤ) ≤ (16 * 1079 - 1) * (T0 : ℤ) :=
        le_trans hT_hi_z (mul_le_mul_of_nonneg_right hyhi1 (by omega))
      have hk_lo : 16 * 300 * (T0 : ℤ) - 15 * 10 ^ 6 ≤ 19200 * (k : ℤ) := by
        have hlo_n : A0 T0 k_split + 228 * hf T0 ≤ k := by
          have := Nat.div_mul_le_self (k - A0 T0 k_split) (hf T0)
          have hA0 := A0_lt_A hT0 hA_lo hks_hi
          have hdiv : (k - A0 T0 k_split) / hf T0 = 228 := hedge.2
          rw [hdiv] at this; omega
        have hlo_z : (A0 T0 k_split : ℤ) + 228 * (hf T0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hlo_n
        have hgp := grid_point_19200_tight hT0 hks_lo hks_hi (m := 228) (by omega)
        simp only [Nat.cast_ofNat] at hgp
        linarith only [hlo_z, hgp.1]
      have hB_z : 16 * 780 * (T0 : ℤ) - 60000 ≤ 19200 * (B : ℤ) := by omega
      have hT0_z : (10 ^ 12 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hT0
      have : 19200 * (T : ℤ) < 19200 * ((k : ℤ) + (B : ℤ)) := by
        linarith only [h1_z, hk_lo, hB_z, hT0_z]
      omega
    · have hnot0 : ¬(T < k + A ∨ B < T - k) := by omega
      rw [ite_eq_right hnot0, ite_eq_left hTk_gt_ks]
      simp only [regMask, Fin.val_one, decide_eq_true_eq]
      refine ⟨by omega, Or.inl ?_⟩
      -- If `ylo ≥ 16 * 780`, then `tL_num ≥ 5760`, so `T - k > peelB0 T0 - 2`, contradicting `U_good_symm`!
      by_contra hge
      push Not at hge
      have htL5760 : 5760 ≤ tL_num := by omega
      have hT90 : 90 * T0 / 100 ≤ T := by
        have := le_trans (Nat.mul_le_mul_right T0 htL5760) hT_lo; omega
      have hTk_mem : T - k ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hTkU : T - k ∈ U_good T0 T A B k_split :=
        U_good_symm (by omega) hT_ge75 hB_hi hkU hTk_mem
      have hTk_ub : T - k ≤ peelB0 T0 - 2 := (U_good_props hTkU).2.2.2.1
      unfold peelB0 at hTk_ub; unfold finCut at hedge
      omega
  · -- Non-edge case: `qOf k = fineBin k`.
    have hq_eq : qOf T0 k_split k = fineBin T0 k_split k := by unfold qOf; rw [ite_eq_right hedge]
    rw [hq_eq]
    by_cases hreg_eq : regOf' T0 T A B k_split k = regOf T0 T A B k_split k
    · rw [hreg_eq]
      exact regOf_mem_regMask hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_lo hT_hi htL_lo ht_le hAk hkB
    · -- Only difference is `A0 + 228 * hf ≤ T - k < finCut T0` where `regOf' k = 3` and `regOf k = 2`.
      have hdiff : ¬(T < k + A ∨ B < T - k) ∧ ¬(k_split ≤ T - k) ∧
          A0 T0 k_split + 228 * hf T0 ≤ T - k ∧ T - k < finCut T0 := by
        unfold regOf' regOf at hreg_eq
        have h228_lt := A0_add_228_le_finCut hT0 hks_hi
        by_cases h1 : T < k + A ∨ B < T - k
        · rw [ite_eq_left h1, ite_eq_left h1] at hreg_eq; exact absurd rfl hreg_eq
        · rw [ite_eq_right h1, ite_eq_right h1] at hreg_eq
          by_cases h2 : k_split ≤ T - k
          · rw [ite_eq_left h2, ite_eq_left h2] at hreg_eq; exact absurd rfl hreg_eq
          · rw [ite_eq_right h2, ite_eq_right h2] at hreg_eq
            by_cases h3 : finCut T0 ≤ T - k
            · rw [ite_eq_left h3, ite_eq_left (by omega)] at hreg_eq; exact absurd rfl hreg_eq
            · rw [ite_eq_right h3] at hreg_eq
              by_cases h4 : A0 T0 k_split + 228 * hf T0 ≤ T - k
              · exact ⟨h1, h2, h4, by omega⟩
              · rw [ite_eq_right h4] at hreg_eq; exact absurd rfl hreg_eq
      have h3 : regOf' T0 T A B k_split k = 3 := by
        unfold regOf'
        rw [ite_eq_right hdiff.1, ite_eq_right hdiff.2.1, ite_eq_right (by omega : ¬(finCut T0 ≤ T - k))]
      rw [h3]
      simp only [regMask, decide_eq_true_eq]
      have hq_bd := qOf_int_19200_bounds hT0 hA_lo hB_hi hks_lo hks_hi hAk hkB
      rw [hq_eq] at hq_bd
      have hT0_z : (10 ^ 12 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hT0
      constructor
      · -- `16 * 72 < yhi` follows since `A ≤ T - k`.
        by_contra hle
        have hlt := partner_lt_grid_of_yhi_le hT0 hA_lo hks_lo hks_hi hAk hT_hi (m := 0) (by omega)
          (by omega)
        have hA0 := A0_lt_A hT0 hA_lo hks_hi
        omega
      · -- `ylo ≤ 16 * 300` follows since `T - k < finCut T0 ≤ T0 / 4`.
        by_contra hgt
        have hylo1 : 16 * (373 + (fineBin T0 k_split k : ℤ)) + 1 ≤ 3 * (tL_num : ℤ) := by omega
        have h1_z : (16 * (373 + (fineBin T0 k_split k : ℤ)) + 1) * (T0 : ℤ) ≤ 19200 * (T : ℤ) :=
          le_trans (mul_le_mul_of_nonneg_right hylo1 (by omega)) hT_lo_z
        have hTk_z : 19200 * ((T - k : ℕ) : ℤ) ≤ 16 * 300 * (T0 : ℤ) := by
          have : T - k < finCut T0 := hdiff.2.2.2
          unfold finCut at this; omega
        have hsum : (k : ℤ) + ((T - k : ℕ) : ℤ) = (T : ℤ) := by omega
        linarith only [h1_z, hq_bd.2, hTk_z, hsum, hT0_z]

/-- Exact partner regime identity for `regOf'` and `qOf`. -/
theorem qOf_regOf'_partner {T0 T A B k_split k : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hAk : A ≤ k) (hkB : k ≤ B) (hkT : k ≤ T) :
    regOf' T0 T A B k_split (T - k) = partnerRegOf (qOf T0 k_split k) := by
  have hsub : T - (T - k) = k := Nat.sub_sub_self hkT
  have h348 := qOf_lt_348_iff hT0 hA_lo hks_lo hks_hi hAk
  have h228 := finCut_le_iff_qOf hT0 hA_lo hks_lo hks_hi hAk
  unfold regOf' partnerRegOf
  rw [hsub, ite_eq_right (by omega : ¬(T < T - k + A ∨ B < k))]
  by_cases h1 : 348 ≤ qOf T0 k_split k
  · rw [ite_eq_left (by omega), ite_eq_left h1]
  · rw [ite_eq_right (by omega), ite_eq_right h1]
    by_cases h2 : 228 ≤ qOf T0 k_split k
    · rw [ite_eq_left (h228.mpr h2), ite_eq_left h2]
    · rw [ite_eq_right (mt h228.mp h2), ite_eq_right h2]

lemma qOf_regOf'_ne_zero {T0 T A B k_split k : ℕ}
    (hATk : A ≤ T - k) (hTkB : T - k ≤ B) (hkT : k ≤ T) :
    regOf' T0 T A B k_split k ≠ 0 := by
  unfold regOf'
  rw [ite_eq_right (by omega)]
  split_ifs <;> decide

/-- Exact partner fine-bin bounds for `qOf`. -/
theorem partner_qOf_bounds {T0 T A B k_split k tL_num tR_num : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ tR_num * T0)
    (htL_lo : 4800 ≤ tL_num) (ht_le : tL_num ≤ tR_num)
    (hAk : A ≤ k) (hkB : k ≤ B) (hATk : A ≤ T - k) (hTkB : T - k ≤ B) (hkT : k ≤ T) :
    partnerQMin tL_num (qOf T0 k_split k) ≤ qOf T0 k_split (T - k) ∧
    qOf T0 k_split (T - k) ≤ partnerQMax tR_num (qOf T0 k_split k) := by
  have hfb := partner_fineBin_bounds hT0 hA_lo hB_hi hks_lo hks_hi hT_lo hT_hi htL_lo ht_le
    hAk hkB hATk hTkB hkT
  have hT_lo_z : 3 * (tL_num : ℤ) * (T0 : ℤ) ≤ 19200 * (T : ℤ) := by
    have : (tL_num : ℤ) * (T0 : ℤ) ≤ 6400 * (T : ℤ) := by exact_mod_cast hT_lo
    linarith
  have hT0_z : (10 ^ 12 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hT0
  have hq_k := qOf_int_19200_bounds hT0 hA_lo hB_hi hks_lo hks_hi hAk hkB
  have hq_Tk := qOf_int_19200_bounds hT0 hA_lo hB_hi hks_lo hks_hi hATk hTkB
  have hsum : (k : ℤ) + ((T - k : ℕ) : ℤ) = (T : ℤ) := by omega
  constructor
  · -- Lower bound: `partnerQMin tL_num (qOf k) ≤ qOf (T - k)` directly from `qOf_int_19200_bounds`!
    unfold partnerQMin
    by_contra hlt
    push Not at hlt
    dsimp only at hlt
    have h1 : (16 * (146 + (qOf T0 k_split k : ℤ) + (qOf T0 k_split (T - k) : ℤ)) + 1) * (T0 : ℤ) ≤
        19200 * (T : ℤ) :=
      le_trans (mul_le_mul_of_nonneg_right (by omega) (by omega)) hT_lo_z
    linarith only [h1, hq_k.2, hq_Tk.2, hsum, hT0_z]
  · -- Upper bound: `qOf (T - k) ≤ fineBin (T - k) ≤ partnerQMax tR_num (fineBin k) ≤ partnerQMax tR_num (qOf k)`.
    have hqTk_le : qOf T0 k_split (T - k) ≤ fineBin T0 k_split (T - k) := by
      unfold qOf; split_ifs <;> omega
    have hqk_le : qOf T0 k_split k ≤ fineBin T0 k_split k := by
      unfold qOf; split_ifs <;> omega
    have hmax_anti : partnerQMax tR_num (fineBin T0 k_split k) ≤ partnerQMax tR_num (qOf T0 k_split k) := by
      unfold partnerQMax
      have hle_z : (qOf T0 k_split k : ℤ) ≤ (fineBin T0 k_split k : ℤ) := by exact_mod_cast hqk_le
      exact min_le_min_left 707 (Int.toNat_le_toNat (by omega))
    exact le_trans hqTk_le (le_trans hfb.2 hmax_anti)

lemma partner_not_mem_Icc_of_out_qOf {T0 T A B k_split k tL_num tR_num : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ tR_num * T0)
    (htL_lo : 4800 ≤ tL_num) (ht_le : tL_num ≤ tR_num)
    (hkU : k ∈ U_good T0 T A B k_split)
    (hout : 3 * (tR_num : ℤ) - 16 * (72 + (qOf T0 k_split k : ℤ)) ≤ 16 * 72 ∨
      (16 * 780 ≤ 3 * (tL_num : ℤ) - 16 * (72 + (qOf T0 k_split k : ℤ) + 1) ∧
        qOf T0 k_split k ≤ 344)) :
    T - k ∉ Finset.Icc A B := by
  have hkI : k ∈ Finset.Icc A B := (Finset.mem_sdiff.mp hkU).1
  have ⟨hAk, _⟩ := Finset.mem_Icc.mp hkI
  by_cases hedge : k < finCut T0 ∧ fineBin T0 k_split k = 228
  · have hq : qOf T0 k_split k = 227 := by unfold qOf; rw [ite_eq_left hedge]
    rw [hq] at hout
    rcases hout with hlo | ⟨hhi, _⟩
    · omega
    · intro hmem
      have hT_ge75 : 75 * T0 / 100 ≤ T := by
        have := le_trans (Nat.mul_le_mul_right T0 htL_lo) hT_lo; omega
      have hTkU := U_good_symm (by omega) hT_ge75 hB_hi hkU hmem
      have hTk_ub := (U_good_props hTkU).2.2.2.1
      have htL5760 : 5760 ≤ tL_num := by omega
      have hT_ge90 : 5760 * T0 ≤ 6400 * T := le_trans (Nat.mul_le_mul_right T0 htL5760) hT_lo
      unfold peelB0 at hTk_ub; unfold finCut at hedge
      omega
  · have hq : qOf T0 k_split k = fineBin T0 k_split k := by unfold qOf; rw [ite_eq_right hedge]
    rw [hq] at hout
    exact partner_not_mem_Icc_of_out hT0 hA_lo hB_hi hks_lo hks_hi hT_lo hT_hi (by omega) hAk hout

lemma partner_mem_Icc_of_in_qOf {T0 T A B k_split k tL_num tR_num : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ tR_num * T0)
    (hAk : A ≤ k) (hkB : k ≤ B)
    (hin_lo : 16 * 72 < 3 * (tL_num : ℤ) - 16 * (72 + (qOf T0 k_split k : ℤ) + 1))
    (hin_hi : 3 * (tR_num : ℤ) - 16 * (72 + (qOf T0 k_split k : ℤ)) < 16 * 780) :
    T - k ∈ Finset.Icc A B := by
  have hq_bd := qOf_int_19200_bounds hT0 hA_lo hB_hi hks_lo hks_hi hAk hkB
  have hT_lo_z : 3 * (tL_num : ℤ) * (T0 : ℤ) ≤ 19200 * (T : ℤ) := by
    have : (tL_num : ℤ) * (T0 : ℤ) ≤ 6400 * (T : ℤ) := by exact_mod_cast hT_lo
    linarith
  have hT_hi_z : 19200 * (T : ℤ) ≤ 3 * (tR_num : ℤ) * (T0 : ℤ) := by
    have : 6400 * (T : ℤ) ≤ (tR_num : ℤ) * (T0 : ℤ) := by exact_mod_cast hT_hi
    linarith
  have hT0_z : (10 ^ 12 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hT0
  have hA_z : 19200 * (A : ℤ) ≤ 16 * 72 * (T0 : ℤ) + 40000 := by omega
  have hB_z : 16 * 780 * (T0 : ℤ) - 60000 ≤ 19200 * (B : ℤ) := by omega
  have h1 : (16 * (145 + (qOf T0 k_split k : ℤ)) + 1) * (T0 : ℤ) ≤ 19200 * (T : ℤ) :=
    le_trans (mul_le_mul_of_nonneg_right (by omega) (by omega)) hT_lo_z
  have h3 : 19200 * (T : ℤ) ≤ (16 * (852 + (qOf T0 k_split k : ℤ)) - 1) * (T0 : ℤ) :=
    le_trans hT_hi_z (mul_le_mul_of_nonneg_right (by omega) (by omega))
  rw [Finset.mem_Icc]
  have hlo_z : 19200 * ((k : ℤ) + (A : ℤ)) ≤ 19200 * (T : ℤ) := by
    linarith only [hA_z, h1, hq_bd.2, hT0_z]
  have hhi_z : 19200 * (T : ℤ) ≤ 19200 * ((k : ℤ) + (B : ℤ)) := by
    linarith only [hB_z, h3, hq_bd.1, hT0_z]
  omega

lemma S_bdy_card_le (T0 k_split : ℕ) : (S_bdy T0 k_split).card ≤ 3 * 10 ^ 6 := by
  unfold S_bdy
  calc ((Finset.range 709).biUnion _).card
      ≤ ∑ q ∈ Finset.range 709,
          (Finset.Ico (A0 T0 k_split + q * hf T0 - 2000) (A0 T0 k_split + q * hf T0 + 2000)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.range 709, 4000 := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [Nat.card_Ico]; omega
    _ = 709 * 4000 := by simp
    _ ≤ 3 * 10 ^ 6 := by decide

/-- Any shell `l ∈ Icc A B \ S_bdy` lies strictly inside its fine bin by at least `2000` on both sides,
and is NOT in `I_edge` (so `qOf l = fineBin l`). -/
lemma not_mem_S_bdy_bounds {T0 A B k_split l : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hAl : A ≤ l) (hlB : l ≤ B) (hnb : l ∉ S_bdy T0 k_split) :
    let q := fineBin T0 k_split l
    qOf T0 k_split l = q ∧
    A0 T0 k_split + q * hf T0 + 2000 ≤ l ∧
    l + 2000 ≤ A0 T0 k_split + (q + 1) * hf T0 := by
  intro q
  have hq_lt : q < 708 := fineBin_lt_708 hT0 hB_hi hks_lo hlB
  have hA0 := A0_lt_A hT0 hA_lo hks_hi
  have hhf : 0 < hf T0 := by unfold hf; omega
  have hlo : A0 T0 k_split + q * hf T0 ≤ l := by
    have := Nat.div_mul_le_self (l - A0 T0 k_split) (hf T0)
    dsimp only [q, fineBin] at this ⊢; omega
  have hhi : l < A0 T0 k_split + (q + 1) * hf T0 := by
    have := Nat.lt_mul_div_succ (l - A0 T0 k_split) hhf
    rw [Nat.mul_comm] at this
    dsimp only [q, fineBin] at this ⊢; omega
  have h1 : A0 T0 k_split + q * hf T0 + 2000 ≤ l := by
    by_contra hlt
    apply hnb
    rw [S_bdy, Finset.mem_biUnion]
    exact ⟨q, Finset.mem_range.mpr (by omega), Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have h2 : l + 2000 ≤ A0 T0 k_split + (q + 1) * hf T0 := by
    by_contra hlt
    apply hnb
    rw [S_bdy, Finset.mem_biUnion]
    exact ⟨q + 1, Finset.mem_range.mpr (by omega), Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hq_eq : qOf T0 k_split l = q := by
    unfold qOf
    split_ifs with h
    · exfalso
      have h228 := h.2
      have hfin_lt : finCut T0 ≤ A0 T0 k_split + 228 * hf T0 + 300 := by
        unfold A0 hf finCut; omega
      change A0 T0 k_split + fineBin T0 k_split l * hf T0 + 2000 ≤ l at h1
      rw [h228] at h1
      omega
    · rfl
  exact ⟨hq_eq, h1, h2⟩

/-- Exact triple fine-bin bounds for `qOf` whenever `l ∉ S_bdy` (works even for `k ∈ I_edge`!). -/
theorem triple_qOf_bounds_of_not_bdy {T0 T A B k_split k l tL_num tR_num : ℕ}
    (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ tR_num * T0)
    (_htR_hi : tR_num ≤ 6408) (_ht_le : tL_num ≤ tR_num)
    (hAk : A ≤ k) (hkB : k ≤ B) (hAl : A ≤ l) (hlB : l ≤ B)
    (hAz : A ≤ T - k - l) (hzB : T - k - l ≤ B) (hklT : k + l ≤ T)
    (hl_nb : l ∉ S_bdy T0 k_split) (hz_nb : T - k - l ∉ S_bdy T0 k_split) :
    let qk := qOf T0 k_split k
    let ql := qOf T0 k_split l
    let qz := qOf T0 k_split (T - k - l)
    let z_lo : ℤ := 3 * (tL_num : ℤ) - 16 * (144 + (qk : ℤ) + 1 + (ql : ℤ) + 1)
    let z_hi : ℤ := 3 * (tR_num : ℤ) - 16 * (144 + (qk : ℤ) + (ql : ℤ))
    (z_lo - 16 * 72) / 16 ≤ (qz : ℤ) ∧ (qz : ℤ) ≤ (z_hi - 16 * 72) / 16 := by
  intro qk ql qz z_lo z_hi
  have ⟨hl_q, hl_lo, hl_hi⟩ := not_mem_S_bdy_bounds hT0 hA_lo hB_hi hks_lo hks_hi hAl hlB hl_nb
  have ⟨hz_q, hz_lo, hz_hi⟩ := not_mem_S_bdy_bounds hT0 hA_lo hB_hi hks_lo hks_hi hAz hzB hz_nb
  have hqk_lt : qk < 708 := qOf_lt_708 hT0 hB_hi hks_lo hkB
  have hql_lt : ql < 708 := qOf_lt_708 hT0 hB_hi hks_lo hlB
  have hqz_lt : qz < 708 := qOf_lt_708 hT0 hB_hi hks_lo hzB
  have hqk_bd := qOf_int_19200_bounds hT0 hA_lo hB_hi hks_lo hks_hi hAk hkB
  have hgp_l1 := grid_point_19200_tight hT0 hks_lo hks_hi (m := ql) (by omega)
  have hgp_l2 := grid_point_19200_tight hT0 hks_lo hks_hi (m := ql + 1) (by omega)
  have hgp_z1 := grid_point_19200_tight hT0 hks_lo hks_hi (m := qz) (by omega)
  have hgp_z2 := grid_point_19200_tight hT0 hks_lo hks_hi (m := qz + 1) (by omega)
  push_cast at hgp_l2 hgp_z2
  have hl_hi_z : 19200 * (l : ℤ) ≤ 16 * (73 + (ql : ℤ)) * (T0 : ℤ) - 2 * 10 ^ 7 := by
    have h1 : (l : ℤ) + 2000 ≤ (A0 T0 k_split : ℤ) + ((ql : ℤ) + 1) * (hf T0 : ℤ) := by
      rw [← hl_q] at hl_hi; exact_mod_cast hl_hi
    linarith only [h1, hgp_l2.2]
  have hl_lo_z : 16 * (72 + (ql : ℤ)) * (T0 : ℤ) + 2 * 10 ^ 7 ≤ 19200 * (l : ℤ) := by
    have h1 : (A0 T0 k_split : ℤ) + (ql : ℤ) * (hf T0 : ℤ) + 2000 ≤ (l : ℤ) := by
      rw [← hl_q] at hl_lo; exact_mod_cast hl_lo
    linarith only [h1, hgp_l1.1]
  have hz_hi_z : 19200 * ((T - k - l : ℕ) : ℤ) ≤ 16 * (73 + (qz : ℤ)) * (T0 : ℤ) - 2 * 10 ^ 7 := by
    have h1 : ((T - k - l : ℕ) : ℤ) + 2000 ≤ (A0 T0 k_split : ℤ) + ((qz : ℤ) + 1) * (hf T0 : ℤ) := by
      rw [← hz_q] at hz_hi; exact_mod_cast hz_hi
    linarith only [h1, hgp_z2.2]
  have hz_lo_z : 16 * (72 + (qz : ℤ)) * (T0 : ℤ) + 2 * 10 ^ 7 ≤ 19200 * ((T - k - l : ℕ) : ℤ) := by
    have h1 : (A0 T0 k_split : ℤ) + (qz : ℤ) * (hf T0 : ℤ) + 2000 ≤ ((T - k - l : ℕ) : ℤ) := by
      rw [← hz_q] at hz_lo; exact_mod_cast hz_lo
    linarith only [h1, hgp_z1.1]
  have hT_lo_z : 3 * (tL_num : ℤ) * (T0 : ℤ) ≤ 19200 * (T : ℤ) := by
    have : (tL_num : ℤ) * (T0 : ℤ) ≤ 6400 * (T : ℤ) := by exact_mod_cast hT_lo
    linarith
  have hT_hi_z : 19200 * (T : ℤ) ≤ 3 * (tR_num : ℤ) * (T0 : ℤ) := by
    have : 6400 * (T : ℤ) ≤ (tR_num : ℤ) * (T0 : ℤ) := by exact_mod_cast hT_hi
    linarith
  have hsum : (k : ℤ) + (l : ℤ) + ((T - k - l : ℕ) : ℤ) = (T : ℤ) := by omega
  have hT0_z : (10 ^ 12 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hT0
  constructor
  · by_contra hlt
    have hmul : 16 * (219 + (qk : ℤ) + (ql : ℤ) + (qz : ℤ)) ≤ 3 * (tL_num : ℤ) := by omega
    have h1 : 16 * (219 + (qk : ℤ) + (ql : ℤ) + (qz : ℤ)) * (T0 : ℤ) ≤ 19200 * (T : ℤ) :=
      le_trans (mul_le_mul_of_nonneg_right hmul (by omega)) hT_lo_z
    linarith only [h1, hqk_bd.2, hl_hi_z, hz_hi_z, hsum, hT0_z]
  · by_contra hgt
    have hmul : 3 * (tR_num : ℤ) ≤ 16 * (216 + (qk : ℤ) + (ql : ℤ) + (qz : ℤ)) - 1 := by omega
    have h1 : 19200 * (T : ℤ) ≤ (16 * (216 + (qk : ℤ) + (ql : ℤ) + (qz : ℤ)) - 1) * (T0 : ℤ) :=
      le_trans hT_hi_z (mul_le_mul_of_nonneg_right hmul (by omega))
    linarith only [h1, hqk_bd.1, hl_lo_z, hz_lo_z, hsum, hT0_z]

/-- Exact triple in-interval criterion when `z_lo > 16*72` and `z_hi < 16*780`. -/
lemma triple_mem_Icc_of_in_qOf {T0 T A B k_split k l tL_num tR_num : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ tR_num * T0)
    (hAk : A ≤ k) (hkB : k ≤ B) (hAl : A ≤ l) (hlB : l ≤ B)
    (hin_lo : 16 * 72 < 3 * (tL_num : ℤ) - 16 * (144 + (qOf T0 k_split k : ℤ) + 1 + (qOf T0 k_split l : ℤ) + 1))
    (hin_hi : 3 * (tR_num : ℤ) - 16 * (144 + (qOf T0 k_split k : ℤ) + (qOf T0 k_split l : ℤ)) < 16 * 780) :
    k + l ≤ T ∧ T - k - l ∈ Finset.Icc A B := by
  have hqk := qOf_int_19200_bounds hT0 hA_lo hB_hi hks_lo hks_hi hAk hkB
  have hql := qOf_int_19200_bounds hT0 hA_lo hB_hi hks_lo hks_hi hAl hlB
  have hT_lo_z : 3 * (tL_num : ℤ) * (T0 : ℤ) ≤ 19200 * (T : ℤ) := by
    have : (tL_num : ℤ) * (T0 : ℤ) ≤ 6400 * (T : ℤ) := by exact_mod_cast hT_lo
    linarith
  have hT_hi_z : 19200 * (T : ℤ) ≤ 3 * (tR_num : ℤ) * (T0 : ℤ) := by
    have : 6400 * (T : ℤ) ≤ (tR_num : ℤ) * (T0 : ℤ) := by exact_mod_cast hT_hi
    linarith
  have hT0_z : (10 ^ 12 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hT0
  have hA_z : 19200 * (A : ℤ) ≤ 16 * 72 * (T0 : ℤ) + 40000 := by omega
  have hB_z : 16 * 780 * (T0 : ℤ) - 60000 ≤ 19200 * (B : ℤ) := by omega
  have h1 : (16 * (218 + (qOf T0 k_split k : ℤ) + (qOf T0 k_split l : ℤ)) + 1) * (T0 : ℤ) ≤
      19200 * (T : ℤ) :=
    le_trans (mul_le_mul_of_nonneg_right (by omega) (by omega)) hT_lo_z
  have h3 : 19200 * (T : ℤ) ≤ (16 * (924 + (qOf T0 k_split k : ℤ) + (qOf T0 k_split l : ℤ)) - 1) * (T0 : ℤ) :=
    le_trans hT_hi_z (mul_le_mul_of_nonneg_right (by omega) (by omega))
  have hlo_z : 19200 * ((k : ℤ) + (l : ℤ) + (A : ℤ)) ≤ 19200 * (T : ℤ) := by
    linarith only [hA_z, h1, hqk.2, hql.2, hT0_z]
  have hhi_z : 19200 * (T : ℤ) ≤ 19200 * ((k : ℤ) + (l : ℤ) + (B : ℤ)) := by
    linarith only [hB_z, h3, hqk.1, hql.1, hT0_z]
  rw [Finset.mem_Icc]
  omega

/-- Exact difference fine-bin bounds for `qOf` whenever `l ∉ S_bdy` and `k - l ∉ S_bdy`
(works even for `k ∈ I_edge`!). -/
theorem diff_qOf_bounds_of_not_bdy {T0 A B k_split k l : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hAk : A ≤ k) (hkB : k ≤ B) (hAl : A ≤ l) (hlB : l ≤ B)
    (hAd : A ≤ k - l) (hlk : l ≤ k)
    (hl_nb : l ∉ S_bdy T0 k_split) (hd_nb : k - l ∉ S_bdy T0 k_split) :
    let qk := qOf T0 k_split k
    let ql := qOf T0 k_split l
    let qd := qOf T0 k_split (k - l)
    (qk : ℤ) - (ql : ℤ) - 73 ≤ (qd : ℤ) ∧ (qd : ℤ) ≤ (qk : ℤ) - (ql : ℤ) - 71 := by
  intro qk ql qd
  have ⟨hl_q, hl_lo, hl_hi⟩ := not_mem_S_bdy_bounds hT0 hA_lo hB_hi hks_lo hks_hi hAl hlB hl_nb
  have ⟨hd_q, hd_lo, hd_hi⟩ := not_mem_S_bdy_bounds hT0 hA_lo hB_hi hks_lo hks_hi hAd (by omega) hd_nb
  by_cases hedge : k < finCut T0 ∧ fineBin T0 k_split k = 228
  · have hqk_eq : qk = 227 := by dsimp only [qk, qOf]; rw [ite_eq_left hedge]
    have hhf_pos : (0 : ℤ) < (hf T0 : ℤ) := by unfold hf; omega
    have hA0 := A0_lt_A hT0 hA_lo hks_hi
    have hk_lo_n : A0 T0 k_split + 228 * hf T0 ≤ k := by
      have := Nat.div_mul_le_self (k - A0 T0 k_split) (hf T0)
      have hdiv : (k - A0 T0 k_split) / hf T0 = 228 := hedge.2
      rw [hdiv] at this; omega
    have hk_hi_n : k ≤ A0 T0 k_split + 228 * hf T0 + 300 := by
      unfold finCut at hedge; unfold A0 hf; omega
    have h72_lo : 71 * (hf T0 : ℤ) < (A0 T0 k_split : ℤ) := by unfold A0 hf; omega
    have h72_hi : 72 * (hf T0 : ℤ) - (A0 T0 k_split : ℤ) ≤ 900 := by unfold A0 hf; omega
    have h72_pos : 0 < 72 * (hf T0 : ℤ) - (A0 T0 k_split : ℤ) := by unfold A0 hf; omega
    have hsub : ((k - l : ℕ) : ℤ) = (k : ℤ) - (l : ℤ) := by omega
    have hl_lo_z : (A0 T0 k_split : ℤ) + (ql : ℤ) * (hf T0 : ℤ) + 2000 ≤ (l : ℤ) := by
      rw [← hl_q] at hl_lo; exact_mod_cast hl_lo
    have hl_hi_z : (l : ℤ) + 2000 ≤ (A0 T0 k_split : ℤ) + ((ql : ℤ) + 1) * (hf T0 : ℤ) := by
      rw [← hl_q] at hl_hi; exact_mod_cast hl_hi
    have hd_lo_z : (A0 T0 k_split : ℤ) + (qd : ℤ) * (hf T0 : ℤ) + 2000 ≤ ((k - l : ℕ) : ℤ) := by
      rw [← hd_q] at hd_lo; exact_mod_cast hd_lo
    have hd_hi_z : ((k - l : ℕ) : ℤ) + 2000 ≤ (A0 T0 k_split : ℤ) + ((qd : ℤ) + 1) * (hf T0 : ℤ) := by
      rw [← hd_q] at hd_hi; exact_mod_cast hd_hi
    have hk_lo_z : (A0 T0 k_split : ℤ) + 228 * (hf T0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_lo_n
    have hk_hi_z : (k : ℤ) ≤ (A0 T0 k_split : ℤ) + 228 * (hf T0 : ℤ) + 300 := by exact_mod_cast hk_hi_n
    rw [hqk_eq]
    constructor
    · have hmul : (227 - (ql : ℤ) - 73) * (hf T0 : ℤ) < ((qd : ℤ) + 1) * (hf T0 : ℤ) := by
        linarith only [hk_lo_z, hl_hi_z, hd_hi_z, h72_pos, hsub, hhf_pos]
      have := lt_of_mul_lt_mul_right hmul hhf_pos.le
      omega
    · have hmul : (qd : ℤ) * (hf T0 : ℤ) < (227 - (ql : ℤ) - 70) * (hf T0 : ℤ) := by
        linarith only [hk_hi_z, hl_lo_z, hd_lo_z, h72_hi, hsub, hhf_pos]
      have := lt_of_mul_lt_mul_right hmul hhf_pos.le
      omega
  · have hqk_eq : qk = fineBin T0 k_split k := by dsimp only [qk, qOf]; rw [ite_eq_right hedge]
    have hql_eq : ql = fineBin T0 k_split l := hl_q
    have hqd_eq : qd = fineBin T0 k_split (k - l) := hd_q
    rw [hqk_eq, hql_eq, hqd_eq]
    exact diff_fineBin_bounds hT0 hA_lo hks_lo hks_hi hAk hAl hAd hlk

/-- Exact difference in-interval criterion when `qk - ql - 1 ≥ 72` and `qk - ql + 1 < 780`
(meaning `k - l ∈ Icc A B`). -/
lemma diff_mem_Icc_of_in_qOf {T0 A B k_split k l : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hAk : A ≤ k) (hkB : k ≤ B) (hAl : A ≤ l) (hlB : l ≤ B)
    (hl_nb : l ∉ S_bdy T0 k_split)
    (hlo : (72 : ℤ) ≤ (qOf T0 k_split k : ℤ) - (qOf T0 k_split l : ℤ) - 1)
    (hhi : (qOf T0 k_split k : ℤ) - (qOf T0 k_split l : ℤ) + 1 < 780) :
    l ≤ k ∧ k - l ∈ Finset.Icc A B := by
  have hqk := qOf_int_19200_bounds hT0 hA_lo hB_hi hks_lo hks_hi hAk hkB
  have hql := qOf_int_19200_bounds hT0 hA_lo hB_hi hks_lo hks_hi hAl hlB
  have ⟨hl_q, _, hl_hi⟩ := not_mem_S_bdy_bounds hT0 hA_lo hB_hi hks_lo hks_hi hAl hlB hl_nb
  have hA0 := A0_lt_A hT0 hA_lo hks_hi
  have hk_ge_q : A0 T0 k_split + qOf T0 k_split k * hf T0 ≤ k := by
    have h1 := Nat.div_mul_le_self (k - A0 T0 k_split) (hf T0)
    have hq_le : qOf T0 k_split k ≤ fineBin T0 k_split k := by unfold qOf; split_ifs <;> omega
    have h2 : qOf T0 k_split k * hf T0 ≤ fineBin T0 k_split k * hf T0 := Nat.mul_le_mul_right _ hq_le
    unfold fineBin at h2; omega
  have hl_hi' : l + 2000 ≤ A0 T0 k_split + (qOf T0 k_split l + 1) * hf T0 := by
    rw [hl_q]; exact hl_hi
  have hdiff_q : qOf T0 k_split l + 1 + 72 ≤ qOf T0 k_split k := by omega
  have hmul_q : (qOf T0 k_split l + 1) * hf T0 + 72 * hf T0 ≤ qOf T0 k_split k * hf T0 := by
    have := Nat.mul_le_mul_right (hf T0) hdiff_q
    rw [Nat.add_mul] at this; exact this
  have h72hf : A ≤ 72 * hf T0 + 2000 := by unfold hf; omega
  have hT0_z : (10 ^ 12 : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hT0
  have hB_z : 16 * 780 * (T0 : ℤ) - 60000 ≤ 19200 * (B : ℤ) := by omega
  have hhi_z : 19200 * (k : ℤ) ≤ 19200 * ((l : ℤ) + (B : ℤ)) := by
    have hdiff_le : 16 * (73 + (qOf T0 k_split k : ℤ)) * (T0 : ℤ) -
        16 * (72 + (qOf T0 k_split l : ℤ)) * (T0 : ℤ) ≤ 16 * 779 * (T0 : ℤ) := by
      nlinarith only [hhi, hT0_z]
    linarith only [hB_z, hqk.2, hql.1, hdiff_le, hT0_z]
  rw [Finset.mem_Icc]
  omega

/-- Fine-bin cardinality bounds for `qOf` on `U_good`:
`hf - 1500 ≤ |{k ∈ U_good : qOf k = q}| ≤ hf + 300`. -/
lemma qOf_bin_card_bounds {T0 T A B k_split q : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hq : q < 708) :
    let U' := U_good T0 T A B k_split
    hf T0 - 1500 ≤ (U'.filter (fun k => qOf T0 k_split k = q)).card ∧
    (U'.filter (fun k => qOf T0 k_split k = q)).card ≤ hf T0 + 300 := by
  intro U'
  have hSbad : (S_bad T0 T A B k_split).card ≤ 40 := S_bad_card_le hA_lo hB_hi
  have hA0 := A0_lt_A hT0 hA_lo hks_hi
  have hgrid_card : (gridInterval T0 k_split q).card = hf T0 := by
    unfold gridInterval; rw [Nat.card_Ico]
    have : (q + 1) * hf T0 = q * hf T0 + hf T0 := by ring
    omega
  have hedge_card : (Finset.Ico (A0 T0 k_split + 228 * hf T0) (finCut T0)).card ≤ 300 := by
    rw [Nat.card_Ico]; unfold A0 hf finCut; omega
  have hmem_iff : ∀ x ∈ U', x ∈ gridInterval T0 k_split q ↔ fineBin T0 k_split x = q := fun x hx =>
    mem_gridInterval_iff (by have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).1; omega)
  have hdiff_le : (gridInterval T0 k_split q \ U').card ≤ 1500 := by
    have hsub : gridInterval T0 k_split q \ U' ⊆ gridPref T0 k_split (q + 1) \ U' := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxG, hxU⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ?_, hxU⟩
      rcases Finset.mem_Ico.mp hxG with ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
    exact le_trans (Finset.card_le_card hsub)
      (gridPref_sdiff_U_card_le hT0 hA_hi hB_lo hks_lo hks_hi hSbad (by omega))
  constructor
  · -- Lower bound: split `q = 228` (`gridInterval 228 \ U' ⊆ S_bad`, `|I_edge| ≤ 300`) vs `q ≠ 228`.
    by_cases h228 : q = 228
    · subst h228
      have hsub : gridInterval T0 k_split 228 \
          (S_bad T0 T A B k_split ∪ Finset.Ico (A0 T0 k_split + 228 * hf T0) (finCut T0)) ⊆
          U'.filter (fun k => qOf T0 k_split k = 228) := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxG, hxNot⟩
        rcases Finset.mem_Ico.mp hxG with ⟨h1, h2⟩
        have hxI : x ∈ Finset.Icc A B := by
          rw [Finset.mem_Icc]; unfold A0 hf at h1 h2; omega
        have hxNS : x ∉ S_bad T0 T A B k_split := fun h => hxNot (Finset.mem_union_left _ h)
        have hxU : x ∈ U' := Finset.mem_sdiff.mpr ⟨hxI, hxNS⟩
        have hfb : fineBin T0 k_split x = 228 := (hmem_iff x hxU).mp hxG
        have hxge : finCut T0 ≤ x := by
          by_contra hlt
          exact hxNot (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨h1, by omega⟩))
        refine Finset.mem_filter.mpr ⟨hxU, ?_⟩
        unfold qOf
        rw [ite_eq_right (by omega), hfb]
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.le_card_sdiff
        (S_bad T0 T A B k_split ∪ Finset.Ico (A0 T0 k_split + 228 * hf T0) (finCut T0))
        (gridInterval T0 k_split 228)
      have h3 := Finset.card_union_le (S_bad T0 T A B k_split)
        (Finset.Ico (A0 T0 k_split + 228 * hf T0) (finCut T0))
      omega
    · have hsub : gridInterval T0 k_split q \ (gridInterval T0 k_split q \ U') ⊆
          U'.filter (fun k => qOf T0 k_split k = q) := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxG, hxNot⟩
        have hxU : x ∈ U' := by
          by_contra hnu; exact hxNot (Finset.mem_sdiff.mpr ⟨hxG, hnu⟩)
        have hfb : fineBin T0 k_split x = q := (hmem_iff x hxU).mp hxG
        refine Finset.mem_filter.mpr ⟨hxU, ?_⟩
        unfold qOf
        rw [ite_eq_right (by omega), hfb]
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.le_card_sdiff (gridInterval T0 k_split q \ U') (gridInterval T0 k_split q)
      omega
  · -- Upper bound: `U'.filter (qOf = q) ⊆ gridInterval q ∪ I_edge`.
    have hsub : U'.filter (fun k => qOf T0 k_split k = q) ⊆
        gridInterval T0 k_split q ∪ Finset.Ico (A0 T0 k_split + 228 * hf T0) (finCut T0) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxU, hqx⟩
      unfold qOf at hqx
      split_ifs at hqx with h
      · refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨?_, h.1⟩)
        have := Nat.div_mul_le_self (x - A0 T0 k_split) (hf T0)
        have hxA : A ≤ x := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1).1
        have hdiv : (x - A0 T0 k_split) / hf T0 = 228 := h.2; rw [hdiv] at this; omega
      · exact Finset.mem_union_left _ ((hmem_iff x hxU).mpr hqx)
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))

/-! ### Part 2: `ordConv` Hole-Error Bounds & Exact `S3`/`H34`/`finMarginal` Enclosures -/

lemma card_listsOfLen_sum_le (S : Finset ℕ) :
    ∀ m ≥ 1, ∀ s : ℕ, ((listsOfLen S m).filter (fun l => l.sum = s)).card ≤ S.card ^ (m - 1)
  | 0, hm, _ => by omega
  | 1, _, s => by
      have hsub : (listsOfLen S 1).filter (fun l => l.sum = s) ⊆ {[s]} := by
        intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hmem, hsum⟩
        have hlen : l.length = 1 := (mem_listsOfLen.mp hmem).1
        rcases List.length_eq_one_iff.mp hlen with ⟨x, rfl⟩
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        subst hsum; simp
      exact le_trans (Finset.card_le_card hsub) (by simp)
  | m + 2, _, s => by
      have hsub : (listsOfLen S (m + 2)).filter (fun l => l.sum = s) ⊆
          S.biUnion (fun x => ((listsOfLen S (m + 1)).filter (fun tl => tl.sum = s - x)).image (x :: ·)) := by
        intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hmem, hsum⟩
        rcases mem_listsOfLen.mp hmem with ⟨hlen, hel⟩
        cases l with
        | nil => simp at hlen
        | cons x tl =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.sum_cons] at hsum
          refine Finset.mem_biUnion.mpr ⟨x, hel x (by simp), Finset.mem_image.mpr ⟨tl, ?_, rfl⟩⟩
          exact Finset.mem_filter.mpr
            ⟨mem_listsOfLen.mpr ⟨hlen, fun y hy => hel y (by simp [hy])⟩, by omega⟩
      have ih := card_listsOfLen_sum_le S (m + 1) (by omega)
      calc ((listsOfLen S (m + 2)).filter (fun l => l.sum = s)).card
          ≤ (S.biUnion (fun x =>
              ((listsOfLen S (m + 1)).filter (fun tl => tl.sum = s - x)).image (x :: ·))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ x ∈ S, (((listsOfLen S (m + 1)).filter (fun tl => tl.sum = s - x)).image (x :: ·)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ x ∈ S, ((listsOfLen S (m + 1)).filter (fun tl => tl.sum = s - x)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ _x ∈ S, S.card ^ m := Finset.sum_le_sum fun x _ => ih (s - x)
        _ = S.card ^ (m + 1) := by simp [pow_succ']

lemma card_listsOfLen_sum_hit_le (S D : Finset ℕ) :
    ∀ m ≥ 2, ∀ s : ℕ,
      ((listsOfLen S m).filter (fun l => l.sum = s ∧ ∃ x ∈ l, x ∈ D)).card ≤
        m * D.card * S.card ^ (m - 2)
  | 0, hm, _ => by omega
  | 1, hm, _ => by omega
  | 2, _, s => by
      have hsub : (listsOfLen S 2).filter (fun l => l.sum = s ∧ ∃ x ∈ l, x ∈ D) ⊆
          (D.image (fun x => [x, s - x])) ∪ (D.image (fun y => [s - y, y])) := by
        intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hmem, hsum, z, hzl, hzD⟩
        have hlen : l.length = 2 := (mem_listsOfLen.mp hmem).1
        rcases l with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hzl
        rcases hzl with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, hzD, by congr; omega⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hzD, by congr; omega⟩)
      calc ((listsOfLen S 2).filter (fun l => l.sum = s ∧ ∃ x ∈ l, x ∈ D)).card
          ≤ ((D.image (fun x => [x, s - x])) ∪ (D.image (fun y => [s - y, y]))).card :=
            Finset.card_le_card hsub
        _ ≤ (D.image (fun x => [x, s - x])).card + (D.image (fun y => [s - y, y])).card :=
            Finset.card_union_le _ _
        _ ≤ D.card + D.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * D.card * S.card ^ 0 := by ring
  | m + 3, _, s => by
      have hsub : (listsOfLen S (m + 3)).filter (fun l => l.sum = s ∧ ∃ x ∈ l, x ∈ D) ⊆
          (D.biUnion (fun x => ((listsOfLen S (m + 2)).filter (fun tl => tl.sum = s - x)).image (x :: ·))) ∪
          (S.biUnion (fun x => ((listsOfLen S (m + 2)).filter
            (fun tl => tl.sum = s - x ∧ ∃ y ∈ tl, y ∈ D)).image (x :: ·))) := by
        intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hmem, hsum, z, hzl, hzD⟩
        rcases mem_listsOfLen.mp hmem with ⟨hlen, hel⟩
        cases l with
        | nil => simp at hlen
        | cons x tl =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.sum_cons] at hsum
          have htl_mem : tl ∈ listsOfLen S (m + 2) :=
            mem_listsOfLen.mpr ⟨hlen, fun y hy => hel y (by simp [hy])⟩
          simp only [List.mem_cons] at hzl
          rcases hzl with rfl | hztl
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z, hzD,
              Finset.mem_image.mpr ⟨tl, Finset.mem_filter.mpr ⟨htl_mem, by omega⟩, rfl⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hel x (by simp),
              Finset.mem_image.mpr ⟨tl, Finset.mem_filter.mpr ⟨htl_mem, by omega, z, hztl, hzD⟩, rfl⟩⟩)
      have ih := card_listsOfLen_sum_hit_le S D (m + 2) (by omega)
      have h1 : (D.biUnion (fun x =>
          ((listsOfLen S (m + 2)).filter (fun tl => tl.sum = s - x)).image (x :: ·))).card ≤
          D.card * S.card ^ (m + 1) := by
        calc _ ≤ ∑ x ∈ D, (((listsOfLen S (m + 2)).filter (fun tl => tl.sum = s - x)).image (x :: ·)).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ x ∈ D, ((listsOfLen S (m + 2)).filter (fun tl => tl.sum = s - x)).card :=
                Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ ≤ ∑ _x ∈ D, S.card ^ (m + 1) :=
                Finset.sum_le_sum fun x _ => card_listsOfLen_sum_le S (m + 2) (by omega) (s - x)
          _ = D.card * S.card ^ (m + 1) := by simp
      have h2 : (S.biUnion (fun x =>
          ((listsOfLen S (m + 2)).filter (fun tl => tl.sum = s - x ∧ ∃ y ∈ tl, y ∈ D)).image (x :: ·))).card ≤
          (m + 2) * D.card * S.card ^ (m + 1) := by
        calc _ ≤ ∑ x ∈ S, (((listsOfLen S (m + 2)).filter
                (fun tl => tl.sum = s - x ∧ ∃ y ∈ tl, y ∈ D)).image (x :: ·)).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ x ∈ S, ((listsOfLen S (m + 2)).filter
                (fun tl => tl.sum = s - x ∧ ∃ y ∈ tl, y ∈ D)).card :=
                Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ ≤ ∑ _x ∈ S, (m + 2) * D.card * S.card ^ m :=
                Finset.sum_le_sum fun x _ => ih (s - x)
          _ = S.card * ((m + 2) * D.card * S.card ^ m) := by simp
          _ = (m + 2) * D.card * S.card ^ (m + 1) := by rw [pow_succ']; ring
      have h3 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h4 : D.card * S.card ^ (m + 1) + (m + 2) * D.card * S.card ^ (m + 1) =
          (m + 3) * D.card * S.card ^ (m + 3 - 2) := by
        have : m + 3 - 2 = m + 1 := by omega
        rw [this]; ring
      exact le_trans h3 (by rw [← h4]; exact Nat.add_le_add h1 h2)

/-- Difference between `ordConv G m f s` and `ordConv (G ∩ U') m f s` when `0 ≤ f x ≤ M`. -/
theorem ordConv_sdiff_bound {G U' : Finset ℕ} {f : ℕ → ℝ} {M : ℝ}
    (hf_nn : ∀ x ∈ G, 0 ≤ f x) (hf_le : ∀ x ∈ G, f x ≤ M) (hM : 0 ≤ M)
    {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    ordConv G m f s - ordConv (G ∩ U') m f s ≤
      if m = 1 then M else (m : ℝ) * ((G \ U').card : ℝ) * (G.card : ℝ) ^ (m - 2) * M ^ m := by
  have hsub : (listsOfLen (G ∩ U') m).filter (fun l => l.sum = s) ⊆
      (listsOfLen G m).filter (fun l => l.sum = s) := by
    intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hmem, hsum⟩
    rcases mem_listsOfLen.mp hmem with ⟨hlen, hel⟩
    exact Finset.mem_filter.mpr ⟨mem_listsOfLen.mpr ⟨hlen, fun x hx => (Finset.mem_inter.mp (hel x hx)).1⟩, hsum⟩
  unfold ordConv ordLists
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hterm : ∀ l ∈ (listsOfLen G m).filter (fun l => l.sum = s) \
      (listsOfLen (G ∩ U') m).filter (fun l => l.sum = s),
      (l.map f).prod ≤ M ^ m := by
    intro l hl
    rcases mem_listsOfLen.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hl).1).1 with ⟨hlen, hel⟩
    have haux : ∀ xs : List ℕ, (∀ x ∈ xs, x ∈ G) → (xs.map f).prod ≤ M ^ xs.length := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons y ys ih =>
        intro hxs
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        have hys : ∀ x ∈ ys, x ∈ G := fun x hx => hxs x (by simp [hx])
        exact mul_le_mul (hf_le y (hxs y (by simp))) (ih hys)
          (List.prod_nonneg fun z hz => by
            rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩; exact hf_nn x (hys x hx)) hM
    rw [← hlen]; exact haux l hel
  have hsum_le : ∑ l ∈ (listsOfLen G m).filter (fun l => l.sum = s) \
      (listsOfLen (G ∩ U') m).filter (fun l => l.sum = s), (l.map f).prod ≤
      (((listsOfLen G m).filter (fun l => l.sum = s) \
        (listsOfLen (G ∩ U') m).filter (fun l => l.sum = s)).card : ℝ) * M ^ m := by
    calc _ ≤ ∑ _l ∈ _, M ^ m := Finset.sum_le_sum hterm
      _ = _ := by simp
  have hdiff_sub : (listsOfLen G m).filter (fun l => l.sum = s) \
      (listsOfLen (G ∩ U') m).filter (fun l => l.sum = s) ⊆
      (listsOfLen G m).filter (fun l => l.sum = s ∧ ∃ x ∈ l, x ∈ G \ U') := by
    intro l hl
    rcases Finset.mem_sdiff.mp hl with ⟨h1, h2⟩
    rcases Finset.mem_filter.mp h1 with ⟨hmem, hsum⟩
    rcases mem_listsOfLen.mp hmem with ⟨hlen, hel⟩
    refine Finset.mem_filter.mpr ⟨hmem, hsum, ?_⟩
    by_contra hnone
    push Not at hnone
    apply h2
    refine Finset.mem_filter.mpr ⟨mem_listsOfLen.mpr ⟨hlen, fun x hx => ?_⟩, hsum⟩
    have hxG := hel x hx
    have hxnot := hnone x hx
    rw [Finset.mem_sdiff] at hxnot
    have hxU : x ∈ U' := by by_contra hnu; exact hxnot ⟨hxG, hnu⟩
    exact Finset.mem_inter.mpr ⟨hxG, hxU⟩
  by_cases hm1 : m = 1
  · subst hm1
    rw [ite_eq_left rfl]
    have hc : (((listsOfLen G 1).filter (fun l => l.sum = s) \
        (listsOfLen (G ∩ U') 1).filter (fun l => l.sum = s)).card : ℝ) ≤ 1 := by
      have h1 : ((listsOfLen G 1).filter (fun l => l.sum = s) \
          (listsOfLen (G ∩ U') 1).filter (fun l => l.sum = s)).card ≤
          ((listsOfLen G 1).filter (fun l => l.sum = s)).card :=
        Finset.card_le_card Finset.sdiff_subset
      have h2 := card_listsOfLen_sum_le G 1 (by omega) s
      simp at h2
      exact_mod_cast le_trans h1 h2
    calc _ ≤ _ := hsum_le
      _ ≤ 1 * M ^ 1 := mul_le_mul_of_nonneg_right hc (pow_nonneg hM 1)
      _ = M := by ring
  · rw [ite_eq_right hm1]
    have hc_nat := le_trans (Finset.card_le_card hdiff_sub)
      (card_listsOfLen_sum_hit_le G (G \ U') m (by omega) s)
    have hc : (((listsOfLen G m).filter (fun l => l.sum = s) \
        (listsOfLen (G ∩ U') m).filter (fun l => l.sum = s)).card : ℝ) ≤
        (m : ℝ) * ((G \ U').card : ℝ) * (G.card : ℝ) ^ (m - 2) := by
      exact_mod_cast hc_nat
    exact le_trans hsum_le (mul_le_mul_of_nonneg_right hc (pow_nonneg hM m))

/-- Scaled `ordConv` over `gridPref T0 k_split u` equals `discreteConv` identically. -/
lemma ordConv_gridPref_eq_discreteConv {T0 k_split m u : ℕ} (a : ℕ → ℝ) (s : ℕ) :
    ordConv (gridPref T0 k_split u) m (binPiecewise (A0 T0 k_split) (hf T0) u a) s =
      discreteConv m (A0 T0 k_split) (hf T0) u (binPiecewise (A0 T0 k_split) (hf T0) u a) s := rfl

/-- Exact `S3_actual` (`r ∈ {3, 4, 5}` part of `marginal k / (a_s k / T0)`). -/
noncomputable def S3_actual (T0 T : ℕ) (U' : Finset ℕ) (a_s : ℕ → ℝ) (k : ℕ) : ℝ :=
  (if finCut T0 ≤ k then
    ∑ m ∈ Finset.Icc (2 : ℕ) 4, (1 / ((m.factorial : ℕ) : ℝ)) *
      (1 / (T0 : ℝ)) ^ (m - 1) * ordConv (U'.filter (· < k)) m a_s (T - k)
   else 0) +
  ∑ m ∈ Finset.Icc (2 : ℕ) 4, ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) *
    (1 / (T0 : ℝ)) ^ (m - 1) *
    ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
      if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k)
      else 0

/-- Exact `H2_actual` (`m = 2`, i.e. `r = 3`, part of `G(k, l) / (a_s k * a_s l / T0^2)`). -/
noncomputable def H2_actual (T0 T : ℕ) (U' : Finset ℕ) (a_s : ℕ → ℝ) (k l : ℕ) : ℝ :=
  if k + l ≤ T ∧ T - k - l ∈ U' ∧
      ((finCut T0 ≤ k ∧ l < k ∧ T - k - l < k) ∨
       (finCut T0 ≤ l ∧ k < l ∧ T - k - l < l) ∨
       (finCut T0 ≤ T - k - l ∧ k < T - k - l ∧ l < T - k - l)) then
    a_s (T - k - l)
  else 0

/-- Exact `H34_actual` (`m ∈ {3, 4}`, i.e. `r ∈ {4, 5}`, part of `G(k, l) / (a_s k * a_s l / T0^2)`). -/
noncomputable def H34_actual (T0 T : ℕ) (U' : Finset ℕ) (a_s : ℕ → ℝ) (k l : ℕ) : ℝ :=
  (if finCut T0 ≤ k ∧ l < k ∧ k + l ≤ T then
    (3 / 6 : ℝ) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < k)) 2 a_s (T - k - l) +
    (4 / 24 : ℝ) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < k)) 3 a_s (T - k - l)
   else 0) +
  (if finCut T0 ≤ l ∧ k < l ∧ k + l ≤ T then
    (3 / 6 : ℝ) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < l)) 2 a_s (T - l - k) +
    (4 / 24 : ℝ) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < l)) 3 a_s (T - l - k)
   else 0) +
  ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin ∧ l < fin),
    if k + l + fin ≤ T then
      a_s fin *
        ((6 / 6 : ℝ) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < fin)) 1 a_s (T - fin - k - l) +
         (12 / 24 : ℝ) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < fin)) 2 a_s (T - fin - k - l))
    else 0

lemma H34_actual_symm (T0 T : ℕ) (U' : Finset ℕ) (a_s : ℕ → ℝ) (k l : ℕ) :
    H34_actual T0 T U' a_s k l = H34_actual T0 T U' a_s l k := by
  unfold H34_actual
  have h1 : ∀ a b : ℕ, a + b ≤ T ↔ b + a ≤ T := fun a b => by omega
  have h2 : ∀ a b : ℕ, T - a - b = T - b - a := fun a b => by omega
  have h3 : ∀ fin : ℕ, (k + l + fin ≤ T) ↔ (l + k + fin ≤ T) := fun fin => by omega
  have h4 : ∀ fin : ℕ, T - fin - k - l = T - fin - l - k := fun fin => by omega
  have hflt : U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin ∧ l < fin) =
      U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ l < fin ∧ k < fin) := by
    ext fin; simp only [Finset.mem_filter]; tauto
  rw [hflt]
  have hsum :
      ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ l < fin ∧ k < fin),
        (if k + l + fin ≤ T then
          a_s fin * ((6 / 6 : ℝ) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < fin)) 1 a_s (T - fin - k - l) +
            (12 / 24 : ℝ) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < fin)) 2 a_s (T - fin - k - l))
         else 0) =
      ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ l < fin ∧ k < fin),
        (if l + k + fin ≤ T then
          a_s fin * ((6 / 6 : ℝ) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < fin)) 1 a_s (T - fin - l - k) +
            (12 / 24 : ℝ) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < fin)) 2 a_s (T - fin - l - k))
         else 0) :=
    Finset.sum_congr rfl fun fin _ => by simp only [h3, h4]
  rw [hsum]
  simp only [h1 k l, h2 l k]
  ring

/-- Helper: `binPiecewise` agrees with `a_lo`/`a_hi` on `U'` under `qOf` except on `I_edge`!
Wait: to avoid `I_edge` mismatch inside `binPiecewise` (`I_edge` has `fineBin = 228`, `qOf = 227`),
we exclude `I_edge` (`≤ 260` elements) from `U'`, leaving `U'' := U' \ I_edge` with `|gridPref \ U''| ≤ 1800`,
and on `U''`, `qOf x = fineBin x` IDENTICALLY! -/
def I_edge (T0 k_split : ℕ) : Finset ℕ :=
  Finset.Ico (A0 T0 k_split + 228 * hf T0) (finCut T0)

lemma I_edge_card_le {T0 k_split : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2) :
    (I_edge T0 k_split).card ≤ 300 := by
  unfold I_edge; rw [Nat.card_Ico]; unfold A0 hf finCut; omega

lemma qOf_eq_fineBin_of_not_I_edge {T0 A k_split x : ℕ} (hT0 : 10 ^ 12 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hAx : A ≤ x) (hx : x ∉ I_edge T0 k_split) :
    qOf T0 k_split x = fineBin T0 k_split x := by
  unfold qOf
  rw [ite_eq_right]
  rintro ⟨hlt, h228⟩
  apply hx
  unfold I_edge
  rw [Finset.mem_Ico]
  have hA0 := A0_lt_A hT0 hA_lo hks_hi
  have hlo : A0 T0 k_split + 228 * hf T0 ≤ x := by
    have := Nat.div_mul_le_self (x - A0 T0 k_split) (hf T0)
    have hdiv : (x - A0 T0 k_split) / hf T0 = 228 := h228; rw [hdiv] at this; omega
  exact ⟨hlo, hlt⟩

/-- `ordConv (U'.filter (< cut)) m a_s s` lower bound via `discreteConv` on `gridPref u`
(`m ∈ {2, 3, 4}`, `u ≤ 708`, `A0 + u * hf ≤ cut`). -/
lemma ordConv_lower_of_gridPref {T0 T A B k_split u m s cut : ℕ}
    {a_s a_lo : ℕ → ℝ}
    (hT0 : 10 ^ 20 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hm : m = 2 ∨ m = 3 ∨ m = 4) (hu : u ≤ 708)
    (hcut : A0 T0 k_split + u * hf T0 ≤ cut)
    (ha_nn : ∀ q < 708, 0 ≤ a_lo q) (ha_le : ∀ q < 708, a_lo q ≤ 35)
    (ha_s_lo : ∀ x ∈ U_good T0 T A B k_split, a_lo (qOf T0 k_split x) ≤ a_s x) :
    let U' := U_good T0 T A B k_split
    (1 / (T0 : ℝ)) ^ (m - 1) *
      discreteConv m (A0 T0 k_split) (hf T0) u (binPiecewise (A0 T0 k_split) (hf T0) u a_lo) s -
      (10 ^ 12 : ℝ) / (T0 : ℝ) ≤
    (1 / (T0 : ℝ)) ^ (m - 1) * ordConv (U'.filter (· < cut)) m a_s s := by
  intro U'
  set U'' := U' \ I_edge T0 k_split
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA0 := A0_lt_A hT0_12 hA_lo hks_hi
  have hsub1 : gridPref T0 k_split u ∩ U'' ⊆ U'.filter (· < cut) := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxG, hxU''⟩
    have hxU : x ∈ U' := (Finset.mem_sdiff.mp hxU'').1
    have hx_lt : x < cut := lt_of_lt_of_le (Finset.mem_Ico.mp hxG).2 hcut
    exact Finset.mem_filter.mpr ⟨hxU, hx_lt⟩
  have hbp_nn : ∀ x ∈ gridPref T0 k_split u,
      0 ≤ binPiecewise (A0 T0 k_split) (hf T0) u a_lo x := by
    intro x hx
    rcases Finset.mem_Ico.mp hx with ⟨hlo, hhi⟩
    unfold binPiecewise
    have hhf : 0 < hf T0 := by unfold hf; omega
    have hdiv : (x - A0 T0 k_split) / hf T0 < u := (Nat.div_lt_iff_lt_mul hhf).mpr (by omega)
    rw [ite_eq_left ⟨hlo, hhi⟩]
    exact ha_nn _ (by omega)
  have hbp_le35 : ∀ x ∈ gridPref T0 k_split u,
      binPiecewise (A0 T0 k_split) (hf T0) u a_lo x ≤ 35 := by
    intro x hx
    rcases Finset.mem_Ico.mp hx with ⟨hlo, hhi⟩
    unfold binPiecewise
    have hhf : 0 < hf T0 := by unfold hf; omega
    have hdiv : (x - A0 T0 k_split) / hf T0 < u := (Nat.div_lt_iff_lt_mul hhf).mpr (by omega)
    rw [ite_eq_left ⟨hlo, hhi⟩]
    exact ha_le _ (by omega)
  have hbp_le_as : ∀ x ∈ gridPref T0 k_split u ∩ U'',
      binPiecewise (A0 T0 k_split) (hf T0) u a_lo x ≤ a_s x := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxG, hxU''⟩
    rcases Finset.mem_Ico.mp hxG with ⟨hlo, hhi⟩
    rcases Finset.mem_sdiff.mp hxU'' with ⟨hxU, hxNE⟩
    have hxA : A ≤ x := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1).1
    have hhf : 0 < hf T0 := by unfold hf; omega
    have hdiv : (x - A0 T0 k_split) / hf T0 < u := (Nat.div_lt_iff_lt_mul hhf).mpr (by omega)
    unfold binPiecewise
    rw [ite_eq_left ⟨hlo, hhi⟩]
    have hq := qOf_eq_fineBin_of_not_I_edge hT0_12 hA_lo hks_hi hxA hxNE
    have hlo' := ha_s_lo x hxU
    rw [hq] at hlo'
    exact hlo'
  have hmono_fn : ordConv (gridPref T0 k_split u ∩ U'') m
      (binPiecewise (A0 T0 k_split) (hf T0) u a_lo) s ≤
      ordConv (gridPref T0 k_split u ∩ U'') m a_s s :=
    ordConv_mono_fn (fun x hx => hbp_nn x (Finset.mem_inter.mp hx).1) hbp_le_as m s
  have hmono_set : ordConv (gridPref T0 k_split u ∩ U'') m a_s s ≤
      ordConv (U'.filter (· < cut)) m a_s s := by
    unfold ordConv ordLists
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hmem, hsum⟩
      rcases mem_listsOfLen.mp hmem with ⟨hlen, hel⟩
      exact Finset.mem_filter.mpr ⟨mem_listsOfLen.mpr ⟨hlen, fun x hx => hsub1 (hel x hx)⟩, hsum⟩
    · intro l hl _
      rcases mem_listsOfLen.mp (Finset.mem_filter.mp hl).1 with ⟨_, hel⟩
      exact List.prod_nonneg fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        have hxU := (Finset.mem_filter.mp (hel x hx)).1
        have hq := qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1).2
        exact le_trans (ha_nn _ hq) (ha_s_lo x hxU)
  have hm1 : 1 ≤ m := by rcases hm with rfl | rfl | rfl <;> omega
  have hdiff := ordConv_sdiff_bound (U' := U'') (M := (35 : ℝ)) hbp_nn hbp_le35 (by norm_num) hm1 s
  have hSbad : (S_bad T0 T A B k_split).card ≤ 40 := S_bad_card_le hA_lo hB_hi
  have hdiff_card : (gridPref T0 k_split u \ U'').card ≤ 1800 := by
    have hsub : gridPref T0 k_split u \ U'' ⊆ (gridPref T0 k_split u \ U') ∪ I_edge T0 k_split := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxG, hxNU''⟩
      by_cases hxU : x ∈ U'
      · have hxE : x ∈ I_edge T0 k_split := by
          by_contra hne; exact hxNU'' (Finset.mem_sdiff.mpr ⟨hxU, hne⟩)
        exact Finset.mem_union_right _ hxE
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxG, hxU⟩)
    have h1 : (gridPref T0 k_split u \ U').card ≤ 1500 :=
      gridPref_sdiff_U_card_le hT0_12 hA_hi hB_lo hks_lo hks_hi hSbad hu
    have h2 := I_edge_card_le hT0_12 hks_lo hks_hi
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
  have hG_card : (gridPref T0 k_split u).card ≤ T0 := by
    unfold gridPref; rw [Nat.card_Ico]; unfold hf
    have : u * (T0 / 1200 + 2) ≤ 708 * (T0 / 1200 + 2) := Nat.mul_le_mul_right _ hu
    omega
  have herr_le : (1 / (T0 : ℝ)) ^ (m - 1) *
      (if m = 1 then (35 : ℝ) else
        (m : ℝ) * ((gridPref T0 k_split u \ U'').card : ℝ) *
          ((gridPref T0 k_split u).card : ℝ) ^ (m - 2) * (35 : ℝ) ^ m) ≤
      (10 ^ 12 : ℝ) / (T0 : ℝ) := by
    have hd_r : ((gridPref T0 k_split u \ U'').card : ℝ) ≤ 1800 := by exact_mod_cast hdiff_card
    have hg_r : ((gridPref T0 k_split u).card : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hG_card
    rcases hm with rfl | rfl | rfl
    · simp only [Nat.reduceSub, pow_one, pow_zero, mul_one, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
        Nat.cast_ofNat]
      rw [one_div_mul_eq_div, div_le_div_iff_of_pos_right hT0_pos]
      norm_num; linarith
    · simp only [Nat.reduceSub, pow_one, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.cast_ofNat]
      have h1 : (3 : ℝ) * ((gridPref T0 k_split u \ U'').card : ℝ) * ((gridPref T0 k_split u).card : ℝ) *
          (35 : ℝ) ^ 3 ≤ (10 ^ 12 : ℝ) * (T0 : ℝ) := by nlinarith only [hd_r, hg_r, hT0_pos]
      rw [div_pow, one_pow, one_div_mul_eq_div, div_le_div_iff₀ (pow_pos hT0_pos 2) hT0_pos]
      nlinarith only [h1, hT0_pos]
    · simp only [Nat.reduceSub, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.cast_ofNat]
      have hg2 : ((gridPref T0 k_split u).card : ℝ) ^ 2 ≤ (T0 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hg_r 2
      have h1 : (4 : ℝ) * ((gridPref T0 k_split u \ U'').card : ℝ) * ((gridPref T0 k_split u).card : ℝ) ^ 2 *
          (35 : ℝ) ^ 4 ≤ (10 ^ 12 : ℝ) * (T0 : ℝ) ^ 2 := by
        have h35 : (4 : ℝ) * ((gridPref T0 k_split u \ U'').card : ℝ) * (35 : ℝ) ^ 4 ≤ (10 ^ 12 : ℝ) := by
          norm_num; linarith
        have hgnn : (0 : ℝ) ≤ ((gridPref T0 k_split u).card : ℝ) ^ 2 := sq_nonneg _
        nlinarith only [h35, hg2, hgnn]
      rw [div_pow, one_pow, one_div_mul_eq_div, div_le_div_iff₀ (pow_pos hT0_pos 3) hT0_pos]
      nlinarith only [h1, pow_pos hT0_pos 2, hT0_pos]
  have hpow_nn : (0 : ℝ) ≤ (1 / (T0 : ℝ)) ^ (m - 1) := pow_nonneg (div_nonneg zero_le_one hT0_pos.le) _
  have hcomb : ordConv (gridPref T0 k_split u) m (binPiecewise (A0 T0 k_split) (hf T0) u a_lo) s -
      ordConv (U'.filter (· < cut)) m a_s s ≤
      (if m = 1 then (35 : ℝ) else
        (m : ℝ) * ((gridPref T0 k_split u \ U'').card : ℝ) *
          ((gridPref T0 k_split u).card : ℝ) ^ (m - 2) * (35 : ℝ) ^ m) := by
    linarith only [hdiff, hmono_fn, hmono_set]
  have hmul := mul_le_mul_of_nonneg_left hcomb hpow_nn
  rw [mul_sub] at hmul
  change (1 / (T0 : ℝ)) ^ (m - 1) *
    ordConv (gridPref T0 k_split u) m (binPiecewise (A0 T0 k_split) (hf T0) u a_lo) s -
    (10 ^ 12 : ℝ) / (T0 : ℝ) ≤ _
  linarith only [hmul, herr_le]

/-- `ordConv (U'.filter (< cut)) m a_s s` upper bound via `discreteConv` on `gridPref u`
(`m ∈ {2, 3, 4}`, `u ≤ 708`, `cut ≤ A0 + u * hf`). -/
lemma ordConv_upper_of_gridPref {T0 T A B k_split u m s cut : ℕ}
    {a_s a_hi : ℕ → ℝ}
    (hT0 : 10 ^ 20 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hm : m = 2 ∨ m = 3 ∨ m = 4) (hu : u ≤ 708)
    (hcut : cut ≤ A0 T0 k_split + u * hf T0)
    (ha_s_nn : ∀ x ∈ U_good T0 T A B k_split, 0 ≤ a_s x)
    (ha_s_hi : ∀ x ∈ U_good T0 T A B k_split, a_s x ≤ a_hi (qOf T0 k_split x))
    (ha_hi_nn : ∀ q < 708, 0 ≤ a_hi q)
    (ha_hi_le : ∀ q < 708, a_hi q ≤ 35) :
    let U' := U_good T0 T A B k_split
    (1 / (T0 : ℝ)) ^ (m - 1) * ordConv (U'.filter (· < cut)) m a_s s ≤
      (1 / (T0 : ℝ)) ^ (m - 1) *
        discreteConv m (A0 T0 k_split) (hf T0) u (binPiecewise (A0 T0 k_split) (hf T0) u a_hi) s +
      (10 ^ 12 : ℝ) / (T0 : ℝ) := by
  intro U'
  set S := U'.filter (· < cut)
  set U'' := U' \ I_edge T0 k_split
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA0 := A0_lt_A hT0_12 hA_lo hks_hi
  have hS_sub_G : S ⊆ gridPref T0 k_split u := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxU, hxlt⟩
    have hxA := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1).1
    exact Finset.mem_Ico.mpr ⟨by omega, lt_of_lt_of_le hxlt hcut⟩
  have has_le35 : ∀ x ∈ S, a_s x ≤ 35 := fun x hx => by
    have hxU := (Finset.mem_filter.mp hx).1
    have hq := qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1).2
    exact le_trans (ha_s_hi x hxU) (ha_hi_le _ hq)
  have hm1 : 1 ≤ m := by rcases hm with rfl | rfl | rfl <;> omega
  have hdiff := ordConv_sdiff_bound (G := S) (U' := U'') (M := (35 : ℝ))
    (fun x hx => ha_s_nn x (Finset.mem_filter.mp hx).1) has_le35 (by norm_num) hm1 s
  have hS_diff_card : (S \ U'').card ≤ 300 := by
    have hsub : S \ U'' ⊆ I_edge T0 k_split := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxNU''⟩
      have hxU := (Finset.mem_filter.mp hxS).1
      by_contra hne
      exact hxNU'' (Finset.mem_sdiff.mpr ⟨hxU, hne⟩)
    exact le_trans (Finset.card_le_card hsub) (I_edge_card_le hT0_12 hks_lo hks_hi)
  have hS_card : S.card ≤ T0 := by
    have hG : (gridPref T0 k_split u).card ≤ T0 := by
      unfold gridPref; rw [Nat.card_Ico]; unfold hf
      have : u * (T0 / 1200 + 2) ≤ 708 * (T0 / 1200 + 2) := Nat.mul_le_mul_right _ hu
      omega
    exact le_trans (Finset.card_le_card hS_sub_G) hG
  have hmono_fn : ordConv (S ∩ U'') m a_s s ≤
      ordConv (S ∩ U'') m (binPiecewise (A0 T0 k_split) (hf T0) u a_hi) s := by
    refine ordConv_mono_fn (fun x hx => ha_s_nn x (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1) ?_ m s
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxS, hxU''⟩
    rcases Finset.mem_sdiff.mp hxU'' with ⟨hxU, hxNE⟩
    have hxG := hS_sub_G hxS
    rcases Finset.mem_Ico.mp hxG with ⟨hlo, hhi⟩
    have hxA := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1).1
    have hhf : 0 < hf T0 := by unfold hf; omega
    have hdiv : (x - A0 T0 k_split) / hf T0 < u := (Nat.div_lt_iff_lt_mul hhf).mpr (by omega)
    unfold binPiecewise
    rw [ite_eq_left ⟨hlo, hhi⟩]
    have hq := qOf_eq_fineBin_of_not_I_edge hT0_12 hA_lo hks_hi hxA hxNE
    have hhi' := ha_s_hi x hxU
    rw [hq] at hhi'
    exact hhi'
  have hmono_set : ordConv (S ∩ U'') m (binPiecewise (A0 T0 k_split) (hf T0) u a_hi) s ≤
      ordConv (gridPref T0 k_split u) m (binPiecewise (A0 T0 k_split) (hf T0) u a_hi) s := by
    unfold ordConv ordLists
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hmem, hsum⟩
      rcases mem_listsOfLen.mp hmem with ⟨hlen, hel⟩
      exact Finset.mem_filter.mpr
        ⟨mem_listsOfLen.mpr ⟨hlen, fun x hx => hS_sub_G (Finset.mem_inter.mp (hel x hx)).1⟩, hsum⟩
    · intro l hl _
      rcases mem_listsOfLen.mp (Finset.mem_filter.mp hl).1 with ⟨_, hel⟩
      exact List.prod_nonneg fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        rcases Finset.mem_Ico.mp (hel x hx) with ⟨hlo, hhi⟩
        have hhf : 0 < hf T0 := by unfold hf; omega
        have hdiv : (x - A0 T0 k_split) / hf T0 < u := (Nat.div_lt_iff_lt_mul hhf).mpr (by omega)
        unfold binPiecewise; rw [ite_eq_left ⟨hlo, hhi⟩]
        exact ha_hi_nn _ (by omega)
  have herr_le : (1 / (T0 : ℝ)) ^ (m - 1) *
      (if m = 1 then (35 : ℝ) else
        (m : ℝ) * ((S \ U'').card : ℝ) * (S.card : ℝ) ^ (m - 2) * (35 : ℝ) ^ m) ≤
      (10 ^ 12 : ℝ) / (T0 : ℝ) := by
    have hd_r : ((S \ U'').card : ℝ) ≤ 300 := by exact_mod_cast hS_diff_card
    have hg_r : (S.card : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hS_card
    rcases hm with rfl | rfl | rfl
    · simp only [Nat.reduceSub, pow_one, pow_zero, mul_one, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
        Nat.cast_ofNat]
      rw [one_div_mul_eq_div, div_le_div_iff_of_pos_right hT0_pos]
      norm_num; linarith
    · simp only [Nat.reduceSub, pow_one, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.cast_ofNat]
      have h1 : (3 : ℝ) * ((S \ U'').card : ℝ) * (S.card : ℝ) * (35 : ℝ) ^ 3 ≤
          (10 ^ 12 : ℝ) * (T0 : ℝ) := by nlinarith only [hd_r, hg_r, hT0_pos]
      rw [div_pow, one_pow, one_div_mul_eq_div, div_le_div_iff₀ (pow_pos hT0_pos 2) hT0_pos]
      nlinarith only [h1, hT0_pos]
    · simp only [Nat.reduceSub, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.cast_ofNat]
      have hg2 : (S.card : ℝ) ^ 2 ≤ (T0 : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hg_r 2
      have h1 : (4 : ℝ) * ((S \ U'').card : ℝ) * (S.card : ℝ) ^ 2 * (35 : ℝ) ^ 4 ≤
          (10 ^ 12 : ℝ) * (T0 : ℝ) ^ 2 := by
        have h35 : (4 : ℝ) * ((S \ U'').card : ℝ) * (35 : ℝ) ^ 4 ≤ (10 ^ 12 : ℝ) := by
          norm_num; linarith
        have hgnn : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
        nlinarith only [h35, hg2, hgnn]
      rw [div_pow, one_pow, one_div_mul_eq_div, div_le_div_iff₀ (pow_pos hT0_pos 3) hT0_pos]
      nlinarith only [h1, pow_pos hT0_pos 2, hT0_pos]
  have hpow_nn : (0 : ℝ) ≤ (1 / (T0 : ℝ)) ^ (m - 1) := pow_nonneg (div_nonneg zero_le_one hT0_pos.le) _
  have hcomb : ordConv S m a_s s -
      ordConv (gridPref T0 k_split u) m (binPiecewise (A0 T0 k_split) (hf T0) u a_hi) s ≤
      (if m = 1 then (35 : ℝ) else
        (m : ℝ) * ((S \ U'').card : ℝ) * (S.card : ℝ) ^ (m - 2) * (35 : ℝ) ^ m) := by
    linarith only [hdiff, hmono_fn, hmono_set]
  have hmul := mul_le_mul_of_nonneg_left hcomb hpow_nn
  rw [mul_sub] at hmul
  change (1 / (T0 : ℝ)) ^ (m - 1) * ordConv S m a_s s ≤
    (1 / (T0 : ℝ)) ^ (m - 1) *
      ordConv (gridPref T0 k_split u) m (binPiecewise (A0 T0 k_split) (hf T0) u a_hi) s +
    (10 ^ 12 : ℝ) / (T0 : ℝ)
  linarith only [hmul, herr_le]

/-- Helper: `∑ bi ∈ Ico u0 708, a bi * ∑ t < (r-1)*bi + 1, polyP a (r-1) bi t * boxConv r hf (... - (bi + t)*hf)`
equals `∑ s < r * 708 + 1, polyQ_lo a r u0 s * boxConv r hf (... - s * hf)`! -/
lemma sum_polyQ_lo_boxConv {T0 k_split r u0 s_target : ℕ} (hr : 1 ≤ r) (a : ℕ → ℝ) :
    ∑ bi ∈ Finset.Ico (max 228 u0) 708,
      a bi * ∑ t ∈ Finset.range ((r - 1) * bi + 1),
        polyP a (r - 1) bi t *
          (boxConv r (hf T0)
            ((s_target : ℤ) - (r : ℤ) * (A0 T0 k_split : ℤ) - ((bi + t : ℕ) : ℤ) * (hf T0 : ℤ)) : ℝ) =
    ∑ s ∈ Finset.range (r * 708 + 1),
      polyQ_lo a r u0 s *
        (boxConv r (hf T0)
          ((s_target : ℤ) - (r : ℤ) * (A0 T0 k_split : ℤ) - (s : ℤ) * (hf T0 : ℤ)) : ℝ) := by
  unfold polyQ_lo
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun bi hbi => ?_
  have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
  rw [Finset.mul_sum]
  have hsub :
      ∑ s ∈ Finset.range (r * 708 + 1),
        (if bi ≤ s then a bi * polyP a (r - 1) bi (s - bi) else 0) *
          (boxConv r (hf T0) ((s_target : ℤ) - (r : ℤ) * (A0 T0 k_split : ℤ) - (s : ℤ) * (hf T0 : ℤ)) : ℝ) =
      ∑ s ∈ Finset.Ico bi (bi + ((r - 1) * bi + 1)),
        a bi * polyP a (r - 1) bi (s - bi) *
          (boxConv r (hf T0) ((s_target : ℤ) - (r : ℤ) * (A0 T0 k_split : ℤ) - (s : ℤ) * (hf T0 : ℤ)) : ℝ) := by
    symm
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_Ico.mp hs with ⟨_, hhi⟩
      rw [Finset.mem_range]
      have : r * bi = bi + (r - 1) * bi := by
        cases r with
        | zero => omega
        | succ r' => simp [Nat.succ_mul]; ring
      have : r * bi ≤ r * 708 := Nat.mul_le_mul_left r (by omega)
      omega
    · intro s hs
      rcases Finset.mem_sdiff.mp hs with ⟨hsR, hsNot⟩
      by_cases hbis : bi ≤ s
      · rw [ite_eq_left hbis]
        have hgt : (r - 1) * bi < s - bi := by
          rw [Finset.mem_Ico] at hsNot; omega
        have hp0 : polyP a (r - 1) bi (s - bi) = 0 := by
          unfold polyP
          refine Finset.sum_eq_zero fun idx hidx => ?_
          rcases Finset.mem_filter.mp hidx with ⟨hmem, hsum⟩
          rcases mem_listsOfLen.mp hmem with ⟨hlen, hel⟩
          have hle : ∀ xs : List ℕ, (∀ q ∈ xs, q < bi) → xs.sum ≤ xs.length * bi := by
            intro xs; induction xs with
            | nil => intro _; simp
            | cons y ys ih =>
              intro hxs; simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
              have := hxs y (by simp); have := ih (fun q hq => hxs q (by simp [hq])); omega
          have := hle idx (fun q hq => Finset.mem_range.mp (hel q hq))
          rw [hlen] at this; omega
        rw [hp0]; ring
      · rw [ite_eq_right hbis]; ring
    · intro s hs
      rw [ite_eq_left (Finset.mem_Ico.mp hs).1]
  rw [hsub, Finset.sum_Ico_eq_sum_range]
  have hlen : bi + ((r - 1) * bi + 1) - bi = (r - 1) * bi + 1 := by omega
  rw [hlen]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hsub' : bi + t - bi = t := by omega
  rw [hsub']
  ring

/-- Upper-bound analogue of `sum_polyQ_lo_boxConv` for `polyQ_hi`. -/
lemma sum_polyQ_hi_boxConv {T0 k_split r u0 s_target : ℕ} (hr : 1 ≤ r) (a : ℕ → ℝ) :
    ∑ bi ∈ Finset.Ico (max 228 u0) 708,
      a bi * ∑ t ∈ Finset.range ((r - 1) * (bi + 1) + 1),
        polyP a (r - 1) (bi + 1) t *
          (boxConv r (hf T0)
            ((s_target : ℤ) - (r : ℤ) * (A0 T0 k_split : ℤ) - ((bi + t : ℕ) : ℤ) * (hf T0 : ℤ)) : ℝ) =
    ∑ s ∈ Finset.range (r * 708 + 1),
      polyQ_hi a r u0 s *
        (boxConv r (hf T0)
          ((s_target : ℤ) - (r : ℤ) * (A0 T0 k_split : ℤ) - (s : ℤ) * (hf T0 : ℤ)) : ℝ) := by
  unfold polyQ_hi
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun bi hbi => ?_
  have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
  rw [Finset.mul_sum]
  have hsub :
      ∑ s ∈ Finset.range (r * 708 + 1),
        (if bi ≤ s then a bi * polyP a (r - 1) (bi + 1) (s - bi) else 0) *
          (boxConv r (hf T0) ((s_target : ℤ) - (r : ℤ) * (A0 T0 k_split : ℤ) - (s : ℤ) * (hf T0 : ℤ)) : ℝ) =
      ∑ s ∈ Finset.Ico bi (bi + ((r - 1) * (bi + 1) + 1)),
        a bi * polyP a (r - 1) (bi + 1) (s - bi) *
          (boxConv r (hf T0) ((s_target : ℤ) - (r : ℤ) * (A0 T0 k_split : ℤ) - (s : ℤ) * (hf T0 : ℤ)) : ℝ) := by
    symm
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_Ico.mp hs with ⟨_, hhi⟩
      rw [Finset.mem_range]
      have : r * (bi + 1) = (bi + 1) + (r - 1) * (bi + 1) := by
        cases r with
        | zero => omega
        | succ r' => simp [Nat.succ_mul]; ring
      have : r * (bi + 1) ≤ r * 708 := Nat.mul_le_mul_left r (by omega)
      omega
    · intro s hs
      rcases Finset.mem_sdiff.mp hs with ⟨hsR, hsNot⟩
      by_cases hbis : bi ≤ s
      · rw [ite_eq_left hbis]
        have hgt : (r - 1) * (bi + 1) < s - bi := by
          rw [Finset.mem_Ico] at hsNot; omega
        have hp0 : polyP a (r - 1) (bi + 1) (s - bi) = 0 := by
          unfold polyP
          refine Finset.sum_eq_zero fun idx hidx => ?_
          rcases Finset.mem_filter.mp hidx with ⟨hmem, hsum⟩
          rcases mem_listsOfLen.mp hmem with ⟨hlen, hel⟩
          have hle : ∀ xs : List ℕ, (∀ q ∈ xs, q < bi + 1) → xs.sum ≤ xs.length * (bi + 1) := by
            intro xs; induction xs with
            | nil => intro _; simp
            | cons y ys ih =>
              intro hxs; simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
              have := hxs y (by simp); have := ih (fun q hq => hxs q (by simp [hq])); omega
          have := hle idx (fun q hq => Finset.mem_range.mp (hel q hq))
          rw [hlen] at this; omega
        rw [hp0]; ring
      · rw [ite_eq_right hbis]; ring
    · intro s hs
      rw [ite_eq_left (Finset.mem_Ico.mp hs).1]
  rw [hsub, Finset.sum_Ico_eq_sum_range]
  have hlen : bi + ((r - 1) * (bi + 1) + 1) - bi = (r - 1) * (bi + 1) + 1 := by omega
  rw [hlen]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hsub' : bi + t - bi = t := by omega
  rw [hsub']
  ring

/-- Helper: sum of `ordConv (U'.filter (< fin)) (r - 1)` over `fin ∈ U'.filter (finCut ≤ fin ∧ fin ≤ T ∧ cut_lo < fin)`
is bounded BELOW by the `polyQ_lo` `boxConv` sum minus `10^{14} / T0` (`r ∈ {2, 3, 4}`). -/
theorem sum_fin_ordConv_lower {T0 T A B k_split u0 r s_tot cut_lo : ℕ}
    {a_s a_lo : ℕ → ℝ}
    (hT0 : 10 ^ 20 ≤ T0) (hT_lo : 75 * T0 / 100 ≤ T)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hr : r = 2 ∨ r = 3 ∨ r = 4)
    (hcut_lo : ∀ fin ∈ U_good T0 T A B k_split,
      finCut T0 ≤ fin → A0 T0 k_split + max 228 u0 * hf T0 ≤ fin → cut_lo < fin)
    (ha_nn : ∀ q < 708, 0 ≤ a_lo q) (ha_le : ∀ q < 708, a_lo q ≤ 35)
    (ha_s_lo : ∀ x ∈ U_good T0 T A B k_split, a_lo (qOf T0 k_split x) ≤ a_s x) :
    let U' := U_good T0 T A B k_split
    (1 / (T0 : ℝ)) ^ (r - 1) *
      (∑ s ∈ Finset.range (r * 708 + 1),
        polyQ_lo a_lo r u0 s *
          (boxConv r (hf T0)
            ((s_tot : ℤ) - (r : ℤ) * (A0 T0 k_split : ℤ) - (s : ℤ) * (hf T0 : ℤ)) : ℝ)) -
      (10 ^ 14 : ℝ) / (T0 : ℝ) ≤
    (1 / (T0 : ℝ)) ^ (r - 1) *
      ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ cut_lo < fin),
        if fin ≤ s_tot then a_s fin * ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin)
        else 0 := by
  intro U'
  set U'' := U' \ I_edge T0 k_split
  set U_fin := U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ cut_lo < fin)
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA0 := A0_lt_A hT0_12 hA_lo hks_hi
  have hSbad : (S_bad T0 T A B k_split).card ≤ 40 := S_bad_card_le hA_lo hB_hi
  have hr1 : 1 ≤ r := by rcases hr with rfl | rfl | rfl <;> omega
  -- Rewrite LHS `polyQ_lo` sum as `∑ bi ∈ Ico (max 228 u0) 708, ∑ fin ∈ gridInterval bi, ...`.
  rw [← sum_polyQ_lo_boxConv hr1 a_lo]
  have hstep : ∀ bi ∈ Finset.Ico (max 228 u0) 708,
      a_lo bi * ∑ t ∈ Finset.range ((r - 1) * bi + 1),
        polyP a_lo (r - 1) bi t *
          (boxConv r (hf T0)
            ((s_tot : ℤ) - (r : ℤ) * (A0 T0 k_split : ℤ) - ((bi + t : ℕ) : ℤ) * (hf T0 : ℤ)) : ℝ) =
      ∑ fin ∈ gridInterval T0 k_split bi,
        if fin ≤ s_tot then
          a_lo bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) bi
            (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin)
        else 0 := by
    intro bi _
    have hrm1 : (r - 1) + 1 = r := by omega
    have hs := sum_gridInterval_discreteConv_eq_boxConv (T0 := T0) (k_split := k_split)
      (bi := bi) (r := r - 1) (m_bins := bi) (s_target := s_tot) a_lo
    rw [hrm1] at hs
    rw [← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun fin _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl hstep]
  -- Define `D_fin := Ico (A0 + max 228 u0 * hf) (A0 + 708 * hf) \ U_fin` (`card ≤ 1500`).
  have hDfin_card : (Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0) \
      U_fin).card ≤ 1500 := by
    have heq : Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0) \ U_fin =
        Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0) \
          U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T) := by
      ext fin
      simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_filter, U_fin]
      constructor
      · rintro ⟨⟨h1, h2⟩, hnot⟩
        refine ⟨⟨h1, h2⟩, fun ⟨hU, hfc, hT⟩ => hnot ⟨hU, hfc, hT, hcut_lo fin hU hfc h1⟩⟩
      · rintro ⟨⟨h1, h2⟩, hnot⟩
        exact ⟨⟨h1, h2⟩, fun ⟨hU, hfc, hT, _⟩ => hnot ⟨hU, hfc, hT⟩⟩
    rw [heq]
    exact gridFin_sdiff_U_card_le hT0_12 hT_lo hA_hi hB_lo hB_hi hks_lo hks_hi hSbad
  -- Bound difference `LHS_grid - RHS_U_fin` by splitting each `fin ∈ gridInterval bi` into
  -- (a) `fin ∉ U_fin` (`≤ 1500` terms total) and (b) `fin ∈ U_fin` (inner `ordConv` hole error).
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico (max 228 u0) 708) : Set ℕ)
      (fun bi => gridInterval T0 k_split bi) := by
    intro b1 _ b2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_Ico.mp hx1 with ⟨l1, r1⟩
    rcases Finset.mem_Ico.mp hx2 with ⟨l2, r2⟩
    have hhf : 0 < hf T0 := by unfold hf; omega
    have hq1 : (x - A0 T0 k_split) / hf T0 = b1 := by
      have ha : b1 * hf T0 ≤ x - A0 T0 k_split := by omega
      have hb : x - A0 T0 k_split < (b1 + 1) * hf T0 := by
        have : (b1 + 1) * hf T0 = b1 * hf T0 + hf T0 := by ring
        omega
      have := (Nat.le_div_iff_mul_le hhf).mpr ha
      have := (Nat.div_lt_iff_lt_mul hhf).mpr hb
      omega
    have hq2 : (x - A0 T0 k_split) / hf T0 = b2 := by
      have ha : b2 * hf T0 ≤ x - A0 T0 k_split := by omega
      have hb : x - A0 T0 k_split < (b2 + 1) * hf T0 := by
        have : (b2 + 1) * hf T0 = b2 * hf T0 + hf T0 := by ring
        omega
      have := (Nat.le_div_iff_mul_le hhf).mpr ha
      have := (Nat.div_lt_iff_lt_mul hhf).mpr hb
      omega
    exact hne (hq1.symm.trans hq2)
  have hbi_union : (Finset.Ico (max 228 u0) 708).biUnion (fun bi => gridInterval T0 k_split bi) =
      Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_Ico, gridInterval]
    have hhf : 0 < hf T0 := by unfold hf; omega
    constructor
    · rintro ⟨bi, ⟨hlo, hhi⟩, hx1, hx2⟩
      have h1 : max 228 u0 * hf T0 ≤ bi * hf T0 := Nat.mul_le_mul_right _ hlo
      have h2 : (bi + 1) * hf T0 ≤ 708 * hf T0 := Nat.mul_le_mul_right _ (by omega)
      omega
    · rintro ⟨hx1, hx2⟩
      refine ⟨(x - A0 T0 k_split) / hf T0, ⟨?_, ?_⟩, ?_, ?_⟩
      · exact (Nat.le_div_iff_mul_le hhf).mpr (by omega)
      · exact (Nat.div_lt_iff_lt_mul hhf).mpr (by omega)
      · have := Nat.div_mul_le_self (x - A0 T0 k_split) (hf T0); omega
      · have := Nat.lt_mul_div_succ (x - A0 T0 k_split) hhf; rw [Nat.mul_comm] at this; omega
  -- Pointwise nonnegativity of `U_fin` summand.
  have hrhs_nn : ∀ fin ∈ U_fin,
      0 ≤ (if fin ≤ s_tot then a_s fin * ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin) else 0) := by
    intro fin hfin
    have hfinU := (Finset.mem_filter.mp hfin).1
    have hq := qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hfinU).1).2
    have haf : 0 ≤ a_s fin := le_trans (ha_nn _ hq) (ha_s_lo fin hfinU)
    split_ifs
    · refine mul_nonneg haf (Finset.sum_nonneg fun l hl => List.prod_nonneg fun y hy => ?_)
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hxU := (Finset.mem_filter.mp ((mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2 x hx)).1
      exact le_trans (ha_nn _ (qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1).2))
        (ha_s_lo x hxU)
    · exact le_refl 0
  -- Compare `∑ bi, ∑ fin ∈ gridInterval bi, g_lo bi fin` against `∑ fin ∈ U_fin, g_act fin`:
  -- First drop `U_fin` outside `biUnion` (nonnegative!), then compare on `gridInterval bi ∩ U_fin`
  -- and bound `gridInterval bi \ U_fin`!
  have hrhs_ge_inter :
      ∑ bi ∈ Finset.Ico (max 228 u0) 708,
        ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          (if fin ≤ s_tot then a_s fin * ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin) else 0) ≤
      ∑ fin ∈ U_fin,
        (if fin ≤ s_tot then a_s fin * ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin) else 0) := by
    rw [← Finset.sum_biUnion (fun b1 hb1 b2 hb2 hne =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj hb1 hb2 hne))]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun fin hfin _ => hrhs_nn fin hfin)
    intro fin hfin
    rcases Finset.mem_biUnion.mp hfin with ⟨_, _, hf⟩
    exact (Finset.mem_inter.mp hf).2
  -- Bound each missing `fin ∈ gridInterval bi \ U_fin`: `a_lo bi * discreteConv (r-1) ≤ 35^r * T0^(r-2)`.
  have hmiss_term : ∀ bi ∈ Finset.Ico (max 228 u0) 708, ∀ fin ∈ gridInterval T0 k_split bi,
      (if fin ≤ s_tot then
        a_lo bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) bi
          (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin)
       else 0) ≤ (35 : ℝ) ^ r * (T0 : ℝ) ^ (r - 2) := by
    intro bi hbi fin _
    have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
    have h35_nn : (0 : ℝ) ≤ (35 : ℝ) ^ r * (T0 : ℝ) ^ (r - 2) := by positivity
    split_ifs
    · have hG_card : (gridPref T0 k_split bi).card ≤ T0 := by
        unfold gridPref; rw [Nat.card_Ico]; unfold hf
        have : bi * (T0 / 1200 + 2) ≤ 708 * (T0 / 1200 + 2) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hcard_le := card_listsOfLen_sum_le (gridPref T0 k_split bi) (r - 1) (by omega) (s_tot - fin)
      have hconv_le : discreteConv (r - 1) (A0 T0 k_split) (hf T0) bi
          (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) ≤
          ((gridPref T0 k_split bi).card : ℝ) ^ (r - 2) * (35 : ℝ) ^ (r - 1) := by
        unfold discreteConv
        calc ∑ l ∈ (listsOfLen (gridPref T0 k_split bi) (r - 1)).filter (fun l => l.sum = s_tot - fin),
              (l.map (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo)).prod
            ≤ ∑ _l ∈ _, (35 : ℝ) ^ (r - 1) := by
              refine Finset.sum_le_sum fun l hl => ?_
              rcases mem_listsOfLen.mp (Finset.mem_filter.mp hl).1 with ⟨hlen, hel⟩
              have haux : ∀ xs : List ℕ, (∀ x ∈ xs, x ∈ gridPref T0 k_split bi) →
                  (xs.map (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo)).prod ≤ (35 : ℝ) ^ xs.length := by
                intro xs; induction xs with
                | nil => intro _; simp
                | cons y ys ih =>
                  intro hxs; simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
                  have hyG := Finset.mem_Ico.mp (hxs y (by simp))
                  have hhf : 0 < hf T0 := by unfold hf; omega
                  have hdiv : (y - A0 T0 k_split) / hf T0 < bi := (Nat.div_lt_iff_lt_mul hhf).mpr (by omega)
                  have hy35 : binPiecewise (A0 T0 k_split) (hf T0) bi a_lo y ≤ 35 := by
                    unfold binPiecewise; rw [ite_eq_left ⟨hyG.1, hyG.2⟩]; exact ha_le _ (by omega)
                  have hys : ∀ x ∈ ys, x ∈ gridPref T0 k_split bi := fun x hx => hxs x (by simp [hx])
                  refine mul_le_mul hy35 (ih hys) (List.prod_nonneg fun z hz => ?_) (by norm_num)
                  rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
                  have hxG := Finset.mem_Ico.mp (hys x hx)
                  have hdivx : (x - A0 T0 k_split) / hf T0 < bi := (Nat.div_lt_iff_lt_mul hhf).mpr (by omega)
                  unfold binPiecewise; rw [ite_eq_left ⟨hxG.1, hxG.2⟩]; exact ha_nn _ (by omega)
              rw [← hlen]; exact haux l hel
          _ = (((listsOfLen (gridPref T0 k_split bi) (r - 1)).filter (fun l => l.sum = s_tot - fin)).card : ℝ) * (35 : ℝ) ^ (r - 1) := by simp
          _ ≤ ((gridPref T0 k_split bi).card : ℝ) ^ (r - 2) * (35 : ℝ) ^ (r - 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hr2 : r - 1 - 1 = r - 2 := by omega
              rw [hr2] at hcard_le
              exact_mod_cast hcard_le
      have hG_pow : ((gridPref T0 k_split bi).card : ℝ) ^ (r - 2) ≤ (T0 : ℝ) ^ (r - 2) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hG_card) _
      have hconv_nn : 0 ≤ discreteConv (r - 1) (A0 T0 k_split) (hf T0) bi
          (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) := by
        unfold discreteConv
        refine Finset.sum_nonneg fun l hl => List.prod_nonneg fun z hz => ?_
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        have hxG := Finset.mem_Ico.mp ((mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2 x hx)
        have hhf : 0 < hf T0 := by unfold hf; omega
        have hdivx : (x - A0 T0 k_split) / hf T0 < bi := (Nat.div_lt_iff_lt_mul hhf).mpr (by omega)
        unfold binPiecewise; rw [ite_eq_left ⟨hxG.1, hxG.2⟩]; exact ha_nn _ (by omega)
      have hpow_r : (35 : ℝ) * ((T0 : ℝ) ^ (r - 2) * (35 : ℝ) ^ (r - 1)) = (35 : ℝ) ^ r * (T0 : ℝ) ^ (r - 2) := by
        rcases hr with rfl | rfl | rfl <;> ring
      calc a_lo bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) bi _ (s_tot - fin)
          ≤ 35 * ((T0 : ℝ) ^ (r - 2) * (35 : ℝ) ^ (r - 1)) :=
            mul_le_mul (ha_le bi hbi_lt) (le_trans hconv_le (mul_le_mul_of_nonneg_right hG_pow (by positivity)))
              hconv_nn (by norm_num)
        _ = (35 : ℝ) ^ r * (T0 : ℝ) ^ (r - 2) := hpow_r
    · exact h35_nn
  -- Split each `gridInterval bi` into `gridInterval bi ∩ U_fin` and `gridInterval bi \ U_fin`.
  have hsplit_bi : ∀ bi ∈ Finset.Ico (max 228 u0) 708,
      (∑ fin ∈ gridInterval T0 k_split bi,
        if fin ≤ s_tot then a_lo bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) bi
          (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) else 0) -
      (∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
        if fin ≤ s_tot then a_s fin * ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin) else 0) ≤
      ((gridInterval T0 k_split bi \ U_fin).card : ℝ) * ((35 : ℝ) ^ r * (T0 : ℝ) ^ (r - 2)) +
      ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
        if fin ≤ s_tot then
          a_lo bi * (discreteConv (r - 1) (A0 T0 k_split) (hf T0) bi
            (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) -
            ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin))
        else 0 := by
    intro bi hbi
    have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
    have hpart :
        (∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          if fin ≤ s_tot then a_lo bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) bi
            (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) else 0) +
        (∑ fin ∈ gridInterval T0 k_split bi \ U_fin,
          if fin ≤ s_tot then a_lo bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) bi
            (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) else 0) =
        ∑ fin ∈ gridInterval T0 k_split bi,
          if fin ≤ s_tot then a_lo bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) bi
            (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) else 0 := by
      have hsdiff : gridInterval T0 k_split bi \ (gridInterval T0 k_split bi ∩ U_fin) =
          gridInterval T0 k_split bi \ U_fin := by ext x; simp
      rw [add_comm, ← hsdiff]
      exact Finset.sum_sdiff Finset.inter_subset_left
    rw [← hpart]
    have hdiff_bd :
        (∑ fin ∈ gridInterval T0 k_split bi \ U_fin,
          if fin ≤ s_tot then a_lo bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) bi
            (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) else 0) ≤
        ((gridInterval T0 k_split bi \ U_fin).card : ℝ) * ((35 : ℝ) ^ r * (T0 : ℝ) ^ (r - 2)) := by
      calc _ ≤ ∑ _fin ∈ gridInterval T0 k_split bi \ U_fin, (35 : ℝ) ^ r * (T0 : ℝ) ^ (r - 2) :=
            Finset.sum_le_sum fun fin hfin => hmiss_term bi hbi fin (Finset.mem_sdiff.mp hfin).1
        _ = _ := by simp
    have hinter_bd :
        (∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          if fin ≤ s_tot then a_lo bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) bi
            (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) else 0) -
        (∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          if fin ≤ s_tot then a_s fin * ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin) else 0) ≤
        ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          if fin ≤ s_tot then
            a_lo bi * (discreteConv (r - 1) (A0 T0 k_split) (hf T0) bi
              (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) -
              ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin))
          else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun fin hfin => ?_
      rcases Finset.mem_inter.mp hfin with ⟨hfG, hfU⟩
      have hfinU := (Finset.mem_filter.mp hfU).1
      have hfinfc := (Finset.mem_filter.mp hfU).2.1
      have hfinA : A ≤ fin := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hfinU).1).1
      have hq_eq : qOf T0 k_split fin = bi := by
        have hfb := (mem_gridInterval_iff (by omega)).mp hfG
        unfold qOf; rw [ite_eq_right (by omega), hfb]
      have ha_le_as : a_lo bi ≤ a_s fin := by rw [← hq_eq]; exact ha_s_lo fin hfinU
      have hord_nn : 0 ≤ ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin) := by
        unfold ordConv ordLists
        refine Finset.sum_nonneg fun l hl => List.prod_nonneg fun y hy => ?_
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        have hxU := (Finset.mem_filter.mp ((mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2 x hx)).1
        exact le_trans (ha_nn _ (qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1).2))
          (ha_s_lo x hxU)
      split_ifs
      · nlinarith only [ha_le_as, hord_nn]
      · simp
    linarith only [hdiff_bd, hinter_bd]
  -- Sum `hsplit_bi` over `bi ∈ Ico (max 228 u0) 708`.
  have hsum_diff_card :
      ∑ bi ∈ Finset.Ico (max 228 u0) 708, (gridInterval T0 k_split bi \ U_fin).card =
      (Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0) \ U_fin).card := by
    rw [← Finset.card_biUnion (fun b1 hb1 b2 hb2 hne =>
      Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hdisj hb1 hb2 hne))]
    congr 1
    rw [← hbi_union]
    ext x; simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨bi, hbi, hxG, hxU⟩; exact ⟨⟨bi, hbi, hxG⟩, hxU⟩
    · rintro ⟨⟨bi, hbi, hxG⟩, hxU⟩; exact ⟨bi, hbi, hxG, hxU⟩
  -- Bound the inner `ordConv` hole sum by cases `r = 2` (injective `s_tot - fin`) vs `r ∈ {3, 4}`.
  have hinner_tot :
      (1 / (T0 : ℝ)) ^ (r - 1) *
        ∑ bi ∈ Finset.Ico (max 228 u0) 708,
          ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
            (if fin ≤ s_tot then
              a_lo bi * (discreteConv (r - 1) (A0 T0 k_split) (hf T0) bi
                (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) -
                ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin))
             else 0) ≤
      (5 * 10 ^ 13 : ℝ) / (T0 : ℝ) := by
    rcases hr with rfl | rfl | rfl
    · -- `r = 2`: `r - 1 = 1`; difference is `≤ 35 * 35` ONLY when `s_tot - fin ∈ gridPref 708 \ U''`!
      simp only [Nat.reduceSub, pow_one]
      have hpt : ∀ bi ∈ Finset.Ico (max 228 u0) 708, ∀ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          (if fin ≤ s_tot then
            a_lo bi * (discreteConv 1 (A0 T0 k_split) (hf T0) bi
              (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) -
              ordConv (U'.filter (· < fin)) 1 a_s (s_tot - fin))
           else 0) ≤
          if fin ≤ s_tot ∧ s_tot - fin ∈ gridPref T0 k_split 708 \ U'' then (35 : ℝ) * 35 else 0 := by
        intro bi hbi fin hfin
        have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
        rcases Finset.mem_inter.mp hfin with ⟨hfG, hfU⟩
        have hfin_ge : A0 T0 k_split + bi * hf T0 ≤ fin := (Finset.mem_Ico.mp hfG).1
        have hbp_nn : ∀ x ∈ gridPref T0 k_split bi,
            0 ≤ binPiecewise (A0 T0 k_split) (hf T0) bi a_lo x := by
          intro x hx; rcases Finset.mem_Ico.mp hx with ⟨hlo, hhi⟩
          have hhf : 0 < hf T0 := by unfold hf; omega
          have hdiv : (x - A0 T0 k_split) / hf T0 < bi := (Nat.div_lt_iff_lt_mul hhf).mpr (by omega)
          unfold binPiecewise; rw [ite_eq_left ⟨hlo, hhi⟩]; exact ha_nn _ (by omega)
        have hbp_le35 : ∀ x ∈ gridPref T0 k_split bi,
            binPiecewise (A0 T0 k_split) (hf T0) bi a_lo x ≤ 35 := by
          intro x hx; rcases Finset.mem_Ico.mp hx with ⟨hlo, hhi⟩
          have hhf : 0 < hf T0 := by unfold hf; omega
          have hdiv : (x - A0 T0 k_split) / hf T0 < bi := (Nat.div_lt_iff_lt_mul hhf).mpr (by omega)
          unfold binPiecewise; rw [ite_eq_left ⟨hlo, hhi⟩]; exact ha_le _ (by omega)
        by_cases hle : fin ≤ s_tot
        · rw [ite_eq_left hle]
          set x := s_tot - fin
          have hord1 : ∀ (S : Finset ℕ) (f : ℕ → ℝ), ordConv S 1 f x = if x ∈ S then f x else 0 := by
            intro S f
            unfold ordConv ordLists
            by_cases hxS : x ∈ S
            · rw [ite_eq_left hxS]
              have heq : (listsOfLen S 1).filter (fun l => l.sum = x) = {[x]} := by
                ext l; simp only [Finset.mem_filter, Finset.mem_singleton]
                constructor
                · rintro ⟨hm, hs⟩
                  rcases List.length_eq_one_iff.mp (mem_listsOfLen.mp hm).1 with ⟨y, rfl⟩
                  simp at hs; subst hs; rfl
                · rintro rfl; exact ⟨mem_listsOfLen.mpr ⟨rfl, fun y hy => by simp at hy; subst hy; exact hxS⟩, by simp⟩
              rw [heq]; simp
            · rw [ite_eq_right hxS]
              have hemp : (listsOfLen S 1).filter (fun l => l.sum = x) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro l hl
                rcases List.length_eq_one_iff.mp (mem_listsOfLen.mp hl).1 with ⟨y, rfl⟩
                have hyS := (mem_listsOfLen.mp hl).2 y (by simp)
                simp only [List.sum_cons, List.sum_nil, add_zero]
                intro heq; subst heq; exact hxS hyS
              rw [hemp]; simp
          change a_lo bi * (ordConv (gridPref T0 k_split bi) 1 _ x - ordConv (U'.filter (· < fin)) 1 a_s x) ≤ _
          rw [hord1, hord1]
          by_cases hxG : x ∈ gridPref T0 k_split bi
          · rw [ite_eq_left hxG]
            have hxG708 : x ∈ gridPref T0 k_split 708 := by
              rcases Finset.mem_Ico.mp hxG with ⟨h1, h2⟩
              have : bi * hf T0 ≤ 708 * hf T0 := Nat.mul_le_mul_right _ (by omega)
              exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
            by_cases hxU'' : x ∈ U''
            · have hxU : x ∈ U' := (Finset.mem_sdiff.mp hxU'').1
              have hxNE : x ∉ I_edge T0 k_split := (Finset.mem_sdiff.mp hxU'').2
              have hxlt : x < fin := lt_of_lt_of_le (Finset.mem_Ico.mp hxG).2 hfin_ge
              rw [ite_eq_left (Finset.mem_filter.mpr ⟨hxU, hxlt⟩)]
              have hxA : A ≤ x := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1).1
              have hq_eq := qOf_eq_fineBin_of_not_I_edge hT0_12 hA_lo hks_hi hxA hxNE
              have hbp_le : binPiecewise (A0 T0 k_split) (hf T0) bi a_lo x ≤ a_s x := by
                rcases Finset.mem_Ico.mp hxG with ⟨hlo, hhi⟩
                have hhf : 0 < hf T0 := by unfold hf; omega
                have hdiv : (x - A0 T0 k_split) / hf T0 < bi := (Nat.div_lt_iff_lt_mul hhf).mpr (by omega)
                unfold binPiecewise; rw [ite_eq_left ⟨hlo, hhi⟩]
                have := ha_s_lo x hxU; rwa [hq_eq] at this
              have hle0 : a_lo bi * (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo x - a_s x) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (ha_nn bi hbi_lt) (by linarith)
              split_ifs <;> linarith
            · have hrhs_eq : (if fin ≤ s_tot ∧ x ∈ gridPref T0 k_split 708 \ U'' then (35 : ℝ) * 35 else 0) = 35 * 35 :=
                ite_eq_left ⟨hle, Finset.mem_sdiff.mpr ⟨hxG708, hxU''⟩⟩
              rw [hrhs_eq]
              have hsub_le : binPiecewise (A0 T0 k_split) (hf T0) bi a_lo x -
                  (if x ∈ U'.filter (· < fin) then a_s x else 0) ≤ 35 := by
                have h2_nn : 0 ≤ if x ∈ U'.filter (· < fin) then a_s x else 0 := by
                  split_ifs with hm
                  · have hxU := (Finset.mem_filter.mp hm).1
                    exact le_trans (ha_nn _ (qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1).2))
                      (ha_s_lo x hxU)
                  · exact le_refl 0
                linarith only [hbp_le35 x hxG, h2_nn]
              have h1 := mul_le_mul_of_nonneg_left hsub_le (ha_nn bi hbi_lt)
              have h2 : a_lo bi * 35 ≤ 35 * 35 := by linarith [ha_le bi hbi_lt]
              linarith
          · rw [ite_eq_right hxG]
            have h2_nn : 0 ≤ if x ∈ U'.filter (· < fin) then a_s x else 0 := by
              split_ifs with hm
              · have hxU := (Finset.mem_filter.mp hm).1
                exact le_trans (ha_nn _ (qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1).2))
                  (ha_s_lo x hxU)
              · exact le_refl 0
            have hle0 : a_lo bi * (0 - if x ∈ U'.filter (· < fin) then a_s x else 0) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (ha_nn bi hbi_lt) (by linarith)
            have hrhs_nn' : (0 : ℝ) ≤ if fin ≤ s_tot ∧ x ∈ gridPref T0 k_split 708 \ U'' then (35 : ℝ) * 35 else 0 := by
              split_ifs <;> norm_num
            linarith only [hle0, hrhs_nn']
        · rw [ite_eq_right hle, ite_eq_right (by tauto)]
      -- Wait: replace that `mul_le_mul` cleanly below; first bound the count of `fin` hitting `gridPref 708 \ U''`!
      have hcard_hit : ((Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0)).filter
          (fun fin => fin ≤ s_tot ∧ s_tot - fin ∈ gridPref T0 k_split 708 \ U'')).card ≤ 1800 := by
        have hinj : Set.InjOn (fun fin => s_tot - fin)
            (↑((Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0)).filter
              (fun fin => fin ≤ s_tot ∧ s_tot - fin ∈ gridPref T0 k_split 708 \ U''))) := by
          intro a ha b hb heq
          dsimp only at heq
          have ha1 := (Finset.mem_filter.mp ha).2.1
          have hb1 := (Finset.mem_filter.mp hb).2.1
          omega
        have himg := Finset.card_le_card_of_injOn (fun fin => s_tot - fin)
          (fun fin hfin => (Finset.mem_filter.mp hfin).2.2) hinj
        have hdiff_card : (gridPref T0 k_split 708 \ U'').card ≤ 1800 := by
          have hsub : gridPref T0 k_split 708 \ U'' ⊆ (gridPref T0 k_split 708 \ U') ∪ I_edge T0 k_split := by
            intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hxG, hxNU''⟩
            by_cases hxU : x ∈ U'
            · exact Finset.mem_union_right _ (by by_contra hne; exact hxNU'' (Finset.mem_sdiff.mpr ⟨hxU, hne⟩))
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxG, hxU⟩)
          exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
            (by have h1 : (gridPref T0 k_split 708 \ U').card ≤ 1500 :=
                  gridPref_sdiff_U_card_le hT0_12 hA_hi hB_lo hks_lo hks_hi hSbad (le_refl 708)
                have h2 := I_edge_card_le hT0_12 hks_lo hks_hi; omega))
        exact le_trans himg hdiff_card
      have hsum_le :
          ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
              (if fin ≤ s_tot then
                a_lo bi * (discreteConv 1 (A0 T0 k_split) (hf T0) bi
                  (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) -
                  ordConv (U'.filter (· < fin)) 1 a_s (s_tot - fin))
               else 0) ≤
          1800 * ((35 : ℝ) * 35) := by
        calc _ ≤ ∑ bi ∈ Finset.Ico (max 228 u0) 708,
              ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
                (if fin ≤ s_tot ∧ s_tot - fin ∈ gridPref T0 k_split 708 \ U'' then (35 : ℝ) * 35 else 0) :=
              Finset.sum_le_sum fun bi hbi => Finset.sum_le_sum fun fin hfin => hpt bi hbi fin hfin
          _ ≤ ∑ bi ∈ Finset.Ico (max 228 u0) 708,
              ∑ fin ∈ gridInterval T0 k_split bi,
                (if fin ≤ s_tot ∧ s_tot - fin ∈ gridPref T0 k_split 708 \ U'' then (35 : ℝ) * 35 else 0) :=
              Finset.sum_le_sum fun bi _ => Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
                (fun _ _ _ => by split_ifs <;> norm_num)
          _ = ∑ fin ∈ Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0),
                (if fin ≤ s_tot ∧ s_tot - fin ∈ gridPref T0 k_split 708 \ U'' then (35 : ℝ) * 35 else 0) := by
              rw [← hbi_union, Finset.sum_biUnion hdisj]
          _ = (((Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0)).filter
                (fun fin => fin ≤ s_tot ∧ s_tot - fin ∈ gridPref T0 k_split 708 \ U'')).card : ℝ) *
                ((35 : ℝ) * 35) := by
              rw [← Finset.sum_filter]; simp
          _ ≤ 1800 * ((35 : ℝ) * 35) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_hit) (by norm_num)
      rw [one_div_mul_eq_div, div_le_div_iff_of_pos_right hT0_pos]
      linarith
    · -- `r = 3`: `r - 1 = 2`; use `ordConv_lower_of_gridPref` per `fin` (at most `T0` terms, each `≤ 35 * 10^12 / T0`!)
      simp only [Nat.reduceSub]
      have hterm : ∀ bi ∈ Finset.Ico (max 228 u0) 708, ∀ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          (1 / (T0 : ℝ)) ^ 2 *
            (if fin ≤ s_tot then
              a_lo bi * (discreteConv 2 (A0 T0 k_split) (hf T0) bi
                (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) -
                ordConv (U'.filter (· < fin)) 2 a_s (s_tot - fin))
             else 0) ≤
          (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) := by
        intro bi hbi fin hfin
        have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
        have hfin_ge : A0 T0 k_split + bi * hf T0 ≤ fin := (Finset.mem_Ico.mp (Finset.mem_inter.mp hfin).1).1
        split_ifs
        · have hlo := ordConv_lower_of_gridPref (T := T) (A := A) (B := B) (u := bi) (m := 2)
            (s := s_tot - fin) (cut := fin) hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
            (Or.inl rfl) (by omega) hfin_ge ha_nn ha_le ha_s_lo
          simp only [Nat.reduceSub, pow_one] at hlo
          have hsub : (1 / (T0 : ℝ)) * (discreteConv 2 (A0 T0 k_split) (hf T0) bi
              (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) -
              ordConv (U'.filter (· < fin)) 2 a_s (s_tot - fin)) ≤ (10 ^ 12 : ℝ) / (T0 : ℝ) := by
            linarith only [hlo]
          have hrew : (1 / (T0 : ℝ)) ^ 2 *
              (a_lo bi * (discreteConv 2 (A0 T0 k_split) (hf T0) bi
                (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) -
                ordConv (U'.filter (· < fin)) 2 a_s (s_tot - fin))) =
              (1 / (T0 : ℝ)) * (a_lo bi * ((1 / (T0 : ℝ)) *
                (discreteConv 2 (A0 T0 k_split) (hf T0) bi
                  (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) -
                  ordConv (U'.filter (· < fin)) 2 a_s (s_tot - fin)))) := by ring
          rw [hrew]
          have hmul : a_lo bi * ((1 / (T0 : ℝ)) *
              (discreteConv 2 (A0 T0 k_split) (hf T0) bi
                (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) -
                ordConv (U'.filter (· < fin)) 2 a_s (s_tot - fin))) ≤
              35 * ((10 ^ 12 : ℝ) / (T0 : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hsub (ha_nn bi hbi_lt)
            have h2 : a_lo bi * ((10 ^ 12 : ℝ) / (T0 : ℝ)) ≤ 35 * ((10 ^ 12 : ℝ) / (T0 : ℝ)) :=
              mul_le_mul_of_nonneg_right (ha_le bi hbi_lt) (by positivity)
            linarith only [h1, h2]
          have h3 := mul_le_mul_of_nonneg_left hmul (div_nonneg zero_le_one hT0_pos.le)
          have hrhs : (1 / (T0 : ℝ)) * (35 * ((10 ^ 12 : ℝ) / (T0 : ℝ))) =
              (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) := by ring
          linarith only [h3, hrhs]
        · rw [mul_zero]; positivity
      rw [Finset.mul_sum]
      calc ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            (1 / (T0 : ℝ)) ^ 2 * ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin, _
          = ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin, (1 / (T0 : ℝ)) ^ 2 * _ :=
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
        _ ≤ ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            ∑ _fin ∈ gridInterval T0 k_split bi ∩ U_fin, (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) :=
            Finset.sum_le_sum fun bi hbi => Finset.sum_le_sum fun fin hfin => hterm bi hbi fin hfin
        _ ≤ ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            ∑ _fin ∈ gridInterval T0 k_split bi, (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
              (fun _ _ _ => by positivity)
        _ = ((Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0)).card : ℝ) *
            ((35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2)) := by
            rw [← Finset.sum_biUnion hdisj, hbi_union]; simp
        _ ≤ (T0 : ℝ) * ((35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : (Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0)).card ≤ T0 := by
              rw [Nat.card_Ico]; unfold hf; omega
            exact_mod_cast hc
        _ ≤ (5 * 10 ^ 13 : ℝ) / (T0 : ℝ) := by
            have hrew : (T0 : ℝ) * ((35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2)) =
                (35 * 10 ^ 12 : ℝ) / (T0 : ℝ) := by field_simp [hT0_pos.ne']
            rw [hrew, div_le_div_iff_of_pos_right hT0_pos]; norm_num
    · -- `r = 4`: `r - 1 = 3`; identical to `r = 3`!
      simp only [Nat.reduceSub]
      have hterm : ∀ bi ∈ Finset.Ico (max 228 u0) 708, ∀ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          (1 / (T0 : ℝ)) ^ 3 *
            (if fin ≤ s_tot then
              a_lo bi * (discreteConv 3 (A0 T0 k_split) (hf T0) bi
                (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) -
                ordConv (U'.filter (· < fin)) 3 a_s (s_tot - fin))
             else 0) ≤
          (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) := by
        intro bi hbi fin hfin
        have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
        have hfin_ge : A0 T0 k_split + bi * hf T0 ≤ fin := (Finset.mem_Ico.mp (Finset.mem_inter.mp hfin).1).1
        split_ifs
        · have hlo := ordConv_lower_of_gridPref (T := T) (A := A) (B := B) (u := bi) (m := 3)
            (s := s_tot - fin) (cut := fin) hT0 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
            (Or.inr (Or.inl rfl)) (by omega) hfin_ge ha_nn ha_le ha_s_lo
          simp only [Nat.reduceSub] at hlo
          have hsub : (1 / (T0 : ℝ)) ^ 2 * (discreteConv 3 (A0 T0 k_split) (hf T0) bi
              (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) -
              ordConv (U'.filter (· < fin)) 3 a_s (s_tot - fin)) ≤ (10 ^ 12 : ℝ) / (T0 : ℝ) := by
            linarith only [hlo]
          have hrew : (1 / (T0 : ℝ)) ^ 3 *
              (a_lo bi * (discreteConv 3 (A0 T0 k_split) (hf T0) bi
                (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) -
                ordConv (U'.filter (· < fin)) 3 a_s (s_tot - fin))) =
              (1 / (T0 : ℝ)) * (a_lo bi * ((1 / (T0 : ℝ)) ^ 2 *
                (discreteConv 3 (A0 T0 k_split) (hf T0) bi
                  (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) -
                  ordConv (U'.filter (· < fin)) 3 a_s (s_tot - fin)))) := by ring
          rw [hrew]
          have hmul : a_lo bi * ((1 / (T0 : ℝ)) ^ 2 *
              (discreteConv 3 (A0 T0 k_split) (hf T0) bi
                (binPiecewise (A0 T0 k_split) (hf T0) bi a_lo) (s_tot - fin) -
                ordConv (U'.filter (· < fin)) 3 a_s (s_tot - fin))) ≤
              35 * ((10 ^ 12 : ℝ) / (T0 : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hsub (ha_nn bi hbi_lt)
            have h2 : a_lo bi * ((10 ^ 12 : ℝ) / (T0 : ℝ)) ≤ 35 * ((10 ^ 12 : ℝ) / (T0 : ℝ)) :=
              mul_le_mul_of_nonneg_right (ha_le bi hbi_lt) (by positivity)
            linarith only [h1, h2]
          have h3 := mul_le_mul_of_nonneg_left hmul (div_nonneg zero_le_one hT0_pos.le)
          have hrhs : (1 / (T0 : ℝ)) * (35 * ((10 ^ 12 : ℝ) / (T0 : ℝ))) =
              (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) := by ring
          linarith only [h3, hrhs]
        · rw [mul_zero]; positivity
      rw [Finset.mul_sum]
      calc ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            (1 / (T0 : ℝ)) ^ 3 * ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin, _
          = ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin, (1 / (T0 : ℝ)) ^ 3 * _ :=
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
        _ ≤ ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            ∑ _fin ∈ gridInterval T0 k_split bi ∩ U_fin, (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) :=
            Finset.sum_le_sum fun bi hbi => Finset.sum_le_sum fun fin hfin => hterm bi hbi fin hfin
        _ ≤ ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            ∑ _fin ∈ gridInterval T0 k_split bi, (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
              (fun _ _ _ => by positivity)
        _ = ((Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0)).card : ℝ) *
            ((35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2)) := by
            rw [← Finset.sum_biUnion hdisj, hbi_union]; simp
        _ ≤ (T0 : ℝ) * ((35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : (Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0)).card ≤ T0 := by
              rw [Nat.card_Ico]; unfold hf; omega
            exact_mod_cast hc
        _ ≤ (5 * 10 ^ 13 : ℝ) / (T0 : ℝ) := by
            have hrew : (T0 : ℝ) * ((35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2)) =
                (35 * 10 ^ 12 : ℝ) / (T0 : ℝ) := by field_simp [hT0_pos.ne']
            rw [hrew, div_le_div_iff_of_pos_right hT0_pos]; norm_num
  -- Combine missing-`fin` error (`≤ 1500 * 35^4 / T0 ≤ 5e13 / T0`) and inner error (`≤ 5e13 / T0`).
  have hmiss_tot :
      (1 / (T0 : ℝ)) ^ (r - 1) *
        (∑ bi ∈ Finset.Ico (max 228 u0) 708,
          ((gridInterval T0 k_split bi \ U_fin).card : ℝ) * ((35 : ℝ) ^ r * (T0 : ℝ) ^ (r - 2))) ≤
      (5 * 10 ^ 13 : ℝ) / (T0 : ℝ) := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, hsum_diff_card]
    have hc_r : ((Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0) \ U_fin).card : ℝ) ≤
        1500 := by exact_mod_cast hDfin_card
    have hpow_simp : (1 / (T0 : ℝ)) ^ (r - 1) * ((T0 : ℝ) ^ (r - 2)) = 1 / (T0 : ℝ) := by
      rcases hr with rfl | rfl | rfl <;> (simp only [Nat.reduceSub]; field_simp [hT0_pos.ne'])
    have hrew : (1 / (T0 : ℝ)) ^ (r - 1) *
        (((Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0) \ U_fin).card : ℝ) *
          ((35 : ℝ) ^ r * (T0 : ℝ) ^ (r - 2))) =
        (((Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0) \ U_fin).card : ℝ) *
          (35 : ℝ) ^ r) / (T0 : ℝ) := by
      calc _ = (((Finset.Ico _ _ \ U_fin).card : ℝ) * (35 : ℝ) ^ r) *
              ((1 / (T0 : ℝ)) ^ (r - 1) * (T0 : ℝ) ^ (r - 2)) := by ring
        _ = _ := by rw [hpow_simp]; ring
    rw [hrew, div_le_div_iff_of_pos_right hT0_pos]
    have h35r : (35 : ℝ) ^ r ≤ (35 : ℝ) ^ 4 := by rcases hr with rfl | rfl | rfl <;> norm_num
    nlinarith only [hc_r, h35r]
  have hsum_all := Finset.sum_le_sum hsplit_bi
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_all
  have hpow_nn : (0 : ℝ) ≤ (1 / (T0 : ℝ)) ^ (r - 1) := pow_nonneg (div_nonneg zero_le_one hT0_pos.le) _
  have hmul := mul_le_mul_of_nonneg_left hsum_all hpow_nn
  rw [mul_sub, mul_add] at hmul
  have hrhs_mul := mul_le_mul_of_nonneg_left hrhs_ge_inter hpow_nn
  have hsum5 : (5 * 10 ^ 13 : ℝ) / (T0 : ℝ) + (5 * 10 ^ 13 : ℝ) / (T0 : ℝ) = (10 ^ 14 : ℝ) / (T0 : ℝ) := by ring
  linarith only [hmul, hmiss_tot, hinner_tot, hrhs_mul, hsum5]

/-- Upper-bound analogue of `sum_fin_ordConv_lower`: sum of `ordConv (U'.filter (< fin)) (r - 1)`
over `fin ∈ U'.filter (finCut ≤ fin ∧ fin ≤ T ∧ cut_lo < fin)` is bounded ABOVE by the `polyQ_hi`
`boxConv` sum plus `10^{14} / T0` (`r ∈ {2, 3, 4}`). -/
theorem sum_fin_ordConv_upper {T0 T A B k_split u0 r s_tot cut_lo : ℕ}
    {a_s a_hi : ℕ → ℝ}
    (hT0 : 10 ^ 20 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hr : r = 2 ∨ r = 3 ∨ r = 4)
    (hcut_lo : ∀ fin ∈ U_good T0 T A B k_split,
      finCut T0 ≤ fin → cut_lo < fin → max 228 u0 ≤ fineBin T0 k_split fin)
    (ha_s_nn : ∀ x ∈ U_good T0 T A B k_split, 0 ≤ a_s x)
    (ha_s_hi : ∀ x ∈ U_good T0 T A B k_split, a_s x ≤ a_hi (qOf T0 k_split x))
    (ha_hi_nn : ∀ q < 708, 0 ≤ a_hi q) (ha_hi_le : ∀ q < 708, a_hi q ≤ 35) :
    let U' := U_good T0 T A B k_split
    (1 / (T0 : ℝ)) ^ (r - 1) *
      ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ cut_lo < fin),
        (if fin ≤ s_tot then a_s fin * ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin)
         else 0) ≤
    (1 / (T0 : ℝ)) ^ (r - 1) *
      (∑ s ∈ Finset.range (r * 708 + 1),
        polyQ_hi a_hi r u0 s *
          (boxConv r (hf T0)
            ((s_tot : ℤ) - (r : ℤ) * (A0 T0 k_split : ℤ) - (s : ℤ) * (hf T0 : ℤ)) : ℝ)) +
      (10 ^ 14 : ℝ) / (T0 : ℝ) := by
  intro U'
  set U'' := U' \ I_edge T0 k_split
  set U_fin := U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ cut_lo < fin)
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA0 := A0_lt_A hT0_12 hA_lo hks_hi
  have hr1 : 1 ≤ r := by rcases hr with rfl | rfl | rfl <;> omega
  rw [← sum_polyQ_hi_boxConv hr1 a_hi]
  have hstep : ∀ bi ∈ Finset.Ico (max 228 u0) 708,
      a_hi bi * ∑ t ∈ Finset.range ((r - 1) * (bi + 1) + 1),
        polyP a_hi (r - 1) (bi + 1) t *
          (boxConv r (hf T0)
            ((s_tot : ℤ) - (r : ℤ) * (A0 T0 k_split : ℤ) - ((bi + t : ℕ) : ℤ) * (hf T0 : ℤ)) : ℝ) =
      ∑ fin ∈ gridInterval T0 k_split bi,
        if fin ≤ s_tot then
          a_hi bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) (bi + 1)
            (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin)
        else 0 := by
    intro bi _
    have hrm1 : (r - 1) + 1 = r := by omega
    have hs := sum_gridInterval_discreteConv_eq_boxConv (T0 := T0) (k_split := k_split)
      (bi := bi) (r := r - 1) (m_bins := bi + 1) (s_target := s_tot) a_hi
    rw [hrm1] at hs
    rw [← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun fin _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl hstep]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico (max 228 u0) 708) : Set ℕ)
      (fun bi => gridInterval T0 k_split bi) := by
    intro b1 _ b2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx1_lo := (Finset.mem_Ico.mp hx1).1
    have hx2_lo := (Finset.mem_Ico.mp hx2).1
    have h1 := (mem_gridInterval_iff (by omega)).mp hx1
    have h2 := (mem_gridInterval_iff (by omega)).mp hx2
    exact hne (h1.symm.trans h2)
  have hbi_union : (Finset.Ico (max 228 u0) 708).biUnion (fun bi => gridInterval T0 k_split bi) =
      Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_Ico, gridInterval]
    have hhf : 0 < hf T0 := by unfold hf; omega
    constructor
    · rintro ⟨bi, ⟨hlo, hhi⟩, hx1, hx2⟩
      have h1 : max 228 u0 * hf T0 ≤ bi * hf T0 := Nat.mul_le_mul_right _ hlo
      have h2 : (bi + 1) * hf T0 ≤ 708 * hf T0 := Nat.mul_le_mul_right _ (by omega)
      omega
    · rintro ⟨hx1, hx2⟩
      refine ⟨(x - A0 T0 k_split) / hf T0, ⟨?_, ?_⟩, ?_, ?_⟩
      · exact (Nat.le_div_iff_mul_le hhf).mpr (by omega)
      · exact (Nat.div_lt_iff_lt_mul hhf).mpr (by omega)
      · have := Nat.div_mul_le_self (x - A0 T0 k_split) (hf T0); omega
      · have := Nat.lt_mul_div_succ (x - A0 T0 k_split) hhf; rw [Nat.mul_comm] at this; omega
  -- `U_fin` is completely contained in the disjoint union of `gridInterval bi` for `bi ∈ Ico (max 228 u0) 708`!
  have hUfin_sub : U_fin ⊆ (Finset.Ico (max 228 u0) 708).biUnion (fun bi => gridInterval T0 k_split bi) := by
    intro fin hfin
    rcases Finset.mem_filter.mp hfin with ⟨hfinU, hfc, _, hcl⟩
    have hfinI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hfinU).1
    have hfb_lt : fineBin T0 k_split fin < 708 := fineBin_lt_708 hT0_12 hB_hi hks_lo hfinI.2
    have hfb_ge : max 228 u0 ≤ fineBin T0 k_split fin := hcut_lo fin hfinU hfc hcl
    refine Finset.mem_biUnion.mpr ⟨fineBin T0 k_split fin, Finset.mem_Ico.mpr ⟨hfb_ge, hfb_lt⟩, ?_⟩
    exact (mem_gridInterval_iff (by omega)).mpr rfl
  -- Partition `∑ fin ∈ U_fin` by `bi`, and compare against `∑ bi, ∑ fin ∈ gridInterval bi`.
  have hUfin_eq :
      ∑ fin ∈ U_fin,
        (if fin ≤ s_tot then a_s fin * ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin) else 0) =
      ∑ bi ∈ Finset.Ico (max 228 u0) 708,
        ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          (if fin ≤ s_tot then a_s fin * ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin) else 0) := by
    rw [← Finset.sum_biUnion (fun b1 hb1 b2 hb2 hne =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj hb1 hb2 hne))]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext fin; simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hfin
      rcases Finset.mem_biUnion.mp (hUfin_sub hfin) with ⟨bi, hbi, hfg⟩
      exact ⟨bi, hbi, hfg, hfin⟩
    · rintro ⟨_, _, _, hfin⟩; exact hfin
  rw [hUfin_eq]
  -- Nonnegativity of `gridInterval` terms lets us drop `gridInterval bi \ U_fin`.
  have hgrid_nn : ∀ bi ∈ Finset.Ico (max 228 u0) 708, ∀ fin ∈ gridInterval T0 k_split bi,
      0 ≤ (if fin ≤ s_tot then
        a_hi bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) (bi + 1)
          (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin) else 0) := by
    intro bi hbi fin _
    have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
    split_ifs
    · refine mul_nonneg (ha_hi_nn bi hbi_lt) (Finset.sum_nonneg fun l hl => List.prod_nonneg fun y hy => ?_)
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hxG := Finset.mem_Ico.mp ((mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2 x hx)
      have hhf : 0 < hf T0 := by unfold hf; omega
      have hdiv : (x - A0 T0 k_split) / hf T0 < bi + 1 := (Nat.div_lt_iff_lt_mul hhf).mpr (by omega)
      unfold binPiecewise; rw [ite_eq_left ⟨hxG.1, hxG.2⟩]; exact ha_hi_nn _ (by omega)
    · exact le_refl 0
  have hgrid_ge_inter :
      ∑ bi ∈ Finset.Ico (max 228 u0) 708,
        ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          (if fin ≤ s_tot then
            a_hi bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) (bi + 1)
              (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin) else 0) ≤
      ∑ bi ∈ Finset.Ico (max 228 u0) 708,
        ∑ fin ∈ gridInterval T0 k_split bi,
          (if fin ≤ s_tot then
            a_hi bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) (bi + 1)
              (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin) else 0) :=
    Finset.sum_le_sum fun bi hbi =>
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
        (fun fin hfin _ => hgrid_nn bi hbi fin hfin)
  -- Compare on `gridInterval bi ∩ U_fin`: `a_s fin ≤ a_hi bi` and inner `ordConv_upper_of_gridPref`.
  have hdiff_inter :
      (1 / (T0 : ℝ)) ^ (r - 1) *
        ∑ bi ∈ Finset.Ico (max 228 u0) 708,
          ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
            (if fin ≤ s_tot then
              a_s fin * ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin) -
              a_hi bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) (bi + 1)
                (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin)
             else 0) ≤
      (10 ^ 14 : ℝ) / (T0 : ℝ) := by
    -- First replace `a_s fin` by `a_hi bi` (since `a_s fin ≤ a_hi bi` and `ordConv ≥ 0`).
    have hstep1 : ∀ bi ∈ Finset.Ico (max 228 u0) 708, ∀ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
        (if fin ≤ s_tot then
          a_s fin * ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin) -
          a_hi bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) (bi + 1)
            (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin)
         else 0) ≤
        if fin ≤ s_tot then
          a_hi bi * (ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin) -
            discreteConv (r - 1) (A0 T0 k_split) (hf T0) (bi + 1)
              (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin))
        else 0 := by
      intro bi hbi fin hfin
      rcases Finset.mem_inter.mp hfin with ⟨hfG, hfU⟩
      have hfinU := (Finset.mem_filter.mp hfU).1
      have hfinfc := (Finset.mem_filter.mp hfU).2.1
      have hfinA := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hfinU).1).1
      have hq_eq : qOf T0 k_split fin = bi := by
        have hfb := (mem_gridInterval_iff (by omega)).mp hfG
        unfold qOf; rw [ite_eq_right (by omega), hfb]
      have has_le : a_s fin ≤ a_hi bi := by rw [← hq_eq]; exact ha_s_hi fin hfinU
      have hord_nn : 0 ≤ ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin) := by
        unfold ordConv ordLists
        refine Finset.sum_nonneg fun l hl => List.prod_nonneg fun y hy => ?_
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact ha_s_nn x (Finset.mem_filter.mp ((mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2 x hx)).1
      split_ifs
      · nlinarith only [has_le, hord_nn]
      · exact le_refl 0
    have hpow_nn : (0 : ℝ) ≤ (1 / (T0 : ℝ)) ^ (r - 1) := pow_nonneg (div_nonneg zero_le_one hT0_pos.le) _
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun bi hbi =>
      Finset.sum_le_sum fun fin hfin => hstep1 bi hbi fin hfin) hpow_nn) ?_
    rcases hr with rfl | rfl | rfl
    · -- `r = 2`: `ordConv 1` difference is `≤ 35 * 35` ONLY when `s_tot - fin ∈ I_edge` (`|I_edge| ≤ 300`)!
      simp only [Nat.reduceSub, pow_one]
      have hpt : ∀ bi ∈ Finset.Ico (max 228 u0) 708, ∀ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          (if fin ≤ s_tot then
            a_hi bi * (ordConv (U'.filter (· < fin)) 1 a_s (s_tot - fin) -
              discreteConv 1 (A0 T0 k_split) (hf T0) (bi + 1)
                (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin))
           else 0) ≤
          if fin ≤ s_tot ∧ s_tot - fin ∈ I_edge T0 k_split then (35 : ℝ) * 35 else 0 := by
        intro bi hbi fin hfin
        have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
        have hfin_lt : fin < A0 T0 k_split + (bi + 1) * hf T0 :=
          (Finset.mem_Ico.mp (Finset.mem_inter.mp hfin).1).2
        by_cases hle : fin ≤ s_tot
        · rw [ite_eq_left hle]
          set x := s_tot - fin
          have hord1 : ∀ (S : Finset ℕ) (f : ℕ → ℝ), ordConv S 1 f x = if x ∈ S then f x else 0 := by
            intro S f; unfold ordConv ordLists
            by_cases hxS : x ∈ S
            · rw [ite_eq_left hxS]
              have heq : (listsOfLen S 1).filter (fun l => l.sum = x) = {[x]} := by
                ext l; simp only [Finset.mem_filter, Finset.mem_singleton]
                constructor
                · rintro ⟨hm, hs⟩
                  rcases List.length_eq_one_iff.mp (mem_listsOfLen.mp hm).1 with ⟨y, rfl⟩
                  simp at hs; subst hs; rfl
                · rintro rfl; exact ⟨mem_listsOfLen.mpr ⟨rfl, fun y hy => by simp at hy; subst hy; exact hxS⟩, by simp⟩
              rw [heq]; simp
            · rw [ite_eq_right hxS]
              have hemp : (listsOfLen S 1).filter (fun l => l.sum = x) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro l hl
                rcases List.length_eq_one_iff.mp (mem_listsOfLen.mp hl).1 with ⟨y, rfl⟩
                have hyS := (mem_listsOfLen.mp hl).2 y (by simp)
                simp only [List.sum_cons, List.sum_nil, add_zero]
                intro heq; subst heq; exact hxS hyS
              rw [hemp]; simp
          change a_hi bi * (ordConv (U'.filter (· < fin)) 1 a_s x -
            ordConv (gridPref T0 k_split (bi + 1)) 1 _ x) ≤ _
          rw [hord1, hord1]
          by_cases hxS : x ∈ U'.filter (· < fin)
          · rw [ite_eq_left hxS]
            rcases Finset.mem_filter.mp hxS with ⟨hxU, hxlt⟩
            have hxI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1
            have hxG : x ∈ gridPref T0 k_split (bi + 1) :=
              Finset.mem_Ico.mpr ⟨by omega, lt_trans hxlt hfin_lt⟩
            rw [ite_eq_left hxG]
            have hhf : 0 < hf T0 := by unfold hf; omega
            have hdiv : (x - A0 T0 k_split) / hf T0 < bi + 1 :=
              (Nat.div_lt_iff_lt_mul hhf).mpr (by have := (Finset.mem_Ico.mp hxG).2; omega)
            have hbp_nn : 0 ≤ binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi x := by
              unfold binPiecewise; rw [ite_eq_left (Finset.mem_Ico.mp hxG)]
              exact ha_hi_nn _ (by omega)
            by_cases hxE : x ∈ I_edge T0 k_split
            · rw [ite_eq_left ⟨hle, hxE⟩]
              have has35 : a_s x ≤ 35 := le_trans (ha_s_hi x hxU)
                (ha_hi_le _ (qOf_lt_708 hT0_12 hB_hi hks_lo hxI.2))
              have hsub_le : a_s x - binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi x ≤ 35 := by
                linarith only [has35, hbp_nn]
              have h1 := mul_le_mul_of_nonneg_left hsub_le (ha_hi_nn bi hbi_lt)
              have h2 : a_hi bi * 35 ≤ 35 * 35 := by linarith [ha_hi_le bi hbi_lt]
              linarith
            · have hq_eq := qOf_eq_fineBin_of_not_I_edge hT0_12 hA_lo hks_hi hxI.1 hxE
              have has_le : a_s x ≤ binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi x := by
                unfold binPiecewise; rw [ite_eq_left (Finset.mem_Ico.mp hxG)]
                have := ha_s_hi x hxU; rwa [hq_eq] at this
              have hle0 : a_hi bi * (a_s x - binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi x) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (ha_hi_nn bi hbi_lt) (by linarith)
              split_ifs <;> linarith
          · rw [ite_eq_right hxS]
            have hbp_nn : 0 ≤ if x ∈ gridPref T0 k_split (bi + 1) then
                binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi x else 0 := by
              split_ifs with hxG
              · have hhf : 0 < hf T0 := by unfold hf; omega
                have hdiv : (x - A0 T0 k_split) / hf T0 < bi + 1 :=
                  (Nat.div_lt_iff_lt_mul hhf).mpr (by rcases Finset.mem_Ico.mp hxG with ⟨hlo, hhi⟩; omega)
                unfold binPiecewise; rw [ite_eq_left (Finset.mem_Ico.mp hxG)]
                exact ha_hi_nn _ (by omega)
              · exact le_refl 0
            have hle0 : a_hi bi * (0 - if x ∈ gridPref T0 k_split (bi + 1) then
                binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi x else 0) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (ha_hi_nn bi hbi_lt) (by linarith)
            have hrhs_nn' : (0 : ℝ) ≤ if fin ≤ s_tot ∧ x ∈ I_edge T0 k_split then (35 : ℝ) * 35 else 0 := by
              split_ifs <;> norm_num
            linarith only [hle0, hrhs_nn']
        · rw [ite_eq_right hle, ite_eq_right (by tauto)]
      have hcard_hit : ((Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0)).filter
          (fun fin => fin ≤ s_tot ∧ s_tot - fin ∈ I_edge T0 k_split)).card ≤ 300 := by
        have hinj : Set.InjOn (fun fin => s_tot - fin)
            (↑((Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0)).filter
              (fun fin => fin ≤ s_tot ∧ s_tot - fin ∈ I_edge T0 k_split))) := by
          intro a ha b hb heq
          dsimp only at heq
          have ha1 := (Finset.mem_filter.mp ha).2.1
          have hb1 := (Finset.mem_filter.mp hb).2.1
          omega
        exact le_trans (Finset.card_le_card_of_injOn (fun fin => s_tot - fin)
          (fun fin hfin => (Finset.mem_filter.mp hfin).2.2) hinj) (I_edge_card_le hT0_12 hks_lo hks_hi)
      have hsum_le :
          ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
              (if fin ≤ s_tot then
                a_hi bi * (ordConv (U'.filter (· < fin)) 1 a_s (s_tot - fin) -
                  discreteConv 1 (A0 T0 k_split) (hf T0) (bi + 1)
                    (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin))
               else 0) ≤ 300 * ((35 : ℝ) * 35) := by
        calc _ ≤ ∑ bi ∈ Finset.Ico (max 228 u0) 708,
              ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
                (if fin ≤ s_tot ∧ s_tot - fin ∈ I_edge T0 k_split then (35 : ℝ) * 35 else 0) :=
              Finset.sum_le_sum fun bi hbi => Finset.sum_le_sum fun fin hfin => hpt bi hbi fin hfin
          _ ≤ ∑ bi ∈ Finset.Ico (max 228 u0) 708,
              ∑ fin ∈ gridInterval T0 k_split bi,
                (if fin ≤ s_tot ∧ s_tot - fin ∈ I_edge T0 k_split then (35 : ℝ) * 35 else 0) :=
              Finset.sum_le_sum fun bi _ => Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
                (fun _ _ _ => by split_ifs <;> norm_num)
          _ = ∑ fin ∈ Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0),
                (if fin ≤ s_tot ∧ s_tot - fin ∈ I_edge T0 k_split then (35 : ℝ) * 35 else 0) := by
              rw [← hbi_union, Finset.sum_biUnion hdisj]
          _ = (((Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0)).filter
                (fun fin => fin ≤ s_tot ∧ s_tot - fin ∈ I_edge T0 k_split)).card : ℝ) * ((35 : ℝ) * 35) := by
              rw [← Finset.sum_filter]; simp
          _ ≤ 300 * ((35 : ℝ) * 35) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_hit) (by norm_num)
      rw [one_div_mul_eq_div, div_le_div_iff_of_pos_right hT0_pos]
      linarith
    · -- `r = 3`: `ordConv_upper_of_gridPref` per `fin` (`≤ T0` terms, each `≤ 35 * 10^12 / T0^2`).
      simp only [Nat.reduceSub]
      have hterm : ∀ bi ∈ Finset.Ico (max 228 u0) 708, ∀ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          (1 / (T0 : ℝ)) ^ 2 *
            (if fin ≤ s_tot then
              a_hi bi * (ordConv (U'.filter (· < fin)) 2 a_s (s_tot - fin) -
                discreteConv 2 (A0 T0 k_split) (hf T0) (bi + 1)
                  (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin))
             else 0) ≤ (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) := by
        intro bi hbi fin hfin
        have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
        have hfin_le : fin ≤ A0 T0 k_split + (bi + 1) * hf T0 :=
          (Finset.mem_Ico.mp (Finset.mem_inter.mp hfin).1).2.le
        split_ifs
        · have hhi := ordConv_upper_of_gridPref (T := T) (A := A) (B := B) (u := bi + 1) (m := 2)
            (s := s_tot - fin) (cut := fin) hT0 hA_lo hB_hi hks_lo hks_hi
            (Or.inl rfl) (by omega) hfin_le ha_s_nn ha_s_hi ha_hi_nn ha_hi_le
          simp only [Nat.reduceSub, pow_one] at hhi
          have hsub : (1 / (T0 : ℝ)) * (ordConv (U'.filter (· < fin)) 2 a_s (s_tot - fin) -
              discreteConv 2 (A0 T0 k_split) (hf T0) (bi + 1)
                (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin)) ≤
              (10 ^ 12 : ℝ) / (T0 : ℝ) := by linarith only [hhi]
          have hrew : (1 / (T0 : ℝ)) ^ 2 *
              (a_hi bi * (ordConv (U'.filter (· < fin)) 2 a_s (s_tot - fin) -
                discreteConv 2 (A0 T0 k_split) (hf T0) (bi + 1)
                  (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin))) =
              (1 / (T0 : ℝ)) * (a_hi bi * ((1 / (T0 : ℝ)) *
                (ordConv (U'.filter (· < fin)) 2 a_s (s_tot - fin) -
                  discreteConv 2 (A0 T0 k_split) (hf T0) (bi + 1)
                    (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin)))) := by ring
          rw [hrew]
          have hmul : a_hi bi * ((1 / (T0 : ℝ)) *
              (ordConv (U'.filter (· < fin)) 2 a_s (s_tot - fin) -
                discreteConv 2 (A0 T0 k_split) (hf T0) (bi + 1)
                  (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin))) ≤
              35 * ((10 ^ 12 : ℝ) / (T0 : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hsub (ha_hi_nn bi hbi_lt)
            have h2 : a_hi bi * ((10 ^ 12 : ℝ) / (T0 : ℝ)) ≤ 35 * ((10 ^ 12 : ℝ) / (T0 : ℝ)) :=
              mul_le_mul_of_nonneg_right (ha_hi_le bi hbi_lt) (by positivity)
            linarith only [h1, h2]
          have h3 := mul_le_mul_of_nonneg_left hmul (div_nonneg zero_le_one hT0_pos.le)
          have hrhs : (1 / (T0 : ℝ)) * (35 * ((10 ^ 12 : ℝ) / (T0 : ℝ))) =
              (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) := by ring
          linarith only [h3, hrhs]
        · rw [mul_zero]; positivity
      rw [Finset.mul_sum]
      calc ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            (1 / (T0 : ℝ)) ^ 2 * ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin, _
          = ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin, (1 / (T0 : ℝ)) ^ 2 * _ :=
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
        _ ≤ ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            ∑ _fin ∈ gridInterval T0 k_split bi ∩ U_fin, (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) :=
            Finset.sum_le_sum fun bi hbi => Finset.sum_le_sum fun fin hfin => hterm bi hbi fin hfin
        _ ≤ ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            ∑ _fin ∈ gridInterval T0 k_split bi, (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
              (fun _ _ _ => by positivity)
        _ = ((Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0)).card : ℝ) *
            ((35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2)) := by
            rw [← Finset.sum_biUnion hdisj, hbi_union]; simp
        _ ≤ (T0 : ℝ) * ((35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : (Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0)).card ≤ T0 := by
              rw [Nat.card_Ico]; unfold hf; omega
            exact_mod_cast hc
        _ ≤ (10 ^ 14 : ℝ) / (T0 : ℝ) := by
            have hrew : (T0 : ℝ) * ((35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2)) =
                (35 * 10 ^ 12 : ℝ) / (T0 : ℝ) := by field_simp [hT0_pos.ne']
            rw [hrew, div_le_div_iff_of_pos_right hT0_pos]; norm_num
    · -- `r = 4`: `ordConv_upper_of_gridPref` with `m = 3`.
      simp only [Nat.reduceSub]
      have hterm : ∀ bi ∈ Finset.Ico (max 228 u0) 708, ∀ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          (1 / (T0 : ℝ)) ^ 3 *
            (if fin ≤ s_tot then
              a_hi bi * (ordConv (U'.filter (· < fin)) 3 a_s (s_tot - fin) -
                discreteConv 3 (A0 T0 k_split) (hf T0) (bi + 1)
                  (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin))
             else 0) ≤ (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) := by
        intro bi hbi fin hfin
        have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
        have hfin_le : fin ≤ A0 T0 k_split + (bi + 1) * hf T0 :=
          (Finset.mem_Ico.mp (Finset.mem_inter.mp hfin).1).2.le
        split_ifs
        · have hhi := ordConv_upper_of_gridPref (T := T) (A := A) (B := B) (u := bi + 1) (m := 3)
            (s := s_tot - fin) (cut := fin) hT0 hA_lo hB_hi hks_lo hks_hi
            (Or.inr (Or.inl rfl)) (by omega) hfin_le ha_s_nn ha_s_hi ha_hi_nn ha_hi_le
          simp only [Nat.reduceSub] at hhi
          have hsub : (1 / (T0 : ℝ)) ^ 2 * (ordConv (U'.filter (· < fin)) 3 a_s (s_tot - fin) -
              discreteConv 3 (A0 T0 k_split) (hf T0) (bi + 1)
                (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin)) ≤
              (10 ^ 12 : ℝ) / (T0 : ℝ) := by linarith only [hhi]
          have hrew : (1 / (T0 : ℝ)) ^ 3 *
              (a_hi bi * (ordConv (U'.filter (· < fin)) 3 a_s (s_tot - fin) -
                discreteConv 3 (A0 T0 k_split) (hf T0) (bi + 1)
                  (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin))) =
              (1 / (T0 : ℝ)) * (a_hi bi * ((1 / (T0 : ℝ)) ^ 2 *
                (ordConv (U'.filter (· < fin)) 3 a_s (s_tot - fin) -
                  discreteConv 3 (A0 T0 k_split) (hf T0) (bi + 1)
                    (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin)))) := by ring
          rw [hrew]
          have hmul : a_hi bi * ((1 / (T0 : ℝ)) ^ 2 *
              (ordConv (U'.filter (· < fin)) 3 a_s (s_tot - fin) -
                discreteConv 3 (A0 T0 k_split) (hf T0) (bi + 1)
                  (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin))) ≤
              35 * ((10 ^ 12 : ℝ) / (T0 : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hsub (ha_hi_nn bi hbi_lt)
            have h2 : a_hi bi * ((10 ^ 12 : ℝ) / (T0 : ℝ)) ≤ 35 * ((10 ^ 12 : ℝ) / (T0 : ℝ)) :=
              mul_le_mul_of_nonneg_right (ha_hi_le bi hbi_lt) (by positivity)
            linarith only [h1, h2]
          have h3 := mul_le_mul_of_nonneg_left hmul (div_nonneg zero_le_one hT0_pos.le)
          have hrhs : (1 / (T0 : ℝ)) * (35 * ((10 ^ 12 : ℝ) / (T0 : ℝ))) =
              (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) := by ring
          linarith only [h3, hrhs]
        · rw [mul_zero]; positivity
      rw [Finset.mul_sum]
      calc ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            (1 / (T0 : ℝ)) ^ 3 * ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin, _
          = ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin, (1 / (T0 : ℝ)) ^ 3 * _ :=
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
        _ ≤ ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            ∑ _fin ∈ gridInterval T0 k_split bi ∩ U_fin, (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) :=
            Finset.sum_le_sum fun bi hbi => Finset.sum_le_sum fun fin hfin => hterm bi hbi fin hfin
        _ ≤ ∑ bi ∈ Finset.Ico (max 228 u0) 708,
            ∑ _fin ∈ gridInterval T0 k_split bi, (35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
              (fun _ _ _ => by positivity)
        _ = ((Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0)).card : ℝ) *
            ((35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2)) := by
            rw [← Finset.sum_biUnion hdisj, hbi_union]; simp
        _ ≤ (T0 : ℝ) * ((35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : (Finset.Ico (A0 T0 k_split + max 228 u0 * hf T0) (A0 T0 k_split + 708 * hf T0)).card ≤ T0 := by
              rw [Nat.card_Ico]; unfold hf; omega
            exact_mod_cast hc
        _ ≤ (10 ^ 14 : ℝ) / (T0 : ℝ) := by
            have hrew : (T0 : ℝ) * ((35 : ℝ) * (10 ^ 12 : ℝ) / ((T0 : ℝ) ^ 2)) =
                (35 * 10 ^ 12 : ℝ) / (T0 : ℝ) := by field_simp [hT0_pos.ne']
            rw [hrew, div_le_div_iff_of_pos_right hT0_pos]; norm_num
  have hpow_nn : (0 : ℝ) ≤ (1 / (T0 : ℝ)) ^ (r - 1) := pow_nonneg (div_nonneg zero_le_one hT0_pos.le) _
  have hsum_sub :
      (∑ bi ∈ Finset.Ico (max 228 u0) 708,
        ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          (if fin ≤ s_tot then a_s fin * ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin) else 0)) -
      (∑ bi ∈ Finset.Ico (max 228 u0) 708,
        ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          (if fin ≤ s_tot then
            a_hi bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) (bi + 1)
              (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin) else 0)) =
      ∑ bi ∈ Finset.Ico (max 228 u0) 708,
        ∑ fin ∈ gridInterval T0 k_split bi ∩ U_fin,
          (if fin ≤ s_tot then
            a_s fin * ordConv (U'.filter (· < fin)) (r - 1) a_s (s_tot - fin) -
            a_hi bi * discreteConv (r - 1) (A0 T0 k_split) (hf T0) (bi + 1)
              (binPiecewise (A0 T0 k_split) (hf T0) (bi + 1) a_hi) (s_tot - fin)
           else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  have hgrid_mul := mul_le_mul_of_nonneg_left hgrid_ge_inter hpow_nn
  rw [← hsum_sub, mul_sub] at hdiff_inter
  linarith only [hdiff_inter, hgrid_mul]

/-! ### Part 3: Coefficient Sum Bounds & Master `S3`/`H34`/`finMarginal` Enclosures -/

lemma polyP_nonneg {a : ℕ → ℝ} {r u : ℕ} (ha : ∀ q < u, 0 ≤ a q) (t : ℕ) :
    0 ≤ polyP a r u t := by
  unfold polyP
  refine Finset.sum_nonneg fun l hl => List.prod_nonneg fun y hy => ?_
  rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
  exact ha q (Finset.mem_range.mp ((mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2 q hq))

lemma polyP_sum_le {a : ℕ → ℝ} {r u : ℕ} (hu : u ≤ 708)
    (ha_nn : ∀ q < 708, 0 ≤ a q) (ha_le : ∀ q < 708, a q ≤ 35) :
    ∑ t ∈ Finset.range (r * 708 + 1), polyP a r u t ≤ (25000 : ℝ) ^ r := by
  have hsub : ∀ l ∈ listsOfLen (Finset.range u) r, l.sum ∈ Finset.range (r * 708 + 1) := by
    intro l hl
    rcases mem_listsOfLen.mp hl with ⟨hlen, hel⟩
    rw [Finset.mem_range]
    have hle : ∀ xs : List ℕ, (∀ q ∈ xs, q < 708) → xs.sum ≤ xs.length * 708 := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons y ys ih =>
        intro hxs; simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        have := hxs y (by simp); have := ih (fun q hq => hxs q (by simp [hq])); omega
    have := hle l (fun q hq => lt_of_lt_of_le (Finset.mem_range.mp (hel q hq)) hu)
    omega
  have heq : ∑ t ∈ Finset.range (r * 708 + 1), polyP a r u t =
      ∑ l ∈ listsOfLen (Finset.range u) r, (l.map a).prod := by
    unfold polyP
    exact Finset.sum_fiberwise_of_maps_to hsub (fun l => (l.map a).prod)
  rw [heq]
  have hterm : ∀ l ∈ listsOfLen (Finset.range u) r, (l.map a).prod ≤ (35 : ℝ) ^ r := by
    intro l hl
    rcases mem_listsOfLen.mp hl with ⟨hlen, hel⟩
    have haux : ∀ xs : List ℕ, (∀ q ∈ xs, q < 708) → (xs.map a).prod ≤ (35 : ℝ) ^ xs.length := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons y ys ih =>
        intro hxs; simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        have hy := hxs y (by simp); have hys : ∀ q ∈ ys, q < 708 := fun q hq => hxs q (by simp [hq])
        exact mul_le_mul (ha_le y hy) (ih hys) (List.prod_nonneg fun z hz => by
          rcases List.mem_map.mp hz with ⟨q, hq, rfl⟩; exact ha_nn q (hys q hq)) (by norm_num)
    rw [← hlen]; exact haux l (fun q hq => lt_of_lt_of_le (Finset.mem_range.mp (hel q hq)) hu)
  have hcard_all : ∀ k : ℕ, (listsOfLen (Finset.range u) k).card = u ^ k := by
    intro k
    induction k with
    | zero => simp [listsOfLen]
    | succ r' ih =>
      have hbi : listsOfLen (Finset.range u) (r' + 1) =
          (Finset.range u).biUnion (fun x => (listsOfLen (Finset.range u) r').image (x :: ·)) := rfl
      rw [hbi, Finset.card_biUnion]
      · have h1 : ∀ x ∈ Finset.range u,
            ((listsOfLen (Finset.range u) r').image (x :: ·)).card = (listsOfLen (Finset.range u) r').card :=
          fun x _ => Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, ih, pow_succ']
      · intro x _ y _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro l hl1 hl2
        rcases Finset.mem_image.mp hl1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hl2 with ⟨_, _, h2⟩
        exact hne (List.cons.inj h2).1.symm
  have hcard : (listsOfLen (Finset.range u) r).card = u ^ r := hcard_all r
  calc ∑ l ∈ listsOfLen (Finset.range u) r, (l.map a).prod
      ≤ ∑ _l ∈ listsOfLen (Finset.range u) r, (35 : ℝ) ^ r := Finset.sum_le_sum hterm
    _ = ((u : ℝ) * 35) ^ r := by rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow, mul_pow]
    _ ≤ (25000 : ℝ) ^ r := by
        refine pow_le_pow_left₀ (by positivity) ?_ r
        have : (u : ℝ) ≤ 708 := by exact_mod_cast hu
        linarith

lemma polyQ_lo_nonneg {a : ℕ → ℝ} {r u0 : ℕ} (ha : ∀ q < 708, 0 ≤ a q) (t : ℕ) :
    0 ≤ polyQ_lo a r u0 t := by
  unfold polyQ_lo
  refine Finset.sum_nonneg fun bi hbi => ?_
  have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
  split_ifs
  · exact mul_nonneg (ha bi hbi_lt) (polyP_nonneg (fun q hq => ha q (by omega)) _)
  · exact le_refl 0

lemma polyQ_hi_nonneg {a : ℕ → ℝ} {r u0 : ℕ} (ha : ∀ q < 708, 0 ≤ a q) (t : ℕ) :
    0 ≤ polyQ_hi a r u0 t := by
  unfold polyQ_hi
  refine Finset.sum_nonneg fun bi hbi => ?_
  have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
  split_ifs
  · exact mul_nonneg (ha bi hbi_lt) (polyP_nonneg (fun q hq => ha q (by omega)) _)
  · exact le_refl 0

lemma polyQ_lo_sum_le {a : ℕ → ℝ} {r u0 : ℕ} (hr : 1 ≤ r)
    (ha_nn : ∀ q < 708, 0 ≤ a q) (ha_le : ∀ q < 708, a q ≤ 35) :
    ∑ t ∈ Finset.range (r * 708 + 1), polyQ_lo a r u0 t ≤ (25000 : ℝ) ^ r := by
  unfold polyQ_lo
  rw [Finset.sum_comm]
  have hbi_le : ∀ bi ∈ Finset.Ico (max 228 u0) 708,
      ∑ t ∈ Finset.range (r * 708 + 1), (if bi ≤ t then a bi * polyP a (r - 1) bi (t - bi) else 0) ≤
      35 * (25000 : ℝ) ^ (r - 1) := by
    intro bi hbi
    have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
    have hle_sum :
        ∑ t ∈ Finset.range (r * 708 + 1), (if bi ≤ t then a bi * polyP a (r - 1) bi (t - bi) else 0) ≤
        a bi * ∑ s ∈ Finset.range ((r - 1) * 708 + 1), polyP a (r - 1) bi s := by
      have h1 :
          ∑ t ∈ Finset.range (r * 708 + 1), (if bi ≤ t then a bi * polyP a (r - 1) bi (t - bi) else 0) =
          ∑ t ∈ Finset.Ico bi (r * 708 + 1), a bi * polyP a (r - 1) bi (t - bi) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_Ico_eq_sum_range, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (ha_nn bi hbi_lt)
      have hsub_rng : Finset.range (r * 708 + 1 - bi) ⊆ Finset.range (r * 708 + 1) :=
        Finset.range_mono (by omega)
      -- Any `s ≥ (r - 1) * 708 + 1` has `polyP a (r - 1) bi s = 0`!
      have hzero : ∀ s, (r - 1) * 708 + 1 ≤ s → polyP a (r - 1) bi s = 0 := by
        intro s hs; unfold polyP
        refine Finset.sum_eq_zero fun l hl => ?_
        rcases mem_listsOfLen.mp (Finset.mem_filter.mp hl).1 with ⟨hlen, hel⟩
        have hsum := (Finset.mem_filter.mp hl).2
        have hle : ∀ xs : List ℕ, (∀ q ∈ xs, q < 708) → xs.sum ≤ xs.length * 708 := by
          intro xs; induction xs with
          | nil => intro _; simp
          | cons y ys ih =>
            intro hxs; simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
            have := hxs y (by simp); have := ih (fun q hq => hxs q (by simp [hq])); omega
        have := hle l (fun q hq => lt_of_lt_of_le (Finset.mem_range.mp (hel q hq)) (by omega))
        omega
      have hrew : ∑ k ∈ Finset.range (r * 708 + 1 - bi), polyP a (r - 1) bi (bi + k - bi) =
          ∑ k ∈ Finset.range (r * 708 + 1 - bi), polyP a (r - 1) bi k :=
        Finset.sum_congr rfl fun k _ => by congr 1; omega
      rw [hrew]
      by_cases hlen : r * 708 + 1 - bi ≤ (r - 1) * 708 + 1
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlen)
          (fun s _ _ => polyP_nonneg (fun q hq => ha_nn q (by omega)) s)
      · rw [Finset.sum_subset (Finset.range_mono (by omega : (r - 1) * 708 + 1 ≤ r * 708 + 1 - bi))]
        intro s _ hs; rw [Finset.mem_range, not_lt] at hs; exact hzero s hs
    exact le_trans hle_sum (mul_le_mul (ha_le bi hbi_lt) (polyP_sum_le (by omega) ha_nn ha_le)
      (Finset.sum_nonneg fun s _ => polyP_nonneg (fun q hq => ha_nn q (by omega)) s) (by norm_num))
  calc ∑ bi ∈ Finset.Ico (max 228 u0) 708, _
      ≤ ∑ _bi ∈ Finset.Ico (max 228 u0) 708, (35 * (25000 : ℝ) ^ (r - 1)) := Finset.sum_le_sum hbi_le
    _ = ((Finset.Ico (max 228 u0) 708).card : ℝ) * (35 * (25000 : ℝ) ^ (r - 1)) := by simp
    _ ≤ 708 * (35 * (25000 : ℝ) ^ (r - 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hc : (Finset.Ico (max 228 u0) 708).card ≤ 708 := by rw [Nat.card_Ico]; omega
        exact_mod_cast hc
    _ ≤ (25000 : ℝ) ^ r := by
        have hpow : (25000 : ℝ) ^ r = 25000 * (25000 : ℝ) ^ (r - 1) := by
          cases r with | zero => omega | succ r' => simp [pow_succ']
        rw [hpow]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 25000) (r - 1)]

lemma polyQ_hi_sum_le {a : ℕ → ℝ} {r u0 : ℕ} (hr : 1 ≤ r)
    (ha_nn : ∀ q < 708, 0 ≤ a q) (ha_le : ∀ q < 708, a q ≤ 35) :
    ∑ t ∈ Finset.range (r * 708 + 1), polyQ_hi a r u0 t ≤ (25000 : ℝ) ^ r := by
  unfold polyQ_hi
  rw [Finset.sum_comm]
  have hbi_le : ∀ bi ∈ Finset.Ico (max 228 u0) 708,
      ∑ t ∈ Finset.range (r * 708 + 1), (if bi ≤ t then a bi * polyP a (r - 1) (bi + 1) (t - bi) else 0) ≤
      35 * (25000 : ℝ) ^ (r - 1) := by
    intro bi hbi
    have hbi_lt : bi < 708 := (Finset.mem_Ico.mp hbi).2
    have hle_sum :
        ∑ t ∈ Finset.range (r * 708 + 1), (if bi ≤ t then a bi * polyP a (r - 1) (bi + 1) (t - bi) else 0) ≤
        a bi * ∑ s ∈ Finset.range ((r - 1) * 708 + 1), polyP a (r - 1) (bi + 1) s := by
      have h1 :
          ∑ t ∈ Finset.range (r * 708 + 1), (if bi ≤ t then a bi * polyP a (r - 1) (bi + 1) (t - bi) else 0) =
          ∑ t ∈ Finset.Ico bi (r * 708 + 1), a bi * polyP a (r - 1) (bi + 1) (t - bi) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_Ico_eq_sum_range, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (ha_nn bi hbi_lt)
      have hzero : ∀ s, (r - 1) * 708 + 1 ≤ s → polyP a (r - 1) (bi + 1) s = 0 := by
        intro s hs; unfold polyP
        refine Finset.sum_eq_zero fun l hl => ?_
        rcases mem_listsOfLen.mp (Finset.mem_filter.mp hl).1 with ⟨hlen, hel⟩
        have hsum := (Finset.mem_filter.mp hl).2
        have hle : ∀ xs : List ℕ, (∀ q ∈ xs, q < 708) → xs.sum ≤ xs.length * 708 := by
          intro xs; induction xs with
          | nil => intro _; simp
          | cons y ys ih =>
            intro hxs; simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
            have := hxs y (by simp); have := ih (fun q hq => hxs q (by simp [hq])); omega
        have := hle l (fun q hq => lt_of_lt_of_le (Finset.mem_range.mp (hel q hq)) (by omega))
        omega
      have hrew : ∑ k ∈ Finset.range (r * 708 + 1 - bi), polyP a (r - 1) (bi + 1) (bi + k - bi) =
          ∑ k ∈ Finset.range (r * 708 + 1 - bi), polyP a (r - 1) (bi + 1) k :=
        Finset.sum_congr rfl fun k _ => by congr 1; omega
      rw [hrew]
      by_cases hlen : r * 708 + 1 - bi ≤ (r - 1) * 708 + 1
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlen)
          (fun s _ _ => polyP_nonneg (fun q hq => ha_nn q (by omega)) s)
      · rw [Finset.sum_subset (Finset.range_mono (by omega : (r - 1) * 708 + 1 ≤ r * 708 + 1 - bi))]
        intro s _ hs; rw [Finset.mem_range, not_lt] at hs; exact hzero s hs
    exact le_trans hle_sum (mul_le_mul (ha_le bi hbi_lt) (polyP_sum_le (by omega) ha_nn ha_le)
      (Finset.sum_nonneg fun s _ => polyP_nonneg (fun q hq => ha_nn q (by omega)) s) (by norm_num))
  calc ∑ bi ∈ Finset.Ico (max 228 u0) 708, _
      ≤ ∑ _bi ∈ Finset.Ico (max 228 u0) 708, (35 * (25000 : ℝ) ^ (r - 1)) := Finset.sum_le_sum hbi_le
    _ = ((Finset.Ico (max 228 u0) 708).card : ℝ) * (35 * (25000 : ℝ) ^ (r - 1)) := by simp
    _ ≤ 708 * (35 * (25000 : ℝ) ^ (r - 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hc : (Finset.Ico (max 228 u0) 708).card ≤ 708 := by rw [Nat.card_Ico]; omega
        exact_mod_cast hc
    _ ≤ (25000 : ℝ) ^ r := by
        have hpow : (25000 : ℝ) ^ r = 25000 * (25000 : ℝ) ^ (r - 1) := by
          cases r with | zero => omega | succ r' => simp [pow_succ']
        rw [hpow]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 25000) (r - 1)]

/-- Combined argument-shift lemma for `sum_poly_boxConv_approx_bspline` when `s_target ≤ 2 * T0`
and `|1200 * s_target / T0 - y| ≤ 10^6 / T0`. -/
lemma boxConv_shift_le_of_y_close {T0 k_split r s_target : ℕ} {y : ℝ}
    (hT0 : 10 ^ 20 ≤ T0) (hr : r = 2 ∨ r = 3 ∨ r = 4)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hs_le : s_target ≤ 2 * T0)
    (hy_close : |(1200 * (s_target : ℝ)) / (T0 : ℝ) - y| ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ)) :
    |((s_target : ℝ) - (r : ℝ) * (A0 T0 k_split : ℝ)) / (hf T0 : ℝ) - (y - 72 * (r : ℝ))| ≤
      (3 * 10 ^ 7 : ℝ) / (T0 : ℝ) := by
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhf_pos : (0 : ℝ) < (hf T0 : ℝ) := Nat.cast_pos.mpr (by unfold hf; omega)
  have h348 : (A0 T0 k_split : ℝ) + 348 * (hf T0 : ℝ) = (k_split : ℝ) := by
    exact_mod_cast A0_add_348_hf hT0_12 hks_lo
  have hhf_lo : (T0 : ℝ) ≤ 1200 * (hf T0 : ℝ) := by
    unfold hf; exact_mod_cast (by omega : T0 ≤ 1200 * (T0 / 1200 + 2))
  have hhf_hi : 1200 * (hf T0 : ℝ) ≤ (T0 : ℝ) + 2400 := by
    unfold hf; exact_mod_cast (by omega : 1200 * (T0 / 1200 + 2) ≤ T0 + 2400)
  have hks_loR : 35 * (T0 : ℝ) - 300 ≤ 100 * (k_split : ℝ) := by
    have hnat : 35 * T0 ≤ 100 * k_split + 300 := by omega
    have hR : 35 * (T0 : ℝ) ≤ 100 * (k_split : ℝ) + 300 := by exact_mod_cast hnat
    linarith
  have hks_hiR : 100 * (k_split : ℝ) ≤ 35 * (T0 : ℝ) + 300 := by
    exact_mod_cast (by omega : 100 * k_split ≤ 35 * T0 + 300)
  have hA0_abs : |1200 * (A0 T0 k_split : ℝ) - 72 * (T0 : ℝ)| ≤ 10 ^ 6 := by
    rw [abs_le]
    have h1200 : 1200 * (A0 T0 k_split : ℝ) = 1200 * (k_split : ℝ) - 348 * (1200 * (hf T0 : ℝ)) := by
      linarith only [h348]
    constructor <;> linarith only [h1200, hks_loR, hks_hiR, hhf_lo, hhf_hi]
  have hr_le : (r : ℝ) ≤ 4 := by rcases hr with rfl | rfl | rfl <;> norm_num
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  -- Split `((s - r*A0)/hf - (y - 72*r)) = ((s - r*A0)/hf - 1200*(s - r*A0)/T0) + (1200*s/T0 - y) - r*(1200*A0 - 72*T0)/T0`.
  have hsplit : ((s_target : ℝ) - (r : ℝ) * (A0 T0 k_split : ℝ)) / (hf T0 : ℝ) - (y - 72 * (r : ℝ)) =
      (((s_target : ℝ) - (r : ℝ) * (A0 T0 k_split : ℝ)) * ((T0 : ℝ) - 1200 * (hf T0 : ℝ)) /
        ((hf T0 : ℝ) * (T0 : ℝ))) +
      ((1200 * (s_target : ℝ)) / (T0 : ℝ) - y) -
      (r : ℝ) * ((1200 * (A0 T0 k_split : ℝ) - 72 * (T0 : ℝ)) / (T0 : ℝ)) := by
    field_simp [hhf_pos.ne', hT0_pos.ne']
    ring
  rw [hsplit]
  have hnum_abs : |(s_target : ℝ) - (r : ℝ) * (A0 T0 k_split : ℝ)| ≤ 3 * (T0 : ℝ) := by
    have hA0_le : (A0 T0 k_split : ℝ) ≤ (T0 : ℝ) / 10 := by
      have : 1200 * (A0 T0 k_split : ℝ) - 72 * (T0 : ℝ) ≤ 10 ^ 6 := (abs_le.mp hA0_abs).2
      have hT0r : (10 ^ 20 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
      linarith
    have hA0_nn : (0 : ℝ) ≤ (A0 T0 k_split : ℝ) := Nat.cast_nonneg _
    have hs_leR : (s_target : ℝ) ≤ 2 * (T0 : ℝ) := by exact_mod_cast hs_le
    rw [abs_le]; constructor <;> nlinarith only [hA0_le, hA0_nn, hs_leR, hr_le, hr_nn, hT0_pos]
  have h1_abs : |((s_target : ℝ) - (r : ℝ) * (A0 T0 k_split : ℝ)) * ((T0 : ℝ) - 1200 * (hf T0 : ℝ)) /
      ((hf T0 : ℝ) * (T0 : ℝ))| ≤ (10 ^ 7 : ℝ) / (T0 : ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hhf_pos hT0_pos)]
    have hdiff_abs : |(T0 : ℝ) - 1200 * (hf T0 : ℝ)| ≤ 2400 := by
      rw [abs_le]; constructor <;> linarith only [hhf_lo, hhf_hi]
    have hnum : |(s_target : ℝ) - (r : ℝ) * (A0 T0 k_split : ℝ)| * |(T0 : ℝ) - 1200 * (hf T0 : ℝ)| ≤
        (3 * (T0 : ℝ)) * 2400 := mul_le_mul hnum_abs hdiff_abs (abs_nonneg _) (by positivity)
    rw [div_le_div_iff₀ (mul_pos hhf_pos hT0_pos) hT0_pos]
    have hden : (T0 : ℝ) * (T0 : ℝ) ≤ 1200 * ((hf T0 : ℝ) * (T0 : ℝ)) := by nlinarith only [hhf_lo, hT0_pos]
    nlinarith only [hnum, hden, hT0_pos]
  have h3_abs : |(r : ℝ) * ((1200 * (A0 T0 k_split : ℝ) - 72 * (T0 : ℝ)) / (T0 : ℝ))| ≤
      (4 * 10 ^ 6 : ℝ) / (T0 : ℝ) := by
    rw [abs_mul, abs_of_nonneg hr_nn, abs_div, abs_of_pos hT0_pos]
    have h1 : |1200 * (A0 T0 k_split : ℝ) - 72 * (T0 : ℝ)| / (T0 : ℝ) ≤ (10 ^ 6 : ℝ) / (T0 : ℝ) :=
      div_le_div_of_nonneg_right hA0_abs hT0_pos.le
    calc (r : ℝ) * (|1200 * (A0 T0 k_split : ℝ) - 72 * (T0 : ℝ)| / (T0 : ℝ))
        ≤ 4 * ((10 ^ 6 : ℝ) / (T0 : ℝ)) :=
          mul_le_mul hr_le h1 (div_nonneg (abs_nonneg _) hT0_pos.le) (by norm_num)
      _ = (4 * 10 ^ 6 : ℝ) / (T0 : ℝ) := by ring
  have htri1 := abs_sub
    ((((s_target : ℝ) - (r : ℝ) * (A0 T0 k_split : ℝ)) * ((T0 : ℝ) - 1200 * (hf T0 : ℝ)) /
        ((hf T0 : ℝ) * (T0 : ℝ))) + ((1200 * (s_target : ℝ)) / (T0 : ℝ) - y))
    ((r : ℝ) * ((1200 * (A0 T0 k_split : ℝ) - 72 * (T0 : ℝ)) / (T0 : ℝ)))
  have htri2 := abs_add_le
    (((s_target : ℝ) - (r : ℝ) * (A0 T0 k_split : ℝ)) * ((T0 : ℝ) - 1200 * (hf T0 : ℝ)) /
        ((hf T0 : ℝ) * (T0 : ℝ)))
    ((1200 * (s_target : ℝ)) / (T0 : ℝ) - y)
  have h15 : (10 ^ 7 : ℝ) / (T0 : ℝ) + (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) + (4 * 10 ^ 6 : ℝ) / (T0 : ℝ) ≤
      (3 * 10 ^ 7 : ℝ) / (T0 : ℝ) := by
    have : (10 ^ 7 : ℝ) / (T0 : ℝ) + (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) + (4 * 10 ^ 6 : ℝ) / (T0 : ℝ) =
        (16 * 10 ^ 6 : ℝ) / (T0 : ℝ) := by ring
    rw [this, div_le_div_iff_of_pos_right hT0_pos]; norm_num
  linarith only [htri1, htri2, h1_abs, hy_close, h3_abs, h15]

/-- Clean real B-spline formula for `S3` given lower/upper polynomial tables `C2, C3, C4`. -/
noncomputable def S3_bspline (C2 C3 C4 : ℕ → ℝ) (y : ℝ) : ℝ :=
  (1 / (2 * 1200 : ℝ)) * (∑ t ∈ Finset.range 1000, C2 t * cardinalBSpline 2 (y - 144 - (t : ℝ))) +
  (1 / (6 * 1200 ^ 2 : ℝ)) * (∑ t ∈ Finset.range 1000, C3 t * cardinalBSpline 3 (y - 216 - (t : ℝ))) +
  (1 / (24 * 1200 ^ 3 : ℝ)) * (∑ t ∈ Finset.range 1000, C4 t * cardinalBSpline 4 (y - 288 - (t : ℝ)))

/-- Clean real B-spline formula for `H34` given polynomial tables `G2, G3`. -/
noncomputable def H34_bspline (G2 G3 : ℕ → ℝ) (y : ℝ) : ℝ :=
  (1 / (6 * 1200 : ℝ)) * (∑ t ∈ Finset.range 1000, G2 t * cardinalBSpline 2 (y - 144 - (t : ℝ))) +
  (1 / (24 * 1200 ^ 2 : ℝ)) * (∑ t ∈ Finset.range 1000, G3 t * cardinalBSpline 3 (y - 216 - (t : ℝ)))

/-- Combined polynomial coefficients `C_lo` and `C_hi` for `S3`. -/
noncomputable def polyC_lo (a : ℕ → ℝ) (m q t : ℕ) : ℝ :=
  (if 228 ≤ q then polyP a m q t else 0) + (m : ℝ) * polyQ_lo a m (q + 1) t

noncomputable def polyC_hi (a : ℕ → ℝ) (m q t : ℕ) : ℝ :=
  (if 228 ≤ q then polyP a m (q + 1) t else 0) + (m : ℝ) * polyQ_hi a m q t

/-- Combined polynomial coefficients `G_lo` and `G_hi` for `H34` (`i ≤ j`). -/
noncomputable def polyG2_lo (a : ℕ → ℝ) (i j t : ℕ) : ℝ :=
  (if 38 ≤ j ∧ i < j then 3 * polyP a 2 (6 * j) t else 0) + 6 * polyQ_lo a 2 (6 * (j + 1)) t

noncomputable def polyG3_lo (a : ℕ → ℝ) (i j t : ℕ) : ℝ :=
  (if 38 ≤ j ∧ i < j then 4 * polyP a 3 (6 * j) t else 0) + 12 * polyQ_lo a 3 (6 * (j + 1)) t

noncomputable def polyG2_hi (a : ℕ → ℝ) (i j t : ℕ) : ℝ :=
  (if 38 ≤ i ∧ j = i then 3 * polyP a 2 (6 * (i + 1)) t + 3 * polyP a 2 (6 * (j + 1)) t
   else if 38 ≤ j then 3 * polyP a 2 (6 * (j + 1)) t else 0) + 6 * polyQ_hi a 2 (6 * j) t

noncomputable def polyG3_hi (a : ℕ → ℝ) (i j t : ℕ) : ℝ :=
  (if 38 ≤ i ∧ j = i then 4 * polyP a 3 (6 * (i + 1)) t + 4 * polyP a 3 (6 * (j + 1)) t
   else if 38 ≤ j then 4 * polyP a 3 (6 * (j + 1)) t else 0) + 12 * polyQ_hi a 3 (6 * j) t

/-- Helper: error bound of `sum_poly_boxConv_approx_bspline` at `T0 ≥ 10 ^ 24`, `B_sum ≤ 25000 ^ r`,
`δ = 3 * 10 ^ 7 / T0` is `≤ 10 ^ (-6)` for `r ∈ {2, 3, 4}`. -/
private lemma approx_bspline_err_le {T0 r : ℕ} {C_fac : ℝ}
    (hT0 : 10 ^ 24 ≤ T0) (hr : r = 2 ∨ r = 3 ∨ r = 4) (_hC0 : 0 ≤ C_fac) (hC : C_fac ≤ 10) :
    C_fac * ((25000 : ℝ) ^ r * ((2 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ (r - 2) +
      (1 / (600 : ℝ)) ^ (r - 1) * ((3 * 10 ^ 7 : ℝ) / (T0 : ℝ)) +
      (20 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ (r - 2))) ≤ 10 ^ (-6 : ℤ) := by
  have hT0r : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := by linarith
  have hinner : (25000 : ℝ) ^ r * ((2 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ (r - 2) +
      (1 / (600 : ℝ)) ^ (r - 1) * ((3 * 10 ^ 7 : ℝ) / (T0 : ℝ)) +
      (20 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ (r - 2)) ≤ 10 ^ (-7 : ℤ) := by
    rcases hr with rfl | rfl | rfl
    · have hrew : (25000 : ℝ) ^ 2 * ((2 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ 0 +
          (1 / (600 : ℝ)) ^ 1 * ((3 * 10 ^ 7 : ℝ) / (T0 : ℝ)) +
          (20 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ 0) =
          ((25000 : ℝ) ^ 2 * (22 + 3 * 10 ^ 7 / 600)) / (T0 : ℝ) := by ring
      rw [show 2 - 2 = 0 by decide, show 2 - 1 = 1 by decide, hrew, div_le_iff₀ hT0_pos]
      norm_num; linarith
    · have hrew : (25000 : ℝ) ^ 3 * ((2 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ 1 +
          (1 / (600 : ℝ)) ^ 2 * ((3 * 10 ^ 7 : ℝ) / (T0 : ℝ)) +
          (20 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ 1) =
          ((25000 : ℝ) ^ 3 * (22 / 600 + 3 * 10 ^ 7 / 600 ^ 2)) / (T0 : ℝ) := by ring
      rw [show 3 - 2 = 1 by decide, show 3 - 1 = 2 by decide, hrew, div_le_iff₀ hT0_pos]
      norm_num; linarith
    · have hrew : (25000 : ℝ) ^ 4 * ((2 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ 2 +
          (1 / (600 : ℝ)) ^ 3 * ((3 * 10 ^ 7 : ℝ) / (T0 : ℝ)) +
          (20 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ 2) =
          ((25000 : ℝ) ^ 4 * (22 / 600 ^ 2 + 3 * 10 ^ 7 / 600 ^ 3)) / (T0 : ℝ) := by ring
      rw [show 4 - 2 = 2 by decide, show 4 - 1 = 3 by decide, hrew, div_le_iff₀ hT0_pos]
      norm_num; linarith
  have h1 : C_fac * ((25000 : ℝ) ^ r * _) ≤ 10 * (10 ^ (-7 : ℤ) : ℝ) :=
    mul_le_mul hC hinner (by positivity) (by norm_num)
  norm_num at h1 ⊢; linarith

private lemma S3_actual_lower {T0 T A B k_split k : ℕ}
    {a_s a_lo : ℕ → ℝ} {y : ℝ}
    (hT0 : 10 ^ 24 ≤ T0) (hT_lo75 : 75 * T0 / 100 ≤ T)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_le2 : T - k ≤ 2 * T0) (hk_lt_T : k < T)
    (ha_lo_nn : ∀ q < 708, 0 ≤ a_lo q) (ha_lo_le : ∀ q < 708, a_lo q ≤ 35)
    (ha_s_lo : ∀ x ∈ U_good T0 T A B k_split, a_lo (qOf T0 k_split x) ≤ a_s x)
    (hkU : k ∈ U_good T0 T A B k_split)
    (hy_le1144 : y ≤ 1144)
    (hy_close : |(1200 * ((T - k : ℕ) : ℝ)) / (T0 : ℝ) - y| ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ)) :
    let q := qOf T0 k_split k
    S3_bspline (polyC_lo a_lo 2 q) (polyC_lo a_lo 3 q) (polyC_lo a_lo 4 q) y - (1 / 10000 : ℝ) ≤
      S3_actual T0 T (U_good T0 T A B k_split) a_s k := by
  intro q
  set U' := U_good T0 T A B k_split
  have hT0_20 : 10 ^ 20 ≤ T0 := by omega
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hq_lt : q < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hkI.2
  -- Lower bound on `S3_actual`: bound each `m ∈ {2, 3, 4}` via `ordConv_lower_of_gridPref`,
  -- `sum_fin_ordConv_lower`, and `sum_poly_boxConv_approx_bspline`.
  have hshift : ∀ m : ℕ, (m = 2 ∨ m = 3 ∨ m = 4) →
      |(((T - k : ℕ) : ℝ) - (m : ℝ) * (A0 T0 k_split : ℝ)) / (hf T0 : ℝ) - (y - 72 * (m : ℝ))| ≤
        (3 * 10 ^ 7 : ℝ) / (T0 : ℝ) := fun m hm =>
    boxConv_shift_le_of_y_close hT0_20 hm hks_lo hks_hi hT_le2 hy_close
  have hcut_lo : ∀ fin ∈ U', finCut T0 ≤ fin → A0 T0 k_split + max 228 (q + 1) * hf T0 ≤ fin → k < fin := by
    intro fin hfinU hfc hfin_ge
    by_cases hfc_k : finCut T0 ≤ k
    · have hkE : k ∉ I_edge T0 k_split := fun h => by
        have := (Finset.mem_Ico.mp h).2; omega
      have hfb_k : fineBin T0 k_split k = q := (qOf_eq_fineBin_of_not_I_edge hT0_12 hA_lo hks_hi hkI.1 hkE).symm
      have hk_lt : k < A0 T0 k_split + (q + 1) * hf T0 := by
        have hhf : 0 < hf T0 := by unfold hf; omega
        have := Nat.lt_mul_div_succ (k - A0 T0 k_split) hhf
        rw [Nat.mul_comm] at this
        have hdiv : (k - A0 T0 k_split) / hf T0 = q := hfb_k
        rw [hdiv] at this
        have hA0 := A0_lt_A hT0_12 hA_lo hks_hi
        omega
      have hle : (q + 1) * hf T0 ≤ max 228 (q + 1) * hf T0 := Nat.mul_le_mul_right _ (le_max_right _ _)
      omega
    · omega
  have hterm_lo : ∀ m : ℕ, (hm : m = 2 ∨ m = 3 ∨ m = 4) →
      (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (1200 : ℝ)) ^ (m - 1) *
        (∑ t ∈ Finset.range 1000, polyC_lo a_lo m q t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ))) -
        (1 / 30000 : ℝ) ≤
      (if finCut T0 ≤ k then
        (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) * ordConv (U'.filter (· < k)) m a_s (T - k)
       else 0) +
      ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) *
        ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
          if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k) else 0 := by
    intro m hm
    have hfac_pos : (0 : ℝ) < ((m.factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hinv_fac_le1 : (1 / ((m.factorial : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one hfac_pos]; exact_mod_cast Nat.factorial_pos m
    have hmf_le2 : ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) ≤ 2 := by
      rcases hm with rfl | rfl | rfl <;> norm_num
    -- Part A: `fin = k` term (when `228 ≤ q`).
    have hA : (if 228 ≤ q then
        (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (1200 : ℝ)) ^ (m - 1) *
          (∑ t ∈ Finset.range 1000, polyP a_lo m q t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)))
       else 0) - (1 / 60000 : ℝ) ≤
      (if finCut T0 ≤ k then
        (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) * ordConv (U'.filter (· < k)) m a_s (T - k)
       else 0) := by
      have hiff := finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hkI.1
      by_cases h228 : 228 ≤ q
      · rw [ite_eq_left h228, ite_eq_left (hiff.mpr h228)]
        have hkE : k ∉ I_edge T0 k_split := fun h => by
          have := (Finset.mem_Ico.mp h).2; have := hiff.mpr h228; omega
        have hfb_k : fineBin T0 k_split k = q := (qOf_eq_fineBin_of_not_I_edge hT0_12 hA_lo hks_hi hkI.1 hkE).symm
        have hk_ge : A0 T0 k_split + q * hf T0 ≤ k := by
          have := Nat.div_mul_le_self (k - A0 T0 k_split) (hf T0)
          have hdiv : (k - A0 T0 k_split) / hf T0 = q := hfb_k
          rw [hdiv] at this; have := A0_lt_A hT0_12 hA_lo hks_hi; omega
        have hlo1 := ordConv_lower_of_gridPref hT0_20 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
          hm (by omega) hk_ge ha_lo_nn ha_lo_le ha_s_lo (s := T - k)
        have hhf1 : 1 ≤ hf T0 := by unfold hf; omega
        have hdisc := discreteConv_eq_sum_polyP (m_bins := q) hhf1 a_lo (r := m) (A₀ := A0 T0 k_split) (s := T - k)
        have hpad :
            ∑ t ∈ Finset.range (m * q + 1),
              polyP a_lo m q t *
                (boxConv m (hf T0) (((T - k : ℕ) : ℤ) - (m : ℤ) * (A0 T0 k_split : ℤ) - (t : ℤ) * (hf T0 : ℤ)) : ℝ) =
            ∑ t ∈ Finset.range (m * 708 + 1),
              polyP a_lo m q t *
                (boxConv m (hf T0) (((T - k : ℕ) : ℤ) - (m : ℤ) * (A0 T0 k_split : ℤ) - (t : ℤ) * (hf T0 : ℤ)) : ℝ) := by
          refine Finset.sum_subset (Finset.range_mono (by
            have : m * q ≤ m * 708 := Nat.mul_le_mul_left m hq_lt.le; omega)) ?_
          intro t _ ht
          rw [Finset.mem_range, not_lt] at ht
          have hp0 : polyP a_lo m q t = 0 := by
            unfold polyP; refine Finset.sum_eq_zero fun l hl => ?_
            rcases mem_listsOfLen.mp (Finset.mem_filter.mp hl).1 with ⟨hlen, hel⟩
            have hsum := (Finset.mem_filter.mp hl).2
            have hle : ∀ xs : List ℕ, (∀ x ∈ xs, x < q) → xs.sum ≤ xs.length * q := by
              intro xs; induction xs with
              | nil => intro _; simp
              | cons y ys ih =>
                intro hxs; simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
                have := hxs y (by simp); have := ih (fun x hx => hxs x (by simp [hx])); omega
            have := hle l (fun x hx => Finset.mem_range.mp (hel x hx))
            rw [hlen] at this; omega
          rw [hp0, zero_mul]
        dsimp only at hlo1; rw [hdisc, hpad] at hlo1
        have happrox := sum_poly_boxConv_approx_bspline (T0 := T0) (A0_val := A0 T0 k_split)
          (r := m) (M := m * 708 + 1) (s_target := T - k) (by omega) hm (by rcases hm with rfl | rfl | rfl <;> omega)
          (fun t _ => polyP_nonneg (fun j hj => ha_lo_nn j (by omega)) t)
          (polyP_sum_le hq_lt.le ha_lo_nn ha_lo_le) hy_le1144 (by positivity) (hshift m hm)
        have herr1 := approx_bspline_err_le hT0 hm (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
        rw [one_mul] at herr1
        have h12 : (10 ^ 12 : ℝ) / (T0 : ℝ) ≤ 10 ^ (-6 : ℤ) := by
          rw [div_le_iff₀ hT0_pos]; have : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
          norm_num; linarith
        have habs := (abs_le.mp happrox).1
        have hcomb : (1 / (1200 : ℝ)) ^ (m - 1) *
            (∑ t ∈ Finset.range 1000, polyP a_lo m q t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ))) -
            (1 / 60000 : ℝ) ≤ (1 / (T0 : ℝ)) ^ (m - 1) * ordConv (U'.filter (· < k)) m a_s (T - k) := by
          have h6 : (10 : ℝ) ^ (-6 : ℤ) ≤ 1 / 1000000 := by norm_num
          linarith only [hlo1, habs, herr1, h12, h6]
        have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg zero_le_one hfac_pos.le)
        rw [mul_sub] at hmul
        have hfac_err : (1 / ((m.factorial : ℕ) : ℝ)) * (1 / 60000 : ℝ) ≤ 1 / 60000 := by
          nlinarith only [hinv_fac_le1]
        linarith only [hmul, hfac_err]
      · rw [ite_eq_right h228, ite_eq_right (fun h => h228 (hiff.mp h))]; norm_num
    -- Part B: `fin > k` sum via `sum_fin_ordConv_lower`.
    have hB : ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (1200 : ℝ)) ^ (m - 1) *
        (∑ t ∈ Finset.range 1000, polyQ_lo a_lo m (q + 1) t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ))) -
        (1 / 60000 : ℝ) ≤
      ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) *
        ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
          if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k) else 0 := by
      have hlo2 := sum_fin_ordConv_lower hT0_20 hT_lo75 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
        hm hcut_lo ha_lo_nn ha_lo_le ha_s_lo (s_tot := T - k)
      have hsum_eq :
          ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
            (if fin ≤ T - k then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - k - fin) else 0) =
          ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
            (if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k) else 0) :=
        Finset.sum_congr rfl fun fin _ => by
          have h1 : fin ≤ T - k ↔ k + fin ≤ T := by omega
          have h2 : T - k - fin = T - fin - k := by omega
          simp only [h1, h2]
      dsimp only at hlo2; rw [hsum_eq] at hlo2
      have happrox := sum_poly_boxConv_approx_bspline (T0 := T0) (A0_val := A0 T0 k_split)
        (r := m) (M := m * 708 + 1) (s_target := T - k) (coeff := polyQ_lo a_lo m (q + 1))
        (by omega) hm (by rcases hm with rfl | rfl | rfl <;> omega)
        (fun t _ => polyQ_lo_nonneg (u0 := q + 1) ha_lo_nn t)
        (polyQ_lo_sum_le (u0 := q + 1) (by rcases hm with rfl | rfl | rfl <;> omega) ha_lo_nn ha_lo_le)
        hy_le1144 (by positivity) (hshift m hm)
      have herr1 := approx_bspline_err_le hT0 hm (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
      rw [one_mul] at herr1
      have h14 : (10 ^ 14 : ℝ) / (T0 : ℝ) ≤ 10 ^ (-6 : ℤ) := by
        rw [div_le_iff₀ hT0_pos]; have : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
        norm_num; linarith
      have habs := (abs_le.mp happrox).1
      have hcomb : (1 / (1200 : ℝ)) ^ (m - 1) *
          (∑ t ∈ Finset.range 1000, polyQ_lo a_lo m (q + 1) t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ))) -
          (1 / 120000 : ℝ) ≤
          (1 / (T0 : ℝ)) ^ (m - 1) *
            ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
              if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k) else 0 := by
        have h6 : (10 : ℝ) ^ (-6 : ℤ) ≤ 1 / 1000000 := by norm_num
        linarith only [hlo2, habs, herr1, h14, h6]
      have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg (Nat.cast_nonneg m) hfac_pos.le)
      rw [mul_sub] at hmul
      have hfac_err : ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / 120000 : ℝ) ≤ 1 / 60000 := by
        nlinarith only [hmf_le2]
      linarith only [hmul, hfac_err]
    -- Combine Part A and Part B via linearity of `polyC_lo`.
    have hC_split :
        (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (1200 : ℝ)) ^ (m - 1) *
          (∑ t ∈ Finset.range 1000, polyC_lo a_lo m q t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ))) =
        (if 228 ≤ q then
          (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (1200 : ℝ)) ^ (m - 1) *
            (∑ t ∈ Finset.range 1000, polyP a_lo m q t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)))
         else 0) +
        ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (1200 : ℝ)) ^ (m - 1) *
          (∑ t ∈ Finset.range 1000, polyQ_lo a_lo m (q + 1) t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ))) := by
      unfold polyC_lo
      simp_rw [add_mul, Finset.sum_add_distrib]
      by_cases h228 : 228 ≤ q
      · rw [ite_eq_left h228]
        have h1 : ∑ t ∈ Finset.range 1000, (if 228 ≤ q then polyP a_lo m q t else 0) *
            cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)) =
            ∑ t ∈ Finset.range 1000, polyP a_lo m q t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)) :=
          Finset.sum_congr rfl fun _ _ => by rw [ite_eq_left h228]
        have h2 : ∑ t ∈ Finset.range 1000, (m : ℝ) * polyQ_lo a_lo m (q + 1) t *
            cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)) =
            (m : ℝ) * ∑ t ∈ Finset.range 1000, polyQ_lo a_lo m (q + 1) t *
              cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, h2]; ring
      · rw [ite_eq_right h228, zero_add]
        have h1 : ∑ t ∈ Finset.range 1000, (if 228 ≤ q then polyP a_lo m q t else 0) *
            cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)) = 0 :=
          Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right h228, zero_mul]
        have h2 : ∑ t ∈ Finset.range 1000, (m : ℝ) * polyQ_lo a_lo m (q + 1) t *
            cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)) =
            (m : ℝ) * ∑ t ∈ Finset.range 1000, polyQ_lo a_lo m (q + 1) t *
              cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, zero_add, h2]; ring
    rw [hC_split]
    linarith only [hA, hB]
  have h2 := hterm_lo 2 (Or.inl rfl)
  have h3 := hterm_lo 3 (Or.inr (Or.inl rfl))
  have h4 := hterm_lo 4 (Or.inr (Or.inr rfl))
  have hIcc : Finset.Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
  unfold S3_actual S3_bspline
  rw [hIcc]
  simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton,
    Nat.reduceSub, pow_one] at h2 h3 h4 ⊢
  rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at h2 ⊢
  rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] at h3 ⊢
  rw [show ((4 : ℕ).factorial : ℝ) = 24 by norm_num] at h4 ⊢
  rw [show (72 : ℝ) * ((2 : ℕ) : ℝ) = 144 by norm_num] at h2
  rw [show (72 : ℝ) * ((3 : ℕ) : ℝ) = 216 by norm_num] at h3
  rw [show (72 : ℝ) * ((4 : ℕ) : ℝ) = 288 by norm_num] at h4
  by_cases hfc : finCut T0 ≤ k <;> simp only [hfc, ↓reduceIte] at h2 h3 h4 ⊢ <;> linarith only [h2, h3, h4]

private lemma S3_actual_upper {T0 T A B k_split k : ℕ}
    {a_s a_hi : ℕ → ℝ} {y : ℝ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A)
    (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_le2 : T - k ≤ 2 * T0) (hk_lt_T : k < T)
    (ha_hi_nn : ∀ q < 708, 0 ≤ a_hi q) (ha_hi_le : ∀ q < 708, a_hi q ≤ 35)
    (ha_s_nn : ∀ x ∈ U_good T0 T A B k_split, 0 ≤ a_s x)
    (ha_s_hi : ∀ x ∈ U_good T0 T A B k_split, a_s x ≤ a_hi (qOf T0 k_split x))
    (hkU : k ∈ U_good T0 T A B k_split)
    (hy_le1144 : y ≤ 1144)
    (hy_close : |(1200 * ((T - k : ℕ) : ℝ)) / (T0 : ℝ) - y| ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ)) :
    let q := qOf T0 k_split k
    S3_actual T0 T (U_good T0 T A B k_split) a_s k ≤
      S3_bspline (polyC_hi a_hi 2 q) (polyC_hi a_hi 3 q) (polyC_hi a_hi 4 q) y + (1 / 10000 : ℝ) := by
  intro q
  set U' := U_good T0 T A B k_split
  have hT0_20 : 10 ^ 20 ≤ T0 := by omega
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hq_lt : q < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hkI.2
  -- Upper bound on `S3_actual`: exact mirror via `ordConv_upper_of_gridPref` and `sum_fin_ordConv_upper`.
  have hshift : ∀ m : ℕ, (m = 2 ∨ m = 3 ∨ m = 4) →
      |(((T - k : ℕ) : ℝ) - (m : ℝ) * (A0 T0 k_split : ℝ)) / (hf T0 : ℝ) - (y - 72 * (m : ℝ))| ≤
        (3 * 10 ^ 7 : ℝ) / (T0 : ℝ) := fun m hm =>
    boxConv_shift_le_of_y_close hT0_20 hm hks_lo hks_hi hT_le2 hy_close
  have hcut_lo : ∀ fin ∈ U', finCut T0 ≤ fin → k < fin → max 228 q ≤ fineBin T0 k_split fin := by
    intro fin hfinU hfc hkf
    have hfinI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hfinU).1
    have hfinE : fin ∉ I_edge T0 k_split := fun h => by
      have := (Finset.mem_Ico.mp h).2; omega
    have hfb_fin : qOf T0 k_split fin = fineBin T0 k_split fin :=
      qOf_eq_fineBin_of_not_I_edge hT0_12 hA_lo hks_hi hfinI.1 hfinE
    have hge228 : 228 ≤ qOf T0 k_split fin :=
      (finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hfinI.1).mp hfc
    have hmono : q ≤ qOf T0 k_split fin := qOf_mono hT0_12 hA_lo hks_lo hks_hi hkI.1 hkf.le
    rw [hfb_fin] at hge228 hmono
    exact max_le hge228 hmono
  have hterm_hi : ∀ m : ℕ, (hm : m = 2 ∨ m = 3 ∨ m = 4) →
      (if finCut T0 ≤ k then
        (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) * ordConv (U'.filter (· < k)) m a_s (T - k)
       else 0) +
      ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) *
        ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
          (if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k) else 0) ≤
      (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (1200 : ℝ)) ^ (m - 1) *
        (∑ t ∈ Finset.range 1000, polyC_hi a_hi m q t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ))) +
        (1 / 30000 : ℝ) := by
    intro m hm
    have hfac_pos : (0 : ℝ) < ((m.factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hinv_fac_le1 : (1 / ((m.factorial : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one hfac_pos]; exact_mod_cast Nat.factorial_pos m
    have hmf_le2 : ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) ≤ 2 := by
      rcases hm with rfl | rfl | rfl <;> norm_num
    have hA : (if finCut T0 ≤ k then
        (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) * ordConv (U'.filter (· < k)) m a_s (T - k)
       else 0) ≤
      (if 228 ≤ q then
        (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (1200 : ℝ)) ^ (m - 1) *
          (∑ t ∈ Finset.range 1000, polyP a_hi m (q + 1) t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)))
       else 0) + (1 / 60000 : ℝ) := by
      have hiff := finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hkI.1
      by_cases h228 : 228 ≤ q
      · rw [ite_eq_left h228, ite_eq_left (hiff.mpr h228)]
        have hkE : k ∉ I_edge T0 k_split := fun h => by
          have := (Finset.mem_Ico.mp h).2; have := hiff.mpr h228; omega
        have hfb_k : fineBin T0 k_split k = q := (qOf_eq_fineBin_of_not_I_edge hT0_12 hA_lo hks_hi hkI.1 hkE).symm
        have hk_le : k ≤ A0 T0 k_split + (q + 1) * hf T0 := by
          have hhf : 0 < hf T0 := by unfold hf; omega
          have := Nat.lt_mul_div_succ (k - A0 T0 k_split) hhf
          rw [Nat.mul_comm] at this
          have hdiv : (k - A0 T0 k_split) / hf T0 = q := hfb_k
          rw [hdiv] at this; have := A0_lt_A hT0_12 hA_lo hks_hi; omega
        have hhi1 := ordConv_upper_of_gridPref hT0_20 hA_lo hB_hi hks_lo hks_hi
          hm (by omega) hk_le ha_s_nn ha_s_hi ha_hi_nn ha_hi_le (s := T - k)
        have hhf1 : 1 ≤ hf T0 := by unfold hf; omega
        have hdisc := discreteConv_eq_sum_polyP (m_bins := q + 1) hhf1 a_hi (r := m) (A₀ := A0 T0 k_split) (s := T - k)
        have hpad :
            ∑ t ∈ Finset.range (m * (q + 1) + 1),
              polyP a_hi m (q + 1) t *
                (boxConv m (hf T0) (((T - k : ℕ) : ℤ) - (m : ℤ) * (A0 T0 k_split : ℤ) - (t : ℤ) * (hf T0 : ℤ)) : ℝ) =
            ∑ t ∈ Finset.range (m * 708 + 1),
              polyP a_hi m (q + 1) t *
                (boxConv m (hf T0) (((T - k : ℕ) : ℤ) - (m : ℤ) * (A0 T0 k_split : ℤ) - (t : ℤ) * (hf T0 : ℤ)) : ℝ) := by
          refine Finset.sum_subset (Finset.range_mono (by
            have : m * (q + 1) ≤ m * 708 := Nat.mul_le_mul_left m hq_lt; omega)) ?_
          intro t _ ht
          rw [Finset.mem_range, not_lt] at ht
          have hp0 : polyP a_hi m (q + 1) t = 0 := by
            unfold polyP; refine Finset.sum_eq_zero fun l hl => ?_
            rcases mem_listsOfLen.mp (Finset.mem_filter.mp hl).1 with ⟨hlen, hel⟩
            have hsum := (Finset.mem_filter.mp hl).2
            have hle : ∀ xs : List ℕ, (∀ x ∈ xs, x < q + 1) → xs.sum ≤ xs.length * (q + 1) := by
              intro xs; induction xs with
              | nil => intro _; simp
              | cons y ys ih =>
                intro hxs; simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
                have := hxs y (by simp); have := ih (fun x hx => hxs x (by simp [hx])); omega
            have := hle l (fun x hx => Finset.mem_range.mp (hel x hx))
            rw [hlen] at this; omega
          rw [hp0, zero_mul]
        dsimp only at hhi1; rw [hdisc, hpad] at hhi1
        have happrox := sum_poly_boxConv_approx_bspline (T0 := T0) (A0_val := A0 T0 k_split)
          (r := m) (M := m * 708 + 1) (s_target := T - k) (by omega) hm (by rcases hm with rfl | rfl | rfl <;> omega)
          (fun t _ => polyP_nonneg (fun j hj => ha_hi_nn j (by omega)) t)
          (polyP_sum_le hq_lt ha_hi_nn ha_hi_le) hy_le1144 (by positivity) (hshift m hm)
        have herr1 := approx_bspline_err_le hT0 hm (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
        rw [one_mul] at herr1
        have h12 : (10 ^ 12 : ℝ) / (T0 : ℝ) ≤ 10 ^ (-6 : ℤ) := by
          rw [div_le_iff₀ hT0_pos]; have : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
          norm_num; linarith
        have habs := (abs_le.mp happrox).2
        have hcomb : (1 / (T0 : ℝ)) ^ (m - 1) * ordConv (U'.filter (· < k)) m a_s (T - k) ≤
            (1 / (1200 : ℝ)) ^ (m - 1) *
              (∑ t ∈ Finset.range 1000, polyP a_hi m (q + 1) t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ))) +
            (1 / 60000 : ℝ) := by
          have h6 : (10 : ℝ) ^ (-6 : ℤ) ≤ 1 / 1000000 := by norm_num
          linarith only [hhi1, habs, herr1, h12, h6]
        have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg zero_le_one hfac_pos.le)
        rw [mul_add] at hmul
        have hfac_err : (1 / ((m.factorial : ℕ) : ℝ)) * (1 / 60000 : ℝ) ≤ 1 / 60000 := by
          nlinarith only [hinv_fac_le1]
        linarith only [hmul, hfac_err]
      · rw [ite_eq_right h228, ite_eq_right (fun h => h228 (hiff.mp h))]; norm_num
    have hB : ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) *
        ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
          (if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k) else 0) ≤
      ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (1200 : ℝ)) ^ (m - 1) *
        (∑ t ∈ Finset.range 1000, polyQ_hi a_hi m q t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ))) +
        (1 / 60000 : ℝ) := by
      have hhi2 := sum_fin_ordConv_upper hT0_20 hA_lo hB_hi hks_lo hks_hi
        hm hcut_lo ha_s_nn ha_s_hi ha_hi_nn ha_hi_le (s_tot := T - k)
      have hsum_eq :
          ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
            (if fin ≤ T - k then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - k - fin) else 0) =
          ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
            (if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k) else 0) :=
        Finset.sum_congr rfl fun fin _ => by
          have h1 : fin ≤ T - k ↔ k + fin ≤ T := by omega
          have h2 : T - k - fin = T - fin - k := by omega
          simp only [h1, h2]
      dsimp only at hhi2; rw [hsum_eq] at hhi2
      have happrox := sum_poly_boxConv_approx_bspline (T0 := T0) (A0_val := A0 T0 k_split)
        (r := m) (M := m * 708 + 1) (s_target := T - k) (coeff := polyQ_hi a_hi m q)
        (by omega) hm (by rcases hm with rfl | rfl | rfl <;> omega)
        (fun t _ => polyQ_hi_nonneg (u0 := q) ha_hi_nn t)
        (polyQ_hi_sum_le (u0 := q) (by rcases hm with rfl | rfl | rfl <;> omega) ha_hi_nn ha_hi_le)
        hy_le1144 (by positivity) (hshift m hm)
      have herr1 := approx_bspline_err_le hT0 hm (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
      rw [one_mul] at herr1
      have h14 : (10 ^ 14 : ℝ) / (T0 : ℝ) ≤ 10 ^ (-6 : ℤ) := by
        rw [div_le_iff₀ hT0_pos]; have : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
        norm_num; linarith
      have habs := (abs_le.mp happrox).2
      have hcomb : (1 / (T0 : ℝ)) ^ (m - 1) *
          ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin),
            (if k + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (m - 1) a_s (T - fin - k) else 0) ≤
          (1 / (1200 : ℝ)) ^ (m - 1) *
            (∑ t ∈ Finset.range 1000, polyQ_hi a_hi m q t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ))) +
          (1 / 120000 : ℝ) := by
        have h6 : (10 : ℝ) ^ (-6 : ℤ) ≤ 1 / 1000000 := by norm_num
        linarith only [hhi2, habs, herr1, h14, h6]
      have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg (Nat.cast_nonneg m) hfac_pos.le)
      rw [mul_add] at hmul
      have hfac_err : ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / 120000 : ℝ) ≤ 1 / 60000 := by
        nlinarith only [hmf_le2]
      linarith only [hmul, hfac_err]
    have hC_split :
        (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (1200 : ℝ)) ^ (m - 1) *
          (∑ t ∈ Finset.range 1000, polyC_hi a_hi m q t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ))) =
        (if 228 ≤ q then
          (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (1200 : ℝ)) ^ (m - 1) *
            (∑ t ∈ Finset.range 1000, polyP a_hi m (q + 1) t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)))
         else 0) +
        ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * (1 / (1200 : ℝ)) ^ (m - 1) *
          (∑ t ∈ Finset.range 1000, polyQ_hi a_hi m q t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ))) := by
      unfold polyC_hi
      simp_rw [add_mul, Finset.sum_add_distrib]
      by_cases h228 : 228 ≤ q
      · rw [ite_eq_left h228]
        have h1 : ∑ t ∈ Finset.range 1000, (if 228 ≤ q then polyP a_hi m (q + 1) t else 0) *
            cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)) =
            ∑ t ∈ Finset.range 1000, polyP a_hi m (q + 1) t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)) :=
          Finset.sum_congr rfl fun _ _ => by rw [ite_eq_left h228]
        have h2 : ∑ t ∈ Finset.range 1000, (m : ℝ) * polyQ_hi a_hi m q t *
            cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)) =
            (m : ℝ) * ∑ t ∈ Finset.range 1000, polyQ_hi a_hi m q t *
              cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, h2]; ring
      · rw [ite_eq_right h228, zero_add]
        have h1 : ∑ t ∈ Finset.range 1000, (if 228 ≤ q then polyP a_hi m (q + 1) t else 0) *
            cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)) = 0 :=
          Finset.sum_eq_zero fun _ _ => by rw [ite_eq_right h228, zero_mul]
        have h2 : ∑ t ∈ Finset.range 1000, (m : ℝ) * polyQ_hi a_hi m q t *
            cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)) =
            (m : ℝ) * ∑ t ∈ Finset.range 1000, polyQ_hi a_hi m q t *
              cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, zero_add, h2]; ring
    rw [hC_split]
    linarith only [hA, hB]
  have h2 := hterm_hi 2 (Or.inl rfl)
  have h3 := hterm_hi 3 (Or.inr (Or.inl rfl))
  have h4 := hterm_hi 4 (Or.inr (Or.inr rfl))
  have hIcc : Finset.Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
  unfold S3_actual S3_bspline
  rw [hIcc]
  simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton,
    Nat.reduceSub, pow_one] at h2 h3 h4 ⊢
  rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at h2 ⊢
  rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] at h3 ⊢
  rw [show ((4 : ℕ).factorial : ℝ) = 24 by norm_num] at h4 ⊢
  rw [show (72 : ℝ) * ((2 : ℕ) : ℝ) = 144 by norm_num] at h2
  rw [show (72 : ℝ) * ((3 : ℕ) : ℝ) = 216 by norm_num] at h3
  rw [show (72 : ℝ) * ((4 : ℕ) : ℝ) = 288 by norm_num] at h4
  by_cases hfc : finCut T0 ≤ k <;> simp only [hfc, ↓reduceIte] at h2 h3 h4 ⊢ <;> linarith only [h2, h3, h4]


/-- Master `S3_actual` enclosure: for every `k ∈ U_good` with `q = qOf k`, there exists
`y ∈ [xlo / 16, xhi / 16]` such that
`S3_bspline (C_lo 2 q) (C_lo 3 q) (C_lo 4 q) y - 1e-4 ≤ S3_actual k ≤ S3_bspline (C_hi 2 q) (C_hi 3 q) (C_hi 4 q) y + 1e-4`. -/
theorem S3_actual_bounds {T0 T A B k_split tL_num tR_num k : ℕ}
    {a_s a_lo a_hi : ℕ → ℝ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ tR_num * T0)
    (htL_lo : 4800 ≤ tL_num) (ht_le : tL_num ≤ tR_num) (htR_hi : tR_num ≤ 6408)
    (ha_lo_nn : ∀ q < 708, 0 ≤ a_lo q) (ha_lo_le : ∀ q < 708, a_lo q ≤ 35)
    (ha_hi_nn : ∀ q < 708, 0 ≤ a_hi q) (ha_hi_le : ∀ q < 708, a_hi q ≤ 35)
    (ha_s_lo : ∀ x ∈ U_good T0 T A B k_split, a_lo (qOf T0 k_split x) ≤ a_s x)
    (ha_s_hi : ∀ x ∈ U_good T0 T A B k_split, a_s x ≤ a_hi (qOf T0 k_split x))
    (hkU : k ∈ U_good T0 T A B k_split) :
    let q := qOf T0 k_split k
    let xlo : ℤ := 3 * (tL_num : ℤ) - 16 * (72 + (q : ℤ) + 1)
    let xhi : ℤ := 3 * (tR_num : ℤ) - 16 * (72 + (q : ℤ))
    ∃ y : ℝ, (xlo : ℝ) / 16 ≤ y ∧ y ≤ (xhi : ℝ) / 16 ∧
      S3_bspline (polyC_lo a_lo 2 q) (polyC_lo a_lo 3 q) (polyC_lo a_lo 4 q) y - (1 / 10000 : ℝ) ≤
        S3_actual T0 T (U_good T0 T A B k_split) a_s k ∧
      S3_actual T0 T (U_good T0 T A B k_split) a_s k ≤
        S3_bspline (polyC_hi a_hi 2 q) (polyC_hi a_hi 3 q) (polyC_hi a_hi 4 q) y + (1 / 10000 : ℝ) := by
  intro q xlo xhi
  set U' := U_good T0 T A B k_split
  have hT0_20 : 10 ^ 20 ≤ T0 := by omega
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_lo75 : 75 * T0 / 100 ≤ T := by
    have := le_trans (Nat.mul_le_mul_right T0 htL_lo) hT_lo; omega
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hq_lt : q < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hkI.2
  have hk_lt_T : k < T := by
    have := le_trans (Nat.mul_le_mul_right T0 htL_lo) hT_lo; omega
  have hT_le2 : T - k ≤ 2 * T0 := by
    have := le_trans hT_hi (Nat.mul_le_mul_right T0 htR_hi); omega
  have ha_s_nn : ∀ x ∈ U', 0 ≤ a_s x := fun x hx =>
    le_trans (ha_lo_nn _ (qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2))
      (ha_s_lo x hx)
  -- Define clamped `y ∈ [xlo / 16, xhi / 16]` close to `1200 * (T - k) / T0`.
  have hxlo_le_xhi : (xlo : ℝ) / 16 ≤ (xhi : ℝ) / 16 := by
    have : xlo ≤ xhi := by dsimp only [xlo, xhi]; omega
    have : (xlo : ℝ) ≤ (xhi : ℝ) := by exact_mod_cast this
    linarith
  set y0 : ℝ := (1200 * ((T - k : ℕ) : ℝ)) / (T0 : ℝ)
  set y : ℝ := max ((xlo : ℝ) / 16) (min ((xhi : ℝ) / 16) y0)
  have hy_lo : (xlo : ℝ) / 16 ≤ y := le_max_left _ _
  have hy_hi : y ≤ (xhi : ℝ) / 16 := max_le hxlo_le_xhi (min_le_left _ _)
  have hy_le1144 : y ≤ 1144 := by
    have hxhi_le : (xhi : ℝ) ≤ 18072 := by
      have : xhi ≤ 18072 := by dsimp only [xhi]; omega
      exact_mod_cast this
    linarith
  have hy_close : |y0 - y| ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) := by
    have hk19 := qOf_int_19200_bounds hT0_12 hA_lo hB_hi hks_lo hks_hi hkI.1 hkI.2
    have hTlo_z : 3 * (tL_num : ℝ) * (T0 : ℝ) ≤ 19200 * (T : ℝ) := by
      have : (tL_num : ℝ) * (T0 : ℝ) ≤ 6400 * (T : ℝ) := by exact_mod_cast hT_lo
      linarith
    have hThi_z : 19200 * (T : ℝ) ≤ 3 * (tR_num : ℝ) * (T0 : ℝ) := by
      have : 6400 * (T : ℝ) ≤ (tR_num : ℝ) * (T0 : ℝ) := by exact_mod_cast hT_hi
      linarith
    have hk1 : 16 * (72 + (q : ℝ)) * (T0 : ℝ) - 15 * 10 ^ 6 ≤ 19200 * (k : ℝ) := by
      exact_mod_cast hk19.1
    have hk2 : 19200 * (k : ℝ) ≤ 16 * (72 + (q : ℝ) + 1) * (T0 : ℝ) + 15 * 10 ^ 6 := by
      have : 19200 * (k : ℝ) ≤ 16 * (73 + (q : ℝ)) * (T0 : ℝ) + 15 * 10 ^ 6 := by exact_mod_cast hk19.2
      linarith
    have hsub_cast : ((T - k : ℕ) : ℝ) = (T : ℝ) - (k : ℝ) := by exact_mod_cast Nat.cast_sub hk_lt_T.le
    have hy0_lo' : (xlo : ℝ) / 16 - (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) ≤ y0 := by
      have h16 : 0 < 16 * (T0 : ℝ) := by positivity
      refine le_of_mul_le_mul_right ?_ h16
      have e1 : ((xlo : ℝ) / 16 - (2 * 10 ^ 6 : ℝ) / (T0 : ℝ)) * (16 * (T0 : ℝ)) =
          3 * (tL_num : ℝ) * (T0 : ℝ) - 16 * (72 + (q : ℝ) + 1) * (T0 : ℝ) - 32 * 10 ^ 6 := by
        dsimp only [xlo]; push_cast; field_simp [hT0_pos.ne']; ring
      have e2 : y0 * (16 * (T0 : ℝ)) = 19200 * (T : ℝ) - 19200 * (k : ℝ) := by
        dsimp only [y0]; rw [hsub_cast]; field_simp [hT0_pos.ne']; ring
      rw [e1, e2]; linarith only [hTlo_z, hk2]
    have hy0_hi' : y0 ≤ (xhi : ℝ) / 16 + (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) := by
      have h16 : 0 < 16 * (T0 : ℝ) := by positivity
      refine le_of_mul_le_mul_right ?_ h16
      have e1 : ((xhi : ℝ) / 16 + (2 * 10 ^ 6 : ℝ) / (T0 : ℝ)) * (16 * (T0 : ℝ)) =
          3 * (tR_num : ℝ) * (T0 : ℝ) - 16 * (72 + (q : ℝ)) * (T0 : ℝ) + 32 * 10 ^ 6 := by
        dsimp only [xhi]; push_cast; field_simp [hT0_pos.ne']; ring
      have e2 : y0 * (16 * (T0 : ℝ)) = 19200 * (T : ℝ) - 19200 * (k : ℝ) := by
        dsimp only [y0]; rw [hsub_cast]; field_simp [hT0_pos.ne']; ring
      rw [e1, e2]; linarith only [hThi_z, hk1]
    rw [abs_le]
    dsimp only [y]
    constructor
    · by_cases h1 : y0 ≤ (xhi : ℝ) / 16
      · rw [min_eq_right h1]
        by_cases h2 : (xlo : ℝ) / 16 ≤ y0
        · rw [max_eq_right h2]; linarith only [hT0_pos, show (0 : ℝ) ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) by positivity]
        · rw [max_eq_left (le_of_not_ge h2)]; linarith only [hy0_lo']
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right hxlo_le_xhi]
        linarith only [h1, show (0 : ℝ) ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) by positivity]
    · by_cases h1 : y0 ≤ (xhi : ℝ) / 16
      · rw [min_eq_right h1]
        have := le_max_right ((xlo : ℝ) / 16) y0
        linarith only [this, show (0 : ℝ) ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) by positivity]
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right hxlo_le_xhi]
        linarith only [hy0_hi']
  exact ⟨y, hy_lo, hy_hi,
    S3_actual_lower hT0 hT_lo75 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi hT_le2 hk_lt_T
      ha_lo_nn ha_lo_le ha_s_lo hkU hy_le1144 hy_close,
    S3_actual_upper hT0 hA_lo hB_hi hks_lo hks_hi hT_le2 hk_lt_T
      ha_hi_nn ha_hi_le ha_s_nn ha_s_hi hkU hy_le1144 hy_close⟩

private lemma H34_polyP_approx {T0 k_split s_target r u : ℕ} {a : ℕ → ℝ} {y : ℝ}
    (hT0 : 10 ^ 24 ≤ T0) (hr : r = 2 ∨ r = 3) (hu : u ≤ 708)
    (ha0 : ∀ q < 708, 0 ≤ a q) (ha35 : ∀ q < 708, a q ≤ 35)
    (hy_le1144 : y ≤ 1144)
    (hshift : |((s_target : ℝ) - (r : ℝ) * (A0 T0 k_split : ℝ)) / (hf T0 : ℝ) -
        (y - 72 * (r : ℝ))| ≤ (3 * 10 ^ 7 : ℝ) / (T0 : ℝ)) :
    |(1 / (T0 : ℝ)) ^ (r - 1) *
        discreteConv r (A0 T0 k_split) (hf T0) u (binPiecewise (A0 T0 k_split) (hf T0) u a) s_target -
      (1 / (1200 : ℝ)) ^ (r - 1) *
        (∑ t ∈ Finset.range 1000, polyP a r u t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ)))| ≤
      10 ^ (-6 : ℤ) := by
  have hhf1 : 1 ≤ hf T0 := by unfold hf; omega
  rw [discreteConv_eq_sum_polyP hhf1 a]
  have hpad :
      ∑ t ∈ Finset.range (r * u + 1),
        polyP a r u t *
          (boxConv r (hf T0) (((s_target : ℕ) : ℤ) - (r : ℤ) * (A0 T0 k_split : ℤ) - (t : ℤ) * (hf T0 : ℤ)) : ℝ) =
      ∑ t ∈ Finset.range (r * 708 + 1),
        polyP a r u t *
          (boxConv r (hf T0) (((s_target : ℕ) : ℤ) - (r : ℤ) * (A0 T0 k_split : ℤ) - (t : ℤ) * (hf T0 : ℤ)) : ℝ) := by
    refine Finset.sum_subset (Finset.range_mono (by
      have : r * u ≤ r * 708 := Nat.mul_le_mul_left r hu; omega)) ?_
    intro t _ ht; rw [Finset.mem_range, not_lt] at ht
    have hp0 : polyP a r u t = 0 := by
      unfold polyP; refine Finset.sum_eq_zero fun xs hxs => ?_
      rcases mem_listsOfLen.mp (Finset.mem_filter.mp hxs).1 with ⟨hlen, hel⟩
      have hsum := (Finset.mem_filter.mp hxs).2
      have hle : ∀ zs : List ℕ, (∀ x ∈ zs, x < u) → zs.sum ≤ zs.length * u := by
        intro zs; induction zs with
        | nil => intro _; simp
        | cons z ws ih =>
          intro hzs; simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
          have := hzs z (by simp); have := ih (fun x hx => hzs x (by simp [hx])); omega
      have := hle xs (fun x hx => Finset.mem_range.mp (hel x hx))
      rw [hlen] at this; omega
    rw [hp0, zero_mul]
  rw [hpad]
  have hr' : r = 2 ∨ r = 3 ∨ r = 4 := by rcases hr with rfl | rfl <;> tauto
  have happrox := sum_poly_boxConv_approx_bspline (T0 := T0) (A0_val := A0 T0 k_split)
    (r := r) (M := r * 708 + 1) (s_target := s_target) (by omega) hr' (by rcases hr with rfl | rfl <;> omega)
    (fun t _ => polyP_nonneg (fun q hq => ha0 q (by omega)) t)
    (polyP_sum_le hu ha0 ha35) hy_le1144 (by positivity) hshift
  have herr := approx_bspline_err_le hT0 hr' (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
  rw [one_mul] at herr
  exact le_trans happrox herr

private lemma H34_actual_lower_of_le {T0 T A B k_split k l : ℕ}
    {a_s a_lo : ℕ → ℝ} {y : ℝ}
    (hT0 : 10 ^ 24 ≤ T0) (hT_lo75 : 75 * T0 / 100 ≤ T)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (ha_lo_nn : ∀ q < 708, 0 ≤ a_lo q) (ha_lo_le : ∀ q < 708, a_lo q ≤ 35)
    (ha_s_lo : ∀ x ∈ U_good T0 T A B k_split, a_lo (qOf T0 k_split x) ≤ a_s x)
    (hkU : k ∈ U_good T0 T A B k_split) (hlU : l ∈ U_good T0 T A B k_split)
    (hij : cOf T0 k_split k ≤ cOf T0 k_split l)
    (hklT : k + l ≤ T) (hy_le1144 : y ≤ 1144)
    (hshift : ∀ r : ℕ, r = 2 ∨ r = 3 ∨ r = 4 →
      |((T - k - l : ℕ) : ℝ) / (hf T0 : ℝ) - (r : ℝ) * (A0 T0 k_split : ℝ) / (hf T0 : ℝ) -
        (y - 72 * (r : ℝ))| ≤ (3 * 10 ^ 7 : ℝ) / (T0 : ℝ)) :
    let i := cOf T0 k_split k
    let j := cOf T0 k_split l
    H34_bspline (polyG2_lo a_lo i j) (polyG3_lo a_lo i j) y - (1 / 10000 : ℝ) ≤
      H34_actual T0 T (U_good T0 T A B k_split) a_s k l := by
  intro i j
  set U' := U_good T0 T A B k_split
  have hT0_20 : 10 ^ 20 ≤ T0 := by omega
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hlI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hlU).1
  have hi_lt : i < 118 := cOf_lt_118 hT0_12 hB_hi hks_lo hkI.2
  have hj_lt : j < 118 := cOf_lt_118 hT0_12 hB_hi hks_lo hlI.2
  have ha_s_nn : ∀ x ∈ U', 0 ≤ a_s x := fun x hx =>
    le_trans (ha_lo_nn _ (qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2))
      (ha_s_lo x hx)
  have hTkl_eq : T - l - k = T - k - l := by omega
  have hshift' : ∀ r : ℕ, r = 2 ∨ r = 3 ∨ r = 4 →
      |(((T - k - l : ℕ) : ℝ) - (r : ℝ) * (A0 T0 k_split : ℝ)) / (hf T0 : ℝ) -
        (y - 72 * (r : ℝ))| ≤ (3 * 10 ^ 7 : ℝ) / (T0 : ℝ) := by
    intro r hr
    have h := hshift r hr
    rwa [← sub_div] at h
  have hord_nn : ∀ (S : Finset ℕ) (m s : ℕ), S ⊆ U' → 0 ≤ ordConv S m a_s s := fun S m s hSU => by
    unfold ordConv ordLists
    refine Finset.sum_nonneg fun xs hxs => List.prod_nonneg fun z hz => ?_
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    exact ha_s_nn x (hSU ((mem_listsOfLen.mp (Finset.mem_filter.mp hxs).1).2 x hx))
  have hP_approx : ∀ (a : ℕ → ℝ) (r u : ℕ), (r = 2 ∨ r = 3) → u ≤ 708 →
      (∀ q < 708, 0 ≤ a q) → (∀ q < 708, a q ≤ 35) →
      |(1 / (T0 : ℝ)) ^ (r - 1) *
          discreteConv r (A0 T0 k_split) (hf T0) u (binPiecewise (A0 T0 k_split) (hf T0) u a) (T - k - l) -
        (1 / (1200 : ℝ)) ^ (r - 1) *
          (∑ t ∈ Finset.range 1000, polyP a r u t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ)))| ≤
        10 ^ (-6 : ℤ) := fun a r u hr hu ha0 ha35 =>
    H34_polyP_approx hT0 hr hu ha0 ha35 hy_le1144 (hshift' r (by rcases hr with rfl | rfl <;> tauto))
  have h12 : (10 ^ 12 : ℝ) / (T0 : ℝ) ≤ 10 ^ (-6 : ℤ) := by
    rw [div_le_iff₀ hT0_pos]; have : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
    norm_num; linarith
  have h14 : (10 ^ 14 : ℝ) / (T0 : ℝ) ≤ 10 ^ (-6 : ℤ) := by
    rw [div_le_iff₀ hT0_pos]; have : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
    norm_num; linarith
  have hflt_max : U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin ∧ l < fin) =
      U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ max k l < fin) := by
    ext fin; simp only [Finset.mem_filter, max_lt_iff]
  have hsum_fin_rw : ∀ m : ℕ,
      ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ max k l < fin),
        (if fin ≤ T - k - l then a_s fin * ordConv (U'.filter (· < fin)) m a_s (T - k - l - fin) else 0) =
      ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ max k l < fin),
        (if k + l + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) m a_s (T - fin - k - l) else 0) :=
    fun m => Finset.sum_congr rfl fun fin _ => by
      have h1 : fin ≤ T - k - l ↔ k + l + fin ≤ T := by omega
      have h2 : T - k - l - fin = T - fin - k - l := by omega
      simp only [h1, h2]

  -- `fin`-max term (`Q_lo`):
  have hcut_lo : ∀ fin ∈ U', finCut T0 ≤ fin →
      A0 T0 k_split + max 228 (6 * (j + 1)) * hf T0 ≤ fin → max k l < fin := by
    intro fin hfinU hfc hfin_ge
    rw [max_lt_iff]
    have hlt_of : ∀ x ∈ U', qOf T0 k_split x < 6 * (j + 1) → x < fin := by
      intro x hxU hqx
      by_cases hfcx : finCut T0 ≤ x
      · have hxI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1
        have hxE : x ∉ I_edge T0 k_split := fun h => by have := (Finset.mem_Ico.mp h).2; omega
        have hfbx : fineBin T0 k_split x = qOf T0 k_split x :=
          (qOf_eq_fineBin_of_not_I_edge hT0_12 hA_lo hks_hi hxI.1 hxE).symm
        have hx_lt : x < A0 T0 k_split + (qOf T0 k_split x + 1) * hf T0 := by
          have hhf : 0 < hf T0 := by unfold hf; omega
          have := Nat.lt_mul_div_succ (x - A0 T0 k_split) hhf
          have hdiv : (x - A0 T0 k_split) / hf T0 = qOf T0 k_split x := hfbx
          rw [Nat.mul_comm, hdiv] at this
          have := A0_lt_A hT0_12 hA_lo hks_hi; omega
        have h1 : (qOf T0 k_split x + 1) * hf T0 ≤ max 228 (6 * (j + 1)) * hf T0 :=
          Nat.mul_le_mul_right _ (le_trans hqx (le_max_right _ _))
        omega
      · omega
    exact ⟨hlt_of k hkU (by dsimp only [i, j, cOf] at hij ⊢; omega),
           hlt_of l hlU (by dsimp only [j, cOf]; omega)⟩
  have hQ_lo : ∀ r : ℕ, (hr : r = 2 ∨ r = 3) →
      (1 / (1200 : ℝ)) ^ (r - 1) *
        (∑ t ∈ Finset.range 1000, polyQ_lo a_lo r (6 * (j + 1)) t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ))) -
        2 * 10 ^ (-6 : ℤ) ≤
      (1 / (T0 : ℝ)) ^ (r - 1) *
        ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ max k l < fin),
          (if k + l + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (r - 1) a_s (T - fin - k - l) else 0) := by
    intro r hr
    have hr' : r = 2 ∨ r = 3 ∨ r = 4 := by rcases hr with rfl | rfl <;> tauto
    have hlo := sum_fin_ordConv_lower hT0_20 hT_lo75 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hr' hcut_lo ha_lo_nn ha_lo_le ha_s_lo (s_tot := T - k - l)
    dsimp only at hlo; rw [hsum_fin_rw] at hlo
    have happrox := sum_poly_boxConv_approx_bspline (T0 := T0) (A0_val := A0 T0 k_split)
      (r := r) (M := r * 708 + 1) (s_target := T - k - l) (coeff := polyQ_lo a_lo r (6 * (j + 1)))
      (by omega) hr' (by rcases hr with rfl | rfl <;> omega)
      (fun t _ => polyQ_lo_nonneg (u0 := 6 * (j + 1)) ha_lo_nn t)
      (polyQ_lo_sum_le (u0 := 6 * (j + 1)) (by rcases hr with rfl | rfl <;> omega) ha_lo_nn ha_lo_le)
      hy_le1144 (by positivity) (hshift' r hr')
    have herr := approx_bspline_err_le hT0 hr' (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
    rw [one_mul] at herr
    have habs := (abs_le.mp happrox).1
    linarith only [hlo, habs, herr, h14]
  -- `l`-max term (`P_lo` when `38 ≤ j ∧ i < j`):
  have hPl_lo : ∀ r : ℕ, (hr : r = 2 ∨ r = 3) →
      (if 38 ≤ j ∧ i < j then
        (1 / (1200 : ℝ)) ^ (r - 1) *
          (∑ t ∈ Finset.range 1000, polyP a_lo r (6 * j) t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ)))
       else 0) - 2 * 10 ^ (-6 : ℤ) ≤
      (if finCut T0 ≤ l ∧ k < l ∧ k + l ≤ T then
        (1 / (T0 : ℝ)) ^ (r - 1) * ordConv (U'.filter (· < l)) r a_s (T - l - k)
       else 0) := by
    intro r hr
    by_cases hcond : 38 ≤ j ∧ i < j
    · rw [ite_eq_left hcond]
      have hqkl : qOf T0 k_split k < qOf T0 k_split l := by dsimp only [i, j, cOf] at hcond ⊢; omega
      have hkl : k < l := by
        by_contra hge; push Not at hge
        have := qOf_mono hT0_12 hA_lo hks_lo hks_hi hlI.1 hge; omega
      have h228l : 228 ≤ qOf T0 k_split l := by dsimp only [j, cOf] at hcond ⊢; omega
      have hfcl : finCut T0 ≤ l := (finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hlI.1).mpr h228l
      rw [ite_eq_left ⟨hfcl, hkl, hklT⟩, hTkl_eq]
      have hlE : l ∉ I_edge T0 k_split := fun h => by have := (Finset.mem_Ico.mp h).2; omega
      have hfb_l : fineBin T0 k_split l = qOf T0 k_split l :=
        (qOf_eq_fineBin_of_not_I_edge hT0_12 hA_lo hks_hi hlI.1 hlE).symm
      have hl_ge : A0 T0 k_split + (6 * j) * hf T0 ≤ l := by
        have h1 := Nat.div_mul_le_self (l - A0 T0 k_split) (hf T0)
        have hdiv : (l - A0 T0 k_split) / hf T0 = qOf T0 k_split l := hfb_l
        rw [hdiv] at h1
        have h2 : 6 * j ≤ qOf T0 k_split l := by dsimp only [j, cOf]; omega
        have h3 : (6 * j) * hf T0 ≤ qOf T0 k_split l * hf T0 := Nat.mul_le_mul_right _ h2
        have := A0_lt_A hT0_12 hA_lo hks_hi; omega
      have hr' : r = 2 ∨ r = 3 ∨ r = 4 := by rcases hr with rfl | rfl <;> tauto
      have hlo := ordConv_lower_of_gridPref hT0_20 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
        hr' (by omega) hl_ge ha_lo_nn ha_lo_le ha_s_lo (s := T - k - l)
      dsimp only at hlo
      have hap := (abs_le.mp (hP_approx a_lo r (6 * j) hr (by omega) ha_lo_nn ha_lo_le)).1
      linarith only [hlo, hap, h12]
    · rw [ite_eq_right hcond]
      have hnn : 0 ≤ if finCut T0 ≤ l ∧ k < l ∧ k + l ≤ T then
          (1 / (T0 : ℝ)) ^ (r - 1) * ordConv (U'.filter (· < l)) r a_s (T - l - k) else 0 := by
        split_ifs
        · exact mul_nonneg (by positivity) (hord_nn _ _ _ (Finset.filter_subset _ _))
        · exact le_refl 0
      norm_num at hnn ⊢; linarith
  have hk_nn : 0 ≤ if finCut T0 ≤ k ∧ l < k ∧ k + l ≤ T then
      (3 / 6 : ℝ) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < k)) 2 a_s (T - k - l) +
      (4 / 24 : ℝ) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < k)) 3 a_s (T - k - l) else 0 := by
    split_ifs
    · exact add_nonneg (mul_nonneg (by positivity) (hord_nn _ _ _ (Finset.filter_subset _ _)))
        (mul_nonneg (by positivity) (hord_nn _ _ _ (Finset.filter_subset _ _)))
    · exact le_refl 0
  have hQ2 := hQ_lo 2 (Or.inl rfl)
  have hQ3 := hQ_lo 3 (Or.inr rfl)
  have hP2 := hPl_lo 2 (Or.inl rfl)
  have hP3 := hPl_lo 3 (Or.inr rfl)
  simp only [Nat.reduceSub, pow_one] at hQ2 hQ3 hP2 hP3
  -- Expand `H34_actual` and `H34_bspline (polyG2_lo) (polyG3_lo)` linearly.
  unfold H34_actual H34_bspline polyG2_lo polyG3_lo
  rw [hflt_max]
  have hfin_split :
      ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ max k l < fin),
        (if k + l + fin ≤ T then
          a_s fin * ((6 / 6 : ℝ) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < fin)) 1 a_s (T - fin - k - l) +
            (12 / 24 : ℝ) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < fin)) 2 a_s (T - fin - k - l))
         else 0) =
      (6 / 6 : ℝ) * ((1 / (T0 : ℝ)) *
        ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ max k l < fin),
          if k + l + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) 1 a_s (T - fin - k - l) else 0) +
      (12 / 24 : ℝ) * ((1 / (T0 : ℝ)) ^ 2 *
        ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ max k l < fin),
          if k + l + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) 2 a_s (T - fin - k - l) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun fin _ => by split_ifs <;> ring
  rw [hfin_split]
  have hG2_split :
      ∑ t ∈ Finset.range 1000,
        ((if 38 ≤ j ∧ i < j then 3 * polyP a_lo 2 (6 * j) t else 0) + 6 * polyQ_lo a_lo 2 (6 * (j + 1)) t) *
          cardinalBSpline 2 (y - 144 - (t : ℝ)) =
      3 * (if 38 ≤ j ∧ i < j then
        ∑ t ∈ Finset.range 1000, polyP a_lo 2 (6 * j) t * cardinalBSpline 2 (y - 144 - (t : ℝ)) else 0) +
      6 * ∑ t ∈ Finset.range 1000, polyQ_lo a_lo 2 (6 * (j + 1)) t * cardinalBSpline 2 (y - 144 - (t : ℝ)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · split_ifs
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      · simp
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hG3_split :
      ∑ t ∈ Finset.range 1000,
        ((if 38 ≤ j ∧ i < j then 4 * polyP a_lo 3 (6 * j) t else 0) + 12 * polyQ_lo a_lo 3 (6 * (j + 1)) t) *
          cardinalBSpline 3 (y - 216 - (t : ℝ)) =
      4 * (if 38 ≤ j ∧ i < j then
        ∑ t ∈ Finset.range 1000, polyP a_lo 3 (6 * j) t * cardinalBSpline 3 (y - 216 - (t : ℝ)) else 0) +
      12 * ∑ t ∈ Finset.range 1000, polyQ_lo a_lo 3 (6 * (j + 1)) t * cardinalBSpline 3 (y - 216 - (t : ℝ)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · split_ifs
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      · simp
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hG2_split, hG3_split]
  have hl_split :
      (if finCut T0 ≤ l ∧ k < l ∧ k + l ≤ T then
        (3 / 6 : ℝ) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < l)) 2 a_s (T - l - k) +
        (4 / 24 : ℝ) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < l)) 3 a_s (T - l - k) else 0) =
      (3 / 6 : ℝ) * (if finCut T0 ≤ l ∧ k < l ∧ k + l ≤ T then
        (1 / (T0 : ℝ)) * ordConv (U'.filter (· < l)) 2 a_s (T - l - k) else 0) +
      (4 / 24 : ℝ) * (if finCut T0 ≤ l ∧ k < l ∧ k + l ≤ T then
        (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < l)) 3 a_s (T - l - k) else 0) := by
    split_ifs <;> ring
  rw [hl_split]
  have h144 : (72 : ℝ) * ((2 : ℕ) : ℝ) = 144 := by norm_num
  have h216 : (72 : ℝ) * ((3 : ℕ) : ℝ) = 216 := by norm_num
  rw [h144] at hQ2 hP2; rw [h216] at hQ3 hP3
  have hP2' : (1 / 1200 : ℝ) * (if 38 ≤ j ∧ i < j then
      ∑ t ∈ Finset.range 1000, polyP a_lo 2 (6 * j) t * cardinalBSpline 2 (y - 144 - (t : ℝ)) else 0) -
      (1 / 500000 : ℝ) ≤
      (if finCut T0 ≤ l ∧ k < l ∧ k + l ≤ T then
        (1 / (T0 : ℝ)) * ordConv (U'.filter (· < l)) 2 a_s (T - l - k) else 0) := by
    have h1 : (2 : ℝ) * 10 ^ (-6 : ℤ) = 1 / 500000 := by norm_num
    rw [h1] at hP2; by_cases hc : 38 ≤ j ∧ i < j <;> simp only [hc, ↓reduceIte, mul_zero] at hP2 ⊢ <;> exact hP2
  have hP3' : (1 / 1200 : ℝ) ^ 2 * (if 38 ≤ j ∧ i < j then
      ∑ t ∈ Finset.range 1000, polyP a_lo 3 (6 * j) t * cardinalBSpline 3 (y - 216 - (t : ℝ)) else 0) -
      (1 / 500000 : ℝ) ≤
      (if finCut T0 ≤ l ∧ k < l ∧ k + l ≤ T then
        (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < l)) 3 a_s (T - l - k) else 0) := by
    have h1 : (2 : ℝ) * 10 ^ (-6 : ℤ) = 1 / 500000 := by norm_num
    rw [h1] at hP3; by_cases hc : 38 ≤ j ∧ i < j <;> simp only [hc, ↓reduceIte, mul_zero] at hP3 ⊢ <;> exact hP3
  have h26 : (2 : ℝ) * 10 ^ (-6 : ℤ) = 1 / 500000 := by norm_num
  rw [h26] at hQ2 hQ3
  linarith only [hk_nn, hQ2, hQ3, hP2', hP3']

private lemma H34_actual_upper_of_le {T0 T A B k_split k l : ℕ}
    {a_s a_hi : ℕ → ℝ} {y : ℝ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A)
    (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (ha_hi_nn : ∀ q < 708, 0 ≤ a_hi q) (ha_hi_le : ∀ q < 708, a_hi q ≤ 35)
    (ha_s_nn : ∀ x ∈ U_good T0 T A B k_split, 0 ≤ a_s x)
    (ha_s_hi : ∀ x ∈ U_good T0 T A B k_split, a_s x ≤ a_hi (qOf T0 k_split x))
    (hkU : k ∈ U_good T0 T A B k_split) (hlU : l ∈ U_good T0 T A B k_split)
    (hij : cOf T0 k_split k ≤ cOf T0 k_split l)
    (hklT : k + l ≤ T) (hy_le1144 : y ≤ 1144)
    (hshift : ∀ r : ℕ, r = 2 ∨ r = 3 ∨ r = 4 →
      |((T - k - l : ℕ) : ℝ) / (hf T0 : ℝ) - (r : ℝ) * (A0 T0 k_split : ℝ) / (hf T0 : ℝ) -
        (y - 72 * (r : ℝ))| ≤ (3 * 10 ^ 7 : ℝ) / (T0 : ℝ)) :
    let i := cOf T0 k_split k
    let j := cOf T0 k_split l
    H34_actual T0 T (U_good T0 T A B k_split) a_s k l ≤
      H34_bspline (polyG2_hi a_hi i j) (polyG3_hi a_hi i j) y + (1 / 10000 : ℝ) := by
  intro i j
  set U' := U_good T0 T A B k_split
  have hT0_20 : 10 ^ 20 ≤ T0 := by omega
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hlI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hlU).1
  have hi_lt : i < 118 := cOf_lt_118 hT0_12 hB_hi hks_lo hkI.2
  have hj_lt : j < 118 := cOf_lt_118 hT0_12 hB_hi hks_lo hlI.2
  have hTkl_eq : T - l - k = T - k - l := by omega
  have hshift' : ∀ r : ℕ, r = 2 ∨ r = 3 ∨ r = 4 →
      |(((T - k - l : ℕ) : ℝ) - (r : ℝ) * (A0 T0 k_split : ℝ)) / (hf T0 : ℝ) -
        (y - 72 * (r : ℝ))| ≤ (3 * 10 ^ 7 : ℝ) / (T0 : ℝ) := by
    intro r hr
    have h := hshift r hr
    rwa [← sub_div] at h
  have hP_approx : ∀ (a : ℕ → ℝ) (r u : ℕ), (r = 2 ∨ r = 3) → u ≤ 708 →
      (∀ q < 708, 0 ≤ a q) → (∀ q < 708, a q ≤ 35) →
      |(1 / (T0 : ℝ)) ^ (r - 1) *
          discreteConv r (A0 T0 k_split) (hf T0) u (binPiecewise (A0 T0 k_split) (hf T0) u a) (T - k - l) -
        (1 / (1200 : ℝ)) ^ (r - 1) *
          (∑ t ∈ Finset.range 1000, polyP a r u t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ)))| ≤
        10 ^ (-6 : ℤ) := fun a r u hr hu ha0 ha35 =>
    H34_polyP_approx hT0 hr hu ha0 ha35 hy_le1144 (hshift' r (by rcases hr with rfl | rfl <;> tauto))
  have h12 : (10 ^ 12 : ℝ) / (T0 : ℝ) ≤ 10 ^ (-6 : ℤ) := by
    rw [div_le_iff₀ hT0_pos]; have : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
    norm_num; linarith
  have h14 : (10 ^ 14 : ℝ) / (T0 : ℝ) ≤ 10 ^ (-6 : ℤ) := by
    rw [div_le_iff₀ hT0_pos]; have : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
    norm_num; linarith
  have hflt_max : U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ k < fin ∧ l < fin) =
      U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ max k l < fin) := by
    ext fin; simp only [Finset.mem_filter, max_lt_iff]
  have hsum_fin_rw : ∀ m : ℕ,
      ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ max k l < fin),
        (if fin ≤ T - k - l then a_s fin * ordConv (U'.filter (· < fin)) m a_s (T - k - l - fin) else 0) =
      ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ max k l < fin),
        (if k + l + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) m a_s (T - fin - k - l) else 0) :=
    fun m => Finset.sum_congr rfl fun fin _ => by
      have h1 : fin ≤ T - k - l ↔ k + l + fin ≤ T := by omega
      have h2 : T - k - l - fin = T - fin - k - l := by omega
      simp only [h1, h2]

  have hcut_lo : ∀ fin ∈ U', finCut T0 ≤ fin → max k l < fin → max 228 (6 * j) ≤ fineBin T0 k_split fin := by
    intro fin hfinU hfc hml
    have hfinI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hfinU).1
    have hfinE : fin ∉ I_edge T0 k_split := fun h => by have := (Finset.mem_Ico.mp h).2; omega
    have hfb_fin := qOf_eq_fineBin_of_not_I_edge hT0_12 hA_lo hks_hi hfinI.1 hfinE
    have hge228 := (finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hfinI.1).mp hfc
    have hmono : qOf T0 k_split l ≤ qOf T0 k_split fin :=
      qOf_mono hT0_12 hA_lo hks_lo hks_hi hlI.1 (lt_of_le_of_lt (le_max_right _ _) hml).le
    have h6j : 6 * j ≤ qOf T0 k_split l := by dsimp only [j, cOf]; omega
    rw [hfb_fin] at hge228 hmono
    exact max_le hge228 (le_trans h6j hmono)
  have hQ_hi : ∀ r : ℕ, (hr : r = 2 ∨ r = 3) →
      (1 / (T0 : ℝ)) ^ (r - 1) *
        ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ max k l < fin),
          (if k + l + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) (r - 1) a_s (T - fin - k - l) else 0) ≤
      (1 / (1200 : ℝ)) ^ (r - 1) *
        (∑ t ∈ Finset.range 1000, polyQ_hi a_hi r (6 * j) t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ))) +
        2 * 10 ^ (-6 : ℤ) := by
    intro r hr
    have hr' : r = 2 ∨ r = 3 ∨ r = 4 := by rcases hr with rfl | rfl <;> tauto
    have hhi := sum_fin_ordConv_upper hT0_20 hA_lo hB_hi hks_lo hks_hi
      hr' hcut_lo ha_s_nn ha_s_hi ha_hi_nn ha_hi_le (s_tot := T - k - l)
    dsimp only at hhi; rw [hsum_fin_rw] at hhi
    have happrox := sum_poly_boxConv_approx_bspline (T0 := T0) (A0_val := A0 T0 k_split)
      (r := r) (M := r * 708 + 1) (s_target := T - k - l) (coeff := polyQ_hi a_hi r (6 * j))
      (by omega) hr' (by rcases hr with rfl | rfl <;> omega)
      (fun t _ => polyQ_hi_nonneg (u0 := 6 * j) ha_hi_nn t)
      (polyQ_hi_sum_le (u0 := 6 * j) (by rcases hr with rfl | rfl <;> omega) ha_hi_nn ha_hi_le)
      hy_le1144 (by positivity) (hshift' r hr')
    have herr := approx_bspline_err_le hT0 hr' (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
    rw [one_mul] at herr
    have habs := (abs_le.mp happrox).2
    linarith only [hhi, habs, herr, h14]
  -- Upper bound on `k`-max + `l`-max terms:
  have hP_one_hi : ∀ (x : ℕ) (hxU : x ∈ U') (cx : ℕ), cx = cOf T0 k_split x →
      ∀ r : ℕ, (hr : r = 2 ∨ r = 3) → finCut T0 ≤ x →
      (1 / (T0 : ℝ)) ^ (r - 1) * ordConv (U'.filter (· < x)) r a_s (T - k - l) ≤
      (1 / (1200 : ℝ)) ^ (r - 1) *
        (∑ t ∈ Finset.range 1000, polyP a_hi r (6 * (cx + 1)) t *
          cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ))) + 2 * 10 ^ (-6 : ℤ) := by
    intro x hxU cx hcx r hr hfcx
    have hxI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1
    have hcx_lt : cx < 118 := hcx ▸ cOf_lt_118 hT0_12 hB_hi hks_lo hxI.2
    have hxE : x ∉ I_edge T0 k_split := fun h => by have := (Finset.mem_Ico.mp h).2; omega
    have hfb_x : fineBin T0 k_split x = qOf T0 k_split x :=
      (qOf_eq_fineBin_of_not_I_edge hT0_12 hA_lo hks_hi hxI.1 hxE).symm
    have hx_le : x ≤ A0 T0 k_split + (6 * (cx + 1)) * hf T0 := by
      have hhf : 0 < hf T0 := by unfold hf; omega
      have h1 := Nat.lt_mul_div_succ (x - A0 T0 k_split) hhf
      have hdiv : (x - A0 T0 k_split) / hf T0 = qOf T0 k_split x := hfb_x
      rw [Nat.mul_comm, hdiv] at h1
      have h2 : qOf T0 k_split x + 1 ≤ 6 * (cx + 1) := by rw [hcx]; unfold cOf; omega
      have h3 : (qOf T0 k_split x + 1) * hf T0 ≤ (6 * (cx + 1)) * hf T0 := Nat.mul_le_mul_right _ h2
      have := A0_lt_A hT0_12 hA_lo hks_hi; omega
    have hr' : r = 2 ∨ r = 3 ∨ r = 4 := by rcases hr with rfl | rfl <;> tauto
    have hhi := ordConv_upper_of_gridPref hT0_20 hA_lo hB_hi hks_lo hks_hi
      hr' (by omega) hx_le ha_s_nn ha_s_hi ha_hi_nn ha_hi_le (s := T - k - l)
    dsimp only at hhi
    have hap := (abs_le.mp (hP_approx a_hi r (6 * (cx + 1)) hr (by omega) ha_hi_nn ha_hi_le)).2
    linarith only [hhi, hap, h12]
  have hP_sum_hi : ∀ r : ℕ, (hr : r = 2 ∨ r = 3) →
      (if finCut T0 ≤ k ∧ l < k ∧ k + l ≤ T then
        (1 / (T0 : ℝ)) ^ (r - 1) * ordConv (U'.filter (· < k)) r a_s (T - k - l) else 0) +
      (if finCut T0 ≤ l ∧ k < l ∧ k + l ≤ T then
        (1 / (T0 : ℝ)) ^ (r - 1) * ordConv (U'.filter (· < l)) r a_s (T - l - k) else 0) ≤
      (1 / (1200 : ℝ)) ^ (r - 1) *
        (if 38 ≤ i ∧ j = i then
          (∑ t ∈ Finset.range 1000, polyP a_hi r (6 * (i + 1)) t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ))) +
          (∑ t ∈ Finset.range 1000, polyP a_hi r (6 * (j + 1)) t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ)))
         else if 38 ≤ j then
          ∑ t ∈ Finset.range 1000, polyP a_hi r (6 * (j + 1)) t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ))
         else 0) + 4 * 10 ^ (-6 : ℤ) := by
    intro r hr
    have hr' : r = 2 ∨ r = 3 ∨ r = 4 := by rcases hr with rfl | rfl <;> tauto
    have hbsp_nn : ∀ u, u ≤ 708 → 0 ≤ ∑ t ∈ Finset.range 1000,
        polyP a_hi r u t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ)) := fun u hu =>
      Finset.sum_nonneg fun t _ => mul_nonneg (polyP_nonneg (fun q hq => ha_hi_nn q (by omega)) t)
        (cardinalBSpline_nonneg hr' _)
    rw [hTkl_eq]
    by_cases hcond1 : 38 ≤ i ∧ j = i
    · rw [ite_eq_left hcond1]
      have h1 : (if finCut T0 ≤ k ∧ l < k ∧ k + l ≤ T then
          (1 / (T0 : ℝ)) ^ (r - 1) * ordConv (U'.filter (· < k)) r a_s (T - k - l) else 0) ≤
          (1 / (1200 : ℝ)) ^ (r - 1) * (∑ t ∈ Finset.range 1000,
            polyP a_hi r (6 * (i + 1)) t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ))) + 2 * 10 ^ (-6 : ℤ) := by
        split_ifs with h
        · exact hP_one_hi k hkU i rfl r hr h.1
        · exact add_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (hbsp_nn (6 * (i + 1)) (by omega))) (by norm_num)
      have h2 : (if finCut T0 ≤ l ∧ k < l ∧ k + l ≤ T then
          (1 / (T0 : ℝ)) ^ (r - 1) * ordConv (U'.filter (· < l)) r a_s (T - k - l) else 0) ≤
          (1 / (1200 : ℝ)) ^ (r - 1) * (∑ t ∈ Finset.range 1000,
            polyP a_hi r (6 * (j + 1)) t * cardinalBSpline r (y - 72 * (r : ℝ) - (t : ℝ))) + 2 * 10 ^ (-6 : ℤ) := by
        split_ifs with h
        · exact hP_one_hi l hlU j rfl r hr h.1
        · exact add_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (hbsp_nn (6 * (j + 1)) (by omega))) (by norm_num)
      rw [mul_add]; linarith only [h1, h2]
    · rw [ite_eq_right hcond1]
      by_cases hcond2 : 38 ≤ j
      · rw [ite_eq_left hcond2]
        -- Here `i < j`, so `qOf k < qOf l`, hence `k < l`, hence `¬ (l < k)`!
        have hnot_lk : ¬ (l < k) := by
          intro hlk
          have hmono := qOf_mono hT0_12 hA_lo hks_lo hks_hi hlI.1 hlk.le
          have hilt : i < j := by omega
          dsimp only [i, j, cOf] at hilt; omega
        rw [ite_eq_right (fun h => hnot_lk h.2.1), zero_add]
        split_ifs with h
        · have h1 := hP_one_hi l hlU j rfl r hr h.1
          have h2 : (2 : ℝ) * 10 ^ (-6 : ℤ) ≤ 4 * 10 ^ (-6 : ℤ) := by norm_num
          linarith only [h1, h2]
        · exact add_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (hbsp_nn (6 * (j + 1)) (by omega))) (by norm_num)
      · rw [ite_eq_right hcond2]
        -- Neither `k` nor `l` has `finCut ≤ x`, since `i ≤ j < 38` → `qOf k, qOf l < 228`!
        have hnotk : ¬ (finCut T0 ≤ k) := fun h => by
          have := (finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hkI.1).mp h
          dsimp only [i, j, cOf] at hij hcond2; omega
        have hnotl : ¬ (finCut T0 ≤ l) := fun h => by
          have := (finCut_le_iff_qOf hT0_12 hA_lo hks_lo hks_hi hlI.1).mp h
          dsimp only [j, cOf] at hcond2; omega
        rw [ite_eq_right (fun h => hnotk h.1), ite_eq_right (fun h => hnotl h.1)]; norm_num
  have hQ2 := hQ_hi 2 (Or.inl rfl)
  have hQ3 := hQ_hi 3 (Or.inr rfl)
  have hP2 := hP_sum_hi 2 (Or.inl rfl)
  have hP3 := hP_sum_hi 3 (Or.inr rfl)
  simp only [Nat.reduceSub, pow_one] at hQ2 hQ3 hP2 hP3
  unfold H34_actual H34_bspline polyG2_hi polyG3_hi
  rw [hflt_max]
  have hfin_split :
      ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ max k l < fin),
        (if k + l + fin ≤ T then
          a_s fin * ((6 / 6 : ℝ) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < fin)) 1 a_s (T - fin - k - l) +
            (12 / 24 : ℝ) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < fin)) 2 a_s (T - fin - k - l))
         else 0) =
      (6 / 6 : ℝ) * ((1 / (T0 : ℝ)) *
        ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ max k l < fin),
          if k + l + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) 1 a_s (T - fin - k - l) else 0) +
      (12 / 24 : ℝ) * ((1 / (T0 : ℝ)) ^ 2 *
        ∑ fin ∈ U'.filter (fun fin => finCut T0 ≤ fin ∧ fin ≤ T ∧ max k l < fin),
          if k + l + fin ≤ T then a_s fin * ordConv (U'.filter (· < fin)) 2 a_s (T - fin - k - l) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun fin _ => by split_ifs <;> ring
  rw [hfin_split]
  have hG2_split :
      ∑ t ∈ Finset.range 1000,
        ((if 38 ≤ i ∧ j = i then 3 * polyP a_hi 2 (6 * (i + 1)) t + 3 * polyP a_hi 2 (6 * (j + 1)) t
          else if 38 ≤ j then 3 * polyP a_hi 2 (6 * (j + 1)) t else 0) +
          6 * polyQ_hi a_hi 2 (6 * j) t) * cardinalBSpline 2 (y - 144 - (t : ℝ)) =
      3 * (if 38 ≤ i ∧ j = i then
        (∑ t ∈ Finset.range 1000, polyP a_hi 2 (6 * (i + 1)) t * cardinalBSpline 2 (y - 144 - (t : ℝ))) +
        (∑ t ∈ Finset.range 1000, polyP a_hi 2 (6 * (j + 1)) t * cardinalBSpline 2 (y - 144 - (t : ℝ)))
       else if 38 ≤ j then
        ∑ t ∈ Finset.range 1000, polyP a_hi 2 (6 * (j + 1)) t * cardinalBSpline 2 (y - 144 - (t : ℝ))
       else 0) +
      6 * ∑ t ∈ Finset.range 1000, polyQ_hi a_hi 2 (6 * j) t * cardinalBSpline 2 (y - 144 - (t : ℝ)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · split_ifs
      · simp_rw [add_mul]; rw [Finset.sum_add_distrib, mul_add (3 : ℝ), Finset.mul_sum, Finset.mul_sum]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) (Finset.sum_congr rfl fun _ _ => by ring)
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      · simp
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hG3_split :
      ∑ t ∈ Finset.range 1000,
        ((if 38 ≤ i ∧ j = i then 4 * polyP a_hi 3 (6 * (i + 1)) t + 4 * polyP a_hi 3 (6 * (j + 1)) t
          else if 38 ≤ j then 4 * polyP a_hi 3 (6 * (j + 1)) t else 0) +
          12 * polyQ_hi a_hi 3 (6 * j) t) * cardinalBSpline 3 (y - 216 - (t : ℝ)) =
      4 * (if 38 ≤ i ∧ j = i then
        (∑ t ∈ Finset.range 1000, polyP a_hi 3 (6 * (i + 1)) t * cardinalBSpline 3 (y - 216 - (t : ℝ))) +
        (∑ t ∈ Finset.range 1000, polyP a_hi 3 (6 * (j + 1)) t * cardinalBSpline 3 (y - 216 - (t : ℝ)))
       else if 38 ≤ j then
        ∑ t ∈ Finset.range 1000, polyP a_hi 3 (6 * (j + 1)) t * cardinalBSpline 3 (y - 216 - (t : ℝ))
       else 0) +
      12 * ∑ t ∈ Finset.range 1000, polyQ_hi a_hi 3 (6 * j) t * cardinalBSpline 3 (y - 216 - (t : ℝ)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · split_ifs
      · simp_rw [add_mul]; rw [Finset.sum_add_distrib, mul_add (4 : ℝ), Finset.mul_sum, Finset.mul_sum]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) (Finset.sum_congr rfl fun _ _ => by ring)
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      · simp
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hG2_split, hG3_split]
  have hkl_split :
      (if finCut T0 ≤ k ∧ l < k ∧ k + l ≤ T then
        (3 / 6 : ℝ) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < k)) 2 a_s (T - k - l) +
        (4 / 24 : ℝ) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < k)) 3 a_s (T - k - l) else 0) +
      (if finCut T0 ≤ l ∧ k < l ∧ k + l ≤ T then
        (3 / 6 : ℝ) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < l)) 2 a_s (T - l - k) +
        (4 / 24 : ℝ) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < l)) 3 a_s (T - l - k) else 0) =
      (3 / 6 : ℝ) *
        ((if finCut T0 ≤ k ∧ l < k ∧ k + l ≤ T then (1 / (T0 : ℝ)) * ordConv (U'.filter (· < k)) 2 a_s (T - k - l) else 0) +
         (if finCut T0 ≤ l ∧ k < l ∧ k + l ≤ T then (1 / (T0 : ℝ)) * ordConv (U'.filter (· < l)) 2 a_s (T - l - k) else 0)) +
      (4 / 24 : ℝ) *
        ((if finCut T0 ≤ k ∧ l < k ∧ k + l ≤ T then (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < k)) 3 a_s (T - k - l) else 0) +
         (if finCut T0 ≤ l ∧ k < l ∧ k + l ≤ T then (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < l)) 3 a_s (T - l - k) else 0)) := by
    split_ifs <;> ring
  rw [hkl_split]
  have h144 : (72 : ℝ) * ((2 : ℕ) : ℝ) = 144 := by norm_num
  have h216 : (72 : ℝ) * ((3 : ℕ) : ℝ) = 216 := by norm_num
  have h26 : (2 : ℝ) * 10 ^ (-6 : ℤ) = 1 / 500000 := by norm_num
  have h46 : (4 : ℝ) * 10 ^ (-6 : ℤ) = 1 / 250000 := by norm_num
  rw [h144] at hQ2 hP2; rw [h216] at hQ3 hP3
  rw [h26] at hQ2 hQ3; rw [h46] at hP2 hP3
  linarith only [hQ2, hQ3, hP2, hP3]

/-- Master `H34_actual` enclosure for any `k, l ∈ U_good` with `i = cOf k ≤ j = cOf l`:
there exists `y ∈ [xlo / 16, xhi / 16]` such that
`H34_bspline (polyG2_lo a_lo i j) (polyG3_lo a_lo i j) y - 1e-4 ≤ H34_actual k l ≤ H34_bspline (polyG2_hi a_hi i j) (polyG3_hi a_hi i j) y + 1e-4`. -/
theorem H34_actual_bounds {T0 T A B k_split tL_num tR_num k l : ℕ}
    {a_s a_lo a_hi : ℕ → ℝ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ tR_num * T0)
    (htL_lo : 4800 ≤ tL_num) (ht_le : tL_num ≤ tR_num) (htR_hi : tR_num ≤ 6408)
    (ha_lo_nn : ∀ q < 708, 0 ≤ a_lo q) (ha_lo_le : ∀ q < 708, a_lo q ≤ 35)
    (ha_hi_nn : ∀ q < 708, 0 ≤ a_hi q) (ha_hi_le : ∀ q < 708, a_hi q ≤ 35)
    (ha_s_lo : ∀ x ∈ U_good T0 T A B k_split, a_lo (qOf T0 k_split x) ≤ a_s x)
    (ha_s_hi : ∀ x ∈ U_good T0 T A B k_split, a_s x ≤ a_hi (qOf T0 k_split x))
    (hkU : k ∈ U_good T0 T A B k_split) (hlU : l ∈ U_good T0 T A B k_split)
    (hij : cOf T0 k_split k ≤ cOf T0 k_split l) :
    let i := cOf T0 k_split k
    let j := cOf T0 k_split l
    let xlo : ℤ := 3 * (tL_num : ℤ) - 16 * (144 + 6 * ((i : ℤ) + 1) + 6 * ((j : ℤ) + 1))
    let xhi : ℤ := 3 * (tR_num : ℤ) - 16 * (144 + 6 * (i : ℤ) + 6 * (j : ℤ))
    ∃ y : ℝ, (xlo : ℝ) / 16 ≤ y ∧ y ≤ (xhi : ℝ) / 16 ∧
      H34_bspline (polyG2_lo a_lo i j) (polyG3_lo a_lo i j) y - (1 / 10000 : ℝ) ≤
        H34_actual T0 T (U_good T0 T A B k_split) a_s k l ∧
      H34_actual T0 T (U_good T0 T A B k_split) a_s k l ≤
        H34_bspline (polyG2_hi a_hi i j) (polyG3_hi a_hi i j) y + (1 / 10000 : ℝ) := by
  intro i j xlo xhi
  set U' := U_good T0 T A B k_split
  have hT0_20 : 10 ^ 20 ≤ T0 := by omega
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_lo75 : 75 * T0 / 100 ≤ T := by
    have := le_trans (Nat.mul_le_mul_right T0 htL_lo) hT_lo; omega
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hlI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hlU).1
  have hqk_lt : qOf T0 k_split k < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hkI.2
  have hql_lt : qOf T0 k_split l < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hlI.2
  have hi_lt : i < 118 := cOf_lt_118 hT0_12 hB_hi hks_lo hkI.2
  have hj_lt : j < 118 := cOf_lt_118 hT0_12 hB_hi hks_lo hlI.2
  have ha_s_nn : ∀ x ∈ U', 0 ≤ a_s x := fun x hx =>
    le_trans (ha_lo_nn _ (qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2))
      (ha_s_lo x hx)
  have hxlo_le_xhi : (xlo : ℝ) / 16 ≤ (xhi : ℝ) / 16 := by
    have : xlo ≤ xhi := by dsimp only [xlo, xhi]; omega
    have : (xlo : ℝ) ≤ (xhi : ℝ) := by exact_mod_cast this
    linarith
  have hk19 := qOf_int_19200_bounds hT0_12 hA_lo hB_hi hks_lo hks_hi hkI.1 hkI.2
  have hl19 := qOf_int_19200_bounds hT0_12 hA_lo hB_hi hks_lo hks_hi hlI.1 hlI.2
  have hTlo_z : 3 * (tL_num : ℝ) * (T0 : ℝ) ≤ 19200 * (T : ℝ) := by
    have : (tL_num : ℝ) * (T0 : ℝ) ≤ 6400 * (T : ℝ) := by exact_mod_cast hT_lo
    linarith
  have hThi_z : 19200 * (T : ℝ) ≤ 3 * (tR_num : ℝ) * (T0 : ℝ) := by
    have : 6400 * (T : ℝ) ≤ (tR_num : ℝ) * (T0 : ℝ) := by exact_mod_cast hT_hi
    linarith
  -- Coarse-bin `19200`-sandwich for `k + l`.
  have hkl1 : 16 * (144 + 6 * (i : ℝ) + 6 * (j : ℝ)) * (T0 : ℝ) - 30 * 10 ^ 6 ≤ 19200 * ((k : ℝ) + (l : ℝ)) := by
    have hq1 : 6 * i ≤ qOf T0 k_split k := by dsimp only [i, cOf]; omega
    have hq2 : 6 * j ≤ qOf T0 k_split l := by dsimp only [j, cOf]; omega
    have hk1' : 16 * (72 + (qOf T0 k_split k : ℝ)) * (T0 : ℝ) - 15 * 10 ^ 6 ≤ 19200 * (k : ℝ) := by
      exact_mod_cast hk19.1
    have hl1' : 16 * (72 + (qOf T0 k_split l : ℝ)) * (T0 : ℝ) - 15 * 10 ^ 6 ≤ 19200 * (l : ℝ) := by
      exact_mod_cast hl19.1
    have hq1R : 6 * (i : ℝ) ≤ (qOf T0 k_split k : ℝ) := by exact_mod_cast hq1
    have hq2R : 6 * (j : ℝ) ≤ (qOf T0 k_split l : ℝ) := by exact_mod_cast hq2
    nlinarith only [hk1', hl1', hq1R, hq2R, hT0_pos]
  have hkl2 : 19200 * ((k : ℝ) + (l : ℝ)) ≤
      16 * (144 + 6 * ((i : ℝ) + 1) + 6 * ((j : ℝ) + 1)) * (T0 : ℝ) + 30 * 10 ^ 6 := by
    have hq1 : qOf T0 k_split k + 1 ≤ 6 * (i + 1) := by dsimp only [i, cOf]; omega
    have hq2 : qOf T0 k_split l + 1 ≤ 6 * (j + 1) := by dsimp only [j, cOf]; omega
    have hk2' : 19200 * (k : ℝ) ≤ 16 * (72 + (qOf T0 k_split k : ℝ) + 1) * (T0 : ℝ) + 15 * 10 ^ 6 := by
      have : 19200 * (k : ℝ) ≤ 16 * (73 + (qOf T0 k_split k : ℝ)) * (T0 : ℝ) + 15 * 10 ^ 6 := by exact_mod_cast hk19.2
      linarith
    have hl2' : 19200 * (l : ℝ) ≤ 16 * (72 + (qOf T0 k_split l : ℝ) + 1) * (T0 : ℝ) + 15 * 10 ^ 6 := by
      have : 19200 * (l : ℝ) ≤ 16 * (73 + (qOf T0 k_split l : ℝ)) * (T0 : ℝ) + 15 * 10 ^ 6 := by exact_mod_cast hl19.2
      linarith
    have hq1R : (qOf T0 k_split k : ℝ) + 1 ≤ 6 * ((i : ℝ) + 1) := by exact_mod_cast hq1
    have hq2R : (qOf T0 k_split l : ℝ) + 1 ≤ 6 * ((j : ℝ) + 1) := by exact_mod_cast hq2
    nlinarith only [hk2', hl2', hq1R, hq2R, hT0_pos]
  -- Case split on `k + l ≤ T`: when `T < k + l`, `H34_actual = 0` and `xlo / 16 ≤ 1 < 144` so `H34_bspline = 0`!
  by_cases hklT : k + l ≤ T
  · set y0 : ℝ := (1200 * ((T - k - l : ℕ) : ℝ)) / (T0 : ℝ)
    set y : ℝ := max ((xlo : ℝ) / 16) (min ((xhi : ℝ) / 16) y0)
    have hy_lo : (xlo : ℝ) / 16 ≤ y := le_max_left _ _
    have hy_hi : y ≤ (xhi : ℝ) / 16 := max_le hxlo_le_xhi (min_le_left _ _)
    have hy_le1144 : y ≤ 1144 := by
      have hxhi_le : (xhi : ℝ) ≤ 18072 := by
        have : xhi ≤ 18072 := by dsimp only [xhi]; omega
        exact_mod_cast this
      linarith
    have hsub_cast : ((T - k - l : ℕ) : ℝ) = (T : ℝ) - ((k : ℝ) + (l : ℝ)) := by
      have h1 : T - k - l = T - (k + l) := by omega
      rw [h1, Nat.cast_sub hklT, Nat.cast_add]
    have hy_close : |y0 - y| ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) := by
      have hy0_lo' : (xlo : ℝ) / 16 - (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) ≤ y0 := by
        have h16 : 0 < 16 * (T0 : ℝ) := by positivity
        refine le_of_mul_le_mul_right ?_ h16
        have e1 : ((xlo : ℝ) / 16 - (2 * 10 ^ 6 : ℝ) / (T0 : ℝ)) * (16 * (T0 : ℝ)) =
            3 * (tL_num : ℝ) * (T0 : ℝ) - 16 * (144 + 6 * ((i : ℝ) + 1) + 6 * ((j : ℝ) + 1)) * (T0 : ℝ) -
              32 * 10 ^ 6 := by
          dsimp only [xlo]; push_cast; field_simp [hT0_pos.ne']; ring
        have e2 : y0 * (16 * (T0 : ℝ)) = 19200 * (T : ℝ) - 19200 * ((k : ℝ) + (l : ℝ)) := by
          dsimp only [y0]; rw [hsub_cast]; field_simp [hT0_pos.ne']; ring
        rw [e1, e2]; linarith only [hTlo_z, hkl2]
      have hy0_hi' : y0 ≤ (xhi : ℝ) / 16 + (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) := by
        have h16 : 0 < 16 * (T0 : ℝ) := by positivity
        refine le_of_mul_le_mul_right ?_ h16
        have e1 : ((xhi : ℝ) / 16 + (2 * 10 ^ 6 : ℝ) / (T0 : ℝ)) * (16 * (T0 : ℝ)) =
            3 * (tR_num : ℝ) * (T0 : ℝ) - 16 * (144 + 6 * (i : ℝ) + 6 * (j : ℝ)) * (T0 : ℝ) + 32 * 10 ^ 6 := by
          dsimp only [xhi]; push_cast; field_simp [hT0_pos.ne']; ring
        have e2 : y0 * (16 * (T0 : ℝ)) = 19200 * (T : ℝ) - 19200 * ((k : ℝ) + (l : ℝ)) := by
          dsimp only [y0]; rw [hsub_cast]; field_simp [hT0_pos.ne']; ring
        rw [e1, e2]; linarith only [hThi_z, hkl1]
      rw [abs_le]; dsimp only [y]
      constructor
      · by_cases h1 : y0 ≤ (xhi : ℝ) / 16
        · rw [min_eq_right h1]
          by_cases h2 : (xlo : ℝ) / 16 ≤ y0
          · rw [max_eq_right h2]; linarith only [show (0 : ℝ) ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) by positivity]
          · rw [max_eq_left (le_of_not_ge h2)]; linarith only [hy0_lo']
        · rw [min_eq_left (le_of_not_ge h1), max_eq_right hxlo_le_xhi]
          linarith only [h1, show (0 : ℝ) ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) by positivity]
      · by_cases h1 : y0 ≤ (xhi : ℝ) / 16
        · rw [min_eq_right h1]
          have := le_max_right ((xlo : ℝ) / 16) y0
          linarith only [this, show (0 : ℝ) ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) by positivity]
        · rw [min_eq_left (le_of_not_ge h1), max_eq_right hxlo_le_xhi]
          linarith only [hy0_hi']
    have hshift : ∀ r : ℕ, (r = 2 ∨ r = 3 ∨ r = 4) →
        |(((T - k - l : ℕ) : ℝ) - (r : ℝ) * (A0 T0 k_split : ℝ)) / (hf T0 : ℝ) - (y - 72 * (r : ℝ))| ≤
          (3 * 10 ^ 7 : ℝ) / (T0 : ℝ) := fun r hr =>
      boxConv_shift_le_of_y_close hT0_20 hr hks_lo hks_hi
        (by have := le_trans hT_hi (Nat.mul_le_mul_right T0 htR_hi); omega) hy_close
    have hTkl_eq : T - l - k = T - k - l := by omega
    have hhf1 : 1 ≤ hf T0 := by unfold hf; omega
    -- Helper: `ordConv` nonnegativity on any `S ⊆ U'`.
    have hord_nn : ∀ (S : Finset ℕ) (m s : ℕ), S ⊆ U' → 0 ≤ ordConv S m a_s s := fun S m s hSU => by
      unfold ordConv ordLists
      refine Finset.sum_nonneg fun xs hxs => List.prod_nonneg fun z hz => ?_
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      exact ha_s_nn x (hSU ((mem_listsOfLen.mp (Finset.mem_filter.mp hxs).1).2 x hx))
    have hshift_div : ∀ r : ℕ, r = 2 ∨ r = 3 ∨ r = 4 →
        |((T - k - l : ℕ) : ℝ) / (hf T0 : ℝ) - (r : ℝ) * (A0 T0 k_split : ℝ) / (hf T0 : ℝ) -
          (y - 72 * (r : ℝ))| ≤ (3 * 10 ^ 7 : ℝ) / (T0 : ℝ) := by
      intro r hr
      have h := hshift r hr
      rwa [sub_div] at h
    exact ⟨y, hy_lo, hy_hi,
      H34_actual_lower_of_le hT0 hT_lo75 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
        ha_lo_nn ha_lo_le ha_s_lo hkU hlU hij hklT hy_le1144 hshift_div,
      H34_actual_upper_of_le hT0 hA_lo hB_hi hks_lo hks_hi
        ha_hi_nn ha_hi_le ha_s_nn ha_s_hi hkU hlU hij hklT hy_le1144 hshift_div⟩
  · -- `T < k + l`: `H34_actual = 0`, and `xlo / 16 ≤ 1 < 144`, so both `H34_bspline` vanish at `y = xlo / 16`!
    refine ⟨(xlo : ℝ) / 16, le_refl _, hxlo_le_xhi, ?_⟩
    have hH0 : H34_actual T0 T U' a_s k l = 0 := by
      unfold H34_actual
      rw [ite_eq_right (fun h => hklT h.2.2), ite_eq_right (fun h => hklT h.2.2), zero_add, zero_add]
      exact Finset.sum_eq_zero fun fin _ => ite_eq_right (by omega)
    have hxlo_lt144 : (xlo : ℝ) / 16 ≤ 1 := by
      have hT_lt : (T : ℝ) < (k : ℝ) + (l : ℝ) := by exact_mod_cast (by omega : T < k + l)
      have h16 : 0 < 16 * (T0 : ℝ) := by positivity
      refine le_of_mul_le_mul_right ?_ h16
      have e1 : ((xlo : ℝ) / 16) * (16 * (T0 : ℝ)) =
          3 * (tL_num : ℝ) * (T0 : ℝ) - 16 * (144 + 6 * ((i : ℝ) + 1) + 6 * ((j : ℝ) + 1)) * (T0 : ℝ) := by
        dsimp only [xlo]; push_cast; ring
      have hT0r : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
      rw [e1]; linarith only [hTlo_z, hkl2, hT_lt, hT0r]
    have hbsp_zero : ∀ G2 G3 : ℕ → ℝ, H34_bspline G2 G3 ((xlo : ℝ) / 16) = 0 := fun G2 G3 => by
      unfold H34_bspline
      have hz2 : ∑ t ∈ Finset.range 1000, G2 t * cardinalBSpline 2 ((xlo : ℝ) / 16 - 144 - (t : ℝ)) = 0 :=
        Finset.sum_eq_zero fun t _ => by
          rw [cardinalBSpline_eq_zero_of_not_mem (Or.inl rfl) (Or.inl (by
            have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t; linarith)), mul_zero]
      have hz3 : ∑ t ∈ Finset.range 1000, G3 t * cardinalBSpline 3 ((xlo : ℝ) / 16 - 216 - (t : ℝ)) = 0 :=
        Finset.sum_eq_zero fun t _ => by
          rw [cardinalBSpline_eq_zero_of_not_mem (Or.inr (Or.inl rfl)) (Or.inl (by
            have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t; linarith)), mul_zero]
      rw [hz2, hz3]; ring
    rw [hH0, hbsp_zero, hbsp_zero]
    constructor <;> norm_num

/-- Master `finMarginal` lower bound (matching `erdos390_build_exact_certs_v2.py` lines 81–92):
for `k ∈ U_good` with `finCut T0 ≤ k` (`q = qOf k ≥ 228`), there exists `y ∈ [xlo / 16, xhi / 16]`
such that `T0 * finMarginal_actual k ≥ a_lo q * (m1_lo + S3_bspline (polyP a_lo 2 q) (polyP a_lo 3 q) (polyP a_lo 4 q) y) - 1e-4`. -/
theorem finMarginal_ord_lower {T0 T A B k_split tL_num tR_num k : ℕ}
    {a_s a_lo : ℕ → ℝ} {m1_lo : ℝ}
    (hT0 : 10 ^ 24 ≤ T0)
    (hA_lo : 6 * T0 / 100 - 2 ≤ A) (hA_hi : A ≤ 6 * T0 / 100 + 2)
    (hB_lo : 65 * T0 / 100 - 2 ≤ B) (hB_hi : B ≤ 65 * T0 / 100 + 2)
    (hks_lo : 35 * T0 / 100 - 2 ≤ k_split) (hks_hi : k_split ≤ 35 * T0 / 100 + 2)
    (hT_lo : tL_num * T0 ≤ 6400 * T) (hT_hi : 6400 * T ≤ tR_num * T0)
    (htL_lo : 4800 ≤ tL_num) (ht_le : tL_num ≤ tR_num) (htR_hi : tR_num ≤ 6408)
    (ha_lo_nn : ∀ q < 708, 0 ≤ a_lo q) (ha_lo_le : ∀ q < 708, a_lo q ≤ 35)
    (ha_s_lo : ∀ x ∈ U_good T0 T A B k_split, a_lo (qOf T0 k_split x) ≤ a_s x)
    (hkU : k ∈ U_good T0 T A B k_split) (hfc : finCut T0 ≤ k)
    (hm1_nn : 0 ≤ m1_lo)
    (hm1 : m1_lo ≤ if T - k ∈ U_good T0 T A B k_split ∧ T - k < k then a_s (T - k) else 0) :
    let U' := U_good T0 T A B k_split
    let q := qOf T0 k_split k
    let xlo : ℤ := 3 * (tL_num : ℤ) - 16 * (72 + (q : ℤ) + 1)
    let xhi : ℤ := 3 * (tR_num : ℤ) - 16 * (72 + (q : ℤ))
    ∃ y : ℝ, (xlo : ℝ) / 16 ≤ y ∧ y ≤ (xhi : ℝ) / 16 ∧
      a_lo q * (m1_lo + S3_bspline (polyP a_lo 2 q) (polyP a_lo 3 q) (polyP a_lo 4 q) y) - (1 / 10000 : ℝ) ≤
        (T0 : ℝ) * finMarginal (ordStrictTuples T (finCut T0) U' id)
          (ordBaselineWeight (fun _ s => a_s s / (T0 : ℝ)) (fun _ fin => a_s fin)) k := by
  intro U' q xlo xhi
  have hT0_20 : 10 ^ 20 ≤ T0 := by omega
  have hT0_12 : 10 ^ 12 ≤ T0 := by omega
  have hT0_pos : (0 : ℝ) < (T0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hkU).1
  have hq_lt : q < 708 := qOf_lt_708 hT0_12 hB_hi hks_lo hkI.2
  have hk_lt_T : k < T := by
    have := le_trans (Nat.mul_le_mul_right T0 htL_lo) hT_lo; omega
  have hT_le2 : T - k ≤ 2 * T0 := by
    have := le_trans hT_hi (Nat.mul_le_mul_right T0 htR_hi); omega
  have hxlo_le_xhi : (xlo : ℝ) / 16 ≤ (xhi : ℝ) / 16 := by
    have : xlo ≤ xhi := by dsimp only [xlo, xhi]; omega
    have : (xlo : ℝ) ≤ (xhi : ℝ) := by exact_mod_cast this
    linarith
  set y0 : ℝ := (1200 * ((T - k : ℕ) : ℝ)) / (T0 : ℝ)
  set y : ℝ := max ((xlo : ℝ) / 16) (min ((xhi : ℝ) / 16) y0)
  have hy_lo : (xlo : ℝ) / 16 ≤ y := le_max_left _ _
  have hy_hi : y ≤ (xhi : ℝ) / 16 := max_le hxlo_le_xhi (min_le_left _ _)
  have hy_le1144 : y ≤ 1144 := by
    have hxhi_le : (xhi : ℝ) ≤ 18072 := by
      have : xhi ≤ 18072 := by dsimp only [xhi]; omega
      exact_mod_cast this
    linarith
  have hy_close : |y0 - y| ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) := by
    have hk19 := qOf_int_19200_bounds hT0_12 hA_lo hB_hi hks_lo hks_hi hkI.1 hkI.2
    have hTlo_z : 3 * (tL_num : ℝ) * (T0 : ℝ) ≤ 19200 * (T : ℝ) := by
      have : (tL_num : ℝ) * (T0 : ℝ) ≤ 6400 * (T : ℝ) := by exact_mod_cast hT_lo
      linarith
    have hThi_z : 19200 * (T : ℝ) ≤ 3 * (tR_num : ℝ) * (T0 : ℝ) := by
      have : 6400 * (T : ℝ) ≤ (tR_num : ℝ) * (T0 : ℝ) := by exact_mod_cast hT_hi
      linarith
    have hk1 : 16 * (72 + (q : ℝ)) * (T0 : ℝ) - 15 * 10 ^ 6 ≤ 19200 * (k : ℝ) := by exact_mod_cast hk19.1
    have hk2 : 19200 * (k : ℝ) ≤ 16 * (72 + (q : ℝ) + 1) * (T0 : ℝ) + 15 * 10 ^ 6 := by
      have : 19200 * (k : ℝ) ≤ 16 * (73 + (q : ℝ)) * (T0 : ℝ) + 15 * 10 ^ 6 := by exact_mod_cast hk19.2
      linarith
    have hsub_cast : ((T - k : ℕ) : ℝ) = (T : ℝ) - (k : ℝ) := by exact_mod_cast Nat.cast_sub hk_lt_T.le
    have hy0_lo' : (xlo : ℝ) / 16 - (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) ≤ y0 := by
      have h16 : 0 < 16 * (T0 : ℝ) := by positivity
      refine le_of_mul_le_mul_right ?_ h16
      have e1 : ((xlo : ℝ) / 16 - (2 * 10 ^ 6 : ℝ) / (T0 : ℝ)) * (16 * (T0 : ℝ)) =
          3 * (tL_num : ℝ) * (T0 : ℝ) - 16 * (72 + (q : ℝ) + 1) * (T0 : ℝ) - 32 * 10 ^ 6 := by
        dsimp only [xlo]; push_cast; field_simp [hT0_pos.ne']; ring
      have e2 : y0 * (16 * (T0 : ℝ)) = 19200 * (T : ℝ) - 19200 * (k : ℝ) := by
        dsimp only [y0]; rw [hsub_cast]; field_simp [hT0_pos.ne']; ring
      rw [e1, e2]; linarith only [hTlo_z, hk2]
    have hy0_hi' : y0 ≤ (xhi : ℝ) / 16 + (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) := by
      have h16 : 0 < 16 * (T0 : ℝ) := by positivity
      refine le_of_mul_le_mul_right ?_ h16
      have e1 : ((xhi : ℝ) / 16 + (2 * 10 ^ 6 : ℝ) / (T0 : ℝ)) * (16 * (T0 : ℝ)) =
          3 * (tR_num : ℝ) * (T0 : ℝ) - 16 * (72 + (q : ℝ)) * (T0 : ℝ) + 32 * 10 ^ 6 := by
        dsimp only [xhi]; push_cast; field_simp [hT0_pos.ne']; ring
      have e2 : y0 * (16 * (T0 : ℝ)) = 19200 * (T : ℝ) - 19200 * (k : ℝ) := by
        dsimp only [y0]; rw [hsub_cast]; field_simp [hT0_pos.ne']; ring
      rw [e1, e2]; linarith only [hThi_z, hk1]
    rw [abs_le]; dsimp only [y]
    constructor
    · by_cases h1 : y0 ≤ (xhi : ℝ) / 16
      · rw [min_eq_right h1]
        by_cases h2 : (xlo : ℝ) / 16 ≤ y0
        · rw [max_eq_right h2]; linarith only [show (0 : ℝ) ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) by positivity]
        · rw [max_eq_left (le_of_not_ge h2)]; linarith only [hy0_lo']
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right hxlo_le_xhi]
        linarith only [h1, show (0 : ℝ) ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) by positivity]
    · by_cases h1 : y0 ≤ (xhi : ℝ) / 16
      · rw [min_eq_right h1]
        have := le_max_right ((xlo : ℝ) / 16) y0
        linarith only [this, show (0 : ℝ) ≤ (2 * 10 ^ 6 : ℝ) / (T0 : ℝ) by positivity]
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right hxlo_le_xhi]
        linarith only [hy0_hi']
  -- Evaluate `finMarginal` via `finMarginal_ordStrictTuples` + `finMarginal_sortedStrictTuples`.
  have hfm_eq : (T0 : ℝ) * finMarginal (ordStrictTuples T (finCut T0) U' id)
      (ordBaselineWeight (fun _ s => a_s s / (T0 : ℝ)) (fun _ fin => a_s fin)) k =
      a_s k * ((if T - k ∈ U' ∧ T - k < k then a_s (T - k) else 0) +
        ∑ m ∈ Finset.Icc (2 : ℕ) 4, (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) *
          ordConv (U'.filter (· < k)) m a_s (T - k)) := by
    rw [finMarginal_ordStrictTuples, finMarginal_sortedStrictTuples]
    rw [ite_eq_left ⟨hkU, hfc, hk_lt_T.le⟩]
    have hIcc : Finset.Icc (1 : ℕ) 4 = insert 1 (Finset.Icc (2 : ℕ) 4) := by decide
    rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ Finset.Icc 2 4)]
    have hscale : ∀ m : ℕ, ordConv (U'.filter (· < k)) m (fun s => a_s s / (T0 : ℝ)) (T - k) =
        (1 / (T0 : ℝ)) ^ m * ordConv (U'.filter (· < k)) m a_s (T - k) := by
      intro m; unfold ordConv ordLists; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlen : l.length = m := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
      rw [← hlen]
      clear hl hlen
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', ih]; ring
    have hm1_eq : ordConv (U'.filter (· < k)) 1 a_s (T - k) =
        if T - k ∈ U' ∧ T - k < k then a_s (T - k) else 0 := by
      unfold ordConv ordLists
      by_cases hmem : T - k ∈ U'.filter (· < k)
      · rw [ite_eq_left (Finset.mem_filter.mp hmem)]
        have heq : (listsOfLen (U'.filter (· < k)) 1).filter (fun l => l.sum = T - k) = {[T - k]} := by
          ext l; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hm, hs⟩
            rcases List.length_eq_one_iff.mp (mem_listsOfLen.mp hm).1 with ⟨y, rfl⟩
            simp at hs; subst hs; rfl
          · rintro rfl; exact ⟨mem_listsOfLen.mpr ⟨rfl, fun y hy => by simp at hy; subst hy; exact hmem⟩, by simp⟩
        rw [heq]; simp
      · rw [ite_eq_right (fun h => hmem (Finset.mem_filter.mpr h))]
        have hemp : (listsOfLen (U'.filter (· < k)) 1).filter (fun l => l.sum = T - k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro l hl
          rcases List.length_eq_one_iff.mp (mem_listsOfLen.mp hl).1 with ⟨y, rfl⟩
          have hy := (mem_listsOfLen.mp hl).2 y (by simp)
          simp only [List.sum_cons, List.sum_nil, add_zero]
          intro heq; subst heq; exact hmem hy
        rw [hemp]; simp
    simp only [id_eq]
    rw [hscale 1, hm1_eq]
    have h24 : ∑ m ∈ Finset.Icc (2 : ℕ) 4, (1 / ((m.factorial : ℕ) : ℝ)) * a_s k *
        ordConv (U'.filter (· < k)) m (fun s => a_s s / (T0 : ℝ)) (T - k) =
        (a_s k / (T0 : ℝ)) * ∑ m ∈ Finset.Icc (2 : ℕ) 4, (1 / ((m.factorial : ℕ) : ℝ)) *
          (1 / (T0 : ℝ)) ^ (m - 1) * ordConv (U'.filter (· < k)) m a_s (T - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hscale m]
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hpow : (1 / (T0 : ℝ)) ^ m = (1 / (T0 : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) := by
        cases m with | zero => omega | succ m' => simp [pow_succ']
      rw [hpow]; ring
    rw [h24]
    simp only [Nat.factorial, pow_one]
    field_simp [hT0_pos.ne']
    ring
  -- Bound each `m ∈ {2, 3, 4}` term of `ordConv (U'.filter (< k))` below by `polyP a_lo m q`.
  have hkE : k ∉ I_edge T0 k_split := fun h => by have := (Finset.mem_Ico.mp h).2; omega
  have hfb_k : fineBin T0 k_split k = q := (qOf_eq_fineBin_of_not_I_edge hT0_12 hA_lo hks_hi hkI.1 hkE).symm
  have hk_ge : A0 T0 k_split + q * hf T0 ≤ k := by
    have := Nat.div_mul_le_self (k - A0 T0 k_split) (hf T0)
    have hdiv : (k - A0 T0 k_split) / hf T0 = q := hfb_k
    rw [hdiv] at this; have := A0_lt_A hT0_12 hA_lo hks_hi; omega
  have hterm_lo : ∀ m : ℕ, (hm : m = 2 ∨ m = 3 ∨ m = 4) →
      (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (1200 : ℝ)) ^ (m - 1) *
        (∑ t ∈ Finset.range 1000, polyP a_lo m q t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ))) -
        (1 / 2000000 : ℝ) ≤
      (1 / ((m.factorial : ℕ) : ℝ)) * (1 / (T0 : ℝ)) ^ (m - 1) * ordConv (U'.filter (· < k)) m a_s (T - k) := by
    intro m hm
    have hfac_pos : (0 : ℝ) < ((m.factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hlo1 := ordConv_lower_of_gridPref hT0_20 hA_lo hA_hi hB_lo hB_hi hks_lo hks_hi
      hm hq_lt.le hk_ge ha_lo_nn ha_lo_le ha_s_lo (s := T - k)
    have hhf1 : 1 ≤ hf T0 := by unfold hf; omega
    have hdisc := discreteConv_eq_sum_polyP (m_bins := q) hhf1 a_lo (r := m) (A₀ := A0 T0 k_split) (s := T - k)
    have hpad :
        ∑ t ∈ Finset.range (m * q + 1),
          polyP a_lo m q t *
            (boxConv m (hf T0) (((T - k : ℕ) : ℤ) - (m : ℤ) * (A0 T0 k_split : ℤ) - (t : ℤ) * (hf T0 : ℤ)) : ℝ) =
        ∑ t ∈ Finset.range (m * 708 + 1),
          polyP a_lo m q t *
            (boxConv m (hf T0) (((T - k : ℕ) : ℤ) - (m : ℤ) * (A0 T0 k_split : ℤ) - (t : ℤ) * (hf T0 : ℤ)) : ℝ) := by
      refine Finset.sum_subset (Finset.range_mono (by
        have : m * q ≤ m * 708 := Nat.mul_le_mul_left m hq_lt.le; omega)) ?_
      intro t _ ht; rw [Finset.mem_range, not_lt] at ht
      have hp0 : polyP a_lo m q t = 0 := by
        unfold polyP; refine Finset.sum_eq_zero fun xs hxs => ?_
        rcases mem_listsOfLen.mp (Finset.mem_filter.mp hxs).1 with ⟨hlen, hel⟩
        have hsum := (Finset.mem_filter.mp hxs).2
        have hle : ∀ zs : List ℕ, (∀ x ∈ zs, x < q) → zs.sum ≤ zs.length * q := by
          intro zs; induction zs with
          | nil => intro _; simp
          | cons z ws ih =>
            intro hzs; simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
            have := hzs z (by simp); have := ih (fun x hx => hzs x (by simp [hx])); omega
        have := hle xs (fun x hx => Finset.mem_range.mp (hel x hx))
        rw [hlen] at this; omega
      rw [hp0, zero_mul]
    dsimp only at hlo1; rw [hdisc, hpad] at hlo1
    have hshift := boxConv_shift_le_of_y_close hT0_20 hm hks_lo hks_hi hT_le2 hy_close
    have happrox := sum_poly_boxConv_approx_bspline (T0 := T0) (A0_val := A0 T0 k_split)
      (r := m) (M := m * 708 + 1) (s_target := T - k) (by omega) hm (by rcases hm with rfl | rfl | rfl <;> omega)
      (fun t _ => polyP_nonneg (fun j hj => ha_lo_nn j (by omega)) t)
      (polyP_sum_le hq_lt.le ha_lo_nn ha_lo_le) hy_le1144 (by positivity) hshift
    have herr := approx_bspline_err_le hT0 hm (by norm_num : (0 : ℝ) ≤ 10) (by norm_num)
    have herr1 : (25000 : ℝ) ^ m * ((2 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ (m - 2) +
        (1 / (600 : ℝ)) ^ (m - 1) * ((3 * 10 ^ 7 : ℝ) / (T0 : ℝ)) +
        (20 / (T0 : ℝ)) * (1 / (600 : ℝ)) ^ (m - 2)) ≤ 10 ^ (-7 : ℤ) := by
      norm_num at herr ⊢; linarith
    have h12 : (10 ^ 12 : ℝ) / (T0 : ℝ) ≤ 10 ^ (-7 : ℤ) := by
      rw [div_le_iff₀ hT0_pos]; have : (10 ^ 24 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0
      norm_num; linarith
    have habs := (abs_le.mp happrox).1
    have hfac_ge2 : (2 : ℝ) ≤ ((m.factorial : ℕ) : ℝ) := by
      rcases hm with rfl | rfl | rfl <;> norm_num
    have hinv_le : (1 / ((m.factorial : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hfac_pos (by norm_num)]; linarith
    have hcomb : (1 / (1200 : ℝ)) ^ (m - 1) *
        (∑ t ∈ Finset.range 1000, polyP a_lo m q t * cardinalBSpline m (y - 72 * (m : ℝ) - (t : ℝ))) -
        2 * 10 ^ (-7 : ℤ) ≤ (1 / (T0 : ℝ)) ^ (m - 1) * ordConv (U'.filter (· < k)) m a_s (T - k) := by
      linarith only [hlo1, habs, herr1, h12]
    have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg zero_le_one hfac_pos.le)
    rw [mul_sub] at hmul
    norm_num at hmul hinv_le ⊢
    linarith only [hmul, hinv_le]
  refine ⟨y, hy_lo, hy_hi, ?_⟩
  rw [hfm_eq]
  have h2 := hterm_lo 2 (Or.inl rfl)
  have h3 := hterm_lo 3 (Or.inr (Or.inl rfl))
  have h4 := hterm_lo 4 (Or.inr (Or.inr rfl))
  have hIcc : Finset.Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton,
    Nat.reduceSub, pow_one] at h2 h3 h4 ⊢
  rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at h2 ⊢
  rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] at h3 ⊢
  rw [show ((4 : ℕ).factorial : ℝ) = 24 by norm_num] at h4 ⊢
  rw [show (72 : ℝ) * ((2 : ℕ) : ℝ) = 144 by norm_num] at h2
  rw [show (72 : ℝ) * ((3 : ℕ) : ℝ) = 216 by norm_num] at h3
  rw [show (72 : ℝ) * ((4 : ℕ) : ℝ) = 288 by norm_num] at h4
  have hinner : m1_lo + S3_bspline (polyP a_lo 2 q) (polyP a_lo 3 q) (polyP a_lo 4 q) y - (3 / 2000000 : ℝ) ≤
      (if T - k ∈ U' ∧ T - k < k then a_s (T - k) else 0) +
        ((1 / (2 : ℝ)) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < k)) 2 a_s (T - k) +
        ((1 / (6 : ℝ)) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < k)) 3 a_s (T - k) +
         (1 / (24 : ℝ)) * (1 / (T0 : ℝ)) ^ 3 * ordConv (U'.filter (· < k)) 4 a_s (T - k))) := by
    unfold S3_bspline
    linarith only [hm1, h2, h3, h4]
  have hsum_nn : 0 ≤ (if T - k ∈ U' ∧ T - k < k then a_s (T - k) else 0) +
      ((1 / (2 : ℝ)) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < k)) 2 a_s (T - k) +
      ((1 / (6 : ℝ)) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < k)) 3 a_s (T - k) +
       (1 / (24 : ℝ)) * (1 / (T0 : ℝ)) ^ 3 * ordConv (U'.filter (· < k)) 4 a_s (T - k))) := by
    have hord_nn : ∀ m, 0 ≤ ordConv (U'.filter (· < k)) m a_s (T - k) := fun m => by
      unfold ordConv ordLists
      refine Finset.sum_nonneg fun xs hxs => List.prod_nonneg fun z hz => ?_
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      have hxU := (Finset.mem_filter.mp ((mem_listsOfLen.mp (Finset.mem_filter.mp hxs).1).2 x hx)).1
      exact le_trans (ha_lo_nn _ (qOf_lt_708 hT0_12 hB_hi hks_lo (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxU).1).2))
        (ha_s_lo x hxU)
    have h1 : 0 ≤ if T - k ∈ U' ∧ T - k < k then a_s (T - k) else 0 := le_trans hm1_nn hm1
    have hT0_inv : 0 ≤ 1 / (T0 : ℝ) := by positivity
    exact add_nonneg h1 (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT0_inv) (hord_nn 2))
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hT0_inv 2)) (hord_nn 3))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hT0_inv 3)) (hord_nn 4))))
  have ha_k : a_lo q ≤ a_s k := ha_s_lo k hkU
  have ha_nn : 0 ≤ a_lo q := ha_lo_nn q hq_lt
  have h1 : a_lo q * (m1_lo + S3_bspline (polyP a_lo 2 q) (polyP a_lo 3 q) (polyP a_lo 4 q) y - (3 / 2000000 : ℝ)) ≤
      a_s k * ((if T - k ∈ U' ∧ T - k < k then a_s (T - k) else 0) +
        ((1 / (2 : ℝ)) * (1 / (T0 : ℝ)) * ordConv (U'.filter (· < k)) 2 a_s (T - k) +
        ((1 / (6 : ℝ)) * (1 / (T0 : ℝ)) ^ 2 * ordConv (U'.filter (· < k)) 3 a_s (T - k) +
         (1 / (24 : ℝ)) * (1 / (T0 : ℝ)) ^ 3 * ordConv (U'.filter (· < k)) 4 a_s (T - k)))) :=
    le_trans (mul_le_mul_of_nonneg_left hinner ha_nn) (mul_le_mul_of_nonneg_right ha_k hsum_nn)
  have h2 : a_lo q * (3 / 2000000 : ℝ) ≤ 1 / 10000 := by
    have := ha_lo_le q hq_lt; linarith
  linarith only [h1, h2]

end Erdos390Stage4ShellsCertEdge



