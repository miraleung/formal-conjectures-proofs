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
public import Erdos390.Stage4ShellsCertCheckA
import Erdos390.Stage4ShellsCertCheckC

/-!
# Stage 4.2 Certificate Soundness Part D (`Erdos390Stage4ShellsCertCheckD`)

Sections 5, 5B, 5C: Coarse sums, Kronecker `num_r`, 1D `h2`/`h2p` tables, smeared `H34`/`F_mid`,
Full-SWAR Stage 6 `rowBounds`, super-solution contraction `Kz`, and exponential weight cap.
-/

@[expose] public section

namespace Erdos390Stage4ShellsCertCheck

open scoped BigOperators
open Finset
open Erdos390Stage4ShellsCore Erdos390Stage4ShellsBin Erdos390Stage4ShellsBridge Erdos390Stage4ShellsPeel
open Erdos390Stage4ShellsCertCommon Erdos390Stage4ShellsCertGeom Erdos390Stage4ShellsCertEdge
open Erdos390Stage4ShellsCertAlgo Erdos390Stage4ShellsCertOp Erdos390Stage4ShellsCertDec

/-! ### Section 5: Coarse Sums, Kronecker `num_r`, Full-SWAR Stage 6, Contraction, and Exp Cap -/

lemma aLoS_aHiS_aHiZ_spec {aLoP aHiP z_packed : ℕ}
    (haLo_le : ∀ q < 708, getPacked20 aLoP q ≤ 350000)
    (haHi_le : ∀ q < 708, getPacked20 aHiP q ≤ 350000)
    (hz_le : ∀ j < 118, getPacked20 z_packed j ≤ 1000000) :
    let aLoSP := mkALoSP aLoP
    let aHiSP := mkAHiSP aHiP
    let aHiZP := mkAHiZP aHiSP z_packed
    (∀ i < 118, getPacked24 aLoSP i = ∑ sk ∈ Finset.range 6, getPacked20 aLoP (6 * i + sk) ∧
      getPacked24 aLoSP i ≤ 2100000) ∧
    (∀ i < 118, getPacked24 aHiSP i = ∑ sk ∈ Finset.range 6, getPacked20 aHiP (6 * i + sk) ∧
      getPacked24 aHiSP i ≤ 2100000) ∧
    (∀ j < 118, getPacked44 aHiZP j = getPacked24 aHiSP j * getPacked20 z_packed j ∧
      getPacked44 aHiZP j ≤ 2100000000000) := by
  intro aLoSP aHiSP aHiZP
  have hsum_lo : ∀ i < 118, sumRangeN 6 (fun sk => getPacked20 aLoP (6 * i + sk)) ≤ 2100000 := fun i hi => by
    rw [sumRangeN_eq]
    calc ∑ sk ∈ Finset.range 6, getPacked20 aLoP (6 * i + sk)
        ≤ ∑ _sk ∈ Finset.range 6, 350000 := Finset.sum_le_sum fun sk hsk => haLo_le _ (by have := Finset.mem_range.mp hsk; omega)
      _ = 2100000 := by simp
  have hsum_hi : ∀ i < 118, sumRangeN 6 (fun sk => getPacked20 aHiP (6 * i + sk)) ≤ 2100000 := fun i hi => by
    rw [sumRangeN_eq]
    calc ∑ sk ∈ Finset.range 6, getPacked20 aHiP (6 * i + sk)
        ≤ ∑ _sk ∈ Finset.range 6, 350000 := Finset.sum_le_sum fun sk hsk => haHi_le _ (by have := Finset.mem_range.mp hsk; omega)
      _ = 2100000 := by simp
  have hlo : ∀ i < 118, getPacked24 aLoSP i = ∑ sk ∈ Finset.range 6, getPacked20 aLoP (6 * i + sk) ∧
      getPacked24 aLoSP i ≤ 2100000 := fun i hi => by
    have h1 : getPacked24 aLoSP i = sumRangeN 6 (fun sk => getPacked20 aLoP (6 * i + sk)) := by
      dsimp only [aLoSP, mkALoSP]
      rw [getPacked24_eq, lane_packStrictDC 24 118 _ 7 (by norm_num) (fun k hk => by have := hsum_lo k hk; omega) i, ite_eq_left hi]
    rw [h1]; exact ⟨sumRangeN_eq _ _, hsum_lo i hi⟩
  have hhi : ∀ i < 118, getPacked24 aHiSP i = ∑ sk ∈ Finset.range 6, getPacked20 aHiP (6 * i + sk) ∧
      getPacked24 aHiSP i ≤ 2100000 := fun i hi => by
    have h1 : getPacked24 aHiSP i = sumRangeN 6 (fun sk => getPacked20 aHiP (6 * i + sk)) := by
      dsimp only [aHiSP, mkAHiSP]
      rw [getPacked24_eq, lane_packStrictDC 24 118 _ 7 (by norm_num) (fun k hk => by have := hsum_hi k hk; omega) i, ite_eq_left hi]
    rw [h1]; exact ⟨sumRangeN_eq _ _, hsum_hi i hi⟩
  refine ⟨hlo, hhi, fun j hj => ?_⟩
  have h1 : getPacked44 aHiZP j = getPacked24 aHiSP j * getPacked20 z_packed j := by
    dsimp only [aHiZP, mkAHiZP]
    rw [getPacked44_eq, lane_packStrictDC 44 118 _ 7 (by norm_num) (fun k hk => by
      have ha := (hhi k hk).2; have hz := hz_le k hk
      have hmul : getPacked24 aHiSP k * getPacked20 z_packed k ≤ 2100000 * 1000000 := Nat.mul_le_mul ha hz
      omega) j, ite_eq_left hj]
  rw [h1]
  exact ⟨rfl, Nat.mul_le_mul (hhi j hj).2 (hz_le j hj)⟩

private lemma packPoly_sum_mul {W N : ℕ} (M : ℕ) (f : ℕ → ℕ → ℕ) (c : ℕ → ℕ) :
    ∑ u ∈ Finset.range M, packPoly W N (f u) * c u =
      packPoly W N (fun j => ∑ u ∈ Finset.range M, f u j * c u) := by
  unfold packPoly
  simp_rw [Finset.sum_mul, mul_right_comm]
  rw [Finset.sum_comm]

private lemma land_shift_MASK_MAT (x j : ℕ) :
    Nat.land (x >>> (64 * j)) MASK_MAT = lane 64 x j := by
  unfold lane MASK_MAT B_MAT W_MAT
  rw [land_mask_eq_mod, Nat.shiftRight_eq_div_pow]

private lemma absDiffN_le_of_le {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) : absDiffN a b ≤ M := by
  unfold absDiffN
  cases Nat.ble a b <;> dsimp only <;> omega

private lemma numRP_row_spec (FRowT RRowT fRow64AT : BTree ℕ) (aMid2P totA25 SF50P aHiZP : ℕ)
    (hF : ∀ u < 118, ∀ j < 118, getPacked18 (BTree.get 7 FRowT u) j ≤ 100000)
    (hR : ∀ i < 118, ∀ u < 118, getPacked18 (BTree.get 7 RRowT i) u ≤ 100000)
    (haMid2_le : ∀ u < 118, getPacked24 aMid2P u ≤ 4200000)
    (htot_le : totA25 ≤ 2500000000 * (118 * 4200000))
    (hSF50_le : ∀ j < 118, getPacked80 SF50P j ≤ 50000 * 118 * 100000 * 4200000)
    (hhiZ_le : ∀ j < 118, getPacked44 aHiZP j ≤ 2100000000000)
    (hfRow64AT : ∀ u < 118, BTree.get 7 fRow64AT u =
      packPoly 64 118 (fun j => getPacked18 (BTree.get 7 FRowT u) j * getPacked24 aMid2P u)) :
    ∀ r < 118,
      let rowR := BTree.get 7 RRowT r
      let rowF := BTree.get 7 FRowT r
      let dotRow64 := sumRangeN 118 (fun u => BTree.get 7 fRow64AT u * getPacked18 rowR u)
      let SR50 := 50000 * sumRangeN 118 (fun u => getPacked18 rowR u * getPacked24 aMid2P u)
      let val := sumRangeN 118 (fun j =>
        let dot_nat := Nat.land (dotRow64 >>> (64 * j)) MASK_MAT
        let r_sh := getPacked18 rowR j
        let f_sh := getPacked18 rowF j
        let pos := dot_nat + totA25 + (r_sh + f_sh) * 24000000000
        let neg := SR50 + getPacked80 SF50P j + 2400000000000000
        let eq_ij := (absDiffN pos neg + 23999999) / 24000000
        eq_ij * getPacked44 aHiZP j)
      val = ∑ j ∈ Finset.range 118,
        ((absDiffN
          ((∑ u ∈ Finset.range 118, getPacked18 rowR u * getPacked24 aMid2P u * getPacked18 (BTree.get 7 FRowT u) j) +
            totA25 + (getPacked18 rowR j + getPacked18 rowF j) * 24000000000)
          (SR50 + getPacked80 SF50P j + 2400000000000000) + 23999999) / 24000000) *
        getPacked44 aHiZP j ∧
      val < 2 ^ 96 := by
  intro r hr rowR rowF dotRow64 SR50 val
  have hdot_le_all : ∀ j < 118,
      ∑ u ∈ Finset.range 118, getPacked18 rowR u * getPacked24 aMid2P u * getPacked18 (BTree.get 7 FRowT u) j ≤
        118 * (100000 * 4200000 * 100000) := fun j hj => by
    calc ∑ u ∈ Finset.range 118, getPacked18 rowR u * getPacked24 aMid2P u * getPacked18 (BTree.get 7 FRowT u) j
        ≤ ∑ _u ∈ Finset.range 118, (100000 * 4200000 * 100000) :=
          Finset.sum_le_sum fun u hu => Nat.mul_le_mul (Nat.mul_le_mul (hR r hr u (Finset.mem_range.mp hu))
            (haMid2_le u (Finset.mem_range.mp hu))) (hF u (Finset.mem_range.mp hu) j hj)
      _ = 118 * (100000 * 4200000 * 100000) := by simp
  have hdotRow : dotRow64 = packPoly 64 118 (fun j =>
      ∑ u ∈ Finset.range 118, getPacked18 rowR u * getPacked24 aMid2P u * getPacked18 (BTree.get 7 FRowT u) j) := by
    dsimp only [dotRow64]
    rw [sumRangeN_eq]
    calc ∑ u ∈ Finset.range 118, BTree.get 7 fRow64AT u * getPacked18 rowR u
        = ∑ u ∈ Finset.range 118,
            packPoly 64 118 (fun j => getPacked18 (BTree.get 7 FRowT u) j * getPacked24 aMid2P u) * getPacked18 rowR u :=
          Finset.sum_congr rfl fun u hu => by rw [hfRow64AT u (Finset.mem_range.mp hu)]
      _ = packPoly 64 118 (fun j =>
            ∑ u ∈ Finset.range 118, getPacked18 (BTree.get 7 FRowT u) j * getPacked24 aMid2P u * getPacked18 rowR u) :=
          packPoly_sum_mul 118 _ _
      _ = packPoly 64 118 (fun j =>
            ∑ u ∈ Finset.range 118, getPacked18 rowR u * getPacked24 aMid2P u * getPacked18 (BTree.get 7 FRowT u) j) := by
          unfold packPoly
          refine Finset.sum_congr rfl fun j _ => congrArg (· * 2 ^ (64 * j)) ?_
          exact Finset.sum_congr rfl fun u _ => by ring
  have hdot : ∀ j < 118,
      Nat.land (dotRow64 >>> (64 * j)) MASK_MAT =
        ∑ u ∈ Finset.range 118, getPacked18 rowR u * getPacked24 aMid2P u * getPacked18 (BTree.get 7 FRowT u) j := by
    intro j hj
    rw [land_shift_MASK_MAT, hdotRow, lane_packPoly 64 118 _ (fun k hk => by
      have := hdot_le_all k hk; omega), ite_eq_left hj]
  have hval' : val = ∑ j ∈ Finset.range 118,
      ((absDiffN
        ((∑ u ∈ Finset.range 118, getPacked18 rowR u * getPacked24 aMid2P u * getPacked18 (BTree.get 7 FRowT u) j) +
          totA25 + (getPacked18 rowR j + getPacked18 rowF j) * 24000000000)
        (SR50 + getPacked80 SF50P j + 2400000000000000) + 23999999) / 24000000) *
      getPacked44 aHiZP j := by
    dsimp only [val]
    rw [sumRangeN_eq]
    exact Finset.sum_congr rfl fun j hj => by rw [hdot j (Finset.mem_range.mp hj)]
  refine ⟨hval', ?_⟩
  rw [hval']
  have hSR_le : SR50 ≤ 50000 * (118 * (100000 * 4200000)) := by
    dsimp only [SR50]; rw [sumRangeN_eq]
    exact Nat.mul_le_mul_left _ (by
      calc ∑ u ∈ Finset.range 118, getPacked18 rowR u * getPacked24 aMid2P u
          ≤ ∑ _u ∈ Finset.range 118, (100000 * 4200000) :=
            Finset.sum_le_sum fun u hu => Nat.mul_le_mul (hR r hr u (Finset.mem_range.mp hu)) (haMid2_le u (Finset.mem_range.mp hu))
        _ = 118 * (100000 * 4200000) := by simp)
  have hterm_le : ∀ j < 118,
      ((absDiffN
        ((∑ u ∈ Finset.range 118, getPacked18 rowR u * getPacked24 aMid2P u * getPacked18 (BTree.get 7 FRowT u) j) +
          totA25 + (getPacked18 rowR j + getPacked18 rowF j) * 24000000000)
        (SR50 + getPacked80 SF50P j + 2400000000000000) + 23999999) / 24000000) *
      getPacked44 aHiZP j ≤ 3000000000000 * 2100000000000 := by
    intro j hj
    have hdot_le := hdot_le_all j hj
    have hrf1 : getPacked18 rowR j ≤ 100000 := hR r hr j hj
    have hrf2 : getPacked18 rowF j ≤ 100000 := hF r hr j hj
    have hsf := hSF50_le j hj
    have hpos_le :
        (∑ u ∈ Finset.range 118, getPacked18 rowR u * getPacked24 aMid2P u * getPacked18 (BTree.get 7 FRowT u) j) +
          totA25 + (getPacked18 rowR j + getPacked18 rowF j) * 24000000000 ≤ 60000000000000000000 := by
      calc (∑ u ∈ Finset.range 118, getPacked18 rowR u * getPacked24 aMid2P u * getPacked18 (BTree.get 7 FRowT u) j) +
            totA25 + (getPacked18 rowR j + getPacked18 rowF j) * 24000000000
          ≤ 118 * (100000 * 4200000 * 100000) + 2500000000 * (118 * 4200000) +
            (100000 + 100000) * 24000000000 :=
            Nat.add_le_add (Nat.add_le_add hdot_le htot_le)
              (Nat.mul_le_mul_right _ (Nat.add_le_add hrf1 hrf2))
        _ ≤ 60000000000000000000 := by norm_num
    have hneg_le :
        SR50 + getPacked80 SF50P j + 2400000000000000 ≤ 60000000000000000000 := by
      calc SR50 + getPacked80 SF50P j + 2400000000000000
          ≤ 50000 * (118 * (100000 * 4200000)) + 50000 * 118 * 100000 * 4200000 + 2400000000000000 :=
            Nat.add_le_add_right (Nat.add_le_add hSR_le hsf) _
        _ ≤ 60000000000000000000 := by norm_num
    have habs : absDiffN
        ((∑ u ∈ Finset.range 118, getPacked18 rowR u * getPacked24 aMid2P u * getPacked18 (BTree.get 7 FRowT u) j) +
          totA25 + (getPacked18 rowR j + getPacked18 rowF j) * 24000000000)
        (SR50 + getPacked80 SF50P j + 2400000000000000) ≤ 60000000000000000000 :=
      absDiffN_le_of_le hpos_le hneg_le
    have hq_le : (absDiffN
        ((∑ u ∈ Finset.range 118, getPacked18 rowR u * getPacked24 aMid2P u * getPacked18 (BTree.get 7 FRowT u) j) +
          totA25 + (getPacked18 rowR j + getPacked18 rowF j) * 24000000000)
        (SR50 + getPacked80 SF50P j + 2400000000000000) + 23999999) / 24000000 ≤ 3000000000000 :=
      Nat.div_le_of_le_mul (le_trans (Nat.add_le_add_right habs 23999999) (by norm_num))
    exact Nat.mul_le_mul hq_le (hhiZ_le j hj)
  calc ∑ j ∈ Finset.range 118, _
      ≤ ∑ _j ∈ Finset.range 118, (3000000000000 * 2100000000000) :=
        Finset.sum_le_sum fun j hj => hterm_le j (Finset.mem_range.mp hj)
    _ = 118 * (3000000000000 * 2100000000000) := by simp
    _ < 2 ^ 96 := by norm_num

private lemma abs_div_mul_bound (e : ℝ) (p n a : ℕ)
    (hdiff : (p : ℝ) - (n : ℝ) = 24000000000000 * e) :
    |e| * ((a : ℝ) / 12000000000000) ≤
      ((((absDiffN p n + 23999999) / 24000000) * a : ℕ) : ℝ) / 12000000000000000000 := by
  have heq_abs : |e| = (absDiffN p n : ℝ) / 24000000000000 := by
    rw [absDiffN_real, hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24000000000000)]
    ring
  have hcl_eq : (absDiffN p n : ℝ) / 24000000 ≤ (((absDiffN p n + 23999999) / 24000000 : ℕ) : ℝ) := by
    have h := le_divCeilN (absDiffN p n) (by norm_num : 0 < 24000000)
    unfold divCeilN at h
    rw [show absDiffN p n + 24000000 - 1 = absDiffN p n + 23999999 by omega, Nat.cast_ofNat] at h
    exact h
  rw [heq_abs, Nat.cast_mul]
  have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcl_eq (by norm_num : (0 : ℝ) ≤ 1000000))
    (div_nonneg (Nat.cast_nonneg a) (by norm_num : (0 : ℝ) ≤ 12000000000000))
  calc ((absDiffN p n : ℝ) / 24000000000000) * ((a : ℝ) / 12000000000000)
      = ((absDiffN p n : ℝ) / 24000000 / 1000000) * ((a : ℝ) / 12000000000000) := by ring
    _ ≤ (((absDiffN p n + 23999999) / 24000000 : ℕ) : ℝ) / 1000000 * ((a : ℝ) / 12000000000000) := hmul
    _ = (((absDiffN p n + 23999999) / 24000000 : ℕ) : ℝ) * (a : ℝ) / 12000000000000000000 := by ring

private lemma numRP_bound_core (FRowT RRowT : BTree ℕ)
    (aLoSP aHiSP aHiZP aMid2P totA25 SF50P numRP z_packed i : ℕ)
    (haMid2_eq : ∀ u < 118, getPacked24 aMid2P u = getPacked24 aLoSP u + getPacked24 aHiSP u)
    (hhiZ_eq : ∀ j < 118, getPacked44 aHiZP j = getPacked24 aHiSP j * getPacked20 z_packed j)
    (hSF50_eq : ∀ j < 118, getPacked80 SF50P j =
      50000 * ∑ u ∈ Finset.range 118, getPacked18 (BTree.get 7 FRowT u) j * getPacked24 aMid2P u)
    (htotA25_eq : totA25 = 2500000000 * sumRangeN 118 (fun u => getPacked24 aMid2P u))
    (hnum_get : getPacked96 numRP i =
      ∑ j ∈ Finset.range 118,
        ((absDiffN
          ((∑ u ∈ Finset.range 118, getPacked18 (BTree.get 7 RRowT i) u * getPacked24 aMid2P u *
              getPacked18 (BTree.get 7 FRowT u) j) +
            totA25 + (getPacked18 (BTree.get 7 RRowT i) j + getPacked18 (BTree.get 7 FRowT i) j) * 24000000000)
          (50000 * sumRangeN 118 (fun u => getPacked18 (BTree.get 7 RRowT i) u * getPacked24 aMid2P u) +
            getPacked80 SF50P j + 2400000000000000) + 23999999) / 24000000) *
        getPacked44 aHiZP j) :
    let F_mid : ℕ → ℕ → ℝ := fun u j => (((getPacked18 (BTree.get 7 FRowT u) j : ℕ) : ℝ) - 50000) / 1000
    let R_mat : ℕ → ℕ → ℝ := fun i u => (((getPacked18 (BTree.get 7 RRowT i) u : ℕ) : ℝ) - 50000) / 1000
    let A_mid : ℕ → ℝ := fun u => (((getPacked24 aLoSP u : ℕ) : ℝ) + (getPacked24 aHiSP u : ℝ)) / 24000000
    let A_hi : ℕ → ℝ := fun j => (getPacked24 aHiSP j : ℝ) / 12000000
    let z : ℕ → ℝ := fun j => (getPacked20 z_packed j : ℝ) / 1000000
    let Eq_mat : ℕ → ℕ → ℝ := fun i j =>
      R_mat i j + F_mid i j + ∑ u ∈ Finset.range 118, R_mat i u * A_mid u * F_mid u j
    ∑ j ∈ Finset.range 118, |Eq_mat i j| * A_hi j * z j ≤
      ((divCeilN (getPacked96 numRP i) 12000000000000 : ℕ) : ℝ) / 1000000 := by
  intro F_mid R_mat A_mid A_hi z Eq_mat
  have hcl : ((getPacked96 numRP i : ℕ) : ℝ) / 12000000000000 / 1000000 ≤
      ((divCeilN (getPacked96 numRP i) 12000000000000 : ℕ) : ℝ) / 1000000 := by
    have h := div_le_div_of_nonneg_right
      (le_divCeilN (getPacked96 numRP i) (by norm_num : 0 < 12000000000000)) (by norm_num : (0 : ℝ) ≤ 1000000)
    rw [Nat.cast_ofNat] at h
    exact h
  have hterm_R : ∀ j < 118,
      |Eq_mat i j| * A_hi j * z j ≤
        ((((absDiffN
          ((∑ u ∈ Finset.range 118, getPacked18 (BTree.get 7 RRowT i) u * getPacked24 aMid2P u *
              getPacked18 (BTree.get 7 FRowT u) j) +
            totA25 + (getPacked18 (BTree.get 7 RRowT i) j + getPacked18 (BTree.get 7 FRowT i) j) * 24000000000)
          (50000 * sumRangeN 118 (fun u => getPacked18 (BTree.get 7 RRowT i) u * getPacked24 aMid2P u) +
            getPacked80 SF50P j + 2400000000000000) + 23999999) / 24000000) *
          getPacked44 aHiZP j : ℕ) : ℝ) / 12000000000000000000 := by
    intro j hj
    set pos := (∑ u ∈ Finset.range 118, getPacked18 (BTree.get 7 RRowT i) u * getPacked24 aMid2P u *
        getPacked18 (BTree.get 7 FRowT u) j) +
      totA25 + (getPacked18 (BTree.get 7 RRowT i) j + getPacked18 (BTree.get 7 FRowT i) j) * 24000000000
    set neg := 50000 * sumRangeN 118 (fun u => getPacked18 (BTree.get 7 RRowT i) u * getPacked24 aMid2P u) +
      getPacked80 SF50P j + 2400000000000000
    have hdiff : (pos : ℝ) - (neg : ℝ) = 24000000000000 * Eq_mat i j := by
      dsimp only [pos, neg, Eq_mat, R_mat, F_mid, A_mid]
      rw [htotA25_eq, sumRangeN_eq, sumRangeN_eq, hSF50_eq j hj]
      push_cast
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hsum_eq : ∑ u ∈ Finset.range 118,
          (24000000000000 : ℝ) * (((getPacked18 (BTree.get 7 RRowT i) u : ℝ) - 50000) / 1000 *
            (((getPacked24 aLoSP u : ℝ) + (getPacked24 aHiSP u : ℝ)) / 24000000) *
            (((getPacked18 (BTree.get 7 FRowT u) j : ℝ) - 50000) / 1000)) =
          (∑ u ∈ Finset.range 118, (getPacked18 (BTree.get 7 RRowT i) u : ℝ) * (getPacked24 aMid2P u : ℝ) *
              (getPacked18 (BTree.get 7 FRowT u) j : ℝ)) +
          (∑ u ∈ Finset.range 118, (2500000000 : ℝ) * (getPacked24 aMid2P u : ℝ)) -
          (∑ u ∈ Finset.range 118, (50000 : ℝ) * ((getPacked18 (BTree.get 7 RRowT i) u : ℝ) * (getPacked24 aMid2P u : ℝ))) -
          (∑ u ∈ Finset.range 118, (50000 : ℝ) * ((getPacked18 (BTree.get 7 FRowT u) j : ℝ) * (getPacked24 aMid2P u : ℝ))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hmu : (getPacked24 aMid2P u : ℝ) = (getPacked24 aLoSP u : ℝ) + (getPacked24 aHiSP u : ℝ) := by
          exact_mod_cast haMid2_eq u (Finset.mem_range.mp hu)
        rw [hmu]; ring
      have h4s : ∀ S1 S2 S3 S4 r f : ℝ,
          (S1 + S2 + (r + f) * 24000000000) - (S3 + S4 + 2400000000000000) =
            24000000000000 * ((r - 50000) / 1000) + 24000000000000 * ((f - 50000) / 1000) +
              (S1 + S2 - S3 - S4) := fun _ _ _ _ _ _ => by ring
      rw [hsum_eq]
      exact h4s _ _ _ _ _ _
    have hAhiZ : A_hi j * z j = (getPacked44 aHiZP j : ℝ) / 12000000000000 := by
      rw [hhiZ_eq j hj]; dsimp only [A_hi, z]; push_cast; ring
    rw [mul_assoc, hAhiZ]
    exact abs_div_mul_bound (Eq_mat i j) pos neg (getPacked44 aHiZP j) hdiff
  have hsum_R : ∑ j ∈ Finset.range 118, |Eq_mat i j| * A_hi j * z j ≤
      ((getPacked96 numRP i : ℕ) : ℝ) / 12000000000000 / 1000000 := by
    rw [hnum_get, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    have h := hterm_R j (Finset.mem_range.mp hj)
    rw [div_div, show (12000000000000 : ℝ) * 1000000 = 12000000000000000000 by norm_num]
    exact h
  exact le_trans hsum_R hcl

lemma numRP_spec {FRowT RRowT : BTree ℕ} {aLoP aHiP z_packed : ℕ}
    (hF : ∀ u < 118, ∀ j < 118, getPacked18 (BTree.get 7 FRowT u) j ≤ 100000)
    (hR : ∀ i < 118, ∀ u < 118, getPacked18 (BTree.get 7 RRowT i) u ≤ 100000)
    (haLo_le : ∀ q < 708, getPacked20 aLoP q ≤ 350000)
    (haHi_le : ∀ q < 708, getPacked20 aHiP q ≤ 350000)
    (hz_le : ∀ j < 118, getPacked20 z_packed j ≤ 1000000) :
    let aLoSP := mkALoSP aLoP
    let aHiSP := mkAHiSP aHiP
    let aHiZP := mkAHiZP aHiSP z_packed
    let numRP := mkNumRP FRowT RRowT aLoSP aHiSP aHiZP
    let F_mid : ℕ → ℕ → ℝ := fun u j => (((getPacked18 (BTree.get 7 FRowT u) j : ℕ) : ℝ) - 50000) / 1000
    let R_mat : ℕ → ℕ → ℝ := fun i u => (((getPacked18 (BTree.get 7 RRowT i) u : ℕ) : ℝ) - 50000) / 1000
    let A_mid : ℕ → ℝ := fun u => (((getPacked24 aLoSP u : ℕ) : ℝ) + (getPacked24 aHiSP u : ℝ)) / 24000000
    let A_hi : ℕ → ℝ := fun j => (getPacked24 aHiSP j : ℝ) / 12000000
    let z : ℕ → ℝ := fun j => (getPacked20 z_packed j : ℝ) / 1000000
    let Eq_mat : ℕ → ℕ → ℝ := fun i j =>
      R_mat i j + F_mid i j + ∑ u ∈ Finset.range 118, R_mat i u * A_mid u * F_mid u j
    ∀ i < 118,
      ∑ j ∈ Finset.range 118, |Eq_mat i j| * A_hi j * z j ≤
        ((divCeilN (getPacked96 numRP i) 12000000000000 : ℕ) : ℝ) / 1000000 := by
  intro aLoSP aHiSP aHiZP numRP F_mid R_mat A_mid A_hi z Eq_mat i hi
  rcases aLoS_aHiS_aHiZ_spec haLo_le haHi_le hz_le with ⟨hloS, hhiS, hhiZ⟩
  set aMid2P := packStrictDC 24 118 (fun u => getPacked24 aLoSP u + getPacked24 aHiSP u) 7 0
  have haMid2 : ∀ u < 118, getPacked24 aMid2P u = getPacked24 aLoSP u + getPacked24 aHiSP u ∧
      getPacked24 aMid2P u ≤ 4200000 := fun u hu => by
    have h1 : getPacked24 aMid2P u = getPacked24 aLoSP u + getPacked24 aHiSP u := by
      dsimp only [aMid2P]
      rw [getPacked24_eq, lane_packStrictDC 24 118 _ 7 (by norm_num) (fun k hk => by
        have hlo := (hloS k hk).2; have hhi := (hhiS k hk).2
        dsimp only [aLoSP, aHiSP]; omega) u, ite_eq_left hu]
    have hlo := (hloS u hu).2; have hhi := (hhiS u hu).2
    dsimp only [aLoSP, aHiSP] at h1 ⊢; omega
  set totA25 := 2500000000 * sumRangeN 118 (fun u => getPacked24 aMid2P u)
  have htot_le : totA25 ≤ 2500000000 * (118 * 4200000) := by
    dsimp only [totA25]; rw [sumRangeN_eq]
    exact Nat.mul_le_mul_left _ (by
      calc ∑ u ∈ Finset.range 118, getPacked24 aMid2P u
          ≤ ∑ _u ∈ Finset.range 118, 4200000 := Finset.sum_le_sum fun u hu => (haMid2 u (Finset.mem_range.mp hu)).2
        _ = 118 * 4200000 := by simp)
  set fRow64AT := BTree.ofFn (fun u =>
    match Nat.ble 118 u with
    | true => 0
    | false =>
      let fRow := BTree.get 7 FRowT u
      let f64 := packStrictDC 64 118 (fun j => getPacked18 fRow j) 7 0
      f64 * getPacked24 aMid2P u) 7 0
  have hfRow64AT : ∀ u < 118, BTree.get 7 fRow64AT u =
      packPoly 64 118 (fun j => getPacked18 (BTree.get 7 FRowT u) j * getPacked24 aMid2P u) := fun u hu => by
    dsimp only [fRow64AT]
    rw [BTree.get_ofFn _ 7 0 u (by omega), zero_add]
    have hble : Nat.ble 118 u = false := by
      cases hb : Nat.ble 118 u
      · rfl
      · have := Nat.le_of_ble_eq_true hb; omega
    rw [hble]
    dsimp only
    rw [packStrictDC_eq_packPoly 64 118 _ 7 (by norm_num), mul_comm, packPoly_smul]
    unfold packPoly
    exact Finset.sum_congr rfl fun j _ => by ring
  set sumF64A := sumRangeN 118 (fun u => BTree.get 7 fRow64AT u)
  have hsumF64A : sumF64A = packPoly 64 118 (fun j =>
      ∑ u ∈ Finset.range 118, getPacked18 (BTree.get 7 FRowT u) j * getPacked24 aMid2P u) := by
    dsimp only [sumF64A]
    rw [sumRangeN_eq]
    calc ∑ u ∈ Finset.range 118, BTree.get 7 fRow64AT u
        = ∑ u ∈ Finset.range 118,
            packPoly 64 118 (fun j => getPacked18 (BTree.get 7 FRowT u) j * getPacked24 aMid2P u) * 1 :=
          Finset.sum_congr rfl fun u hu => by rw [hfRow64AT u (Finset.mem_range.mp hu), mul_one]
      _ = packPoly 64 118 (fun j =>
            ∑ u ∈ Finset.range 118, getPacked18 (BTree.get 7 FRowT u) j * getPacked24 aMid2P u * 1) :=
          packPoly_sum_mul 118 _ _
      _ = packPoly 64 118 (fun j =>
            ∑ u ∈ Finset.range 118, getPacked18 (BTree.get 7 FRowT u) j * getPacked24 aMid2P u) := by
          unfold packPoly
          refine Finset.sum_congr rfl fun j _ => congrArg (· * 2 ^ (64 * j)) ?_
          exact Finset.sum_congr rfl fun u _ => mul_one _
  have hsumF_le : ∀ k < 118,
      ∑ u ∈ Finset.range 118, getPacked18 (BTree.get 7 FRowT u) k * getPacked24 aMid2P u ≤
        118 * (100000 * 4200000) := fun k hk => by
    calc ∑ u ∈ Finset.range 118, getPacked18 (BTree.get 7 FRowT u) k * getPacked24 aMid2P u
        ≤ ∑ _u ∈ Finset.range 118, (100000 * 4200000) :=
          Finset.sum_le_sum fun u hu => Nat.mul_le_mul (hF u (Finset.mem_range.mp hu) k hk) (haMid2 u (Finset.mem_range.mp hu)).2
      _ = 118 * (100000 * 4200000) := by simp
  have hsumF_lane : ∀ k < 118,
      Nat.land (sumF64A >>> (64 * k)) MASK_MAT =
        ∑ u ∈ Finset.range 118, getPacked18 (BTree.get 7 FRowT u) k * getPacked24 aMid2P u := fun k hk => by
    rw [land_shift_MASK_MAT, hsumF64A, lane_packPoly 64 118 _ (fun j hj => by
      have := hsumF_le j hj; omega), ite_eq_left hk]
  set SF50P := packStrictDC 80 118 (fun j =>
    50000 * Nat.land (sumF64A >>> (64 * j)) MASK_MAT) 7 0
  have hSF50 : ∀ j < 118, getPacked80 SF50P j =
      50000 * ∑ u ∈ Finset.range 118, getPacked18 (BTree.get 7 FRowT u) j * getPacked24 aMid2P u ∧
      getPacked80 SF50P j ≤ 50000 * 118 * 100000 * 4200000 := fun j hj => by
    have hbound : ∀ k < 118,
        50000 * Nat.land (sumF64A >>> (64 * k)) MASK_MAT ≤
          50000 * 118 * 100000 * 4200000 := fun k hk => by
      rw [hsumF_lane k hk]
      calc 50000 * ∑ u ∈ Finset.range 118, getPacked18 (BTree.get 7 FRowT u) k * getPacked24 aMid2P u
          ≤ 50000 * (118 * (100000 * 4200000)) := Nat.mul_le_mul_left _ (hsumF_le k hk)
        _ = 50000 * 118 * 100000 * 4200000 := by ring
    have h1 : getPacked80 SF50P j = 50000 * Nat.land (sumF64A >>> (64 * j)) MASK_MAT := by
      dsimp only [SF50P]
      rw [getPacked80_eq, lane_packStrictDC 80 118 _ 7 (by norm_num) (fun k hk => by have := hbound k hk; omega) j, ite_eq_left hj]
    rw [h1]
    exact ⟨by rw [hsumF_lane j hj], hbound j hj⟩
  have hrow_eq := numRP_row_spec FRowT RRowT fRow64AT aMid2P totA25 SF50P aHiZP
    hF hR (fun u hu => (haMid2 u hu).2) htot_le (fun j hj => (hSF50 j hj).2) (fun j hj => (hhiZ j hj).2) hfRow64AT
  have hnum_get : getPacked96 numRP i =
      ∑ j ∈ Finset.range 118,
        ((absDiffN
          ((∑ u ∈ Finset.range 118, getPacked18 (BTree.get 7 RRowT i) u * getPacked24 aMid2P u *
              getPacked18 (BTree.get 7 FRowT u) j) +
            totA25 + (getPacked18 (BTree.get 7 RRowT i) j + getPacked18 (BTree.get 7 FRowT i) j) * 24000000000)
          (50000 * sumRangeN 118 (fun u => getPacked18 (BTree.get 7 RRowT i) u * getPacked24 aMid2P u) +
            getPacked80 SF50P j + 2400000000000000) + 23999999) / 24000000) *
        getPacked44 aHiZP j := by
    have hmk : numRP = packStrictDC 96 118 (fun r =>
        let rowR := BTree.get 7 RRowT r
        let rowF := BTree.get 7 FRowT r
        let dotRow64 := sumRangeN 118 (fun u => BTree.get 7 fRow64AT u * getPacked18 rowR u)
        let SR50 := 50000 * sumRangeN 118 (fun u => getPacked18 rowR u * getPacked24 aMid2P u)
        sumRangeN 118 (fun j =>
          let dot_nat := Nat.land (dotRow64 >>> (64 * j)) MASK_MAT
          let r_sh := getPacked18 rowR j
          let f_sh := getPacked18 rowF j
          let pos := dot_nat + totA25 + (r_sh + f_sh) * 24000000000
          let neg := SR50 + getPacked80 SF50P j + 2400000000000000
          let eq_ij := (absDiffN pos neg + 23999999) / 24000000
          eq_ij * getPacked44 aHiZP j)) 7 0 := rfl
    rw [hmk, getPacked96_eq, lane_packStrictDC 96 118 _ 7 (by norm_num) (fun r hr => (hrow_eq r hr).2) i, ite_eq_left hi]
    exact (hrow_eq i hi).1
  exact numRP_bound_core FRowT RRowT aLoSP aHiSP aHiZP aMid2P totA25 SF50P numRP z_packed i
    (fun u hu => (haMid2 u hu).1) (fun j hj => (hhiZ j hj).1) (fun j hj => (hSF50 j hj).1) rfl hnum_get


/-! ### Section 5B: 1D `h2`/`h2p` Tables, Smeared `H34`/`F_mid`, and Full-SWAR Stage 6 Soundness -/

lemma h2_tables_spec {tL tR aLoP aHiP : ℕ}
    (haLo_le : ∀ q < 708, getPacked20 aLoP q ≤ 350000)
    (haHi_le : ∀ q < 708, getPacked20 aHiP q ≤ 350000) :
    (∀ s : ℕ, h2HiAllVal tL tR aHiP s ≤ 350000 ∧ h2Hi228Val tL tR aHiP s ≤ 350000 ∧
      h2LoAllVal tL tR aLoP s ≤ 350000) ∧
    (∀ d : ℕ, h2pHiAllVal aHiP d ≤ 350000 ∧ h2pHi228Val aHiP d ≤ 350000 ∧
      h2pLoAllVal aLoP d ≤ 350000) ∧
    (∀ s qz : ℕ, qz < 708 →
      (3 * (tL : ℤ) - 16 * (218 + (s : ℤ))) / 16 ≤ (qz : ℤ) →
      (qz : ℤ) ≤ (3 * (tR : ℤ) - 16 * (216 + (s : ℤ))) / 16 →
      getPacked20 aHiP qz ≤ h2HiAllVal tL tR aHiP s ∧
      (228 ≤ qz → getPacked20 aHiP qz ≤ h2Hi228Val tL tR aHiP s)) ∧
    (∀ s : ℕ, 0 < h2LoAllVal tL tR aLoP s →
      16 * (218 + s) < 3 * tL ∧ 3 * tR < 16 * (924 + s) ∧
      ∀ qz : ℕ, qz < 708 →
        (3 * (tL : ℤ) - 16 * (218 + (s : ℤ))) / 16 ≤ (qz : ℤ) →
        (qz : ℤ) ≤ (3 * (tR : ℤ) - 16 * (216 + (s : ℤ))) / 16 →
        h2LoAllVal tL tR aLoP s ≤ getPacked20 aLoP qz) ∧
    (∀ d qz : ℕ, qz < 708 → (d : ℤ) - 73 ≤ (qz : ℤ) → (qz : ℤ) ≤ (d : ℤ) - 71 →
      getPacked20 aHiP qz ≤ h2pHiAllVal aHiP d ∧
      (228 ≤ qz → getPacked20 aHiP qz ≤ h2pHi228Val aHiP d)) ∧
    (∀ d : ℕ, 0 < h2pLoAllVal aLoP d →
      73 ≤ d ∧ d + 2 ≤ 780 ∧
      ∀ qz : ℕ, qz < 708 → (d : ℤ) - 73 ≤ (qz : ℤ) → (qz : ℤ) ≤ (d : ℤ) - 71 →
        h2pLoAllVal aLoP d ≤ getPacked20 aLoP qz) := by
  have hfold_max_le : ∀ lo hi : ℕ, hi < 708 →
      foldIcc lo hi 0 (fun acc qz => maxN acc (getPacked20 aHiP qz)) ≤ 350000 := fun lo hi hhi => by
    have h := foldIcc_ind (P := fun _ acc => acc ≤ 350000) lo hi 0
      (fun acc qz => maxN acc (getPacked20 aHiP qz)) (by omega)
      (fun j acc _ hj ih => by rw [maxN_eq]; exact max_le ih (haHi_le j (by omega)))
    by_cases hle : lo ≤ hi
    · exact h.2 hle
    · rw [h.1 (by omega)]; omega
  have hfold_max_ge : ∀ lo hi qz : ℕ, lo ≤ qz → qz ≤ hi →
      getPacked20 aHiP qz ≤ foldIcc lo hi 0 (fun acc q => maxN acc (getPacked20 aHiP q)) := fun lo hi qz h1 h2 =>
    (foldIcc_ind (P := fun idx acc => qz < idx → getPacked20 aHiP qz ≤ acc) lo hi 0 _ (fun h => by omega)
      (fun j acc _ _ ih hlt => by
        rw [maxN_eq]
        by_cases heq : qz = j
        · subst heq; exact le_max_right _ _
        · exact le_trans (ih (by omega)) (le_max_left _ _))).2 (by omega) (by omega)
  have hfold_min_le : ∀ lo hi qz : ℕ, lo ≤ qz → qz ≤ hi →
      foldIcc lo hi 350001 (fun acc q => minN acc (getPacked20 aLoP q)) ≤ getPacked20 aLoP qz := fun lo hi qz h1 h2 =>
    (foldIcc_ind (P := fun idx acc => qz < idx → acc ≤ getPacked20 aLoP qz) lo hi 350001 _ (fun h => by omega)
      (fun j acc _ _ ih hlt => by
        rw [minN_eq]
        by_cases heq : qz = j
        · subst heq; exact min_le_right _ _
        · exact le_trans (min_le_left _ _) (ih (by omega)))).2 (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨?_, ?_, ?_⟩
    · unfold h2HiAllVal; dsimp only; cases Nat.ble (16 * (216 + s)) (3 * tR)
      · dsimp only; omega
      · dsimp only; exact hfold_max_le _ _ (by rw [minN_eq]; omega)
    · unfold h2Hi228Val; dsimp only; cases Nat.ble (16 * (216 + s)) (3 * tR)
      · dsimp only; omega
      · dsimp only; exact hfold_max_le _ _ (by rw [minN_eq]; omega)
    · unfold h2LoAllVal; dsimp only
      cases h1 : Nat.ble (16 * (218 + s) + 1) (3 * tL) && Nat.ble (3 * tR + 1) (16 * (924 + s)) &&
          Nat.ble (16 * (216 + s)) (3 * tR)
      · dsimp only; omega
      · dsimp only
        cases h2 : Nat.ble ((3 * tL - 16 * (218 + s)) / 16) (minN 707 ((3 * tR - 16 * (216 + s)) / 16)) &&
            Nat.ble ((3 * tL - 16 * (218 + s)) / 16 + 1) 708
        · dsimp only; omega
        · dsimp only
          simp only [Bool.and_eq_true, Nat.ble_eq] at h2
          exact le_trans (hfold_min_le _ _ _ le_rfl h2.1) (haLo_le _ (by omega))
  · intro d
    refine ⟨?_, ?_, ?_⟩
    · unfold h2pHiAllVal; dsimp only; cases Nat.ble 71 d
      · dsimp only; omega
      · dsimp only; exact hfold_max_le _ _ (by rw [minN_eq]; omega)
    · unfold h2pHi228Val; dsimp only; cases Nat.ble 71 d
      · dsimp only; omega
      · dsimp only; exact hfold_max_le _ _ (by rw [minN_eq]; omega)
    · unfold h2pLoAllVal; dsimp only
      cases h1 : Nat.ble 73 d && Nat.ble (d + 2) 780
      · dsimp only; omega
      · dsimp only
        simp only [Bool.and_eq_true, Nat.ble_eq] at h1
        exact le_trans (hfold_min_le _ _ (d - 73) le_rfl (by rw [minN_eq]; omega)) (haLo_le (d - 73) (by omega))
  · intro s qz hqz hlo hhi
    have hsubHi : 16 * (216 + s) ≤ 3 * tR := by omega
    have hble : Nat.ble (16 * (216 + s)) (3 * tR) = true := Nat.ble_eq.mpr hsubHi
    have hloN : (match Nat.ble (16 * (218 + s)) (3 * tL) with | true => (3 * tL - 16 * (218 + s)) / 16 | false => 0) ≤ qz := by
      cases hb : Nat.ble (16 * (218 + s)) (3 * tL)
      · dsimp only; omega
      · dsimp only
        have hle := Nat.le_of_ble_eq_true hb
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    have hhiN : qz ≤ minN 707 ((3 * tR - 16 * (216 + s)) / 16) := by rw [minN_eq]; omega
    constructor
    · unfold h2HiAllVal; dsimp only; rw [hble]; exact hfold_max_ge _ _ qz hloN hhiN
    · intro h228; unfold h2Hi228Val; dsimp only; rw [hble]
      exact hfold_max_ge _ _ qz (by rw [maxN_eq]; exact max_le h228 hloN) hhiN
  · intro s hpos
    unfold h2LoAllVal at hpos ⊢; dsimp only at hpos ⊢
    cases h1 : Nat.ble (16 * (218 + s) + 1) (3 * tL) && Nat.ble (3 * tR + 1) (16 * (924 + s)) &&
        Nat.ble (16 * (216 + s)) (3 * tR) with
    | false => rw [h1] at hpos; dsimp only at hpos; omega
    | true =>
      rw [h1] at hpos; dsimp only at hpos ⊢
      cases h2 : Nat.ble ((3 * tL - 16 * (218 + s)) / 16) (minN 707 ((3 * tR - 16 * (216 + s)) / 16)) &&
          Nat.ble ((3 * tL - 16 * (218 + s)) / 16 + 1) 708 with
      | false => rw [h2] at hpos; dsimp only at hpos; omega
      | true =>
        rw [h2] at hpos; dsimp only at hpos ⊢
        simp only [Bool.and_eq_true, Nat.ble_eq] at h1 h2
        refine ⟨by omega, by omega, fun qz hqz hlo hhi => ?_⟩
        exact hfold_min_le _ _ qz (by omega) (by rw [minN_eq]; omega)
  · intro d qz hqz hlo hhi
    have hd71 : 71 ≤ d := by omega
    have hble : Nat.ble 71 d = true := Nat.ble_eq.mpr hd71
    constructor
    · unfold h2pHiAllVal; dsimp only; rw [hble]; exact hfold_max_ge _ _ qz (by omega) (by rw [minN_eq]; omega)
    · intro h228; unfold h2pHi228Val; dsimp only; rw [hble]
      exact hfold_max_ge _ _ qz (by rw [maxN_eq]; omega) (by rw [minN_eq]; omega)
  · intro d hpos
    unfold h2pLoAllVal at hpos ⊢; dsimp only at hpos ⊢
    cases h1 : Nat.ble 73 d && Nat.ble (d + 2) 780 with
    | false => rw [h1] at hpos; dsimp only at hpos; omega
    | true =>
      rw [h1] at hpos; dsimp only at hpos ⊢
      simp only [Bool.and_eq_true, Nat.ble_eq] at h1
      refine ⟨h1.1, h1.2, fun qz hqz hlo hhi => hfold_min_le _ _ qz (by omega) (by rw [minN_eq]; omega)⟩

lemma lane_shift_mul (W x s q : ℕ) :
    lane W (x >>> (W * s)) q = lane W x (s + q) := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [lane_testBit, Nat.testBit_shiftRight]
  by_cases hb : b < W
  · simp only [decide_eq_true hb, Bool.true_and]
    rw [show W * s + (W * q + b) = W * (s + q) + b by ring]
  · simp [hb]

private lemma testBit_one_shiftLeft_sub_one (M k : ℕ) :
    ((1 <<< M) - 1).testBit k = decide (k < M) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private lemma testBit_sub_shiftLeft_mask (A B k : ℕ) (hAB : A ≤ B) :
    (((1 <<< B) - 1) - ((1 <<< A) - 1)).testBit k = decide (A ≤ k ∧ k < B) := by
  have hsub : ((1 <<< B) - 1) - ((1 <<< A) - 1) = (2 ^ (B - A) - 1) * 2 ^ A := by
    simp only [Nat.shiftLeft_eq, one_mul]
    have h1 : 2 ^ B = 2 ^ (B - A) * 2 ^ A := by rw [← pow_add, Nat.sub_add_cancel hAB]
    have h2 : 1 ≤ 2 ^ A := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ 2 ^ (B - A) := Nat.one_le_pow _ _ (by omega)
    have h4 : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by omega)
    zify [h2, h3, h4, show 2 ^ A - 1 ≤ 2 ^ B - 1 from
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hAB) 1]
    have h1Z : (2 : ℤ) ^ B = (2 : ℤ) ^ (B - A) * (2 : ℤ) ^ A := by exact_mod_cast h1
    rw [h1Z]; ring
  rw [hsub, Nat.mul_comm, Nat.testBit_two_pow_mul]
  by_cases hge : A ≤ k
  · simp only [decide_eq_true hge, Bool.true_and, Nat.testBit_two_pow_sub_one]
    by_cases hlt : k < B <;> simp [show k - A < B - A ↔ k < B by omega, hge, hlt]
  · simp [hge]

lemma lane_land_ALL708 (x q : ℕ) :
    lane 80 (Nat.land x ALL708_80) q = if q < 708 then lane 80 x q else 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [lane_testBit, testBit_land]
  split_ifs with hq
  · by_cases hb : b < 80
    · simp only [decide_eq_true hb, Bool.true_and]
      have hm : ALL708_80.testBit (80 * q + b) = true := by
        unfold ALL708_80; rw [testBit_one_shiftLeft_sub_one]
        exact decide_eq_true (by omega)
      rw [hm, Bool.and_true, lane_testBit, decide_eq_true hb, Bool.true_and]
    · simp [hb, lane_testBit]
  · simp only [Nat.zero_testBit]
    by_cases hb : b < 80
    · simp only [decide_eq_true hb, Bool.true_and]
      have hm : ALL708_80.testBit (80 * q + b) = false := by
        unfold ALL708_80; rw [testBit_one_shiftLeft_sub_one]
        exact decide_eq_false (by omega)
      rw [hm, Bool.and_false]
    · simp [hb]

lemma lane_land_LO228 (x q : ℕ) :
    lane 80 (Nat.land x LO228_80) q = if q < 228 then lane 80 x q else 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [lane_testBit, testBit_land]
  split_ifs with hq
  · by_cases hb : b < 80
    · simp only [decide_eq_true hb, Bool.true_and]
      have hm : LO228_80.testBit (80 * q + b) = true := by
        unfold LO228_80; rw [testBit_one_shiftLeft_sub_one]
        exact decide_eq_true (by omega)
      rw [hm, Bool.and_true, lane_testBit, decide_eq_true hb, Bool.true_and]
    · simp [hb, lane_testBit]
  · simp only [Nat.zero_testBit]
    by_cases hb : b < 80
    · simp only [decide_eq_true hb, Bool.true_and]
      have hm : LO228_80.testBit (80 * q + b) = false := by
        unfold LO228_80; rw [testBit_one_shiftLeft_sub_one]
        exact decide_eq_false (by omega)
      rw [hm, Bool.and_false]
    · simp [hb]

lemma lane_land_HI480 (x q : ℕ) :
    lane 80 (Nat.land x HI480_80) q = if 228 ≤ q ∧ q < 708 then lane 80 x q else 0 := by
  have hbit : ∀ k, HI480_80.testBit k = decide (80 * 228 ≤ k ∧ k < 80 * 708) := fun k => by
    unfold HI480_80 ALL708_80 LO228_80
    exact testBit_sub_shiftLeft_mask (80 * 228) (80 * 708) k (by omega)
  apply Nat.eq_of_testBit_eq; intro b
  simp only [lane_testBit, testBit_land, hbit]
  split_ifs with hq
  · by_cases hb : b < 80
    · simp [hb, lane_testBit, show 80 * 228 ≤ 80 * q + b ∧ 80 * q + b < 80 * 708 by omega]
    · simp [hb, lane_testBit]
  · simp only [Nat.zero_testBit]
    by_cases hb : b < 80
    · simp [hb, show ¬(80 * 228 ≤ 80 * q + b ∧ 80 * q + b < 80 * 708) by omega]
    · simp [hb]

lemma lane_land_packPoly_mask {N : ℕ} (x : ℕ) (p : ℕ → Bool) (q : ℕ) :
    lane 80 (Nat.land x (packPoly 80 N (fun k => if p k then 2 ^ 80 - 1 else 0))) q =
      if q < N ∧ p q = true then lane 80 x q else 0 := by
  have hlt : ∀ k < N, (if p k then 2 ^ 80 - 1 else 0) < 2 ^ 80 := fun k _ => by split_ifs <;> norm_num
  apply Nat.eq_of_testBit_eq; intro b
  simp only [lane_testBit, testBit_land]
  by_cases hb : b < 80
  · have hmask : (packPoly 80 N (fun k => if p k then 2 ^ 80 - 1 else 0)).testBit (80 * q + b) =
        decide (q < N ∧ p q = true) := by
      have h1 := lane_testBit 80 (packPoly 80 N (fun k => if p k then 2 ^ 80 - 1 else 0)) q b
      rw [decide_eq_true hb, Bool.true_and] at h1
      rw [← h1, lane_packPoly 80 N _ hlt q]
      by_cases hq : q < N
      · rw [ite_eq_left hq]
        cases hp : p q
        · simp [hq]
        · simp only [↓reduceIte, hq, and_self, decide_true]
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hb
      · rw [ite_eq_right hq]; simp [hq]
    rw [decide_eq_true hb, Bool.true_and, hmask]
    by_cases hqp : q < N ∧ p q = true
    · rw [ite_eq_left hqp, decide_eq_true hqp, Bool.and_true, lane_testBit, decide_eq_true hb, Bool.true_and]
    · rw [ite_eq_right hqp, decide_eq_false hqp, Bool.and_false, Nat.zero_testBit]
  · split_ifs <;> simp [hb, lane_testBit]

private lemma sum_range_mul_six (n : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (n * 6), f k = ∑ j ∈ Finset.range n, ∑ s ∈ Finset.range 6, f (6 * j + s) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    rw [Finset.sum_range_succ (fun j => ∑ s ∈ Finset.range 6, f (6 * j + s)) m]
    congr 1
    refine Finset.sum_congr rfl fun s _ => by rw [Nat.mul_comm m 6]

lemma lane_land_MASK6_80 (x q : ℕ) :
    lane 80 (Nat.land x MASK6_80) q = if q < 708 ∧ q % 6 = 0 then lane 80 x q else 0 := by
  have hM : MASK6_80 = packPoly 80 708 (fun k => if Nat.beq (k % 6) 0 then 2 ^ 80 - 1 else 0) := by
    unfold MASK6_80 U480_118 MASK80
    rw [unitMask_eq_packPoly 480 118 (by norm_num),
      show (1 <<< 80) - 1 = 2 ^ 80 - 1 by rw [Nat.shiftLeft_eq, one_mul]]
    rw [show packPoly 480 118 (fun _ => 1) = ∑ j ∈ Finset.range 118, 1 * 2 ^ (480 * j) from rfl,
      Finset.sum_mul]
    have hsplit : packPoly 80 708 (fun k => if Nat.beq (k % 6) 0 then 2 ^ 80 - 1 else 0) =
        ∑ j ∈ Finset.range 118, ∑ s ∈ Finset.range 6,
          (if Nat.beq ((6 * j + s) % 6) 0 then 2 ^ 80 - 1 else 0) * 2 ^ (80 * (6 * j + s)) := by
      unfold packPoly
      rw [show (708 : ℕ) = 118 * 6 by rfl]
      exact sum_range_mul_six 118 _
    rw [hsplit]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : Nat.beq ((6 * j + 0) % 6) 0 = true := by simp
    have h1 : Nat.beq ((6 * j + 1) % 6) 0 = false := by
      have : (6 * j + 1) % 6 = 1 := by omega
      rw [this]; rfl
    have h2 : Nat.beq ((6 * j + 2) % 6) 0 = false := by
      have : (6 * j + 2) % 6 = 2 := by omega
      rw [this]; rfl
    have h3 : Nat.beq ((6 * j + 3) % 6) 0 = false := by
      have : (6 * j + 3) % 6 = 3 := by omega
      rw [this]; rfl
    have h4 : Nat.beq ((6 * j + 4) % 6) 0 = false := by
      have : (6 * j + 4) % 6 = 4 := by omega
      rw [this]; rfl
    have h5 : Nat.beq ((6 * j + 5) % 6) 0 = false := by
      have : (6 * j + 5) % 6 = 5 := by omega
      rw [this]; rfl
    rw [h0, h1, h2, h3, h4, h5]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, one_mul]
    rw [show 80 * (6 * j) = 480 * j by ring, Nat.mul_comm]
  rw [hM, lane_land_packPoly_mask]
  have hiff : (q < 708 ∧ Nat.beq (q % 6) 0 = true) ↔ (q < 708 ∧ q % 6 = 0) := by
    simp [Nat.beq_eq]
  by_cases h : q < 708 ∧ q % 6 = 0
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]

lemma lane_480_of_MASK6_80 {x : ℕ} (_hx : ∀ q < 708, q % 6 = 0 → lane 80 x q < 2 ^ 80)
    (j : ℕ) (hj : j < 118) :
    lane 480 (Nat.land x MASK6_80) j = lane 80 x (6 * j) := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [lane_testBit]
  by_cases hb80 : b < 80
  · rw [decide_eq_true (show b < 480 by omega), Bool.true_and]
    have h1 := lane_testBit 80 (Nat.land x MASK6_80) (6 * j) b
    rw [decide_eq_true hb80, Bool.true_and, lane_land_MASK6_80, ite_eq_left (by omega), lane_testBit,
      decide_eq_true hb80, Bool.true_and] at h1
    rw [show 480 * j + b = 80 * (6 * j) + b by ring, ← h1]
    rw [lane_testBit, decide_eq_true hb80, Bool.true_and]
  · have hrhs : (lane 80 x (6 * j)).testBit b = false := by
      rw [lane_testBit, decide_eq_false hb80, Bool.false_and]
    rw [hrhs]
    by_cases hb480 : b < 480
    · rw [decide_eq_true hb480, Bool.true_and]
      set s := b / 80
      set r := b % 80
      have hs : 1 ≤ s ∧ s < 6 := by omega
      have hr : r < 80 := by omega
      have h1 := lane_testBit 80 (Nat.land x MASK6_80) (6 * j + s) r
      rw [decide_eq_true hr, Bool.true_and, lane_land_MASK6_80, ite_eq_right (by omega), Nat.zero_testBit] at h1
      rw [show 480 * j + b = 80 * (6 * j + s) + r by omega]; exact h1.symm
    · rw [decide_eq_false hb480, Bool.false_and]

lemma h34Row80_fmRow80_spec {FRowT h34LoColT h34HiColT : BTree ℕ}
    (hF : ∀ i < 118, ∀ j < 118, getPacked18 (BTree.get 7 FRowT i) j ≤ 100000)
    (hh34 : ∀ i < 118, ∀ j < 118,
      (if i ≤ j then getPacked30 (BTree.get 7 h34LoColT j) i else getPacked30 (BTree.get 7 h34LoColT i) j) ≤
        (if i ≤ j then getPacked30 (BTree.get 7 h34HiColT j) i else getPacked30 (BTree.get 7 h34HiColT i) j) ∧
      (if i ≤ j then getPacked30 (BTree.get 7 h34HiColT j) i else getPacked30 (BTree.get 7 h34HiColT i) j) ≤ 1000000000) :
    let h34LoN : ℕ → ℕ → ℕ := fun i j =>
      if i ≤ j then getPacked30 (BTree.get 7 h34LoColT j) i else getPacked30 (BTree.get 7 h34LoColT i) j
    let h34HiN : ℕ → ℕ → ℕ := fun i j =>
      if i ≤ j then getPacked30 (BTree.get 7 h34HiColT j) i else getPacked30 (BTree.get 7 h34HiColT i) j
    let h34LoT := BTree.ofFn (fun i =>
      match Nat.ble 118 i with
      | true => 0
      | false => mkH34Row80 h34LoColT i) 7 0
    let h34HiT := BTree.ofFn (fun i =>
      match Nat.ble 118 i with
      | true => 0
      | false => mkH34Row80 h34HiColT i) 7 0
    let h34LoAdjT := BTree.ofFn (fun r =>
      match Nat.ble 117 r with
      | true => 0
      | false => swarMin80 G80_708 (BTree.get 7 h34LoT r) (BTree.get 7 h34LoT (r + 1))) 7 0
    let h34HiAdjT := BTree.ofFn (fun r =>
      match Nat.ble 117 r with
      | true => 0
      | false => swarMax80 G80_708 (BTree.get 7 h34HiT r) (BTree.get 7 h34HiT (r + 1))) 7 0
    (∀ i < 118,
      BTree.get 7 h34LoT i = packPoly 80 708 (fun ql => h34LoN i (ql / 6))) ∧
    (∀ i < 118,
      BTree.get 7 h34HiT i = packPoly 80 708 (fun ql => h34HiN i (ql / 6))) ∧
    (∀ r < 117,
      BTree.get 7 h34LoAdjT r = packPoly 80 708 (fun ql => min (h34LoN r (ql / 6)) (h34LoN (r + 1) (ql / 6)))) ∧
    (∀ r < 117,
      BTree.get 7 h34HiAdjT r = packPoly 80 708 (fun ql => max (h34HiN r (ql / 6)) (h34HiN (r + 1) (ql / 6)))) ∧
    (∀ i < 118, ∀ ql,
      lane 80 (mkFMRow80 (BTree.get 7 FRowT i)) ql =
        if ql < 708 then 199950000000000000 + getPacked18 (BTree.get 7 FRowT i) (ql / 6) * 1000000000 else 0) := by
  intro h34LoN h34HiN h34LoT h34HiT h34LoAdjT h34HiAdjT
  have hmk_row : ∀ (colT : BTree ℕ) (i : ℕ),
      mkH34Row80 colT i = packPoly 80 708 (fun ql =>
        if i ≤ ql / 6 then getPacked30 (BTree.get 7 colT (ql / 6)) i else getPacked30 (BTree.get 7 colT i) (ql / 6)) := by
    intro colT i
    unfold mkH34Row80 SMEAR6_80; dsimp only
    rw [packStrictDC_eq_packPoly 480 118 _ 7 (by norm_num)]
    trans (packPoly 480 118 (fun j =>
        if i ≤ j then getPacked30 (BTree.get 7 colT j) i else getPacked30 (BTree.get 7 colT i) j) * unitMask 80 6)
    · refine congrArg (· * unitMask 80 6) ?_
      unfold packPoly
      refine Finset.sum_congr rfl fun j _ => congrArg (· * 2 ^ (480 * j)) ?_
      dsimp only
      cases hb : Nat.ble i j
      · dsimp only; rw [ite_eq_right (by have := lt_of_ble_eq_false hb; omega)]
      · dsimp only; rw [ite_eq_left (Nat.le_of_ble_eq_true hb)]
    · exact smear6_eq_packPoly 80 118 (by norm_num) _
  have hble_false : ∀ {a b : ℕ}, b < a → Nat.ble a b = false := fun {a b} h => by
    cases hb : Nat.ble a b
    · rfl
    · have := Nat.le_of_ble_eq_true hb; omega
  have hlo_row : ∀ i < 118, BTree.get 7 h34LoT i = packPoly 80 708 (fun ql => h34LoN i (ql / 6)) := fun i hi => by
    dsimp only [h34LoT]
    rw [BTree.get_ofFn _ 7 0 i (by omega), zero_add, hble_false hi]
    exact hmk_row h34LoColT i
  have hhi_row : ∀ i < 118, BTree.get 7 h34HiT i = packPoly 80 708 (fun ql => h34HiN i (ql / 6)) := fun i hi => by
    dsimp only [h34HiT]
    rw [BTree.get_ofFn _ 7 0 i (by omega), zero_add, hble_false hi]
    exact hmk_row h34HiColT i
  have hG80 : G80_708 = packPoly 80 708 (fun _ => if (fun _ => true) 0 then 2 ^ 79 else 0) := by
    unfold G80_708; exact guardMask_eq_packPoly 80 708 (by norm_num)
  have hlo_adj : ∀ r < 117,
      BTree.get 7 h34LoAdjT r =
        packPoly 80 708 (fun ql => min (h34LoN r (ql / 6)) (h34LoN (r + 1) (ql / 6))) := fun r hr => by
    dsimp only [h34LoAdjT]
    rw [BTree.get_ofFn _ 7 0 r (by omega), zero_add, hble_false hr]
    dsimp only
    have h1 := hlo_row r (by omega)
    have h2 := hlo_row (r + 1) (by omega)
    have hb1 : ∀ ql < 708, h34LoN r (ql / 6) < 2 ^ 79 := fun ql hql => by
      have := le_trans (hh34 r (by omega) (ql / 6) (by omega)).1 (hh34 r (by omega) (ql / 6) (by omega)).2
      dsimp only [h34LoN]; omega
    have hb2 : ∀ ql < 708, h34LoN (r + 1) (ql / 6) < 2 ^ 79 := fun ql hql => by
      have := le_trans (hh34 (r + 1) (by omega) (ql / 6) (by omega)).1 (hh34 (r + 1) (by omega) (ql / 6) (by omega)).2
      dsimp only [h34LoN]; omega
    rw [swarMin80_spec (N := 708) (fun _ => true) hG80
      (h1 ▸ packPoly_lt 80 708 _ fun k hk => lt_trans (hb1 k hk) (by norm_num))
      (h2 ▸ packPoly_lt 80 708 _ fun k hk => lt_trans (hb2 k hk) (by norm_num))
      (fun k hk => by rw [h1, lane_packPoly 80 708 _ (fun q hq => lt_trans (hb1 q hq) (by norm_num)), ite_eq_left hk]; exact hb1 k hk)
      (fun k hk => by rw [h2, lane_packPoly 80 708 _ (fun q hq => lt_trans (hb2 q hq) (by norm_num)), ite_eq_left hk]; exact hb2 k hk)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
    unfold packPoly
    refine Finset.sum_congr rfl fun ql hql => ?_
    congr 1; dsimp only
    have hql' := Finset.mem_range.mp hql
    rw [h1, h2, lane_packPoly 80 708 _ (fun q hq => lt_trans (hb1 q hq) (by norm_num)),
      lane_packPoly 80 708 _ (fun q hq => lt_trans (hb2 q hq) (by norm_num)), ite_eq_left hql', ite_eq_left hql']
  have hhi_adj : ∀ r < 117,
      BTree.get 7 h34HiAdjT r =
        packPoly 80 708 (fun ql => max (h34HiN r (ql / 6)) (h34HiN (r + 1) (ql / 6))) := fun r hr => by
    dsimp only [h34HiAdjT]
    rw [BTree.get_ofFn _ 7 0 r (by omega), zero_add, hble_false hr]
    dsimp only
    have h1 := hhi_row r (by omega)
    have h2 := hhi_row (r + 1) (by omega)
    have hb1 : ∀ ql < 708, h34HiN r (ql / 6) < 2 ^ 79 := fun ql hql => by
      have := (hh34 r (by omega) (ql / 6) (by omega)).2
      dsimp only [h34HiN]; omega
    have hb2 : ∀ ql < 708, h34HiN (r + 1) (ql / 6) < 2 ^ 79 := fun ql hql => by
      have := (hh34 (r + 1) (by omega) (ql / 6) (by omega)).2
      dsimp only [h34HiN]; omega
    rw [swarMax80_spec (N := 708) (fun _ => true) hG80
      (h1 ▸ packPoly_lt 80 708 _ fun k hk => lt_trans (hb1 k hk) (by norm_num))
      (h2 ▸ packPoly_lt 80 708 _ fun k hk => lt_trans (hb2 k hk) (by norm_num))
      (fun k hk => by rw [h1, lane_packPoly 80 708 _ (fun q hq => lt_trans (hb1 q hq) (by norm_num)), ite_eq_left hk]; exact hb1 k hk)
      (fun k hk => by rw [h2, lane_packPoly 80 708 _ (fun q hq => lt_trans (hb2 q hq) (by norm_num)), ite_eq_left hk]; exact hb2 k hk)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
    unfold packPoly
    refine Finset.sum_congr rfl fun ql hql => ?_
    congr 1; dsimp only
    have hql' := Finset.mem_range.mp hql
    rw [h1, h2, lane_packPoly 80 708 _ (fun q hq => lt_trans (hb1 q hq) (by norm_num)),
      lane_packPoly 80 708 _ (fun q hq => lt_trans (hb2 q hq) (by norm_num)), ite_eq_left hql', ite_eq_left hql']
  refine ⟨hlo_row, hhi_row, hlo_adj, hhi_adj, ?_⟩
  · intro i hi ql
    unfold mkFMRow80 FM_BASE_VEC U80_708 SMEAR6_80; dsimp only
    have hbase : 199950000000000000 * unitMask 80 708 = packPoly 80 708 (fun _ => 199950000000000000) :=
      mul_unitMask_eq_packPoly 80 708 199950000000000000 (by norm_num)
    have hc : packStrictDC 480 118 (fun j => getPacked18 (BTree.get 7 FRowT i) j * 1000000000) 7 0 * unitMask 80 6 =
        packPoly 80 708 (fun q => getPacked18 (BTree.get 7 FRowT i) (q / 6) * 1000000000) := by
      rw [packStrictDC_eq_packPoly 480 118 _ 7 (by norm_num)]
      exact smear6_eq_packPoly 80 118 (by norm_num) _
    rw [hbase, hc, packPoly_add, lane_packPoly 80 708 _ (fun q hq => by have := hF i hi (q / 6) (by omega); omega)]

end Erdos390Stage4ShellsCertCheck
