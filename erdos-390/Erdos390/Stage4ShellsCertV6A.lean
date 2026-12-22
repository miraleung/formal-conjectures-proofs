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

public import Erdos390.Stage4ShellsCertDec

set_option Elab.async false

@[expose] public section

namespace Erdos390Stage4ShellsCertDec

open Erdos390Stage4ShellsCertPure

local notation "ℕ" => Nat

section V6AProofs

attribute [local irreducible]
  W_POLY OFF_RES OFF_UR D_S3_S6 C2_MUL_S3 C3_MUL_S3
  MASK18 MASK20 MASK24 MASK30 MASK32 MASK40 MASK42 MASK44
  MASK66 MASK80 MASK86 MASK96 MASK128 MASK130 MASK170 MASK_MAT
  GUARD_ALL_708 SMEAR6_POLY MASK_POLY MASK1000_POLY MASK12_POLY
  MASK6_118 GUARD6_118 C2_MUL_H34 D_H34_S6
  G80_708 ALL708_80 LO228_80 HI480_80 SMEAR6_80 MASK6_80 G6_80
  OFF_12_VEC BLO_MIN_VEC BHI_MAX_VEC FM_BASE_VEC U20_708 G20_708 U18_118 G18_118
attribute [local irreducible] packH34ColAux packH34ColAuxS checkH34HalfSwar checkH34HalfSwarS

/-! #### Part 1: Q0, Q1a, Q1b, Q1c, Q2a, Q2b Soundness Proofs -/

theorem mask32_eq : MASK32 = (1 <<< 32) - 1 := by
  unfold MASK32; decide

theorem mask40_eq : MASK40 = (1 <<< 40) - 1 := by
  unfold MASK40; decide

theorem U20_708_eq : U20_708 = unitMaskRec 20 708 := by
  unfold U20_708; exact unitMask_eq_rec 20 708 (by omega)

theorem listOfFn_append_cons {α : Type} (f : ℕ → α) (n : ℕ) (acc : List α) :
    listOfFn f n 0 ++ f n :: acc = listOfFn f (n + 1) 0 ++ acc := by
  have h1 : listOfFn f (n + 1) 0 = listOfFn f n 0 ++ [f n] := by
    simpa only [Nat.zero_add] using listOfFn_succ_right f n 0
  rw [h1, List.append_assoc]; rfl

theorem const_mul_unitMaskRec20_spec (c : ℕ) (hc : c < 2 ^ 19) :
    ∀ n,
      (∀ q < n, getPacked20 (c * unitMaskRec 20 n) q = c) ∧
      c * unitMaskRec 20 n < 2 ^ (20 * n) ∧
      Nat.land (c * unitMaskRec 20 n) (guardMaskRec 20 n) = 0
  | 0 => by
    refine ⟨fun q hq => by omega, ?_, ?_⟩
    · simp [unitMaskRec]
    · simp [unitMaskRec, guardMaskRec]
  | n + 1 => by
    rcases const_mul_unitMaskRec20_spec c hc n with ⟨hq_ih, hlt_ih, hg_ih⟩
    have hc20 : c < 2 ^ 20 := by omega
    have hmul : c * unitMaskRec 20 (n + 1) = c + 2 ^ 20 * (c * unitMaskRec 20 n) := by
      simp only [unitMaskRec, Nat.mul_add, Nat.mul_one, Nat.shiftLeft_eq]
      rw [Nat.mul_comm (2 ^ 20), Nat.mul_assoc]
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rw [hmul]
      cases q with
      | zero =>
        unfold getPacked20
        rw [Nat.mul_zero, Nat.shiftRight_zero, mask20_eq, land_eq_and, one_shiftLeft_eq_pow,
            Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc20]
      | succ q' =>
        unfold getPacked20
        rw [Nat.shiftRight_eq_div_pow, show 20 * (q' + 1) = 20 + 20 * q' by omega,
            Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_comm c,
            Nat.mul_add_div (Nat.two_pow_pos 20), Nat.div_eq_of_lt hc20, Nat.add_zero,
            ← Nat.shiftRight_eq_div_pow]
        exact hq_ih q' (by omega)
    · rw [hmul, show 20 * (n + 1) = 20 + 20 * n by omega, Nat.pow_add]
      have hle1 : c * unitMaskRec 20 n + 1 ≤ 2 ^ (20 * n) := hlt_ih
      have hle2 : 2 ^ 20 * (c * unitMaskRec 20 n + 1) ≤ 2 ^ 20 * 2 ^ (20 * n) :=
        Nat.mul_le_mul_left _ hle1
      rw [Nat.mul_add, Nat.mul_one] at hle2
      rw [Nat.add_comm c]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc20 _) hle2
    · rw [hmul]
      apply Nat.eq_of_testBit_eq; intro k
      rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit, guardMaskRec_testBit 20 (by omega) (n + 1) k]
      by_cases hk : k < 20
      · rw [testBit_add_mul_two_pow_lt c (c * unitMaskRec 20 n) 20 k hk]
        by_cases h19 : k = 19
        · subst h19
          have hc19 : c.testBit 19 = false := Nat.testBit_lt_two_pow hc
          simp [hc19]
        · have hne : k % 20 ≠ 19 := by omega
          simp [hne]
      · have hge : 20 ≤ k := by omega
        rw [testBit_add_mul_two_pow_ge c (c * unitMaskRec 20 n) 20 k hc20 hge]
        have hprev := congrArg (fun v => v.testBit (k - 20)) hg_ih
        rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit,
            guardMaskRec_testBit 20 (by omega) n (k - 20)] at hprev
        have hd : k / 20 < n + 1 ↔ (k - 20) / 20 < n := by omega
        have hm : k % 20 = 19 ↔ (k - 20) % 20 = 19 := by omega
        have hd_eq : decide (k / 20 < n + 1) = decide ((k - 20) / 20 < n) := by
          by_cases h1 : (k - 20) / 20 < n <;> simp [hd, h1]
        have hm_eq : decide (k % 20 = 19) = decide ((k - 20) % 20 = 19) := by
          by_cases h1 : (k - 20) % 20 = 19 <;> simp [hm, h1]
        rw [hd_eq, hm_eq]
        exact hprev

theorem allRangeAux_elim (p : ℕ → Bool) :
    ∀ (k start : ℕ), allRangeAux p k start = true →
      ∀ i, start ≤ i → i < start + k → p i = true
  | 0, _, _, _, h1, h2 => by omega
  | k + 1, start, h, i, h1, h2 => by
    unfold allRangeAux at h
    cases hp : p start
    · rw [hp] at h; exact Bool.noConfusion h
    · rw [hp] at h
      by_cases hi : i = start
      · subst hi; exact hp
      · exact allRangeAux_elim p k (start + 1) h i (by omega) (by omega)

theorem allRangeAux_of_forall (p : ℕ → Bool) :
    ∀ (k start : ℕ), (∀ i, start ≤ i → i < start + k → p i = true) →
      allRangeAux p k start = true
  | 0, _, _ => rfl
  | k + 1, start, h => by
    unfold allRangeAux
    rw [h start (Nat.le_refl _) (by omega)]
    exact allRangeAux_of_forall p k (start + 1) (fun i h1 h2 => h i (by omega) (by omega))

theorem packStrictDC_lt_n (W n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ W) :
    ∀ (d i0 : ℕ), packStrictDC W n f d i0 < 2 ^ (W * (n - i0))
  | 0, i0 => by
    simp only [packStrictDC]
    cases h : Nat.ble (i0 + 1) n
    · dsimp only []; exact Nat.two_pow_pos _
    · dsimp only []
      have hlt : i0 < n := Nat.le_of_ble_eq_true h
      have hle : W ≤ W * (n - i0) := by
        have h1 : 1 ≤ n - i0 := by omega
        calc W = W * 1 := (Nat.mul_one W).symm
          _ ≤ W * (n - i0) := Nat.mul_le_mul_left W h1
      exact Nat.lt_of_lt_of_le (hf i0 hlt) (Nat.pow_le_pow_right (by omega) hle)
  | d + 1, i0 => by
    simp only [packStrictDC]
    have hpow : 1 <<< d = 2 ^ d := one_shiftLeft_eq_pow d
    cases hble : Nat.ble n (i0 + (1 <<< d))
    · dsimp only []
      have hgt : i0 + 2 ^ d < n := by rw [hpow] at hble; exact lt_of_ble_false hble
      have hlo : packStrictDC W n f d i0 < 2 ^ (W * 2 ^ d) := packStrictDC_lt W n f hf d i0
      have hhi : packStrictDC W n f d (i0 + 2 ^ d) < 2 ^ (W * (n - (i0 + 2 ^ d))) :=
        packStrictDC_lt_n W n f hf d (i0 + 2 ^ d)
      rw [hpow, Nat.shiftLeft_eq]
      have hsub_eq : n - i0 = 2 ^ d + (n - (i0 + 2 ^ d)) := by
        generalize 2 ^ d = m at hgt ⊢; omega
      have hexp : W * (n - i0) = W * 2 ^ d + W * (n - (i0 + 2 ^ d)) := by
        rw [← Nat.mul_add, hsub_eq]
      rw [hexp, Nat.pow_add]
      have hle1 : packStrictDC W n f d (i0 + 2 ^ d) + 1 ≤ 2 ^ (W * (n - (i0 + 2 ^ d))) := hhi
      have hmul : (packStrictDC W n f d (i0 + 2 ^ d) + 1) * 2 ^ (W * 2 ^ d) ≤
          2 ^ (W * (n - (i0 + 2 ^ d))) * 2 ^ (W * 2 ^ d) :=
        Nat.mul_le_mul_right _ hle1
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (W * (n - (i0 + 2 ^ d))))] at hmul
      rw [Nat.add_comm (packStrictDC W n f d i0)]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlo _) hmul
    · dsimp only []
      exact packStrictDC_lt_n W n f hf d i0

theorem allRangeAux_shift (p : ℕ → Bool) :
    ∀ (k start : ℕ), allRangeAux (fun i => p (i + 1)) k start = allRangeAux p k (start + 1)
  | 0, _ => rfl
  | k + 1, start => by
    simp only [allRangeAux]
    cases p (start + 1)
    · rfl
    · exact allRangeAux_shift p k (start + 1)

theorem checkBrRowsBasic_eq (loBr hiBr maskBr g20 : ℕ) :
    ∀ (k : ℕ) (rows : List ℕ),
      checkBrRowsBasic loBr hiBr maskBr g20 k rows =
        allRangeAux (fun r =>
          let row := Nat.land (listGetDGen 0 rows r) maskBr
          Nat.beq (Nat.land row g20) 0 && swarLe g20 loBr row && swarLe g20 row hiBr) k 0
  | 0, _ => rfl
  | k + 1, [] => by
    simp only [checkBrRowsBasic, allRangeAux]
    have h0 : listGetDGen 0 ([] : List ℕ) 0 = 0 := rfl
    have h0m : Nat.land 0 maskBr = 0 := by rw [land_eq_and]; exact Nat.zero_and _
    rw [h0, h0m]
    cases hb : (Nat.beq (Nat.land 0 g20) 0 && swarLe g20 loBr 0 && swarLe g20 0 hiBr)
    · rfl
    · simp only [Bool.true_and]
      rw [checkBrRowsBasic_eq loBr hiBr maskBr g20 k []]
      rw [← allRangeAux_shift (fun r =>
        let row := Nat.land (listGetDGen 0 ([] : List ℕ) r) maskBr
        Nat.beq (Nat.land row g20) 0 && swarLe g20 loBr row && swarLe g20 row hiBr) k 0]
      exact allRangeAux_congr k 0 fun i _ _ => by simp only [listGetDGen]
  | k + 1, r :: rs => by
    simp only [checkBrRowsBasic, allRangeAux, withNat_eq, listGetDGen]
    cases (Nat.beq (Nat.land (Nat.land r maskBr) g20) 0 &&
           swarLe g20 loBr (Nat.land r maskBr) && swarLe g20 (Nat.land r maskBr) hiBr)
    · rfl
    · rw [checkBrRowsBasic_eq loBr hiBr maskBr g20 k rs]
      rw [← allRangeAux_shift (fun i =>
        let row := Nat.land (listGetDGen 0 (r :: rs) i) maskBr
        Nat.beq (Nat.land row g20) 0 && swarLe g20 loBr row && swarLe g20 row hiBr) k 0]
      rfl

theorem checkMatRowsBasic_eq (hiMat maskMat g18 : ℕ) :
    ∀ (k : ℕ) (fs rs : List ℕ),
      checkMatRowsBasic hiMat maskMat g18 k fs rs =
        allRangeAux (fun i =>
          let frow := Nat.land (listGetDGen 0 fs i) maskMat
          let rrow := Nat.land (listGetDGen 0 rs i) maskMat
          Nat.beq (Nat.land frow g18) 0 && swarLe g18 frow hiMat &&
          Nat.beq (Nat.land rrow g18) 0 && swarLe g18 rrow hiMat) k 0
  | 0, _, _ => rfl
  | k + 1, fs, rs => by
    have hmb : ∀ {b x y : Bool}, x = y →
        (match b with | false => false | true => x) = (match b with | true => y | false => false) := by
      intro b x y h; cases b <;> simp [h]
    cases fs with
    | nil =>
      cases rs with
      | nil =>
        simp only [checkMatRowsBasic, allRangeAux, withNat_eq]
        refine hmb ?_
        rw [checkMatRowsBasic_eq hiMat maskMat g18 k [] []]
        exact allRangeAux_shift (fun i =>
          let frow := Nat.land (listGetDGen 0 [] i) maskMat
          let rrow := Nat.land (listGetDGen 0 [] i) maskMat
          Nat.beq (Nat.land frow g18) 0 && swarLe g18 frow hiMat &&
          Nat.beq (Nat.land rrow g18) 0 && swarLe g18 rrow hiMat) k 0
      | cons r rt =>
        simp only [checkMatRowsBasic, allRangeAux, withNat_eq]
        refine hmb ?_
        rw [checkMatRowsBasic_eq hiMat maskMat g18 k [] rt]
        exact allRangeAux_shift (fun i =>
          let frow := Nat.land (listGetDGen 0 [] i) maskMat
          let rrow := Nat.land (listGetDGen 0 (r :: rt) i) maskMat
          Nat.beq (Nat.land frow g18) 0 && swarLe g18 frow hiMat &&
          Nat.beq (Nat.land rrow g18) 0 && swarLe g18 rrow hiMat) k 0
    | cons f ft =>
      cases rs with
      | nil =>
        simp only [checkMatRowsBasic, allRangeAux, withNat_eq]
        refine hmb ?_
        rw [checkMatRowsBasic_eq hiMat maskMat g18 k ft []]
        exact allRangeAux_shift (fun i =>
          let frow := Nat.land (listGetDGen 0 (f :: ft) i) maskMat
          let rrow := Nat.land (listGetDGen 0 [] i) maskMat
          Nat.beq (Nat.land frow g18) 0 && swarLe g18 frow hiMat &&
          Nat.beq (Nat.land rrow g18) 0 && swarLe g18 rrow hiMat) k 0
      | cons r rt =>
        simp only [checkMatRowsBasic, allRangeAux, withNat_eq]
        refine hmb ?_
        rw [checkMatRowsBasic_eq hiMat maskMat g18 k ft rt]
        exact allRangeAux_shift (fun i =>
          let frow := Nat.land (listGetDGen 0 (f :: ft) i) maskMat
          let rrow := Nat.land (listGetDGen 0 (r :: rt) i) maskMat
          Nat.beq (Nat.land frow g18) 0 && swarLe g18 frow hiMat &&
          Nat.beq (Nat.land rrow g18) 0 && swarLe g18 rrow hiMat) k 0

theorem checkZBasic_eq (z : ℕ) :
    ∀ (k start : ℕ),
      checkZBasic k (z >>> (20 * start)) =
        allRangeAux (fun i =>
          let zv := getPacked20 z i
          Nat.ble 10000 zv && Nat.ble zv 1000000) k start
  | 0, _ => rfl
  | k + 1, start => by
    simp only [checkZBasic, allRangeAux]
    have hsh : (z >>> (20 * start)) >>> 20 = z >>> (20 * (start + 1)) := by
      rw [← Nat.shiftRight_add, show 20 * start + 20 = 20 * (start + 1) by omega]
    rw [hsh]
    change (match Nat.ble 10000 (getPacked20 z start) && Nat.ble (getPacked20 z start) 1000000 with
      | false => false | true => checkZBasic k (z >>> (20 * (start + 1)))) = _
    cases (Nat.ble 10000 (getPacked20 z start) && Nat.ble (getPacked20 z start) 1000000)
    · rfl
    · exact checkZBasic_eq z k (start + 1)

theorem aLoVal_lt (tL tR r0 r1 r2 r3 q : ℕ) : aLoVal tL tR r0 r1 r2 r3 q < 2 ^ 20 := by
  unfold aLoVal
  dsimp only []
  have hm : ∀ v, Nat.land v MASK20 < 2 ^ 20 := fun v => mask20_lt v
  have hmin : ∀ a b, a < 2 ^ 20 → minN a b < 2 ^ 20 := fun a b ha =>
    Nat.lt_of_le_of_lt (minN_le_left a b) ha
  have h0 : (match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> (20 * q)) MASK20 | false => 350001) < 2 ^ 20 := by
    cases regMaskN tL tR q 0
    · dsimp only []; decide
    · exact hm _
  have h1 : (match regMaskN tL tR q 1 with
      | true => minN (match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> (20 * q)) MASK20 | false => 350001) (Nat.land (r1 >>> (20 * q)) MASK20)
      | false => match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> (20 * q)) MASK20 | false => 350001) < 2 ^ 20 := by
    cases regMaskN tL tR q 1
    · exact h0
    · exact hmin _ _ h0
  have h2 : (match regMaskN tL tR q 2 with
      | true => minN (match regMaskN tL tR q 1 with
          | true => minN (match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> (20 * q)) MASK20 | false => 350001) (Nat.land (r1 >>> (20 * q)) MASK20)
          | false => match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> (20 * q)) MASK20 | false => 350001)
          (Nat.land (r2 >>> (20 * q)) MASK20)
      | false => match regMaskN tL tR q 1 with
          | true => minN (match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> (20 * q)) MASK20 | false => 350001) (Nat.land (r1 >>> (20 * q)) MASK20)
          | false => match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> (20 * q)) MASK20 | false => 350001) < 2 ^ 20 := by
    cases regMaskN tL tR q 2
    · exact h1
    · exact hmin _ _ h1
  cases regMaskN tL tR q 3
  · exact h2
  · exact hmin _ _ h2

theorem aHiVal_lt (tL tR r0 r1 r2 r3 q : ℕ) : aHiVal tL tR r0 r1 r2 r3 q < 2 ^ 20 := by
  unfold aHiVal
  dsimp only []
  have hm : ∀ v, Nat.land v MASK20 < 2 ^ 20 := fun v => mask20_lt v
  have hmax : ∀ a b, a < 2 ^ 20 → b < 2 ^ 20 → maxN a b < 2 ^ 20 := fun a b ha hb => by
    unfold maxN; cases Nat.ble a b <;> assumption
  have h0 : (match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> (20 * q)) MASK20 | false => 0) < 2 ^ 20 := by
    cases regMaskN tL tR q 0
    · dsimp only []; decide
    · exact hm _
  have h1 : (match regMaskN tL tR q 1 with
      | true => maxN (match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> (20 * q)) MASK20 | false => 0) (Nat.land (r1 >>> (20 * q)) MASK20)
      | false => match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> (20 * q)) MASK20 | false => 0) < 2 ^ 20 := by
    cases regMaskN tL tR q 1
    · exact h0
    · exact hmax _ _ h0 (hm _)
  have h2 : (match regMaskN tL tR q 2 with
      | true => maxN (match regMaskN tL tR q 1 with
          | true => maxN (match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> (20 * q)) MASK20 | false => 0) (Nat.land (r1 >>> (20 * q)) MASK20)
          | false => match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> (20 * q)) MASK20 | false => 0)
          (Nat.land (r2 >>> (20 * q)) MASK20)
      | false => match regMaskN tL tR q 1 with
          | true => maxN (match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> (20 * q)) MASK20 | false => 0) (Nat.land (r1 >>> (20 * q)) MASK20)
          | false => match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> (20 * q)) MASK20 | false => 0) < 2 ^ 20 := by
    cases regMaskN tL tR q 2
    · exact h1
    · exact hmax _ _ h1 (hm _)
  cases regMaskN tL tR q 3
  · exact h2
  · exact hmax _ _ h2 (hm _)

theorem partnerQMaxN_le (tR q : ℕ) : partnerQMaxN tR q ≤ 707 := by
  unfold partnerQMaxN
  dsimp only []
  cases Nat.ble (16 * (144 + q) + 1) (3 * tR)
  · exact Nat.zero_le _
  · exact minN_le_left _ _

theorem foldRangeAux_inv {α : Type} (P : α → Prop) (f : α → ℕ → α)
    (hstep : ∀ a i, P a → P (f a i)) :
    ∀ (k s : ℕ) (acc : α), P acc → P (foldRangeAux f k s acc)
  | 0, _, _, h => h
  | k + 1, s, acc, h => foldRangeAux_inv P f hstep k (s + 1) (f acc s) (hstep acc s h)

theorem foldIcc_inv {α : Type} (P : α → Prop) (lo hi : ℕ) (init : α) (f : α → ℕ → α)
    (h0 : P init) (hstep : ∀ a i, P a → P (f a i)) :
    P (foldIcc lo hi init f) := by
  unfold foldIcc
  cases Nat.ble lo hi
  · exact h0
  · exact foldRangeAux_inv P f hstep _ _ init h0

theorem packPInfoVal_lt (tL tR q : ℕ) : packPInfoVal tL tR q < 2 ^ 40 := by
  unfold packPInfoVal
  dsimp only []
  have hfin : ∀ (res : Bool × ℕ × ℕ), res.2.1 ≤ 708 → res.2.2 ≤ 707 →
      (let (found, mn, mx) := res
       let sp := Nat.ble (16 * (145 + q) + 1) (3 * tL) && Nat.ble (3 * tR + 1) (16 * (852 + q))
       let hp := Nat.ble (16 * (144 + q) + 1) (3 * tR) &&
         (Nat.ble (3 * tL + 1) (16 * (853 + q)) || Nat.ble 345 q) && found
       let ipm := mn / 6
       let ipx := mx / 6
       let spanOk := !hp || (Nat.ble ipx (ipm + 1) && Nat.ble ipm ipx && Nat.ble (ipx + 1) 118)
       (match hp with | true => 1 | false => 0) +
       ((match sp with | true => 1 | false => 0) <<< 1) +
       (mn <<< 2) + (mx <<< 12) + (ipm <<< 22) + (ipx <<< 30) +
       ((match spanOk with | true => 1 | false => 0) <<< 38)) < 2 ^ 40 := by
    intro ⟨found, mn, mx⟩ hmn hmx
    dsimp only [] at hmn hmx ⊢
    have h1 : (match (Nat.ble (16 * (144 + q) + 1) (3 * tR) &&
        (Nat.ble (3 * tL + 1) (16 * (853 + q)) || Nat.ble 345 q) && found) with
        | true => 1 | false => 0) ≤ 1 := by
      cases (Nat.ble (16 * (144 + q) + 1) (3 * tR) &&
        (Nat.ble (3 * tL + 1) (16 * (853 + q)) || Nat.ble 345 q) && found) <;> decide
    have h2 : (match (Nat.ble (16 * (145 + q) + 1) (3 * tL) &&
        Nat.ble (3 * tR + 1) (16 * (852 + q))) with | true => 1 | false => 0) ≤ 1 := by
      cases (Nat.ble (16 * (145 + q) + 1) (3 * tL) && Nat.ble (3 * tR + 1) (16 * (852 + q))) <;> decide
    have h3 : (match (!(Nat.ble (16 * (144 + q) + 1) (3 * tR) &&
        (Nat.ble (3 * tL + 1) (16 * (853 + q)) || Nat.ble 345 q) && found) ||
        (Nat.ble (mx / 6) (mn / 6 + 1) && Nat.ble (mn / 6) (mx / 6) &&
        Nat.ble (mx / 6 + 1) 118)) with | true => 1 | false => 0) ≤ 1 := by
      cases (!(Nat.ble (16 * (144 + q) + 1) (3 * tR) &&
        (Nat.ble (3 * tL + 1) (16 * (853 + q)) || Nat.ble 345 q) && found) ||
        (Nat.ble (mx / 6) (mn / 6 + 1) && Nat.ble (mn / 6) (mx / 6) &&
        Nat.ble (mx / 6 + 1) 118)) <;> decide
    simp only [Nat.shiftLeft_eq]
    have hipm : mn / 6 ≤ 118 := by omega
    have hipx : mx / 6 ≤ 117 := by omega
    omega
  have hinv := foldIcc_inv (fun (p : Bool × ℕ × ℕ) => p.2.1 ≤ 708 ∧ p.2.2 ≤ 707)
    (partnerQMinN tL q) (partnerQMaxN tR q) (false, 708, 0)
    (fun (fnd, lo, hi) qp =>
      match Nat.ble (qp + 1) 708 && regMaskN tL tR qp (partnerRegN q) with
      | true =>
        match fnd with
        | true => (true, minN lo qp, maxN hi qp)
        | false => (true, qp, qp)
      | false => (fnd, lo, hi))
    ⟨Nat.le_refl _, Nat.zero_le _⟩
    (fun ⟨fnd, lo, hi⟩ qp ⟨h1, h2⟩ => by
      dsimp only [] at h1 h2 ⊢
      cases hb : Nat.ble (qp + 1) 708
      · simp only [Bool.false_and]; exact ⟨h1, h2⟩
      · have hqp : qp < 708 := Nat.le_of_ble_eq_true hb
        cases hr : regMaskN tL tR qp (partnerRegN q)
        · simp only [Bool.and_false]; exact ⟨h1, h2⟩
        · simp only [Bool.and_true]
          cases fnd
          · dsimp only []; omega
          · refine ⟨Nat.le_trans (minN_le_left _ _) h1, ?_⟩
            unfold maxN; cases Nat.ble hi qp <;> dsimp only [] <;> omega)
  exact hfin _ hinv.1 hinv.2

theorem buildQ0Loop_spec (tL tR al_nat r0 r1 r2 r3 : ℕ) :
    ∀ (rem q mAll mFin : ℕ) (aLoAcc aHiAcc pAcc : List ℕ)
      (mAll' mFin' : ℕ) (aLoL aHiL pInfoL : List ℕ),
      buildQ0Loop tL tR al_nat rem q
        (r0 >>> (20 * q)) (r1 >>> (20 * q)) (r2 >>> (20 * q)) (r3 >>> (20 * q))
        mAll mFin aLoAcc aHiAcc pAcc = (true, mAll', mFin', aLoL, aHiL, pInfoL) →
      aLoL = aLoAcc.reverse ++ listOfFn (aLoVal tL tR r0 r1 r2 r3) rem q ∧
      aHiL = aHiAcc.reverse ++ listOfFn (aHiVal tL tR r0 r1 r2 r3) rem q ∧
      pInfoL = pAcc.reverse ++ listOfFn (packPInfoVal tL tR) rem q ∧
      allRangeAux (fun i => pInfoSpanOk (packPInfoVal tL tR i)) rem q = true ∧
      (mAll', mFin') = foldRangeAux (fun (mf : ℕ × ℕ) i =>
        let eq := pow1024Ceil 1228800 (1228800 - al_nat * (73 + i))
        let v := divCeilN (aHiVal tL tR r0 r1 r2 r3 i * eq) 10000000
        (maxN mf.1 v, match Nat.ble 228 i with | true => maxN mf.2 v | false => mf.2))
        rem q (mAll, mFin)
  | 0, q, mAll, mFin, aLoAcc, aHiAcc, pAcc, mAll', mFin', aLoL, aHiL, pInfoL, h => by
    simp only [buildQ0Loop, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨by simp [listOfFn], by simp [listOfFn], by simp [listOfFn], rfl, rfl⟩
  | rem + 1, q, mAll, mFin, aLoAcc, aHiAcc, pAcc, mAll', mFin', aLoL, aHiL, pInfoL, h => by
    simp only [buildQ0Loop, withNat_eq] at h
    have hsh : ∀ r, (r >>> (20 * q)) >>> 20 = r >>> (20 * (q + 1)) := fun r => by
      rw [← Nat.shiftRight_add, show 20 * q + 20 = 20 * (q + 1) by omega]
    cases hp : pInfoSpanOk (packPInfoVal tL tR q)
    · rw [hp] at h; simp at h
    · rw [hp] at h
      simp only [hsh] at h
      have h' : buildQ0Loop tL tR al_nat rem (q + 1)
          (r0 >>> (20 * (q + 1))) (r1 >>> (20 * (q + 1)))
          (r2 >>> (20 * (q + 1))) (r3 >>> (20 * (q + 1)))
          (maxN mAll (divCeilN (aHiVal tL tR r0 r1 r2 r3 q *
            pow1024Ceil 1228800 (1228800 - al_nat * (73 + q))) 10000000))
          (match Nat.ble 228 q with
           | true => maxN mFin (divCeilN (aHiVal tL tR r0 r1 r2 r3 q *
               pow1024Ceil 1228800 (1228800 - al_nat * (73 + q))) 10000000)
           | false => mFin)
          (aLoVal tL tR r0 r1 r2 r3 q :: aLoAcc)
          (aHiVal tL tR r0 r1 r2 r3 q :: aHiAcc)
          (packPInfoVal tL tR q :: pAcc) = (true, mAll', mFin', aLoL, aHiL, pInfoL) := h
      rcases buildQ0Loop_spec tL tR al_nat r0 r1 r2 r3 rem (q + 1) _ _ _ _ _
          mAll' mFin' aLoL aHiL pInfoL h' with
        ⟨hALo, hAHi, hP, hSpan, hMF⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [listOfFn, List.reverse_cons, List.append_assoc] using hALo
      · simpa [listOfFn, List.reverse_cons, List.append_assoc] using hAHi
      · simpa [listOfFn, List.reverse_cons, List.append_assoc] using hP
      · simp only [allRangeAux, hp]; exact hSpan
      · simp only [foldRangeAux]; exact hMF

theorem checkV6Z_0_ok (c : CellCert) (aLoW aHiW pInfoW : ℕ)
    (h : checkV6Z_0 c aLoW aHiW pInfoW = true) :
    checkBasic c (mkBrMRowT c) (mkFRowT c) (mkRRowT c) = true ∧
    mkALoP c.tL_num c.tR_num (mkBrMRowT c) = aLoW ∧
    mkAHiP c.tL_num c.tR_num (mkBrMRowT c) = aHiW ∧
    checkABounds aLoW aHiW = true ∧
    mkPInfoP c.tL_num c.tR_num = pInfoW ∧
    checkPInfoSpan pInfoW = true ∧
    checkExpCap c.tL_num c.al_nat aHiW = true ∧
    aLoW < 2 ^ (20 * 708) ∧
    aHiW < 2 ^ (20 * 708) ∧
    (∀ q < 708, 1000 ≤ getPacked20 aLoW q ∧ getPacked20 aLoW q ≤ getPacked20 aHiW q ∧
      getPacked20 aHiW q ≤ 350000) ∧
    (∀ r < 4, ∀ q < 708, 1000 ≤ getPacked20 (BTree.get 2 (mkBrMRowT c) r) q ∧
      getPacked20 (BTree.get 2 (mkBrMRowT c) r) q ≤ 350000) := by
  unfold checkV6Z_0 at h
  repeat rw [withNat_eq] at h
  dsimp only [] at h
  cases hpre : (Nat.ble 4800 c.tL_num && Nat.ble c.tL_num c.tR_num && Nat.ble c.tR_num 6408 &&
      Nat.ble (5 * c.c0_num) 1000 && Nat.ble c.al_nat 16 &&
      Nat.ble 100 c.eta_num && Nat.ble c.eta_num 950 &&
      checkBrRowsBasic (1000 * U20_708) (350000 * U20_708) ((1 <<< (20 * 708)) - 1) G20_708 4 c.brM_rows &&
      checkMatRowsBasic (100000 * U18_118) ((1 <<< (18 * 118)) - 1) G18_118 118 c.F_rows c.R_rows &&
      checkZBasic 118 c.z_packed &&
      Nat.beq (Nat.land aLoW G20_708) 0 && Nat.beq (Nat.land aHiW G20_708) 0 &&
      swarLe G20_708 (1000 * U20_708) aLoW && swarLe G20_708 aLoW aHiW &&
      swarLe G20_708 aHiW (350000 * U20_708))
  · rw [hpre] at h; simp at h
  · rw [hpre] at h
    have hAB_hi := bool_and_right hpre; have hp1 := bool_and_left hpre
    have hAB_le := bool_and_right hp1; have hp2 := bool_and_left hp1
    have hAB_lo := bool_and_right hp2; have hp3 := bool_and_left hp2
    have hAB_gh := bool_and_right hp3; have hp4 := bool_and_left hp3
    have hAB_gl := bool_and_right hp4; have hp5 := bool_and_left hp4
    have hZ := bool_and_right hp5; have hp6 := bool_and_left hp5
    have hMat := bool_and_right hp6; have hp7 := bool_and_left hp6
    have hBr := bool_and_right hp7; have hScalars := bool_and_left hp7
    have hAB : checkABounds aLoW aHiW = true := by
      unfold checkABounds; simp only [hAB_gl, hAB_gh, hAB_lo, hAB_le, hAB_hi]; rfl
    have hBasic : checkBasic c (mkBrMRowT c) (mkFRowT c) (mkRRowT c) = true := by
      unfold checkBasic
      dsimp only []
      rw [hScalars, Bool.true_and]
      have hBr' : allRange 4 (fun r =>
          let row := Nat.land (BTree.get 2 (mkBrMRowT c) r) ((1 <<< (20 * 708)) - 1)
          Nat.beq (Nat.land row G20_708) 0 && swarLe G20_708 (1000 * U20_708) row &&
          swarLe G20_708 row (350000 * U20_708)) = true := by
        rw [checkBrRowsBasic_eq] at hBr
        unfold allRange
        rw [← hBr]
        exact allRangeAux_congr 4 0 fun r _ hr => by
          unfold mkBrMRowT
          rw [btreeOfListFast_get 0 2 c.brM_rows r (by omega)]
      have hMat' : allRange 118 (fun i =>
          let frow := Nat.land (BTree.get 7 (mkFRowT c) i) ((1 <<< (18 * 118)) - 1)
          let rrow := Nat.land (BTree.get 7 (mkRRowT c) i) ((1 <<< (18 * 118)) - 1)
          Nat.beq (Nat.land frow G18_118) 0 && swarLe G18_118 frow (100000 * U18_118) &&
          Nat.beq (Nat.land rrow G18_118) 0 && swarLe G18_118 rrow (100000 * U18_118)) = true := by
        rw [checkMatRowsBasic_eq] at hMat
        unfold allRange
        rw [← hMat]
        exact allRangeAux_congr 118 0 fun i _ hi => by
          unfold mkFRowT mkRRowT
          rw [btreeOfListFast_get 0 7 c.F_rows i (by omega),
              btreeOfListFast_get 0 7 c.R_rows i (by omega)]
      have hZ' : allRange 118 (fun i =>
          let zv := getPacked20 c.z_packed i
          Nat.ble 10000 zv && Nat.ble zv 1000000) = true := by
        have hz0 := checkZBasic_eq c.z_packed 118 0
        simp only [Nat.mul_zero, Nat.shiftRight_zero] at hz0
        unfold allRange; rw [← hz0]; exact hZ
      simp only [hBr', hMat', hZ']; rfl
    have hr_eq : ∀ rk < 4, getBrRow4 c.brM_rows rk = BTree.get 2 (mkBrMRowT c) rk := fun rk hrk => by
      rw [getBrRow4_eq c.brM_rows rk hrk]
      unfold mkBrMRowT
      exact (btreeOfListFast_get 0 2 c.brM_rows rk (by omega)).symm
    generalize hloop : buildQ0Loop c.tL_num c.tR_num c.al_nat 708 0
      (getBrRow4 c.brM_rows 0) (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3)
      0 0 [] [] [] = res at h
    rcases res with ⟨okL, mAll, mFin, aLoL, aHiL, pInfoL⟩
    cases okL
    · simp at h
    · dsimp only [] at h
      have hCW := bool_and_right h; have hl1 := bool_and_left h
      have hPEqB := bool_and_right hl1; have hl2 := bool_and_left hl1
      have hAHiEqB := bool_and_right hl2; have hALoEqB := bool_and_left hl2
      have hloop' : buildQ0Loop c.tL_num c.tR_num c.al_nat 708 0
          (BTree.get 2 (mkBrMRowT c) 0 >>> (20 * 0))
          (BTree.get 2 (mkBrMRowT c) 1 >>> (20 * 0))
          (BTree.get 2 (mkBrMRowT c) 2 >>> (20 * 0))
          (BTree.get 2 (mkBrMRowT c) 3 >>> (20 * 0))
          0 0 [] [] [] = (true, mAll, mFin, aLoL, aHiL, pInfoL) := by
        simpa only [Nat.mul_zero, Nat.shiftRight_zero,
          hr_eq 0 (by omega), hr_eq 1 (by omega), hr_eq 2 (by omega), hr_eq 3 (by omega)] using hloop
      rcases buildQ0Loop_spec c.tL_num c.tR_num c.al_nat
          (BTree.get 2 (mkBrMRowT c) 0) (BTree.get 2 (mkBrMRowT c) 1)
          (BTree.get 2 (mkBrMRowT c) 2) (BTree.get 2 (mkBrMRowT c) 3)
          708 0 0 0 [] [] [] mAll mFin aLoL aHiL pInfoL hloop' with
        ⟨hALoL, hAHiL, hPInfoL, hSpan, hMF⟩
      simp only [List.reverse_nil, List.nil_append] at hALoL hAHiL hPInfoL
      have hALoEq : mkALoP c.tL_num c.tR_num (mkBrMRowT c) = aLoW := by
        unfold mkALoP
        rw [← packListDC_eq_packStrictDC 20 708 10, ← hALoL]
        exact Nat.eq_of_beq_eq_true hALoEqB
      have hAHiEq : mkAHiP c.tL_num c.tR_num (mkBrMRowT c) = aHiW := by
        unfold mkAHiP
        rw [← packListDC_eq_packStrictDC 20 708 10, ← hAHiL]
        exact Nat.eq_of_beq_eq_true hAHiEqB
      have hPInfoEq : mkPInfoP c.tL_num c.tR_num = pInfoW := by
        unfold mkPInfoP
        rw [← packListDC_eq_packStrictDC 40 708 10, ← hPInfoL]
        exact Nat.eq_of_beq_eq_true hPEqB
      have hPInfoSpan : checkPInfoSpan pInfoW = true := by
        unfold checkPInfoSpan allRange
        rw [← hSpan]
        exact allRangeAux_congr 708 0 fun q _ hq => by
          rw [← hPInfoEq]; unfold mkPInfoP getPacked40; rw [mask40_eq]
          rw [getPacked_packStrictDC 40 708 10 _ (fun i _ => packPInfoVal_lt _ _ i) (by decide) q (by omega)]
      have hExpCap : checkExpCap c.tL_num c.al_nat aHiW = true := by
        have hMF' : computeMAllFin c.al_nat aHiW = (mAll, mFin) := by
          unfold computeMAllFin foldRange
          rw [hMF]
          refine foldRangeAux_congr 708 0 (0, 0) fun a q _ hq => ?_
          have hg : getPacked20 aHiW q = aHiVal c.tL_num c.tR_num
              (BTree.get 2 (mkBrMRowT c) 0) (BTree.get 2 (mkBrMRowT c) 1)
              (BTree.get 2 (mkBrMRowT c) 2) (BTree.get 2 (mkBrMRowT c) 3) q := by
            rw [← hAHiEq]; unfold mkAHiP getPacked20; rw [mask20_eq]
            exact getPacked_packStrictDC 20 708 10 _ (fun i _ => aHiVal_lt _ _ _ _ _ _ i) (by decide) q (by omega)
          rcases a with ⟨a1, a2⟩
          cases Nat.ble 228 q <;> (dsimp only []; rw [hg])
        unfold checkExpCap
        rw [hMF']
        exact hCW
      have haLo_lt : aLoW < 2 ^ (20 * 708) := by
        rw [← hALoEq]; unfold mkALoP
        simpa only [Nat.sub_zero] using packStrictDC_lt_n 20 708 _ (fun i _ => aLoVal_lt _ _ _ _ _ _ i) 10 0
      have haHi_lt : aHiW < 2 ^ (20 * 708) := by
        rw [← hAHiEq]; unfold mkAHiP
        simpa only [Nat.sub_zero] using packStrictDC_lt_n 20 708 _ (fun i _ => aHiVal_lt _ _ _ _ _ _ i) 10 0
      have h1000_spec := const_mul_unitMaskRec20_spec 1000 (by decide) 708
      have h350_spec := const_mul_unitMaskRec20_spec 350000 (by decide) 708
      have h1000_lt : 1000 * U20_708 < 2 ^ (20 * 708) := by
        rw [U20_708_eq]; exact h1000_spec.2.1
      have h1000_g : Nat.land (1000 * U20_708) G20_708 = 0 := by
        rw [U20_708_eq, G20_708_eq]; exact h1000_spec.2.2
      have h350_lt : 350000 * U20_708 < 2 ^ (20 * 708) := by
        rw [U20_708_eq]; exact h350_spec.2.1
      have h350_g : Nat.land (350000 * U20_708) G20_708 = 0 := by
        rw [U20_708_eq, G20_708_eq]; exact h350_spec.2.2
      have h1000_q : ∀ q < 708, getPacked20 (1000 * U20_708) q = 1000 := fun q hq => by
        rw [U20_708_eq]; exact h1000_spec.1 q hq
      have h350_q : ∀ q < 708, getPacked20 (350000 * U20_708) q = 350000 := fun q hq => by
        rw [U20_708_eq]; exact h350_spec.1 q hq
      have haBounds : ∀ q < 708, 1000 ≤ getPacked20 aLoW q ∧ getPacked20 aLoW q ≤ getPacked20 aHiW q ∧
          getPacked20 aHiW q ≤ 350000 := by
        intro q hq
        have hgl0 : Nat.land aLoW G20_708 = 0 := Nat.eq_of_beq_eq_true hAB_gl
        have hgh0 : Nat.land aHiW G20_708 = 0 := Nat.eq_of_beq_eq_true hAB_gh
        have h1 := swarLe_G20_lane _ _ h1000_lt haLo_lt h1000_g hgl0 hAB_lo q hq
        have h2 := swarLe_G20_lane _ _ haLo_lt haHi_lt hgl0 hgh0 hAB_le q hq
        have h3 := swarLe_G20_lane _ _ haHi_lt h350_lt hgh0 h350_g hAB_hi q hq
        rw [h1000_q q hq] at h1; rw [h350_q q hq] at h3
        exact ⟨h1, h2, h3⟩
      have hbrBounds : ∀ r < 4, ∀ q < 708,
          1000 ≤ getPacked20 (BTree.get 2 (mkBrMRowT c) r) q ∧
          getPacked20 (BTree.get 2 (mkBrMRowT c) r) q ≤ 350000 := by
        intro r hr q hq
        rw [checkBrRowsBasic_eq] at hBr
        have hrow := allRangeAux_elim _ 4 0 hBr r (Nat.zero_le _) (by omega)
        dsimp only [] at hrow
        have hrow_eq : listGetDGen 0 c.brM_rows r = BTree.get 2 (mkBrMRowT c) r := by
          unfold mkBrMRowT
          exact (btreeOfListFast_get 0 2 c.brM_rows r (by omega)).symm
        rw [hrow_eq] at hrow
        have hhi_b := bool_and_right hrow; have hr1 := bool_and_left hrow
        have hlo_b := bool_and_right hr1; have hg_b := bool_and_left hr1
        have hrow_lt := land_lt_two_pow (BTree.get 2 (mkBrMRowT c) r) (20 * 708)
        have hrow_g : Nat.land (Nat.land (BTree.get 2 (mkBrMRowT c) r) ((1 <<< (20 * 708)) - 1)) G20_708 = 0 :=
          Nat.eq_of_beq_eq_true hg_b
        have h1 := swarLe_G20_lane _ _ h1000_lt hrow_lt h1000_g hrow_g hlo_b q hq
        have h3 := swarLe_G20_lane _ _ hrow_lt h350_lt hrow_g h350_g hhi_b q hq
        have hlane_eq : getPacked20 (Nat.land (BTree.get 2 (mkBrMRowT c) r) ((1 <<< (20 * 708)) - 1)) q =
            getPacked20 (BTree.get 2 (mkBrMRowT c) r) q := by
          apply Nat.eq_of_testBit_eq; intro k
          unfold getPacked20
          simp only [mask20_eq, land_eq_and, Nat.testBit_and, Nat.testBit_shiftRight,
                     one_shiftLeft_eq_pow, Nat.testBit_two_pow_sub_one]
          by_cases hk : k < 20
          · have hlt : 20 * q + k < 20 * 708 := by omega
            simp [hk, hlt]
          · simp [hk]
        rw [h1000_q q hq, hlane_eq] at h1
        rw [h350_q q hq, hlane_eq] at h3
        exact ⟨h1, h3⟩
      exact ⟨hBasic, hALoEq, hAHiEq, hAB, hPInfoEq, hPInfoSpan, hExpCap, haLo_lt, haHi_lt, haBounds, hbrBounds⟩

/-! ##### Kronecker `P`, `Q_lo`, `Q_hi` Indexed State Specifications -/

def pStep (u au : ℕ) (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (p1, p2, p3, p4) := st
  let au2 := au * au
  let au3 := au2 * au
  let au4 := au2 * au2
  let s1 := W_POLY * u
  let np1 := p1 + (if u < 1000 then au <<< s1 else 0)
  let np2 := Nat.land (p2 + mulShiftMask1000 p1 (2 * au) u +
    (if 2 * u < 1000 then au2 <<< (2 * s1) else 0)) MASK1000_POLY
  let np3 := Nat.land (p3 + mulShiftMask1000 p2 (3 * au) u +
    mulShiftMask1000 p1 (3 * au2) (2 * u) +
    (if 3 * u < 1000 then au3 <<< (3 * s1) else 0)) MASK1000_POLY
  let np4 := Nat.land (p4 + mulShiftMask1000 p3 (4 * au) u +
    mulShiftMask1000 p2 (6 * au2) (2 * u) +
    mulShiftMask1000 p1 (4 * au3) (3 * u) +
    (if 4 * u < 1000 then au4 <<< (4 * s1) else 0)) MASK1000_POLY
  (np1, np2, np3, np4)

def pState (a : ℕ → ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (0, 0, 0, 0)
  | u + 1 => pStep u (a u) (pState a u)

theorem pStep_strict_eq (u au p1 p2 p3 p4 : ℕ) :
    (p1 + (match Nat.ble 1000 u with | false => au <<< (W_POLY * u) | true => 0),
     Nat.land (p2 + mulShiftMask1000S MASK1000_POLY p1 (2 * au) u +
       (match Nat.ble 1000 (2 * u) with | false => (au * au) <<< (2 * (W_POLY * u)) | true => 0)) MASK1000_POLY,
     Nat.land (p3 + mulShiftMask1000S MASK1000_POLY p2 (3 * au) u +
       mulShiftMask1000S MASK1000_POLY p1 (3 * (au * au)) (2 * u) +
       (match Nat.ble 1000 (3 * u) with | false => (au * au * au) <<< (3 * (W_POLY * u)) | true => 0)) MASK1000_POLY,
     Nat.land (p4 + mulShiftMask1000S MASK1000_POLY p3 (4 * au) u +
       mulShiftMask1000S MASK1000_POLY p2 (6 * (au * au)) (2 * u) +
       mulShiftMask1000S MASK1000_POLY p1 (4 * (au * au * au)) (3 * u) +
       (match Nat.ble 1000 (4 * u) with | false => ((au * au) * (au * au)) <<< (4 * (W_POLY * u)) | true => 0)) MASK1000_POLY) =
    pStep u au (p1, p2, p3, p4) := by
  unfold pStep
  simp only [mulShiftMask1000S_eq]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · cases h : Nat.ble 1000 u
    · have := lt_of_ble_false h; simp [this]
    · have := Nat.le_of_ble_eq_true h; simp [show ¬(u < 1000) by omega]
  · cases h : Nat.ble 1000 (2 * u)
    · have := lt_of_ble_false h; simp [this]
    · have := Nat.le_of_ble_eq_true h; simp [show ¬(2 * u < 1000) by omega]
  · cases h : Nat.ble 1000 (3 * u)
    · have := lt_of_ble_false h; simp [this]
    · have := Nat.le_of_ble_eq_true h; simp [show ¬(3 * u < 1000) by omega]
  · cases h : Nat.ble 1000 (4 * u)
    · have := lt_of_ble_false h; simp [this]
    · have := Nat.le_of_ble_eq_true h; simp [show ¬(4 * u < 1000) by omega]

theorem buildPListAux_spec (a : ℕ → ℕ) :
    ∀ (n u p1 p2 p3 p4 : ℕ) (acc : List (ℕ × ℕ × ℕ × ℕ)),
      (p1, p2, p3, p4) = pState a u →
      buildPListAux a n u p1 p2 p3 p4 acc = acc.reverse ++ listOfFn (pState a) (n + 1) u
  | 0, u, p1, p2, p3, p4, acc, hp => by
    simp only [buildPListAux, listOfFn, List.reverse_cons, hp]
  | n + 1, u, p1, p2, p3, p4, acc, hp => by
    simp only [buildPListAux]
    have hstep : pStep u (a u) (p1, p2, p3, p4) = pState a (u + 1) := by
      rw [hp]; rfl
    have ih := buildPListAux_spec a n (u + 1)
      (pStep u (a u) (p1, p2, p3, p4)).1 (pStep u (a u) (p1, p2, p3, p4)).2.1
      (pStep u (a u) (p1, p2, p3, p4)).2.2.1 (pStep u (a u) (p1, p2, p3, p4)).2.2.2
      ((p1, p2, p3, p4) :: acc) hstep
    simp only [pStep] at ih
    rw [ih]
    simp only [hp, listOfFn, List.reverse_cons, List.append_assoc]
    rfl

theorem btree_get_buildPList (a : ℕ → ℕ) (u : ℕ) (hu : u ≤ 708) :
    BTree.get 10 (btreeOfListFast (0, 0, 0, 0) 10 (buildPList a)) u = pState a u := by
  unfold buildPList
  have h := buildPListAux_spec a 708 0 0 0 0 0 [] rfl
  simp only [List.reverse_nil, List.nil_append] at h
  rw [h, btreeOfListFast_get _ 10 _ u (by omega),
      listOfFn_get _ _ 709 0 u (by omega), Nat.zero_add]

def qStep (bi abi : ℕ) (p1 p2 p3 : ℕ) (q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (q2, q3, q4) := q
  if 228 ≤ bi then
    (Nat.land (q2 + mulShiftMask1000 p1 abi bi) MASK1000_POLY,
     Nat.land (q3 + mulShiftMask1000 p2 abi bi) MASK1000_POLY,
     Nat.land (q4 + mulShiftMask1000 p3 abi bi) MASK1000_POLY)
  else (q2, q3, q4)

def qLoRevState (a : ℕ → ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | m + 1 =>
    let bi := 707 - m
    let (p1, p2, p3, _) := pState a bi
    qStep bi (a bi) p1 p2 p3 (qLoRevState a m)

def qLoAt (a : ℕ → ℕ) (k : ℕ) : ℕ × ℕ × ℕ := qLoRevState a (708 - k)

def qHiRevState (a : ℕ → ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | m + 1 =>
    let bi := 707 - m
    let (p1, p2, p3, _) := pState a (bi + 1)
    qStep bi (a bi) p1 p2 p3 (qHiRevState a m)

def qHiAt (a : ℕ → ℕ) (k : ℕ) : ℕ × ℕ × ℕ := qHiRevState a (708 - k)

theorem qLoAt_step (a : ℕ → ℕ) (bi : ℕ) (hbi : bi < 708) :
    let (p1, p2, p3, _) := pState a bi
    qLoAt a bi = qStep bi (a bi) p1 p2 p3 (qLoAt a (bi + 1)) := by
  unfold qLoAt
  have hsub : 708 - bi = (708 - (bi + 1)) + 1 := by omega
  have hidx : 707 - (708 - (bi + 1)) = bi := by omega
  rw [hsub]
  simp only [qLoRevState, hidx]

theorem qHiAt_step (a : ℕ → ℕ) (bi : ℕ) (hbi : bi < 708) :
    let (p1, p2, p3, _) := pState a (bi + 1)
    qHiAt a bi = qStep bi (a bi) p1 p2 p3 (qHiAt a (bi + 1)) := by
  unfold qHiAt
  have hsub : 708 - bi = (708 - (bi + 1)) + 1 := by omega
  have hidx : 707 - (708 - (bi + 1)) = bi := by omega
  rw [hsub]
  simp only [qHiRevState, hidx]

theorem buildQLoAux_spec (a : ℕ → ℕ) :
    ∀ (k : ℕ) (_hk : k ≤ 708) (q2 q3 q4 : ℕ) (acc : List (ℕ × ℕ × ℕ)),
      (q2, q3, q4) = qLoAt a k →
      let pT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList a)
      buildQLoAux a pT k q2 q3 q4 acc = listOfFn (qLoAt a) (k + 1) 0 ++ acc
  | 0, _, q2, q3, q4, acc, hq => by
    simp only [buildQLoAux, listOfFn, hq]
    rfl
  | bi + 1, hk, q2, q3, q4, acc, hq => by
    simp only [buildQLoAux]
    have hp : BTree.get 10 (btreeOfListFast (0, 0, 0, 0) 10 (buildPList a)) bi = pState a bi :=
      btree_get_buildPList a bi (by omega)
    rw [hp]
    have hqstep := qLoAt_step a bi (by omega)
    rcases hp_eq : pState a bi with ⟨p1, p2, p3, p4⟩
    rw [hp_eq] at hqstep
    dsimp only [] at hqstep ⊢
    have hnext : (if 228 ≤ bi then
        (Nat.land (q2 + mulShiftMask1000 p1 (a bi) bi) MASK1000_POLY,
         Nat.land (q3 + mulShiftMask1000 p2 (a bi) bi) MASK1000_POLY,
         Nat.land (q4 + mulShiftMask1000 p3 (a bi) bi) MASK1000_POLY)
      else (q2, q3, q4)) = qLoAt a bi := by
      rw [hqstep, ← hq]; rfl
    have hsplit : listOfFn (qLoAt a) (bi + 1) 0 ++ ((q2, q3, q4) :: acc) =
        listOfFn (qLoAt a) (bi + 2) 0 ++ acc := by
      rw [hq]; exact listOfFn_append_cons (qLoAt a) (bi + 1) acc
    by_cases h228 : 228 ≤ bi
    · simp only [h228, ↓reduceIte] at hnext ⊢
      rw [buildQLoAux_spec a bi (by omega) _ _ _ _ hnext, hsplit]
    · simp only [h228, ↓reduceIte] at hnext ⊢
      rw [buildQLoAux_spec a bi (by omega) _ _ _ _ hnext, hsplit]

theorem btree_get_buildQLoList (a : ℕ → ℕ) (k : ℕ) (hk : k ≤ 708) :
    BTree.get 10 (btreeOfListFast (0, 0, 0) 10
      (buildQLoList a (btreeOfListFast (0, 0, 0, 0) 10 (buildPList a)))) k = qLoAt a k := by
  unfold buildQLoList
  have h0 : (0, 0, 0) = qLoAt a 708 := rfl
  have h := buildQLoAux_spec a 708 (Nat.le_refl _) 0 0 0 [] h0
  simp only [List.append_nil] at h
  rw [h, btreeOfListFast_get _ 10 _ k (by omega),
      listOfFn_get _ _ 709 0 k (by omega), Nat.zero_add]

theorem buildQHiAux_spec (a : ℕ → ℕ) :
    ∀ (k : ℕ) (_hk : k ≤ 708) (q2 q3 q4 : ℕ) (acc : List (ℕ × ℕ × ℕ)),
      (q2, q3, q4) = qHiAt a k →
      let pT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList a)
      buildQHiAux a pT k q2 q3 q4 acc = listOfFn (qHiAt a) (k + 1) 0 ++ acc
  | 0, _, q2, q3, q4, acc, hq => by
    simp only [buildQHiAux, listOfFn, hq]
    rfl
  | bi + 1, hk, q2, q3, q4, acc, hq => by
    simp only [buildQHiAux]
    have hp : BTree.get 10 (btreeOfListFast (0, 0, 0, 0) 10 (buildPList a)) (bi + 1) = pState a (bi + 1) :=
      btree_get_buildPList a (bi + 1) (by omega)
    rw [hp]
    have hqstep := qHiAt_step a bi (by omega)
    rcases hp_eq : pState a (bi + 1) with ⟨p1, p2, p3, p4⟩
    rw [hp_eq] at hqstep
    dsimp only [] at hqstep ⊢
    have hnext : (if 228 ≤ bi then
        (Nat.land (q2 + mulShiftMask1000 p1 (a bi) bi) MASK1000_POLY,
         Nat.land (q3 + mulShiftMask1000 p2 (a bi) bi) MASK1000_POLY,
         Nat.land (q4 + mulShiftMask1000 p3 (a bi) bi) MASK1000_POLY)
      else (q2, q3, q4)) = qHiAt a bi := by
      rw [hqstep, ← hq]; rfl
    have hsplit : listOfFn (qHiAt a) (bi + 1) 0 ++ ((q2, q3, q4) :: acc) =
        listOfFn (qHiAt a) (bi + 2) 0 ++ acc := by
      rw [hq]; exact listOfFn_append_cons (qHiAt a) (bi + 1) acc
    by_cases h228 : 228 ≤ bi
    · simp only [h228, ↓reduceIte] at hnext ⊢
      rw [buildQHiAux_spec a bi (by omega) _ _ _ _ hnext, hsplit]
    · simp only [h228, ↓reduceIte] at hnext ⊢
      rw [buildQHiAux_spec a bi (by omega) _ _ _ _ hnext, hsplit]

theorem btree_get_buildQHiList (a : ℕ → ℕ) (k : ℕ) (hk : k ≤ 708) :
    BTree.get 10 (btreeOfListFast (0, 0, 0) 10
      (buildQHiList a (btreeOfListFast (0, 0, 0, 0) 10 (buildPList a)))) k = qHiAt a k := by
  unfold buildQHiList
  have h0 : (0, 0, 0) = qHiAt a 708 := rfl
  have h := buildQHiAux_spec a 708 (Nat.le_refl _) 0 0 0 [] h0
  simp only [List.append_nil] at h
  rw [h, btreeOfListFast_get _ 10 _ k (by omega),
      listOfFn_get _ _ 709 0 k (by omega), Nat.zero_add]

/-! ##### Q1a: `checkV6Z_1a_S3Lo_ok` -/

def s3LoItem (tL aW u : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match Nat.ble 228 u with
  | false => (0, 0, 0, 0, 0, 0, 0)
  | true =>
    let (p1, p2, p3, p4) := pState (getPacked20 aW) u
    let n_lo := (3 * tL - 16 * (73 + u)) / 16
    (getPacked20 aW u, p1, p2, p3,
     sliceWin12 p2 (n_lo - 145), sliceWin12 p3 (n_lo - 218), sliceWin12 p4 (n_lo - 291))

theorem buildS3LoFwd_spec (tL aW : ℕ) :
    ∀ (rem u p1 p2 p3 p4 : ℕ) (acc : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      (p1, p2, p3, p4) = pState (getPacked20 aW) u →
      buildS3LoFwd MASK1000_POLY MASK12_POLY tL rem u (aW >>> (20 * u)) p1 p2 p3 p4 acc =
        (listOfFn (s3LoItem tL aW) rem u).reverse ++ acc
  | 0, _, _, _, _, _, acc, _ => by simp [buildS3LoFwd, listOfFn]
  | rem + 1, u, p1, p2, p3, p4, acc, hp => by
    simp only [buildS3LoFwd, withNat_eq]
    have hsh : (aW >>> (20 * u)) >>> 20 = aW >>> (20 * (u + 1)) := by
      rw [← Nat.shiftRight_add, show 20 * u + 20 = 20 * (u + 1) by omega]
    rw [hsh]
    have hitem : (match Nat.ble 228 u with
        | false => (0, 0, 0, 0, 0, 0, 0)
        | true =>
          let n_lo := (3 * tL - 16 * (73 + u)) / 16
          (Nat.land (aW >>> (20 * u)) MASK20, p1, p2, p3,
           sliceWin12S MASK12_POLY p2 (n_lo - 145),
           sliceWin12S MASK12_POLY p3 (n_lo - 218),
           sliceWin12S MASK12_POLY p4 (n_lo - 291))) = s3LoItem tL aW u := by
      unfold s3LoItem
      rw [← hp]
      cases Nat.ble 228 u
      · rfl
      · dsimp only [getPacked20]; rw [sliceWin12S_eq, sliceWin12S_eq, sliceWin12S_eq]
    have hnext := pStep_strict_eq u (Nat.land (aW >>> (20 * u)) MASK20) p1 p2 p3 p4
    have hnext' :
        (p1 + (match Nat.ble 1000 u with | false => Nat.land (aW >>> (20 * u)) MASK20 <<< (W_POLY * u) | true => 0),
         Nat.land (p2 + mulShiftMask1000S MASK1000_POLY p1 (2 * Nat.land (aW >>> (20 * u)) MASK20) u +
           (match Nat.ble 1000 (2 * u) with | false => (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) <<< (2 * (W_POLY * u)) | true => 0)) MASK1000_POLY,
         Nat.land (p3 + mulShiftMask1000S MASK1000_POLY p2 (3 * Nat.land (aW >>> (20 * u)) MASK20) u +
           mulShiftMask1000S MASK1000_POLY p1 (3 * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) (2 * u) +
           (match Nat.ble 1000 (3 * u) with | false => (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) <<< (3 * (W_POLY * u)) | true => 0)) MASK1000_POLY,
         Nat.land (p4 + mulShiftMask1000S MASK1000_POLY p3 (4 * Nat.land (aW >>> (20 * u)) MASK20) u +
           mulShiftMask1000S MASK1000_POLY p2 (6 * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) (2 * u) +
           mulShiftMask1000S MASK1000_POLY p1 (4 * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) (3 * u) +
           (match Nat.ble 1000 (4 * u) with | false => ((Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) <<< (4 * (W_POLY * u)) | true => 0)) MASK1000_POLY) =
        pState (getPacked20 aW) (u + 1) :=
      hnext.trans (by rw [hp]; rfl)
    exact (buildS3LoFwd_spec tL aW rem (u + 1) _ _ _ _ _ hnext').trans (by
      simp only [listOfFn, List.reverse_cons, List.append_assoc]
      exact congrArg ((listOfFn (s3LoItem tL aW) rem (u + 1)).reverse ++ ·) (congrArg (· :: acc) hitem))

theorem evalS3LoBwd_spec (tL tR aW : ℕ) :
    ∀ (k : ℕ) (_hk : k ≤ 708) (q2 q3 q4 : ℕ) (acc : List ℕ),
      (q2, q3, q4) = qLoAt (getPacked20 aW) k →
      let pLoT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aW))
      let qLoT := btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aW) pLoT)
      evalS3LoBwd MASK_POLY MASK1000_POLY MASK12_POLY tL tR k
        (listOfFn (s3LoItem tL aW) k 0).reverse q2 q3 q4 acc =
        listOfFn (packS3LoVal tL tR pLoT qLoT) k 0 ++ acc
  | 0, _, _, _, _, acc, _ => by simp [evalS3LoBwd, listOfFn]
  | bi1 + 1, hk, q2, q3, q4, acc, hq => by
    rw [← listOfFn_reverse_cons (s3LoItem tL aW) bi1]
    simp only [evalS3LoBwd, withNat_eq]
    have hpT : BTree.get 10 (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aW))) bi1 =
        pState (getPacked20 aW) bi1 := btree_get_buildPList _ bi1 (by omega)
    have hqT : BTree.get 10 (btreeOfListFast (0, 0, 0) 10
        (buildQLoList (getPacked20 aW) (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aW))))) (bi1 + 1) =
        (q2, q3, q4) := by
      rw [btree_get_buildQLoList _ (bi1 + 1) (by omega), ← hq]
    have hqstep := qLoAt_step (getPacked20 aW) bi1 (by omega)
    rcases hp_eq : pState (getPacked20 aW) bi1 with ⟨p1, p2, p3, p4⟩
    rw [hp_eq] at hqstep
    have hsplit :
        listOfFn (packS3LoVal tL tR
          (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aW)))
          (btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aW)
            (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aW)))))) bi1 0 ++
        (packS3LoVal tL tR
          (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aW)))
          (btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aW)
            (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aW))))) bi1 :: acc) =
        listOfFn (packS3LoVal tL tR
          (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aW)))
          (btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aW)
            (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aW)))))) (bi1 + 1) 0 ++ acc :=
      listOfFn_append_cons _ bi1 acc
    cases h228 : Nat.ble 228 bi1
    · have hlt : ¬(228 ≤ bi1) := by have := lt_of_ble_false h228; omega
      have hq_next : (q2, q3, q4) = qLoAt (getPacked20 aW) bi1 := by
        rw [hqstep, ← hq]; unfold qStep; simp [hlt]
      have hitem0 : s3LoItem tL aW bi1 = (0, 0, 0, 0, 0, 0, 0) := by
        unfold s3LoItem; rw [h228]
      rw [hitem0]
      dsimp only []
      have hval :
          minN ((evalS3WinRangeS MASK_POLY
            (0 + 2 * sliceWin12S MASK12_POLY q2 ((3 * tL - 16 * (73 + bi1)) / 16 - 145))
            (0 + 3 * sliceWin12S MASK12_POLY q3 ((3 * tL - 16 * (73 + bi1)) / 16 - 218))
            (0 + 4 * sliceWin12S MASK12_POLY q4 ((3 * tL - 16 * (73 + bi1)) / 16 - 291))
            ((3 * tL - 16 * (73 + bi1)) / 16 - 145)
            ((3 * tL - 16 * (73 + bi1)) / 16 - 218)
            ((3 * tL - 16 * (73 + bi1)) / 16 - 291)
            (3 * tL - 16 * (73 + bi1)) (3 * tR - 16 * (72 + bi1))
            ((3 * tR - 16 * (72 + bi1)) / 16 + 1 - (3 * tL - 16 * (73 + bi1)) / 16)
            ((3 * tL - 16 * (73 + bi1)) / 16) (1000000000000000000, 0)).1 - 100) 1000000001 =
          packS3LoVal tL tR
            (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aW)))
            (btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aW)
              (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aW))))) bi1 := by
        unfold packS3LoVal
        rw [hpT, hqT, hp_eq, h228]
        simp only [evalS3WinRangeS_eq, sliceWin12S_eq]
      rw [hval, evalS3LoBwd_spec tL tR aW bi1 (by omega) _ _ _ _ hq_next, hsplit]
    · have hge : 228 ≤ bi1 := Nat.le_of_ble_eq_true h228
      have hq_next :
          (Nat.land (q2 + mulShiftMask1000S MASK1000_POLY p1 (getPacked20 aW bi1) bi1) MASK1000_POLY,
           Nat.land (q3 + mulShiftMask1000S MASK1000_POLY p2 (getPacked20 aW bi1) bi1) MASK1000_POLY,
           Nat.land (q4 + mulShiftMask1000S MASK1000_POLY p3 (getPacked20 aW bi1) bi1) MASK1000_POLY) =
          qLoAt (getPacked20 aW) bi1 := by
        rw [hqstep, ← hq]; unfold qStep; simp [hge, mulShiftMask1000S_eq]
      have hitem1 : s3LoItem tL aW bi1 =
          (getPacked20 aW bi1, p1, p2, p3,
           sliceWin12 p2 ((3 * tL - 16 * (73 + bi1)) / 16 - 145),
           sliceWin12 p3 ((3 * tL - 16 * (73 + bi1)) / 16 - 218),
           sliceWin12 p4 ((3 * tL - 16 * (73 + bi1)) / 16 - 291)) := by
        unfold s3LoItem; rw [h228, hp_eq]
      rw [hitem1]
      dsimp only []
      have hval :
          minN ((evalS3WinRangeS MASK_POLY
            (sliceWin12 p2 ((3 * tL - 16 * (73 + bi1)) / 16 - 145) +
              2 * sliceWin12S MASK12_POLY q2 ((3 * tL - 16 * (73 + bi1)) / 16 - 145))
            (sliceWin12 p3 ((3 * tL - 16 * (73 + bi1)) / 16 - 218) +
              3 * sliceWin12S MASK12_POLY q3 ((3 * tL - 16 * (73 + bi1)) / 16 - 218))
            (sliceWin12 p4 ((3 * tL - 16 * (73 + bi1)) / 16 - 291) +
              4 * sliceWin12S MASK12_POLY q4 ((3 * tL - 16 * (73 + bi1)) / 16 - 291))
            ((3 * tL - 16 * (73 + bi1)) / 16 - 145)
            ((3 * tL - 16 * (73 + bi1)) / 16 - 218)
            ((3 * tL - 16 * (73 + bi1)) / 16 - 291)
            (3 * tL - 16 * (73 + bi1)) (3 * tR - 16 * (72 + bi1))
            ((3 * tR - 16 * (72 + bi1)) / 16 + 1 - (3 * tL - 16 * (73 + bi1)) / 16)
            ((3 * tL - 16 * (73 + bi1)) / 16) (1000000000000000000, 0)).1 - 100) 1000000001 =
          packS3LoVal tL tR
            (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aW)))
            (btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aW)
              (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aW))))) bi1 := by
        unfold packS3LoVal
        rw [hpT, hqT, hp_eq, h228]
        simp only [evalS3WinRangeS_eq, sliceWin12S_eq]
      rw [hval, evalS3LoBwd_spec tL tR aW bi1 (by omega) _ _ _ _ hq_next, hsplit]

theorem checkV6Z_1a_S3Lo_ok (c : CellCert) (aLoW s3LoW : ℕ)
    (h : checkV6Z_1a_S3Lo c aLoW s3LoW = true) :
    let pLoT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoW))
    let qLoT := btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoW) pLoT)
    mkS3LoP c.tL_num c.tR_num pLoT qLoT = s3LoW := by
  unfold checkV6Z_1a_S3Lo at h
  repeat rw [withNat_eq] at h
  dsimp only [] at h
  have hfwd := buildS3LoFwd_spec c.tL_num aLoW 708 0 0 0 0 0 [] rfl
  simp only [Nat.mul_zero, Nat.shiftRight_zero, List.append_nil] at hfwd
  rw [hfwd] at h
  have hbwd := evalS3LoBwd_spec c.tL_num c.tR_num aLoW 708 (Nat.le_refl _) 0 0 0 [] rfl
  simp only [List.append_nil] at hbwd
  rw [hbwd, packListDC_eq_packStrictDC 32 708 10] at h
  exact Nat.eq_of_beq_eq_true h

/-! ##### Q1b: `checkV6Z_1b_FinLo_ok` -/

theorem m1FinPartnerLoop_eq (tL tR q rkRow : ℕ) :
    ∀ (k qp : ℕ) (fnd : Bool) (mn : ℕ),
      m1FinPartnerLoop tL tR q k qp (rkRow >>> (20 * qp)) fnd mn =
        (let (f, m) := foldRangeAux (fun (p : Bool × ℕ) i =>
            match Nat.ble (i + 1) q && isPartnerN tL tR q i with
            | true =>
              let v := getPacked20 rkRow i
              match p.1 with | true => (true, minN p.2 v) | false => (true, v)
            | false => p) k qp (fnd, mn)
         match f with | true => m | false => 0)
  | 0, _, _, _ => rfl
  | k + 1, qp, fnd, mn => by
    simp only [m1FinPartnerLoop, foldRangeAux]
    have hsh : (rkRow >>> (20 * qp)) >>> 20 = rkRow >>> (20 * (qp + 1)) := by
      rw [← Nat.shiftRight_add, show 20 * qp + 20 = 20 * (qp + 1) by omega]
    rw [hsh]
    cases (Nat.ble (qp + 1) q && isPartnerN tL tR q qp)
    · exact m1FinPartnerLoop_eq tL tR q rkRow k (qp + 1) fnd mn
    · cases fnd <;> exact m1FinPartnerLoop_eq tL tR q rkRow k (qp + 1) true _

theorem m1FinShift_eq (c : CellCert) (pInfoW q : ℕ) :
    m1FinShift c.tL_num c.tR_num
      (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3)
      (getPacked40 pInfoW q) q =
    m1FinNat c.tL_num c.tR_num (mkBrMRowT c) pInfoW q := by
  unfold m1FinShift m1FinNat foldIcc
  cases (Nat.ble (16 * (145 + q) + 1) (3 * c.tL_num) && Nat.ble (3 * c.tR_num + 1) (16 * (144 + 2 * q)))
  · rfl
  · dsimp only []
    cases Nat.ble (pInfoQpm (getPacked40 pInfoW q)) (pInfoQpx (getPacked40 pInfoW q))
    · rfl
    · dsimp only []
      unfold partnerRegN mkBrMRowT
      cases Nat.ble 348 q
      · cases Nat.ble 228 q
        · dsimp only []
          rw [getBrRow4_eq _ 3 (by omega), btreeOfListFast_get 0 2 _ 3 (by omega)]
          exact m1FinPartnerLoop_eq c.tL_num c.tR_num q _ _ _ false 350001
        · dsimp only []
          rw [getBrRow4_eq _ 2 (by omega), btreeOfListFast_get 0 2 _ 2 (by omega)]
          exact m1FinPartnerLoop_eq c.tL_num c.tR_num q _ _ _ false 350001
      · dsimp only []
        rw [getBrRow4_eq _ 1 (by omega), btreeOfListFast_get 0 2 _ 1 (by omega)]
        exact m1FinPartnerLoop_eq c.tL_num c.tR_num q _ _ _ false 350001

theorem checkFinLoShiftAux_spec (c : CellCert) (aLoW pInfoW : ℕ)
    (pLoT : BTree (ℕ × ℕ × ℕ × ℕ)) (hpLoT : ∀ q < 708, BTree.get 10 pLoT q = pState (getPacked20 aLoW) q) :
    ∀ (rem u p1 p2 p3 p4 : ℕ), u + rem ≤ 708 →
      (p1, p2, p3, p4) = pState (getPacked20 aLoW) u →
      checkFinLoShiftAux MASK_POLY MASK1000_POLY MASK12_POLY c.tL_num c.tR_num c.eta_num
        (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3)
        rem u (aLoW >>> (20 * u)) (pInfoW >>> (40 * u)) p1 p2 p3 p4 = true →
      allRangeAux (fun q =>
        match Nat.ble 228 q with
        | false => true
        | true =>
          let ylo := 3 * c.tL_num - 16 * (73 + q)
          let yhi := 3 * c.tR_num - 16 * (72 + q)
          let n_lo := ylo / 16
          let n_hi := yhi / 16
          let b2 := n_lo - 145
          let b3 := n_lo - 218
          let b4 := n_lo - 291
          let m1 := m1FinNat c.tL_num c.tR_num (mkBrMRowT c) pInfoW q
          let (_, p2l, p3l, p4l) := BTree.get 10 pLoT q
          let w2 := sliceWin12 p2l b2
          let w3 := sliceWin12 p3l b3
          let w4 := sliceWin12 p4l b4
          let vlo := (evalS3WinRange w2 w3 w4 b2 b3 b4 ylo yhi (n_hi + 1 - n_lo) n_lo
            (1000000000000000000, 0)).1
          let lhs := rstarHiN q (2 * (72 + q)) + errFQHiN q
          let prod := (getPacked20 aLoW q * (m1 * 100 + vlo)) / 10000
          Nat.ble (n_hi - n_lo) 8 && Nat.ble 101 prod && Nat.ble lhs ((1000 - c.eta_num) * (prod - 100)))
        rem u = true
  | 0, _, _, _, _, _, _, _, _ => rfl
  | rem + 1, u, p1, p2, p3, p4, hle, hp, h => by
    simp only [checkFinLoShiftAux, withNat_eq] at h
    simp only [allRangeAux]
    have hpT : BTree.get 10 pLoT u = (p1, p2, p3, p4) := by
      rw [hpLoT u (by omega), ← hp]
    have hm1 : m1FinShift c.tL_num c.tR_num
        (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3)
        (Nat.land (pInfoW >>> (40 * u)) MASK40) u =
        m1FinNat c.tL_num c.tR_num (mkBrMRowT c) pInfoW u :=
      m1FinShift_eq c pInfoW u
    have hshA : (aLoW >>> (20 * u)) >>> 20 = aLoW >>> (20 * (u + 1)) := by
      rw [← Nat.shiftRight_add, show 20 * u + 20 = 20 * (u + 1) by omega]
    have hshP : (pInfoW >>> (40 * u)) >>> 40 = pInfoW >>> (40 * (u + 1)) := by
      rw [← Nat.shiftRight_add, show 40 * u + 40 = 40 * (u + 1) by omega]
    have hnext :
        (p1 + (match Nat.ble 1000 u with | false => Nat.land (aLoW >>> (20 * u)) MASK20 <<< (W_POLY * u) | true => 0),
         Nat.land (p2 + mulShiftMask1000S MASK1000_POLY p1 (2 * Nat.land (aLoW >>> (20 * u)) MASK20) u +
           (match Nat.ble 1000 (2 * u) with | false => (Nat.land (aLoW >>> (20 * u)) MASK20 * Nat.land (aLoW >>> (20 * u)) MASK20) <<< (2 * (W_POLY * u)) | true => 0)) MASK1000_POLY,
         Nat.land (p3 + mulShiftMask1000S MASK1000_POLY p2 (3 * Nat.land (aLoW >>> (20 * u)) MASK20) u +
           mulShiftMask1000S MASK1000_POLY p1 (3 * (Nat.land (aLoW >>> (20 * u)) MASK20 * Nat.land (aLoW >>> (20 * u)) MASK20)) (2 * u) +
           (match Nat.ble 1000 (3 * u) with | false => (Nat.land (aLoW >>> (20 * u)) MASK20 * Nat.land (aLoW >>> (20 * u)) MASK20 * Nat.land (aLoW >>> (20 * u)) MASK20) <<< (3 * (W_POLY * u)) | true => 0)) MASK1000_POLY,
         Nat.land (p4 + mulShiftMask1000S MASK1000_POLY p3 (4 * Nat.land (aLoW >>> (20 * u)) MASK20) u +
           mulShiftMask1000S MASK1000_POLY p2 (6 * (Nat.land (aLoW >>> (20 * u)) MASK20 * Nat.land (aLoW >>> (20 * u)) MASK20)) (2 * u) +
           mulShiftMask1000S MASK1000_POLY p1 (4 * (Nat.land (aLoW >>> (20 * u)) MASK20 * Nat.land (aLoW >>> (20 * u)) MASK20 * Nat.land (aLoW >>> (20 * u)) MASK20)) (3 * u) +
           (match Nat.ble 1000 (4 * u) with | false => ((Nat.land (aLoW >>> (20 * u)) MASK20 * Nat.land (aLoW >>> (20 * u)) MASK20) * (Nat.land (aLoW >>> (20 * u)) MASK20 * Nat.land (aLoW >>> (20 * u)) MASK20)) <<< (4 * (W_POLY * u)) | true => 0)) MASK1000_POLY) =
        pState (getPacked20 aLoW) (u + 1) :=
      (pStep_strict_eq u (Nat.land (aLoW >>> (20 * u)) MASK20) p1 p2 p3 p4).trans (by rw [hp]; rfl)
    cases h228 : Nat.ble 228 u <;> rw [h228] at h
    · dsimp only [] at h ⊢
      rw [hshA, hshP] at h
      exact checkFinLoShiftAux_spec c aLoW pInfoW pLoT hpLoT rem (u + 1) _ _ _ _ (by omega) hnext h
    · dsimp only [] at h ⊢
      have hok_eq :
          (let ylo := 3 * c.tL_num - 16 * (73 + u)
           let yhi := 3 * c.tR_num - 16 * (72 + u)
           let n_lo := ylo / 16
           let n_hi := yhi / 16
           let b2 := n_lo - 145
           let b3 := n_lo - 218
           let b4 := n_lo - 291
           let m1 := m1FinShift c.tL_num c.tR_num
             (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3)
             (Nat.land (pInfoW >>> (40 * u)) MASK40) u
           let w2 := sliceWin12S MASK12_POLY p2 b2
           let w3 := sliceWin12S MASK12_POLY p3 b3
           let w4 := sliceWin12S MASK12_POLY p4 b4
           let vlo := (evalS3WinRangeS MASK_POLY w2 w3 w4 b2 b3 b4 ylo yhi (n_hi + 1 - n_lo) n_lo
             (1000000000000000000, 0)).1
           let lhs := rstarHiN u (2 * (72 + u)) + errFQHiN u
           let prod := (Nat.land (aLoW >>> (20 * u)) MASK20 * (m1 * 100 + vlo)) / 10000
           Nat.ble (n_hi - n_lo) 8 && Nat.ble 101 prod && Nat.ble lhs ((1000 - c.eta_num) * (prod - 100))) =
          (let ylo := 3 * c.tL_num - 16 * (73 + u)
           let yhi := 3 * c.tR_num - 16 * (72 + u)
           let n_lo := ylo / 16
           let n_hi := yhi / 16
           let b2 := n_lo - 145
           let b3 := n_lo - 218
           let b4 := n_lo - 291
           let m1 := m1FinNat c.tL_num c.tR_num (mkBrMRowT c) pInfoW u
           let (_, p2l, p3l, p4l) := BTree.get 10 pLoT u
           let w2 := sliceWin12 p2l b2
           let w3 := sliceWin12 p3l b3
           let w4 := sliceWin12 p4l b4
           let vlo := (evalS3WinRange w2 w3 w4 b2 b3 b4 ylo yhi (n_hi + 1 - n_lo) n_lo
             (1000000000000000000, 0)).1
           let lhs := rstarHiN u (2 * (72 + u)) + errFQHiN u
           let prod := (getPacked20 aLoW u * (m1 * 100 + vlo)) / 10000
           Nat.ble (n_hi - n_lo) 8 && Nat.ble 101 prod && Nat.ble lhs ((1000 - c.eta_num) * (prod - 100))) := by
        rw [hpT]
        dsimp only []
        rw [sliceWin12S_eq, sliceWin12S_eq, sliceWin12S_eq, evalS3WinRangeS_eq, hm1]
        rfl
      dsimp only [] at hok_eq
      rw [← hok_eq]
      cases hok : (let ylo := 3 * c.tL_num - 16 * (73 + u)
           let yhi := 3 * c.tR_num - 16 * (72 + u)
           let n_lo := ylo / 16
           let n_hi := yhi / 16
           let b2 := n_lo - 145
           let b3 := n_lo - 218
           let b4 := n_lo - 291
           let m1 := m1FinShift c.tL_num c.tR_num
             (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3)
             (Nat.land (pInfoW >>> (40 * u)) MASK40) u
           let w2 := sliceWin12S MASK12_POLY p2 b2
           let w3 := sliceWin12S MASK12_POLY p3 b3
           let w4 := sliceWin12S MASK12_POLY p4 b4
           let vlo := (evalS3WinRangeS MASK_POLY w2 w3 w4 b2 b3 b4 ylo yhi (n_hi + 1 - n_lo) n_lo
             (1000000000000000000, 0)).1
           let lhs := rstarHiN u (2 * (72 + u)) + errFQHiN u
           let prod := (Nat.land (aLoW >>> (20 * u)) MASK20 * (m1 * 100 + vlo)) / 10000
           Nat.ble (n_hi - n_lo) 8 && Nat.ble 101 prod && Nat.ble lhs ((1000 - c.eta_num) * (prod - 100)))
      · dsimp only [] at hok; rw [hok] at h; exact Bool.noConfusion h
      · dsimp only [] at hok; rw [hok, hshA, hshP] at h
        exact checkFinLoShiftAux_spec c aLoW pInfoW pLoT hpLoT rem (u + 1) _ _ _ _ (by omega) hnext h

theorem allRangeAux_drop_prefix (p : ℕ → Bool) :
    ∀ (a b s : ℕ), allRangeAux p (a + b) s = true → allRangeAux p b (s + a) = true
  | 0, b, s, h => by simpa only [Nat.zero_add, Nat.add_zero] using h
  | a + 1, b, s, h => by
    rw [Nat.succ_add] at h
    unfold allRangeAux at h
    cases hp : p s <;> rw [hp] at h
    · exact Bool.noConfusion h
    · have := allRangeAux_drop_prefix p a b (s + 1) h
      rwa [show s + 1 + a = s + (a + 1) by omega] at this

theorem checkV6Z_1b_FinLo_ok (c : CellCert) (aLoW pInfoW : ℕ)
    (h : checkV6Z_1b_FinLo c aLoW pInfoW = true) :
    let pLoT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoW))
    checkFinLo c.tL_num c.tR_num c.eta_num (mkBrMRowT c) aLoW pLoT pInfoW = true := by
  unfold checkV6Z_1b_FinLo at h
  repeat rw [withNat_eq] at h
  have h0 : checkFinLoShiftAux MASK_POLY MASK1000_POLY MASK12_POLY c.tL_num c.tR_num c.eta_num
      (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3)
      708 0 (aLoW >>> (20 * 0)) (pInfoW >>> (40 * 0)) 0 0 0 0 = true := by
    simpa only [Nat.mul_zero, Nat.shiftRight_zero] using h
  have hall := checkFinLoShiftAux_spec c aLoW pInfoW
      (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoW)))
      (fun q hq => btree_get_buildPList _ q (by omega)) 708 0 0 0 0 0 (Nat.le_refl _) rfl h0
  have htail := allRangeAux_drop_prefix _ 228 480 0 hall
  unfold checkFinLo allIcc
  simp only [show 707 + 1 - 228 = 480 by decide]
  rw [← htail]
  exact allRangeAux_congr 480 228 fun q hq1 _ => by
    have hble : Nat.ble 228 q = true := Nat.ble_eq.mpr hq1
    simp only [hble]

/-! ##### Q2a: `checkV6Z_2a_S3Hi_ok` -/

theorem unpackRevList_spec (W mask v : ℕ) :
    ∀ (k start : ℕ) (acc : List ℕ),
      unpackRevList W mask k (v >>> (W * start)) acc =
        (listOfFn (fun i => Nat.land (v >>> (W * i)) mask) k start).reverse ++ acc
  | 0, _, acc => by simp [unpackRevList, listOfFn]
  | k + 1, start, acc => by
    simp only [unpackRevList, withNat_eq]
    have hsh : (v >>> (W * start)) >>> W = v >>> (W * (start + 1)) := by
      rw [← Nat.shiftRight_add, show W * start + W = W * (start + 1) by rw [Nat.mul_succ]]
    rw [hsh, unpackRevList_spec W mask v k (start + 1)]
    simp [listOfFn, List.reverse_cons, List.append_assoc]

def s3HiItem (tL aW u : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match Nat.ble 228 u with
  | false => (0, 0, 0, 0, 0, 0, 0)
  | true =>
    let (np1, np2, np3, np4) := pState (getPacked20 aW) (u + 1)
    let n_lo := (3 * tL - 16 * (73 + u)) / 16
    (getPacked20 aW u, np1, np2, np3,
     sliceWin12 np2 (n_lo - 145), sliceWin12 np3 (n_lo - 218), sliceWin12 np4 (n_lo - 291))

theorem buildS3HiFwd_spec (tL aW : ℕ) :
    ∀ (rem u p1 p2 p3 p4 : ℕ) (acc : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
      (p1, p2, p3, p4) = pState (getPacked20 aW) u →
      buildS3HiFwd MASK1000_POLY MASK12_POLY tL rem u (aW >>> (20 * u)) p1 p2 p3 p4 acc =
        (listOfFn (s3HiItem tL aW) rem u).reverse ++ acc
  | 0, _, _, _, _, _, acc, _ => by simp [buildS3HiFwd, listOfFn]
  | rem + 1, u, p1, p2, p3, p4, acc, hp => by
    simp only [buildS3HiFwd, withNat_eq]
    have hsh : (aW >>> (20 * u)) >>> 20 = aW >>> (20 * (u + 1)) := by
      rw [← Nat.shiftRight_add, show 20 * u + 20 = 20 * (u + 1) by omega]
    rw [hsh]
    have hnext :
        (p1 + (match Nat.ble 1000 u with | false => Nat.land (aW >>> (20 * u)) MASK20 <<< (W_POLY * u) | true => 0),
         Nat.land (p2 + mulShiftMask1000S MASK1000_POLY p1 (2 * Nat.land (aW >>> (20 * u)) MASK20) u +
           (match Nat.ble 1000 (2 * u) with | false => (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) <<< (2 * (W_POLY * u)) | true => 0)) MASK1000_POLY,
         Nat.land (p3 + mulShiftMask1000S MASK1000_POLY p2 (3 * Nat.land (aW >>> (20 * u)) MASK20) u +
           mulShiftMask1000S MASK1000_POLY p1 (3 * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) (2 * u) +
           (match Nat.ble 1000 (3 * u) with | false => (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) <<< (3 * (W_POLY * u)) | true => 0)) MASK1000_POLY,
         Nat.land (p4 + mulShiftMask1000S MASK1000_POLY p3 (4 * Nat.land (aW >>> (20 * u)) MASK20) u +
           mulShiftMask1000S MASK1000_POLY p2 (6 * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) (2 * u) +
           mulShiftMask1000S MASK1000_POLY p1 (4 * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) (3 * u) +
           (match Nat.ble 1000 (4 * u) with | false => ((Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) <<< (4 * (W_POLY * u)) | true => 0)) MASK1000_POLY) =
        pState (getPacked20 aW) (u + 1) :=
      (pStep_strict_eq u (Nat.land (aW >>> (20 * u)) MASK20) p1 p2 p3 p4).trans (by rw [hp]; rfl)
    have hitem : (match Nat.ble 228 u with
        | false => (0, 0, 0, 0, 0, 0, 0)
        | true =>
          let n_lo := (3 * tL - 16 * (73 + u)) / 16
          (Nat.land (aW >>> (20 * u)) MASK20,
           p1 + (match Nat.ble 1000 u with | false => Nat.land (aW >>> (20 * u)) MASK20 <<< (W_POLY * u) | true => 0),
           Nat.land (p2 + mulShiftMask1000S MASK1000_POLY p1 (2 * Nat.land (aW >>> (20 * u)) MASK20) u +
             (match Nat.ble 1000 (2 * u) with | false => (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) <<< (2 * (W_POLY * u)) | true => 0)) MASK1000_POLY,
           Nat.land (p3 + mulShiftMask1000S MASK1000_POLY p2 (3 * Nat.land (aW >>> (20 * u)) MASK20) u +
             mulShiftMask1000S MASK1000_POLY p1 (3 * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) (2 * u) +
             (match Nat.ble 1000 (3 * u) with | false => (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) <<< (3 * (W_POLY * u)) | true => 0)) MASK1000_POLY,
           sliceWin12S MASK12_POLY
             (Nat.land (p2 + mulShiftMask1000S MASK1000_POLY p1 (2 * Nat.land (aW >>> (20 * u)) MASK20) u +
               (match Nat.ble 1000 (2 * u) with | false => (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) <<< (2 * (W_POLY * u)) | true => 0)) MASK1000_POLY)
             (n_lo - 145),
           sliceWin12S MASK12_POLY
             (Nat.land (p3 + mulShiftMask1000S MASK1000_POLY p2 (3 * Nat.land (aW >>> (20 * u)) MASK20) u +
               mulShiftMask1000S MASK1000_POLY p1 (3 * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) (2 * u) +
               (match Nat.ble 1000 (3 * u) with | false => (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) <<< (3 * (W_POLY * u)) | true => 0)) MASK1000_POLY)
             (n_lo - 218),
           sliceWin12S MASK12_POLY
             (Nat.land (p4 + mulShiftMask1000S MASK1000_POLY p3 (4 * Nat.land (aW >>> (20 * u)) MASK20) u +
               mulShiftMask1000S MASK1000_POLY p2 (6 * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) (2 * u) +
               mulShiftMask1000S MASK1000_POLY p1 (4 * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) (3 * u) +
               (match Nat.ble 1000 (4 * u) with | false => ((Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) <<< (4 * (W_POLY * u)) | true => 0)) MASK1000_POLY)
             (n_lo - 291))) = s3HiItem tL aW u := by
      unfold s3HiItem
      rw [← hnext]
      cases Nat.ble 228 u
      · rfl
      · dsimp only [getPacked20]; rw [sliceWin12S_eq, sliceWin12S_eq, sliceWin12S_eq]
    exact (buildS3HiFwd_spec tL aW rem (u + 1) _ _ _ _ _ hnext).trans (by
      simp only [listOfFn, List.reverse_cons, List.append_assoc]
      exact congrArg ((listOfFn (s3HiItem tL aW) rem (u + 1)).reverse ++ ·) (congrArg (· :: acc) hitem))

theorem evalS3HiBwdZ_spec (tL tR aHiW s3LoW : ℕ) :
    ∀ (k : ℕ) (_hk : k ≤ 708) (q2 q3 q4 : ℕ) (acc : List ℕ),
      (q2, q3, q4) = qHiAt (getPacked20 aHiW) k →
      let pHiT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW))
      let qHiT := btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiW) pHiT)
      let s3LoT := unpackTree MASK32 32 10 s3LoW
      evalS3HiBwdZ MASK_POLY MASK1000_POLY MASK12_POLY tL tR k
        (listOfFn (s3HiItem tL aHiW) k 0).reverse
        (listOfFn (getPacked32 s3LoW) k 0).reverse q2 q3 q4 acc =
        listOfFn (packS3FromLoVal tL tR s3LoT pHiT qHiT) k 0 ++ acc
  | 0, _, _, _, _, acc, _ => by simp [evalS3HiBwdZ, listOfFn]
  | bi1 + 1, hk, q2, q3, q4, acc, hq => by
    rw [← listOfFn_reverse_cons (s3HiItem tL aHiW) bi1,
        ← listOfFn_reverse_cons (getPacked32 s3LoW) bi1]
    simp only [evalS3HiBwdZ, withNat_eq]
    have hpT : BTree.get 10 (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW))) (bi1 + 1) =
        pState (getPacked20 aHiW) (bi1 + 1) := btree_get_buildPList _ (bi1 + 1) (by omega)
    have hqT : BTree.get 10 (btreeOfListFast (0, 0, 0) 10
        (buildQHiList (getPacked20 aHiW) (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW))))) bi1 =
        qHiAt (getPacked20 aHiW) bi1 := btree_get_buildQHiList _ bi1 (by omega)
    have hs3LoT : BTree.get 10 (unpackTree MASK32 32 10 s3LoW) bi1 = getPacked32 s3LoW bi1 := by
      unfold getPacked32; rw [mask32_eq]
      exact btree_get_unpackTree 32 32 (Nat.le_refl 32) 10 s3LoW bi1 (by omega)
    have hqstep := qHiAt_step (getPacked20 aHiW) bi1 (by omega)
    rcases hp_eq : pState (getPacked20 aHiW) (bi1 + 1) with ⟨np1, np2, np3, np4⟩
    rw [hp_eq] at hqstep
    have hsplit :
        listOfFn (packS3FromLoVal tL tR (unpackTree MASK32 32 10 s3LoW)
          (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW)))
          (btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiW)
            (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW)))))) bi1 0 ++
        (packS3FromLoVal tL tR (unpackTree MASK32 32 10 s3LoW)
          (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW)))
          (btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiW)
            (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW))))) bi1 :: acc) =
        listOfFn (packS3FromLoVal tL tR (unpackTree MASK32 32 10 s3LoW)
          (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW)))
          (btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiW)
            (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW)))))) (bi1 + 1) 0 ++ acc :=
      listOfFn_append_cons _ bi1 acc
    cases h228 : Nat.ble 228 bi1
    · have hlt : ¬(228 ≤ bi1) := by have := lt_of_ble_false h228; omega
      have hq_next : (q2, q3, q4) = qHiAt (getPacked20 aHiW) bi1 := by
        rw [hqstep, ← hq]; unfold qStep; simp [hlt]
      have hitem0 : s3HiItem tL aHiW bi1 = (0, 0, 0, 0, 0, 0, 0) := by
        unfold s3HiItem; rw [h228]
      rw [hitem0]
      dsimp only []
      have hval :
          (let xlo := 3 * tL - 16 * (73 + bi1)
           let xhi := 3 * tR - 16 * (72 + bi1)
           let n_lo := xlo / 16
           let n_hi := xhi / 16
           let b2 := n_lo - 145
           let b3 := n_lo - 218
           let b4 := n_lo - 291
           let w2h := 0 + 2 * sliceWin12S MASK12_POLY q2 b2
           let w3h := 0 + 3 * sliceWin12S MASK12_POLY q3 b3
           let w4h := 0 + 4 * sliceWin12S MASK12_POLY q4 b4
           let vhi := (evalS3WinRangeS MASK_POLY w2h w3h w4h b2 b3 b4 xlo xhi (n_hi + 1 - n_lo) n_lo
             (1000000000000000000, 0)).2
           let s3l := getPacked32 s3LoW bi1
           let s3h := vhi + 100
           let ok := Nat.ble (n_hi - n_lo) 8 && Nat.ble s3l s3h && Nat.ble s3h 1000000000
           minN s3l 1000000000 + (minN s3h 1000000000 <<< 32) + ((match ok with | true => 1 | false => 0) <<< 64)) =
          packS3FromLoVal tL tR (unpackTree MASK32 32 10 s3LoW)
            (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW)))
            (btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiW)
              (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW))))) bi1 := by
        unfold packS3FromLoVal
        rw [hpT, hqT, hs3LoT, hp_eq, ← hq_next, h228]
        simp only [evalS3WinRangeS_eq, sliceWin12S_eq]
        rfl
      have hcons : ∀ (L : List ℕ) {a b : ℕ}, a = b → L ++ a :: acc = L ++ b :: acc := by
        intro L a b he; rw [he]
      rw [evalS3HiBwdZ_spec tL tR aHiW s3LoW bi1 (by omega) _ _ _ _ hq_next, ← hsplit]
      exact hcons _ hval
    · have hge : 228 ≤ bi1 := Nat.le_of_ble_eq_true h228
      let nq2 := Nat.land (q2 + mulShiftMask1000S MASK1000_POLY np1 (getPacked20 aHiW bi1) bi1) MASK1000_POLY
      let nq3 := Nat.land (q3 + mulShiftMask1000S MASK1000_POLY np2 (getPacked20 aHiW bi1) bi1) MASK1000_POLY
      let nq4 := Nat.land (q4 + mulShiftMask1000S MASK1000_POLY np3 (getPacked20 aHiW bi1) bi1) MASK1000_POLY
      have hq_next : (nq2, nq3, nq4) = qHiAt (getPacked20 aHiW) bi1 := by
        rw [hqstep, ← hq]; unfold qStep; simp [nq2, nq3, nq4, hge, mulShiftMask1000S_eq]
      have hitem1 : s3HiItem tL aHiW bi1 =
          (getPacked20 aHiW bi1, np1, np2, np3,
           sliceWin12 np2 ((3 * tL - 16 * (73 + bi1)) / 16 - 145),
           sliceWin12 np3 ((3 * tL - 16 * (73 + bi1)) / 16 - 218),
           sliceWin12 np4 ((3 * tL - 16 * (73 + bi1)) / 16 - 291)) := by
        unfold s3HiItem; rw [h228, hp_eq]
      rw [hitem1]
      dsimp only []
      have hval :
          (let xlo := 3 * tL - 16 * (73 + bi1)
           let xhi := 3 * tR - 16 * (72 + bi1)
           let n_lo := xlo / 16
           let n_hi := xhi / 16
           let b2 := n_lo - 145
           let b3 := n_lo - 218
           let b4 := n_lo - 291
           let w2h := sliceWin12 np2 b2 + 2 * sliceWin12S MASK12_POLY nq2 b2
           let w3h := sliceWin12 np3 b3 + 3 * sliceWin12S MASK12_POLY nq3 b3
           let w4h := sliceWin12 np4 b4 + 4 * sliceWin12S MASK12_POLY nq4 b4
           let vhi := (evalS3WinRangeS MASK_POLY w2h w3h w4h b2 b3 b4 xlo xhi (n_hi + 1 - n_lo) n_lo
             (1000000000000000000, 0)).2
           let s3l := getPacked32 s3LoW bi1
           let s3h := vhi + 100
           let ok := Nat.ble (n_hi - n_lo) 8 && Nat.ble s3l s3h && Nat.ble s3h 1000000000
           minN s3l 1000000000 + (minN s3h 1000000000 <<< 32) + ((match ok with | true => 1 | false => 0) <<< 64)) =
          packS3FromLoVal tL tR (unpackTree MASK32 32 10 s3LoW)
            (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW)))
            (btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiW)
              (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW))))) bi1 := by
        unfold packS3FromLoVal
        rw [hpT, hqT, hs3LoT, hp_eq, ← hq_next, h228]
        simp only [evalS3WinRangeS_eq, sliceWin12S_eq]
        rfl
      have hcons : ∀ (L : List ℕ) {a b : ℕ}, a = b → L ++ a :: acc = L ++ b :: acc := by
        intro L a b he; rw [he]
      change evalS3HiBwdZ MASK_POLY MASK1000_POLY MASK12_POLY tL tR bi1
          (listOfFn (s3HiItem tL aHiW) bi1 0).reverse
          (listOfFn (getPacked32 s3LoW) bi1 0).reverse nq2 nq3 nq4 _ = _
      rw [evalS3HiBwdZ_spec tL tR aHiW s3LoW bi1 (by omega) nq2 nq3 nq4 _ hq_next, ← hsplit]
      exact hcons _ hval

theorem checkV6Z_2a_S3Hi_ok (c : CellCert) (aHiW s3LoW s3W : ℕ)
    (h : checkV6Z_2a_S3Hi c aHiW s3LoW s3W = true) :
    let pHiT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW))
    let qHiT := btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiW) pHiT)
    mkS3FromLo c.tL_num c.tR_num (unpackTree MASK32 32 10 s3LoW) pHiT qHiT = s3W := by
  unfold checkV6Z_2a_S3Hi at h
  repeat rw [withNat_eq] at h
  dsimp only [] at h
  have hunp := unpackRevList_spec 32 MASK32 s3LoW 708 0 []
  simp only [Nat.mul_zero, Nat.shiftRight_zero, List.append_nil] at hunp
  have hunp' : unpackRevList 32 MASK32 708 s3LoW [] = (listOfFn (getPacked32 s3LoW) 708 0).reverse := hunp
  have hfwd := buildS3HiFwd_spec c.tL_num aHiW 708 0 0 0 0 0 [] rfl
  simp only [Nat.mul_zero, Nat.shiftRight_zero, List.append_nil] at hfwd
  rw [hunp', hfwd] at h
  have hbwd := evalS3HiBwdZ_spec c.tL_num c.tR_num aHiW s3LoW 708 (Nat.le_refl _) 0 0 0 [] rfl
  simp only [List.append_nil] at hbwd
  rw [hbwd, packListDC_eq_packStrictDC 66 708 10] at h
  exact Nat.eq_of_beq_eq_true h

/-! ##### Q1c & Q2b: `checkV6Z_1c_H34Lo_ok` and `checkV6Z_2b_H34Hi_ok` -/

def h34LoUItem (aW u : ℕ) : ℕ × ℕ × ℕ :=
  match Nat.ble 228 u with
  | true => (getPacked20 aW u, (pState (getPacked20 aW) u).1, (pState (getPacked20 aW) u).2.1)
  | false => (0, 0, 0)

def h34LoP6Item (aW j : ℕ) : ℕ × ℕ :=
  match Nat.ble 228 (6 * j) with
  | true => ((pState (getPacked20 aW) (6 * j)).2.1, (pState (getPacked20 aW) (6 * j)).2.2.1)
  | false => (0, 0)

theorem pStep3_strict_eq (u au p1 p2 p3 : ℕ) :
    (p1 + (match Nat.ble 1000 u with | false => au <<< (W_POLY * u) | true => 0),
     Nat.land (p2 + mulShiftMask1000S MASK1000_POLY p1 (2 * au) u +
       (match Nat.ble 1000 (2 * u) with | false => (au * au) <<< (2 * (W_POLY * u)) | true => 0)) MASK1000_POLY,
     Nat.land (p3 + mulShiftMask1000S MASK1000_POLY p2 (3 * au) u +
       mulShiftMask1000S MASK1000_POLY p1 (3 * (au * au)) (2 * u) +
       (match Nat.ble 1000 (3 * u) with | false => (au * au * au) <<< (3 * (W_POLY * u)) | true => 0)) MASK1000_POLY) =
    (let st := pStep u au (p1, p2, p3, 0); (st.1, st.2.1, st.2.2.1)) := by
  unfold pStep
  simp only [mulShiftMask1000S_eq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · cases h : Nat.ble 1000 u
    · have := lt_of_ble_false h; simp [this]
    · have := Nat.le_of_ble_eq_true h; simp [show ¬(u < 1000) by omega]
  · cases h : Nat.ble 1000 (2 * u)
    · have := lt_of_ble_false h; simp [this]
    · have := Nat.le_of_ble_eq_true h; simp [show ¬(2 * u < 1000) by omega]
  · cases h : Nat.ble 1000 (3 * u)
    · have := lt_of_ble_false h; simp [this]
    · have := Nat.le_of_ble_eq_true h; simp [show ¬(3 * u < 1000) by omega]

theorem pStep_proj3_indep (u au p1 p2 p3 p4 : ℕ) :
    let s1 := pStep u au (p1, p2, p3, p4)
    let s2 := pStep u au (p1, p2, p3, 0)
    s1.1 = s2.1 ∧ s1.2.1 = s2.2.1 ∧ s1.2.2.1 = s2.2.2.1 := by
  exact ⟨rfl, rfl, rfl⟩

theorem buildH34LoFwd_step1 (aW k u p1 p2 p3 : ℕ)
    (revU0 : List (ℕ × ℕ × ℕ)) (p6Rev0 : List (ℕ × ℕ))
    (hp1 : p1 = (pState (getPacked20 aW) u).1)
    (hp2 : p2 = (pState (getPacked20 aW) u).2.1)
    (hp3 : p3 = (pState (getPacked20 aW) u).2.2.1) :
    buildH34LoFwd MASK1000_POLY (k + 1) u (aW >>> (20 * u)) p1 p2 p3 revU0 p6Rev0 =
    buildH34LoFwd MASK1000_POLY k (u + 1) (aW >>> (20 * (u + 1)))
      (pState (getPacked20 aW) (u + 1)).1 (pState (getPacked20 aW) (u + 1)).2.1
      (pState (getPacked20 aW) (u + 1)).2.2.1
      (h34LoUItem aW u :: revU0)
      (match Nat.beq (u % 6) 0 with
       | true =>
         (match Nat.ble 228 u with
          | true => ((pState (getPacked20 aW) u).2.1, (pState (getPacked20 aW) u).2.2.1)
          | false => (0, 0)) :: p6Rev0
       | false => p6Rev0) := by
  simp only [buildH34LoFwd, withNat_eq]
  have hsh : (aW >>> (20 * u)) >>> 20 = aW >>> (20 * (u + 1)) := by
    rw [← Nat.shiftRight_add, show 20 * u + 20 = 20 * (u + 1) by omega]
  rw [hsh]
  have hnp_eq : pState (getPacked20 aW) (u + 1) =
      pStep u (getPacked20 aW u) (p1, p2, p3, (pState (getPacked20 aW) u).2.2.2) := by
    rw [hp1, hp2, hp3]; rfl
  have h3 := pStep3_strict_eq u (Nat.land (aW >>> (20 * u)) MASK20) p1 p2 p3
  have hind := pStep_proj3_indep u (getPacked20 aW u) p1 p2 p3 (pState (getPacked20 aW) u).2.2.2
  have hnp1 : p1 + (match Nat.ble 1000 u with | false => Nat.land (aW >>> (20 * u)) MASK20 <<< (W_POLY * u) | true => 0) =
      (pState (getPacked20 aW) (u + 1)).1 := by
    rw [hnp_eq, hind.1]; exact congrArg Prod.fst h3
  have hnp2 : Nat.land (p2 + mulShiftMask1000S MASK1000_POLY p1 (2 * Nat.land (aW >>> (20 * u)) MASK20) u +
      (match Nat.ble 1000 (2 * u) with | false => (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) <<< (2 * (W_POLY * u)) | true => 0)) MASK1000_POLY =
      (pState (getPacked20 aW) (u + 1)).2.1 := by
    rw [hnp_eq, hind.2.1]; exact congrArg (fun x => x.2.1) h3
  have hnp3 : Nat.land (p3 + mulShiftMask1000S MASK1000_POLY p2 (3 * Nat.land (aW >>> (20 * u)) MASK20) u +
      mulShiftMask1000S MASK1000_POLY p1 (3 * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) (2 * u) +
      (match Nat.ble 1000 (3 * u) with | false => (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) <<< (3 * (W_POLY * u)) | true => 0)) MASK1000_POLY =
      (pState (getPacked20 aW) (u + 1)).2.2.1 := by
    rw [hnp_eq, hind.2.2]; exact congrArg (fun x => x.2.2) h3
  have huitem : (match Nat.ble 228 u with | true => (Nat.land (aW >>> (20 * u)) MASK20, p1, p2) | false => (0, 0, 0)) =
      h34LoUItem aW u := by
    unfold h34LoUItem; rw [hp1, hp2]; rfl
  have hp6 : (match Nat.beq (u % 6) 0 with
      | true => match Nat.ble 228 u with | true => (p2, p3) :: p6Rev0 | false => (0, 0) :: p6Rev0
      | false => p6Rev0) =
      (match Nat.beq (u % 6) 0 with
       | true =>
         (match Nat.ble 228 u with
          | true => ((pState (getPacked20 aW) u).2.1, (pState (getPacked20 aW) u).2.2.1)
          | false => (0, 0)) :: p6Rev0
       | false => p6Rev0) := by
    cases Nat.beq (u % 6) 0
    · rfl
    · cases Nat.ble 228 u
      · rfl
      · rw [hp2, hp3]
  exact congr (congr (congr (congr (congrArg (buildH34LoFwd MASK1000_POLY k (u + 1) (aW >>> (20 * (u + 1)))) hnp1) hnp2) hnp3) (congrArg (· :: revU0) huitem)) hp6

theorem buildH34LoFwd_spec (aW : ℕ) :
    ∀ (nJ uJ p1 p2 p3 : ℕ) (revU : List (ℕ × ℕ × ℕ)) (p6Rev : List (ℕ × ℕ)),
      p1 = (pState (getPacked20 aW) (6 * uJ)).1 →
      p2 = (pState (getPacked20 aW) (6 * uJ)).2.1 →
      p3 = (pState (getPacked20 aW) (6 * uJ)).2.2.1 →
      buildH34LoFwd MASK1000_POLY (6 * nJ) (6 * uJ) (aW >>> (20 * (6 * uJ))) p1 p2 p3 revU p6Rev =
        ((listOfFn (h34LoUItem aW) (6 * nJ) (6 * uJ)).reverse ++ revU,
         (listOfFn (h34LoP6Item aW) nJ uJ).reverse ++ p6Rev)
  | 0, _, _, _, _, revU, p6Rev, _, _, _ => by simp [buildH34LoFwd, listOfFn]
  | nJ + 1, uJ, p1, p2, p3, revU, p6Rev, hp1, hp2, hp3 => by
    rw [show 6 * (nJ + 1) = (6 * nJ + 5) + 1 by omega]
    rw [buildH34LoFwd_step1 aW (6 * nJ + 5) (6 * uJ) p1 p2 p3 revU p6Rev hp1 hp2 hp3]
    rw [buildH34LoFwd_step1 aW (6 * nJ + 4) (6 * uJ + 1) _ _ _ _ _ rfl rfl rfl]
    rw [buildH34LoFwd_step1 aW (6 * nJ + 3) (6 * uJ + 2) _ _ _ _ _ rfl rfl rfl]
    rw [buildH34LoFwd_step1 aW (6 * nJ + 2) (6 * uJ + 3) _ _ _ _ _ rfl rfl rfl]
    rw [buildH34LoFwd_step1 aW (6 * nJ + 1) (6 * uJ + 4) _ _ _ _ _ rfl rfl rfl]
    rw [buildH34LoFwd_step1 aW (6 * nJ) (6 * uJ + 5) _ _ _ _ _ rfl rfl rfl]
    simp only [show (6 * uJ) % 6 = 0 by omega,
               show (6 * uJ + 1) % 6 = 1 by omega,
               show (6 * uJ + 2) % 6 = 2 by omega,
               show (6 * uJ + 3) % 6 = 3 by omega,
               show (6 * uJ + 4) % 6 = 4 by omega,
               show (6 * uJ + 5) % 6 = 5 by omega,
               show 6 * uJ + 5 + 1 = 6 * (uJ + 1) by omega]
    rw [buildH34LoFwd_spec aW nJ (uJ + 1) _ _ _ _ _ rfl rfl rfl]
    refine Prod.ext ?_ ?_
    · have h1 := listOfFn_add (h34LoUItem aW) 6 (6 * nJ) (6 * uJ)
      rw [show 6 + 6 * nJ = 6 * nJ + 5 + 1 by omega, show 6 * uJ + 6 = 6 * (uJ + 1) by omega] at h1
      rw [h1]
      simp [listOfFn, List.reverse_cons, List.append_assoc]
    · simp [listOfFn, h34LoP6Item, List.reverse_cons, List.append_assoc]



def h34LoColBody (tL tR j p2l p3l cLo cHi q2l q3l : ℕ) : Bool :=
  h34LoColComb (packH34ColAux j cLo cHi true 0 0)
    (fun dlEff => checkH34HalfSwar (q2l * 6) (q3l * 12) false 1 dlEff
      ((3 * tL + 11520 - 16 * (144 + 12 * (j + 1))) / 8)
      (((3 * tR + 11520 - 16 * (144 + 12 * j)) - 1) / 8))
    j
    (fun loVec => checkH34HalfSwar
      ((match Nat.ble 38 j with | true => p2l * 3 | false => 0) + q2l * 6)
      ((match Nat.ble 38 j with | true => p3l * 4 | false => 0) + q3l * 12)
      false j loVec
      ((3 * tL + 11520 - 16 * (144 + 6 * j + 6 * (j + 1))) / 8)
      (((3 * tR + 11520 - 16 * (144 + 6 * (j - 1) + 6 * j)) - 1) / 8))

def h34LoColPred (c : CellCert) (aLoW j : ℕ) : Bool :=
  h34LoColBody c.tL_num c.tR_num j
    (pState (getPacked20 aLoW) (6 * j)).2.1
    (pState (getPacked20 aLoW) (6 * j)).2.2.1
    (BTree.get 7 (mkH34LoColT c) j)
    (BTree.get 7 (mkH34HiColT c) j)
    (qLoAt (getPacked20 aLoW) (6 * (j + 1))).1
    (qLoAt (getPacked20 aLoW) (6 * (j + 1))).2.1

def h34LoColCheckS (tL tR jLo jHi j p2j p3j cLo cHi q2 q3 : ℕ) : Bool :=
  match Nat.ble jLo j && Nat.ble j jHi with
  | false => true
  | true =>
    h34LoColComb (packH34ColAuxS D_H34_S6 j cLo cHi true 0 0)
      (fun dlEff => checkH34HalfSwarS GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
        (q2 * 6) (q3 * 12) false 1 dlEff
        ((3 * tL + 11520 - 16 * (144 + 12 * (j + 1))) / 8)
        (((3 * tR + 11520 - 16 * (144 + 12 * j)) - 1) / 8))
      j
      (fun loVec => checkH34HalfSwarS GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
        ((match Nat.ble 38 j with | true => p2j * 3 | false => 0) + q2 * 6)
        ((match Nat.ble 38 j with | true => p3j * 4 | false => 0) + q3 * 12)
        false j loVec
        ((3 * tL + 11520 - 16 * (144 + 6 * j + 6 * (j + 1))) / 8)
        (((3 * tR + 11520 - 16 * (144 + 6 * (j - 1) + 6 * j)) - 1) / 8))

theorem h34LoColStep_mod0 (tL tR jLo jHi bi p2j p3j cLo cHi q2 q3 : ℕ)
    (restP6 : List (ℕ × ℕ)) (restCLo restCHi : List ℕ)
    (hmod : Nat.beq ((bi + 1) % 6) 0 = true) :
    h34LoColStep D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
      tL tR jLo jHi bi ((p2j, p3j) :: restP6) (cLo :: restCLo) (cHi :: restCHi) q2 q3 =
    (h34LoColCheckS tL tR jLo jHi (bi / 6) p2j p3j cLo cHi q2 q3, restP6, restCLo, restCHi) := by
  unfold h34LoColStep h34LoColCheckS
  rw [hmod]
  rfl

attribute [local irreducible] h34LoColStep h34LoColCheckS h34LoColBody h34LoColPred

theorem checkH34LoBwdZ_step_modNe0 (tL tR jLo jHi bi q2 q3 : ℕ) (u : ℕ × ℕ × ℕ)
    (restU : List (ℕ × ℕ × ℕ)) (p6Rev : List (ℕ × ℕ)) (colsLoRev colsHiRev : List ℕ)
    (hmod : Nat.beq ((bi + 1) % 6) 0 = false) :
    checkH34LoBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
      tL tR jLo jHi (bi + 1) (u :: restU) p6Rev colsLoRev colsHiRev q2 q3 =
    (match Nat.ble (6 * jLo) bi with
     | false => true
     | true =>
       match Nat.ble 228 bi with
       | true =>
         checkH34LoBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
           tL tR jLo jHi bi restU p6Rev colsLoRev colsHiRev
           (Nat.land (q2 + mulShiftMask1000S MASK1000_POLY u.2.1 u.1 bi) MASK1000_POLY)
           (Nat.land (q3 + mulShiftMask1000S MASK1000_POLY u.2.2 u.1 bi) MASK1000_POLY)
       | false =>
         checkH34LoBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
           tL tR jLo jHi bi restU p6Rev colsLoRev colsHiRev q2 q3) := by
  rcases u with ⟨abi, p1, p2⟩
  have hstep : h34LoColStep D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
      tL tR jLo jHi bi p6Rev colsLoRev colsHiRev q2 q3 = (true, p6Rev, colsLoRev, colsHiRev) := by
    unfold h34LoColStep; rw [hmod]
  rw [checkH34LoBwdZ.eq_2]; dsimp only []; rw [hstep]; dsimp only []
  cases Nat.ble (6 * jLo) bi
  · rfl
  · cases Nat.ble 228 bi
    · rfl
    · simp only [withNat_eq]

theorem checkH34LoBwdZ_step_mod0 (tL tR jLo jHi bi cLo cHi q2 q3 : ℕ)
    (u : ℕ × ℕ × ℕ) (p6 : ℕ × ℕ)
    (restU : List (ℕ × ℕ × ℕ)) (restP6 : List (ℕ × ℕ)) (restCLo restCHi : List ℕ)
    (hmod : Nat.beq ((bi + 1) % 6) 0 = true) :
    checkH34LoBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
      tL tR jLo jHi (bi + 1) (u :: restU) (p6 :: restP6) (cLo :: restCLo) (cHi :: restCHi) q2 q3 =
    (match h34LoColCheckS tL tR jLo jHi (bi / 6) p6.1 p6.2 cLo cHi q2 q3 with
     | false => false
     | true =>
       match Nat.ble (6 * jLo) bi with
       | false => true
       | true =>
         match Nat.ble 228 bi with
         | true =>
           checkH34LoBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
             tL tR jLo jHi bi restU restP6 restCLo restCHi
             (Nat.land (q2 + mulShiftMask1000S MASK1000_POLY u.2.1 u.1 bi) MASK1000_POLY)
             (Nat.land (q3 + mulShiftMask1000S MASK1000_POLY u.2.2 u.1 bi) MASK1000_POLY)
         | false =>
           checkH34LoBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
             tL tR jLo jHi bi restU restP6 restCLo restCHi q2 q3) := by
  rcases u with ⟨abi, p1, p2⟩; rcases p6 with ⟨p2j, p3j⟩
  rw [checkH34LoBwdZ.eq_2]; dsimp only []
  rw [h34LoColStep_mod0 tL tR jLo jHi bi p2j p3j cLo cHi q2 q3 restP6 restCLo restCHi hmod]
  generalize h34LoColCheckS tL tR jLo jHi (bi / 6) p2j p3j cLo cHi q2 q3 = okCol
  cases okCol
  · rfl
  · dsimp only []
    cases Nat.ble (6 * jLo) bi
    · rfl
    · cases Nat.ble 228 bi
      · rfl
      · simp only [withNat_eq]

theorem h34LoColCheckS_scalar (tL tR jLo jHi j p2l p3l p2j p3j cLo cHi q2 q3 : ℕ)
    (hp : Nat.ble 38 j = true → p2j = p2l ∧ p3j = p3l) :
    h34LoColCheckS tL tR jLo jHi j p2j p3j cLo cHi q2 q3 =
    (match Nat.ble jLo j && Nat.ble j jHi with
     | false => true
     | true => h34LoColBody tL tR j p2l p3l cLo cHi q2 q3) := by
  unfold h34LoColCheckS
  cases Nat.ble jLo j && Nat.ble j jHi
  · rfl
  · unfold h34LoColBody
    refine h34LoColComb_congr (packH34ColAuxS_eq j cLo cHi true 0 0)
      (fun dlEff => checkH34HalfSwarS_eq _ _ _ _ _ _ _) (fun loVec => ?_)
    rw [checkH34HalfSwarS_eq]
    cases h38 : Nat.ble 38 j
    · rfl
    · rw [(hp h38).1, (hp h38).2]

theorem h34LoColCheckS_eq (c : CellCert) (aLoW jLo jHi k q2 q3 : ℕ) (hk : k < 118)
    (hq1 : q2 = (qLoAt (getPacked20 aLoW) (6 * (k + 1))).1)
    (hq2 : q3 = (qLoAt (getPacked20 aLoW) (6 * (k + 1))).2.1) :
    h34LoColCheckS c.tL_num c.tR_num jLo jHi k
      (h34LoP6Item aLoW k).1 (h34LoP6Item aLoW k).2
      (listGetDGen 0 c.h34Lo_cols k) (listGetDGen 0 c.h34Hi_cols k) q2 q3 =
    (match Nat.ble jLo k && Nat.ble k jHi with
     | false => true
     | true => h34LoColPred c aLoW k) := by
  rw [h34LoColCheckS_scalar c.tL_num c.tR_num jLo jHi k
        (pState (getPacked20 aLoW) (6 * k)).2.1
        (pState (getPacked20 aLoW) (6 * k)).2.2.1]
  · unfold h34LoColPred mkH34LoColT mkH34HiColT
    rw [btreeOfListFast_get 0 7 c.h34Lo_cols k (by omega),
        btreeOfListFast_get 0 7 c.h34Hi_cols k (by omega), hq1, hq2]
  · intro h38
    have h228 : Nat.ble 228 (6 * k) = true := Nat.ble_eq.mpr (by have := Nat.le_of_ble_eq_true h38; omega)
    unfold h34LoP6Item; rw [h228]; exact ⟨rfl, rfl⟩

theorem checkH34LoBwdZ_spec (c : CellCert) (aLoW jLo jHi : ℕ) :
    ∀ (k : ℕ) (_hk : k ≤ 118) (q2 q3 q4 : ℕ),
      (q2, q3, q4) = qLoAt (getPacked20 aLoW) (6 * k) →
      checkH34LoBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
        c.tL_num c.tR_num jLo jHi (6 * k)
        (listOfFn (h34LoUItem aLoW) (6 * k) 0).reverse
        (listOfFn (h34LoP6Item aLoW) k 0).reverse
        (listOfFn (listGetDGen 0 c.h34Lo_cols) k 0).reverse
        (listOfFn (listGetDGen 0 c.h34Hi_cols) k 0).reverse q2 q3 = true →
      ∀ j < k, jLo ≤ j → j ≤ jHi → h34LoColPred c aLoW j = true
  | 0, _, _, _, _, _, _, j, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, hk, q2, q3, q4, hq, h, j, hj, hjLo, hjHi => by
    have hq1 : q2 = (qLoAt (getPacked20 aLoW) (6 * (k + 1))).1 := congrArg Prod.fst hq
    have hq2 : q3 = (qLoAt (getPacked20 aLoW) (6 * (k + 1))).2.1 := congrArg (fun x => x.2.1) hq
    have hq_upd : ∀ (bi : ℕ), bi < 708 →
        let st := qLoAt (getPacked20 aLoW) (bi + 1)
        let u := h34LoUItem aLoW bi
        (match Nat.ble 228 bi with
         | true =>
           (Nat.land (st.1 + mulShiftMask1000S MASK1000_POLY u.2.1 u.1 bi) MASK1000_POLY,
            Nat.land (st.2.1 + mulShiftMask1000S MASK1000_POLY u.2.2 u.1 bi) MASK1000_POLY)
         | false => (st.1, st.2.1)) =
        ((qLoAt (getPacked20 aLoW) bi).1, (qLoAt (getPacked20 aLoW) bi).2.1) := by
      intro bi hbi
      have hqs := qLoAt_step (getPacked20 aLoW) bi hbi
      rw [hqs]; unfold qStep h34LoUItem
      cases h228 : Nat.ble 228 bi
      · have hlt : ¬(228 ≤ bi) := by have := lt_of_ble_false h228; omega
        simp [hlt]
      · have hge : 228 ≤ bi := Nat.le_of_ble_eq_true h228
        simp [hge, mulShiftMask1000S_eq]
    have h6 : 6 * (k + 1) = (6 * k + 5) + 1 := by omega
    rw [h6, ← listOfFn_reverse_cons (h34LoUItem aLoW) (6 * k + 5),
        ← listOfFn_reverse_cons (h34LoP6Item aLoW) k,
        ← listOfFn_reverse_cons (listGetDGen 0 c.h34Lo_cols) k,
        ← listOfFn_reverse_cons (listGetDGen 0 c.h34Hi_cols) k] at h
    have hmod0 : Nat.beq (((6 * k + 5) + 1) % 6) 0 = true := by
      rw [show (6 * k + 5 + 1) % 6 = 0 by omega]; rfl
    rw [checkH34LoBwdZ_step_mod0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmod0,
        show (6 * k + 5) / 6 = k by omega,
        h34LoColCheckS_eq c aLoW jLo jHi k q2 q3 (by omega) hq1 hq2] at h
    by_cases hjk : j = k
    · subst hjk
      have htrue : (Nat.ble jLo j && Nat.ble j jHi) = true := by
        rw [Nat.ble_eq.mpr hjLo, Nat.ble_eq.mpr hjHi]; rfl
      rw [htrue] at h
      cases hok : h34LoColPred c aLoW j
      · rw [hok] at h; exact Bool.noConfusion h
      · rfl
    · have hj_lt_k : j < k := by omega
      have hble5 : Nat.ble (6 * jLo) (6 * k + 5) = true := Nat.ble_eq.mpr (by omega)
      rw [hble5] at h
      have h5 : checkH34LoBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
          c.tL_num c.tR_num jLo jHi (6 * k + 5)
          (listOfFn (h34LoUItem aLoW) (6 * k + 5) 0).reverse
          (listOfFn (h34LoP6Item aLoW) k 0).reverse
          (listOfFn (listGetDGen 0 c.h34Lo_cols) k 0).reverse
          (listOfFn (listGetDGen 0 c.h34Hi_cols) k 0).reverse
          (qLoAt (getPacked20 aLoW) (6 * k + 5)).1 (qLoAt (getPacked20 aLoW) (6 * k + 5)).2.1 = true := by
        have hq5 := hq_upd (6 * k + 5) (by omega)
        dsimp only [] at hq5
        rw [show 6 * k + 5 + 1 = 6 * (k + 1) by omega, ← hq1, ← hq2] at hq5
        cases hin : (Nat.ble jLo k && Nat.ble k jHi) <;> rw [hin] at h
        · cases h228 : Nat.ble 228 (6 * k + 5) <;> rw [h228] at h hq5 <;>
            (rcases Prod.mk.inj hq5 with ⟨hq5_1, hq5_2⟩; rw [← hq5_1, ← hq5_2]; exact h)
        · cases hok : h34LoColPred c aLoW k <;> rw [hok] at h
          · exact Bool.noConfusion h
          · cases h228 : Nat.ble 228 (6 * k + 5) <;> rw [h228] at h hq5 <;>
              (rcases Prod.mk.inj hq5 with ⟨hq5_1, hq5_2⟩; rw [← hq5_1, ← hq5_2]; exact h)
      have hstep_mid : ∀ (m : ℕ), 1 ≤ m → m ≤ 5 →
          checkH34LoBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
            c.tL_num c.tR_num jLo jHi (6 * k + m)
            (listOfFn (h34LoUItem aLoW) (6 * k + m) 0).reverse
            (listOfFn (h34LoP6Item aLoW) k 0).reverse
            (listOfFn (listGetDGen 0 c.h34Lo_cols) k 0).reverse
            (listOfFn (listGetDGen 0 c.h34Hi_cols) k 0).reverse
            (qLoAt (getPacked20 aLoW) (6 * k + m)).1 (qLoAt (getPacked20 aLoW) (6 * k + m)).2.1 = true →
          checkH34LoBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
            c.tL_num c.tR_num jLo jHi (6 * k + (m - 1))
            (listOfFn (h34LoUItem aLoW) (6 * k + (m - 1)) 0).reverse
            (listOfFn (h34LoP6Item aLoW) k 0).reverse
            (listOfFn (listGetDGen 0 c.h34Lo_cols) k 0).reverse
            (listOfFn (listGetDGen 0 c.h34Hi_cols) k 0).reverse
            (qLoAt (getPacked20 aLoW) (6 * k + (m - 1))).1 (qLoAt (getPacked20 aLoW) (6 * k + (m - 1))).2.1 = true := by
        intro m hm1 hm5 hm_ok
        have hsucc : 6 * k + m = (6 * k + (m - 1)) + 1 := by omega
        rw [hsucc, ← listOfFn_reverse_cons (h34LoUItem aLoW) (6 * k + (m - 1))] at hm_ok
        have hmod : Nat.beq (((6 * k + (m - 1)) + 1) % 6) 0 = false := by
          have : ((6 * k + (m - 1)) + 1) % 6 = m := by omega
          rw [this]; cases m with | zero => omega | succ _ => rfl
        have hble_m : Nat.ble (6 * jLo) (6 * k + (m - 1)) = true := Nat.ble_eq.mpr (by omega)
        rw [checkH34LoBwdZ_step_modNe0 _ _ _ _ _ _ _ _ _ _ _ _ hmod, hble_m] at hm_ok
        have hqm := hq_upd (6 * k + (m - 1)) (by omega)
        cases h228 : Nat.ble 228 (6 * k + (m - 1)) <;> rw [h228] at hm_ok hqm
        · rcases Prod.mk.inj hqm with ⟨h1, h2⟩; rw [← h1, ← h2]; exact hm_ok
        · rcases Prod.mk.inj hqm with ⟨h1, h2⟩; rw [← h1, ← h2]; exact hm_ok
      have h4 := hstep_mid 5 (by omega) (by omega) h5
      have h3 := hstep_mid 4 (by omega) (by omega) h4
      have h2 := hstep_mid 3 (by omega) (by omega) h3
      have h1 := hstep_mid 2 (by omega) (by omega) h2
      have h0 := hstep_mid 1 (by omega) (by omega) h1
      simp only [Nat.sub_self, Nat.add_zero] at h0
      rcases hq0 : qLoAt (getPacked20 aLoW) (6 * k) with ⟨q2_0, q3_0, q4_0⟩
      rw [hq0] at h0
      exact checkH34LoBwdZ_spec c aLoW jLo jHi k (by omega) q2_0 q3_0 q4_0 hq0.symm h0 j hj_lt_k hjLo hjHi

theorem checkV6Z_1c_H34Lo_ok (c : CellCert) (aLoW : ℕ)
    (h1 : checkV6Z_1c_H34Lo c aLoW 0 58 = true)
    (h2 : checkV6Z_1c_H34Lo c aLoW 59 117 = true) :
    let pLoT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoW))
    let qLoT := btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoW) pLoT)
    checkH34LoSwar c.tL_num c.tR_num pLoT qLoT (mkH34LoColT c) (mkH34HiColT c) = true := by
  have extract : ∀ jLo jHi, checkV6Z_1c_H34Lo c aLoW jLo jHi = true →
      ∀ j < 118, jLo ≤ j → j ≤ jHi → h34LoColPred c aLoW j = true := by
    intro jLo jHi h
    unfold checkV6Z_1c_H34Lo at h
    repeat rw [withNat_eq] at h
    dsimp only [] at h
    have hfwd := buildH34LoFwd_spec aLoW 118 0 0 0 0 [] [] rfl rfl rfl
    simp only [Nat.mul_zero, Nat.shiftRight_zero, List.append_nil] at hfwd
    have hlo := padRev118_eq 118 c.h34Lo_cols []
    have hhi := padRev118_eq 118 c.h34Hi_cols []
    simp only [List.append_nil] at hlo hhi
    rw [hfwd, hlo, hhi] at h
    dsimp only [] at h
    exact checkH34LoBwdZ_spec c aLoW jLo jHi 118 (Nat.le_refl _) 0 0 0 rfl h
  have hall1 := extract 0 58 h1
  have hall2 := extract 59 117 h2
  dsimp only []
  unfold checkH34LoSwar allRange
  refine allRangeAux_of_forall _ 118 0 fun j _ hj => ?_
  have hpred : h34LoColPred c aLoW j = true := by
    match Nat.lt_or_ge j 59 with
    | .inl hlt => exact hall1 j (by omega) (Nat.zero_le _) (by omega)
    | .inr hge => exact hall2 j (by omega) hge (by omega)
  unfold h34LoColPred h34LoColBody h34LoColComb at hpred
  dsimp only [] at hpred ⊢
  rw [btree_get_buildPList _ (6 * j) (by omega),
      btree_get_buildQLoList _ (6 * (j + 1)) (by omega)]
  generalize packH34ColAux j (BTree.get 7 (mkH34LoColT c) j) (BTree.get 7 (mkH34HiColT c) j) true 0 0 = rP at hpred ⊢
  rcases rP with ⟨okP, loVec, hiVec, dlEff, dhEff⟩
  cases okP
  · exact hpred
  · dsimp only [] at hpred ⊢
    generalize pState (getPacked20 aLoW) (6 * j) = ps at hpred ⊢
    generalize qLoAt (getPacked20 aLoW) (6 * (j + 1)) = qs at hpred ⊢
    rcases ps with ⟨p1l, p2l, p3l, p4l⟩
    rcases qs with ⟨q2l, q3l, q4l⟩
    dsimp only [] at hpred ⊢
    generalize checkH34HalfSwar (q2l * 6) (q3l * 12) false 1 dlEff
        ((3 * c.tL_num + 11520 - 16 * (144 + 12 * (j + 1))) / 8)
        ((3 * c.tR_num + 11520 - 16 * (144 + 12 * j) - 1) / 8) = okD at hpred ⊢
    cases okD
    · exact hpred
    · dsimp only [] at hpred ⊢
      cases hbz : Nat.beq j 0
      · rw [hbz] at hpred; dsimp only [] at hpred ⊢
        cases h38 : Nat.ble 38 j <;> (rw [h38] at hpred; exact hpred)
      · rfl

def h34HiUItem (aW u : ℕ) : ℕ × ℕ × ℕ :=
  match Nat.ble 228 u with
  | true => (getPacked20 aW u, (pState (getPacked20 aW) (u + 1)).1, (pState (getPacked20 aW) (u + 1)).2.1)
  | false => (0, 0, 0)

def h34HiP6Item (aW j : ℕ) : ℕ × ℕ :=
  match Nat.ble 38 j with
  | true => ((pState (getPacked20 aW) (6 * (j + 1))).2.1, (pState (getPacked20 aW) (6 * (j + 1))).2.2.1)
  | false => (0, 0)

theorem buildH34HiFwd_step1 (aW k u p1 p2 p3 : ℕ)
    (revU0 : List (ℕ × ℕ × ℕ)) (p6Rev0 : List (ℕ × ℕ))
    (hp1 : p1 = (pState (getPacked20 aW) u).1)
    (hp2 : p2 = (pState (getPacked20 aW) u).2.1)
    (hp3 : p3 = (pState (getPacked20 aW) u).2.2.1) :
    buildH34HiFwd MASK1000_POLY (k + 1) u (aW >>> (20 * u)) p1 p2 p3 revU0 p6Rev0 =
    buildH34HiFwd MASK1000_POLY k (u + 1) (aW >>> (20 * (u + 1)))
      (pState (getPacked20 aW) (u + 1)).1 (pState (getPacked20 aW) (u + 1)).2.1
      (pState (getPacked20 aW) (u + 1)).2.2.1
      (h34HiUItem aW u :: revU0)
      (match Nat.beq ((u + 1) % 6) 0 with
       | true =>
         (match Nat.ble 38 (u / 6) with
          | true => ((pState (getPacked20 aW) (u + 1)).2.1, (pState (getPacked20 aW) (u + 1)).2.2.1)
          | false => (0, 0)) :: p6Rev0
       | false => p6Rev0) := by
  simp only [buildH34HiFwd, withNat_eq]
  have hsh : (aW >>> (20 * u)) >>> 20 = aW >>> (20 * (u + 1)) := by
    rw [← Nat.shiftRight_add, show 20 * u + 20 = 20 * (u + 1) by omega]
  rw [hsh]
  have hnp_eq : pState (getPacked20 aW) (u + 1) =
      pStep u (getPacked20 aW u) (p1, p2, p3, (pState (getPacked20 aW) u).2.2.2) := by
    rw [hp1, hp2, hp3]; rfl
  have h3 := pStep3_strict_eq u (Nat.land (aW >>> (20 * u)) MASK20) p1 p2 p3
  have hind := pStep_proj3_indep u (getPacked20 aW u) p1 p2 p3 (pState (getPacked20 aW) u).2.2.2
  have hnp1 : p1 + (match Nat.ble 1000 u with | false => Nat.land (aW >>> (20 * u)) MASK20 <<< (W_POLY * u) | true => 0) =
      (pState (getPacked20 aW) (u + 1)).1 := by
    rw [hnp_eq, hind.1]; exact congrArg Prod.fst h3
  have hnp2 : Nat.land (p2 + mulShiftMask1000S MASK1000_POLY p1 (2 * Nat.land (aW >>> (20 * u)) MASK20) u +
      (match Nat.ble 1000 (2 * u) with | false => (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) <<< (2 * (W_POLY * u)) | true => 0)) MASK1000_POLY =
      (pState (getPacked20 aW) (u + 1)).2.1 := by
    rw [hnp_eq, hind.2.1]; exact congrArg (fun x => x.2.1) h3
  have hnp3 : Nat.land (p3 + mulShiftMask1000S MASK1000_POLY p2 (3 * Nat.land (aW >>> (20 * u)) MASK20) u +
      mulShiftMask1000S MASK1000_POLY p1 (3 * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) (2 * u) +
      (match Nat.ble 1000 (3 * u) with | false => (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) <<< (3 * (W_POLY * u)) | true => 0)) MASK1000_POLY =
      (pState (getPacked20 aW) (u + 1)).2.2.1 := by
    rw [hnp_eq, hind.2.2]; exact congrArg (fun x => x.2.2) h3
  have huitem : (match Nat.ble 228 u with
      | true => (Nat.land (aW >>> (20 * u)) MASK20,
          p1 + (match Nat.ble 1000 u with | false => Nat.land (aW >>> (20 * u)) MASK20 <<< (W_POLY * u) | true => 0),
          Nat.land (p2 + mulShiftMask1000S MASK1000_POLY p1 (2 * Nat.land (aW >>> (20 * u)) MASK20) u +
            (match Nat.ble 1000 (2 * u) with | false => (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) <<< (2 * (W_POLY * u)) | true => 0)) MASK1000_POLY)
      | false => (0, 0, 0)) = h34HiUItem aW u := by
    unfold h34HiUItem
    cases Nat.ble 228 u
    · rfl
    · exact congrArg (Nat.land (aW >>> (20 * u)) MASK20, ·) (Prod.ext hnp1 hnp2)
  have hp6 : (match Nat.beq ((u + 1) % 6) 0 with
      | true => match Nat.ble 38 (u / 6) with
        | true => (Nat.land (p2 + mulShiftMask1000S MASK1000_POLY p1 (2 * Nat.land (aW >>> (20 * u)) MASK20) u +
            (match Nat.ble 1000 (2 * u) with | false => (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) <<< (2 * (W_POLY * u)) | true => 0)) MASK1000_POLY,
          Nat.land (p3 + mulShiftMask1000S MASK1000_POLY p2 (3 * Nat.land (aW >>> (20 * u)) MASK20) u +
            mulShiftMask1000S MASK1000_POLY p1 (3 * (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20)) (2 * u) +
            (match Nat.ble 1000 (3 * u) with | false => (Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20 * Nat.land (aW >>> (20 * u)) MASK20) <<< (3 * (W_POLY * u)) | true => 0)) MASK1000_POLY) :: p6Rev0
        | false => (0, 0) :: p6Rev0
      | false => p6Rev0) =
      (match Nat.beq ((u + 1) % 6) 0 with
       | true =>
         (match Nat.ble 38 (u / 6) with
          | true => ((pState (getPacked20 aW) (u + 1)).2.1, (pState (getPacked20 aW) (u + 1)).2.2.1)
          | false => (0, 0)) :: p6Rev0
       | false => p6Rev0) := by
    cases Nat.beq ((u + 1) % 6) 0
    · rfl
    · cases Nat.ble 38 (u / 6)
      · rfl
      · exact congrArg (· :: p6Rev0) (Prod.ext hnp2 hnp3)
  exact congr (congr (congr (congr (congrArg (buildH34HiFwd MASK1000_POLY k (u + 1) (aW >>> (20 * (u + 1)))) hnp1) hnp2) hnp3) (congrArg (· :: revU0) huitem)) hp6

theorem buildH34HiFwd_spec (aW : ℕ) :
    ∀ (nJ uJ p1 p2 p3 : ℕ) (revU : List (ℕ × ℕ × ℕ)) (p6Rev : List (ℕ × ℕ)),
      p1 = (pState (getPacked20 aW) (6 * uJ)).1 →
      p2 = (pState (getPacked20 aW) (6 * uJ)).2.1 →
      p3 = (pState (getPacked20 aW) (6 * uJ)).2.2.1 →
      buildH34HiFwd MASK1000_POLY (6 * nJ) (6 * uJ) (aW >>> (20 * (6 * uJ))) p1 p2 p3 revU p6Rev =
        ((listOfFn (h34HiUItem aW) (6 * nJ) (6 * uJ)).reverse ++ revU,
         (listOfFn (h34HiP6Item aW) nJ uJ).reverse ++ p6Rev)
  | 0, _, _, _, _, revU, p6Rev, _, _, _ => by simp [buildH34HiFwd, listOfFn]
  | nJ + 1, uJ, p1, p2, p3, revU, p6Rev, hp1, hp2, hp3 => by
    rw [show 6 * (nJ + 1) = (6 * nJ + 5) + 1 by omega]
    rw [buildH34HiFwd_step1 aW (6 * nJ + 5) (6 * uJ) p1 p2 p3 revU p6Rev hp1 hp2 hp3]
    rw [buildH34HiFwd_step1 aW (6 * nJ + 4) (6 * uJ + 1) _ _ _ _ _ rfl rfl rfl]
    rw [buildH34HiFwd_step1 aW (6 * nJ + 3) (6 * uJ + 2) _ _ _ _ _ rfl rfl rfl]
    rw [buildH34HiFwd_step1 aW (6 * nJ + 2) (6 * uJ + 3) _ _ _ _ _ rfl rfl rfl]
    rw [buildH34HiFwd_step1 aW (6 * nJ + 1) (6 * uJ + 4) _ _ _ _ _ rfl rfl rfl]
    rw [buildH34HiFwd_step1 aW (6 * nJ) (6 * uJ + 5) _ _ _ _ _ rfl rfl rfl]
    simp only [show (6 * uJ + 1) % 6 = 1 by omega,
               show (6 * uJ + 1 + 1) % 6 = 2 by omega,
               show (6 * uJ + 2 + 1) % 6 = 3 by omega,
               show (6 * uJ + 3 + 1) % 6 = 4 by omega,
               show (6 * uJ + 4 + 1) % 6 = 5 by omega,
               show (6 * uJ + 5) / 6 = uJ by omega,
               show 6 * uJ + 5 + 1 = 6 * (uJ + 1) by omega]
    rw [show (6 * (uJ + 1)) % 6 = 0 by omega]
    rw [buildH34HiFwd_spec aW nJ (uJ + 1) _ _ _ _ _ rfl rfl rfl]
    refine Prod.ext ?_ ?_
    · have h1 := listOfFn_add (h34HiUItem aW) 6 (6 * nJ) (6 * uJ)
      rw [show 6 + 6 * nJ = 6 * nJ + 5 + 1 by omega, show 6 * uJ + 6 = 6 * (uJ + 1) by omega] at h1
      rw [h1]
      simp [listOfFn, List.reverse_cons, List.append_assoc]
    · simp [listOfFn, h34HiP6Item, List.reverse_cons, List.append_assoc]



def h34HiColBody (tL tR j p2h p3h cLo cHi q2h q3h : ℕ) : Bool :=
  h34HiColComb (packH34ColAux j cLo cHi true 0 0)
    (fun dhEff => checkH34HalfSwar
      ((match Nat.ble 38 j with | true => p2h * 6 | false => 0) + q2h * 6)
      ((match Nat.ble 38 j with | true => p3h * 8 | false => 0) + q3h * 12)
      true 1 dhEff
      ((3 * tL + 11520 - 16 * (144 + 12 * (j + 1))) / 8)
      (((3 * tR + 11520 - 16 * (144 + 12 * j)) - 1) / 8))
    j
    (fun hiVec => checkH34HalfSwar
      ((match Nat.ble 38 j with | true => p2h * 3 | false => 0) + q2h * 6)
      ((match Nat.ble 38 j with | true => p3h * 4 | false => 0) + q3h * 12)
      true j hiVec
      ((3 * tL + 11520 - 16 * (144 + 6 * j + 6 * (j + 1))) / 8)
      (((3 * tR + 11520 - 16 * (144 + 6 * (j - 1) + 6 * j)) - 1) / 8))

def h34HiColPred (c : CellCert) (aHiW j : ℕ) : Bool :=
  h34HiColBody c.tL_num c.tR_num j
    (pState (getPacked20 aHiW) (6 * (j + 1))).2.1
    (pState (getPacked20 aHiW) (6 * (j + 1))).2.2.1
    (BTree.get 7 (mkH34LoColT c) j)
    (BTree.get 7 (mkH34HiColT c) j)
    (qHiAt (getPacked20 aHiW) (6 * j)).1
    (qHiAt (getPacked20 aHiW) (6 * j)).2.1

def h34HiColCheckS (tL tR jLo jHi j p2j1 p3j1 cLo cHi nq2 nq3 : ℕ) : Bool :=
  match Nat.ble jLo j && Nat.ble j jHi with
  | false => true
  | true =>
    h34HiColComb (packH34ColAuxS D_H34_S6 j cLo cHi true 0 0)
      (fun dhEff => checkH34HalfSwarS GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
        ((match Nat.ble 38 j with | true => p2j1 * 6 | false => 0) + nq2 * 6)
        ((match Nat.ble 38 j with | true => p3j1 * 8 | false => 0) + nq3 * 12)
        true 1 dhEff
        ((3 * tL + 11520 - 16 * (144 + 12 * (j + 1))) / 8)
        (((3 * tR + 11520 - 16 * (144 + 12 * j)) - 1) / 8))
      j
      (fun hiVec => checkH34HalfSwarS GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
        ((match Nat.ble 38 j with | true => p2j1 * 3 | false => 0) + nq2 * 6)
        ((match Nat.ble 38 j with | true => p3j1 * 4 | false => 0) + nq3 * 12)
        true j hiVec
        ((3 * tL + 11520 - 16 * (144 + 6 * j + 6 * (j + 1))) / 8)
        (((3 * tR + 11520 - 16 * (144 + 6 * (j - 1) + 6 * j)) - 1) / 8))

theorem h34HiColStep_mod0 (tL tR jLo jHi bi p2j1 p3j1 cLo cHi nq2 nq3 : ℕ)
    (restP6 : List (ℕ × ℕ)) (restCLo restCHi : List ℕ)
    (hmod : (Nat.beq (bi % 6) 0 && Nat.ble bi 702) = true) :
    h34HiColStep D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
      tL tR jLo jHi bi ((p2j1, p3j1) :: restP6) (cLo :: restCLo) (cHi :: restCHi) nq2 nq3 =
    (h34HiColCheckS tL tR jLo jHi (bi / 6) p2j1 p3j1 cLo cHi nq2 nq3, restP6, restCLo, restCHi) := by
  unfold h34HiColStep h34HiColCheckS
  rw [hmod]
  rfl

attribute [local irreducible] h34HiColStep h34HiColCheckS h34HiColBody h34HiColPred

theorem checkH34HiBwdZ_step_modNe0 (tL tR jLo jHi bi q2 q3 : ℕ) (u : ℕ × ℕ × ℕ)
    (restU : List (ℕ × ℕ × ℕ)) (p6Rev : List (ℕ × ℕ)) (colsLoRev colsHiRev : List ℕ)
    (hmod : (Nat.beq (bi % 6) 0 && Nat.ble bi 702) = false) :
    let nq2 := match Nat.ble 228 bi with
      | true => Nat.land (q2 + mulShiftMask1000S MASK1000_POLY u.2.1 u.1 bi) MASK1000_POLY | false => q2
    let nq3 := match Nat.ble 228 bi with
      | true => Nat.land (q3 + mulShiftMask1000S MASK1000_POLY u.2.2 u.1 bi) MASK1000_POLY | false => q3
    checkH34HiBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
      tL tR jLo jHi (bi + 1) (u :: restU) p6Rev colsLoRev colsHiRev q2 q3 =
    (match Nat.ble (6 * jLo + 1) bi with
     | false => true
     | true =>
       checkH34HiBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
         tL tR jLo jHi bi restU p6Rev colsLoRev colsHiRev nq2 nq3) := by
  rcases u with ⟨abi, np1, np2⟩
  have hstep : ∀ x y, h34HiColStep D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
      tL tR jLo jHi bi p6Rev colsLoRev colsHiRev x y = (true, p6Rev, colsLoRev, colsHiRev) := by
    intro x y; unfold h34HiColStep; rw [hmod]
  rw [checkH34HiBwdZ.eq_2]; dsimp only []; simp only [withNat_eq]; rw [hstep]; dsimp only []
  cases Nat.ble 228 bi <;> cases Nat.ble (6 * jLo + 1) bi <;> rfl

theorem checkH34HiBwdZ_step_mod0 (tL tR jLo jHi bi cLo cHi q2 q3 : ℕ)
    (u : ℕ × ℕ × ℕ) (p6 : ℕ × ℕ)
    (restU : List (ℕ × ℕ × ℕ)) (restP6 : List (ℕ × ℕ)) (restCLo restCHi : List ℕ)
    (hmod : (Nat.beq (bi % 6) 0 && Nat.ble bi 702) = true) :
    let nq2 := match Nat.ble 228 bi with
      | true => Nat.land (q2 + mulShiftMask1000S MASK1000_POLY u.2.1 u.1 bi) MASK1000_POLY | false => q2
    let nq3 := match Nat.ble 228 bi with
      | true => Nat.land (q3 + mulShiftMask1000S MASK1000_POLY u.2.2 u.1 bi) MASK1000_POLY | false => q3
    checkH34HiBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
      tL tR jLo jHi (bi + 1) (u :: restU) (p6 :: restP6) (cLo :: restCLo) (cHi :: restCHi) q2 q3 =
    (match h34HiColCheckS tL tR jLo jHi (bi / 6) p6.1 p6.2 cLo cHi nq2 nq3 with
     | false => false
     | true =>
       match Nat.ble (6 * jLo + 1) bi with
       | false => true
       | true =>
         checkH34HiBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
           tL tR jLo jHi bi restU restP6 restCLo restCHi nq2 nq3) := by
  rcases u with ⟨abi, np1, np2⟩; rcases p6 with ⟨p2j1, p3j1⟩
  rw [checkH34HiBwdZ.eq_2]; dsimp only []; simp only [withNat_eq]
  rw [h34HiColStep_mod0 tL tR jLo jHi bi p2j1 p3j1 cLo cHi _ _ restP6 restCLo restCHi hmod]
  cases Nat.ble 228 bi
  · dsimp only []
    generalize h34HiColCheckS tL tR jLo jHi (bi / 6) p2j1 p3j1 cLo cHi q2 q3 = okCol
    cases okCol
    · rfl
    · dsimp only []; cases Nat.ble (6 * jLo + 1) bi <;> rfl
  · dsimp only []
    generalize h34HiColCheckS tL tR jLo jHi (bi / 6) p2j1 p3j1 cLo cHi
        (Nat.land (q2 + mulShiftMask1000S MASK1000_POLY np1 abi bi) MASK1000_POLY)
        (Nat.land (q3 + mulShiftMask1000S MASK1000_POLY np2 abi bi) MASK1000_POLY) = okCol
    cases okCol
    · rfl
    · dsimp only []; cases Nat.ble (6 * jLo + 1) bi <;> rfl

theorem h34HiColCheckS_scalar (tL tR jLo jHi j p2h p3h p2j1 p3j1 cLo cHi nq2 nq3 : ℕ)
    (hp : Nat.ble 38 j = true → p2j1 = p2h ∧ p3j1 = p3h) :
    h34HiColCheckS tL tR jLo jHi j p2j1 p3j1 cLo cHi nq2 nq3 =
    (match Nat.ble jLo j && Nat.ble j jHi with
     | false => true
     | true => h34HiColBody tL tR j p2h p3h cLo cHi nq2 nq3) := by
  unfold h34HiColCheckS
  cases Nat.ble jLo j && Nat.ble j jHi
  · rfl
  · unfold h34HiColBody
    refine h34HiColComb_congr (packH34ColAuxS_eq j cLo cHi true 0 0) (fun dhEff => ?_) (fun hiVec => ?_)
    · rw [checkH34HalfSwarS_eq]
      cases h38 : Nat.ble 38 j
      · rfl
      · rw [(hp h38).1, (hp h38).2]
    · rw [checkH34HalfSwarS_eq]
      cases h38 : Nat.ble 38 j
      · rfl
      · rw [(hp h38).1, (hp h38).2]

theorem h34HiColCheckS_eq (c : CellCert) (aHiW jLo jHi k nq2 nq3 : ℕ) (hk : k < 118)
    (hq1 : nq2 = (qHiAt (getPacked20 aHiW) (6 * k)).1)
    (hq2 : nq3 = (qHiAt (getPacked20 aHiW) (6 * k)).2.1) :
    h34HiColCheckS c.tL_num c.tR_num jLo jHi k
      (h34HiP6Item aHiW k).1 (h34HiP6Item aHiW k).2
      (listGetDGen 0 c.h34Lo_cols k) (listGetDGen 0 c.h34Hi_cols k) nq2 nq3 =
    (match Nat.ble jLo k && Nat.ble k jHi with
     | false => true
     | true => h34HiColPred c aHiW k) := by
  rw [h34HiColCheckS_scalar c.tL_num c.tR_num jLo jHi k
        (pState (getPacked20 aHiW) (6 * (k + 1))).2.1
        (pState (getPacked20 aHiW) (6 * (k + 1))).2.2.1]
  · unfold h34HiColPred mkH34LoColT mkH34HiColT
    rw [btreeOfListFast_get 0 7 c.h34Lo_cols k (by omega),
        btreeOfListFast_get 0 7 c.h34Hi_cols k (by omega), hq1, hq2]
  · intro h38
    unfold h34HiP6Item; rw [h38]; exact ⟨rfl, rfl⟩

theorem checkH34HiBwdZ_spec (c : CellCert) (aHiW jLo jHi : ℕ) :
    ∀ (k : ℕ) (_hk : k ≤ 118) (q2 q3 q4 : ℕ),
      (q2, q3, q4) = qHiAt (getPacked20 aHiW) (6 * k) →
      checkH34HiBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
        c.tL_num c.tR_num jLo jHi (6 * k)
        (listOfFn (h34HiUItem aHiW) (6 * k) 0).reverse
        (listOfFn (h34HiP6Item aHiW) k 0).reverse
        (listOfFn (listGetDGen 0 c.h34Lo_cols) k 0).reverse
        (listOfFn (listGetDGen 0 c.h34Hi_cols) k 0).reverse q2 q3 = true →
      ∀ j < k, jLo ≤ j → j ≤ jHi → h34HiColPred c aHiW j = true
  | 0, _, _, _, _, _, _, j, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, hk, q2, q3, q4, hq, h, j, hj, hjLo, hjHi => by
    have hq1 : q2 = (qHiAt (getPacked20 aHiW) (6 * (k + 1))).1 := congrArg Prod.fst hq
    have hq2 : q3 = (qHiAt (getPacked20 aHiW) (6 * (k + 1))).2.1 := congrArg (fun x => x.2.1) hq
    have hq_upd : ∀ (bi : ℕ), bi < 708 →
        let st := qHiAt (getPacked20 aHiW) (bi + 1)
        let u := h34HiUItem aHiW bi
        (match Nat.ble 228 bi with
         | true =>
           (Nat.land (st.1 + mulShiftMask1000S MASK1000_POLY u.2.1 u.1 bi) MASK1000_POLY,
            Nat.land (st.2.1 + mulShiftMask1000S MASK1000_POLY u.2.2 u.1 bi) MASK1000_POLY)
         | false => (st.1, st.2.1)) =
        ((qHiAt (getPacked20 aHiW) bi).1, (qHiAt (getPacked20 aHiW) bi).2.1) := by
      intro bi hbi
      have hqs := qHiAt_step (getPacked20 aHiW) bi hbi
      rcases hp : pState (getPacked20 aHiW) (bi + 1) with ⟨p1, p2, p3, p4⟩
      rw [hp] at hqs
      dsimp only [] at hqs ⊢
      rw [hqs]; unfold qStep h34HiUItem; rw [hp]
      cases h228 : Nat.ble 228 bi
      · have hlt : ¬(228 ≤ bi) := by have := lt_of_ble_false h228; omega
        simp [hlt]
      · have hge : 228 ≤ bi := Nat.le_of_ble_eq_true h228
        simp [hge, mulShiftMask1000S_eq]
    have hstep_mid : ∀ (m : ℕ), 2 ≤ m → m ≤ 6 →
        checkH34HiBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
          c.tL_num c.tR_num jLo jHi (6 * k + m)
          (listOfFn (h34HiUItem aHiW) (6 * k + m) 0).reverse
          (listOfFn (h34HiP6Item aHiW) (k + 1) 0).reverse
          (listOfFn (listGetDGen 0 c.h34Lo_cols) (k + 1) 0).reverse
          (listOfFn (listGetDGen 0 c.h34Hi_cols) (k + 1) 0).reverse
          (qHiAt (getPacked20 aHiW) (6 * k + m)).1 (qHiAt (getPacked20 aHiW) (6 * k + m)).2.1 = true →
        checkH34HiBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
          c.tL_num c.tR_num jLo jHi (6 * k + (m - 1))
          (listOfFn (h34HiUItem aHiW) (6 * k + (m - 1)) 0).reverse
          (listOfFn (h34HiP6Item aHiW) (k + 1) 0).reverse
          (listOfFn (listGetDGen 0 c.h34Lo_cols) (k + 1) 0).reverse
          (listOfFn (listGetDGen 0 c.h34Hi_cols) (k + 1) 0).reverse
          (qHiAt (getPacked20 aHiW) (6 * k + (m - 1))).1 (qHiAt (getPacked20 aHiW) (6 * k + (m - 1))).2.1 = true := by
      intro m hm2 hm6 hm_ok
      have hsucc : 6 * k + m = (6 * k + (m - 1)) + 1 := by omega
      rw [hsucc, ← listOfFn_reverse_cons (h34HiUItem aHiW) (6 * k + (m - 1))] at hm_ok
      have hmod : (Nat.beq ((6 * k + (m - 1)) % 6) 0 && Nat.ble (6 * k + (m - 1)) 702) = false := by
        have h1 : Nat.beq ((6 * k + (m - 1)) % 6) 0 = false := by
          have : (6 * k + (m - 1)) % 6 = m - 1 := by omega
          rw [this]; cases hm : m - 1 with | zero => omega | succ _ => rfl
        rw [h1]; rfl
      have hble_m : Nat.ble (6 * jLo + 1) (6 * k + (m - 1)) = true := Nat.ble_eq.mpr (by omega)
      rw [checkH34HiBwdZ_step_modNe0 _ _ _ _ _ _ _ _ _ _ _ _ hmod, hble_m] at hm_ok
      have hqm := hq_upd (6 * k + (m - 1)) (by omega)
      cases h228 : Nat.ble 228 (6 * k + (m - 1)) <;> rw [h228] at hm_ok hqm
      · rcases Prod.mk.inj hqm with ⟨h1, h2⟩; rw [← h1, ← h2]; exact hm_ok
      · rcases Prod.mk.inj hqm with ⟨h1, h2⟩; rw [← h1, ← h2]; exact hm_ok
    rw [hq1, hq2, show 6 * (k + 1) = 6 * k + 6 by omega] at h
    have h5 := hstep_mid 6 (by omega) (by omega) h
    have h4 := hstep_mid 5 (by omega) (by omega) h5
    have h3 := hstep_mid 4 (by omega) (by omega) h4
    have h2 := hstep_mid 3 (by omega) (by omega) h3
    have h1 := hstep_mid 2 (by omega) (by omega) h2
    simp only [show (2 : ℕ) - 1 = 1 by rfl] at h1
    rw [← listOfFn_reverse_cons (h34HiUItem aHiW) (6 * k),
        ← listOfFn_reverse_cons (h34HiP6Item aHiW) k,
        ← listOfFn_reverse_cons (listGetDGen 0 c.h34Lo_cols) k,
        ← listOfFn_reverse_cons (listGetDGen 0 c.h34Hi_cols) k] at h1
    have hmod0 : (Nat.beq ((6 * k) % 6) 0 && Nat.ble (6 * k) 702) = true := by
      rw [show (6 * k) % 6 = 0 by omega, Nat.ble_eq.mpr (by omega)]; rfl
    rw [checkH34HiBwdZ_step_mod0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmod0,
        show (6 * k) / 6 = k by omega] at h1
    have hqk := hq_upd (6 * k) (by omega)
    dsimp only [] at hqk
    cases h228 : Nat.ble 228 (6 * k) <;>
    · rw [h228] at h1 hqk
      rcases Prod.mk.inj hqk with ⟨ha, hb⟩
      rw [ha, hb] at h1
      rw [h34HiColCheckS_eq c aHiW jLo jHi k _ _ (by omega) rfl rfl] at h1
      by_cases hjk : j = k
      · subst hjk
        have htrue : (Nat.ble jLo j && Nat.ble j jHi) = true := by
          rw [Nat.ble_eq.mpr hjLo, Nat.ble_eq.mpr hjHi]; rfl
        rw [htrue] at h1
        cases hok : h34HiColPred c aHiW j
        · rw [hok] at h1; exact Bool.noConfusion h1
        · rfl
      · have hj_lt_k : j < k := by omega
        have hble_k : Nat.ble (6 * jLo + 1) (6 * k) = true := Nat.ble_eq.mpr (by omega)
        rw [hble_k] at h1
        have h1' : checkH34HiBwdZ MASK1000_POLY D_H34_S6 GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
            c.tL_num c.tR_num jLo jHi (6 * k)
            (listOfFn (h34HiUItem aHiW) (6 * k) 0).reverse
            (listOfFn (h34HiP6Item aHiW) k 0).reverse
            (listOfFn (listGetDGen 0 c.h34Lo_cols) k 0).reverse
            (listOfFn (listGetDGen 0 c.h34Hi_cols) k 0).reverse
            (qHiAt (getPacked20 aHiW) (6 * k)).1 (qHiAt (getPacked20 aHiW) (6 * k)).2.1 = true := by
          cases hin : (Nat.ble jLo k && Nat.ble k jHi) <;> rw [hin] at h1
          · exact h1
          · cases hok : h34HiColPred c aHiW k <;> rw [hok] at h1
            · exact Bool.noConfusion h1
            · exact h1
        rcases hq0 : qHiAt (getPacked20 aHiW) (6 * k) with ⟨q2_0, q3_0, q4_0⟩
        rw [hq0] at h1'
        exact checkH34HiBwdZ_spec c aHiW jLo jHi k (by omega) q2_0 q3_0 q4_0 hq0.symm h1' j hj_lt_k hjLo hjHi

theorem checkV6Z_2b_H34Hi_ok (c : CellCert) (aHiW : ℕ)
    (h1 : checkV6Z_2b_H34Hi c aHiW 0 58 = true)
    (h2 : checkV6Z_2b_H34Hi c aHiW 59 117 = true) :
    let pHiT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW))
    let qHiT := btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiW) pHiT)
    checkH34HiSwar c.tL_num c.tR_num pHiT qHiT (mkH34LoColT c) (mkH34HiColT c) = true := by
  have extract : ∀ jLo jHi, checkV6Z_2b_H34Hi c aHiW jLo jHi = true →
      ∀ j < 118, jLo ≤ j → j ≤ jHi → h34HiColPred c aHiW j = true := by
    intro jLo jHi h
    unfold checkV6Z_2b_H34Hi at h
    repeat rw [withNat_eq] at h
    dsimp only [] at h
    have hfwd := buildH34HiFwd_spec aHiW 118 0 0 0 0 [] [] rfl rfl rfl
    simp only [Nat.mul_zero, Nat.shiftRight_zero, List.append_nil] at hfwd
    have hlo := padRev118_eq 118 c.h34Lo_cols []
    have hhi := padRev118_eq 118 c.h34Hi_cols []
    simp only [List.append_nil] at hlo hhi
    rw [hfwd, hlo, hhi] at h
    dsimp only [] at h
    exact checkH34HiBwdZ_spec c aHiW jLo jHi 118 (Nat.le_refl _) 0 0 0 rfl h
  have hall1 := extract 0 58 h1
  have hall2 := extract 59 117 h2
  dsimp only []
  unfold checkH34HiSwar allRange
  refine allRangeAux_of_forall _ 118 0 fun j _ hj => ?_
  have hpred : h34HiColPred c aHiW j = true := by
    match Nat.lt_or_ge j 59 with
    | .inl hlt => exact hall1 j (by omega) (Nat.zero_le _) (by omega)
    | .inr hge => exact hall2 j (by omega) hge (by omega)
  unfold h34HiColPred h34HiColBody h34HiColComb at hpred
  dsimp only [] at hpred ⊢
  rw [btree_get_buildPList _ (6 * (j + 1)) (by omega),
      btree_get_buildQHiList _ (6 * j) (by omega)]
  generalize packH34ColAux j (BTree.get 7 (mkH34LoColT c) j) (BTree.get 7 (mkH34HiColT c) j) true 0 0 = rP at hpred ⊢
  rcases rP with ⟨okP, loVec, hiVec, dlEff, dhEff⟩
  cases okP
  · exact hpred
  · dsimp only [] at hpred ⊢
    generalize pState (getPacked20 aHiW) (6 * (j + 1)) = ps at hpred ⊢
    generalize qHiAt (getPacked20 aHiW) (6 * j) = qs at hpred ⊢
    rcases ps with ⟨p1h, p2h, p3h, p4h⟩
    rcases qs with ⟨q2h, q3h, q4h⟩
    dsimp only [] at hpred ⊢
    cases h38 : Nat.ble 38 j <;> rw [h38] at hpred
    · dsimp only [] at hpred ⊢
      generalize checkH34HalfSwar (0 + q2h * 6) (0 + q3h * 12) true 1 dhEff
          ((3 * c.tL_num + 11520 - 16 * (144 + 12 * (j + 1))) / 8)
          ((3 * c.tR_num + 11520 - 16 * (144 + 12 * j) - 1) / 8) = okD at hpred ⊢
      cases okD
      · exact hpred
      · dsimp only [] at hpred ⊢
        cases hbz : Nat.beq j 0
        · rw [hbz] at hpred; exact hpred
        · rfl
    · dsimp only [] at hpred ⊢
      generalize checkH34HalfSwar (p2h * 6 + q2h * 6) (p3h * 8 + q3h * 12) true 1 dhEff
          ((3 * c.tL_num + 11520 - 16 * (144 + 12 * (j + 1))) / 8)
          ((3 * c.tR_num + 11520 - 16 * (144 + 12 * j) - 1) / 8) = okD at hpred ⊢
      cases okD
      · exact hpred
      · dsimp only [] at hpred ⊢
        cases hbz : Nat.beq j 0
        · rw [hbz] at hpred; exact hpred
        · rfl


end V6AProofs

end Erdos390Stage4ShellsCertDec
