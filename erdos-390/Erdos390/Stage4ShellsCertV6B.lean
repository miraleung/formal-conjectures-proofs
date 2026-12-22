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

public import Erdos390.Stage4ShellsCertV6A

set_option Elab.async false

@[expose] public section

namespace Erdos390Stage4ShellsCertDec

open Erdos390Stage4ShellsCertPure

local notation "ℕ" => Nat

section V6BProofs

attribute [local irreducible]
  W_POLY OFF_RES OFF_UR D_S3_S6 C2_MUL_S3 C3_MUL_S3
  MASK18 MASK20 MASK24 MASK30 MASK32 MASK40 MASK42 MASK44
  MASK66 MASK80 MASK86 MASK96 MASK128 MASK130 MASK170 MASK_MAT
  GUARD_ALL_708 SMEAR6_POLY MASK_POLY MASK1000_POLY MASK12_POLY
  MASK6_118 GUARD6_118 C2_MUL_H34 D_H34_S6
  G80_708 ALL708_80 LO228_80 HI480_80 SMEAR6_80 MASK6_80 G6_80
  OFF_12_VEC BLO_MIN_VEC BHI_MAX_VEC FM_BASE_VEC U20_708 G20_708 U18_118 G18_118
attribute [local irreducible] packH34ColAux packH34ColAuxS checkH34HalfSwar checkH34HalfSwarS

/-! #### Part 2: Q3a, Q3b, and Q4 Soundness Proofs -/

private theorem mask18_eq : MASK18 = (1 <<< 18) - 1 := by unfold MASK18; decide
private theorem mask24_eq : MASK24 = (1 <<< 24) - 1 := by unfold MASK24; decide
private theorem mask30_eq : MASK30 = (1 <<< 30) - 1 := by unfold MASK30; decide
private theorem mask42_eq : MASK42 = (1 <<< 42) - 1 := by unfold MASK42; decide
private theorem mask44_eq : MASK44 = (1 <<< 44) - 1 := by unfold MASK44; decide
private theorem mask80_eq : MASK80 = (1 <<< 80) - 1 := by unfold MASK80; decide
private theorem mask96_eq : MASK96 = (1 <<< 96) - 1 := by unfold MASK96; decide
private theorem maskMat_eq : MASK_MAT = (1 <<< 64) - 1 := by unfold MASK_MAT B_MAT W_MAT; decide
private theorem offRes_eq : OFF_RES = 1000000000 := by unfold OFF_RES; decide
private theorem offUr_eq : OFF_UR = 1000000000000 := by unfold OFF_UR; decide

set_option allowUnsafeReducibility true

attribute [local irreducible]
  OFF_RES OFF_UR MASK18 MASK20 MASK24 MASK30 MASK32 MASK40 MASK42 MASK44
  MASK80 MASK96 MASK_MAT U20_708 G20_708 U18_118 G18_118

private theorem getSubfield_of_getLane {v f W i off M : ℕ} (hM : off + M ≤ W)
    (h : Nat.land (v >>> (W * i)) ((1 <<< W) - 1) = f) :
    Nat.land (v >>> (W * i + off)) ((1 <<< M) - 1) = Nat.land (f >>> off) ((1 <<< M) - 1) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [← h]
  simp only [land_eq_and, Nat.testBit_and, Nat.testBit_shiftRight, one_shiftLeft_eq_pow,
             Nat.testBit_two_pow_sub_one]
  by_cases hk : k < M
  · have hkW : off + k < W := by omega
    simp [hk, hkW, Nat.add_assoc]
  · simp [hk]

private theorem pack2_lt {a b W1 W2 : ℕ} (ha : a < 2 ^ W1) (hb : b < 2 ^ W2) :
    a + (b <<< W1) < 2 ^ (W1 + W2) := by
  rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm (2 ^ W1)]
  have hb1 : b + 1 ≤ 2 ^ W2 := hb
  have h1 : (b + 1) * 2 ^ W1 ≤ 2 ^ W2 * 2 ^ W1 := Nat.mul_le_mul_right _ hb1
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem pack2_low {a b W : ℕ} (ha : a < 2 ^ W) :
    Nat.land (a + (b <<< W)) ((1 <<< W) - 1) = a := by
  rw [Nat.shiftLeft_eq, land_eq_and, one_shiftLeft_eq_pow, Nat.and_two_pow_sub_one_eq_mod,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

private theorem pack2_high {a b W : ℕ} (ha : a < 2 ^ W) :
    (a + (b <<< W)) >>> W = b := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos W),
      Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem shl_add_shl (a b W1 W2 : ℕ) :
    (a <<< W1) + (b <<< (W1 + W2)) = (a + (b <<< W2)) <<< W1 := by
  simp only [Nat.shiftLeft_eq, Nat.pow_add, Nat.add_mul, Nat.mul_assoc]
  rw [Nat.mul_comm (2 ^ W1) (2 ^ W2)]

private theorem boolBit_lt (b : Bool) (n : ℕ) (hn : 1 ≤ n) :
    (match b with | true => 1 | false => 0) < 2 ^ n := by
  have h2 : 1 < 2 ^ n := Nat.one_lt_pow (by omega) (by omega)
  cases b <;> dsimp only [] <;> omega

private theorem pack3_decomp (a b c W : ℕ) :
    a + (b <<< W) + (c <<< (2 * W)) = a + ((b + (c <<< W)) <<< W) := by
  rw [Nat.add_assoc, show 2 * W = W + W by omega, shl_add_shl]

private theorem pack3_lt {a b c W T : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W)
    (hc : c < 2 ^ (T - 2 * W)) (hT : 2 * W ≤ T) :
    a + (b <<< W) + (c <<< (2 * W)) < 2 ^ T := by
  rw [pack3_decomp]
  have h1 : b + (c <<< W) < 2 ^ (W + (T - 2 * W)) := pack2_lt hb hc
  have h2 := pack2_lt ha h1
  rw [show W + (W + (T - 2 * W)) = T by omega] at h2
  exact h2

private theorem pack3_fields {a b c W : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    let v := a + (b <<< W) + (c <<< (2 * W))
    Nat.land v ((1 <<< W) - 1) = a ∧
    Nat.land (v >>> W) ((1 <<< W) - 1) = b ∧
    v >>> (2 * W) = c := by
  dsimp only []
  rw [pack3_decomp]
  refine ⟨pack2_low ha, ?_, ?_⟩
  · rw [pack2_high ha]; exact pack2_low hb
  · rw [show 2 * W = W + W by omega, ← shr_add_eq, pack2_high ha, pack2_high hb]

private theorem pack5_decomp (a b c d e W : ℕ) :
    a + (b <<< W) + (c <<< (2 * W)) + (d <<< (3 * W)) + (e <<< (4 * W)) =
    a + ((b + ((c + ((d + (e <<< W)) <<< W)) <<< W)) <<< W) := by
  have h4 : (d <<< (3 * W)) + (e <<< (4 * W)) = (d + (e <<< W)) <<< (3 * W) := by
    rw [show 4 * W = 3 * W + W by omega, shl_add_shl]
  have h3 : (c <<< (2 * W)) + ((d + (e <<< W)) <<< (3 * W)) =
      (c + ((d + (e <<< W)) <<< W)) <<< (2 * W) := by
    rw [show 3 * W = 2 * W + W by omega, shl_add_shl]
  have h2 : (b <<< W) + ((c + ((d + (e <<< W)) <<< W)) <<< (2 * W)) =
      (b + ((c + ((d + (e <<< W)) <<< W)) <<< W)) <<< W := by
    rw [show 2 * W = W + W by omega, shl_add_shl]
  simp only [Nat.add_assoc]
  rw [h4, h3, h2]

private theorem pack5_lt {a b c d e W T : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W)
    (hc : c < 2 ^ W) (hd : d < 2 ^ W) (he : e < 2 ^ (T - 4 * W)) (hT : 4 * W ≤ T) :
    a + (b <<< W) + (c <<< (2 * W)) + (d <<< (3 * W)) + (e <<< (4 * W)) < 2 ^ T := by
  rw [pack5_decomp]
  have h1 : d + (e <<< W) < 2 ^ (W + (T - 4 * W)) := pack2_lt hd he
  have h2 : c + ((d + (e <<< W)) <<< W) < 2 ^ (W + (W + (T - 4 * W))) := pack2_lt hc h1
  have h3 : b + ((c + ((d + (e <<< W)) <<< W)) <<< W) < 2 ^ (W + (W + (W + (T - 4 * W)))) :=
    pack2_lt hb h2
  have h4 := pack2_lt ha h3
  rw [show W + (W + (W + (W + (T - 4 * W)))) = T by omega] at h4
  exact h4

private theorem pack5_fields {a b c d e W : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W)
    (hc : c < 2 ^ W) (hd : d < 2 ^ W) :
    let v := a + (b <<< W) + (c <<< (2 * W)) + (d <<< (3 * W)) + (e <<< (4 * W))
    Nat.land v ((1 <<< W) - 1) = a ∧
    Nat.land (v >>> W) ((1 <<< W) - 1) = b ∧
    Nat.land (v >>> (2 * W)) ((1 <<< W) - 1) = c ∧
    Nat.land (v >>> (3 * W)) ((1 <<< W) - 1) = d ∧
    v >>> (4 * W) = e := by
  dsimp only []
  rw [pack5_decomp]
  have hp1 : (a + ((b + ((c + ((d + (e <<< W)) <<< W)) <<< W)) <<< W)) >>> W =
      b + ((c + ((d + (e <<< W)) <<< W)) <<< W) := pack2_high ha
  have hp2 : (a + ((b + ((c + ((d + (e <<< W)) <<< W)) <<< W)) <<< W)) >>> (2 * W) =
      c + ((d + (e <<< W)) <<< W) := by
    rw [show 2 * W = W + W by omega, ← shr_add_eq, hp1, pack2_high hb]
  have hp3 : (a + ((b + ((c + ((d + (e <<< W)) <<< W)) <<< W)) <<< W)) >>> (3 * W) =
      d + (e <<< W) := by
    rw [show 3 * W = 2 * W + W by omega, ← shr_add_eq, hp2, pack2_high hc]
  have hp4 : (a + ((b + ((c + ((d + (e <<< W)) <<< W)) <<< W)) <<< W)) >>> (4 * W) = e := by
    rw [show 4 * W = 3 * W + W by omega, ← shr_add_eq, hp3, pack2_high hd]
  refine ⟨pack2_low ha, ?_, ?_, ?_, hp4⟩
  · rw [hp1]; exact pack2_low hb
  · rw [hp2]; exact pack2_low hc
  · rw [hp3]; exact pack2_low hd

private theorem divCeilN_le {a d B : ℕ} (hd : 0 < d) (h : a ≤ B * d) :
    divCeilN a d ≤ B := by
  unfold divCeilN
  have h1 : a + d - 1 < (B + 1) * d := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (a + d - 1) / d < B + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
  omega

private theorem divCeilN_anti_right {a d1 d2 : ℕ} (hd1 : 0 < d1) (h : d1 ≤ d2) :
    divCeilN a d2 ≤ divCeilN a d1 := by
  unfold divCeilN
  cases a with
  | zero =>
    have h1 : (0 + d2 - 1) / d2 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h1]; exact Nat.zero_le _
  | succ a' =>
    have h1 : (a' + 1 + d2 - 1) / d2 = a' / d2 + 1 := by
      rw [show a' + 1 + d2 - 1 = a' + d2 by omega, Nat.add_div_right _ (by omega)]
    have h2 : (a' + 1 + d1 - 1) / d1 = a' / d1 + 1 := by
      rw [show a' + 1 + d1 - 1 = a' + d1 by omega, Nat.add_div_right _ hd1]
    rw [h1, h2]
    exact Nat.add_le_add_right (Nat.div_le_div_left h hd1) 1

private theorem errFQHiN_le (q : ℕ) (hq : q < 708) : errFQHiN q ≤ 1000000 := by
  unfold errFQHiN
  cases h : Nat.ble (q + 1) 348
  · dsimp only []
    have hge : 348 ≤ q := by have := lt_of_ble_false h; omega
    have hden : 2100 ≤ 5 * (72 + q) := by omega
    have hle : divCeilN 126000000 (5 * (72 + q)) ≤ 60000 :=
      divCeilN_le (by omega) (Nat.le_trans (by decide : 126000000 ≤ 60000 * 2100) (Nat.mul_le_mul_left 60000 hden))
    omega
  · dsimp only []
    have hlt : q + 1 ≤ 348 := Nat.le_of_ble_eq_true h
    have h1 : 330 * (72 + q) * 1000000 ≤ 500000 * (5 * (72 + q) * (1128 - q)) := by
      have ha : 781 ≤ 1128 - q := by omega
      have hb : 5 * (72 + q) * 781 ≤ 5 * (72 + q) * (1128 - q) := Nat.mul_le_mul_left _ ha
      have hc : 500000 * (5 * (72 + q) * 781) ≤ 500000 * (5 * (72 + q) * (1128 - q)) :=
        Nat.mul_le_mul_left _ hb
      have hl : 330 * (72 + q) * 1000000 ≤ 500000 * (5 * (72 + q) * 781) := by
        rw [Nat.mul_right_comm 330 (72 + q) 1000000,
            Nat.mul_right_comm 5 (72 + q) 781,
            ← Nat.mul_assoc 500000 (5 * 781) (72 + q)]
        exact Nat.mul_le_mul_right (72 + q) (by decide)
      exact Nat.le_trans hl hc
    have h2 : 36 * (1128 - q) * 1000000 ≤ 100000 * (5 * (72 + q) * (1128 - q)) := by
      have ha : 72 ≤ 72 + q := by omega
      have hb : 5 * 72 ≤ 5 * (72 + q) := Nat.mul_le_mul_left _ ha
      have hc : 5 * 72 * (1128 - q) ≤ 5 * (72 + q) * (1128 - q) := Nat.mul_le_mul_right _ hb
      have hd : 100000 * (5 * 72 * (1128 - q)) ≤ 100000 * (5 * (72 + q) * (1128 - q)) :=
        Nat.mul_le_mul_left _ hc
      have hl : 36 * (1128 - q) * 1000000 ≤ 100000 * (5 * 72 * (1128 - q)) := by
        rw [Nat.mul_right_comm 36 (1128 - q) 1000000,
            ← Nat.mul_assoc 100000 (5 * 72) (1128 - q)]
        exact Nat.mul_le_mul_right (1128 - q) (by decide)
      exact Nat.le_trans hl hd
    have hnum : (330 * (72 + q) + 36 * (1128 - q)) * 1000000 ≤
        600000 * (5 * (72 + q) * (1128 - q)) := by
      rw [Nat.add_mul, show (600000 : ℕ) = 500000 + 100000 by rfl, Nat.add_mul]
      exact Nat.add_le_add h1 h2
    have hdpos : 0 < 5 * (72 + q) * (1128 - q) := Nat.mul_pos (by omega) (by omega)
    have hle := divCeilN_le hdpos hnum
    omega

private theorem getBrRow4_eq_mkBrMRowT (c : CellCert) (rk : ℕ) (hrk : rk < 4) :
    getBrRow4 c.brM_rows rk = BTree.get 2 (mkBrMRowT c) rk := by
  rw [getBrRow4_eq c.brM_rows rk hrk, mkBrMRowT, btreeOfListFast_get 0 2 c.brM_rows rk (by omega)]

private theorem partnerRegN_in_123 (q : ℕ) :
    partnerRegN q = 1 ∨ partnerRegN q = 2 ∨ partnerRegN q = 3 := by
  unfold partnerRegN
  cases Nat.ble 348 q
  · cases Nat.ble 228 q
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

private theorem partnerRegN_getBrRow4 (c : CellCert) (q : ℕ) :
    (match partnerRegN q with
     | 1 => BTree.get 2 (mkBrMRowT c) 1
     | 2 => BTree.get 2 (mkBrMRowT c) 2
     | _ => BTree.get 2 (mkBrMRowT c) 3) =
    BTree.get 2 (mkBrMRowT c) (partnerRegN q) := by
  rcases partnerRegN_in_123 q with h | h | h <;> rw [h] <;> rfl

private theorem getPacked20_maskBr (v q : ℕ) (hq : q < 708) :
    getPacked20 (Nat.land v ((1 <<< (20 * 708)) - 1)) q = getPacked20 v q := by
  unfold getPacked20
  apply Nat.eq_of_testBit_eq; intro k
  simp only [mask20_eq, land_eq_and, Nat.testBit_and, Nat.testBit_shiftRight,
             one_shiftLeft_eq_pow, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < 20
  · have hlt : 20 * q + k < 20 * 708 := by omega
    simp [hk, hlt]
  · simp [hk]

private theorem checkBasic_brM_ge_1000 (c : CellCert)
    (hBasic : checkBasic c (mkBrMRowT c) (mkFRowT c) (mkRRowT c) = true)
    (r : ℕ) (hr : r < 4) (q : ℕ) (hq : q < 708) :
    1000 ≤ brMGet (mkBrMRowT c) r q := by
  unfold checkBasic at hBasic
  have h1 := (Bool.and_eq_true _ _).mp hBasic
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  have hbr := ((Bool.and_eq_true _ _).mp h2.1).2
  have hr_ok := allRangeAux_elim _ 4 0 hbr r (Nat.zero_le _) (by omega)
  have hr1 := (Bool.and_eq_true _ _).mp hr_ok
  have hr2 := (Bool.and_eq_true _ _).mp hr1.1
  have hg_row : Nat.land (Nat.land (BTree.get 2 (mkBrMRowT c) r) ((1 <<< (20 * 708)) - 1)) G20_708 = 0 :=
    Nat.eq_of_beq_eq_true hr2.1
  have hle_row := hr2.2
  have hrow_lt := land_lt_two_pow (BTree.get 2 (mkBrMRowT c) r) (20 * 708)
  rcases const_mul_unitMaskRec20_spec 1000 (by omega) 708 with ⟨h1000_get, h1000_lt, h1000_g⟩
  rw [← U20_708_eq] at h1000_get h1000_lt h1000_g
  rw [← G20_708_eq] at h1000_g
  have hlane := swarLe_G20_lane (1000 * U20_708)
    (Nat.land (BTree.get 2 (mkBrMRowT c) r) ((1 <<< (20 * 708)) - 1))
    h1000_lt hrow_lt h1000_g hg_row hle_row q hq
  rw [h1000_get q hq, getPacked20_maskBr _ q hq] at hlane
  exact hlane

private theorem checkABounds_aLo_ge_1000 (aLoP aHiP : ℕ)
    (haLo_lt : aLoP < 2 ^ (20 * 708))
    (hAB : checkABounds aLoP aHiP = true) (q : ℕ) (hq : q < 708) :
    1000 ≤ getPacked20 aLoP q := by
  unfold checkABounds at hAB
  dsimp only [] at hAB
  simp only [Bool.and_eq_true] at hAB
  have hg_lo : Nat.land aLoP G20_708 = 0 := Nat.eq_of_beq_eq_true hAB.1.1.1.1
  have hle_lo := hAB.1.1.2
  rcases const_mul_unitMaskRec20_spec 1000 (by omega) 708 with ⟨h1000_get, h1000_lt, h1000_g⟩
  rw [← U20_708_eq] at h1000_get h1000_lt h1000_g
  rw [← G20_708_eq] at h1000_g
  have hlane := swarLe_G20_lane (1000 * U20_708) aLoP h1000_lt haLo_lt h1000_g hg_lo hle_lo q hq
  rw [h1000_get q hq] at hlane
  exact hlane

/-! ##### Slice Q3a (`checkV6Z_3a_ok`) -/

private theorem s3BtPartnerLoop_spec (tL tR q s3l rkRow s3P : ℕ) :
    ∀ (k qp : ℕ) (ok : Bool) (al ah sl sh a2l a2h s2l s2h : ℕ),
      s3BtPartnerLoop tL tR q s3l k qp (rkRow >>> (20 * qp)) (s3P >>> (66 * qp)) ok al ah sl sh =
        (true, a2l, a2h, s2l, s2h) →
      ok = true ∧
      allRangeAux (fun qp' =>
        match isPartnerN tL tR q qp' with
        | true => Nat.ble 1 (s3l + s3LoGet s3P qp')
        | false => true) k qp = true ∧
      (a2l, a2h, s2l, s2h) =
        foldRangeAux (fun (al, ah, sl, sh) qp' =>
          match isPartnerN tL tR q qp' with
          | true =>
            (minN al (getPacked20 rkRow qp'), maxN ah (getPacked20 rkRow qp'),
             minN sl (s3LoGet s3P qp'), maxN sh (s3HiGet s3P qp'))
          | false => (al, ah, sl, sh)) k qp (al, ah, sl, sh)
  | 0, qp, ok, al, ah, sl, sh, a2l, a2h, s2l, s2h, h => by
    unfold s3BtPartnerLoop at h
    rcases Prod.mk.inj h with ⟨hok, h2⟩
    rcases Prod.mk.inj h2 with ⟨h3, h4⟩
    rcases Prod.mk.inj h4 with ⟨h5, h6⟩
    rcases Prod.mk.inj h6 with ⟨h7, h8⟩
    subst hok; subst h3; subst h5; subst h7; subst h8
    exact ⟨rfl, rfl, rfl⟩
  | k + 1, qp, ok, al, ah, sl, sh, a2l, a2h, s2l, s2h, h => by
    unfold s3BtPartnerLoop at h
    rw [shr_step rkRow 20 qp, shr_step s3P 66 qp] at h
    unfold allRangeAux foldRangeAux
    cases hp : isPartnerN tL tR q qp <;> rw [hp] at h
    · dsimp only [] at h ⊢
      exact s3BtPartnerLoop_spec tL tR q s3l rkRow s3P k (qp + 1) ok al ah sl sh a2l a2h s2l s2h h
    · dsimp only [] at h ⊢
      rw [shr_add_eq s3P (66 * qp) 32] at h
      cases hokb : (ok && Nat.ble 1 (s3l + Nat.land (s3P >>> (66 * qp)) MASK32)) <;> rw [hokb] at h
      · exact absurd (congrArg Prod.fst h) Bool.noConfusion
      · dsimp only [] at h
        have hpair := Bool.and_eq_true _ _ |>.mp hokb
        have ih := s3BtPartnerLoop_spec tL tR q s3l rkRow s3P k (qp + 1) true
          (minN al (Nat.land (rkRow >>> (20 * qp)) MASK20))
          (maxN ah (Nat.land (rkRow >>> (20 * qp)) MASK20))
          (minN sl (Nat.land (s3P >>> (66 * qp)) MASK32))
          (maxN sh (Nat.land (s3P >>> (66 * qp + 32)) MASK32))
          a2l a2h s2l s2h h
        refine ⟨hpair.1, ?_, ih.2.2⟩
        unfold s3LoGet
        rw [hpair.2]
        exact ih.2.1

private theorem resPartnerLoop_eq (tL tR q r rkRow : ℕ) :
    ∀ (k qp : ℕ) (fnd : Bool) (al ah : ℕ),
      resPartnerLoop tL tR q r k qp (rkRow >>> (20 * qp)) fnd al ah =
      foldRangeAux (fun (f, al, ah) qp' =>
        match isPartnerN tL tR q qp' && partnerInRegN r qp' with
        | true =>
          let av := getPacked20 rkRow qp'
          match f with
          | true => (true, minN al av, maxN ah av)
          | false => (true, av, av)
        | false => (f, al, ah)) k qp (fnd, al, ah)
  | 0, _, _, _, _ => rfl
  | k + 1, qp, fnd, al, ah => by
    unfold resPartnerLoop foldRangeAux
    rw [shr_step rkRow 20 qp]
    cases isPartnerN tL tR q qp && partnerInRegN r qp
    · exact resPartnerLoop_eq tL tR q r rkRow k (qp + 1) fnd al ah
    · cases fnd <;> exact resPartnerLoop_eq tL tR q r rkRow k (qp + 1) true _ _

private theorem akMinMax3_eq (tL tR q : ℕ) (brMRowT : BTree ℕ) (defLo defHi : ℕ) :
    let (ak_fnd, akl_raw, akh_raw) :=
      foldIcc 1 3 (false, 350001, 0) fun (fnd, lo, hi) r =>
        match regMaskN tL tR q r with
        | true =>
          let av := brMGet brMRowT r q
          match fnd with
          | true => (true, minN lo av, maxN hi av)
          | false => (true, av, av)
        | false => (fnd, lo, hi)
    (match ak_fnd with | true => akl_raw | false => defLo,
     match ak_fnd with | true => akh_raw | false => defHi) =
    akMinMax3 tL tR q (brMGet brMRowT 1 q) (brMGet brMRowT 2 q) (brMGet brMRowT 3 q) defLo defHi := by
  unfold akMinMax3 foldIcc
  rw [show Nat.ble 1 3 = true by rfl, show 3 + 1 - 1 = 3 by rfl]
  dsimp only [foldRangeAux]
  cases regMaskN tL tR q 1 <;> cases regMaskN tL tR q 2 <;> cases regMaskN tL tR q 3 <;> rfl

private theorem akMax3_eq (tL tR q : ℕ) (brMRowT : BTree ℕ) (defLo defHi : ℕ) :
    let (ak_fnd, akh_raw) :=
      foldIcc 1 3 (false, 0) fun (fnd, hi) r =>
        match regMaskN tL tR q r with
        | true =>
          let av := brMGet brMRowT r q
          match fnd with | true => (true, maxN hi av) | false => (true, av)
        | false => (fnd, hi)
    (match ak_fnd with | true => akh_raw | false => defHi) =
    (akMinMax3 tL tR q (brMGet brMRowT 1 q) (brMGet brMRowT 2 q) (brMGet brMRowT 3 q) defLo defHi).2 := by
  unfold akMinMax3 foldIcc
  rw [show Nat.ble 1 3 = true by rfl, show 3 + 1 - 1 = 3 by rfl]
  dsimp only [foldRangeAux]
  cases regMaskN tL tR q 1 <;> cases regMaskN tL tR q 2 <;> cases regMaskN tL tR q 3 <;> rfl

attribute [local irreducible]
  rstarLoN rstarHiN s3BtPartnerLoop resPartnerLoop akMinMax3
  boxDivPosSh boxDivNegSh signedDivFloorSh signedDivCeilSh

private theorem packBtVal_lt (tL tR : ℕ) (brMRowT : BTree ℕ) (aLoP aHiP pInfoP s3P q : ℕ) :
    packBtVal tL tR brMRowT aLoP aHiP pInfoP s3P q < 2 ^ 128 := by
  unfold packBtVal
  dsimp only []
  have h100 : 100000000 < 2 ^ 30 := by decide
  exact pack5_lt
    (Nat.lt_of_le_of_lt (minN_le_right _ _) h100)
    (Nat.lt_of_le_of_lt (minN_le_right _ _) h100)
    (Nat.lt_of_le_of_lt (minN_le_right _ _) h100)
    (Nat.lt_of_le_of_lt (minN_le_right _ _) h100)
    (boolBit_lt _ (128 - 4 * 30) (by omega)) (by omega)

private theorem packResVal_lt (tL tR : ℕ) (brMRowT : BTree ℕ) (pInfoP s3P q : ℕ) :
    packResVal tL tR brMRowT pInfoP s3P q < 2 ^ 130 := by
  unfold packResVal
  dsimp only []
  have hcap : 2 * OFF_RES < 2 ^ 32 := by rw [offRes_eq]; decide
  exact pack5_lt
    (Nat.lt_of_le_of_lt (minN_le_right _ _) hcap)
    (Nat.lt_of_le_of_lt (minN_le_right _ _) hcap)
    (Nat.lt_of_le_of_lt (minN_le_right _ _) hcap)
    (Nat.lt_of_le_of_lt (minN_le_right _ _) hcap)
    (boolBit_lt _ (130 - 4 * 32) (by omega)) (by omega)

private theorem btResStepZ_unpack2
    (bt5 : ℕ × ℕ × ℕ × ℕ × Bool)
    (res4 : ℕ × ℕ × ℕ × ℕ × Bool)
    (btVal resVal : ℕ)
    (h : (match bt5 with
      | (bdl, bdh, bol, boh, dok) =>
        have btOk := dok && Nat.ble bdl bdh && Nat.ble bdh 100000000 &&
          Nat.ble bol boh && Nat.ble boh 100000000
        match btOk with
        | false => (false, 0, 0)
        | true =>
          withNat (bdl + (bdh <<< 30) + (bol <<< 60) + (boh <<< 90) + (1 <<< 120)) fun btV =>
          match res4 with
          | (loA, hiA, alo, ahi, okR) =>
            have resOk := okR && Nat.ble loA hiA && Nat.ble hiA (2 * OFF_RES) &&
              Nat.ble alo ahi && Nat.ble ahi (2 * OFF_RES)
            match resOk with
            | false => (false, 0, 0)
            | true =>
              withNat (loA + (hiA <<< 32) + (alo <<< 64) + (ahi <<< 96) + (1 <<< 128)) fun resV =>
              (true, btV, resV)) = (true, btVal, resVal)) :
    ∃ bdl bdh bol boh dok loA hiA alo ahi okR,
      bt5 = (bdl, bdh, bol, boh, dok) ∧
      (dok && Nat.ble bdl bdh && Nat.ble bdh 100000000 &&
       Nat.ble bol boh && Nat.ble boh 100000000) = true ∧
      btVal = bdl + (bdh <<< 30) + (bol <<< 60) + (boh <<< 90) + (1 <<< 120) ∧
      res4 = (loA, hiA, alo, ahi, okR) ∧
      (okR && Nat.ble loA hiA && Nat.ble hiA (2 * OFF_RES) &&
       Nat.ble alo ahi && Nat.ble ahi (2 * OFF_RES)) = true ∧
      resVal = loA + (hiA <<< 32) + (alo <<< 64) + (ahi <<< 96) + (1 <<< 128) := by
  rcases bt5 with ⟨bdl, bdh, bol, boh, dok⟩
  dsimp only [] at h
  cases hbtok : (dok && Nat.ble bdl bdh && Nat.ble bdh 100000000 &&
      Nat.ble bol boh && Nat.ble boh 100000000) <;> rw [hbtok] at h
  · exact absurd (congrArg Prod.fst h) Bool.noConfusion
  · dsimp only [] at h
    rw [withNat_eq] at h
    rcases res4 with ⟨loA, hiA, alo, ahi, okR⟩
    dsimp only [] at h
    cases hresok : (okR && Nat.ble loA hiA && Nat.ble hiA (2 * OFF_RES) &&
        Nat.ble alo ahi && Nat.ble ahi (2 * OFF_RES)) <;> rw [hresok] at h
    · exact absurd (congrArg Prod.fst h) Bool.noConfusion
    · dsimp only [] at h
      rw [withNat_eq] at h
      rcases Prod.mk.inj h with ⟨_, h2⟩
      rcases Prod.mk.inj h2 with ⟨hbtv, hresv⟩
      exact ⟨bdl, bdh, bol, boh, dok, loA, hiA, alo, ahi, okR,
        rfl, hbtok, hbtv.symm, rfl, hresok, hresv.symm⟩

private theorem btResStepZ_spec (c : CellCert) (aLoW aHiW pInfoW s3W q btVal resVal : ℕ)
    (h : btResStepZ c.tL_num c.tR_num
      (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3) s3W q
      (aLoW >>> (20 * q)) (aHiW >>> (20 * q)) (pInfoW >>> (40 * q)) (s3W >>> (66 * q))
      (getBrRow4 c.brM_rows 0 >>> (20 * q)) (getBrRow4 c.brM_rows 1 >>> (20 * q))
      (getBrRow4 c.brM_rows 2 >>> (20 * q)) (getBrRow4 c.brM_rows 3 >>> (20 * q)) =
      (true, btVal, resVal)) :
    let pw := getPacked40 pInfoW q
    let s3l := s3LoGet s3W q
    (s3OkGet s3W q && (pInfoStrictP pw || Nat.ble 1 s3l) &&
      allIcc (pInfoQpm pw) (pInfoQpx pw) (fun qp =>
        match isPartnerN c.tL_num c.tR_num q qp with
        | true => Nat.ble 1 (s3l + s3LoGet s3W qp)
        | false => true)) = true ∧
    btVal = packBtVal c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW s3W q ∧
    Nat.beq (Nat.land (btVal >>> 120) 1) 1 = true ∧
    resVal = packResVal c.tL_num c.tR_num (mkBrMRowT c) pInfoW s3W q ∧
    Nat.beq (Nat.land (resVal >>> 128) 1) 1 = true := by
  rw [getBrRow4_eq_mkBrMRowT c 0 (by omega), getBrRow4_eq_mkBrMRowT c 1 (by omega),
      getBrRow4_eq_mkBrMRowT c 2 (by omega), getBrRow4_eq_mkBrMRowT c 3 (by omega)] at h
  unfold btResStepZ at h
  extract_lets al ah pw s3l s3h s3ok sp qpm qpx rk rkRow cnt rkSh b0 b1 b2 b3 r1_lo r1_lo_hi r1_hi r1_avg_lo r1_avg_hi big stepReg s0 s1 s2 at h
  have hrk_eq : rkRow = BTree.get 2 (mkBrMRowT c) (partnerRegN q) := by
    change (match partnerRegN q with
      | 1 => BTree.get 2 (mkBrMRowT c) 1
      | 2 => BTree.get 2 (mkBrMRowT c) 2
      | _ => BTree.get 2 (mkBrMRowT c) 3) = _
    exact partnerRegN_getBrRow4 c q
  have hs3h_eq : s3h = s3HiGet s3W q := by
    change Nat.land ((s3W >>> (66 * q)) >>> 32) MASK32 = s3HiGet s3W q
    unfold s3HiGet; rw [shr_add_eq]
  have hs3ok_eq : s3ok = s3OkGet s3W q := by
    change Nat.beq (Nat.land ((s3W >>> (66 * q)) >>> 64) 1) 1 = s3OkGet s3W q
    unfold s3OkGet; rw [shr_add_eq]
  rcases hloop : s3BtPartnerLoop c.tL_num c.tR_num q s3l cnt qpm rkSh (s3W >>> (66 * qpm))
      (s3ok && (sp || Nat.ble 1 s3l)) 350001 0 1000000000000 0 with ⟨okS3, a2l_raw, a2h_raw, s2l, s2h⟩
  rw [hloop] at h
  cases okS3
  · exact absurd (congrArg Prod.fst h) Bool.noConfusion
  dsimp only [] at h
  rcases btResStepZ_unpack2 _ _ btVal resVal h with
    ⟨bdl, bdh, bol, boh, dok, loA, hiA, alo, ahi, okR, hbt5, hbtok, hbtv, hres4, hresok, hresv⟩
  have hloop' : s3BtPartnerLoop c.tL_num c.tR_num q s3l cnt qpm
      (BTree.get 2 (mkBrMRowT c) (partnerRegN q) >>> (20 * qpm)) (s3W >>> (66 * qpm))
      (s3OkGet s3W q && (sp || Nat.ble 1 s3l)) 350001 0 1000000000000 0 =
      (true, a2l_raw, a2h_raw, s2l, s2h) := by
    have h1 := hloop
    change s3BtPartnerLoop c.tL_num c.tR_num q s3l cnt qpm (rkRow >>> (20 * qpm))
      (s3W >>> (66 * qpm)) (s3ok && (sp || Nat.ble 1 s3l)) 350001 0 1000000000000 0 = _ at h1
    rw [hrk_eq, hs3ok_eq] at h1; exact h1
  have hs3 := s3BtPartnerLoop_spec c.tL_num c.tR_num q s3l (BTree.get 2 (mkBrMRowT c) (partnerRegN q))
    s3W cnt qpm (s3OkGet s3W q && (sp || Nat.ble 1 s3l)) 350001 0 1000000000000 0
    a2l_raw a2h_raw s2l s2h hloop'
  have hs3_pos : (s3OkGet s3W q && (pInfoStrictP pw || Nat.ble 1 s3l) &&
      allIcc qpm qpx (fun qp =>
        match isPartnerN c.tL_num c.tR_num q qp with
        | true => Nat.ble 1 (s3l + s3LoGet s3W qp)
        | false => true)) = true := by
    rw [hs3.1]; simp only [Bool.true_and]
    unfold allIcc
    have h2 := hs3.2.1
    change allRangeAux _ (match Nat.ble qpm qpx with | true => qpx + 1 - qpm | false => 0) qpm = true at h2
    cases hle : Nat.ble qpm qpx
    · rfl
    · rw [hle] at h2; exact h2
  have hfold_bt : (a2l_raw, a2h_raw, s2l, s2h) =
      foldIcc qpm qpx (350001, 0, 1000000000000, 0) (fun (al, ah, sl, sh) qp =>
        match isPartnerN c.tL_num c.tR_num q qp with
        | true =>
          (minN al (getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN q)) qp),
           maxN ah (getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN q)) qp),
           minN sl (s3LoGet s3W qp), maxN sh (s3HiGet s3W qp))
        | false => (al, ah, sl, sh)) := by
    unfold foldIcc
    have h2 := hs3.2.2
    change _ = foldRangeAux _ (match Nat.ble qpm qpx with | true => qpx + 1 - qpm | false => 0) qpm _ at h2
    cases hle : Nat.ble qpm qpx
    · rw [hle] at h2; exact h2
    · rw [hle] at h2; exact h2
  have hbt_bds : bdl ≤ 100000000 ∧ bdh ≤ 100000000 ∧ bol ≤ 100000000 ∧ boh ≤ 100000000 := by
    simp only [Bool.and_eq_true, Nat.ble_eq] at hbtok
    omega
  have hbt_eq : btVal = packBtVal c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW s3W q := by
    rw [hbtv]
    unfold packBtVal
    have hak := akMinMax3_eq c.tL_num c.tR_num q (mkBrMRowT c) (getPacked20 aLoW q) (getPacked20 aHiW q)
    have hbt5_eq :
        (match pInfoHasP pw with
         | false => (1000000000000 / s3HiGet s3W q, divCeilN 1000000000000 s3l, 0, 0, Nat.ble 1 s3l)
         | true =>
           let (a2l_r, a2h_r, s2l_r, s2h_r) :=
             foldIcc qpm qpx (350001, 0, 1000000000000, 0) fun (al, ah, sl, sh) qp =>
               match isPartnerN c.tL_num c.tR_num q qp with
               | true => (minN al (getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN q)) qp),
                          maxN ah (getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN q)) qp),
                          minN sl (s3LoGet s3W qp), maxN sh (s3HiGet s3W qp))
               | false => (al, ah, sl, sh)
           let a2l := (fun (b : Bool) (n : ℕ) => match b with | true => n | false => 0) sp (a2l_r * 100)
           let a2h := a2h_r * 100
           let (akl0, akh0) := akMinMax3 c.tL_num c.tR_num q
             (brMGet (mkBrMRowT c) 1 q) (brMGet (mkBrMRowT c) 2 q) (brMGet (mkBrMRowT c) 3 q)
             (getPacked20 aLoW q) (getPacked20 aHiW q)
           let akl := akl0 * 100
           let akh := akh0 * 100
           let ul := (s2l_r * 1000000) / (s2l_r + akh)
           let uh := divCeilN (s2h_r * 1000000) (s2h_r + akl)
           let denom_lo := s3l + (a2l * ul) / 1000000
           let denom_hi := s3HiGet s3W q + divCeilN (a2h * uh) 1000000
           let bdl := 1000000000000 / denom_hi
           let bdh := divCeilN 1000000000000 denom_lo
           let bol := (((a2l * 1000000) / (s2h_r + akh)) * 1000000) / denom_hi
           let boh := divCeilN (divCeilN (a2h * 1000000) (s2l_r + akl) * 1000000) denom_lo
           (bdl, bdh, bol, boh, Nat.ble 1 denom_lo && Nat.ble 1 (s2l_r + akl))) =
        (bdl, bdh, bol, boh, dok) := by
      rw [← hbt5, ← hs3h_eq]
      rcases Bool.eq_false_or_eq_true (pInfoHasP pw) with hpp | hpp
      · simp only [hpp]
        rw [← hfold_bt]
        simp only [sp, brMGet, getPacked20, al, ah, s3l, b1, b2, b3]
        rfl
      · simp only [hpp]
    have hak' :
        (let (ak_fnd, akl_raw, akh_raw) :=
          foldIcc 1 3 (false, 350001, 0) fun (fnd, lo, hi) r =>
            match regMaskN c.tL_num c.tR_num q r with
            | true =>
              let av := brMGet (mkBrMRowT c) r q
              match fnd with | true => (true, minN lo av, maxN hi av) | false => (true, av, av)
            | false => (fnd, lo, hi)
         (match ak_fnd with | true => akl_raw | false => getPacked20 aLoW q,
          match ak_fnd with | true => akh_raw | false => getPacked20 aHiW q)) =
        akMinMax3 c.tL_num c.tR_num q (brMGet (mkBrMRowT c) 1 q) (brMGet (mkBrMRowT c) 2 q)
          (brMGet (mkBrMRowT c) 3 q) (getPacked20 aLoW q) (getPacked20 aHiW q) := hak
    have hak1 := congrArg Prod.fst hak'
    have hak2 := congrArg Prod.snd hak'
    have hpack_eq : (match pInfoHasP pw with
        | false => (1000000000000 / s3HiGet s3W q, divCeilN 1000000000000 s3l, 0, 0, Nat.ble 1 s3l)
        | true =>
          let (a2l_r, a2h_r, s2l_r, s2h_r) :=
            foldIcc qpm qpx (350001, 0, 1000000000000, 0) fun (al, ah, sl, sh) qp =>
              match isPartnerN c.tL_num c.tR_num q qp with
              | true => (minN al (getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN q)) qp),
                         maxN ah (getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN q)) qp),
                         minN sl (s3LoGet s3W qp), maxN sh (s3HiGet s3W qp))
              | false => (al, ah, sl, sh)
          let a2l := (fun (b : Bool) (n : ℕ) => match b with | true => n | false => 0) sp (a2l_r * 100)
          let a2h := a2h_r * 100
          let (ak_fnd, akl_raw, akh_raw) :=
            foldIcc 1 3 (false, 350001, 0) fun (fnd, lo, hi) r =>
              match regMaskN c.tL_num c.tR_num q r with
              | true =>
                let av := brMGet (mkBrMRowT c) r q
                match fnd with
                | true => (true, minN lo av, maxN hi av)
                | false => (true, av, av)
              | false => (fnd, lo, hi)
          let akl := (match ak_fnd with | true => akl_raw | false => getPacked20 aLoW q) * 100
          let akh := (match ak_fnd with | true => akh_raw | false => getPacked20 aHiW q) * 100
          let ul := (s2l_r * 1000000) / (s2l_r + akh)
          let uh := divCeilN (s2h_r * 1000000) (s2h_r + akl)
          let denom_lo := s3l + (a2l * ul) / 1000000
          let denom_hi := s3HiGet s3W q + divCeilN (a2h * uh) 1000000
          let bdl := 1000000000000 / denom_hi
          let bdh := divCeilN 1000000000000 denom_lo
          let bol := (((a2l * 1000000) / (s2h_r + akh)) * 1000000) / denom_hi
          let boh := divCeilN (divCeilN (a2h * 1000000) (s2l_r + akl) * 1000000) denom_lo
          (bdl, bdh, bol, boh, Nat.ble 1 denom_lo && Nat.ble 1 (s2l_r + akl))) = (bdl, bdh, bol, boh, dok) := by
      rw [← hbt5_eq]
      rcases Bool.eq_false_or_eq_true (pInfoHasP pw) with hpp | hpp
      · simp only [hpp]
        rw [show (match (foldIcc 1 3 (false, 350001, 0) fun x r =>
              match x with
              | (fnd, lo, hi) =>
                match regMaskN c.tL_num c.tR_num q r with
                | true =>
                  let av := brMGet (mkBrMRowT c) r q
                  match fnd with | true => (true, minN lo av, maxN hi av) | false => (true, av, av)
                | false => (fnd, lo, hi)).fst with
            | true => (foldIcc 1 3 (false, 350001, 0) fun x r =>
              match x with
              | (fnd, lo, hi) =>
                match regMaskN c.tL_num c.tR_num q r with
                | true =>
                  let av := brMGet (mkBrMRowT c) r q
                  match fnd with | true => (true, minN lo av, maxN hi av) | false => (true, av, av)
                | false => (fnd, lo, hi)).2.fst
            | false => getPacked20 aLoW q) =
          (akMinMax3 c.tL_num c.tR_num q (brMGet (mkBrMRowT c) 1 q) (brMGet (mkBrMRowT c) 2 q)
            (brMGet (mkBrMRowT c) 3 q) (getPacked20 aLoW q) (getPacked20 aHiW q)).fst from hak1]
        rw [show (match (foldIcc 1 3 (false, 350001, 0) fun x r =>
              match x with
              | (fnd, lo, hi) =>
                match regMaskN c.tL_num c.tR_num q r with
                | true =>
                  let av := brMGet (mkBrMRowT c) r q
                  match fnd with | true => (true, minN lo av, maxN hi av) | false => (true, av, av)
                | false => (fnd, lo, hi)).fst with
            | true => (foldIcc 1 3 (false, 350001, 0) fun x r =>
              match x with
              | (fnd, lo, hi) =>
                match regMaskN c.tL_num c.tR_num q r with
                | true =>
                  let av := brMGet (mkBrMRowT c) r q
                  match fnd with | true => (true, minN lo av, maxN hi av) | false => (true, av, av)
                | false => (fnd, lo, hi)).2.snd
            | false => getPacked20 aHiW q) =
          (akMinMax3 c.tL_num c.tR_num q (brMGet (mkBrMRowT c) 1 q) (brMGet (mkBrMRowT c) 2 q)
            (brMGet (mkBrMRowT c) 3 q) (getPacked20 aLoW q) (getPacked20 aHiW q)).snd from hak2]
      · simp only [hpp]
    have hpack_val := congrArg (fun t : ℕ × ℕ × ℕ × ℕ × Bool =>
      match t with
      | (bdl, bdh, bol, boh, dok) =>
        let ok := dok && Nat.ble bdl bdh && Nat.ble bdh 100000000 &&
          Nat.ble bol boh && Nat.ble boh 100000000
        minN bdl 100000000 + (minN bdh 100000000 <<< 30) +
          (minN bol 100000000 <<< 60) + (minN boh 100000000 <<< 90) +
          ((match ok with | true => 1 | false => 0) <<< 120)) hpack_eq
    refine Eq.trans ?_ hpack_val.symm
    dsimp only []
    rw [hbtok, minN_eq_left hbt_bds.1, minN_eq_left hbt_bds.2.1,
        minN_eq_left hbt_bds.2.2.1, minN_eq_left hbt_bds.2.2.2]
  have hbt_bit : Nat.beq (Nat.land (btVal >>> 120) 1) 1 = true := by
    rw [hbtv]
    have hf := (pack5_fields (a := bdl) (b := bdh) (c := bol) (d := boh) (e := 1) (W := 30)
      (by omega) (by omega) (by omega) (by omega)).2.2.2.2
    rw [show (4 * 30 : ℕ) = 120 by rfl] at hf
    rw [hf]; rfl
  have hres_bds : loA ≤ 2 * OFF_RES ∧ hiA ≤ 2 * OFF_RES ∧ alo ≤ 2 * OFF_RES ∧ ahi ≤ 2 * OFF_RES := by
    simp only [Bool.and_eq_true, Nat.ble_eq] at hresok
    omega
  have hres_eq : resVal = packResVal c.tL_num c.tR_num (mkBrMRowT c) pInfoW s3W q := by
    rw [hresv]
    have hrl : ∀ r, resPartnerLoop c.tL_num c.tR_num q r cnt qpm rkSh false 350001 0 =
        foldIcc qpm qpx (false, 350001, 0) (fun (f, al, ah) qp =>
          match isPartnerN c.tL_num c.tR_num q qp && partnerInRegN r qp with
          | true =>
            let av := getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN q)) qp
            match f with | true => (true, minN al av, maxN ah av) | false => (true, av, av)
          | false => (f, al, ah)) := by
      intro r
      change resPartnerLoop c.tL_num c.tR_num q r cnt qpm (rkRow >>> (20 * qpm)) false 350001 0 = _
      rw [hrk_eq, resPartnerLoop_eq]
      unfold foldIcc
      change foldRangeAux _ (match Nat.ble qpm qpx with | true => qpx + 1 - qpm | false => 0) qpm _ = _
      cases Nat.ble qpm qpx <;> rfl
    let fSpec : ℕ × ℕ × ℕ × ℕ × Bool → ℕ → ℕ × ℕ × ℕ × ℕ × Bool := fun (loA, hiA, alo, ahi, ok) r =>
      match regMaskN c.tL_num c.tR_num q r with
      | false => (loA, hiA, alo, ahi, ok)
      | true =>
        let aq := brMGet (mkBrMRowT c) r q
        match Nat.beq r 0 with
        | true =>
          let lo_v := (aq * s3l) / 10000
          let hi_v := divCeilN (aq * s3HiGet s3W q) 10000
          let ok' := ok && Nat.ble hi_v (r1_lo + OFF_RES) && Nat.ble hi_v (r1_avg_lo + OFF_RES) &&
            Nat.ble (r1_hi + OFF_RES) (lo_v + 2 * OFF_RES) &&
            Nat.ble (r1_avg_hi + OFF_RES) (lo_v + 2 * OFF_RES)
          (minN loA (r1_lo + OFF_RES - hi_v), maxN hiA (r1_hi + OFF_RES - lo_v),
           minN alo (r1_avg_lo + OFF_RES - hi_v), maxN ahi (r1_avg_hi + OFF_RES - lo_v), ok')
        | false =>
          let (fnd, a2l_raw, a2h_raw) :=
            foldIcc qpm qpx (false, 350001, 0) fun (f, al, ah) qp =>
              match isPartnerN c.tL_num c.tR_num q qp && partnerInRegN r qp with
              | true =>
                let av := getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN q)) qp
                match f with | true => (true, minN al av, maxN ah av) | false => (true, av, av)
              | false => (f, al, ah)
          match fnd with
          | false => (loA, hiA, alo, ahi, ok)
          | true =>
            let lo_v := (aq * (s3l + a2l_raw * 100)) / 10000
            let hi_v := divCeilN (aq * (s3HiGet s3W q + a2h_raw * 100)) 10000
            let ok' := ok && Nat.ble hi_v (r1_lo + OFF_RES) && Nat.ble hi_v (r1_avg_lo + OFF_RES) &&
              Nat.ble (r1_hi + OFF_RES) (lo_v + 2 * OFF_RES) &&
              Nat.ble (r1_avg_hi + OFF_RES) (lo_v + 2 * OFF_RES)
            (minN loA (r1_lo + OFF_RES - hi_v), maxN hiA (r1_hi + OFF_RES - lo_v),
             minN alo (r1_avg_lo + OFF_RES - hi_v), maxN ahi (r1_avg_hi + OFF_RES - lo_v), ok')
    have hstep_eq : ∀ acc r, stepReg acc r (brMGet (mkBrMRowT c) r q) = fSpec acc r := by
      intro ⟨loA, hiA, alo, ahi, ok⟩ r
      dsimp only [stepReg, fSpec]
      rw [← hs3h_eq, hrl r]
      cases regMaskN c.tL_num c.tR_num q r
      · rfl
      · dsimp only []
        cases Nat.beq r 0
        · dsimp only []
          cases foldIcc qpm qpx (false, 350001, 0) fun x qp =>
              match x with
              | (f, al, ah) =>
                match isPartnerN c.tL_num c.tR_num q qp && partnerInRegN r qp with
                | true =>
                  let av := getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN q)) qp
                  match f with | true => (true, minN al av, maxN ah av) | false => (true, av, av)
                | false => (f, al, ah) with
          | mk fnd rest => cases fnd <;> rfl
        · rfl
    have hb0_eq : b0 = brMGet (mkBrMRowT c) 0 q := rfl
    have hb1_eq : b1 = brMGet (mkBrMRowT c) 1 q := rfl
    have hb2_eq : b2 = brMGet (mkBrMRowT c) 2 q := rfl
    have hb3_eq : b3 = brMGet (mkBrMRowT c) 3 q := rfl
    have hfr_unroll : ∀ (init : ℕ × ℕ × ℕ × ℕ × Bool),
        foldRange 4 init fSpec = fSpec (fSpec (fSpec (fSpec init 0) 1) 2) 3 := fun init => by
      unfold foldRange foldRangeAux
      rfl
    have hfr_eq : foldRange 4 (big, 0, big, 0, true) fSpec = (loA, hiA, alo, ahi, okR) := by
      have h0 := hstep_eq (big, 0, big, 0, true) 0
      have h1 := hstep_eq (fSpec (big, 0, big, 0, true) 0) 1
      have h2 := hstep_eq (fSpec (fSpec (big, 0, big, 0, true) 0) 1) 2
      have h3 := hstep_eq (fSpec (fSpec (fSpec (big, 0, big, 0, true) 0) 1) 2) 3
      rw [hfr_unroll, ← h3, ← h2, ← h1, ← h0, ← hb0_eq, ← hb1_eq, ← hb2_eq, ← hb3_eq]
      exact hres4
    have hfr_val := congrArg (fun t : ℕ × ℕ × ℕ × ℕ × Bool =>
      match t with
      | (loA, hiA, alo, ahi, okR) =>
        let ok := okR && Nat.ble loA hiA && Nat.ble hiA (2 * OFF_RES) &&
          Nat.ble alo ahi && Nat.ble ahi (2 * OFF_RES)
        minN loA (2 * OFF_RES) + (minN hiA (2 * OFF_RES) <<< 32) +
          (minN alo (2 * OFF_RES) <<< 64) + (minN ahi (2 * OFF_RES) <<< 96) +
          ((match ok with | true => 1 | false => 0) <<< 128)) hfr_eq
    have hpack_res_def : packResVal c.tL_num c.tR_num (mkBrMRowT c) pInfoW s3W q =
        (match foldRange 4 (big, 0, big, 0, true) fSpec with
         | (loA, hiA, alo, ahi, okR) =>
           let ok := okR && Nat.ble loA hiA && Nat.ble hiA (2 * OFF_RES) &&
             Nat.ble alo ahi && Nat.ble ahi (2 * OFF_RES)
           minN loA (2 * OFF_RES) + (minN hiA (2 * OFF_RES) <<< 32) +
             (minN alo (2 * OFF_RES) <<< 64) + (minN ahi (2 * OFF_RES) <<< 96) +
             ((match ok with | true => 1 | false => 0) <<< 128)) := by
      unfold packResVal
      have hfn : (fun (acc : ℕ × ℕ × ℕ × ℕ × Bool) (r : ℕ) =>
        match acc with
        | (loA, hiA, alo, ahi, ok) =>
          match regMaskN c.tL_num c.tR_num q r with
          | false => (loA, hiA, alo, ahi, ok)
          | true =>
            let aq := brMGet (mkBrMRowT c) r q
            match Nat.beq r 0 with
            | true =>
              let lo_v := (aq * s3LoGet s3W q) / 10000
              let hi_v := divCeilN (aq * s3HiGet s3W q) 10000
              let ok' := ok && Nat.ble hi_v (r1_lo + OFF_RES) && Nat.ble hi_v (r1_avg_lo + OFF_RES) &&
                Nat.ble (r1_hi + OFF_RES) (lo_v + 2 * OFF_RES) &&
                Nat.ble (r1_avg_hi + OFF_RES) (lo_v + 2 * OFF_RES)
              (minN loA (r1_lo + OFF_RES - hi_v), maxN hiA (r1_hi + OFF_RES - lo_v),
               minN alo (r1_avg_lo + OFF_RES - hi_v), maxN ahi (r1_avg_hi + OFF_RES - lo_v), ok')
            | false =>
              let (fnd, a2l_raw, a2h_raw) :=
                foldIcc qpm qpx (false, 350001, 0) fun (f, al, ah) qp =>
                  match isPartnerN c.tL_num c.tR_num q qp && partnerInRegN r qp with
                  | true =>
                    let av := getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN q)) qp
                    match f with | true => (true, minN al av, maxN ah av) | false => (true, av, av)
                  | false => (f, al, ah)
              match fnd with
              | false => (loA, hiA, alo, ahi, ok)
              | true =>
                let lo_v := (aq * (s3LoGet s3W q + a2l_raw * 100)) / 10000
                let hi_v := divCeilN (aq * (s3HiGet s3W q + a2h_raw * 100)) 10000
                let ok' := ok && Nat.ble hi_v (r1_lo + OFF_RES) && Nat.ble hi_v (r1_avg_lo + OFF_RES) &&
                  Nat.ble (r1_hi + OFF_RES) (lo_v + 2 * OFF_RES) &&
                  Nat.ble (r1_avg_hi + OFF_RES) (lo_v + 2 * OFF_RES)
                (minN loA (r1_lo + OFF_RES - hi_v), maxN hiA (r1_hi + OFF_RES - lo_v),
                 minN alo (r1_avg_lo + OFF_RES - hi_v), maxN ahi (r1_avg_hi + OFF_RES - lo_v), ok')) = fSpec := by
        funext ⟨loA, hiA, alo, ahi, ok⟩ r
        rfl
      have hfold_eq : foldRange 4 (big, 0, big, 0, true) (fun (loA, hiA, alo, ahi, ok) r =>
        match regMaskN c.tL_num c.tR_num q r with
        | false => (loA, hiA, alo, ahi, ok)
        | true =>
          let aq := brMGet (mkBrMRowT c) r q
          match Nat.beq r 0 with
          | true =>
            let lo_v := (aq * s3LoGet s3W q) / 10000
            let hi_v := divCeilN (aq * s3HiGet s3W q) 10000
            let ok' := ok && Nat.ble hi_v (r1_lo + OFF_RES) && Nat.ble hi_v (r1_avg_lo + OFF_RES) &&
              Nat.ble (r1_hi + OFF_RES) (lo_v + 2 * OFF_RES) &&
              Nat.ble (r1_avg_hi + OFF_RES) (lo_v + 2 * OFF_RES)
            (minN loA (r1_lo + OFF_RES - hi_v), maxN hiA (r1_hi + OFF_RES - lo_v),
             minN alo (r1_avg_lo + OFF_RES - hi_v), maxN ahi (r1_avg_hi + OFF_RES - lo_v), ok')
          | false =>
            let (fnd, a2l_raw, a2h_raw) :=
              foldIcc qpm qpx (false, 350001, 0) fun (f, al, ah) qp =>
                match isPartnerN c.tL_num c.tR_num q qp && partnerInRegN r qp with
                | true =>
                  let av := getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN q)) qp
                  match f with | true => (true, minN al av, maxN ah av) | false => (true, av, av)
                | false => (f, al, ah)
            match fnd with
            | false => (loA, hiA, alo, ahi, ok)
            | true =>
              let lo_v := (aq * (s3LoGet s3W q + a2l_raw * 100)) / 10000
              let hi_v := divCeilN (aq * (s3HiGet s3W q + a2h_raw * 100)) 10000
              let ok' := ok && Nat.ble hi_v (r1_lo + OFF_RES) && Nat.ble hi_v (r1_avg_lo + OFF_RES) &&
                Nat.ble (r1_hi + OFF_RES) (lo_v + 2 * OFF_RES) &&
                Nat.ble (r1_avg_hi + OFF_RES) (lo_v + 2 * OFF_RES)
              (minN loA (r1_lo + OFF_RES - hi_v), maxN hiA (r1_hi + OFF_RES - lo_v),
               minN alo (r1_avg_lo + OFF_RES - hi_v), maxN ahi (r1_avg_hi + OFF_RES - lo_v), ok')) =
          foldRange 4 (big, 0, big, 0, true) fSpec := congrArg (foldRange 4 (big, 0, big, 0, true)) hfn
      simp only []
      exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ × Bool =>
        match t with
        | (loA, hiA, alo, ahi, okR) =>
          let ok := okR && Nat.ble loA hiA && Nat.ble hiA (2 * OFF_RES) &&
            Nat.ble alo ahi && Nat.ble ahi (2 * OFF_RES)
          minN loA (2 * OFF_RES) + (minN hiA (2 * OFF_RES) <<< 32) +
            (minN alo (2 * OFF_RES) <<< 64) + (minN ahi (2 * OFF_RES) <<< 96) +
            ((match ok with | true => 1 | false => 0) <<< 128)) hfold_eq
    rw [hpack_res_def, hfr_val]
    dsimp only []
    rw [hresok, minN_eq_left hres_bds.1, minN_eq_left hres_bds.2.1,
        minN_eq_left hres_bds.2.2.1, minN_eq_left hres_bds.2.2.2]
  have hcap_lt : 2 * OFF_RES < 2 ^ 32 := by rw [offRes_eq]; omega
  have hres_bit : Nat.beq (Nat.land (resVal >>> 128) 1) 1 = true := by
    rw [hresv]
    have hf := (pack5_fields (a := loA) (b := hiA) (c := alo) (d := ahi) (e := 1) (W := 32)
      (by omega) (by omega) (by omega) (by omega)).2.2.2.2
    rw [show (4 * 32 : ℕ) = 128 by rfl] at hf
    rw [hf]; rfl
  exact ⟨hs3_pos, hbt_eq, hbt_bit, hres_eq, hres_bit⟩

attribute [local irreducible] btResStepZ packBtVal packResVal

private theorem buildBtResListsZ_spec (c : CellCert) (aLoW aHiW pInfoW s3W : ℕ) :
    ∀ (rem q : ℕ) (btAcc resAcc btL resL : List ℕ),
      buildBtResListsZ c.tL_num c.tR_num
        (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3) s3W rem q
        (aLoW >>> (20 * q)) (aHiW >>> (20 * q)) (pInfoW >>> (40 * q)) (s3W >>> (66 * q))
        (getBrRow4 c.brM_rows 0 >>> (20 * q)) (getBrRow4 c.brM_rows 1 >>> (20 * q))
        (getBrRow4 c.brM_rows 2 >>> (20 * q)) (getBrRow4 c.brM_rows 3 >>> (20 * q))
        btAcc resAcc = (true, btL, resL) →
      (∀ k, q ≤ k → k < q + rem →
        let pw := getPacked40 pInfoW k
        let s3l := s3LoGet s3W k
        (s3OkGet s3W k && (pInfoStrictP pw || Nat.ble 1 s3l) &&
          allIcc (pInfoQpm pw) (pInfoQpx pw) (fun qp =>
            match isPartnerN c.tL_num c.tR_num k qp with
            | true => Nat.ble 1 (s3l + s3LoGet s3W qp)
            | false => true)) = true) ∧
      btL = btAcc.reverse ++ listOfFn (packBtVal c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW s3W) rem q ∧
      resL = resAcc.reverse ++ listOfFn (packResVal c.tL_num c.tR_num (mkBrMRowT c) pInfoW s3W) rem q ∧
      (∀ k, q ≤ k → k < q + rem →
        Nat.beq (Nat.land (packBtVal c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW s3W k >>> 120) 1) 1 = true) ∧
      (∀ k, q ≤ k → k < q + rem →
        Nat.beq (Nat.land (packResVal c.tL_num c.tR_num (mkBrMRowT c) pInfoW s3W k >>> 128) 1) 1 = true)
  | 0, q, btAcc, resAcc, btL, resL, h => by
    unfold buildBtResListsZ at h
    rcases Prod.mk.inj h with ⟨_, h2⟩
    rcases Prod.mk.inj h2 with ⟨hbt, hres⟩
    subst hbt; subst hres
    refine ⟨fun k hk1 hk2 => by omega, ?_, ?_, fun k hk1 hk2 => by omega, fun k hk1 hk2 => by omega⟩
    · simp [listOfFn]
    · simp [listOfFn]
  | rem + 1, q, btAcc, resAcc, btL, resL, h => by
    unfold buildBtResListsZ at h
    rcases hst : btResStepZ c.tL_num c.tR_num
        (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3) s3W q
        (aLoW >>> (20 * q)) (aHiW >>> (20 * q)) (pInfoW >>> (40 * q)) (s3W >>> (66 * q))
        (getBrRow4 c.brM_rows 0 >>> (20 * q)) (getBrRow4 c.brM_rows 1 >>> (20 * q))
        (getBrRow4 c.brM_rows 2 >>> (20 * q)) (getBrRow4 c.brM_rows 3 >>> (20 * q)) with ⟨ok, btVal, resVal⟩
    rw [hst] at h
    cases ok
    · exact absurd (congrArg Prod.fst h) Bool.noConfusion
    · dsimp only [] at h
      rw [shr_step aLoW 20 q, shr_step aHiW 20 q, shr_step pInfoW 40 q, shr_step s3W 66 q,
          shr_step (getBrRow4 c.brM_rows 0) 20 q, shr_step (getBrRow4 c.brM_rows 1) 20 q,
          shr_step (getBrRow4 c.brM_rows 2) 20 q, shr_step (getBrRow4 c.brM_rows 3) 20 q] at h
      have hcur := btResStepZ_spec c aLoW aHiW pInfoW s3W q btVal resVal hst
      have ih := buildBtResListsZ_spec c aLoW aHiW pInfoW s3W rem (q + 1) (btVal :: btAcc) (resVal :: resAcc) btL resL h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro k hk1 hk2
        by_cases hkq : k = q
        · subst hkq; exact hcur.1
        · exact ih.1 k (by omega) (by omega)
      · rw [ih.2.1, hcur.2.1]; simp [listOfFn, List.reverse_cons, List.append_assoc]
      · rw [ih.2.2.1, hcur.2.2.2.1]; simp [listOfFn, List.reverse_cons, List.append_assoc]
      · intro k hk1 hk2
        by_cases hkq : k = q
        · subst hkq; rw [← hcur.2.1]; exact hcur.2.2.1
        · exact ih.2.2.2.1 k (by omega) (by omega)
      · intro k hk1 hk2
        by_cases hkq : k = q
        · subst hkq; rw [← hcur.2.2.2.1]; exact hcur.2.2.2.2
        · exact ih.2.2.2.2 k (by omega) (by omega)

private theorem checkV6Z_3a_ok (c : CellCert) (aLoW aHiW pInfoW s3W btW resW : ℕ)
    (h : checkV6Z_3a c aLoW aHiW pInfoW s3W btW resW = true) :
    checkS3Pos c.tL_num c.tR_num pInfoW s3W = true ∧
    btW = mkBtP c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW s3W ∧
    checkBtBounds btW = true ∧
    resW = mkResP c.tL_num c.tR_num (mkBrMRowT c) pInfoW s3W ∧
    checkResBounds resW = true := by
  unfold checkV6Z_3a at h
  dsimp only [] at h
  rcases hloop : buildBtResListsZ c.tL_num c.tR_num
      (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3) s3W 708 0
      aLoW aHiW pInfoW s3W
      (getBrRow4 c.brM_rows 0) (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3)
      [] [] with ⟨ok, btL, resL⟩
  rw [hloop] at h
  cases ok
  · exact Bool.noConfusion h
  · dsimp only [] at h
    have hloop' : buildBtResListsZ c.tL_num c.tR_num
        (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3) s3W 708 0
        (aLoW >>> (20 * 0)) (aHiW >>> (20 * 0)) (pInfoW >>> (40 * 0)) (s3W >>> (66 * 0))
        (getBrRow4 c.brM_rows 0 >>> (20 * 0)) (getBrRow4 c.brM_rows 1 >>> (20 * 0))
        (getBrRow4 c.brM_rows 2 >>> (20 * 0)) (getBrRow4 c.brM_rows 3 >>> (20 * 0))
        [] [] = (true, btL, resL) := by
      simpa only [Nat.mul_zero, Nat.shiftRight_zero] using hloop
    have hspec := buildBtResListsZ_spec c aLoW aHiW pInfoW s3W 708 0 [] [] btL resL hloop'
    simp only [List.reverse_nil, List.nil_append] at hspec
    have heqs := Bool.and_eq_true _ _ |>.mp h
    have hbt_eq : btW = mkBtP c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW s3W := by
      have hb := (Nat.eq_of_beq_eq_true heqs.1).symm
      rw [hb, hspec.2.1, packListDC_eq_packStrictDC]; rfl
    have hres_eq : resW = mkResP c.tL_num c.tR_num (mkBrMRowT c) pInfoW s3W := by
      have hr := (Nat.eq_of_beq_eq_true heqs.2).symm
      rw [hr, hspec.2.2.1, packListDC_eq_packStrictDC]; rfl
    refine ⟨?_, hbt_eq, ?_, hres_eq, ?_⟩
    · unfold checkS3Pos allRange
      exact allRangeAux_of_forall _ 708 0 fun k _ hk => hspec.1 k (Nat.zero_le _) (by omega)
    · unfold checkBtBounds allRange
      refine allRangeAux_of_forall _ 708 0 fun q _ hq => ?_
      unfold btOkGet
      rw [hbt_eq]; unfold mkBtP
      have hlane := getPacked_packStrictDC 128 708 10 (packBtVal c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW s3W)
        (fun k _ => packBtVal_lt _ _ _ _ _ _ _ k) (by omega) q (by omega)
      have hsub := getSubfield_of_getLane (off := 120) (M := 1) (by omega) hlane
      change Nat.land (packStrictDC 128 708 _ 10 0 >>> (128 * q + 120)) 1 = Nat.land (_ >>> 120) 1 at hsub
      rw [hsub]
      exact hspec.2.2.2.1 q (Nat.zero_le _) (by omega)
    · unfold checkResBounds allRange
      refine allRangeAux_of_forall _ 708 0 fun q _ hq => ?_
      unfold resOkGet
      rw [hres_eq]; unfold mkResP
      have hlane := getPacked_packStrictDC 130 708 10 (packResVal c.tL_num c.tR_num (mkBrMRowT c) pInfoW s3W)
        (fun k _ => packResVal_lt _ _ _ _ _ k) (by omega) q (by omega)
      have hsub := getSubfield_of_getLane (off := 128) (M := 1) (by omega) hlane
      change Nat.land (packStrictDC 130 708 _ 10 0 >>> (130 * q + 128)) 1 = Nat.land (_ >>> 128) 1 at hsub
      rw [hsub]
      exact hspec.2.2.2.2 q (Nat.zero_le _) (by omega)

/-! ##### Slice Q3b (`checkV6Z_3b_ok`) -/

private theorem urEaEvPartnerLoop_eq (tL tR q akh boh rkRow resP errQP : ℕ) :
    ∀ (k qp rlo rhi alo ahi e2 t2 : ℕ),
      urEaEvPartnerLoop tL tR q akh boh k qp
        (rkRow >>> (20 * qp)) (resP >>> (130 * qp)) (errQP >>> (30 * qp)) rlo rhi alo ahi e2 t2 =
      ((foldRangeAux (fun (rlo, rhi, alo, ahi) qp' =>
          match isPartnerN tL tR q qp' with
          | true =>
            (minN rlo (resLoGet resP qp'), maxN rhi (resHiGet resP qp'),
             minN alo (getPacked20 rkRow qp'), maxN ahi (getPacked20 rkRow qp'))
          | false => (rlo, rhi, alo, ahi)) k qp (rlo, rhi, alo, ahi)).1,
       (foldRangeAux (fun (rlo, rhi, alo, ahi) qp' =>
          match isPartnerN tL tR q qp' with
          | true =>
            (minN rlo (resLoGet resP qp'), maxN rhi (resHiGet resP qp'),
             minN alo (getPacked20 rkRow qp'), maxN ahi (getPacked20 rkRow qp'))
          | false => (rlo, rhi, alo, ahi)) k qp (rlo, rhi, alo, ahi)).2.1,
       (foldRangeAux (fun (rlo, rhi, alo, ahi) qp' =>
          match isPartnerN tL tR q qp' with
          | true =>
            (minN rlo (resLoGet resP qp'), maxN rhi (resHiGet resP qp'),
             minN alo (getPacked20 rkRow qp'), maxN ahi (getPacked20 rkRow qp'))
          | false => (rlo, rhi, alo, ahi)) k qp (rlo, rhi, alo, ahi)).2.2.1,
       (foldRangeAux (fun (rlo, rhi, alo, ahi) qp' =>
          match isPartnerN tL tR q qp' with
          | true =>
            (minN rlo (resLoGet resP qp'), maxN rhi (resHiGet resP qp'),
             minN alo (getPacked20 rkRow qp'), maxN ahi (getPacked20 rkRow qp'))
          | false => (rlo, rhi, alo, ahi)) k qp (rlo, rhi, alo, ahi)).2.2.2,
       foldRangeAux (fun acc qp' =>
         match isPartnerN tL tR q qp' with
         | true => maxN acc (divCeilN (akh * boh * getPacked30 errQP qp') (getPacked20 rkRow qp' * 1000000))
         | false => acc) k qp e2,
       foldRangeAux (fun acc qp' =>
         match isPartnerN tL tR q qp' with
         | true => maxN acc (divCeilN (boh * getPacked30 errQP qp') (getPacked20 rkRow qp' * 100))
         | false => acc) k qp t2)
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, qp, rlo, rhi, alo, ahi, e2, t2 => by
    unfold urEaEvPartnerLoop foldRangeAux
    rw [shr_step rkRow 20 qp, shr_step resP 130 qp, shr_step errQP 30 qp]
    cases isPartnerN tL tR q qp
    · exact urEaEvPartnerLoop_eq tL tR q akh boh rkRow resP errQP k (qp + 1) rlo rhi alo ahi e2 t2
    · dsimp only []
      rw [shr_add_eq resP (130 * qp) 32]
      exact urEaEvPartnerLoop_eq tL tR q akh boh rkRow resP errQP k (qp + 1) _ _ _ _ _ _

private theorem packUrC2Val_lt (tL tR : ℕ) (brMRowT : BTree ℕ) (aLoP aHiP pInfoP btP resP q : ℕ) :
    packUrC2Val tL tR brMRowT aLoP aHiP pInfoP btP resP q < 2 ^ 170 := by
  unfold packUrC2Val
  dsimp only []
  have hcap : 2 * OFF_UR < 2 ^ 42 := by rw [offUr_eq]; decide
  exact pack5_lt
    (Nat.lt_of_le_of_lt (minN_le_right _ _) hcap)
    (Nat.lt_of_le_of_lt (minN_le_right _ _) hcap)
    (Nat.lt_of_le_of_lt (minN_le_right _ _) hcap)
    (Nat.lt_of_le_of_lt (minN_le_right _ _) hcap)
    (boolBit_lt _ (170 - 4 * 42) (by omega)) (by omega)

attribute [local irreducible] foldRange signedDivFloorSh signedDivCeilSh

private theorem packUraVal_aux (p : ℕ × ℕ × ℕ × ℕ)
    (fl fc : ℕ → ℕ → ℕ → ℕ × Bool) :
    (let (lp, ln, hp, hn) := p
     let (ul, okL) := fl lp ln 2400000000
     let (uh, okH) := fc hp hn 2400000000
     let cap := 2 * OFF_UR
     let okF := okL && okH && Nat.ble ul cap && Nat.ble uh cap
     minN ul cap + (minN uh cap <<< 42) + ((match okF with | true => 1 | false => 0) <<< 84)) < 2 ^ 86 := by
  rcases p with ⟨lp, ln, hp, hn⟩
  rcases fl lp ln 2400000000 with ⟨ul, okL⟩
  rcases fc hp hn 2400000000 with ⟨uh, okH⟩
  have hcap : 2 * OFF_UR < 2 ^ 42 := by rw [offUr_eq]; decide
  exact pack3_lt
    (Nat.lt_of_le_of_lt (minN_le_right _ _) hcap)
    (Nat.lt_of_le_of_lt (minN_le_right _ _) hcap)
    (boolBit_lt _ (86 - 2 * 42) (by omega)) (by omega)

private theorem packUraPost_lt (p : ℕ × ℕ × ℕ × ℕ) :
    packUraPost p < 2 ^ 86 := by
  unfold packUraPost
  exact packUraVal_aux p signedDivFloorSh signedDivCeilSh

private theorem packUraVal_lt (btP resP urC2P i : ℕ) :
    packUraVal btP resP urC2P i < 2 ^ 86 := by
  unfold packUraVal
  exact packUraPost_lt _

private theorem eaFP_val_lt (x : ℕ) : minN x 100000000001 < 2 ^ 40 :=
  Nat.lt_of_le_of_lt (minN_le_right x 100000000001) (by decide)

private theorem bt_bdh_boh_le (tL tR : ℕ) (brMRowT : BTree ℕ) (aLoP aHiP pInfoP s3P q : ℕ) (hq : q < 708) :
    let btP := mkBtP tL tR brMRowT aLoP aHiP pInfoP s3P
    btBdhGet btP q ≤ 100000000 ∧ btBohGet btP q ≤ 100000000 := by
  dsimp only []
  unfold btBdhGet btBohGet mkBtP
  have hlane := getPacked_packStrictDC 128 708 10 (packBtVal tL tR brMRowT aLoP aHiP pInfoP s3P)
    (fun k _ => packBtVal_lt _ _ _ _ _ _ _ k) (by omega) q hq
  have hsub1 := getSubfield_of_getLane (off := 30) (M := 30) (by omega) hlane
  have hsub2 := getSubfield_of_getLane (off := 90) (M := 30) (by omega) hlane
  rw [mask30_eq, hsub1, hsub2]
  have h100 : 100000000 < 2 ^ 30 := by decide
  have hpack : ∀ (bdl bdh bol boh : ℕ) (ok : Bool),
      let w := minN bdl 100000000 + (minN bdh 100000000 <<< 30) +
        (minN bol 100000000 <<< 60) + (minN boh 100000000 <<< 90) +
        ((match ok with | true => 1 | false => 0) <<< 120)
      Nat.land (w >>> 30) ((1 <<< 30) - 1) ≤ 100000000 ∧
      Nat.land (w >>> 90) ((1 <<< 30) - 1) ≤ 100000000 := by
    intro bdl bdh bol boh ok
    have hf := pack5_fields (W := 30)
      (a := minN bdl 100000000) (b := minN bdh 100000000)
      (c := minN bol 100000000) (d := minN boh 100000000)
      (e := match ok with | true => 1 | false => 0)
      (Nat.lt_of_le_of_lt (minN_le_right _ _) h100)
      (Nat.lt_of_le_of_lt (minN_le_right _ _) h100)
      (Nat.lt_of_le_of_lt (minN_le_right _ _) h100)
      (Nat.lt_of_le_of_lt (minN_le_right _ _) h100)
    dsimp only [] at hf ⊢
    rw [show (2 * 30 : ℕ) = 60 by rfl, show (3 * 30 : ℕ) = 90 by rfl, show (4 * 30 : ℕ) = 120 by rfl] at hf
    rw [hf.2.1, hf.2.2.2.1]
    exact ⟨minN_le_right _ _, minN_le_right _ _⟩
  have hbt5_aux : ∀ (t : ℕ × ℕ × ℕ × ℕ × Bool),
      (let (bdl, bdh, bol, boh, dok) := t
       let ok := dok && Nat.ble bdl bdh && Nat.ble bdh 100000000 &&
         Nat.ble bol boh && Nat.ble boh 100000000
       let w := minN bdl 100000000 + (minN bdh 100000000 <<< 30) +
         (minN bol 100000000 <<< 60) + (minN boh 100000000 <<< 90) +
         ((match ok with | true => 1 | false => 0) <<< 120)
       Nat.land (w >>> 30) ((1 <<< 30) - 1) ≤ 100000000 ∧
       Nat.land (w >>> 90) ((1 <<< 30) - 1) ≤ 100000000) := by
    intro ⟨bdl, bdh, bol, boh, dok⟩
    exact hpack bdl bdh bol boh _
  unfold packBtVal
  exact hbt5_aux _

private theorem getPacked30_mkErrQP (q : ℕ) (hq : q < 708) :
    getPacked30 mkErrQP q = errFQHiN q := by
  unfold getPacked30 mkErrQP
  rw [mask30_eq]
  exact getPacked_packStrictDC 30 708 10 errFQHiN
    (fun k hk => by have := errFQHiN_le k hk; omega) (by omega) q hq

private theorem evVal_lt (c : CellCert) (aLoW aHiW pInfoW s3W : ℕ)
    (hBasic : checkBasic c (mkBrMRowT c) (mkFRowT c) (mkRRowT c) = true)
    (haLo_lt : aLoW < 2 ^ (20 * 708))
    (hAB : checkABounds aLoW aHiW = true)
    (i : ℕ) (hi : i < 118) :
    evVal c.tL_num c.tR_num (mkBrMRowT c) aLoW pInfoW
      (mkBtP c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW s3W) mkErrQP i < 2 ^ 40 := by
  let btP := mkBtP c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW s3W
  have hstep : ∀ sk < 6,
      let q := 6 * i + sk
      let bdh := btBdhGet btP q
      let boh := btBohGet btP q
      let t1 := divCeilN (bdh * getPacked30 mkErrQP q) (getPacked20 aLoW q * 100)
      t1 ≤ 1000000000 ∧
      (∀ lo hi_q, foldIcc lo hi_q 0 (fun acc qp =>
        match isPartnerN c.tL_num c.tR_num q qp with
        | true => maxN acc (divCeilN (boh * getPacked30 mkErrQP qp) (getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN q)) qp * 100))
        | false => acc) ≤ 1000000000) := by
    intro sk hsk
    have hq : 6 * i + sk < 708 := by omega
    have hbd := bt_bdh_boh_le c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW s3W (6 * i + sk) hq
    have halo := checkABounds_aLo_ge_1000 aLoW aHiW haLo_lt hAB (6 * i + sk) hq
    have herr := errFQHiN_le (6 * i + sk) hq
    refine ⟨?_, ?_⟩
    · rw [getPacked30_mkErrQP (6 * i + sk) hq]
      have hnum : btBdhGet btP (6 * i + sk) * errFQHiN (6 * i + sk) ≤ 100000000 * 1000000 :=
        Nat.mul_le_mul hbd.1 herr
      have hden : 100000 ≤ getPacked20 aLoW (6 * i + sk) * 100 := by omega
      have h1 := divCeilN_anti_right (a := btBdhGet btP (6 * i + sk) * errFQHiN (6 * i + sk)) (by omega) hden
      have h2 : divCeilN (btBdhGet btP (6 * i + sk) * errFQHiN (6 * i + sk)) 100000 ≤ 1000000000 :=
        divCeilN_le (by decide) (Nat.le_trans hnum (by decide))
      exact Nat.le_trans h1 h2
    · intro lo hi_q
      refine foldIcc_inv (fun acc => acc ≤ 1000000000) lo hi_q 0 _ (by omega) fun acc qp hacc => ?_
      cases hisp : isPartnerN c.tL_num c.tR_num (6 * i + sk) qp
      · exact hacc
      · unfold isPartnerN at hisp
        simp only [Bool.and_eq_true, Nat.ble_eq] at hisp
        have hqp : qp < 708 := by omega
        have hrk : partnerRegN (6 * i + sk) < 4 := by
          rcases partnerRegN_in_123 (6 * i + sk) with h | h | h <;> omega
        have hav := checkBasic_brM_ge_1000 c hBasic (partnerRegN (6 * i + sk)) hrk qp hqp
        have herrp := errFQHiN_le qp hqp
        rw [getPacked30_mkErrQP qp hqp]
        have hnum : btBohGet btP (6 * i + sk) * errFQHiN qp ≤ 100000000 * 1000000 :=
          Nat.mul_le_mul hbd.2 herrp
        have hden : 100000 ≤ getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN (6 * i + sk))) qp * 100 := by
          change 100000 ≤ brMGet (mkBrMRowT c) (partnerRegN (6 * i + sk)) qp * 100; omega
        have h1 := divCeilN_anti_right (a := btBohGet btP (6 * i + sk) * errFQHiN qp) (by omega) hden
        have h2 : divCeilN (btBohGet btP (6 * i + sk) * errFQHiN qp) 100000 ≤ 1000000000 :=
          divCeilN_le (by decide) (Nat.le_trans hnum (by decide))
        unfold maxN; cases Nat.ble acc _
        · exact hacc
        · exact Nat.le_trans h1 h2
  unfold evVal
  have hle : foldRange 6 0 (fun ev sk =>
      let q := 6 * i + sk
      let bdh := btBdhGet btP q
      let boh := btBohGet btP q
      let t1 := divCeilN (bdh * getPacked30 mkErrQP q) (getPacked20 aLoW q * 100)
      let pw := getPacked40 pInfoW q
      match pInfoHasP pw with
      | false => maxN ev t1
      | true =>
        let qpm := pInfoQpm pw
        let qpx := pInfoQpx pw
        let rk := partnerRegN q
        let rkRow := BTree.get 2 (mkBrMRowT c) rk
        let t2 := foldIcc qpm qpx 0 fun acc qp =>
          match isPartnerN c.tL_num c.tR_num q qp with
          | true => maxN acc (divCeilN (boh * getPacked30 mkErrQP qp) (getPacked20 rkRow qp * 100))
          | false => acc
        maxN ev (t1 + t2)) ≤ 2000000000 := by
    refine foldRange_ind_v4 6 0 _ (fun _ ev => ev ≤ 2000000000) (by omega) fun sk ev hsk hev => ?_
    have hs := hstep sk hsk
    dsimp only [] at hs ⊢
    cases pInfoHasP (getPacked40 pInfoW (6 * i + sk))
    · unfold maxN; cases Nat.ble ev _
      · exact hev
      · exact Nat.le_trans hs.1 (by decide)
    · have ht2 := hs.2 (pInfoQpm (getPacked40 pInfoW (6 * i + sk))) (pInfoQpx (getPacked40 pInfoW (6 * i + sk)))
      dsimp only [] at ht2 ⊢
      unfold maxN; cases Nat.ble ev _
      · exact hev
      · exact Nat.le_trans (Nat.add_le_add hs.1 ht2) (by decide)
  exact Nat.lt_of_le_of_lt hle (by decide)

private theorem urUraEaEvStepZ_spec (c : CellCert) (aLoW aHiW pInfoW btW resW q
    lp ln hp hn eaSum evMax lp' ln' hp' hn' eaSum' evMax' url urh : ℕ)
    (hq : q < 708)
    (h : urUraEaEvStepZ c.tL_num c.tR_num
      (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3) resW mkErrQP q
      (aLoW >>> (20 * q)) (aHiW >>> (20 * q)) (pInfoW >>> (40 * q))
      (btW >>> (128 * q)) (resW >>> (130 * q)) (mkErrQP >>> (30 * q))
      (getBrRow4 c.brM_rows 1 >>> (20 * q)) (getBrRow4 c.brM_rows 2 >>> (20 * q))
      (getBrRow4 c.brM_rows 3 >>> (20 * q)) lp ln hp hn eaSum evMax =
      (true, lp', ln', hp', hn', eaSum', evMax', url, urh)) :
    let urC2P := mkUrC2P c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW btW resW
    let eaFP := mkEaFP c.tL_num c.tR_num (mkBrMRowT c) aHiW pInfoW btW mkErrQP
    let bdl := btBdlGet btW q
    let bdh := btBdhGet btW q
    let rl := resLoGet resW q
    let rh := resHiGet resW q
    let ral := resAvgLoGet resW q
    let rah := resAvgHiGet resW q
    let c2l := c2LoGet urC2P q
    let c2h := c2HiGet urC2P q
    let bdm2 := bdl + bdh
    let bdr2 := bdh - bdl
    let rabs := maxN (absDiffN rl OFF_RES) (absDiffN rh OFF_RES)
    urC2OkGet urC2P q = true ∧
    Nat.ble (getPacked40 eaFP q) 100000000000 = true ∧
    url = urLoGet urC2P q ∧
    urh = urHiGet urC2P q ∧
    lp' = lp + bdm2 * ral + 2000000 * c2l ∧
    ln' = ln + bdm2 * OFF_RES + bdr2 * rabs + 2000000 * OFF_UR ∧
    hp' = hp + bdm2 * rah + bdr2 * rabs + 2000000 * c2h ∧
    hn' = hn + bdm2 * OFF_RES + 2000000 * OFF_UR ∧
    eaSum' = eaSum + getPacked40 eaFP q ∧
    evMax' = maxN evMax (
      let boh := btBohGet btW q
      let t1 := divCeilN (bdh * getPacked30 mkErrQP q) (getPacked20 aLoW q * 100)
      let pw := getPacked40 pInfoW q
      match pInfoHasP pw with
      | false => t1
      | true =>
        let t2 := foldIcc (pInfoQpm pw) (pInfoQpx pw) 0 fun acc qp =>
          match isPartnerN c.tL_num c.tR_num q qp with
          | true => maxN acc (divCeilN (boh * getPacked30 mkErrQP qp)
              (getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN q)) qp * 100))
          | false => acc
        t1 + t2) := by
  rw [getBrRow4_eq_mkBrMRowT c 1 (by omega), getBrRow4_eq_mkBrMRowT c 2 (by omega),
      getBrRow4_eq_mkBrMRowT c 3 (by omega)] at h
  unfold urUraEaEvStepZ at h
  dsimp only [] at h
  rw [shr_add_eq btW (128 * q) 30, shr_add_eq btW (128 * q) 60, shr_add_eq btW (128 * q) 90,
      shr_add_eq resW (130 * q) 32, shr_add_eq resW (130 * q) 64, shr_add_eq resW (130 * q) 96] at h
  have hpr := partnerRegN_getBrRow4 c q
  let pw := getPacked40 pInfoW q
  let bdl := btBdlGet btW q
  let bdh := btBdhGet btW q
  let bol := btBolGet btW q
  let boh := btBohGet btW q
  let rl := resLoGet resW q
  let rh := resHiGet resW q
  let ral := resAvgLoGet resW q
  let rah := resAvgHiGet resW q
  let rkRow := match partnerRegN q with
    | 1 => BTree.get 2 (mkBrMRowT c) 1
    | 2 => BTree.get 2 (mkBrMRowT c) 2
    | _ => BTree.get 2 (mkBrMRowT c) 3
  let qpm := pInfoQpm pw
  let qpx := pInfoQpx pw
  let cnt := match Nat.ble qpm qpx with | true => qpx + 1 - qpm | false => 0
  rcases hbox1 : boxDivPosSh bdl bdh rl rh (getPacked20 aLoW q * 100) (getPacked20 aHiW q * 100) with ⟨t1l, t1h, ok1⟩
  dsimp only [bdl, bdh, rl, rh, getPacked20, btBdlGet, btBdhGet, resLoGet, resHiGet] at hbox1
  simp only [hbox1] at h
  -- Extract r7 directly via `cases hp : pInfoHasP ...`? No: use `h_let` to match `let` / projections directly!
  let r7_val := match pInfoHasP pw with
    | false =>
      (t1l, t1h, OFF_UR, OFF_UR, ok1,
       divCeilN (bdh * getPacked30 mkErrQP q) 1000000,
       divCeilN (bdh * getPacked30 mkErrQP q) (getPacked20 aLoW q * 100))
    | true =>
      let (akl, akh) := akMinMax3 c.tL_num c.tR_num q
        (brMGet (mkBrMRowT c) 1 q) (brMGet (mkBrMRowT c) 2 q) (brMGet (mkBrMRowT c) 3 q)
        (getPacked20 aLoW q) (getPacked20 aHiW q)
      match urEaEvPartnerLoop c.tL_num c.tR_num q akh boh cnt qpm
              (rkRow >>> (20 * qpm)) (resW >>> (130 * qpm)) (mkErrQP >>> (30 * qpm))
              (2 * OFF_RES + 1) 0 350001 0 0 0 with
      | (rpl, rph, apl, aph, e2, t2_ev) =>
        let (t2l0, t2h0, ok2) := boxDivNegSh bol boh rpl rph (apl * 100) (aph * 100)
        let t2l := minN OFF_UR t2l0
        let t2h := maxN OFF_UR t2h0
        let okSum := Nat.ble OFF_UR (t1l + t2l) && Nat.ble (t1h + t2h) (3 * OFF_UR)
        let url0 := t1l + t2l - OFF_UR
        let urh0 := t1h + t2h - OFF_UR
        let (c2l0, c2h0, ok3) := boxDivNegSh (akl * bol) (akh * boh) rpl rph (apl * 1000000) (aph * 1000000)
        let c2l0' := match pInfoStrictP pw with | true => c2l0 | false => minN OFF_UR c2l0
        let c2h0' := match pInfoStrictP pw with | true => c2h0 | false => maxN OFF_UR c2h0
        (url0, urh0, c2l0', c2h0', ok1 && ok2 && okSum && ok3,
         divCeilN (bdh * getPacked30 mkErrQP q) 1000000 + e2,
         divCeilN (bdh * getPacked30 mkErrQP q) (getPacked20 aLoW q * 100) + t2_ev)
  rcases hr7 : r7_val with ⟨url0, urh0, c2l0, c2h0, okUr, eaf, ev_q⟩
  let tailFn (r7 : ℕ × ℕ × ℕ × ℕ × Bool × ℕ × ℕ) :=
    match r7.2.2.2.2.1 && Nat.ble r7.1 (2 * OFF_UR) && Nat.ble r7.2.1 (2 * OFF_UR) &&
        Nat.ble r7.2.2.1 (2 * OFF_UR) && Nat.ble r7.2.2.2.1 (2 * OFF_UR) &&
        Nat.ble r7.2.2.2.2.2.1 100000000000 with
    | false => (false, 0, 0, 0, 0, 0, 0, 0, 0)
    | true =>
      withNat (lp + (bdl + bdh) * ral + 2000000 * r7.2.2.1) fun lp1 =>
      withNat (ln + (bdl + bdh) * OFF_RES + (bdh - bdl) * maxN (absDiffN rl OFF_RES) (absDiffN rh OFF_RES) + 2000000 * OFF_UR) fun ln1 =>
      withNat (hp + (bdl + bdh) * rah + (bdh - bdl) * maxN (absDiffN rl OFF_RES) (absDiffN rh OFF_RES) + 2000000 * r7.2.2.2.1) fun hp1 =>
      withNat (hn + (bdl + bdh) * OFF_RES + 2000000 * OFF_UR) fun hn1 =>
      withNat (eaSum + r7.2.2.2.2.2.1) fun ea1 =>
      withNat (maxN evMax r7.2.2.2.2.2.2) fun ev1 =>
      (true, lp1, ln1, hp1, hn1, ea1, ev1, r7.1, r7.2.1)
  have hcast : tailFn r7_val = (true, lp', ln', hp', hn', eaSum', evMax', url, urh) := by
    dsimp only [tailFn, r7_val, pw, bdl, bdh, bol, boh, rl, rh, ral, rah, rkRow, qpm, qpx, cnt,
      getPacked40, getPacked20, getPacked30, btBdlGet, btBdhGet, btBolGet, btBohGet,
      resLoGet, resHiGet, resAvgLoGet, resAvgHiGet, brMGet]
    exact h
  rw [hr7] at hcast
  dsimp only [tailFn] at hcast
  have h := hcast
  clear hcast
  dsimp only [r7_val, pw, bdl, bdh, bol, boh, rl, rh, ral, rah, rkRow, qpm, qpx, cnt,
    getPacked40, getPacked20, getPacked30, btBdlGet, btBdhGet, btBolGet, btBohGet,
    resLoGet, resHiGet, resAvgLoGet, resAvgHiGet, brMGet] at hr7 h
  simp only [withNat_eq] at h
  try rw [hpr] at hr7
  try rw [hpr] at h
  cases hok : (okUr && Nat.ble url0 (2 * OFF_UR) && Nat.ble urh0 (2 * OFF_UR) &&
      Nat.ble c2l0 (2 * OFF_UR) && Nat.ble c2h0 (2 * OFF_UR) && Nat.ble eaf 100000000000)
  · rw [hok] at h; dsimp only [] at h; exact absurd (congrArg Prod.fst h) Bool.noConfusion
  · rw [hok] at h; dsimp only [] at h
    repeat rw [withNat_eq] at h
    rcases Prod.mk.inj h with ⟨_, h1⟩
    rcases Prod.mk.inj h1 with ⟨hlp', h2⟩
    rcases Prod.mk.inj h2 with ⟨hln', h3⟩
    rcases Prod.mk.inj h3 with ⟨hhp', h4⟩
    rcases Prod.mk.inj h4 with ⟨hhn', h5⟩
    rcases Prod.mk.inj h5 with ⟨hea', h6⟩
    rcases Prod.mk.inj h6 with ⟨hev', h7⟩
    rcases Prod.mk.inj h7 with ⟨hurl', hurh'⟩
    -- Extract individual bounds from hok
    have hbds : okUr = true ∧ url0 ≤ 2 * OFF_UR ∧ urh0 ≤ 2 * OFF_UR ∧
        c2l0 ≤ 2 * OFF_UR ∧ c2h0 ≤ 2 * OFF_UR ∧ eaf ≤ 100000000000 := by
      simp only [Bool.and_eq_true, Nat.ble_eq] at hok
      exact ⟨hok.1.1.1.1.1, hok.1.1.1.1.2, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩
    -- Prove urC2, eaF, ev_q match spec definitions
    have hur_spec :
        packUrC2Val c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW btW resW q =
          url0 + (urh0 <<< 42) + (c2l0 <<< 84) + (c2h0 <<< 126) + (1 <<< 168) ∧
        eaFVal c.tL_num c.tR_num (mkBrMRowT c) aHiW pInfoW btW mkErrQP q = eaf ∧
        ev_q = (let t1 := divCeilN (bdh * getPacked30 mkErrQP q) (getPacked20 aLoW q * 100)
          match pInfoHasP pw with
          | false => t1
          | true =>
            let t2 := foldIcc qpm qpx 0 fun acc qp =>
              match isPartnerN c.tL_num c.tR_num q qp with
              | true => maxN acc (divCeilN (boh * getPacked30 mkErrQP qp) (getPacked20 rkRow qp * 100))
              | false => acc
            t1 + t2) := by
      have hlp_eq : ∀ akh, urEaEvPartnerLoop c.tL_num c.tR_num q akh boh cnt qpm
            (rkRow >>> (20 * qpm)) (resW >>> (130 * qpm)) (mkErrQP >>> (30 * qpm))
            (2 * OFF_RES + 1) 0 350001 0 0 0 =
          ((foldIcc qpm qpx (2 * OFF_RES + 1, 0, 350001, 0) fun (rlo, rhi, alo, ahi) qp =>
              match isPartnerN c.tL_num c.tR_num q qp with
              | true => (minN rlo (resLoGet resW qp), maxN rhi (resHiGet resW qp),
                         minN alo (getPacked20 rkRow qp), maxN ahi (getPacked20 rkRow qp))
              | false => (rlo, rhi, alo, ahi)).1,
           (foldIcc qpm qpx (2 * OFF_RES + 1, 0, 350001, 0) fun (rlo, rhi, alo, ahi) qp =>
              match isPartnerN c.tL_num c.tR_num q qp with
              | true => (minN rlo (resLoGet resW qp), maxN rhi (resHiGet resW qp),
                         minN alo (getPacked20 rkRow qp), maxN ahi (getPacked20 rkRow qp))
              | false => (rlo, rhi, alo, ahi)).2.1,
           (foldIcc qpm qpx (2 * OFF_RES + 1, 0, 350001, 0) fun (rlo, rhi, alo, ahi) qp =>
              match isPartnerN c.tL_num c.tR_num q qp with
              | true => (minN rlo (resLoGet resW qp), maxN rhi (resHiGet resW qp),
                         minN alo (getPacked20 rkRow qp), maxN ahi (getPacked20 rkRow qp))
              | false => (rlo, rhi, alo, ahi)).2.2.1,
           (foldIcc qpm qpx (2 * OFF_RES + 1, 0, 350001, 0) fun (rlo, rhi, alo, ahi) qp =>
              match isPartnerN c.tL_num c.tR_num q qp with
              | true => (minN rlo (resLoGet resW qp), maxN rhi (resHiGet resW qp),
                         minN alo (getPacked20 rkRow qp), maxN ahi (getPacked20 rkRow qp))
              | false => (rlo, rhi, alo, ahi)).2.2.2,
           foldIcc qpm qpx 0 (fun acc qp =>
             match isPartnerN c.tL_num c.tR_num q qp with
             | true => maxN acc (divCeilN (akh * boh * getPacked30 mkErrQP qp) (getPacked20 rkRow qp * 1000000))
             | false => acc),
           foldIcc qpm qpx 0 (fun acc qp =>
             match isPartnerN c.tL_num c.tR_num q qp with
             | true => maxN acc (divCeilN (boh * getPacked30 mkErrQP qp) (getPacked20 rkRow qp * 100))
             | false => acc)) := by
        intro akh
        rw [urEaEvPartnerLoop_eq]
        unfold foldIcc
        change (_, _, _, _, _, _) = _
        have hcnt : cnt = match Nat.ble qpm qpx with | true => qpx + 1 - qpm | false => 0 := rfl
        rw [hcnt]; cases Nat.ble qpm qpx <;> rfl
      have hak := akMinMax3_eq c.tL_num c.tR_num q (mkBrMRowT c) (getPacked20 aLoW q) (getPacked20 aHiW q)
      have hakm := akMax3_eq c.tL_num c.tR_num q (mkBrMRowT c) (getPacked20 aLoW q) (getPacked20 aHiW q)
      dsimp only [] at hak hakm
      have hokUr5 : (okUr && Nat.ble url0 (2 * OFF_UR) && Nat.ble urh0 (2 * OFF_UR) &&
          Nat.ble c2l0 (2 * OFF_UR) && Nat.ble c2h0 (2 * OFF_UR)) = true := by
        simp only [Bool.and_eq_true] at hok; simp only [Bool.and_eq_true]; exact hok.1
      unfold packUrC2Val eaFVal
      dsimp only [getPacked20, btBdlGet, btBdhGet, resLoGet, resHiGet]
      rw [hbox1]
      dsimp only []
      have hpw_def : Nat.land (pInfoW >>> (40 * q)) MASK40 = pw := rfl
      have hpw_def2 : getPacked40 pInfoW q = pw := rfl
      try rw [hpw_def2]
      try rw [hpw_def]
      try rw [hpw_def2] at hr7
      try rw [hpw_def] at hr7
      cases hp : pInfoHasP pw <;> rw [hp] at hr7
      · dsimp only [] at hr7 ⊢
        rcases Prod.mk.inj hr7 with ⟨h_u1, h_r1⟩
        rcases Prod.mk.inj h_r1 with ⟨h_u2, h_r2⟩
        rcases Prod.mk.inj h_r2 with ⟨h_c1, h_r3⟩
        rcases Prod.mk.inj h_r3 with ⟨h_c2, h_r4⟩
        rcases Prod.mk.inj h_r4 with ⟨h_ok, h_r5⟩
        rcases Prod.mk.inj h_r5 with ⟨h_ea, h_ev⟩
        subst h_u1; subst h_u2; subst h_c1; subst h_c2; subst h_ok; subst h_ea; subst h_ev
        refine ⟨?_, rfl, rfl⟩
        rw [hokUr5, minN_eq_left hbds.2.1, minN_eq_left hbds.2.2.1,
            minN_eq_left hbds.2.2.2.1]
      · dsimp only [] at hr7 ⊢
        rcases Prod.mk.inj hak with ⟨hak1, hak2⟩
        dsimp only [boh, cnt, qpm, qpx, rkRow, btBohGet] at hlp_eq
        have hrk_eq : (match partnerRegN q with
            | 1 => BTree.get 2 (mkBrMRowT c) 1
            | 2 => BTree.get 2 (mkBrMRowT c) 2
            | _ => BTree.get 2 (mkBrMRowT c) 3) = BTree.get 2 (mkBrMRowT c) (partnerRegN q) := by
          unfold partnerRegN; cases Nat.ble 348 q <;> cases Nat.ble 228 q <;> rfl
        rw [hrk_eq] at hlp_eq
        rw [hlp_eq] at hr7
        dsimp only [] at hr7 ⊢
        rcases Prod.mk.inj hr7 with ⟨h_u1, h_r1⟩
        rcases Prod.mk.inj h_r1 with ⟨h_u2, h_r2⟩
        rcases Prod.mk.inj h_r2 with ⟨h_c1, h_r3⟩
        rcases Prod.mk.inj h_r3 with ⟨h_c2, h_r4⟩
        rcases Prod.mk.inj h_r4 with ⟨h_ok, h_r5⟩
        rcases Prod.mk.inj h_r5 with ⟨h_ea, h_ev⟩
        have h_f13 : ∀ {α : Type} (init : α) (f : α → ℕ → α),
            foldIcc 1 3 init f = f (f (f init 1) 2) 3 := by
          intro α init f; unfold foldIcc
          rw [show Nat.ble 1 3 = true by rfl, show 3 + 1 - 1 = 3 by rfl]; rfl
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [getPacked20, brMGet, btBolGet, btBohGet, resLoGet, resHiGet] at h_u1 h_u2 h_c1 h_c2 h_ok ⊢
          unfold akMinMax3 at h_c1 h_c2 h_ok
          have hqp_congr : ∀ (f g : ℕ × ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ × ℕ),
              (∀ a b d e qp, f (a, b, d, e) qp = g (a, b, d, e) qp) →
              foldIcc (pInfoQpm pw) (pInfoQpx pw) (2 * OFF_RES + 1, 0, 350001, 0) f =
              foldIcc (pInfoQpm pw) (pInfoQpx pw) (2 * OFF_RES + 1, 0, 350001, 0) g := by
            intro f g hfg
            exact congrArg _ (funext fun ⟨a, b, d, e⟩ => funext fun qp => hfg a b d e qp)
          let qpStep := fun (x : ℕ × ℕ × ℕ × ℕ) qp =>
            match isPartnerN c.tL_num c.tR_num q qp with
            | true => (minN x.1 ((resW >>> (130 * qp)).land MASK32),
                       maxN x.2.1 ((resW >>> (130 * qp + 32)).land MASK32),
                       minN x.2.2.1 ((BTree.get 2 (mkBrMRowT c) (partnerRegN q) >>> (20 * qp)).land MASK20),
                       maxN x.2.2.2 ((BTree.get 2 (mkBrMRowT c) (partnerRegN q) >>> (20 * qp)).land MASK20))
            | false => (x.1, x.2.1, x.2.2.1, x.2.2.2)
          let qpStepH : ℕ × ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ × ℕ :=
            fun (rlo, rhi, alo, ahi) qp =>
              match isPartnerN c.tL_num c.tR_num q qp with
              | true => (minN rlo ((resW >>> (130 * qp)).land MASK32),
                         maxN rhi ((resW >>> (130 * qp + 32)).land MASK32),
                         minN alo ((BTree.get 2 (mkBrMRowT c) (partnerRegN q) >>> (20 * qp)).land MASK20),
                         maxN ahi ((BTree.get 2 (mkBrMRowT c) (partnerRegN q) >>> (20 * qp)).land MASK20))
              | false => (rlo, rhi, alo, ahi)
          have hqp_lhs_eq : ∀ a b d e qp, qpStepH (a, b, d, e) qp = qpStep (a, b, d, e) qp :=
            fun _ _ _ _ _ => rfl
          let tailUr (p : ℕ × ℕ × ℕ × ℕ) :=
            let (t2l0, t2h0, ok2) := boxDivNegSh ((btW >>> (128 * q + 60)).land MASK30) ((btW >>> (128 * q + 90)).land MASK30) p.1 p.2.1 (p.2.2.1 * 100) (p.2.2.2 * 100)
            let t2l := minN OFF_UR t2l0
            let t2h := maxN OFF_UR t2h0
            let okSum := Nat.ble OFF_UR (t1l + t2l) && Nat.ble (t1h + t2h) (3 * OFF_UR)
            let url := t1l + t2l - OFF_UR
            let urh := t1h + t2h - OFF_UR
            let (ak_fnd, akl_raw, akh_raw) :=
              foldIcc 1 3 (false, 350001, 0) fun (fnd, lo, hi) r =>
                match regMaskN c.tL_num c.tR_num q r with
                | true =>
                  let av := (BTree.get 2 (mkBrMRowT c) r >>> (20 * q)).land MASK20
                  match fnd with | true => (true, minN lo av, maxN hi av) | false => (true, av, av)
                | false => (fnd, lo, hi)
            let akl := match ak_fnd with | true => akl_raw | false => (aLoW >>> (20 * q)).land MASK20
            let akh := match ak_fnd with | true => akh_raw | false => (aHiW >>> (20 * q)).land MASK20
            let (c2l0, c2h0, ok3) := boxDivNegSh (akl * (btW >>> (128 * q + 60)).land MASK30) (akh * (btW >>> (128 * q + 90)).land MASK30) p.1 p.2.1 (p.2.2.1 * 1000000) (p.2.2.2 * 1000000)
            let c2l := match pInfoStrictP pw with | true => c2l0 | false => minN OFF_UR c2l0
            let c2h := match pInfoStrictP pw with | true => c2h0 | false => maxN OFF_UR c2h0
            let ok := ok1 && ok2 && okSum && ok3
            let cap := 2 * OFF_UR
            let okF := ok && Nat.ble url cap && Nat.ble urh cap && Nat.ble c2l cap && Nat.ble c2h cap
            minN url cap + (minN urh cap <<< 42) + (minN c2l cap <<< 84) + (minN c2h cap <<< 126) +
            ((match okF with | true => 1 | false => 0) <<< 168)
          have h_target_eq :
              (let (rpl, rph, apl, aph) := foldIcc (pInfoQpm pw) (pInfoQpx pw) (2 * OFF_RES + 1, 0, 350001, 0) qpStep
               tailUr (rpl, rph, apl, aph)) =
              url0 + (urh0 <<< 42) + (c2l0 <<< 84) + (c2h0 <<< 126) + (1 <<< 168) := by
            rcases hqp : foldIcc (pInfoQpm pw) (pInfoQpx pw) (2 * OFF_RES + 1, 0, 350001, 0) qpStep with
              ⟨rpl, rph, apl, aph⟩
            have hqp_h := hqp_congr qpStepH qpStep hqp_lhs_eq
            rw [hqp_h, hqp] at h_u1 h_u2 h_c1 h_c2 h_ok
            dsimp only [] at h_u1 h_u2 h_c1 h_c2 h_ok
            dsimp only [tailUr]
            rw [h_f13]
            cases h1 : regMaskN c.tL_num c.tR_num q 1 <;> cases h2 : regMaskN c.tL_num c.tR_num q 2 <;> cases h3 : regMaskN c.tL_num c.tR_num q 3 <;>
              (simp only [h1, h2, h3] at h_c1 h_c2 h_ok ⊢
               rw [h_u1, h_u2, h_c1, h_c2, h_ok, hokUr5,
                   minN_eq_left hbds.2.1, minN_eq_left hbds.2.2.1,
                   minN_eq_left hbds.2.2.2.1, minN_eq_left hbds.2.2.2.2.1])
          rw [← h_target_eq]
          exact congrArg tailUr (hqp_congr qpStepH qpStep hqp_lhs_eq)
        · dsimp only [getPacked20, brMGet, getPacked30, btBdhGet, btBolGet, btBohGet, resLoGet, resHiGet, boh, bdh, rkRow, qpm, qpx] at h_ea ⊢
          try simp only [hrk_eq] at h_ea ⊢
          rw [h_f13]
          unfold akMinMax3 at h_ea
          cases h1 : regMaskN c.tL_num c.tR_num q 1 <;> cases h2 : regMaskN c.tL_num c.tR_num q 2 <;> cases h3 : regMaskN c.tL_num c.tR_num q 3 <;>
            (simp only [h1, h2, h3] at h_ea ⊢; exact h_ea)
        · dsimp only [getPacked20, brMGet, getPacked30, btBdhGet, btBolGet, btBohGet, resLoGet, resHiGet, boh, bdh, rkRow, qpm, qpx] at h_ev ⊢
          simp only [hrk_eq] at h_ev ⊢
          exact h_ev.symm
    -- Extract fields of mkUrC2P and mkEaFP at q
    let urC2P := mkUrC2P c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW btW resW
    let eaFP := mkEaFP c.tL_num c.tR_num (mkBrMRowT c) aHiW pInfoW btW mkErrQP
    have hur_lane := getPacked_packStrictDC 170 708 10
      (packUrC2Val c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW btW resW)
      (fun k _ => packUrC2Val_lt _ _ _ _ _ _ _ _ k) (by omega) q hq
    rw [hur_spec.1] at hur_lane
    have hcap_lt : 2 * OFF_UR < 2 ^ 42 := by rw [offUr_eq]; decide
    have hpf := pack5_fields (W := 42) (a := url0) (b := urh0) (c := c2l0) (d := c2h0) (e := 1)
      (by omega) (by omega) (by omega) (by omega)
    dsimp only [] at hpf
    rw [show (2 * 42 : ℕ) = 84 by rfl, show (3 * 42 : ℕ) = 126 by rfl, show (4 * 42 : ℕ) = 168 by rfl] at hpf
    have hurl_get : urLoGet urC2P q = url0 := by
      unfold urLoGet urC2P mkUrC2P; rw [mask42_eq]
      have hs := getSubfield_of_getLane (off := 0) (M := 42) (by omega) hur_lane
      simp only [Nat.add_zero, Nat.shiftRight_zero] at hs
      rw [hs, hpf.1]
    have hurh_get : urHiGet urC2P q = urh0 := by
      unfold urHiGet urC2P mkUrC2P; rw [mask42_eq]
      have hs := getSubfield_of_getLane (off := 42) (M := 42) (by omega) hur_lane
      rw [hs, hpf.2.1]
    have hc2l_get : c2LoGet urC2P q = c2l0 := by
      unfold c2LoGet urC2P mkUrC2P; rw [mask42_eq]
      have hs := getSubfield_of_getLane (off := 84) (M := 42) (by omega) hur_lane
      rw [hs, hpf.2.2.1]
    have hc2h_get : c2HiGet urC2P q = c2h0 := by
      unfold c2HiGet urC2P mkUrC2P; rw [mask42_eq]
      have hs := getSubfield_of_getLane (off := 126) (M := 42) (by omega) hur_lane
      rw [hs, hpf.2.2.2.1]
    have hok_get : urC2OkGet urC2P q = true := by
      unfold urC2OkGet urC2P mkUrC2P
      have hs := getSubfield_of_getLane (off := 168) (M := 1) (by omega) hur_lane
      change Nat.land (packStrictDC 170 708 _ 10 0 >>> (170 * q + 168)) 1 = Nat.land (_ >>> 168) 1 at hs
      rw [hs, hpf.2.2.2.2]; rfl
    have hea_get : getPacked40 eaFP q = eaf := by
      unfold getPacked40 eaFP mkEaFP; rw [mask40_eq]
      rw [getPacked_packStrictDC 40 708 10 _ (fun k _ => eaFP_val_lt _) (by omega) q hq,
          hur_spec.2.1, minN_eq_left (by omega)]
    refine ⟨hok_get, ?_, ?_, ?_, ?_, hln'.symm, ?_, hhn'.symm, ?_, ?_⟩
    · rw [hea_get]; exact Nat.ble_eq.mpr hbds.2.2.2.2.2
    · rw [← hurl', hurl_get]
    · rw [← hurh', hurh_get]
    · rw [← hlp', hc2l_get]; rfl
    · rw [← hhp', hc2h_get]; rfl
    · rw [← hea', hea_get]
    · rw [← hev', hur_spec.2.2]
      dsimp only [bdh, boh, pw, qpm, qpx, rkRow]
      simp only [hpr]

attribute [local irreducible] urUraEaEvStepZ packUrC2Val packUraVal eaFVal evVal

private theorem buildUrUraEaEvInner_spec (c : CellCert) (aLoW aHiW pInfoW btW resW : ℕ) :
    ∀ (skRem q lp ln hp hn eaSum evMax : ℕ) (urPairs : List (ℕ × ℕ)) (res : UrInnerRes),
      q + skRem ≤ 708 →
      buildUrUraEaEvInner c.tL_num c.tR_num
        (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3) resW mkErrQP skRem q
        (aLoW >>> (20 * q)) (aHiW >>> (20 * q)) (pInfoW >>> (40 * q))
        (btW >>> (128 * q)) (resW >>> (130 * q)) (mkErrQP >>> (30 * q))
        (getBrRow4 c.brM_rows 1 >>> (20 * q)) (getBrRow4 c.brM_rows 2 >>> (20 * q))
        (getBrRow4 c.brM_rows 3 >>> (20 * q)) lp ln hp hn eaSum evMax urPairs = res →
      res.ok = true →
      let urC2P := mkUrC2P c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW btW resW
      let eaFP := mkEaFP c.tL_num c.tR_num (mkBrMRowT c) aHiW pInfoW btW mkErrQP
      res.q = q + skRem ∧
      res.aLoRem = aLoW >>> (20 * (q + skRem)) ∧
      res.aHiRem = aHiW >>> (20 * (q + skRem)) ∧
      res.pInfoRem = pInfoW >>> (40 * (q + skRem)) ∧
      res.btRem = btW >>> (128 * (q + skRem)) ∧
      res.resRem = resW >>> (130 * (q + skRem)) ∧
      res.errRem = mkErrQP >>> (30 * (q + skRem)) ∧
      res.r1Rem = getBrRow4 c.brM_rows 1 >>> (20 * (q + skRem)) ∧
      res.r2Rem = getBrRow4 c.brM_rows 2 >>> (20 * (q + skRem)) ∧
      res.r3Rem = getBrRow4 c.brM_rows 3 >>> (20 * (q + skRem)) ∧
      (∀ k, q ≤ k → k < q + skRem → urC2OkGet urC2P k = true ∧ Nat.ble (getPacked40 eaFP k) 100000000000 = true) ∧
      (res.lp, res.ln, res.hp, res.hn) =
        foldRangeAux (fun (lp, ln, hp, hn) k =>
          let bdl := btBdlGet btW k; let bdh := btBdhGet btW k
          let rl := resLoGet resW k; let rh := resHiGet resW k
          let ral := resAvgLoGet resW k; let rah := resAvgHiGet resW k
          let c2l := c2LoGet urC2P k; let c2h := c2HiGet urC2P k
          let bdm2 := bdl + bdh; let bdr2 := bdh - bdl
          let rabs := maxN (absDiffN rl OFF_RES) (absDiffN rh OFF_RES)
          (lp + bdm2 * ral + 2000000 * c2l,
           ln + bdm2 * OFF_RES + bdr2 * rabs + 2000000 * OFF_UR,
           hp + bdm2 * rah + bdr2 * rabs + 2000000 * c2h,
           hn + bdm2 * OFF_RES + 2000000 * OFF_UR)) skRem q (lp, ln, hp, hn) ∧
      res.eaSum = sumRangeNAux (fun k => getPacked40 eaFP k) skRem q eaSum ∧
      res.evMax = foldRangeAux (fun ev k =>
        let bdh := btBdhGet btW k; let boh := btBohGet btW k
        let t1 := divCeilN (bdh * getPacked30 mkErrQP k) (getPacked20 aLoW k * 100)
        let pw := getPacked40 pInfoW k
        match pInfoHasP pw with
        | false => maxN ev t1
        | true =>
          let t2 := foldIcc (pInfoQpm pw) (pInfoQpx pw) 0 fun acc qp =>
            match isPartnerN c.tL_num c.tR_num k qp with
            | true => maxN acc (divCeilN (boh * getPacked30 mkErrQP qp)
                (getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN k)) qp * 100))
            | false => acc
          maxN ev (t1 + t2)) skRem q evMax ∧
      res.urPairs = (listOfFn (fun k => (urLoGet urC2P k, urHiGet urC2P k)) skRem q).reverse ++ urPairs
  | 0, q, lp, ln, hp, hn, eaSum, evMax, urPairs, res, _, h, _ => by
    unfold buildUrUraEaEvInner at h
    subst h
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k hk1 hk2 => by omega, rfl, rfl, rfl, ?_⟩
    simp [listOfFn]
  | skRem + 1, q, lp, ln, hp, hn, eaSum, evMax, urPairs, res, hq, h, hok => by
    unfold buildUrUraEaEvInner at h
    rcases hst : urUraEaEvStepZ c.tL_num c.tR_num
        (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3) resW mkErrQP q
        (aLoW >>> (20 * q)) (aHiW >>> (20 * q)) (pInfoW >>> (40 * q))
        (btW >>> (128 * q)) (resW >>> (130 * q)) (mkErrQP >>> (30 * q))
        (getBrRow4 c.brM_rows 1 >>> (20 * q)) (getBrRow4 c.brM_rows 2 >>> (20 * q))
        (getBrRow4 c.brM_rows 3 >>> (20 * q)) lp ln hp hn eaSum evMax with
      ⟨okS, lp', ln', hp', hn', eaSum', evMax', url, urh⟩
    rw [hst] at h
    cases okS
    · subst h; exact Bool.noConfusion hok
    · dsimp only [] at h
      rw [shr_step aLoW 20 q, shr_step aHiW 20 q, shr_step pInfoW 40 q,
          shr_step btW 128 q, shr_step resW 130 q, shr_step mkErrQP 30 q,
          shr_step (getBrRow4 c.brM_rows 1) 20 q, shr_step (getBrRow4 c.brM_rows 2) 20 q,
          shr_step (getBrRow4 c.brM_rows 3) 20 q] at h
      have hcur := urUraEaEvStepZ_spec c aLoW aHiW pInfoW btW resW q
        lp ln hp hn eaSum evMax lp' ln' hp' hn' eaSum' evMax' url urh (by omega) hst
      have ih := buildUrUraEaEvInner_spec c aLoW aHiW pInfoW btW resW skRem (q + 1)
        lp' ln' hp' hn' eaSum' evMax' ((url, urh) :: urPairs) res (by omega) h hok
      have hadd : q + 1 + skRem = q + (skRem + 1) := by omega
      rw [hadd] at ih
      refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2.1,
              ih.2.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk1 hk2
        by_cases hkq : k = q
        · subst hkq; exact ⟨hcur.1, hcur.2.1⟩
        · exact ih.2.2.2.2.2.2.2.2.2.2.1 k (by omega) (by omega)
      · unfold foldRangeAux
        dsimp only []
        rw [← hcur.2.2.2.2.1, ← hcur.2.2.2.2.2.1, ← hcur.2.2.2.2.2.2.1, ← hcur.2.2.2.2.2.2.2.1]
        exact ih.2.2.2.2.2.2.2.2.2.2.2.1
      · unfold sumRangeNAux
        rw [← hcur.2.2.2.2.2.2.2.2.1]
        exact ih.2.2.2.2.2.2.2.2.2.2.2.2.1
      · unfold foldRangeAux
        have hev_step : evMax' = (match pInfoHasP (getPacked40 pInfoW q) with
            | false => maxN evMax (divCeilN (btBdhGet btW q * getPacked30 mkErrQP q) (getPacked20 aLoW q * 100))
            | true =>
              let t2 := foldIcc (pInfoQpm (getPacked40 pInfoW q)) (pInfoQpx (getPacked40 pInfoW q)) 0 fun acc qp =>
                match isPartnerN c.tL_num c.tR_num q qp with
                | true => maxN acc (divCeilN (btBohGet btW q * getPacked30 mkErrQP qp)
                    (getPacked20 (BTree.get 2 (mkBrMRowT c) (partnerRegN q)) qp * 100))
                | false => acc
              maxN evMax (divCeilN (btBdhGet btW q * getPacked30 mkErrQP q) (getPacked20 aLoW q * 100) + t2)) := by
          rw [hcur.2.2.2.2.2.2.2.2.2]
          cases hhp : pInfoHasP (getPacked40 pInfoW q) <;> simp only [hhp]
        rw [← hev_step]
        exact ih.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [ih.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hcur.2.2.1, hcur.2.2.2.1]
        simp [listOfFn, List.reverse_cons, List.append_assoc]

private theorem foldRangeAux_shift_fn {α : Type} (f : α → ℕ → α) :
    ∀ (k base off : ℕ) (acc : α),
      foldRangeAux (fun a j => f a (off + j)) k base acc =
      foldRangeAux f k (off + base) acc
  | 0, _, _, _ => rfl
  | k + 1, base, off, acc => by
    unfold foldRangeAux
    rw [foldRangeAux_shift_fn f k (base + 1) off (f acc (off + base)),
        show off + (base + 1) = off + base + 1 by omega]

private theorem sumRangeNAux_shift_fn (f : ℕ → ℕ) :
    ∀ (k base off acc : ℕ),
      sumRangeNAux (fun j => f (off + j)) k base acc =
      sumRangeNAux f k (off + base) acc
  | 0, _, _, _ => rfl
  | k + 1, base, off, acc => by
    unfold sumRangeNAux
    rw [sumRangeNAux_shift_fn f k (base + 1) off (acc + f (off + base)),
        show off + (base + 1) = off + base + 1 by omega]

private theorem buildUrUraEaEvRows_spec (c : CellCert) (aLoW aHiW pInfoW btW resW : ℕ) :
    ∀ (iRem i : ℕ) (uraEaAcc : List (ℕ × ℕ × ℕ)) (evAcc : List ℕ) (ur6Acc : List (List (ℕ × ℕ)))
      (uraEaL : List (ℕ × ℕ × ℕ)) (evL : List ℕ) (ur6L : List (List (ℕ × ℕ))),
      i + iRem ≤ 118 →
      buildUrUraEaEvRows c.tL_num c.tR_num
        (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3) resW mkErrQP iRem (6 * i)
        (aLoW >>> (20 * (6 * i))) (aHiW >>> (20 * (6 * i))) (pInfoW >>> (40 * (6 * i)))
        (btW >>> (128 * (6 * i))) (resW >>> (130 * (6 * i))) (mkErrQP >>> (30 * (6 * i)))
        (getBrRow4 c.brM_rows 1 >>> (20 * (6 * i))) (getBrRow4 c.brM_rows 2 >>> (20 * (6 * i)))
        (getBrRow4 c.brM_rows 3 >>> (20 * (6 * i))) uraEaAcc evAcc ur6Acc =
        (true, uraEaL, evL, ur6L) →
      let urC2P := mkUrC2P c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW btW resW
      let uraP := mkUraP btW resW urC2P
      let eaFP := mkEaFP c.tL_num c.tR_num (mkBrMRowT c) aHiW pInfoW btW mkErrQP
      let eaP := mkEaP eaFP
      (∀ k, 6 * i ≤ k → k < 6 * (i + iRem) →
        urC2OkGet urC2P k = true ∧ Nat.ble (getPacked40 eaFP k) 100000000000 = true) ∧
      (∀ u, i ≤ u → u < i + iRem → uraOkGet uraP u = true) ∧
      uraEaL = uraEaAcc.reverse ++ listOfFn (fun u => (uraLoGet uraP u, uraHiGet uraP u, getPacked40 eaP u)) iRem i ∧
      evL = evAcc.reverse ++ listOfFn (evVal c.tL_num c.tR_num (mkBrMRowT c) aLoW pInfoW btW mkErrQP) iRem i ∧
      ur6L = ur6Acc.reverse ++ listOfFn (fun u => (listOfFn (fun k => (urLoGet urC2P k, urHiGet urC2P k)) 6 (6 * u)).reverse) iRem i
  | 0, i, uraEaAcc, evAcc, ur6Acc, uraEaL, evL, ur6L, _, h => by
    unfold buildUrUraEaEvRows at h
    rcases Prod.mk.inj h with ⟨_, h1⟩
    rcases Prod.mk.inj h1 with ⟨h2, h3⟩
    rcases Prod.mk.inj h3 with ⟨h4, h5⟩
    subst h2; subst h4; subst h5
    refine ⟨fun k hk1 hk2 => by omega, fun u hu1 hu2 => by omega, ?_, ?_, ?_⟩
    · simp [listOfFn]
    · simp [listOfFn]
    · simp [listOfFn]
  | iRem + 1, i, uraEaAcc, evAcc, ur6Acc, uraEaL, evL, ur6L, hi, h => by
    unfold buildUrUraEaEvRows at h
    rcases hin : buildUrUraEaEvInner c.tL_num c.tR_num
        (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3) resW mkErrQP 6 (6 * i)
        (aLoW >>> (20 * (6 * i))) (aHiW >>> (20 * (6 * i))) (pInfoW >>> (40 * (6 * i)))
        (btW >>> (128 * (6 * i))) (resW >>> (130 * (6 * i))) (mkErrQP >>> (30 * (6 * i)))
        (getBrRow4 c.brM_rows 1 >>> (20 * (6 * i))) (getBrRow4 c.brM_rows 2 >>> (20 * (6 * i)))
        (getBrRow4 c.brM_rows 3 >>> (20 * (6 * i))) 0 0 0 0 0 0 [] with
      ⟨okI, q', aLo', aHi', pInfo', bt', res', err', r1', r2', r3', lp, ln, hp, hn, eaSum, evMax, urPairs⟩
    rw [hin] at h
    cases okI
    · exact absurd (congrArg Prod.fst h) Bool.noConfusion
    · dsimp only [] at h
      rcases hdivL : signedDivFloorSh lp ln 2400000000 with ⟨ul, okL⟩
      rcases hdivH : signedDivCeilSh hp hn 2400000000 with ⟨uh, okH⟩
      rw [hdivL, hdivH] at h
      dsimp only [] at h
      cases hok : (okL && okH && Nat.ble ul (2 * OFF_UR) && Nat.ble uh (2 * OFF_UR)) <;> rw [hok] at h
      · exact absurd (congrArg Prod.fst h) Bool.noConfusion
      · dsimp only [] at h
        repeat rw [withNat_eq] at h
        have hinner := buildUrUraEaEvInner_spec c aLoW aHiW pInfoW btW resW 6 (6 * i) 0 0 0 0 0 0 []
          ⟨true, q', aLo', aHi', pInfo', bt', res', err', r1', r2', r3', lp, ln, hp, hn, eaSum, evMax, urPairs⟩
          (by omega) hin rfl
        dsimp only [] at hinner
        rcases hinner with ⟨hq', haLo', haHi', hpInfo', hbt', hres', herr', hr1', hr2', hr3',
                            hinner_ok, h4fold, heaSum, hevMax, hurPairs⟩
        have h6succ : 6 * i + 6 = 6 * (i + 1) := by omega
        rw [hq', haLo', haHi', hpInfo', hbt', hres', herr', hr1', hr2', hr3', h6succ] at h
        have ih := buildUrUraEaEvRows_spec c aLoW aHiW pInfoW btW resW iRem (i + 1)
          ((ul, uh, divCeilN eaSum 1200) :: uraEaAcc) (evMax :: evAcc) (urPairs :: ur6Acc)
          uraEaL evL ur6L (by omega) h
        let urC2P := mkUrC2P c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW btW resW
        let uraP := mkUraP btW resW urC2P
        let eaFP := mkEaFP c.tL_num c.tR_num (mkBrMRowT c) aHiW pInfoW btW mkErrQP
        let eaP := mkEaP eaFP
        -- Show packUraVal at i matches ul, uh, true
        have hbds : ul ≤ 2 * OFF_UR ∧ uh ≤ 2 * OFF_UR := by
          simp only [Bool.and_eq_true, Nat.ble_eq] at hok; exact ⟨hok.1.2, hok.2⟩
        have hura_val : packUraVal btW resW urC2P i = ul + (uh <<< 42) + (1 <<< 84) := by
          unfold packUraVal
          dsimp only []
          have hfr : foldRange 6 (0, 0, 0, 0) (fun (lp, ln, hp, hn) sk =>
              let q := 6 * i + sk
              let bdl := btBdlGet btW q; let bdh := btBdhGet btW q
              let rl := resLoGet resW q; let rh := resHiGet resW q
              let ral := resAvgLoGet resW q; let rah := resAvgHiGet resW q
              let c2l := c2LoGet urC2P q; let c2h := c2HiGet urC2P q
              let bdm2 := bdl + bdh; let bdr2 := bdh - bdl
              let rabs := maxN (absDiffN rl OFF_RES) (absDiffN rh OFF_RES)
              (lp + bdm2 * ral + 2000000 * c2l,
               ln + bdm2 * OFF_RES + bdr2 * rabs + 2000000 * OFF_UR,
               hp + bdm2 * rah + bdr2 * rabs + 2000000 * c2h,
               hn + bdm2 * OFF_RES + 2000000 * OFF_UR)) = (lp, ln, hp, hn) := by
            unfold foldRange
            have hsh := foldRangeAux_shift_fn (fun (lp, ln, hp, hn) q =>
              let bdl := btBdlGet btW q; let bdh := btBdhGet btW q
              let rl := resLoGet resW q; let rh := resHiGet resW q
              let ral := resAvgLoGet resW q; let rah := resAvgHiGet resW q
              let c2l := c2LoGet urC2P q; let c2h := c2HiGet urC2P q
              let bdm2 := bdl + bdh; let bdr2 := bdh - bdl
              let rabs := maxN (absDiffN rl OFF_RES) (absDiffN rh OFF_RES)
              (lp + bdm2 * ral + 2000000 * c2l,
               ln + bdm2 * OFF_RES + bdr2 * rabs + 2000000 * OFF_UR,
               hp + bdm2 * rah + bdr2 * rabs + 2000000 * c2h,
               hn + bdm2 * OFF_RES + 2000000 * OFF_UR)) 6 0 (6 * i) (0, 0, 0, 0)
            rw [Nat.add_zero] at hsh
            exact hsh.trans h4fold.symm
          rw [hfr]; unfold packUraPost; dsimp only []
          rw [hdivL, hdivH]; dsimp only []
          rw [hok, minN_eq_left hbds.1, minN_eq_left hbds.2]
        have hura_lane := getPacked_packStrictDC 86 118 7 (packUraVal btW resW urC2P)
          (fun u _ => packUraVal_lt _ _ _ u) (by omega) i (by omega)
        rw [hura_val] at hura_lane
        have hcap_lt : 2 * OFF_UR < 2 ^ 42 := by rw [offUr_eq]; decide
        have hpf3 := pack3_fields (W := 42) (a := ul) (b := uh) (c := 1) (by omega) (by omega)
        dsimp only [] at hpf3
        rw [show (2 * 42 : ℕ) = 84 by rfl] at hpf3
        have huraLo : uraLoGet uraP i = ul := by
          unfold uraLoGet uraP mkUraP; rw [mask42_eq]
          have hs := getSubfield_of_getLane (off := 0) (M := 42) (by omega) hura_lane
          simp only [Nat.add_zero, Nat.shiftRight_zero] at hs; rw [hs, hpf3.1]
        have huraHi : uraHiGet uraP i = uh := by
          unfold uraHiGet uraP mkUraP; rw [mask42_eq]
          have hs := getSubfield_of_getLane (off := 42) (M := 42) (by omega) hura_lane
          rw [hs, hpf3.2.1]
        have huraOk : uraOkGet uraP i = true := by
          unfold uraOkGet uraP mkUraP
          have hs := getSubfield_of_getLane (off := 84) (M := 1) (by omega) hura_lane
          change Nat.land (packStrictDC 86 118 _ 7 0 >>> (86 * i + 84)) 1 = Nat.land (_ >>> 84) 1 at hs
          rw [hs, hpf3.2.2]; rfl
        -- Show eaP at i matches divCeilN eaSum 1200
        have hea_val_lt : ∀ u < 118,
            divCeilN (sumRangeN 6 (fun sk => getPacked40 eaFP (6 * u + sk))) 1200 < 2 ^ 40 := by
          intro u _
          have hsum_le : sumRangeN 6 (fun sk => getPacked40 eaFP (6 * u + sk)) ≤ 6 * (2 ^ 40) := by
            unfold sumRangeN
            have h6 : ∀ n base acc, n ≤ 6 → acc ≤ (6 - n) * 2 ^ 40 →
                sumRangeNAux (fun sk => getPacked40 eaFP (6 * u + sk)) n base acc ≤ 6 * 2 ^ 40 := by
              intro n; induction n with
              | zero => intro base acc _ hacc; unfold sumRangeNAux; omega
              | succ n ih_n =>
                intro base acc hn hacc; unfold sumRangeNAux
                have hlt : getPacked40 eaFP (6 * u + base) < 2 ^ 40 := by
                  unfold getPacked40; rw [mask40_eq]; exact land_lt_two_pow _ 40
                exact ih_n (base + 1) _ (by omega) (by omega)
            exact h6 6 0 0 (by omega) (by omega)
          have hdc := divCeilN_le (a := sumRangeN 6 (fun sk => getPacked40 eaFP (6 * u + sk)))
            (d := 1200) (B := 2 ^ 40 - 1) (by decide) (Nat.le_trans hsum_le (by decide))
          exact Nat.lt_of_le_of_lt hdc (by decide)
        have hea_get : getPacked40 eaP i = divCeilN eaSum 1200 := by
          unfold getPacked40 eaP mkEaP; rw [mask40_eq]
          rw [getPacked_packStrictDC 40 118 7 _ hea_val_lt (by omega) i (by omega)]
          unfold sumRangeN
          rw [sumRangeNAux_shift_fn (fun k => getPacked40 eaFP k) 6 0 (6 * i) 0, Nat.add_zero, heaSum]
        have hev_eq : evMax = evVal c.tL_num c.tR_num (mkBrMRowT c) aLoW pInfoW btW mkErrQP i := by
          unfold evVal foldRange
          have hsh := foldRangeAux_shift_fn (fun ev q =>
            let bdh := btBdhGet btW q; let boh := btBohGet btW q
            let t1 := divCeilN (bdh * getPacked30 mkErrQP q) (getPacked20 aLoW q * 100)
            let pw := getPacked40 pInfoW q
            match pInfoHasP pw with
            | false => maxN ev t1
            | true =>
              let qpm := pInfoQpm pw; let qpx := pInfoQpx pw
              let rk := partnerRegN q
              let rkRow := BTree.get 2 (mkBrMRowT c) rk
              let t2 := foldIcc qpm qpx 0 fun acc qp =>
                match isPartnerN c.tL_num c.tR_num q qp with
                | true => maxN acc (divCeilN (boh * getPacked30 mkErrQP qp) (getPacked20 rkRow qp * 100))
                | false => acc
              maxN ev (t1 + t2)) 6 0 (6 * i) 0
          rw [Nat.add_zero] at hsh
          exact hevMax.trans hsh.symm
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro k hk1 hk2
          by_cases hlt : k < 6 * (i + 1)
          · exact hinner_ok k hk1 (by omega)
          · exact ih.1 k (by omega) (by omega)
        · intro u hu1 hu2
          by_cases hui : u = i
          · subst hui; exact huraOk
          · exact ih.2.1 u (by omega) (by omega)
        · dsimp only [uraP, eaP, urC2P, eaFP] at huraLo huraHi hea_get ⊢
          rw [ih.2.2.1, ← huraLo, ← huraHi, ← hea_get]
          simp [listOfFn, List.reverse_cons, List.append_assoc]
        · rw [ih.2.2.2.1, hev_eq]
          simp [listOfFn, List.reverse_cons, List.append_assoc]
        · rw [ih.2.2.2.2, hurPairs]
          simp [listOfFn, List.reverse_cons, List.append_assoc]

private def bTotFoldStep (rRow uraP eaP : ℕ) (x : ℕ × ℕ × ℕ × ℕ × ℕ × Bool) (u : ℕ) :
    ℕ × ℕ × ℕ × ℕ × ℕ × Bool :=
  let r_sh := getPacked18 rRow u
  let ul := uraLoGet uraP u
  let uh := uraHiGet uraP u
  let oku := uraOkGet uraP u
  match Nat.ble 50000 r_sh with
  | true =>
    let rm := r_sh - 50000
    (x.1 + rm * ul, x.2.1 + rm * OFF_UR, x.2.2.1 + rm * uh, x.2.2.2.1 + rm * OFF_UR,
     x.2.2.2.2.1 + rm * getPacked40 eaP u, x.2.2.2.2.2 && oku)
  | false =>
    let rm := 50000 - r_sh
    (x.1 + rm * OFF_UR, x.2.1 + rm * uh, x.2.2.1 + rm * OFF_UR, x.2.2.2.1 + rm * ul,
     x.2.2.2.2.1 + rm * getPacked40 eaP u, x.2.2.2.2.2 && oku)

private def bTotDotFold (rRow uraP eaP : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × Bool :=
  foldRangeAux (bTotFoldStep rRow uraP eaP) 118 0 (0, 0, 0, 0, 0, true)

private theorem bTotDotList_eq (rRow uraP eaP : ℕ)
    (hokU : ∀ u < 118, uraOkGet uraP u = true) :
    ∀ (k u lp ln hp hn re : ℕ), u + k = 118 →
      bTotDotList (rRow >>> (18 * u))
        (listOfFn (fun j => (uraLoGet uraP j, uraHiGet uraP j, getPacked40 eaP j)) k u)
        lp ln hp hn re =
      let r6 := foldRangeAux (bTotFoldStep rRow uraP eaP) k u (lp, ln, hp, hn, re, true)
      (r6.1, r6.2.1, r6.2.2.1, r6.2.2.2.1, r6.2.2.2.2.1)
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, u, lp, ln, hp, hn, re, huk => by
    unfold listOfFn bTotDotList foldRangeAux bTotFoldStep
    rw [shr_step rRow 18 u, hokU u (by omega)]
    dsimp only [Bool.and_true]
    change (match Nat.ble 50000 (getPacked18 rRow u) with
      | true => _ | false => _) = _
    cases hble : Nat.ble 50000 (getPacked18 rRow u) <;> dsimp only [hble]
    · repeat rw [withNat_eq]
      exact bTotDotList_eq rRow uraP eaP hokU k (u + 1) _ _ _ _ _ (by omega)
    · repeat rw [withNat_eq]
      exact bTotDotList_eq rRow uraP eaP hokU k (u + 1) _ _ _ _ _ (by omega)

private theorem bTotDotList_okU (rRow uraP eaP : ℕ)
    (hokU : ∀ u < 118, uraOkGet uraP u = true) :
    ∀ (k u lp ln hp hn re : ℕ), u + k = 118 →
      (foldRangeAux (bTotFoldStep rRow uraP eaP) k u (lp, ln, hp, hn, re, true)).2.2.2.2.2 = true
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, u, lp, ln, hp, hn, re, huk => by
    unfold foldRangeAux bTotFoldStep
    rw [hokU u (by omega)]
    dsimp only [Bool.and_true]
    cases Nat.ble 50000 (getPacked18 rRow u) <;>
      exact bTotDotList_okU rRow uraP eaP hokU k (u + 1) _ _ _ _ _ (by omega)

private theorem packBTotVal_eq_dotFold (rRowT : BTree ℕ) (urC2P uraP eaP evP i : ℕ) :
    packBTotVal rRowT urC2P uraP eaP evP i =
      let r6 := bTotDotFold (BTree.get 7 rRowT i) uraP eaP
      let (rlo_sh, okL) := signedDivFloorSh r6.1 r6.2.1 1000
      let (rhi_sh, okH) := signedDivCeilSh r6.2.2.1 r6.2.2.2.1 1000
      let rerr := divCeilN r6.2.2.2.2.1 1000
      let evi := getPacked40 evP i
      let bt := foldRangeAux (fun acc sk =>
        let q := 6 * i + sk
        let v := maxN (absDiffN (urLoGet urC2P q + rlo_sh) (2 * OFF_UR))
                      (absDiffN (urHiGet urC2P q + rhi_sh) (2 * OFF_UR)) + evi + rerr + 100
        maxN acc v) 6 0 0
      let okF := r6.2.2.2.2.2 && okL && okH && Nat.ble bt 1000000000000
      minN bt 1000000000000 + ((match okF with | true => 1 | false => 0) <<< 42) := by
  have hfr_congr : ∀ (f g : ℕ × ℕ × ℕ × ℕ × ℕ × Bool → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × Bool)
      (k base : ℕ) (acc : ℕ × ℕ × ℕ × ℕ × ℕ × Bool),
      (∀ a b d e re ok u, f (a, b, d, e, re, ok) u = g (a, b, d, e, re, ok) u) →
      foldRangeAux f k base acc = foldRangeAux g k base acc := by
    intro f g k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro base acc hfg
      unfold foldRangeAux
      rcases acc with ⟨a, b, d, e, re, ok⟩
      rw [hfg]
      exact ih _ _ hfg
  unfold packBTotVal bTotDotFold foldRange
  dsimp only []
  rw [hfr_congr _ (bTotFoldStep (BTree.get 7 rRowT i) uraP eaP) 118 0 (0, 0, 0, 0, 0, true)
        (fun _ _ _ _ _ _ _ => rfl)]
  rfl

private theorem maxUr6Pairs_acc (rlo rhi base : ℕ) :
    ∀ (xs : List (ℕ × ℕ)) (acc : ℕ),
      maxUr6Pairs rlo rhi base xs acc = maxN acc (maxUr6Pairs rlo rhi base xs 0)
  | [], acc => by unfold maxUr6Pairs; rw [maxN_comm, maxN_zero_left]
  | (url, urh) :: rest, acc => by
    unfold maxUr6Pairs
    rw [maxUr6Pairs_acc rlo rhi base rest (maxN acc _),
        maxUr6Pairs_acc rlo rhi base rest (maxN 0 _),
        maxN_zero_left, maxN_assoc]

private theorem maxUr6Pairs_append (rlo rhi base : ℕ) :
    ∀ (xs ys : List (ℕ × ℕ)) (acc : ℕ),
      maxUr6Pairs rlo rhi base (xs ++ ys) acc =
      maxUr6Pairs rlo rhi base ys (maxUr6Pairs rlo rhi base xs acc)
  | [], _, _ => rfl
  | (_, _) :: xs, ys, _ => maxUr6Pairs_append rlo rhi base xs ys _

private theorem maxUr6Pairs_rev (rlo rhi base : ℕ) :
    ∀ (xs : List (ℕ × ℕ)),
      maxUr6Pairs rlo rhi base xs.reverse 0 = maxUr6Pairs rlo rhi base xs 0
  | [] => rfl
  | (url, urh) :: xs => by
    rw [List.reverse_cons, maxUr6Pairs_append, maxUr6Pairs_rev rlo rhi base xs]
    conv => lhs; unfold maxUr6Pairs
    dsimp only []
    conv => rhs; unfold maxUr6Pairs
    dsimp only []
    rw [maxUr6Pairs_acc rlo rhi base xs (maxN 0 _), maxN_zero_left, maxN_comm]
    rfl

private theorem maxUr6Pairs_eq_foldRange (rlo rhi evi rerr urC2P i : ℕ) :
    ∀ (k sk acc : ℕ),
      maxUr6Pairs rlo rhi (evi + rerr + 100)
        (listOfFn (fun j => (urLoGet urC2P j, urHiGet urC2P j)) k (6 * i + sk)) acc =
      foldRangeAux (fun acc' sk' =>
        let q := 6 * i + sk'
        let v := maxN (absDiffN (urLoGet urC2P q + rlo) (2 * OFF_UR))
                      (absDiffN (urHiGet urC2P q + rhi) (2 * OFF_UR)) + evi + rerr + 100
        maxN acc' v) k sk acc
  | 0, _, _ => rfl
  | k + 1, sk, acc => by
    unfold listOfFn maxUr6Pairs foldRangeAux
    rw [show 6 * i + sk + 1 = 6 * i + (sk + 1) by omega,
        show ∀ a, a + (evi + rerr + 100) = a + evi + rerr + 100 by intro a; omega]
    exact maxUr6Pairs_eq_foldRange rlo rhi evi rerr urC2P i k (sk + 1) _

private theorem list_drop_head_eq (xs : List ℕ) (i : ℕ) :
    (match xs.drop i with | r :: _ => r | [] => 0) = listGetDGen 0 xs i := by
  induction xs generalizing i with
  | nil => cases i <;> simp [listGetDGen]
  | cons x rest ih => cases i with | zero => simp [listGetDGen] | succ i' => simpa [listGetDGen] using ih i'

private theorem list_drop_tail_eq (xs : List ℕ) (i : ℕ) :
    (match xs.drop i with | _ :: t => t | [] => []) = xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => cases i <;> simp
  | cons x rest ih => cases i with | zero => simp | succ i' => simpa using ih i'

private theorem list_drop_match_eq {α : Type} (xs : List ℕ) (i : ℕ) (f : ℕ → List ℕ → α) :
    (match xs.drop i with | r :: t => f r t | [] => f 0 []) =
    f (listGetDGen 0 xs i) (xs.drop (i + 1)) := by
  cases h : xs.drop i with
  | nil =>
    have h1 : listGetDGen 0 xs i = 0 := by rw [← list_drop_head_eq, h]
    have h2 : xs.drop (i + 1) = [] := by rw [← list_drop_tail_eq, h]
    rw [h1, h2]
  | cons r t =>
    have h1 : listGetDGen 0 xs i = r := by rw [← list_drop_head_eq, h]
    have h2 : xs.drop (i + 1) = t := by rw [← list_drop_tail_eq, h]
    rw [h1, h2]

private theorem buildBTotListZ_word_eq
    (rRowT : BTree ℕ) (urC2P uraP eaP evP : ℕ) (ev_i i : ℕ)
    (hokU : ∀ u < 118, uraOkGet uraP u = true)
    (hev_get : getPacked40 evP i = ev_i) :
    (let r6 := bTotDotFold (BTree.get 7 rRowT i) uraP eaP
     let (rlo_sh, okL) := signedDivFloorSh r6.1 r6.2.1 1000
     let (rhi_sh, okH) := signedDivCeilSh r6.2.2.1 r6.2.2.2.1 1000
     let rerr := divCeilN r6.2.2.2.2.1 1000
     let bt := maxUr6Pairs rlo_sh rhi_sh (ev_i + rerr + 100)
       (listOfFn (fun k => (urLoGet urC2P k, urHiGet urC2P k)) 6 (6 * i)).reverse 0
     let okF := okL && okH && Nat.ble bt 1000000000000
     minN bt 1000000000000 + ((match okF with | true => 1 | false => 0) <<< 42)) =
    packBTotVal rRowT urC2P uraP eaP evP i := by
  rw [packBTotVal_eq_dotFold]
  have hok6 : (bTotDotFold (BTree.get 7 rRowT i) uraP eaP).2.2.2.2.2 = true :=
    bTotDotList_okU (BTree.get 7 rRowT i) uraP eaP hokU 118 0 0 0 0 0 0 rfl
  rcases hr6 : bTotDotFold (BTree.get 7 rRowT i) uraP eaP with ⟨lp, ln, hp, hn, rerr_num, okU⟩
  rw [hr6] at hok6
  dsimp only [] at hok6 ⊢
  rw [hok6]
  simp only [Bool.true_and]
  rcases signedDivFloorSh lp ln 1000 with ⟨rlo_sh, okL⟩
  rcases signedDivCeilSh hp hn 1000 with ⟨rhi_sh, okH⟩
  dsimp only []
  rw [hev_get, maxUr6Pairs_rev]
  have hm := maxUr6Pairs_eq_foldRange rlo_sh rhi_sh ev_i (divCeilN rerr_num 1000) urC2P i 6 0 0
  simp only [Nat.add_zero] at hm
  rw [hm]

private theorem bTotDotList_eq_fold (rRow uraP eaP : ℕ)
    (hokU : ∀ u < 118, uraOkGet uraP u = true) :
    bTotDotList rRow
      (listOfFn (fun j => (uraLoGet uraP j, uraHiGet uraP j, getPacked40 eaP j)) 118 0)
      0 0 0 0 0 =
    let r6 := bTotDotFold rRow uraP eaP
    (r6.1, r6.2.1, r6.2.2.1, r6.2.2.2.1, r6.2.2.2.2.1) := by
  have hd := bTotDotList_eq rRow uraP eaP hokU 118 0 0 0 0 0 0 rfl
  simp only [Nat.mul_zero, Nat.shiftRight_zero] at hd
  exact hd

attribute [local irreducible] bTotDotFold

private theorem buildBTotListZ_spec_gen
    (uraEaList : List (ℕ × ℕ × ℕ)) (R_rows : List ℕ)
    (rRowT : BTree ℕ) (urC2P uraP eaP evP : ℕ) (evFn : ℕ → ℕ)
    (huraEa : uraEaList = listOfFn (fun u => (uraLoGet uraP u, uraHiGet uraP u, getPacked40 eaP u)) 118 0)
    (hR_get_fn : ∀ i < 118, listGetDGen 0 R_rows i = BTree.get 7 rRowT i)
    (hokU : ∀ u < 118, uraOkGet uraP u = true)
    (hev_get_fn : ∀ i < 118, getPacked40 evP i = evFn i) :
    ∀ (iRem i : ℕ) (acc : List ℕ), i + iRem = 118 →
      buildBTotListZ uraEaList iRem (R_rows.drop i)
        (listOfFn evFn iRem i)
        (listOfFn (fun u => (listOfFn (fun k => (urLoGet urC2P k, urHiGet urC2P k)) 6 (6 * u)).reverse) iRem i)
        acc =
      acc.reverse ++ listOfFn (packBTotVal rRowT urC2P uraP eaP evP) iRem i := by
  intro iRem
  induction iRem with
  | zero =>
    intro i acc _
    unfold buildBTotListZ listOfFn; simp
  | succ iRem ih =>
    intro i acc hi
    unfold buildBTotListZ
    rw [show listOfFn (packBTotVal rRowT urC2P uraP eaP evP) (iRem + 1) i =
        packBTotVal rRowT urC2P uraP eaP evP i ::
        listOfFn (packBTotVal rRowT urC2P uraP eaP evP) iRem (i + 1) from rfl]
    rw [show listOfFn evFn (iRem + 1) i = evFn i :: listOfFn evFn iRem (i + 1) from rfl]
    rw [show listOfFn (fun u => (listOfFn (fun k => (urLoGet urC2P k, urHiGet urC2P k)) 6 (6 * u)).reverse) (iRem + 1) i =
        (listOfFn (fun k => (urLoGet urC2P k, urHiGet urC2P k)) 6 (6 * i)).reverse ::
        listOfFn (fun u => (listOfFn (fun k => (urLoGet urC2P k, urHiGet urC2P k)) 6 (6 * u)).reverse) iRem (i + 1) from rfl]
    have hR_get := hR_get_fn i (by omega)
    have hdot : bTotDotList (BTree.get 7 rRowT i) uraEaList 0 0 0 0 0 =
        let r6 := bTotDotFold (BTree.get 7 rRowT i) uraP eaP
        (r6.1, r6.2.1, r6.2.2.1, r6.2.2.2.1, r6.2.2.2.2.1) := by
      rw [huraEa]
      exact bTotDotList_eq_fold (BTree.get 7 rRowT i) uraP eaP hokU
    have hstep : ∀ (rRow : ℕ) (rRest : List ℕ),
        rRow = BTree.get 7 rRowT i → rRest = R_rows.drop (i + 1) →
        (match bTotDotList rRow uraEaList 0 0 0 0 0 with
         | (lp, ln, hp, hn, rerr_num) =>
           let (rlo_sh, okL) := signedDivFloorSh lp ln 1000
           let (rhi_sh, okH) := signedDivCeilSh hp hn 1000
           withNat (divCeilN rerr_num 1000) fun rerr =>
           withNat (maxUr6Pairs rlo_sh rhi_sh (evFn i + rerr + 100)
             (listOfFn (fun k => (urLoGet urC2P k, urHiGet urC2P k)) 6 (6 * i)).reverse 0) fun bt =>
           let okF := okL && okH && Nat.ble bt 1000000000000
           withNat (minN bt 1000000000000 + ((match okF with | true => 1 | false => 0) <<< 42)) fun w =>
           buildBTotListZ uraEaList iRem rRest
             (listOfFn evFn iRem (i + 1))
             (listOfFn (fun u => (listOfFn (fun k => (urLoGet urC2P k, urHiGet urC2P k)) 6 (6 * u)).reverse) iRem (i + 1))
             (w :: acc)) =
        acc.reverse ++ (packBTotVal rRowT urC2P uraP eaP evP i ::
          listOfFn (packBTotVal rRowT urC2P uraP eaP evP) iRem (i + 1)) := by
      intro rRow rRest hrRow hrRest
      subst hrRow hrRest
      rw [hdot]
      simp only [withNat_eq]
      rw [ih (i + 1) _ (by omega)]
      have hw := buildBTotListZ_word_eq rRowT urC2P uraP eaP evP (evFn i) i hokU (hev_get_fn i (by omega))
      dsimp only [] at hw
      rw [hw]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hR_drop := list_drop_head_eq R_rows i
    have hRt_drop := list_drop_tail_eq R_rows i
    cases hd : R_rows.drop i with
    | nil =>
      rw [hd] at hR_drop hRt_drop; dsimp only [] at hR_drop hRt_drop
      exact hstep 0 [] (hR_drop.trans hR_get) hRt_drop
    | cons rHead rTail =>
      rw [hd] at hR_drop hRt_drop; dsimp only [] at hR_drop hRt_drop
      exact hstep rHead rTail (hR_drop.trans hR_get) hRt_drop

private theorem buildBTotListZ_spec (c : CellCert) (aLoW aHiW pInfoW s3W btW resW : ℕ)
    (hBasic : checkBasic c (mkBrMRowT c) (mkFRowT c) (mkRRowT c) = true)
    (haLo_lt : aLoW < 2 ^ (20 * 708))
    (hAB : checkABounds aLoW aHiW = true)
    (hbt : btW = mkBtP c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW s3W)
    (hokU : ∀ u < 118, uraOkGet (mkUraP btW resW (mkUrC2P c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW btW resW)) u = true) :
    let urC2P := mkUrC2P c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW btW resW
    let uraP := mkUraP btW resW urC2P
    let eaFP := mkEaFP c.tL_num c.tR_num (mkBrMRowT c) aHiW pInfoW btW mkErrQP
    let eaP := mkEaP eaFP
    let evP := mkEvP c.tL_num c.tR_num (mkBrMRowT c) aLoW pInfoW btW mkErrQP
    ∀ (iRem i : ℕ) (acc : List ℕ), i + iRem = 118 →
      buildBTotListZ
        (listOfFn (fun u => (uraLoGet uraP u, uraHiGet uraP u, getPacked40 eaP u)) 118 0)
        iRem (c.R_rows.drop i)
        (listOfFn (evVal c.tL_num c.tR_num (mkBrMRowT c) aLoW pInfoW btW mkErrQP) iRem i)
        (listOfFn (fun u => (listOfFn (fun k => (urLoGet urC2P k, urHiGet urC2P k)) 6 (6 * u)).reverse) iRem i)
        acc =
      acc.reverse ++ listOfFn (packBTotVal (mkRRowT c) urC2P uraP eaP evP) iRem i := by
  intro urC2P uraP eaFP eaP evP
  exact buildBTotListZ_spec_gen
    (listOfFn (fun u => (uraLoGet uraP u, uraHiGet uraP u, getPacked40 eaP u)) 118 0)
    c.R_rows (mkRRowT c) urC2P uraP eaP evP
    (evVal c.tL_num c.tR_num (mkBrMRowT c) aLoW pInfoW btW mkErrQP)
    rfl
    (fun i hi => by unfold mkRRowT; exact (btreeOfListFast_get 0 7 c.R_rows i (by omega)).symm)
    hokU
    (fun i hi => by
      unfold getPacked40 evP mkEvP; rw [mask40_eq]
      exact getPacked_packStrictDC 40 118 7 _
        (fun u hu => by rw [hbt]; exact evVal_lt c aLoW aHiW pInfoW s3W hBasic haLo_lt hAB u hu)
        (by omega) i hi)

private theorem checkV6Z_3b_ok (c : CellCert) (aLoW aHiW pInfoW s3W btW resW bTotW : ℕ)
    (hBasic : checkBasic c (mkBrMRowT c) (mkFRowT c) (mkRRowT c) = true)
    (haLo_lt : aLoW < 2 ^ (20 * 708))
    (hAB : checkABounds aLoW aHiW = true)
    (hbt : btW = mkBtP c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW s3W)
    (h : checkV6Z_3b c aLoW aHiW pInfoW btW resW bTotW = true) :
    let urC2P := mkUrC2P c.tL_num c.tR_num (mkBrMRowT c) aLoW aHiW pInfoW btW resW
    let uraP := mkUraP btW resW urC2P
    let eaFP := mkEaFP c.tL_num c.tR_num (mkBrMRowT c) aHiW pInfoW btW mkErrQP
    let eaP := mkEaP eaFP
    let evP := mkEvP c.tL_num c.tR_num (mkBrMRowT c) aLoW pInfoW btW mkErrQP
    checkC2Bounds urC2P = true ∧
    checkEaFBounds eaFP = true ∧
    bTotW = mkBTotP (mkRRowT c) urC2P uraP eaP evP := by
  unfold checkV6Z_3b at h
  rw [withNat_eq, mkErrQPS_eq] at h
  dsimp only [] at h
  rcases hrows : buildUrUraEaEvRows c.tL_num c.tR_num
      (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3) resW mkErrQP 118 0
      aLoW aHiW pInfoW btW resW mkErrQP
      (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3) [] [] [] with
    ⟨okR, uraEaL, evL, ur6L⟩
  rw [hrows] at h
  cases okR
  · exact Bool.noConfusion h
  · dsimp only [] at h
    have hrows' : buildUrUraEaEvRows c.tL_num c.tR_num
        (getBrRow4 c.brM_rows 1) (getBrRow4 c.brM_rows 2) (getBrRow4 c.brM_rows 3) resW mkErrQP 118 (6 * 0)
        (aLoW >>> (20 * (6 * 0))) (aHiW >>> (20 * (6 * 0))) (pInfoW >>> (40 * (6 * 0)))
        (btW >>> (128 * (6 * 0))) (resW >>> (130 * (6 * 0))) (mkErrQP >>> (30 * (6 * 0)))
        (getBrRow4 c.brM_rows 1 >>> (20 * (6 * 0))) (getBrRow4 c.brM_rows 2 >>> (20 * (6 * 0)))
        (getBrRow4 c.brM_rows 3 >>> (20 * (6 * 0))) [] [] [] =
        (true, uraEaL, evL, ur6L) := by
      simpa only [Nat.mul_zero, Nat.shiftRight_zero] using hrows
    have hspec := buildUrUraEaEvRows_spec c aLoW aHiW pInfoW btW resW 118 0 [] [] [] uraEaL evL ur6L (by omega) hrows'
    simp only [Nat.mul_zero, Nat.zero_add, List.reverse_nil, List.nil_append] at hspec
    rcases hspec with ⟨h_ok708, h_okU, h_uraEaL, h_evL, h_ur6L⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold checkC2Bounds allRange
      exact allRangeAux_of_forall _ 708 0 fun k _ hk => (h_ok708 k (Nat.zero_le _) (by omega)).1
    · unfold checkEaFBounds allRange
      exact allRangeAux_of_forall _ 708 0 fun k _ hk => (h_ok708 k (Nat.zero_le _) (by omega)).2
    · have hbtot := buildBTotListZ_spec c aLoW aHiW pInfoW s3W btW resW hBasic haLo_lt hAB hbt
        (fun u hu => h_okU u (Nat.zero_le _) hu) 118 0 [] rfl
      simp only [List.drop_zero, List.reverse_nil, List.nil_append] at hbtot
      have heq := (Nat.eq_of_beq_eq_true h).symm
      rw [heq, h_uraEaL, h_evL, h_ur6L, hbtot, packListDC_eq_packStrictDC]
      rfl

/-! ##### Slice Q4 (`checkV6Z_4_NumR_ok`) -/

private theorem sumRangeN_6_getPacked20_lt (aW i : ℕ) :
    sumRangeN 6 (fun sk => getPacked20 aW (6 * i + sk)) < 2 ^ 24 := by
  have hle : ∀ k, getPacked20 aW k < 2 ^ 20 := getPacked20_lt aW
  simp only [sumRangeN, sumRangeNAux, Nat.zero_add]
  have h0 := hle (6 * i + 0)
  have h1 := hle (6 * i + 1)
  have h2 := hle (6 * i + (1 + 1))
  have h3 := hle (6 * i + (1 + 1 + 1))
  have h4 := hle (6 * i + (1 + 1 + 1 + 1))
  have h5 := hle (6 * i + (1 + 1 + 1 + 1 + 1))
  omega

private theorem sumRangeN_6_getPacked20_eq (aW i : ℕ) :
    sumRangeN 6 (fun sk => getPacked20 aW (6 * i + sk)) =
    Nat.land (aW >>> (120 * i)) MASK20 + Nat.land ((aW >>> (120 * i)) >>> 20) MASK20 +
    Nat.land ((aW >>> (120 * i)) >>> 40) MASK20 + Nat.land ((aW >>> (120 * i)) >>> 60) MASK20 +
    Nat.land ((aW >>> (120 * i)) >>> 80) MASK20 + Nat.land ((aW >>> (120 * i)) >>> 100) MASK20 := by
  simp only [sumRangeN, sumRangeNAux, getPacked20, Nat.zero_add, shr_add_eq]
  rw [show 20 * (6 * i + 0) = 120 * i by omega,
      show 20 * (6 * i + 1) = 120 * i + 20 by omega,
      show 20 * (6 * i + (1 + 1)) = 120 * i + 40 by omega,
      show 20 * (6 * i + (1 + 1 + 1)) = 120 * i + 60 by omega,
      show 20 * (6 * i + (1 + 1 + 1 + 1)) = 120 * i + 80 by omega,
      show 20 * (6 * i + (1 + 1 + 1 + 1 + 1)) = 120 * i + 100 by omega]

private theorem getPacked24_mkALoSP (aLoW i : ℕ) (hi : i < 118) :
    getPacked24 (mkALoSP aLoW) i = sumRangeN 6 (fun sk => getPacked20 aLoW (6 * i + sk)) := by
  unfold getPacked24 mkALoSP; rw [mask24_eq]
  exact getPacked_packStrictDC 24 118 7 _ (fun k _ => sumRangeN_6_getPacked20_lt aLoW k) (by omega) i hi

private theorem getPacked24_mkAHiSP (aHiW i : ℕ) (hi : i < 118) :
    getPacked24 (mkAHiSP aHiW) i = sumRangeN 6 (fun sk => getPacked20 aHiW (6 * i + sk)) := by
  unfold getPacked24 mkAHiSP; rw [mask24_eq]
  exact getPacked_packStrictDC 24 118 7 _ (fun k _ => sumRangeN_6_getPacked20_lt aHiW k) (by omega) i hi

private theorem aMid2_val_lt (aLoW aHiW u : ℕ) (hu : u < 118) :
    getPacked24 (mkALoSP aLoW) u + getPacked24 (mkAHiSP aHiW) u < 2 ^ 24 := by
  rw [getPacked24_mkALoSP aLoW u hu, getPacked24_mkAHiSP aHiW u hu]
  simp only [sumRangeN, sumRangeNAux, Nat.zero_add]
  have hl0 := getPacked20_lt aLoW (6 * u + 0); have hl1 := getPacked20_lt aLoW (6 * u + 1)
  have hl2 := getPacked20_lt aLoW (6 * u + (1 + 1)); have hl3 := getPacked20_lt aLoW (6 * u + (1 + 1 + 1))
  have hl4 := getPacked20_lt aLoW (6 * u + (1 + 1 + 1 + 1)); have hl5 := getPacked20_lt aLoW (6 * u + (1 + 1 + 1 + 1 + 1))
  have hh0 := getPacked20_lt aHiW (6 * u + 0); have hh1 := getPacked20_lt aHiW (6 * u + 1)
  have hh2 := getPacked20_lt aHiW (6 * u + (1 + 1)); have hh3 := getPacked20_lt aHiW (6 * u + (1 + 1 + 1))
  have hh4 := getPacked20_lt aHiW (6 * u + (1 + 1 + 1 + 1)); have hh5 := getPacked20_lt aHiW (6 * u + (1 + 1 + 1 + 1 + 1))
  omega

private theorem getPacked44_mkAHiZP (aHiW z_packed j : ℕ) (hj : j < 118) :
    getPacked44 (mkAHiZP (mkAHiSP aHiW) z_packed) j =
    getPacked24 (mkAHiSP aHiW) j * getPacked20 z_packed j := by
  unfold getPacked44 mkAHiZP; rw [mask44_eq]
  refine getPacked_packStrictDC 44 118 7 _ (fun k hk => ?_) (by omega) j hj
  have h1 : getPacked24 (mkAHiSP aHiW) k < 2 ^ 24 := by
    rw [getPacked24_mkAHiSP aHiW k hk]; exact sumRangeN_6_getPacked20_lt aHiW k
  have h2 : getPacked20 z_packed k < 2 ^ 20 := getPacked20_lt z_packed k
  have h3 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  rw [← Nat.pow_add] at h3; exact h3

private theorem btree_ofFn_get {α : Type} (f : ℕ → α) :
    ∀ (d base i : ℕ), i < 2 ^ d → BTree.get d (BTree.ofFn f d base) i = f (base + i)
  | 0, base, i, hi => by
    have : i = 0 := by omega
    subst this; simp [BTree.ofFn, BTree.get]
  | d + 1, base, i, hi => by
    unfold BTree.ofFn BTree.get
    dsimp only []
    rw [one_shiftLeft_eq_pow]
    by_cases hlt : i < 2 ^ d
    · simp only [hlt, ↓reduceIte]; exact btree_ofFn_get f d base i hlt
    · simp only [hlt, ↓reduceIte]
      have hi2 : i - 2 ^ d < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        omega
      rw [btree_ofFn_get f d (base + 2 ^ d) (i - 2 ^ d) hi2,
          show base + 2 ^ d + (i - 2 ^ d) = base + i by omega]

private theorem buildNumRSetup_spec (c : CellCert) (aLoW aHiW : ℕ) :
    let aLoSP := mkALoSP aLoW
    let aHiSP := mkAHiSP aHiW
    let aHiZP := mkAHiZP aHiSP c.z_packed
    let aMid2P := packStrictDC 24 118 (fun u => getPacked24 aLoSP u + getPacked24 aHiSP u) 7 0
    let fRow64AT := BTree.ofFn (fun u =>
      match Nat.ble 118 u with
      | true => 0
      | false =>
        let fRow := BTree.get 7 (mkFRowT c) u
        packStrictDC 64 118 (fun j => getPacked18 fRow j) 7 0 * getPacked24 aMid2P u) 7 0
    ∀ (rem u totSum sumF64 : ℕ) (f64AAcc aMidAcc aHiZAcc : List ℕ), u + rem = 118 →
      buildNumRSetup rem (aLoW >>> (120 * u)) (aHiW >>> (120 * u)) (c.z_packed >>> (20 * u))
        (c.F_rows.drop u) totSum sumF64 f64AAcc aMidAcc aHiZAcc =
      (2500000000 * sumRangeNAux (fun k => getPacked24 aMid2P k) rem u totSum,
       sumRangeNAux (fun k => BTree.get 7 fRow64AT k) rem u sumF64,
       f64AAcc.reverse ++ listOfFn (fun k => BTree.get 7 fRow64AT k) rem u,
       aMidAcc.reverse ++ listOfFn (fun k => getPacked24 aMid2P k) rem u,
       aHiZAcc.reverse ++ listOfFn (fun k => getPacked44 aHiZP k) rem u) := by
  intro aLoSP aHiSP aHiZP aMid2P fRow64AT rem
  induction rem with
  | zero =>
    intro u totSum sumF64 f64AAcc aMidAcc aHiZAcc _
    unfold buildNumRSetup sumRangeNAux listOfFn; simp
  | succ rem ih =>
    intro u totSum sumF64 f64AAcc aMidAcc aHiZAcc hu
    unfold buildNumRSetup sumRangeNAux listOfFn
    have hF_get : listGetDGen 0 c.F_rows u = BTree.get 7 (mkFRowT c) u := by
      unfold mkFRowT; exact (btreeOfListFast_get 0 7 c.F_rows u (by omega)).symm
    have hlo : Nat.land (aLoW >>> (120 * u)) MASK20 + Nat.land ((aLoW >>> (120 * u)) >>> 20) MASK20 +
        Nat.land ((aLoW >>> (120 * u)) >>> 40) MASK20 + Nat.land ((aLoW >>> (120 * u)) >>> 60) MASK20 +
        Nat.land ((aLoW >>> (120 * u)) >>> 80) MASK20 + Nat.land ((aLoW >>> (120 * u)) >>> 100) MASK20 =
        getPacked24 aLoSP u := by
      rw [getPacked24_mkALoSP aLoW u (by omega), sumRangeN_6_getPacked20_eq]
    have hhi : Nat.land (aHiW >>> (120 * u)) MASK20 + Nat.land ((aHiW >>> (120 * u)) >>> 20) MASK20 +
        Nat.land ((aHiW >>> (120 * u)) >>> 40) MASK20 + Nat.land ((aHiW >>> (120 * u)) >>> 60) MASK20 +
        Nat.land ((aHiW >>> (120 * u)) >>> 80) MASK20 + Nat.land ((aHiW >>> (120 * u)) >>> 100) MASK20 =
        getPacked24 aHiSP u := by
      rw [getPacked24_mkAHiSP aHiW u (by omega), sumRangeN_6_getPacked20_eq]
    have hmid : getPacked24 aLoSP u + getPacked24 aHiSP u = getPacked24 aMid2P u := by
      have hg := getPacked_packStrictDC 24 118 7
        (fun k => getPacked24 aLoSP k + getPacked24 aHiSP k)
        (fun k hk => aMid2_val_lt aLoW aHiW k hk) (by omega) u (by omega)
      change getPacked24 aLoSP u + getPacked24 aHiSP u = Nat.land (aMid2P >>> (24 * u)) MASK24
      rw [mask24_eq]; exact hg.symm
    have haz : getPacked24 aHiSP u * Nat.land (c.z_packed >>> (20 * u)) MASK20 = getPacked44 aHiZP u := by
      rw [getPacked44_mkAHiZP aHiW c.z_packed u (by omega)]; rfl
    have hf64 : (packListDC 64 7 (unpackRow18RawRev 118 (BTree.get 7 (mkFRowT c) u) []).reverse).1 * getPacked24 aMid2P u =
        BTree.get 7 fRow64AT u := by
      have hunp := unpackRow18RawRev_eq 118 (BTree.get 7 (mkFRowT c) u) 0 []
      simp only [Nat.mul_zero, Nat.shiftRight_zero, List.append_nil] at hunp
      rw [hunp, List.reverse_reverse, packListDC_eq_packStrictDC]
      unfold fRow64AT
      rw [btree_ofFn_get _ 7 0 u (by omega), Nat.zero_add]
      have hnb : Nat.ble 118 u = false := by
        cases h : Nat.ble 118 u
        · rfl
        · have := Nat.le_of_ble_eq_true h; omega
      rw [hnb]
    have hF_drop := list_drop_head_eq c.F_rows u
    have hFt_drop := list_drop_tail_eq c.F_rows u
    cases hd : c.F_rows.drop u <;> rw [hd] at hF_drop hFt_drop <;> dsimp only [] at hF_drop hFt_drop ⊢
    · repeat rw [withNat_eq]
      rw [show BTree.get 7 (mkFRowT c) u = 0 by rw [← hF_get, ← hF_drop]] at hf64
      rw [shr_step aLoW 120 u, shr_step aHiW 120 u, shr_step c.z_packed 20 u,
          hlo, hhi, hmid, haz, hf64, hFt_drop, ih (u + 1) _ _ _ _ _ (by omega)]
      simp [List.reverse_cons, List.append_assoc]
    · repeat rw [withNat_eq]
      rw [show BTree.get 7 (mkFRowT c) u = _ by rw [← hF_get, ← hF_drop]] at hf64
      rw [shr_step aLoW 120 u, shr_step aHiW 120 u, shr_step c.z_packed 20 u,
          hlo, hhi, hmid, haz, hf64, hFt_drop, ih (u + 1) _ _ _ _ _ (by omega)]
      simp [List.reverse_cons, List.append_assoc]

private theorem unpackSF50List_eq (sumF64A : ℕ) :
    let SF50P := packStrictDC 80 118 (fun j => 50000 * Nat.land (sumF64A >>> (64 * j)) MASK_MAT) 7 0
    ∀ (k j : ℕ) (acc : List ℕ), j + k = 118 →
      unpackSF50List k (sumF64A >>> (64 * j)) acc =
      acc.reverse ++ listOfFn (fun u => getPacked80 SF50P u) k j := by
  intro SF50P k
  induction k with
  | zero => intro j acc _; unfold unpackSF50List listOfFn; simp
  | succ k ih =>
    intro j acc hj
    unfold unpackSF50List listOfFn
    rw [withNat_eq, shr_step sumF64A 64 j, ih (j + 1) _ (by omega)]
    have hsf_lt : ∀ u < 118, 50000 * Nat.land (sumF64A >>> (64 * u)) MASK_MAT < 2 ^ 80 := by
      intro u _
      have hm : Nat.land (sumF64A >>> (64 * u)) MASK_MAT < 2 ^ 64 := by
        rw [maskMat_eq]; exact land_lt_two_pow _ 64
      have h5 : (50000 : ℕ) < 2 ^ 16 := by omega
      have hmul := Nat.mul_lt_mul_of_lt_of_lt h5 hm
      rw [← Nat.pow_add] at hmul; exact hmul
    have hget : getPacked80 SF50P j = 50000 * Nat.land (sumF64A >>> (64 * j)) MASK_MAT := by
      unfold getPacked80 SF50P; rw [mask80_eq]
      exact getPacked_packStrictDC 80 118 7 _ hsf_lt (by omega) j (by omega)
    rw [← hget]
    simp [List.reverse_cons, List.append_assoc]

private theorem numRDotRow_eq (rowR : ℕ) (f1 f2 : ℕ → ℕ) :
    ∀ (k u dotAcc srAcc : ℕ),
      numRDotRow (rowR >>> (18 * u)) (listOfFn f1 k u) (listOfFn f2 k u) dotAcc srAcc =
      (sumRangeNAux (fun j => f1 j * getPacked18 rowR j) k u dotAcc,
       50000 * sumRangeNAux (fun j => getPacked18 rowR j * f2 j) k u srAcc)
  | 0, _, _, _ => rfl
  | k + 1, u, dotAcc, srAcc => by
    unfold listOfFn numRDotRow sumRangeNAux
    repeat rw [withNat_eq]
    rw [shr_step rowR 18 u]
    exact numRDotRow_eq rowR f1 f2 k (u + 1) _ _

private theorem numRSumRow_eq (totA25 SR50 dotRow64 rowR rowF : ℕ) (sf50 az : ℕ → ℕ) :
    ∀ (k j acc : ℕ),
      numRSumRow totA25 SR50 (dotRow64 >>> (64 * j)) (rowR >>> (18 * j)) (rowF >>> (18 * j))
        (listOfFn sf50 k j) (listOfFn az k j) acc =
      sumRangeNAux (fun u =>
        let dot_nat := Nat.land (dotRow64 >>> (64 * u)) MASK_MAT
        let r_sh := getPacked18 rowR u
        let f_sh := getPacked18 rowF u
        let pos := dot_nat + totA25 + (r_sh + f_sh) * 24000000000
        let neg := SR50 + sf50 u + 2400000000000000
        let eq_ij := (absDiffN pos neg + 23999999) / 24000000
        eq_ij * az u) k j acc
  | 0, _, _ => rfl
  | k + 1, j, acc => by
    unfold listOfFn numRSumRow sumRangeNAux
    rw [withNat_eq, shr_step dotRow64 64 j, shr_step rowR 18 j, shr_step rowF 18 j]
    exact numRSumRow_eq totA25 SR50 dotRow64 rowR rowF sf50 az k (j + 1) _

private theorem buildNumRRows_spec (c : CellCert) (totA25 : ℕ) (f64A aMid sf50 aHiZ : ℕ → ℕ) :
    ∀ (iRem i : ℕ) (acc : List ℕ), i + iRem = 118 →
      buildNumRRows totA25 (listOfFn f64A 118 0) (listOfFn aMid 118 0)
        (listOfFn sf50 118 0) (listOfFn aHiZ 118 0) iRem (c.R_rows.drop i) (c.F_rows.drop i) acc =
      acc.reverse ++ listOfFn (fun u =>
        let rowR := BTree.get 7 (mkRRowT c) u
        let rowF := BTree.get 7 (mkFRowT c) u
        let dotRow64 := sumRangeN 118 (fun k => f64A k * getPacked18 rowR k)
        let SR50 := 50000 * sumRangeN 118 (fun k => getPacked18 rowR k * aMid k)
        sumRangeN 118 (fun j =>
          let dot_nat := Nat.land (dotRow64 >>> (64 * j)) MASK_MAT
          let r_sh := getPacked18 rowR j
          let f_sh := getPacked18 rowF j
          let pos := dot_nat + totA25 + (r_sh + f_sh) * 24000000000
          let neg := SR50 + sf50 j + 2400000000000000
          let eq_ij := (absDiffN pos neg + 23999999) / 24000000
          eq_ij * aHiZ j)) iRem i
  | 0, _, acc, _ => by unfold buildNumRRows listOfFn; simp
  | iRem + 1, i, acc, hi => by
    unfold buildNumRRows
    rw [show listOfFn (fun u =>
        let rowR := BTree.get 7 (mkRRowT c) u
        let rowF := BTree.get 7 (mkFRowT c) u
        let dotRow64 := sumRangeN 118 (fun k => f64A k * getPacked18 rowR k)
        let SR50 := 50000 * sumRangeN 118 (fun k => getPacked18 rowR k * aMid k)
        sumRangeN 118 (fun j =>
          let dot_nat := Nat.land (dotRow64 >>> (64 * j)) MASK_MAT
          let r_sh := getPacked18 rowR j
          let f_sh := getPacked18 rowF j
          let pos := dot_nat + totA25 + (r_sh + f_sh) * 24000000000
          let neg := SR50 + sf50 j + 2400000000000000
          let eq_ij := (absDiffN pos neg + 23999999) / 24000000
          eq_ij * aHiZ j)) (iRem + 1) i = _ :: _ from rfl]
    have hR_hd : (match c.R_rows.drop i with | r :: _ => r | [] => 0) = BTree.get 7 (mkRRowT c) i := by
      rw [list_drop_head_eq]; unfold mkRRowT; exact (btreeOfListFast_get 0 7 c.R_rows i (by omega)).symm
    have hF_hd : (match c.F_rows.drop i with | f :: _ => f | [] => 0) = BTree.get 7 (mkFRowT c) i := by
      rw [list_drop_head_eq]; unfold mkFRowT; exact (btreeOfListFast_get 0 7 c.F_rows i (by omega)).symm
    have hR_tl := list_drop_tail_eq c.R_rows i
    have hF_tl := list_drop_tail_eq c.F_rows i
    have hdot := numRDotRow_eq (BTree.get 7 (mkRRowT c) i) f64A aMid 118 0 0 0
    simp only [Nat.mul_zero, Nat.shiftRight_zero] at hdot
    have hsum := numRSumRow_eq totA25
      (50000 * sumRangeNAux (fun j => getPacked18 (BTree.get 7 (mkRRowT c) i) j * aMid j) 118 0 0)
      (sumRangeNAux (fun j => f64A j * getPacked18 (BTree.get 7 (mkRRowT c) i) j) 118 0 0)
      (BTree.get 7 (mkRRowT c) i) (BTree.get 7 (mkFRowT c) i) sf50 aHiZ 118 0 0
    simp only [Nat.mul_zero, Nat.shiftRight_zero] at hsum
    have hstep_rf : ∀ (rRow fRow : ℕ) (rRest fRest : List ℕ),
        rRow = BTree.get 7 (mkRRowT c) i → fRow = BTree.get 7 (mkFRowT c) i →
        rRest = c.R_rows.drop (i + 1) → fRest = c.F_rows.drop (i + 1) →
        (let dr := numRDotRow rRow (listOfFn f64A 118 0) (listOfFn aMid 118 0) 0 0
         withNat (numRSumRow totA25 dr.2 dr.1 rRow fRow (listOfFn sf50 118 0) (listOfFn aHiZ 118 0) 0) fun nr =>
           buildNumRRows totA25 (listOfFn f64A 118 0) (listOfFn aMid 118 0)
             (listOfFn sf50 118 0) (listOfFn aHiZ 118 0) iRem rRest fRest (nr :: acc)) =
        acc.reverse ++
          ((let rowR := BTree.get 7 (mkRRowT c) i
            let rowF := BTree.get 7 (mkFRowT c) i
            let dotRow64 := sumRangeN 118 (fun k => f64A k * getPacked18 rowR k)
            let SR50 := 50000 * sumRangeN 118 (fun k => getPacked18 rowR k * aMid k)
            sumRangeN 118 (fun j =>
              let dot_nat := Nat.land (dotRow64 >>> (64 * j)) MASK_MAT
              let r_sh := getPacked18 rowR j
              let f_sh := getPacked18 rowF j
              let pos := dot_nat + totA25 + (r_sh + f_sh) * 24000000000
              let neg := SR50 + sf50 j + 2400000000000000
              let eq_ij := (absDiffN pos neg + 23999999) / 24000000
              eq_ij * aHiZ j)) ::
           listOfFn (fun u =>
             let rowR := BTree.get 7 (mkRRowT c) u
             let rowF := BTree.get 7 (mkFRowT c) u
             let dotRow64 := sumRangeN 118 (fun k => f64A k * getPacked18 rowR k)
             let SR50 := 50000 * sumRangeN 118 (fun k => getPacked18 rowR k * aMid k)
             sumRangeN 118 (fun j =>
               let dot_nat := Nat.land (dotRow64 >>> (64 * j)) MASK_MAT
               let r_sh := getPacked18 rowR j
               let f_sh := getPacked18 rowF j
               let pos := dot_nat + totA25 + (r_sh + f_sh) * 24000000000
               let neg := SR50 + sf50 j + 2400000000000000
               let eq_ij := (absDiffN pos neg + 23999999) / 24000000
               eq_ij * aHiZ j)) iRem (i + 1)) := by
      intro rRow fRow rRest fRest hrRow hfRow hrRest hfRest
      subst hrRow hfRow hrRest hfRest
      dsimp only []
      rw [hdot]; dsimp only [Prod.fst, Prod.snd]
      rw [withNat_eq, hsum, buildNumRRows_spec c totA25 f64A aMid sf50 aHiZ iRem (i + 1) _ (by omega)]
      unfold sumRangeN; simp [List.reverse_cons, List.append_assoc]
    cases hdR : c.R_rows.drop i <;> cases hdF : c.F_rows.drop i <;>
      rw [hdR] at hR_hd hR_tl <;> rw [hdF] at hF_hd hF_tl <;>
      dsimp only [] at hR_hd hF_hd hR_tl hF_tl <;>
      exact hstep_rf _ _ _ _ hR_hd hF_hd hR_tl hF_tl

private theorem checkV6Z_4_NumR_ok (c : CellCert) (aLoW aHiW numRW : ℕ)
    (h : checkV6Z_4_NumR c aLoW aHiW numRW = true) :
    numRW = mkNumRP (mkFRowT c) (mkRRowT c) (mkALoSP aLoW) (mkAHiSP aHiW)
      (mkAHiZP (mkAHiSP aHiW) c.z_packed) := by
  unfold checkV6Z_4_NumR at h
  have hsetup := buildNumRSetup_spec c aLoW aHiW 118 0 0 0 [] [] [] rfl
  simp only [Nat.mul_zero, Nat.shiftRight_zero, List.drop_zero, List.reverse_nil, List.nil_append] at hsetup
  rw [hsetup] at h
  dsimp only [] at h
  have hsf := unpackSF50List_eq
    (sumRangeNAux (fun k => BTree.get 7 (BTree.ofFn (fun u =>
      match Nat.ble 118 u with
      | true => 0
      | false =>
        let fRow := BTree.get 7 (mkFRowT c) u
        packStrictDC 64 118 (fun j => getPacked18 fRow j) 7 0 *
        getPacked24 (packStrictDC 24 118 (fun u => getPacked24 (mkALoSP aLoW) u + getPacked24 (mkAHiSP aHiW) u) 7 0) u) 7 0) k) 118 0 0)
    118 0 [] rfl
  simp only [Nat.mul_zero, Nat.shiftRight_zero, List.reverse_nil, List.nil_append] at hsf
  rw [hsf] at h
  have hrows := buildNumRRows_spec c
    (2500000000 * sumRangeNAux (fun k => getPacked24 (packStrictDC 24 118 (fun u => getPacked24 (mkALoSP aLoW) u + getPacked24 (mkAHiSP aHiW) u) 7 0) k) 118 0 0)
    (fun k => BTree.get 7 (BTree.ofFn (fun u =>
      match Nat.ble 118 u with
      | true => 0
      | false =>
        let fRow := BTree.get 7 (mkFRowT c) u
        packStrictDC 64 118 (fun j => getPacked18 fRow j) 7 0 *
        getPacked24 (packStrictDC 24 118 (fun u => getPacked24 (mkALoSP aLoW) u + getPacked24 (mkAHiSP aHiW) u) 7 0) u) 7 0) k)
    (fun k => getPacked24 (packStrictDC 24 118 (fun u => getPacked24 (mkALoSP aLoW) u + getPacked24 (mkAHiSP aHiW) u) 7 0) k)
    (fun u => getPacked80 (packStrictDC 80 118 (fun j => 50000 * Nat.land
      (sumRangeNAux (fun k => BTree.get 7 (BTree.ofFn (fun u =>
        match Nat.ble 118 u with
        | true => 0
        | false =>
          let fRow := BTree.get 7 (mkFRowT c) u
          packStrictDC 64 118 (fun j => getPacked18 fRow j) 7 0 *
          getPacked24 (packStrictDC 24 118 (fun u => getPacked24 (mkALoSP aLoW) u + getPacked24 (mkAHiSP aHiW) u) 7 0) u) 7 0) k) 118 0 0 >>> (64 * j)) MASK_MAT) 7 0) u)
    (fun k => getPacked44 (mkAHiZP (mkAHiSP aHiW) c.z_packed) k)
    118 0 [] rfl
  simp only [List.drop_zero, List.reverse_nil, List.nil_append] at hrows
  rw [hrows, packListDC_eq_packStrictDC] at h
  exact (Nat.eq_of_beq_eq_true h).symm


/-! ### Q5: Zero-Depth-10-BTree + Windowed H2 + Rolling H2p (`checkV6Z_5_RowBounds_ok`) -/

private theorem ble_false_of_not_le {a b : ℕ} (h : ¬(a ≤ b)) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) h

private theorem le_minN {a b c : ℕ} (ha : c ≤ a) (hb : c ≤ b) : c ≤ minN a b := by
  unfold minN; cases Nat.ble a b <;> omega

private theorem maxN_ge_left (a b : ℕ) : a ≤ maxN a b := by
  unfold maxN
  cases h : Nat.ble a b
  · have := lt_of_ble_false h; dsimp only []; omega
  · dsimp only []; exact Nat.le_of_ble_eq_true h

private theorem maxN_ge_right (a b : ℕ) : b ≤ maxN a b := by
  unfold maxN
  cases h : Nat.ble a b
  · have := lt_of_ble_false h; dsimp only []; omega
  · have := Nat.le_of_ble_eq_true h; dsimp only []; omega

private theorem maxN_le {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) : maxN a b ≤ c := by
  unfold maxN; cases Nat.ble a b <;> omega

private theorem foldRangeAux_add {α : Type} (f : α → ℕ → α) :
    ∀ (a b s : ℕ) (acc : α),
      foldRangeAux f (a + b) s acc =
      foldRangeAux f b (s + a) (foldRangeAux f a s acc)
  | 0, b, s, acc => by simp [foldRangeAux]
  | a + 1, b, s, acc => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show foldRangeAux f (a + b) (s + 1) (f acc s) =
      foldRangeAux f b (s + (a + 1)) (foldRangeAux f a (s + 1) (f acc s))
    rw [foldRangeAux_add f a b (s + 1) (f acc s), show s + 1 + a = s + (a + 1) by omega]

private theorem foldIcc_maxN_split (f : ℕ → ℕ) (lo mid hi init : ℕ)
    (h1 : lo ≤ mid + 1) (h2 : mid ≤ hi) :
    foldIcc lo hi init (fun acc q => maxN acc (f q)) =
    foldIcc (mid + 1) hi (foldIcc lo mid init (fun acc q => maxN acc (f q)))
      (fun acc q => maxN acc (f q)) := by
  unfold foldIcc
  by_cases hle : lo ≤ hi
  · rw [Nat.ble_eq.mpr hle]
    by_cases hm : lo ≤ mid
    · rw [Nat.ble_eq.mpr hm]
      by_cases hh : mid + 1 ≤ hi
      · rw [Nat.ble_eq.mpr hh]
        have hsub : hi + 1 - lo = (mid + 1 - lo) + (hi + 1 - (mid + 1)) := by omega
        rw [hsub, foldRangeAux_add, show lo + (mid + 1 - lo) = mid + 1 by omega]
      · rw [ble_false_of_not_le hh]
        have heq : mid = hi := by omega
        subst heq; rfl
    · rw [ble_false_of_not_le hm]
      have heq : lo = mid + 1 := by omega
      subst heq
      rw [Nat.ble_eq.mpr hle]
  · rw [ble_false_of_not_le hle]
    have hlm : ¬(lo ≤ mid) := by omega
    have hmh : ¬(mid + 1 ≤ hi) := by omega
    rw [ble_false_of_not_le hlm, ble_false_of_not_le hmh]

private theorem foldIcc_maxN_acc (f : ℕ → ℕ) :
    ∀ (k s acc : ℕ),
      foldRangeAux (fun a q => maxN a (f q)) k s acc =
      maxN acc (foldRangeAux (fun a q => maxN a (f q)) k s 0)
  | 0, _, acc => by unfold foldRangeAux; rw [maxN_comm, maxN_zero_left]
  | k + 1, s, acc => by
    unfold foldRangeAux
    rw [foldIcc_maxN_acc f k (s + 1) (maxN acc (f s)),
        foldIcc_maxN_acc f k (s + 1) (maxN 0 (f s)),
        maxN_zero_left, maxN_assoc]

private theorem foldIcc_maxN_merge (f : ℕ → ℕ) (a b c : ℕ) (hab : a ≤ b + 1) (hbc : b ≤ c) :
    maxN (foldIcc a b 0 (fun acc q => maxN acc (f q)))
         (foldIcc (b + 1) c 0 (fun acc q => maxN acc (f q))) =
    foldIcc a c 0 (fun acc q => maxN acc (f q)) := by
  rw [foldIcc_maxN_split f a b c 0 hab hbc]
  unfold foldIcc
  by_cases h1 : b + 1 ≤ c
  · rw [Nat.ble_eq.mpr h1]
    exact (foldIcc_maxN_acc f (c + 1 - (b + 1)) (b + 1) _).symm
  · rw [ble_false_of_not_le h1]
    rw [maxN_comm, maxN_zero_left]

private theorem foldIcc_minN_acc_le (f : ℕ → ℕ) :
    ∀ (k s acc : ℕ), acc ≤ 350001 →
      foldRangeAux (fun a q => minN a (f q)) k s acc =
      minN acc (foldRangeAux (fun a q => minN a (f q)) k s 350001)
  | 0, _, acc, hacc => by unfold foldRangeAux; exact (minN_eq_left hacc).symm
  | k + 1, s, acc, hacc => by
    unfold foldRangeAux
    have h1 : minN acc (f s) ≤ 350001 := Nat.le_trans (minN_le_left _ _) hacc
    have h2 : minN 350001 (f s) ≤ 350001 := minN_le_left _ _
    rw [foldIcc_minN_acc_le f k (s + 1) (minN acc (f s)) h1,
        foldIcc_minN_acc_le f k (s + 1) (minN 350001 (f s)) h2]
    rw [← minN_assoc, ← minN_assoc]
    congr 1
    rw [show minN acc 350001 = acc from minN_eq_left hacc]

private theorem foldIcc_minN_le (f : ℕ → ℕ) :
    ∀ (k s acc : ℕ), acc ≤ 350001 →
      foldRangeAux (fun a q => minN a (f q)) k s acc ≤ 350001
  | 0, _, _, hacc => by simpa [foldRangeAux] using hacc
  | k + 1, s, acc, hacc => by
    unfold foldRangeAux
    exact foldIcc_minN_le f k (s + 1) _ (Nat.le_trans (minN_le_left _ _) hacc)

private theorem foldIcc_minN_mono_left (f : ℕ → ℕ) (a1 a2 b : ℕ) (h1 : a1 ≤ a2) (h2 : a2 ≤ b) :
    foldIcc a1 b 350001 (fun acc q => minN acc (f q)) ≤
    foldIcc a2 b 350001 (fun acc q => minN acc (f q)) := by
  unfold foldIcc
  rw [Nat.ble_eq.mpr (by omega : a1 ≤ b), Nat.ble_eq.mpr h2]
  rw [show b + 1 - a1 = (a2 - a1) + (b + 1 - a2) by omega, foldRangeAux_add,
      show a1 + (a2 - a1) = a2 by omega,
      foldIcc_minN_acc_le f (b + 1 - a2) a2 _ (foldIcc_minN_le f (a2 - a1) a1 350001 (Nat.le_refl _))]
  exact minN_le_right _ _

private theorem foldIcc_maxN_mono (f : ℕ → ℕ) (a1 a2 b1 b2 : ℕ)
    (hlo : a1 ≤ a2) (hhi : b2 ≤ b1) :
    foldIcc a2 b2 0 (fun acc q => maxN acc (f q)) ≤
    foldIcc a1 b1 0 (fun acc q => maxN acc (f q)) := by
  by_cases h2 : a2 ≤ b2
  · rw [← foldIcc_maxN_merge f a1 b2 b1 (by omega) hhi]
    have hle1 : foldIcc a2 b2 0 (fun acc q => maxN acc (f q)) ≤
        foldIcc a1 b2 0 (fun acc q => maxN acc (f q)) := by
      cases ha2 : a2 with
      | zero =>
        have : a1 = 0 := by omega
        subst this; exact Nat.le_refl _
      | succ a2' =>
        have hm := (foldIcc_maxN_merge f a1 a2' b2 (by omega) (by omega)).symm
        rw [hm]
        exact maxN_ge_right _ _
    exact Nat.le_trans hle1 (maxN_ge_left _ _)
  · unfold foldIcc
    rw [ble_false_of_not_le h2]; exact Nat.zero_le _

private theorem foldIcc_maxN_step (f : ℕ → ℕ) (a b1 b2 : ℕ) (h1 : a ≤ b1) (h2 : b1 ≤ b2) :
    foldIcc a b2 0 (fun acc q => maxN acc (f q)) =
    maxN (foldIcc a b1 0 (fun acc q => maxN acc (f q)))
         (foldIcc (b1 + 1) b2 0 (fun acc q => maxN acc (f q))) :=
  (foldIcc_maxN_merge f a b1 b2 (by omega) h2).symm

private theorem foldIcc_minN_step (f : ℕ → ℕ) (a b1 b2 : ℕ) (h1 : a ≤ b1) (h2 : b1 ≤ b2) :
    foldIcc a b2 350001 (fun acc q => minN acc (f q)) =
    minN (foldIcc a b1 350001 (fun acc q => minN acc (f q)))
         (foldIcc (b1 + 1) b2 350001 (fun acc q => minN acc (f q))) := by
  unfold foldIcc
  rw [Nat.ble_eq.mpr (by omega : a ≤ b2), Nat.ble_eq.mpr h1]
  by_cases hb : b1 + 1 ≤ b2
  · rw [Nat.ble_eq.mpr hb]
    rw [show b2 + 1 - a = (b1 + 1 - a) + (b2 + 1 - (b1 + 1)) by omega, foldRangeAux_add,
        show a + (b1 + 1 - a) = b1 + 1 by omega,
        foldIcc_minN_acc_le f (b2 + 1 - (b1 + 1)) (b1 + 1) _
          (foldIcc_minN_le f (b1 + 1 - a) a 350001 (Nat.le_refl _))]
  · rw [ble_false_of_not_le hb]
    have hbe : b1 = b2 := by omega
    subst hbe
    exact (minN_eq_left (foldIcc_minN_le f (b1 + 1 - a) a 350001 (Nat.le_refl _))).symm

private theorem foldIcc_maxN_overlap (f : ℕ → ℕ) (lo m1 m2 hi : ℕ)
    (h0 : lo ≤ m2) (h1 : lo ≤ m1) (h2 : m2 ≤ m1 + 1) (_h3 : m2 ≤ hi) (h4 : m1 ≤ hi) :
    maxN (foldIcc lo m1 0 (fun acc q => maxN acc (f q)))
         (foldIcc m2 hi 0 (fun acc q => maxN acc (f q))) =
    foldIcc lo hi 0 (fun acc q => maxN acc (f q)) := by
  have hL := foldIcc_maxN_mono f lo lo hi m1 (Nat.le_refl _) h4
  have hR := foldIcc_maxN_mono f lo m2 hi hi h0 (Nat.le_refl _)
  have hge : foldIcc lo hi 0 (fun acc q => maxN acc (f q)) ≤
      maxN (foldIcc lo m1 0 (fun acc q => maxN acc (f q)))
           (foldIcc m2 hi 0 (fun acc q => maxN acc (f q))) := by
    rw [foldIcc_maxN_step f lo m1 hi h1 h4]
    have htail := foldIcc_maxN_mono f m2 (m1 + 1) hi hi h2 (Nat.le_refl _)
    exact maxN_le (maxN_ge_left _ _) (Nat.le_trans htail (maxN_ge_right _ _))
  have hle := maxN_le hL hR
  omega

private theorem foldIcc_minN_overlap (f : ℕ → ℕ) (lo m1 m2 hi : ℕ)
    (h0 : lo ≤ m2) (h1 : lo ≤ m1) (h2 : m2 ≤ m1 + 1) (h3 : m2 ≤ hi) (h4 : m1 ≤ hi) :
    minN (foldIcc lo m1 350001 (fun acc q => minN acc (f q)))
         (foldIcc m2 hi 350001 (fun acc q => minN acc (f q))) =
    foldIcc lo hi 350001 (fun acc q => minN acc (f q)) := by
  have hmin_mono_right : ∀ a b1 b2, a ≤ b1 → b1 ≤ b2 →
      foldIcc a b2 350001 (fun acc q => minN acc (f q)) ≤
      foldIcc a b1 350001 (fun acc q => minN acc (f q)) := by
    intro a b1 b2 hab hbb
    rw [foldIcc_minN_step f a b1 b2 hab hbb]
    exact minN_le_left _ _
  have hL := hmin_mono_right lo m1 hi h1 h4
  have hR := foldIcc_minN_mono_left f lo m2 hi h0 h3
  have hle := le_minN hL hR
  have hge : minN (foldIcc lo m1 350001 (fun acc q => minN acc (f q)))
                  (foldIcc m2 hi 350001 (fun acc q => minN acc (f q))) ≤
      foldIcc lo hi 350001 (fun acc q => minN acc (f q)) := by
    rw [foldIcc_minN_step f lo m1 hi h1 h4]
    by_cases htm : m1 + 1 ≤ hi
    · have htail := foldIcc_minN_mono_left f m2 (m1 + 1) hi h2 htm
      exact le_minN (minN_le_left _ _) (Nat.le_trans (minN_le_right _ _) htail)
    · have hbe : m1 = hi := by omega
      subst hbe
      unfold foldIcc
      rw [ble_false_of_not_le (by omega : ¬(m1 + 1 ≤ m1))]
      have hle_m1 : foldRangeAux (fun acc q => minN acc (f q)) (m1 + 1 - lo) lo 350001 ≤ 350001 :=
        foldIcc_minN_le f _ _ 350001 (Nat.le_refl _)
      exact le_minN (minN_le_left _ _) (Nat.le_trans (minN_le_left _ _) (by rw [Nat.ble_eq.mpr h1]; exact hle_m1))
  omega

private theorem getPacked20_shift (x k q : ℕ) :
    getPacked20 (x >>> (20 * k)) q = getPacked20 x (k + q) := by
  unfold getPacked20
  rw [shr_add_eq, show 20 * k + 20 * q = 20 * (k + q) by omega]

private theorem guardMaskRec_lt (W : ℕ) (hW : 1 ≤ W) :
    ∀ n, guardMaskRec W n < 2 ^ (W * n)
  | 0 => by simp [guardMaskRec]
  | n + 1 => by
    unfold guardMaskRec
    have ih := guardMaskRec_lt W hW n
    have h1 : 1 <<< (W - 1) < 2 ^ W := by
      rw [one_shiftLeft_eq_pow]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        show W * (n + 1) = W + W * n by rw [Nat.mul_succ, Nat.add_comm], Nat.pow_add]
    calc 1 * 2 ^ (W - 1) + guardMaskRec W n * 2 ^ W
        < 2 ^ W + guardMaskRec W n * 2 ^ W := by
          rw [Nat.shiftLeft_eq] at h1; exact Nat.add_lt_add_right h1 _
      _ = (guardMaskRec W n + 1) * 2 ^ W := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ 2 ^ (W * n) * 2 ^ W := Nat.mul_le_mul_right _ ih
      _ = 2 ^ W * 2 ^ (W * n) := Nat.mul_comm _ _

private theorem add_eq_or_of_and_zero : ∀ a b : ℕ, (a &&& b) = 0 → a + b = a ||| b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    by_cases ha : a = 0
    · subst ha; simp
    · apply Nat.eq_of_testBit_eq
      intro k
      have hdiv_and : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro j
        have := congrArg (fun v => v.testBit (j + 1)) hab
        rw [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_div_two, Nat.testBit_div_two]; exact this
      have hih := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)) (b / 2) hdiv_and
      have hmod_lt_a : a % 2 < 2 := Nat.mod_lt a (by omega)
      have hmod_lt_b : b % 2 < 2 := Nat.mod_lt b (by omega)
      have hbit2_or_lt : ∀ x y, x < 2 → y < 2 → (x ||| y) < 2 := by
        intro x y hx hy
        match x, y with
        | 0, 0 | 0, 1 | 1, 0 | 1, 1 => decide
      have hbit2_sum : ∀ x y, x < 2 → y < 2 → ((x &&& y) != 0) = false → x + y = (x ||| y) := by
        intro x y hx hy h
        match x, y with
        | 0, 0 | 0, 1 | 1, 0 => rfl
        | 1, 1 => simp at h
      have hbit2_tb : ∀ x y, x < 2 → y < 2 → decide ((x ||| y) = 1) = (decide (x = 1) || decide (y = 1)) := by
        intro x y hx hy
        match x, y with
        | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl
      have hsum_eq : a + b = 2 * ((a / 2) ||| (b / 2)) + ((a % 2) ||| (b % 2)) := by
        have hma : a % 2 + b % 2 = (a % 2) ||| (b % 2) := by
          have := congrArg (fun v => v.testBit 0) hab
          rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at this
          have hb0 : ((a % 2 &&& b % 2) != 0) = false := by
            have h0 : (a % 2 &&& b % 2) = 0 := by
              cases ha0 : a % 2 with
              | zero => simp
              | succ x =>
                have hx0 : x = 0 := by omega
                subst hx0
                cases hb0' : b % 2 with
                | zero => simp
                | succ y =>
                  have hy0 : y = 0 := by omega
                  subst hy0
                  rw [ha0, hb0'] at this
                  exact absurd this (by decide)
            simp [h0]
          exact hbit2_sum _ _ hmod_lt_a hmod_lt_b hb0
        omega
      rw [hsum_eq]
      cases k with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        rw [show (2 * ((a / 2) ||| (b / 2)) + ((a % 2) ||| (b % 2))) % 2 = (a % 2) ||| (b % 2) by
          rw [Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (hbit2_or_lt _ _ hmod_lt_a hmod_lt_b)]
        exact hbit2_tb _ _ hmod_lt_a hmod_lt_b
      | succ k =>
        have hlt2 := hbit2_or_lt _ _ hmod_lt_a hmod_lt_b
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        rw [show (2 * ((a / 2) ||| (b / 2)) + ((a % 2) ||| (b % 2))) / 2 = (a / 2) ||| (b / 2) by omega]
        rw [Nat.testBit_or, Nat.testBit_div_two, Nat.testBit_div_two]

private theorem testBit_false_of_lt_pow_le {x n k : ℕ} (hx : x < 2 ^ n) (h : n ≤ k) :
    x.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) h))

private theorem one_shl_sub_one_lt_pow (n : ℕ) : (1 <<< n) - 1 < 2 ^ n := by
  rw [one_shiftLeft_eq_pow]; exact Nat.sub_lt (Nat.two_pow_pos n) (Nat.zero_lt_succ 0)

private theorem one_shl_sub_one_lt_pow_le {a b : ℕ} (hab : a ≤ b) : (1 <<< a) - 1 < 2 ^ b :=
  Nat.lt_of_lt_of_le (one_shl_sub_one_lt_pow a) (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hab)

private theorem div_eq_zero_of_lt_pow_le {x n m : ℕ} (hx : x < 2 ^ n) (h : n ≤ m) : x / 2 ^ m = 0 :=
  Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) h))

private theorem two_pow_sub_one_sub_eq_xor (M g : ℕ) (hg : g < 2 ^ M) :
    (2 ^ M - 1) - g = Nat.xor (2 ^ M - 1) g := by
  have hle : g ≤ 2 ^ M - 1 := by omega
  have hxor_def : ∀ x y : ℕ, Nat.xor x y = x ^^^ y := fun _ _ => rfl
  have hand_zero : (Nat.xor (2 ^ M - 1) g) &&& g = 0 := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [hxor_def, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, Nat.testBit_two_pow_sub_one]
    by_cases hb : b < M
    · simp only [decide_eq_true hb, Bool.true_xor]
      cases g.testBit b <;> rfl
    · have hfg : g.testBit b = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hb)))
      simp [hfg]
  have hor_eq : (Nat.xor (2 ^ M - 1) g) ||| g = 2 ^ M - 1 := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [hxor_def, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    by_cases hb : b < M
    · simp only [decide_eq_true hb, Bool.true_xor]
      cases g.testBit b <;> rfl
    · have hfg : g.testBit b = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hg (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hb)))
      simp [decide_eq_false hb, hfg]
  have hadd : Nat.xor (2 ^ M - 1) g + g = 2 ^ M - 1 := by
    rw [add_eq_or_of_and_zero _ _ hand_zero, hor_eq]
  omega

private theorem land_two_pow_sub_one_eq (x M : ℕ) (hx : x < 2 ^ M) :
    Nat.land x ((1 <<< M) - 1) = x := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [land_eq_and, Nat.testBit_and, one_shiftLeft_eq_pow, Nat.testBit_two_pow_sub_one]
  by_cases hb : b < M
  · simp [hb]
  · have hfx : x.testBit b = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hb, hfx]

private theorem land_g20_zero_of_lt (aW : ℕ) (hlt : aW < 2 ^ (20 * 708))
    (hlanes : ∀ q < 708, getPacked20 aW q < 2 ^ 19) :
    Nat.land aW G20_708 = 0 ∧
    Nat.land aW ((1 <<< (20 * 708)) - 1 - G20_708) = aW := by
  have hg : Nat.land aW G20_708 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit, G20_708_eq,
        guardMaskRec_testBit 20 (by omega) 708 b]
    by_cases hq : b / 20 < 708
    · by_cases hm : b % 20 = 19
      · simp only [hq, hm, decide_true, Bool.and_true]
        have htb := Nat.testBit_lt_two_pow (hlanes (b / 20) hq) (i := 19)
        unfold getPacked20 at htb
        rw [mask20_eq, land_eq_and, Nat.testBit_and, one_shiftLeft_eq_pow,
            Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
            show 20 * (b / 20) + 19 = b by omega] at htb
        have hlt20 : decide (19 < 20) = true := by decide
        rw [hlt20, Bool.and_true] at htb
        simp [htb]
      · simp [hm]
    · simp [hq]
  have hcompl : Nat.land aW ((1 <<< (20 * 708)) - 1 - G20_708) = aW := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [land_eq_and, Nat.testBit_and]
    by_cases hb : b < 20 * 708
    · have hltg : G20_708 < 2 ^ (20 * 708) := by
        rw [G20_708_eq]; exact guardMaskRec_lt 20 (by omega) 708
      have hsub_tb_gen : ∀ n g b, g < 2 ^ n → b < n →
          ((1 <<< n) - 1 - g).testBit b = !(g.testBit b) := fun n g b hlt hbn => by
        have hxor_def : ∀ x y : ℕ, Nat.xor x y = x ^^^ y := fun _ _ => rfl
        rw [one_shiftLeft_eq_pow, two_pow_sub_one_sub_eq_xor n g hlt,
            hxor_def, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
            decide_eq_true hbn, Bool.true_xor]
      have hsub_tb := hsub_tb_gen (20 * 708) G20_708 b hltg hb
      rw [hsub_tb]
      cases hbit : aW.testBit b
      · simp
      · have hgb := congrArg (fun v => v.testBit b) hg
        rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit, hbit, Bool.true_and] at hgb
        simp [hgb]
    · have hfa : aW.testBit b = false := testBit_false_of_lt_pow_le hlt (Nat.le_of_not_lt hb)
      simp [hfa]
  exact ⟨hg, hcompl⟩

private theorem mkSparseMax20_step_spec (s s' : ℕ) (k : ℕ) (f : ℕ → ℕ)
    (hs_lt : s < 2 ^ (20 * 708)) (hs_g : Nat.land s G20_708 = 0)
    (hs_inv : ∀ q < 708, getPacked20 s q = foldIcc q (minN 707 (q + 2 ^ k - 1)) 0 (fun acc r => maxN acc (f r)))
    (heq : s' = swarMax20S G20_708 s (s >>> (20 * 2 ^ k))) :
    s' < 2 ^ (20 * 708) ∧ Nat.land s' G20_708 = 0 ∧
    ∀ q < 708, getPacked20 s' q = foldIcc q (minN 707 (q + 2 ^ (k + 1) - 1)) 0 (fun acc r => maxN acc (f r)) := by
  have hy_lt : s >>> (20 * 2 ^ k) < 2 ^ (20 * 708) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hs_lt
  have hy_g : Nat.land (s >>> (20 * 2 ^ k)) G20_708 = 0 := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftRight,
        G20_708_eq, guardMaskRec_testBit 20 (by omega) 708 b]
    by_cases hq : b / 20 < 708
    · by_cases hm : b % 20 = 19
      · simp only [hq, hm, decide_true, Bool.and_true]
        have hxb := congrArg (fun v => v.testBit (20 * 2 ^ k + b)) hs_g
        rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit, G20_708_eq,
            guardMaskRec_testBit 20 (by omega) 708 (20 * 2 ^ k + b)] at hxb
        by_cases hq2 : (20 * 2 ^ k + b) / 20 < 708
        · have hm2 : (20 * 2 ^ k + b) % 20 = 19 := by omega
          simp only [hq2, hm2, decide_true, Bool.and_true] at hxb
          simp [hxb]
        · have hle_idx : 20 * 708 ≤ 20 * 2 ^ k + b := by
            have : 708 ≤ (20 * 2 ^ k + b) / 20 := Nat.le_of_not_lt hq2
            have := Nat.div_add_mod (20 * 2 ^ k + b) 20; omega
          have hfalse : s.testBit (20 * 2 ^ k + b) = false := testBit_false_of_lt_pow_le hs_lt hle_idx
          simp [hfalse]
      · simp [hm]
    · simp [hq]
  have hsp := swarMax20S_spec s (s >>> (20 * 2 ^ k)) hs_lt hy_lt hs_g hy_g
  rw [← heq] at hsp
  refine ⟨hsp.1, hsp.2.1, fun q hq => ?_⟩
  rw [hsp.2.2 q hq, getPacked20_shift, Nat.add_comm (2 ^ k) q, hs_inv q hq]
  have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  by_cases hmid : q + 2 ^ k < 708
  · rw [hs_inv (q + 2 ^ k) hmid]
    rw [minN_eq_right (by omega : q + 2 ^ k - 1 ≤ 707)]
    have hsplit := foldIcc_maxN_step f q (q + 2 ^ k - 1) (minN 707 (q + 2 ^ (k + 1) - 1))
      (by have := Nat.two_pow_pos k; omega)
      (le_minN (by omega) (by have := Nat.two_pow_pos k; omega))
    rw [show q + 2 ^ k - 1 + 1 = q + 2 ^ k by have := Nat.two_pow_pos k; omega] at hsplit
    rw [show q + 2 ^ k + 2 ^ k - 1 = q + 2 ^ (k + 1) - 1 by omega]
    exact hsplit.symm
  · have hzero : getPacked20 s (q + 2 ^ k) = 0 := by
      unfold getPacked20
      rw [Nat.shiftRight_eq_div_pow, div_eq_zero_of_lt_pow_le hs_lt (by omega)]
      simp
    rw [hzero, maxN_comm, maxN_zero_left]
    rw [minN_eq_left (by omega : 707 ≤ q + 2 ^ k - 1),
        minN_eq_left (by omega : 707 ≤ q + 2 ^ (k + 1) - 1)]

private theorem mkSparseMin20_step_spec (s s' : ℕ) (k : ℕ) (f : ℕ → ℕ)
    (hs_lt : s < 2 ^ (20 * 708)) (hs_g : Nat.land s G20_708 = 0)
    (hs_inv : ∀ q, q + 2 ^ k ≤ 708 → getPacked20 s q = foldIcc q (q + 2 ^ k - 1) 350001 (fun acc r => minN acc (f r)))
    (heq : s' = swarMin20S G20_708 s (s >>> (20 * 2 ^ k))) :
    s' < 2 ^ (20 * 708) ∧ Nat.land s' G20_708 = 0 ∧
    ∀ q, q + 2 ^ (k + 1) ≤ 708 → getPacked20 s' q = foldIcc q (q + 2 ^ (k + 1) - 1) 350001 (fun acc r => minN acc (f r)) := by
  have hy_lt : s >>> (20 * 2 ^ k) < 2 ^ (20 * 708) := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hs_lt
  have hy_g : Nat.land (s >>> (20 * 2 ^ k)) G20_708 = 0 := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftRight,
        G20_708_eq, guardMaskRec_testBit 20 (by omega) 708 b]
    by_cases hq : b / 20 < 708
    · by_cases hm : b % 20 = 19
      · simp only [hq, hm, decide_true, Bool.and_true]
        have hxb := congrArg (fun v => v.testBit (20 * 2 ^ k + b)) hs_g
        rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit, G20_708_eq,
            guardMaskRec_testBit 20 (by omega) 708 (20 * 2 ^ k + b)] at hxb
        by_cases hq2 : (20 * 2 ^ k + b) / 20 < 708
        · have hm2 : (20 * 2 ^ k + b) % 20 = 19 := by omega
          simp only [hq2, hm2, decide_true, Bool.and_true] at hxb
          simp [hxb]
        · have hle_idx : 20 * 708 ≤ 20 * 2 ^ k + b := by
            have : 708 ≤ (20 * 2 ^ k + b) / 20 := Nat.le_of_not_lt hq2
            have := Nat.div_add_mod (20 * 2 ^ k + b) 20; omega
          have hfalse : s.testBit (20 * 2 ^ k + b) = false := testBit_false_of_lt_pow_le hs_lt hle_idx
          simp [hfalse]
      · simp [hm]
    · simp [hq]
  have hsp := swarMin20S_spec s (s >>> (20 * 2 ^ k)) hs_lt hy_lt hs_g hy_g
  rw [← heq] at hsp
  refine ⟨hsp.1, hsp.2.1, fun q hq => ?_⟩
  have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [hsp.2.2 q (by omega), getPacked20_shift, Nat.add_comm (2 ^ k) q,
      hs_inv q (by omega),
      hs_inv (q + 2 ^ k) (by omega)]
  have hsplit := foldIcc_minN_step f q (q + 2 ^ k - 1) (q + 2 ^ (k + 1) - 1)
    (by omega) (by omega)
  rw [show q + 2 ^ k - 1 + 1 = q + 2 ^ k by omega] at hsplit
  rw [show q + 2 ^ k + 2 ^ k - 1 = q + 2 ^ (k + 1) - 1 by omega]
  exact hsplit.symm

private theorem querySparseMax20_eq (aW lo hi : ℕ)
    (hlt : aW < 2 ^ (20 * 708))
    (hlanes : ∀ q < 708, getPacked20 aW q ≤ 350000)
    (hlo : lo ≤ hi) (hhi : hi < 708) :
    querySparseMax20 (mkSparseMax20 G20_708 aW) lo hi =
    foldIcc lo hi 0 (fun acc qz => maxN acc (getPacked20 aW qz)) := by
  have hlanes19 : ∀ q < 708, getPacked20 aW q < 2 ^ 19 :=
    fun q hq => Nat.lt_of_le_of_lt (hlanes q hq) (by omega)
  rcases land_g20_zero_of_lt aW hlt hlanes19 with ⟨hg0, hs0_eq⟩
  unfold mkSparseMax20
  repeat rw [withNat_eq]
  rw [hs0_eq]
  have h0_inv : ∀ q < 708, getPacked20 aW q =
      foldIcc q (minN 707 (q + 2 ^ 0 - 1)) 0 (fun acc r => maxN acc (getPacked20 aW r)) := by
    intro q hq
    rw [minN_eq_right (by omega : q + 2 ^ 0 - 1 ≤ 707), show q + 2 ^ 0 - 1 = q by omega]
    unfold foldIcc
    rw [Nat.ble_eq.mpr (Nat.le_refl q), show q + 1 - q = 1 by omega]
    simp [foldRangeAux, maxN_zero_left]
  have h1 := mkSparseMax20_step_spec aW _ 0 (getPacked20 aW) hlt hg0 h0_inv rfl
  have h2 := mkSparseMax20_step_spec _ _ 1 (getPacked20 aW) h1.1 h1.2.1 h1.2.2 rfl
  have h3 := mkSparseMax20_step_spec _ _ 2 (getPacked20 aW) h2.1 h2.2.1 h2.2.2 rfl
  have h4 := mkSparseMax20_step_spec _ _ 3 (getPacked20 aW) h3.1 h3.2.1 h3.2.2 rfl
  have h5 := mkSparseMax20_step_spec _ _ 4 (getPacked20 aW) h4.1 h4.2.1 h4.2.2 rfl
  have h6 := mkSparseMax20_step_spec _ _ 5 (getPacked20 aW) h5.1 h5.2.1 h5.2.2 rfl
  have h7 := mkSparseMax20_step_spec _ _ 6 (getPacked20 aW) h6.1 h6.2.1 h6.2.2 rfl
  have h8 := mkSparseMax20_step_spec _ _ 7 (getPacked20 aW) h7.1 h7.2.1 h7.2.2 rfl
  have h9 := mkSparseMax20_step_spec _ _ 8 (getPacked20 aW) h8.1 h8.2.1 h8.2.2 rfl
  unfold querySparseMax20 pickSparseRow
  dsimp only []
  have hdo : ∀ (k : ℕ) (row : ℕ), 2 ^ k ≤ hi + 1 - lo → hi + 1 - lo < 2 ^ (k + 1) →
      (∀ q < 708, getPacked20 row q = foldIcc q (minN 707 (q + 2 ^ k - 1)) 0 (fun acc r => maxN acc (getPacked20 aW r))) →
      maxN (Nat.land (row >>> (20 * lo)) MASK20) (Nat.land (row >>> (20 * (hi + 1 - 2 ^ k))) MASK20) =
      foldIcc lo hi 0 (fun acc qz => maxN acc (getPacked20 aW qz)) := by
    intro k row hle hlt' hinv
    change maxN (getPacked20 row lo) (getPacked20 row (hi + 1 - 2 ^ k)) = _
    rw [hinv lo (by omega), hinv (hi + 1 - 2 ^ k) (by omega)]
    rw [minN_eq_right (by omega : lo + 2 ^ k - 1 ≤ 707),
        minN_eq_right (by omega : hi + 1 - 2 ^ k + 2 ^ k - 1 ≤ 707),
        show hi + 1 - 2 ^ k + 2 ^ k - 1 = hi by omega]
    exact foldIcc_maxN_overlap (getPacked20 aW) lo (lo + 2 ^ k - 1) (hi + 1 - 2 ^ k) hi
      (by omega) (by have := Nat.two_pow_pos k; omega)
      (by have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
          omega)
      (by have := Nat.two_pow_pos k; omega) (by omega)
  by_cases c9 : 512 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c9]; exact hdo 9 _ c9 (by omega) h9.2.2
  rw [ble_false_of_not_le c9]
  by_cases c8 : 256 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c8]; exact hdo 8 _ c8 (by omega) h8.2.2
  rw [ble_false_of_not_le c8]
  by_cases c7 : 128 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c7]; exact hdo 7 _ c7 (by omega) h7.2.2
  rw [ble_false_of_not_le c7]
  by_cases c6 : 64 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c6]; exact hdo 6 _ c6 (by omega) h6.2.2
  rw [ble_false_of_not_le c6]
  by_cases c5 : 32 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c5]; exact hdo 5 _ c5 (by omega) h5.2.2
  rw [ble_false_of_not_le c5]
  by_cases c4 : 16 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c4]; exact hdo 4 _ c4 (by omega) h4.2.2
  rw [ble_false_of_not_le c4]
  by_cases c3 : 8 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c3]; exact hdo 3 _ c3 (by omega) h3.2.2
  rw [ble_false_of_not_le c3]
  by_cases c2 : 4 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c2]; exact hdo 2 _ c2 (by omega) h2.2.2
  rw [ble_false_of_not_le c2]
  by_cases c1 : 2 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c1]; exact hdo 1 _ c1 (by omega) h1.2.2
  rw [ble_false_of_not_le c1]
  exact hdo 0 _ (by omega) (by omega) h0_inv

private theorem querySparseMin20_eq (aW lo hi : ℕ)
    (hlt : aW < 2 ^ (20 * 708))
    (hlanes : ∀ q < 708, getPacked20 aW q ≤ 350000)
    (hlo : lo ≤ hi) (hhi : hi < 708) :
    querySparseMin20 (mkSparseMin20 G20_708 aW) lo hi =
    foldIcc lo hi 350001 (fun acc qz => minN acc (getPacked20 aW qz)) := by
  have hlanes19 : ∀ q < 708, getPacked20 aW q < 2 ^ 19 :=
    fun q hq => Nat.lt_of_le_of_lt (hlanes q hq) (by omega)
  rcases land_g20_zero_of_lt aW hlt hlanes19 with ⟨hg0, hs0_eq⟩
  unfold mkSparseMin20
  repeat rw [withNat_eq]
  rw [hs0_eq]
  have h0_inv : ∀ q, q + 2 ^ 0 ≤ 708 → getPacked20 aW q =
      foldIcc q (q + 2 ^ 0 - 1) 350001 (fun acc r => minN acc (getPacked20 aW r)) := by
    intro q hq
    rw [show q + 2 ^ 0 - 1 = q by omega]
    unfold foldIcc
    rw [Nat.ble_eq.mpr (Nat.le_refl q), show q + 1 - q = 1 by omega]
    simp [foldRangeAux]
    exact (minN_eq_right (by have := hlanes q (by omega); omega)).symm
  have h1 := mkSparseMin20_step_spec aW _ 0 (getPacked20 aW) hlt hg0 h0_inv rfl
  have h2 := mkSparseMin20_step_spec _ _ 1 (getPacked20 aW) h1.1 h1.2.1 h1.2.2 rfl
  have h3 := mkSparseMin20_step_spec _ _ 2 (getPacked20 aW) h2.1 h2.2.1 h2.2.2 rfl
  have h4 := mkSparseMin20_step_spec _ _ 3 (getPacked20 aW) h3.1 h3.2.1 h3.2.2 rfl
  have h5 := mkSparseMin20_step_spec _ _ 4 (getPacked20 aW) h4.1 h4.2.1 h4.2.2 rfl
  have h6 := mkSparseMin20_step_spec _ _ 5 (getPacked20 aW) h5.1 h5.2.1 h5.2.2 rfl
  have h7 := mkSparseMin20_step_spec _ _ 6 (getPacked20 aW) h6.1 h6.2.1 h6.2.2 rfl
  have h8 := mkSparseMin20_step_spec _ _ 7 (getPacked20 aW) h7.1 h7.2.1 h7.2.2 rfl
  have h9 := mkSparseMin20_step_spec _ _ 8 (getPacked20 aW) h8.1 h8.2.1 h8.2.2 rfl
  unfold querySparseMin20 pickSparseRow
  dsimp only []
  have hdo : ∀ (k : ℕ) (row : ℕ), 2 ^ k ≤ hi + 1 - lo → hi + 1 - lo < 2 ^ (k + 1) →
      (∀ q, q + 2 ^ k ≤ 708 → getPacked20 row q = foldIcc q (q + 2 ^ k - 1) 350001 (fun acc r => minN acc (getPacked20 aW r))) →
      minN (Nat.land (row >>> (20 * lo)) MASK20) (Nat.land (row >>> (20 * (hi + 1 - 2 ^ k))) MASK20) =
      foldIcc lo hi 350001 (fun acc qz => minN acc (getPacked20 aW qz)) := by
    intro k row hle hlt' hinv
    change minN (getPacked20 row lo) (getPacked20 row (hi + 1 - 2 ^ k)) = _
    rw [hinv lo (by omega), hinv (hi + 1 - 2 ^ k) (by omega),
        show hi + 1 - 2 ^ k + 2 ^ k - 1 = hi by omega]
    exact foldIcc_minN_overlap (getPacked20 aW) lo (lo + 2 ^ k - 1) (hi + 1 - 2 ^ k) hi
      (by omega) (by have := Nat.two_pow_pos k; omega)
      (by have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
          omega)
      (by have := Nat.two_pow_pos k; omega) (by omega)
  by_cases c9 : 512 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c9]; exact hdo 9 _ c9 (by omega) h9.2.2
  rw [ble_false_of_not_le c9]
  by_cases c8 : 256 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c8]; exact hdo 8 _ c8 (by omega) h8.2.2
  rw [ble_false_of_not_le c8]
  by_cases c7 : 128 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c7]; exact hdo 7 _ c7 (by omega) h7.2.2
  rw [ble_false_of_not_le c7]
  by_cases c6 : 64 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c6]; exact hdo 6 _ c6 (by omega) h6.2.2
  rw [ble_false_of_not_le c6]
  by_cases c5 : 32 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c5]; exact hdo 5 _ c5 (by omega) h5.2.2
  rw [ble_false_of_not_le c5]
  by_cases c4 : 16 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c4]; exact hdo 4 _ c4 (by omega) h4.2.2
  rw [ble_false_of_not_le c4]
  by_cases c3 : 8 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c3]; exact hdo 3 _ c3 (by omega) h3.2.2
  rw [ble_false_of_not_le c3]
  by_cases c2 : 4 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c2]; exact hdo 2 _ c2 (by omega) h2.2.2
  rw [ble_false_of_not_le c2]
  by_cases c1 : 2 ≤ hi + 1 - lo
  · rw [Nat.ble_eq.mpr c1]; exact hdo 1 _ c1 (by omega) h1.2.2
  rw [ble_false_of_not_le c1]
  exact hdo 0 _ (by omega) (by omega) h0_inv

private theorem buildH2AllLists_spec (tL tR aHiW aLoW : ℕ)
    (hHi_lt : aHiW < 2 ^ (20 * 708)) (hLo_lt : aLoW < 2 ^ (20 * 708))
    (hHi_b : ∀ q < 708, getPacked20 aHiW q ≤ 350000)
    (hLo_b : ∀ q < 708, getPacked20 aLoW q ≤ 350000) :
    ∀ (rem s : ℕ) (acc1 acc2 acc3 : List ℕ),
      buildH2AllLists tL tR (mkSparseMax20 G20_708 aHiW) (mkSparseMin20 G20_708 aLoW)
        rem s acc1 acc2 acc3 =
      (acc1.reverse ++ listOfFn (h2HiAllVal tL tR aHiW) rem s,
       acc2.reverse ++ listOfFn (h2Hi228Val tL tR aHiW) rem s,
       acc3.reverse ++ listOfFn (h2LoAllVal tL tR aLoW) rem s)
  | 0, _, acc1, acc2, acc3 => by unfold buildH2AllLists listOfFn; simp
  | rem + 1, s, acc1, acc2, acc3 => by
    unfold buildH2AllLists listOfFn
    have h1 : (match Nat.ble (16 * (216 + s)) (3 * tR) with
        | false => 0
        | true =>
          let loBase := match Nat.ble (16 * (218 + s)) (3 * tL) with | true => (3 * tL - 16 * (218 + s)) / 16 | false => 0
          let hiN := minN 707 ((3 * tR - 16 * (216 + s)) / 16)
          match Nat.ble loBase hiN with
          | true => querySparseMax20 (mkSparseMax20 G20_708 aHiW) loBase hiN
          | false => 0) = h2HiAllVal tL tR aHiW s := by
      unfold h2HiAllVal; dsimp only []
      cases hsh : Nat.ble (16 * (216 + s)) (3 * tR)
      · rfl
      · dsimp only []
        unfold foldIcc
        cases hlo : Nat.ble (16 * (218 + s)) (3 * tL)
        all_goals
          cases hle : Nat.ble _ (minN 707 ((3 * tR - 16 * (216 + s)) / 16))
          · rfl
          · dsimp only []
            rw [querySparseMax20_eq aHiW _ _ hHi_lt hHi_b (Nat.le_of_ble_eq_true hle) (Nat.lt_of_le_of_lt (minN_le_left _ _) (by omega))]
            unfold foldIcc; dsimp only [] at hle ⊢; rw [hle]
    have h2 : (match Nat.ble (16 * (216 + s)) (3 * tR) with
        | false => 0
        | true =>
          let loBase := match Nat.ble (16 * (218 + s)) (3 * tL) with | true => (3 * tL - 16 * (218 + s)) / 16 | false => 0
          let hiN := minN 707 ((3 * tR - 16 * (216 + s)) / 16)
          let lo228 := maxN 228 loBase
          match Nat.ble lo228 hiN with
          | true => querySparseMax20 (mkSparseMax20 G20_708 aHiW) lo228 hiN
          | false => 0) = h2Hi228Val tL tR aHiW s := by
      unfold h2Hi228Val; dsimp only []
      cases hsh : Nat.ble (16 * (216 + s)) (3 * tR)
      · rfl
      · dsimp only []
        unfold foldIcc
        cases hlo : Nat.ble (16 * (218 + s)) (3 * tL)
        all_goals
          cases hle : Nat.ble _ (minN 707 ((3 * tR - 16 * (216 + s)) / 16))
          · rfl
          · dsimp only []
            rw [querySparseMax20_eq aHiW _ _ hHi_lt hHi_b (Nat.le_of_ble_eq_true hle) (Nat.lt_of_le_of_lt (minN_le_left _ _) (by omega))]
            unfold foldIcc; dsimp only [] at hle ⊢; rw [hle]
    have h3 : (match Nat.ble (16 * (216 + s)) (3 * tR) with
        | false => 0
        | true =>
          let loBase := match Nat.ble (16 * (218 + s)) (3 * tL) with | true => (3 * tL - 16 * (218 + s)) / 16 | false => 0
          let hiN := minN 707 ((3 * tR - 16 * (216 + s)) / 16)
          let okLo := Nat.ble (16 * (218 + s) + 1) (3 * tL) && Nat.ble (3 * tR + 1) (16 * (924 + s)) &&
            Nat.ble loBase hiN && Nat.ble (loBase + 1) 708
          match okLo with
          | true => querySparseMin20 (mkSparseMin20 G20_708 aLoW) loBase hiN
          | false => 0) = h2LoAllVal tL tR aLoW s := by
      unfold h2LoAllVal; dsimp only []
      cases hsh : Nat.ble (16 * (216 + s)) (3 * tR)
      · simp only [Bool.and_false]
      · dsimp only []
        cases hlo1 : Nat.ble (16 * (218 + s) + 1) (3 * tL)
        · simp only [Bool.false_and]
        · have hlo_le : 16 * (218 + s) ≤ 3 * tL := by have := Nat.le_of_ble_eq_true hlo1; omega
          simp only [Nat.ble_eq.mpr hlo_le, Bool.true_and, Bool.and_true]
          cases hhi1 : Nat.ble (3 * tR + 1) (16 * (924 + s))
          · simp only [Bool.false_and]
          · simp only [Bool.true_and]
            cases hok2 : (Nat.ble ((3 * tL - 16 * (218 + s)) / 16) (minN 707 ((3 * tR - 16 * (216 + s)) / 16)) &&
                Nat.ble ((3 * tL - 16 * (218 + s)) / 16 + 1) 708)
            · rfl
            · simp only [Bool.and_eq_true, Nat.ble_eq] at hok2
              have hhi_lt : minN 707 ((3 * tR - 16 * (216 + s)) / 16) < 708 :=
                Nat.lt_of_le_of_lt (minN_le_left _ _) (by omega)
              rw [querySparseMin20_eq aLoW _ _ hLo_lt hLo_b hok2.1 hhi_lt]
    dsimp only [] at h1 h2 h3 ⊢
    cases hsh : Nat.ble (16 * (216 + s)) (3 * tR)
    · rw [show h2HiAllVal tL tR aHiW s = 0 by unfold h2HiAllVal; dsimp only []; rw [hsh],
          show h2Hi228Val tL tR aHiW s = 0 by unfold h2Hi228Val; dsimp only []; rw [hsh],
          show h2LoAllVal tL tR aLoW s = 0 by unfold h2LoAllVal; dsimp only []; rw [hsh, Bool.and_false]]
      rw [buildH2AllLists_spec tL tR aHiW aLoW hHi_lt hLo_lt hHi_b hLo_b rem (s + 1)]
      simp [List.reverse_cons, List.append_assoc]
    · simp only [hsh] at h1 h2 h3 ⊢
      repeat rw [withNat_eq]
      rw [buildH2AllLists_spec tL tR aHiW aLoW hHi_lt hLo_lt hHi_b hLo_b rem (s + 1)]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        (simp only [List.reverse_cons, List.append_assoc, List.singleton_append]; congr 2)
      all_goals first | exact h1 | exact h2 | exact h3

/-! ##### PackStrictDC bitwise slicing & windowing -/

private theorem packStrictDC_lt_bound (W n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ k < n, f k < 2 ^ W) :
    ∀ (d i0 : ℕ), packStrictDC W n f d i0 < 2 ^ (W * 2 ^ d)
  | 0, i0 => by
    unfold packStrictDC
    simp only [Nat.pow_zero, Nat.mul_one]
    cases hb : Nat.ble (i0 + 1) n
    · exact Nat.two_pow_pos W
    · exact hf i0 (Nat.le_of_ble_eq_true hb)
  | d + 1, i0 => by
    unfold packStrictDC
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    have hlo := packStrictDC_lt_bound W n f hf d i0
    rw [hpow, Nat.mul_add, Nat.pow_add, one_shiftLeft_eq_pow]
    dsimp only []
    cases hble : Nat.ble n (i0 + 2 ^ d) with
    | false =>
      have hhi := packStrictDC_lt_bound W n f hf d (i0 + 2 ^ d)
      dsimp only []
      rw [Nat.shiftLeft_eq]
      calc packStrictDC W n f d i0 + packStrictDC W n f d (i0 + 2 ^ d) * 2 ^ (W * 2 ^ d)
          < 2 ^ (W * 2 ^ d) + packStrictDC W n f d (i0 + 2 ^ d) * 2 ^ (W * 2 ^ d) :=
            Nat.add_lt_add_right hlo _
        _ = (packStrictDC W n f d (i0 + 2 ^ d) + 1) * 2 ^ (W * 2 ^ d) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        _ ≤ 2 ^ (W * 2 ^ d) * 2 ^ (W * 2 ^ d) := Nat.mul_le_mul_right _ hhi
    | true =>
      dsimp only []
      exact Nat.lt_of_lt_of_le hlo (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

private theorem packStrictDC_testBit (W n : ℕ) (f : ℕ → ℕ) (hW : 1 ≤ W)
    (hf : ∀ k < n, f k < 2 ^ W) :
    ∀ (d i0 b : ℕ),
      (packStrictDC W n f d i0).testBit b =
      if b / W < 2 ^ d ∧ i0 + b / W < n then (f (i0 + b / W)).testBit (b % W) else false
  | 0, i0, b => by
    unfold packStrictDC
    simp only [Nat.pow_zero]
    cases hb : Nat.ble (i0 + 1) n
    · have hnot : ¬(i0 < n) := fun hc => by rw [Nat.ble_eq.mpr hc] at hb; cases hb
      by_cases hdiv : b / W < 1
      · have hdz : b / W = 0 := Nat.lt_one_iff.mp hdiv
        simp [hdz, hnot]
      · simp [hdiv]
    · have hlt : i0 < n := Nat.le_of_ble_eq_true hb
      by_cases hdiv : b / W < 1
      · have hdz : b / W = 0 := Nat.lt_one_iff.mp hdiv
        have hbmod : b % W = b := by
          have hd := Nat.div_add_mod b W
          rw [hdz, Nat.mul_zero, Nat.zero_add] at hd; exact hd
        simp [hdz, hlt, hbmod]
      · have hge : W ≤ b := by
          have hd := Nat.div_add_mod b W
          have h1 : 1 ≤ b / W := Nat.le_of_not_lt hdiv
          have h2 : W ≤ W * (b / W) := Nat.le_mul_of_pos_right W h1
          omega
        have hfalse : (f i0).testBit b = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hf i0 hlt) (Nat.pow_le_pow_right (by omega) hge))
        simp [hdiv, hfalse]
  | d + 1, i0, b => by
    unfold packStrictDC
    rw [one_shiftLeft_eq_pow]
    dsimp only []
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    have hlo_lt := packStrictDC_lt_bound W n f hf d i0
    cases hble : Nat.ble n (i0 + 2 ^ d)
    · have hlt_n : i0 + 2 ^ d < n := lt_of_ble_false hble
      dsimp only []
      rw [Nat.shiftLeft_eq, Nat.mul_comm (packStrictDC W n f d (i0 + 2 ^ d)) (2 ^ (W * 2 ^ d))]
      by_cases hblt : b < W * 2 ^ d
      · rw [testBit_add_mul_two_pow_lt _ _ (W * 2 ^ d) b hblt,
            packStrictDC_testBit W n f hW hf d i0 b]
        have hdiv : b / W < 2 ^ d := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hblt)
        have hdiv2 : b / W < 2 ^ (d + 1) := by rw [hpow]; exact Nat.lt_of_lt_of_le hdiv (Nat.le_add_right _ _)
        simp [hdiv, hdiv2]
      · have hge : W * 2 ^ d ≤ b := Nat.le_of_not_lt hblt
        rw [testBit_add_mul_two_pow_ge _ _ (W * 2 ^ d) b hlo_lt hge,
            packStrictDC_testBit W n f hW hf d (i0 + 2 ^ d) (b - W * 2 ^ d)]
        have hdiv_sub : (b - W * 2 ^ d) / W = b / W - 2 ^ d := by
          have h1 : b = (b - W * 2 ^ d) + 2 ^ d * W := by rw [Nat.mul_comm (2 ^ d) W]; omega
          have hq := Nat.add_mul_div_right (b - W * 2 ^ d) (2 ^ d) (by omega : 0 < W)
          rw [← h1] at hq
          exact (Nat.eq_sub_of_add_eq hq.symm)
        have hmod_sub : (b - W * 2 ^ d) % W = b % W := by
          have h1 : b = (b - W * 2 ^ d) + 2 ^ d * W := by rw [Nat.mul_comm (2 ^ d) W]; omega
          have := Nat.add_mul_mod_self_right (b - W * 2 ^ d) (2 ^ d) W
          rw [← h1] at this; exact this.symm
        have hdiv_ge : 2 ^ d ≤ b / W :=
          (Nat.le_div_iff_mul_le (by omega : 0 < W)).mpr (by rw [Nat.mul_comm]; exact hge)
        rw [hdiv_sub, hmod_sub]
        have he1 : (b / W - 2 ^ d < 2 ^ d) ↔ (b / W < 2 ^ (d + 1)) := by rw [hpow]; omega
        have he2 : i0 + 2 ^ d + (b / W - 2 ^ d) = i0 + b / W := by omega
        rw [he2]
        simp only [he1]
    · have hle_n : n ≤ i0 + 2 ^ d := Nat.le_of_ble_eq_true hble
      dsimp only []
      rw [packStrictDC_testBit W n f hW hf d i0 b]
      by_cases h1 : i0 + b / W < n
      · have h2 : b / W < 2 ^ d := Nat.lt_of_add_lt_add_left (Nat.lt_of_lt_of_le h1 hle_n)
        have h3 : b / W < 2 ^ (d + 1) := by rw [hpow]; exact Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _)
        simp [h1, h2, h3]
      · simp [h1]

private theorem packStrictDC_window_land (f : ℕ → ℕ) (wStart wLen sk mask : ℕ)
    (hf : ∀ k < 1415, f k < 2 ^ 80)
    (hwLen : wLen ≤ 2 ^ 10)
    (hwEnd : wStart + wLen ≤ 1415)
    (hsk : sk + 708 ≤ wLen)
    (hmask : mask < 2 ^ (80 * 708)) :
    Nat.land (packStrictDC 80 wLen (fun k => f (wStart + k)) 10 0 >>> (80 * sk)) mask =
    Nat.land (packStrictDC 80 1415 f 11 0 >>> (80 * (wStart + sk))) mask := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [land_eq_and, land_eq_and, Nat.testBit_and, Nat.testBit_and]
  by_cases hbm : b < 80 * 708
  · rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        packStrictDC_testBit 80 wLen (fun k => f (wStart + k)) (by omega)
          (fun k hk => hf (wStart + k) (by omega)) 10 0 (80 * sk + b),
        packStrictDC_testBit 80 1415 f (by omega) hf 11 0 (80 * (wStart + sk) + b)]
    have hq_lt : b / 80 < 708 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hd1 : (80 * sk + b) / 80 = sk + b / 80 := by
      rw [Nat.add_comm, Nat.mul_comm 80 sk, Nat.add_mul_div_right b sk (by omega : 0 < 80)]; omega
    have hm1 : (80 * sk + b) % 80 = b % 80 := by
      rw [Nat.add_comm, Nat.mul_comm 80 sk, Nat.add_mul_mod_self_right b sk 80]
    have hd2 : (80 * (wStart + sk) + b) / 80 = (wStart + sk) + b / 80 := by
      rw [Nat.add_comm, Nat.mul_comm 80 (wStart + sk), Nat.add_mul_div_right b (wStart + sk) (by omega : 0 < 80)]; omega
    have hm2 : (80 * (wStart + sk) + b) % 80 = b % 80 := by
      rw [Nat.add_comm, Nat.mul_comm 80 (wStart + sk), Nat.add_mul_mod_self_right b (wStart + sk) 80]
    rw [hd1, hm1, hd2, hm2]
    have hc1 : sk + b / 80 < 2 ^ 10 ∧ 0 + (sk + b / 80) < wLen := by omega
    have hc2 : wStart + sk + b / 80 < 2 ^ 11 ∧ 0 + (wStart + sk + b / 80) < 1415 := by omega
    rw [ite_eq_left hc1, ite_eq_left hc2, Nat.zero_add, Nat.zero_add, Nat.add_assoc]
  · have hfm : mask.testBit b = false := testBit_false_of_lt_pow_le hmask (Nat.le_of_not_lt hbm)
    simp [hfm]

/-! ##### Rolling H2p (`h2pStepVals_eq`, `h2pPrefix_eq`) -/

private theorem foldIcc_maxN_1 (f : ℕ → ℕ) (a : ℕ) :
    foldIcc a a 0 (fun acc q => maxN acc (f q)) = f a := by
  unfold foldIcc
  rw [Nat.ble_eq.mpr (Nat.le_refl a), show a + 1 - a = 1 by omega]
  simp [foldRangeAux, maxN_zero_left]

private theorem foldIcc_maxN_2 (f : ℕ → ℕ) (a : ℕ) :
    foldIcc a (a + 1) 0 (fun acc q => maxN acc (f q)) = maxN (f a) (f (a + 1)) := by
  unfold foldIcc
  rw [Nat.ble_eq.mpr (by omega), show a + 1 + 1 - a = 2 by omega]
  simp [foldRangeAux, maxN_zero_left]

private theorem foldIcc_maxN_3 (f : ℕ → ℕ) (a : ℕ) :
    foldIcc a (a + 2) 0 (fun acc q => maxN acc (f q)) = maxN (maxN (f a) (f (a + 1))) (f (a + 2)) := by
  unfold foldIcc
  rw [Nat.ble_eq.mpr (by omega), show a + 2 + 1 - a = 3 by omega]
  simp [foldRangeAux, maxN_zero_left]

private theorem h2pStepVals_eq (aHiW aLoW d : ℕ) (hd : d < 708)
    (hLo_b : ∀ q < 708, getPacked20 aLoW q ≤ 350000) :
    h2pStepVals aHiW aLoW d =
    (h2pHiAllVal aHiW d, h2pHi228Val aHiW d, h2pLoAllVal aLoW d) := by
  unfold h2pStepVals h2pHiAllVal h2pHi228Val h2pLoAllVal
  by_cases h71 : d < 71
  · have hb : Nat.ble 71 d = false := ble_false_of_not_le (by omega)
    have hb73 : Nat.ble 73 d = false := ble_false_of_not_le (by omega)
    simp only [hb, hb73, Bool.false_and]
  have hb71 : Nat.ble 71 d = true := Nat.ble_eq.mpr (by omega)
  simp only [hb71]
  by_cases hd71 : d = 71
  · subst hd71
    have hlo : (71 : ℕ) - 73 = 0 := rfl
    have hhi : minN 707 (71 - 71) = 0 := rfl
    have hb71s : Nat.beq 71 71 = true := rfl
    have hf1 : Nat.ble 73 71 = false := by decide
    have hf2 : Nat.ble 228 0 = false := by decide
    simp only [hlo, hhi, foldIcc_maxN_1, hf1]
    rfl
  have hnb71 : Nat.beq d 71 = false := by
    match h : Nat.beq d 71 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true h) hd71
  simp only [hnb71]
  by_cases hd72 : d = 72
  · subst hd72
    have hlo : (72 : ℕ) - 73 = 0 := rfl
    have hhi : minN 707 (72 - 71) = 1 := rfl
    have hb72s : Nat.beq 72 72 = true := rfl
    have hf1 : Nat.ble 73 72 = false := by decide
    have hf2 : Nat.ble 228 1 = false := by decide
    simp only [hlo, hhi, foldIcc_maxN_2, hf1]
    rfl
  have hnb72 : Nat.beq d 72 = false := by
    match h : Nat.beq d 72 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true h) hd72
  have h73 : 73 ≤ d := by omega
  simp only [hnb72, Nat.ble_eq.mpr h73, Bool.true_and]
  have hhiN_eq : minN 707 (d - 71) = d - 71 := by
    unfold minN; cases h : Nat.ble 707 (d - 71)
    · rfl
    · have := Nat.le_of_ble_eq_true h; omega
  have hcnt : d - 71 + 1 - (d - 73) = 3 := by omega
  have hble2 : Nat.ble 2 3 = true := by decide
  have hble3 : Nat.ble 3 3 = true := by decide
  have hd_hi : d - 71 = (d - 73) + 2 := by omega
  rw [hhiN_eq, hcnt, hd_hi, foldIcc_maxN_3]
  have h0 : Nat.land (aHiW >>> (20 * (d - 73))) MASK20 = getPacked20 aHiW (d - 73) := rfl
  have h1 : Nat.land ((aHiW >>> (20 * (d - 73))) >>> 20) MASK20 = getPacked20 aHiW (d - 73 + 1) := by
    rw [shr_step]; rfl
  have h2 : Nat.land ((aHiW >>> (20 * (d - 73))) >>> 40) MASK20 = getPacked20 aHiW (d - 73 + 2) := by
    rw [shr_add_eq, show 20 * (d - 73) + 40 = 20 * (d - 73 + 2) by omega]; rfl
  have hL0 : Nat.land (aLoW >>> (20 * (d - 73))) MASK20 = getPacked20 aLoW (d - 73) := rfl
  have hL1 : Nat.land ((aLoW >>> (20 * (d - 73))) >>> 20) MASK20 = getPacked20 aLoW (d - 73 + 1) := by
    rw [shr_step]; rfl
  have hL2 : Nat.land ((aLoW >>> (20 * (d - 73))) >>> 40) MASK20 = getPacked20 aLoW (d - 73 + 2) := by
    rw [shr_add_eq, show 20 * (d - 73) + 40 = 20 * (d - 73 + 2) by omega]; rfl
  have hlo_b1 := hLo_b (d - 73) (by omega)
  have hlo_b2 := hLo_b (d - 73 + 1) (by omega)
  have hlo_b3 := hLo_b (d - 73 + 2) (by omega)
  have hv228 :
      maxN (maxN (match Nat.ble 228 (d - 73) with | true => getPacked20 aHiW (d - 73) | false => 0)
                 (match Nat.ble 228 (d - 73 + 1) with | true => getPacked20 aHiW (d - 73 + 1) | false => 0))
           (match Nat.ble 228 (d - 73 + 2) with | true => getPacked20 aHiW (d - 73 + 2) | false => 0) =
      foldIcc (maxN 228 (d - 73)) (d - 73 + 2) 0 (fun acc qz => maxN acc (getPacked20 aHiW qz)) := by
    by_cases ha : 228 ≤ d - 73
    · have ha1 : 228 ≤ d - 73 + 1 := by omega
      have ha2 : 228 ≤ d - 73 + 2 := by omega
      simp only [Nat.ble_eq.mpr ha, Nat.ble_eq.mpr ha1, Nat.ble_eq.mpr ha2, maxN_eq_right ha, foldIcc_maxN_3]
    · by_cases hb : 228 ≤ d - 73 + 1
      · have hdeq : d - 73 + 1 = 228 := by omega
        have ha2 : 228 ≤ d - 73 + 2 := by omega
        have hmx228 : maxN 228 (d - 73) = 228 := maxN_eq_left (by omega)
        simp only [ble_false_of_not_le ha, Nat.ble_eq.mpr hb, Nat.ble_eq.mpr ha2, maxN_zero_left, hmx228]
        rw [show d - 73 + 2 = 228 + 1 by omega, foldIcc_maxN_2, ← hdeq]
      · by_cases hc : 228 ≤ d - 73 + 2
        · have hdeq : d - 73 + 2 = 228 := by omega
          have hmx228 : maxN 228 (d - 73) = 228 := maxN_eq_left (by omega)
          simp only [ble_false_of_not_le ha, ble_false_of_not_le hb, maxN_zero_left, hmx228, hdeq, foldIcc_maxN_1]
        · have hmx228 : maxN 228 (d - 73) = 228 := maxN_eq_left (by omega)
          simp only [ble_false_of_not_le ha, ble_false_of_not_le hb, ble_false_of_not_le hc, maxN_zero_left, hmx228]
          unfold foldIcc
          rw [ble_false_of_not_le hc]
  have hvLo :
      minN (minN (getPacked20 aLoW (d - 73)) (getPacked20 aLoW (d - 73 + 1))) (getPacked20 aLoW (d - 73 + 2)) =
      foldIcc (d - 73) (d - 73 + 2) 350001 (fun acc qz => minN acc (getPacked20 aLoW qz)) := by
    unfold foldIcc
    rw [Nat.ble_eq.mpr (by omega), show d - 73 + 2 + 1 - (d - 73) = 3 by omega]
    simp [foldRangeAux, minN_eq_right (by omega : getPacked20 aLoW (d - 73) ≤ 350001)]
  simp only [hble2, hble3, Bool.true_and, h0, h1, h2, hL0, hL1, hL2,
    Nat.ble_eq.mpr (by omega : d - 73 ≤ d - 73 + 2), Bool.and_true]
  simp only [Nat.ble_eq.mpr (by omega : d + 2 ≤ 780)]
  exact Prod.ext rfl (Prod.ext hv228 hvLo)

private def h2pRoll (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (h2pRoll f k <<< 80) + f k

private theorem h2pRoll_lt (f : ℕ → ℕ) (hf : ∀ k < 708, f k < 2 ^ 80) :
    ∀ k, k ≤ 708 → h2pRoll f k < 2 ^ (80 * k)
  | 0, _ => by simp [h2pRoll]
  | k + 1, hk => by
    unfold h2pRoll
    have ih := h2pRoll_lt f hf k (by omega)
    have hfk := hf k (by omega)
    rw [Nat.shiftLeft_eq, show 80 * (k + 1) = 80 + 80 * k by rw [Nat.mul_succ, Nat.add_comm], Nat.pow_add]
    calc h2pRoll f k * 2 ^ 80 + f k
        < h2pRoll f k * 2 ^ 80 + 2 ^ 80 := Nat.add_lt_add_left hfk _
      _ = (h2pRoll f k + 1) * 2 ^ 80 := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (80 * k) * 2 ^ 80 := Nat.mul_le_mul_right _ ih
      _ = 2 ^ 80 * 2 ^ (80 * k) := Nat.mul_comm _ _

private theorem h2pRoll_eq_packStrictDCRev (f : ℕ → ℕ) (hf : ∀ k < 708, f k < 2 ^ 80)
    (qk : ℕ) (hqk : qk < 708) :
    h2pRoll f (qk + 1) = packStrictDCRev 80 708 f 10 >>> (80 * (707 - qk)) := by
  have hbit_roll : ∀ k b, k ≤ 708 →
      (h2pRoll f k).testBit b =
      if b / 80 < k then (f (k - 1 - b / 80)).testBit (b % 80) else false := by
    intro k; induction k with
    | zero => intro b _; simp [h2pRoll]
    | succ k ih =>
      intro b hk
      unfold h2pRoll
      rw [Nat.shiftLeft_eq]
      by_cases hblt : b < 80
      · rw [Nat.add_comm, Nat.mul_comm (h2pRoll f k) (2 ^ 80), testBit_add_mul_two_pow_lt _ _ 80 b hblt]
        have hd : b / 80 = 0 := Nat.div_eq_of_lt hblt
        have hm : b % 80 = b := Nat.mod_eq_of_lt hblt
        simp [hd, hm]
      · have hge : 80 ≤ b := by omega
        rw [Nat.add_comm, Nat.mul_comm (h2pRoll f k) (2 ^ 80), testBit_add_mul_two_pow_ge _ _ 80 b (hf k (by omega)) hge,
            ih (b - 80) (by omega)]
        have hd : (b - 80) / 80 = b / 80 - 1 := by
          have := Nat.add_mul_div_right (b - 80) 1 (by omega : 0 < 80)
          rw [show (b - 80) + 1 * 80 = b by omega] at this; omega
        have hm : (b - 80) % 80 = b % 80 := by
          have := Nat.add_mul_mod_self_right (b - 80) 1 80
          rw [show (b - 80) + 1 * 80 = b by omega] at this; exact this.symm
        rw [hd, hm]
        have hpos : 1 ≤ b / 80 := by
          have := Nat.div_add_mod b 80; have := Nat.mod_lt b (by omega : 0 < 80); omega
        by_cases hlt' : b / 80 < k + 1
        · have : b / 80 - 1 < k := by omega
          simp [hlt', this, show k - 1 - (b / 80 - 1) = k + 1 - 1 - b / 80 by omega]
        · have : ¬(b / 80 - 1 < k) := by omega
          simp [hlt', this]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [hbit_roll (qk + 1) b (by omega), Nat.testBit_shiftRight]
  unfold packStrictDCRev
  rw [packStrictDC_testBit 80 708 (fun k => f (707 - k)) (by omega)
        (fun k hk => hf (707 - k) (by omega)) 10 0 (80 * (707 - qk) + b)]
  have hd : (80 * (707 - qk) + b) / 80 = (707 - qk) + b / 80 := by
    have := Nat.add_mul_div_right b (707 - qk) (by omega : 0 < 80)
    rw [Nat.add_comm, Nat.mul_comm 80 (707 - qk)]; rw [Nat.mul_comm (707 - qk) 80] at this; omega
  have hm : (80 * (707 - qk) + b) % 80 = b % 80 := by
    rw [Nat.add_comm, Nat.mul_comm 80 (707 - qk)]
    exact Nat.add_mul_mod_self_right b (707 - qk) 80
  rw [hd, hm]
  by_cases hlt : b / 80 < qk + 1
  · have hc : 707 - qk + b / 80 < 2 ^ 10 ∧ 0 + (707 - qk + b / 80) < 708 := by omega
    rw [ite_eq_left hlt, ite_eq_left hc, Nat.zero_add,
      show 707 - (707 - qk + b / 80) = qk + 1 - 1 - b / 80 by omega]
  · have hc : ¬(707 - qk + b / 80 < 2 ^ 10 ∧ 0 + (707 - qk + b / 80) < 708) := by omega
    simp only [hlt, hc, ↓reduceIte]

private theorem initH2pRolling_spec (aHiW aLoW : ℕ)
    (hLo_b : ∀ q < 708, getPacked20 aLoW q ≤ 350000) :
    ∀ (rem d v1 v2 v3 : ℕ), d + rem ≤ 708 →
      v1 = h2pRoll (h2pHiAllVal aHiW) d →
      v2 = h2pRoll (h2pHi228Val aHiW) d →
      v3 = h2pRoll (h2pLoAllVal aLoW) d →
      initH2pRolling aHiW aLoW rem d v1 v2 v3 =
      (h2pRoll (h2pHiAllVal aHiW) (d + rem),
       h2pRoll (h2pHi228Val aHiW) (d + rem),
       h2pRoll (h2pLoAllVal aLoW) (d + rem))
  | 0, d, v1, v2, v3, _, h1, h2, h3 => by
    unfold initH2pRolling; rw [Nat.add_zero, h1, h2, h3]
  | rem + 1, d, v1, v2, v3, hle, h1, h2, h3 => by
    unfold initH2pRolling
    rw [h2pStepVals_eq aHiW aLoW d (by omega) hLo_b]
    dsimp only []
    repeat rw [withNat_eq]
    have hstep := initH2pRolling_spec aHiW aLoW hLo_b rem (d + 1)
      ((v1 <<< 80) + h2pHiAllVal aHiW d) ((v2 <<< 80) + h2pHi228Val aHiW d) ((v3 <<< 80) + h2pLoAllVal aLoW d)
      (by omega)
      (by rw [h1]; rfl) (by rw [h2]; rfl) (by rw [h3]; rfl)
    rw [show d + 1 + rem = d + (rem + 1) by omega] at hstep
    exact hstep

/-! ##### H34 Rows Needed & Adjacent Min/Max -/

private theorem scanPartnerRowSpan_spec (pInfoW : ℕ) :
    ∀ (rem q mn mx : ℕ),
      scanPartnerRowSpan rem (pInfoW >>> (40 * q)) mn mx =
      foldRangeAux (fun (p : ℕ × ℕ) qk =>
        let pw := getPacked40 pInfoW qk
        match pInfoHasP pw with
        | false => p
        | true =>
          let ipm := pInfoIpm pw
          let ipx := pInfoIpx pw
          let hiNeed := match Nat.ble (ipm + 1) ipx with | true => ipm + 1 | false => ipm
          (minN p.1 ipm, maxN p.2 hiNeed)) rem q (mn, mx)
  | 0, _, _, _ => rfl
  | rem + 1, q, mn, mx => by
    unfold scanPartnerRowSpan foldRangeAux
    rw [shr_step pInfoW 40 q]
    change (match pInfoHasP (getPacked40 pInfoW q) with | false => _ | true => _) = _
    cases hhp : pInfoHasP (getPacked40 pInfoW q) <;> simp only [hhp]
    · exact scanPartnerRowSpan_spec pInfoW rem (q + 1) mn mx
    · exact scanPartnerRowSpan_spec pInfoW rem (q + 1) _ _

private theorem packPInfoVal_spanOk_imp (tL tR q : ℕ)
    (hok : pInfoSpanOk (packPInfoVal tL tR q) = true)
    (hp : pInfoHasP (packPInfoVal tL tR q) = true) :
    pInfoIpm (packPInfoVal tL tR q) ≤ pInfoIpx (packPInfoVal tL tR q) ∧
    pInfoIpx (packPInfoVal tL tR q) ≤ pInfoIpm (packPInfoVal tL tR q) + 1 ∧
    pInfoIpx (packPInfoVal tL tR q) ≤ 117 := by
  unfold pInfoHasP at hp
  unfold pInfoSpanOk at hok
  unfold pInfoIpm pInfoIpx
  unfold packPInfoVal at hok hp ⊢
  dsimp only [] at hok hp ⊢
  generalize hfold_g : foldIcc (partnerQMinN tL q) (partnerQMaxN tR q) (false, 708, 0)
      (fun (fnd, lo, hi) qp =>
        match Nat.ble (qp + 1) 708 && regMaskN tL tR qp (partnerRegN q) with
        | true => match fnd with | true => (true, minN lo qp, maxN hi qp) | false => (true, qp, qp)
        | false => (fnd, lo, hi)) = res at hok hp ⊢
  rcases res with ⟨found, mn, mx⟩
  have hfold_bds : mn ≤ 708 ∧ mx ≤ 707 := by
    have hstep : ∀ k s (f : Bool) (lo hi : ℕ), lo ≤ 708 → hi ≤ 707 →
        (foldRangeAux (fun (fnd, lo, hi) qp =>
          match Nat.ble (qp + 1) 708 && regMaskN tL tR qp (partnerRegN q) with
          | true => match fnd with | true => (true, minN lo qp, maxN hi qp) | false => (true, qp, qp)
          | false => (fnd, lo, hi)) k s (f, lo, hi)).2.1 ≤ 708 ∧
        (foldRangeAux (fun (fnd, lo, hi) qp =>
          match Nat.ble (qp + 1) 708 && regMaskN tL tR qp (partnerRegN q) with
          | true => match fnd with | true => (true, minN lo qp, maxN hi qp) | false => (true, qp, qp)
          | false => (fnd, lo, hi)) k s (f, lo, hi)).2.2 ≤ 707 := by
      intro k; induction k with
      | zero => intro s f lo hi h1 h2; exact ⟨h1, h2⟩
      | succ k ih =>
        intro s f lo hi h1 h2
        unfold foldRangeAux
        cases hcond : (Nat.ble (s + 1) 708 && regMaskN tL tR s (partnerRegN q))
        · exact ih (s + 1) f lo hi h1 h2
        · have hs_le : s ≤ 707 := by
            have := Nat.le_of_ble_eq_true (bool_and_left hcond); omega
          cases f
          · exact ih (s + 1) true s s (by omega) hs_le
          · exact ih (s + 1) true (minN lo s) (maxN hi s)
              (by unfold minN; split <;> omega) (by unfold maxN; split <;> omega)
    unfold foldIcc at hfold_g
    cases hble : Nat.ble (partnerQMinN tL q) (partnerQMaxN tR q)
    · rw [hble] at hfold_g; dsimp only [foldRangeAux] at hfold_g
      rcases Prod.mk.inj hfold_g with ⟨_, hr⟩
      rcases Prod.mk.inj hr with ⟨hmn, hmx⟩
      subst hmn hmx; omega
    · rw [hble] at hfold_g
      dsimp only [] at hfold_g
      have hb := hstep (partnerQMaxN tR q + 1 - partnerQMinN tL q) (partnerQMinN tL q) false 708 0 (Nat.le_refl _) (by omega)
      rw [hfold_g] at hb; exact hb
  have hbit_eq : ∀ (b0 b1 : Bool) (mn mx ipm ipx : ℕ) (bs : Bool),
      mn < 1024 → mx < 1024 → ipm < 256 → ipx < 256 →
      let w := (match b0 with | true => 1 | false => 0) +
        ((match b1 with | true => 1 | false => 0) <<< 1) +
        (mn <<< 2) + (mx <<< 12) + (ipm <<< 22) + (ipx <<< 30) +
        ((match bs with | true => 1 | false => 0) <<< 38)
      Nat.beq (Nat.land w 1) 1 = b0 ∧
      Nat.land (w >>> 22) 255 = ipm ∧
      Nat.land (w >>> 30) 255 = ipx ∧
      Nat.beq (Nat.land (w >>> 38) 1) 1 = bs := by
    intro b0 b1 mn' mx' ipm' ipx' bs h1 h2 h3 h4
    have hipm_lt : ipm' < 2 ^ 8 := by omega
    have hipx_lt : ipx' < 2 ^ 8 := by omega
    have hbs_lt : (match bs with | true => 1 | false => 0) < 2 ^ 1 := by cases bs <;> decide
    have htb_w : ∀ k,
        ((match b0 with | true => 1 | false => 0) +
         ((match b1 with | true => 1 | false => 0) <<< 1) +
         (mn' <<< 2) + (mx' <<< 12) + (ipm' <<< 22) + (ipx' <<< 30) +
         ((match bs with | true => 1 | false => 0) <<< 38)).testBit k =
        if k = 0 then b0
        else if k = 1 then b1
        else if k < 12 then mn'.testBit (k - 2)
        else if k < 22 then mx'.testBit (k - 12)
        else if k < 30 then ipm'.testBit (k - 22)
        else if k < 38 then ipx'.testBit (k - 30)
        else if k = 38 then bs
        else false := by
      intro k
      let n0 := match b0 with | true => 1 | false => 0
      let n1 := match b1 with | true => 1 | false => 0
      let ns := match bs with | true => 1 | false => 0
      have hb0_lt : n0 < 2 ^ 1 := by cases b0 <;> decide
      have hb1_lt : n1 < 2 ^ 1 := by cases b1 <;> decide
      have hns_lt : ns < 2 ^ 1 := hbs_lt
      change (n0 + (n1 <<< 1) + (mn' <<< 2) + (mx' <<< 12) + (ipm' <<< 22) + (ipx' <<< 30) + (ns <<< 38)).testBit k = _
      simp only [Nat.shiftLeft_eq]
      have s1 : n0 + n1 * 2 ^ 1 < 2 ^ 2 := by omega
      have s2 : n0 + n1 * 2 ^ 1 + mn' * 2 ^ 2 < 2 ^ 12 := by omega
      have s3 : n0 + n1 * 2 ^ 1 + mn' * 2 ^ 2 + mx' * 2 ^ 12 < 2 ^ 22 := by omega
      have s4 : n0 + n1 * 2 ^ 1 + mn' * 2 ^ 2 + mx' * 2 ^ 12 + ipm' * 2 ^ 22 < 2 ^ 30 := by omega
      have s5 : n0 + n1 * 2 ^ 1 + mn' * 2 ^ 2 + mx' * 2 ^ 12 + ipm' * 2 ^ 22 + ipx' * 2 ^ 30 < 2 ^ 38 := by omega
      by_cases c38 : k < 38
      · rw [Nat.mul_comm ns (2 ^ 38), testBit_add_mul_two_pow_lt _ _ 38 k c38]
        by_cases c30 : k < 30
        · rw [Nat.mul_comm ipx' (2 ^ 30), testBit_add_mul_two_pow_lt _ _ 30 k c30]
          by_cases c22 : k < 22
          · rw [Nat.mul_comm ipm' (2 ^ 22), testBit_add_mul_two_pow_lt _ _ 22 k c22]
            by_cases c12 : k < 12
            · rw [Nat.mul_comm mx' (2 ^ 12), testBit_add_mul_two_pow_lt _ _ 12 k c12]
              by_cases c2 : k < 2
              · rw [Nat.mul_comm mn' (2 ^ 2), testBit_add_mul_two_pow_lt _ _ 2 k c2]
                by_cases c1 : k < 1
                · have hk0 : k = 0 := by omega
                  subst hk0; simp only [n0, n1]; cases b0 <;> cases b1 <;> simp [Nat.testBit_zero]
                · have hk1 : k = 1 := by omega
                  subst hk1; simp only [n0, n1]; cases b0 <;> cases b1 <;> simp [Nat.testBit_succ, Nat.testBit_zero]
              · rw [Nat.mul_comm mn' (2 ^ 2), testBit_add_mul_two_pow_ge _ _ 2 k s1 (by omega)]
                simp [show k ≠ 0 by omega, show k ≠ 1 by omega, c12]
            · rw [Nat.mul_comm mx' (2 ^ 12), testBit_add_mul_two_pow_ge _ _ 12 k s2 (by omega)]
              simp [show k ≠ 0 by omega, show k ≠ 1 by omega, c12, c22]
          · rw [Nat.mul_comm ipm' (2 ^ 22), testBit_add_mul_two_pow_ge _ _ 22 k s3 (by omega)]
            simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show ¬(k < 12) by omega, c22, c30]
        · rw [Nat.mul_comm ipx' (2 ^ 30), testBit_add_mul_two_pow_ge _ _ 30 k s4 (by omega)]
          simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show ¬(k < 12) by omega,
                show ¬(k < 22) by omega, c30, c38]
      · rw [Nat.mul_comm ns (2 ^ 38), testBit_add_mul_two_pow_ge _ _ 38 k s5 (by omega)]
        by_cases heq38 : k = 38
        · subst heq38; dsimp only [ns]; cases bs <;> simp
        · have hge39 : 1 ≤ k - 38 := by omega
          have hfalse : ns.testBit (k - 38) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hns_lt (Nat.pow_le_pow_right (by omega) hge39))
          simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show ¬(k < 12) by omega,
                show ¬(k < 22) by omega, show ¬(k < 30) by omega, c38, heq38, hfalse]
    have hland1_eq : ∀ w : ℕ, Nat.land w 1 = if w.testBit 0 then 1 else 0 := fun w => by
      apply Nat.eq_of_testBit_eq; intro k
      rw [land_eq_and, Nat.testBit_and, show (1 : ℕ) = 2 ^ 1 - 1 by decide, Nat.testBit_two_pow_sub_one]
      cases k with
      | zero => cases w.testBit 0 <;> decide
      | succ k' =>
        simp only [show ¬(k' + 1 < 1) by omega, decide_false, Bool.and_false]
        exact (Nat.testBit_lt_two_pow (by cases w.testBit 0 <;> exact Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k' + 1)))).symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := htb_w 0; simp only [↓reduceIte] at h0
      rw [hland1_eq, h0]; cases b0 <;> rfl
    · apply Nat.eq_of_testBit_eq; intro k
      rw [land_eq_and, Nat.testBit_and, Nat.testBit_shiftRight, htb_w (22 + k),
          show (255 : ℕ) = 2 ^ 8 - 1 by decide, Nat.testBit_two_pow_sub_one]
      by_cases hk : k < 8
      · simp [hk, show ¬(22 + k = 1) by omega,
              show ¬(22 + k < 12) by omega, show ¬(22 + k < 22) by omega, show 22 + k < 30 by omega]
      · simp [hk]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hipm_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))
    · apply Nat.eq_of_testBit_eq; intro k
      rw [land_eq_and, Nat.testBit_and, Nat.testBit_shiftRight, htb_w (30 + k),
          show (255 : ℕ) = 2 ^ 8 - 1 by decide, Nat.testBit_two_pow_sub_one]
      by_cases hk : k < 8
      · simp [hk, show ¬(30 + k = 1) by omega,
              show ¬(30 + k < 12) by omega, show ¬(30 + k < 22) by omega,
              show ¬(30 + k < 30) by omega, show 30 + k < 38 by omega]
      · simp [hk]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hipx_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))
    · have h38 := htb_w 38
      simp only [show ¬(38 = 0) by omega, show ¬(38 = 1) by omega, show ¬(38 < 12) by omega,
                 show ¬(38 < 22) by omega, show ¬(38 < 30) by omega, show ¬(38 < 38) by omega, ↓reduceIte] at h38
      rw [hland1_eq, Nat.testBit_shiftRight, Nat.add_zero, h38]; cases bs <;> rfl
  let spB := Nat.ble (16 * (145 + q) + 1) (3 * tL) && Nat.ble (3 * tR + 1) (16 * (852 + q))
  let hpB := Nat.ble (16 * (144 + q) + 1) (3 * tR) &&
    (Nat.ble (3 * tL + 1) (16 * (853 + q)) || Nat.ble 345 q) && found
  let spanB := !hpB || (Nat.ble (mx / 6) (mn / 6 + 1) && Nat.ble (mn / 6) (mx / 6) && Nat.ble (mx / 6 + 1) 118)
  have hf := hbit_eq hpB spB mn mx (mn / 6) (mx / 6) spanB (by omega) (by omega) (by omega) (by omega)
  dsimp only [spB, hpB, spanB] at hf
  have hfold_eq : ∀ (f : Bool × ℕ × ℕ → ℕ → Bool × ℕ × ℕ),
      (∀ a b c qp, f (a, b, c) qp =
        match Nat.ble (qp + 1) 708 && regMaskN tL tR qp (partnerRegN q) with
        | true => match a with | true => (true, minN b qp, maxN c qp) | false => (true, qp, qp)
        | false => (a, b, c)) →
      foldIcc (partnerQMinN tL q) (partnerQMaxN tR q) (false, 708, 0) f = (found, mn, mx) := by
    intro f hff
    have : f = (fun (fnd, lo, hi) qp =>
        match Nat.ble (qp + 1) 708 && regMaskN tL tR qp (partnerRegN q) with
        | true => match fnd with | true => (true, minN lo qp, maxN hi qp) | false => (true, qp, qp)
        | false => (fnd, lo, hi)) := funext fun ⟨a, b, c⟩ => funext fun qp => hff a b c qp
    rw [this]; exact hfold_g
  rw [hfold_eq _ (fun _ _ _ _ => rfl)] at hp hok ⊢
  dsimp only [] at hp hok ⊢
  have hp' : hpB = true := hf.1.symm.trans hp
  have hok' : spanB = true := hf.2.2.2.symm.trans hok
  dsimp only [hpB, spanB] at hp' hok'
  rw [hp'] at hok'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.ble_eq] at hok'
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.le_trans (Nat.le_of_eq hf.2.1) (Nat.le_trans (by omega : mn / 6 ≤ mx / 6) (Nat.le_of_eq hf.2.2.1.symm))
  · exact Nat.le_trans (Nat.le_of_eq hf.2.2.1) (Nat.le_trans (by omega : mx / 6 ≤ mn / 6 + 1) (Nat.add_le_add_right (Nat.le_of_eq hf.2.1.symm) 1))
  · exact Nat.le_trans (Nat.le_of_eq hf.2.2.1) (by omega : mx / 6 ≤ 117)

private theorem scanPartnerRowSpan_covers (tL tR pInfoW : ℕ)
    (hpw_eq : mkPInfoP tL tR = pInfoW)
    (hspan : checkPInfoSpan pInfoW = true)
    (qkLo nLanes : ℕ) (hEnd : qkLo + nLanes ≤ 708) :
    let (pLo, pHi) := scanPartnerRowSpan nLanes (pInfoW >>> (40 * qkLo)) 118 0
    ∀ qk, qkLo ≤ qk → qk < qkLo + nLanes →
      pInfoHasP (getPacked40 pInfoW qk) = true →
      let pw := getPacked40 pInfoW qk
      let ipm := pInfoIpm pw
      let ipx := pInfoIpx pw
      pLo ≤ ipm ∧ (match Nat.ble (ipm + 1) ipx with | true => ipm + 1 | false => ipm) ≤ pHi ∧
      pHi ≤ 117 := by
  have hpack_lt : ∀ q < 708, packPInfoVal tL tR q < 2 ^ 40 := by
    intro q _
    unfold packPInfoVal
    dsimp only []
    rcases hfold : foldIcc (partnerQMinN tL q) (partnerQMaxN tR q) (false, 708, 0) _ with ⟨found, mn, mx⟩
    have hb : mn ≤ 708 ∧ mx ≤ 707 := by
      have hstep : ∀ k s (f : Bool) (lo hi : ℕ), lo ≤ 708 → hi ≤ 707 →
          (foldRangeAux (fun (fnd, lo, hi) qp =>
            match Nat.ble (qp + 1) 708 && regMaskN tL tR qp (partnerRegN q) with
            | true => match fnd with | true => (true, minN lo qp, maxN hi qp) | false => (true, qp, qp)
            | false => (fnd, lo, hi)) k s (f, lo, hi)).2.1 ≤ 708 ∧
          (foldRangeAux (fun (fnd, lo, hi) qp =>
            match Nat.ble (qp + 1) 708 && regMaskN tL tR qp (partnerRegN q) with
            | true => match fnd with | true => (true, minN lo qp, maxN hi qp) | false => (true, qp, qp)
            | false => (fnd, lo, hi)) k s (f, lo, hi)).2.2 ≤ 707 := by
        intro k; induction k with
        | zero => intro s f lo hi h1 h2; exact ⟨h1, h2⟩
        | succ k ih =>
          intro s f lo hi h1 h2; unfold foldRangeAux
          cases hcond : (Nat.ble (s + 1) 708 && regMaskN tL tR s (partnerRegN q))
          · exact ih (s + 1) f lo hi h1 h2
          · have hs_le : s ≤ 707 := by have := Nat.le_of_ble_eq_true (bool_and_left hcond); omega
            cases f
            · exact ih (s + 1) true s s (by omega) hs_le
            · exact ih (s + 1) true (minN lo s) (maxN hi s)
                (by unfold minN; split <;> omega) (by unfold maxN; split <;> omega)
      unfold foldIcc at hfold
      cases hble : Nat.ble (partnerQMinN tL q) (partnerQMaxN tR q)
      · rw [hble] at hfold; dsimp only [foldRangeAux] at hfold
        rcases Prod.mk.inj hfold with ⟨_, hr⟩
        rcases Prod.mk.inj hr with ⟨hmn, hmx⟩; subst hmn hmx; omega
      · rw [hble] at hfold
        dsimp only [] at hfold hstep
        have hb := hstep (partnerQMaxN tR q + 1 - partnerQMinN tL q) (partnerQMinN tL q) false 708 0 (Nat.le_refl _) (by omega)
        have hfold' : foldRangeAux (fun (fnd, lo, hi) qp =>
            match Nat.ble (qp + 1) 708 && regMaskN tL tR qp (partnerRegN q) with
            | true => match fnd with | true => (true, minN lo qp, maxN hi qp) | false => (true, qp, qp)
            | false => (fnd, lo, hi))
            (partnerQMaxN tR q + 1 - partnerQMinN tL q) (partnerQMinN tL q) (false, 708, 0) = (found, mn, mx) := hfold
        rw [hfold'] at hb; exact hb
    have hmn_lt : mn < 1024 := by omega
    have hmx_lt : mx < 1024 := by omega
    have hipm_lt : mn / 6 < 256 := by omega
    have hipx_lt : mx / 6 < 256 := by omega
    have hpack_bound : ∀ b0 b1 bs : Bool,
        (match b0 with | true => 1 | false => 0) +
        ((match b1 with | true => 1 | false => 0) <<< 1) +
        (mn <<< 2) + (mx <<< 12) + ((mn / 6) <<< 22) + ((mx / 6) <<< 30) +
        ((match bs with | true => 1 | false => 0) <<< 38) < 2 ^ 40 := by
      intro b0 b1 bs
      have c0 : (match b0 with | true => 1 | false => 0) ≤ 1 := by cases b0 <;> decide
      have c1 : (match b1 with | true => 1 | false => 0) ≤ 1 := by cases b1 <;> decide
      have cs : (match bs with | true => 1 | false => 0) ≤ 1 := by cases bs <;> decide
      simp only [Nat.shiftLeft_eq]
      have h : 1 + 1 * 2 ^ 1 + 1023 * 2 ^ 2 + 1023 * 2 ^ 12 + 255 * 2 ^ 22 + 255 * 2 ^ 30 + 1 * 2 ^ 38 < 2 ^ 40 := by decide
      have hmn_le : mn ≤ 1023 := Nat.le_trans hb.1 (by decide)
      have hmx_le : mx ≤ 1023 := Nat.le_trans hb.2 (by decide)
      have hipm_le : mn / 6 ≤ 255 := Nat.le_trans (Nat.div_le_div_right hb.1) (by decide)
      have hipx_le : mx / 6 ≤ 255 := Nat.le_trans (Nat.div_le_div_right hb.2) (by decide)
      have m0 : (match b0 with | true => 1 | false => 0) ≤ 1 := c0
      have m1 : (match b1 with | true => 1 | false => 0) * 2 ^ 1 ≤ 1 * 2 ^ 1 := Nat.mul_le_mul_right _ c1
      have m2 : mn * 2 ^ 2 ≤ 1023 * 2 ^ 2 := Nat.mul_le_mul_right _ hmn_le
      have m3 : mx * 2 ^ 12 ≤ 1023 * 2 ^ 12 := Nat.mul_le_mul_right _ hmx_le
      have m4 : (mn / 6) * 2 ^ 22 ≤ 255 * 2 ^ 22 := Nat.mul_le_mul_right _ hipm_le
      have m5 : (mx / 6) * 2 ^ 30 ≤ 255 * 2 ^ 30 := Nat.mul_le_mul_right _ hipx_le
      have m6 : (match bs with | true => 1 | false => 0) * 2 ^ 38 ≤ 1 * 2 ^ 38 := Nat.mul_le_mul_right _ cs
      omega
    exact hpack_bound _ _ _
  have hspan_q : ∀ q < 708, pInfoHasP (getPacked40 pInfoW q) = true →
      pInfoIpm (getPacked40 pInfoW q) ≤ pInfoIpx (getPacked40 pInfoW q) ∧
      pInfoIpx (getPacked40 pInfoW q) ≤ pInfoIpm (getPacked40 pInfoW q) + 1 ∧
      pInfoIpx (getPacked40 pInfoW q) ≤ 117 := by
    intro q hq hp
    unfold checkPInfoSpan allRange at hspan
    have hok := allRangeAux_elim _ 708 0 hspan q (Nat.zero_le _) (by omega)
    have hget : getPacked40 pInfoW q = packPInfoVal tL tR q := by
      rw [← hpw_eq]; unfold getPacked40 mkPInfoP
      rw [show MASK40 = (1 <<< 40) - 1 by unfold MASK40; decide]
      exact getPacked_packStrictDC 40 708 10 _ hpack_lt (by omega) q hq
    rw [hget] at hok hp ⊢
    exact packPInfoVal_spanOk_imp tL tR q hok hp
  let stepF : (ℕ × ℕ) → ℕ → (ℕ × ℕ) := fun p qk =>
    let pw := getPacked40 pInfoW qk
    match pInfoHasP pw with
    | false => p
    | true =>
      let ipm := pInfoIpm pw
      let ipx := pInfoIpx pw
      let hiNeed := match Nat.ble (ipm + 1) ipx with | true => ipm + 1 | false => ipm
      (minN p.1 ipm, maxN p.2 hiNeed)
  have hfold_cov : ∀ rem s mn mx, s + rem ≤ 708 → mx ≤ 117 →
      let r := foldRangeAux stepF rem s (mn, mx)
      r.1 ≤ mn ∧ mx ≤ r.2 ∧ r.2 ≤ 117 ∧
      ∀ qk, s ≤ qk → qk < s + rem → pInfoHasP (getPacked40 pInfoW qk) = true →
        r.1 ≤ pInfoIpm (getPacked40 pInfoW qk) ∧
        (match Nat.ble (pInfoIpm (getPacked40 pInfoW qk) + 1) (pInfoIpx (getPacked40 pInfoW qk)) with
         | true => pInfoIpm (getPacked40 pInfoW qk) + 1 | false => pInfoIpm (getPacked40 pInfoW qk)) ≤ r.2 := by
    intro rem; induction rem with
    | zero => intro s mn mx _ hmx; exact ⟨Nat.le_refl _, Nat.le_refl _, hmx, fun _ h1 h2 _ => by omega⟩
    | succ rem ih =>
      intro s mn mx hle hmx
      unfold foldRangeAux
      dsimp only [stepF]
      cases hhp : pInfoHasP (getPacked40 pInfoW s)
      · have hr := ih (s + 1) mn mx (by omega) hmx
        exact ⟨hr.1, hr.2.1, hr.2.2.1, fun qk h1 h2 hp =>
          if heq : qk = s then by subst heq; rw [hhp] at hp; cases hp
          else hr.2.2.2 qk (by omega) (by omega) hp⟩
      · have hsq := hspan_q s (by omega) hhp
        have hhi_le : (match Nat.ble (pInfoIpm (getPacked40 pInfoW s) + 1) (pInfoIpx (getPacked40 pInfoW s)) with
            | true => pInfoIpm (getPacked40 pInfoW s) + 1 | false => pInfoIpm (getPacked40 pInfoW s)) ≤ 117 := by
          cases hb : Nat.ble (pInfoIpm (getPacked40 pInfoW s) + 1) (pInfoIpx (getPacked40 pInfoW s))
          · dsimp only []; omega
          · have hle_px : pInfoIpm (getPacked40 pInfoW s) + 1 ≤ pInfoIpx (getPacked40 pInfoW s) := Nat.le_of_ble_eq_true hb
            dsimp only []; exact Nat.le_trans hle_px hsq.2.2
        have hr := ih (s + 1) (minN mn (pInfoIpm (getPacked40 pInfoW s)))
          (maxN mx _) (by omega) (maxN_le hmx hhi_le)
        refine ⟨Nat.le_trans hr.1 (minN_le_left _ _),
                Nat.le_trans (maxN_ge_left _ _) hr.2.1,
                hr.2.2.1, fun qk h1 h2 hp => ?_⟩
        by_cases heq : qk = s
        · subst heq
          refine ⟨Nat.le_trans hr.1 (minN_le_right _ _),
                  Nat.le_trans (maxN_ge_right _ _) hr.2.1⟩
        · exact hr.2.2.2 qk (by omega) (by omega) hp
  rw [scanPartnerRowSpan_spec pInfoW nLanes qkLo 118 0]
  have hcov := hfold_cov nLanes qkLo 118 0 hEnd (by omega)
  dsimp only [] at hcov ⊢
  intro qk h1 h2 hp
  have hc := hcov.2.2.2 qk h1 h2 hp
  exact ⟨hc.1, hc.2, hcov.2.2.1⟩

private theorem stepUpperCols30_spec (colT : BTree ℕ) (i : ℕ) :
    ∀ (k j : ℕ),
      stepUpperCols30 (listOfFn (fun c => BTree.get 7 colT c >>> (30 * i)) k j) =
      (listOfFn (fun c => getPacked30 (BTree.get 7 colT c) i) k j,
       listOfFn (fun c => BTree.get 7 colT c >>> (30 * (i + 1))) k j)
  | 0, _ => rfl
  | k + 1, j => by
    unfold listOfFn stepUpperCols30
    repeat rw [withNat_eq]
    rw [stepUpperCols30_spec colT i k (j + 1), shr_step (BTree.get 7 colT j) 30 i]
    rfl

private theorem stepUpperColsSkip30_spec (colT : BTree ℕ) (i : ℕ) :
    ∀ (k j : ℕ),
      stepUpperColsSkip30 (listOfFn (fun c => BTree.get 7 colT c >>> (30 * i)) k j) =
      listOfFn (fun c => BTree.get 7 colT c >>> (30 * (i + 1))) k j
  | 0, _ => rfl
  | k + 1, j => by
    unfold listOfFn stepUpperColsSkip30
    rw [withNat_eq, shr_step (BTree.get 7 colT j) 30 i,
        stepUpperColsSkip30_spec colT i k (j + 1)]

private theorem buildH34RowsNeededAux_spec (colT : BTree ℕ) (iLo iHi pLo pHi : ℕ) :
    ∀ (rem i : ℕ) (acc : List ℕ), i + rem = 118 →
      buildH34RowsNeededAux SMEAR6_80 iLo iHi pLo pHi rem i
        (listOfFn (fun c => BTree.get 7 colT c) rem i)
        (listOfFn (fun c => BTree.get 7 colT c >>> (30 * i)) rem i)
        acc =
      acc.reverse ++ listOfFn (fun r =>
        match (Nat.ble iLo r && Nat.ble r iHi) || (Nat.ble pLo r && Nat.ble pHi 117 && Nat.ble r pHi) with
        | true => mkH34Row80 colT r
        | false => 0) rem i
  | 0, _, acc, _ => by unfold buildH34RowsNeededAux listOfFn; simp
  | rem + 1, i, acc, hi => by
    unfold buildH34RowsNeededAux listOfFn
    cases hneed : ((Nat.ble iLo i && Nat.ble i iHi) || (Nat.ble pLo i && Nat.ble pHi 117 && Nat.ble i pHi))
    · dsimp only []
      rw [stepUpperColsSkip30_spec colT i rem (i + 1),
          buildH34RowsNeededAux_spec colT iLo iHi pLo pHi rem (i + 1) (0 :: acc) (by omega)]
      simp [List.reverse_cons, List.append_assoc]
    · dsimp only []
      repeat rw [withNat_eq]
      rw [stepUpperCols30_spec colT i rem (i + 1)]
      dsimp only []
      have hlow := unpackPrefix30Rev_eq i (BTree.get 7 colT i) 0 []
      simp only [Nat.mul_zero, Nat.shiftRight_zero, List.append_nil] at hlow
      have hrow_vals :
          prependRev (unpackPrefix30Rev i (BTree.get 7 colT i) [])
            (Nat.land (BTree.get 7 colT i >>> (30 * i)) MASK30 ::
             listOfFn (fun c => getPacked30 (BTree.get 7 colT c) i) rem (i + 1)) =
          listOfFn (fun j =>
            match Nat.ble i j with
            | true => getPacked30 (BTree.get 7 colT j) i
            | false => getPacked30 (BTree.get 7 colT i) j) 118 0 := by
        rw [hlow, prependRev_eq, List.reverse_reverse]
        have h1 : listOfFn (fun j => getPacked30 (BTree.get 7 colT i) j) i 0 =
            listOfFn (fun j =>
              match Nat.ble i j with
              | true => getPacked30 (BTree.get 7 colT j) i
              | false => getPacked30 (BTree.get 7 colT i) j) i 0 :=
          listOfFn_congr i 0 fun j _ hj => by
            have hb : Nat.ble i j = false := ble_false_of_not_le (by omega)
            rw [hb]
        have h2 : getPacked30 (BTree.get 7 colT i) i ::
            listOfFn (fun c => getPacked30 (BTree.get 7 colT c) i) rem (i + 1) =
            listOfFn (fun j =>
              match Nat.ble i j with
              | true => getPacked30 (BTree.get 7 colT j) i
              | false => getPacked30 (BTree.get 7 colT i) j) (rem + 1) i := by
          show getPacked30 (BTree.get 7 colT i) i :: _ =
            (match Nat.ble i i with | true => getPacked30 (BTree.get 7 colT i) i | false => getPacked30 (BTree.get 7 colT i) i) :: _
          rw [Nat.ble_eq.mpr (Nat.le_refl i)]
          exact congrArg _ (listOfFn_congr rem (i + 1) fun j h1 _ => by
            have hb : Nat.ble i j = true := Nat.ble_eq.mpr (by omega)
            rw [hb])
        have hadd := listOfFn_add (fun j =>
          match Nat.ble i j with
          | true => getPacked30 (BTree.get 7 colT j) i
          | false => getPacked30 (BTree.get 7 colT i) j) i (rem + 1) 0
        simp only [Nat.zero_add, hi] at hadd
        rw [hadd, ← h1, ← h2]
        rfl
      rw [hrow_vals, packListDC_eq_packStrictDC]
      change buildH34RowsNeededAux SMEAR6_80 iLo iHi pLo pHi rem (i + 1) _ _ (mkH34Row80 colT i :: acc) = _
      rw [buildH34RowsNeededAux_spec colT iLo iHi pLo pHi rem (i + 1) _ (by omega)]
      simp [List.reverse_cons, List.append_assoc]

private theorem buildAdjMinNeeded_eq (pLo pHi : ℕ) (f : ℕ → ℕ) :
    ∀ (k i : ℕ),
      buildAdjMinNeeded G80_708 pLo pHi i (listOfFn f k i) =
      match k with
      | 0 => []
      | m + 1 => listOfFn (fun r =>
          match Nat.ble pLo r && Nat.ble (r + 1) pHi && Nat.ble pHi 117 with
          | true => swarMin80 G80_708 (f r) (f (r + 1))
          | false => 0) m i
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, i => by
    rw [show listOfFn f (m + 2) i = f i :: f (i + 1) :: listOfFn f m (i + 2) from rfl]
    unfold buildAdjMinNeeded; dsimp only []
    have ih := buildAdjMinNeeded_eq pLo pHi f (m + 1) (i + 1)
    rw [show listOfFn f (m + 1) (i + 1) = f (i + 1) :: listOfFn f m (i + 2) from rfl] at ih
    cases h : (Nat.ble pLo i && Nat.ble (i + 1) pHi && Nat.ble pHi 117)
    · dsimp only []; rw [ih]; dsimp only [listOfFn]; simp only [h]
    · dsimp only []; rw [withNat_eq, swarMin80S_eq, ih]; dsimp only [listOfFn]; simp only [h]

private theorem buildAdjMaxNeeded_eq (pLo pHi : ℕ) (f : ℕ → ℕ) :
    ∀ (k i : ℕ),
      buildAdjMaxNeeded G80_708 pLo pHi i (listOfFn f k i) =
      match k with
      | 0 => []
      | m + 1 => listOfFn (fun r =>
          match Nat.ble pLo r && Nat.ble (r + 1) pHi && Nat.ble pHi 117 with
          | true => swarMax80 G80_708 (f r) (f (r + 1))
          | false => 0) m i
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, i => by
    rw [show listOfFn f (m + 2) i = f i :: f (i + 1) :: listOfFn f m (i + 2) from rfl]
    unfold buildAdjMaxNeeded; dsimp only []
    have ih := buildAdjMaxNeeded_eq pLo pHi f (m + 1) (i + 1)
    rw [show listOfFn f (m + 1) (i + 1) = f (i + 1) :: listOfFn f m (i + 2) from rfl] at ih
    cases h : (Nat.ble pLo i && Nat.ble (i + 1) pHi && Nat.ble pHi 117)
    · dsimp only []; rw [ih]; dsimp only [listOfFn]; simp only [h]
    · dsimp only []; rw [withNat_eq, swarMax80S_eq, ih]; dsimp only [listOfFn]; simp only [h]

private theorem mkFMRow80DC_eq (fRow : ℕ) :
    mkFMRow80DC FM_BASE_VEC SMEAR6_80 fRow = mkFMRow80 fRow := by
  unfold mkFMRow80DC mkFMRow80
  have hu := unpackRow18ScaledRev_eq 118 fRow 0 []
  simp only [Nat.mul_zero, Nat.shiftRight_zero, List.append_nil] at hu
  rw [hu, List.reverse_reverse]
  dsimp only []
  rw [packListDC_eq_packStrictDC]

private theorem buildARadAndAzLists_spec (aLoW aHiW z_packed : ℕ) :
    ∀ (rem i : ℕ) (accRad accHiZ accAz : List ℕ), i + rem = 118 →
      buildARadAndAzLists rem (aLoW >>> (120 * i)) (aHiW >>> (120 * i)) (z_packed >>> (20 * i))
        accRad accHiZ accAz =
      (accRad.reverse ++ listOfFn (fun j => getPacked24 (mkAHiSP aHiW) j - getPacked24 (mkALoSP aLoW) j) rem i,
       accHiZ.reverse ++ listOfFn (fun j => getPacked44 (mkAHiZP (mkAHiSP aHiW) z_packed) j) rem i,
       accAz.reverse ++ listOfFn (fun j =>
         foldRange 6 0 (fun acc sl => maxN acc (getPacked20 aHiW (6 * j + sl))) * getPacked20 z_packed j) rem i)
  | 0, _, accRad, accHiZ, accAz, _ => by unfold buildARadAndAzLists listOfFn; simp
  | rem + 1, i, accRad, accHiZ, accAz, hi => by
    unfold buildARadAndAzLists listOfFn
    repeat rw [withNat_eq]
    rw [shr_step aLoW 120 i, shr_step aHiW 120 i, shr_step z_packed 20 i]
    have hlo : Nat.land (aLoW >>> (120 * i)) MASK20 + Nat.land ((aLoW >>> (120 * i)) >>> 20) MASK20 +
        Nat.land ((aLoW >>> (120 * i)) >>> 40) MASK20 + Nat.land ((aLoW >>> (120 * i)) >>> 60) MASK20 +
        Nat.land ((aLoW >>> (120 * i)) >>> 80) MASK20 + Nat.land ((aLoW >>> (120 * i)) >>> 100) MASK20 =
        getPacked24 (mkALoSP aLoW) i := by
      rw [getPacked24_mkALoSP aLoW i (by omega), sumRangeN_6_getPacked20_eq]
    have hhi : Nat.land (aHiW >>> (120 * i)) MASK20 + Nat.land ((aHiW >>> (120 * i)) >>> 20) MASK20 +
        Nat.land ((aHiW >>> (120 * i)) >>> 40) MASK20 + Nat.land ((aHiW >>> (120 * i)) >>> 60) MASK20 +
        Nat.land ((aHiW >>> (120 * i)) >>> 80) MASK20 + Nat.land ((aHiW >>> (120 * i)) >>> 100) MASK20 =
        getPacked24 (mkAHiSP aHiW) i := by
      rw [getPacked24_mkAHiSP aHiW i (by omega), sumRangeN_6_getPacked20_eq]
    have hmax : maxN (maxN (maxN (Nat.land (aHiW >>> (120 * i)) MASK20) (Nat.land ((aHiW >>> (120 * i)) >>> 20) MASK20))
                          (maxN (Nat.land ((aHiW >>> (120 * i)) >>> 40) MASK20) (Nat.land ((aHiW >>> (120 * i)) >>> 60) MASK20)))
                     (maxN (Nat.land ((aHiW >>> (120 * i)) >>> 80) MASK20) (Nat.land ((aHiW >>> (120 * i)) >>> 100) MASK20)) =
        foldRange 6 0 (fun acc sl => maxN acc (getPacked20 aHiW (6 * i + sl))) := by
      unfold foldRange getPacked20
      simp only [foldRangeAux, shr_add_eq,
        show 120 * i = 20 * (6 * i) by omega,
        show 20 * (6 * i) + 20 = 20 * (6 * i + 1) by omega,
        show 20 * (6 * i) + 40 = 20 * (6 * i + 2) by omega,
        show 20 * (6 * i) + 60 = 20 * (6 * i + 3) by omega,
        show 20 * (6 * i) + 80 = 20 * (6 * i + 4) by omega,
        show 20 * (6 * i) + 100 = 20 * (6 * i + 5) by omega,
        Nat.add_zero, maxN_zero_left, maxN_assoc]
    have haz : getPacked24 (mkAHiSP aHiW) i * Nat.land (z_packed >>> (20 * i)) MASK20 =
        getPacked44 (mkAHiZP (mkAHiSP aHiW) z_packed) i := by
      rw [getPacked44_mkAHiZP aHiW z_packed i (by omega)]; rfl
    rw [hlo, hhi, hmax, haz,
        show (z_packed >>> (20 * i)).land MASK20 = getPacked20 z_packed i from rfl,
        buildARadAndAzLists_spec aLoW aHiW z_packed rem (i + 1) _ _ _ (by omega)]
    simp [List.reverse_cons, List.append_assoc]

private theorem rbPostShiftLoop_eq (daMax m1V fRow z_packed aHiW aHiZP azMaxP aRad2_i : ℕ) :
    ∀ (rem j daAcc m1Acc gAcc : ℕ),
      rbPostShiftLoop rem (daMax >>> (480 * j)) (m1V >>> (480 * j))
        (fRow >>> (18 * j)) (z_packed >>> (20 * j)) (aHiW >>> (120 * j))
        (aHiZP >>> (44 * j)) (azMaxP >>> (44 * j)) aRad2_i daAcc m1Acc gAcc =
      (sumRangeNAux (fun u => Nat.land (daMax >>> (480 * u)) MASK80 * getPacked44 azMaxP u) rem j daAcc,
       sumRangeNAux (fun u =>
         let zj := getPacked20 z_packed u
         let b := 6 * u
         let sh := 480 * u
         (Nat.land (m1V >>> sh) MASK80 * getPacked20 aHiW b +
          Nat.land (m1V >>> (sh + 80)) MASK80 * getPacked20 aHiW (b + 1) +
          Nat.land (m1V >>> (sh + 160)) MASK80 * getPacked20 aHiW (b + 2) +
          Nat.land (m1V >>> (sh + 240)) MASK80 * getPacked20 aHiW (b + 3) +
          Nat.land (m1V >>> (sh + 320)) MASK80 * getPacked20 aHiW (b + 4) +
          Nat.land (m1V >>> (sh + 400)) MASK80 * getPacked20 aHiW (b + 5)) * zj) rem j m1Acc,
       sumRangeNAux (fun u =>
         aRad2_i * absDiffN (getPacked18 fRow u) 50000 * getPacked44 aHiZP u) rem j gAcc)
  | 0, _, _, _, _ => rfl
  | rem + 1, j, daAcc, m1Acc, gAcc => by
    unfold rbPostShiftLoop sumRangeNAux
    repeat rw [withNat_eq]
    rw [shr_step daMax 480 j, shr_step m1V 480 j, shr_step fRow 18 j,
        shr_step z_packed 20 j, shr_step aHiW 120 j, shr_step aHiZP 44 j, shr_step azMaxP 44 j]
    simp only [shr_add_eq,
      show 120 * j = 20 * (6 * j) by omega,
      show 20 * (6 * j) + 20 = 20 * (6 * j + 1) by omega,
      show 20 * (6 * j) + 40 = 20 * (6 * j + 2) by omega,
      show 20 * (6 * j) + 60 = 20 * (6 * j + 3) by omega,
      show 20 * (6 * j) + 80 = 20 * (6 * j + 4) by omega,
      show 20 * (6 * j) + 100 = 20 * (6 * j + 5) by omega]
    exact rbPostShiftLoop_eq daMax m1V fRow z_packed aHiW aHiZP azMaxP aRad2_i rem (j + 1) _ _ _

private theorem rangeMask80_lt_end (a b : ℕ) :
    rangeMask80 a b < 2 ^ (80 * (minN b 707 + 1)) := by
  unfold rangeMask80
  cases Nat.ble a b
  · exact Nat.two_pow_pos _
  · dsimp only []
    cases hle : Nat.ble a (minN b 707)
    · exact Nat.two_pow_pos _
    · have hab := Nat.le_of_ble_eq_true hle
      rw [Nat.shiftLeft_eq, one_shiftLeft_eq_pow]
      have hlt1 : 2 ^ (80 * (minN b 707 + 1 - a)) - 1 < 2 ^ (80 * (minN b 707 + 1 - a)) :=
        Nat.sub_lt (Nat.two_pow_pos _) (by omega)
      have hmul := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.two_pow_pos (80 * a))
      rwa [← Nat.pow_add, show 80 * (minN b 707 + 1 - a) + 80 * a = 80 * (minN b 707 + 1) by omega] at hmul

private theorem rangeMask80_dvd_start (a b : ℕ) :
    2 ^ (80 * a) ∣ rangeMask80 a b := by
  unfold rangeMask80
  cases Nat.ble a b
  · exact Nat.dvd_zero _
  · dsimp only []
    cases Nat.ble a (minN b 707)
    · exact Nat.dvd_zero _
    · rw [Nat.shiftLeft_eq]; exact ⟨_, Nat.mul_comm _ _⟩

private theorem add_disjoint_lt_le {x y k M : ℕ} (hkM : k ≤ M)
    (hx : x < 2 ^ k) (hy : y < 2 ^ M) (hdvd : 2 ^ k ∣ y) :
    x + y < 2 ^ M := by
  rcases hdvd with ⟨q, rfl⟩
  have hq_lt : q < 2 ^ (M - k) := by
    have : 2 ^ k * q < 2 ^ k * 2 ^ (M - k) := by
      rw [← Nat.pow_add, show k + (M - k) = M by omega]; exact hy
    exact Nat.lt_of_mul_lt_mul_left this
  have h1 : x + 2 ^ k * q < 2 ^ k * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have h2 : 2 ^ k * (q + 1) ≤ 2 ^ k * 2 ^ (M - k) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hq_lt)
  rw [← Nat.pow_add, show k + (M - k) = M by omega] at h2
  omega

private theorem rbSixLaneStepZ_spec
    (tL tR aHiW aLoW pInfoW btW : ℕ) (htLR : tL ≤ tR)
    (h34LoT h34HiT h34LoAdjT h34HiAdjT : BTree ℕ)
    (h34LoS h34HiS h34LoAdjS h34HiAdjS : BTree ℕ)
    (pLo pHi : ℕ)
    (hLo_eq : ∀ r, (pLo ≤ r ∧ r ≤ pHi ∧ pHi ≤ 117) → BTree.get 7 h34LoT r = BTree.get 7 h34LoS r)
    (hHi_eq : ∀ r, (pLo ≤ r ∧ r ≤ pHi ∧ pHi ≤ 117) → BTree.get 7 h34HiT r = BTree.get 7 h34HiS r)
    (hLoA_eq : ∀ r, (pLo ≤ r ∧ r + 1 ≤ pHi ∧ pHi ≤ 117) → BTree.get 7 h34LoAdjT r = BTree.get 7 h34LoAdjS r)
    (hHiA_eq : ∀ r, (pLo ≤ r ∧ r + 1 ≤ pHi ∧ pHi ≤ 117) → BTree.get 7 h34HiAdjT r = BTree.get 7 h34HiAdjS r)
    (hLo_b : ∀ q < 708, getPacked20 aLoW q ≤ 350000)
    (hHi_b : ∀ q < 708, getPacked20 aHiW q ≤ 350000)
    (h2HiAllW h2Hi228W h2LoAllW : ℕ)
    (wStart wLen sk qk : ℕ) (hqk : qk = wStart + sk) (hqk_lt : qk < 708)
    (hwLen : wLen ≤ 2 ^ 10) (hwEnd : wStart + wLen ≤ 1415) (hsk : sk + 708 ≤ wLen)
    (hh2_1 : h2HiAllW = packStrictDC 80 wLen (fun k => h2HiAllVal tL tR aHiW (wStart + k)) 10 0)
    (hh2_2 : h2Hi228W = packStrictDC 80 wLen (fun k => h2Hi228Val tL tR aHiW (wStart + k)) 10 0)
    (hh2_3 : h2LoAllW = packStrictDC 80 wLen (fun k => h2LoAllVal tL tR aLoW (wStart + k)) 10 0)
    (hp_cov : pInfoHasP (getPacked40 pInfoW qk) = true →
      let pw := getPacked40 pInfoW qk
      let ipm := pInfoIpm pw
      let ipx := pInfoIpx pw
      pLo ≤ ipm ∧ (match Nat.ble (ipm + 1) ipx with | true => ipm + 1 | false => ipm) ≤ pHi ∧ pHi ≤ 117)
    (fmV h34lV h34hV : ℕ)
    (okR : Bool) (daM lpA lnA hpA hnA : ℕ) :
    let h2HiAllV := packStrictDC 80 1415 (h2HiAllVal tL tR aHiW) 11 0
    let h2Hi228V := packStrictDC 80 1415 (h2Hi228Val tL tR aHiW) 11 0
    let h2LoAllV := packStrictDC 80 1415 (h2LoAllVal tL tR aLoW) 11 0
    let h2pHiAllV := packStrictDCRev 80 708 (h2pHiAllVal aHiW) 10
    let h2pHi228V := packStrictDCRev 80 708 (h2pHi228Val aHiW) 10
    let h2pLoAllV := packStrictDCRev 80 708 (h2pLoAllVal aLoW) 10
    let L0 := (3 * tL) / 16
    let R0 := (3 * tR) / 16
    let res := rbSixLaneStepZ G80_708 ALL708_80 LO228_80 HI480_80 MASK6_80 G6_80
      OFF_12_VEC BLO_MIN_VEC BHI_MAX_VEC L0 R0 aHiW aLoW
      h34LoT h34HiT h34LoAdjT h34HiAdjT fmV h34lV h34hV qk
      (aLoW >>> (20 * qk)) (aHiW >>> (20 * qk)) (pInfoW >>> (40 * qk)) (btW >>> (128 * qk))
      (h2HiAllW >>> (80 * sk)) (h2Hi228W >>> (80 * sk)) (h2LoAllW >>> (80 * sk))
      (h2pRoll (h2pHiAllVal aHiW) qk) (h2pRoll (h2pHi228Val aHiW) qk) (h2pRoll (h2pLoAllVal aLoW) qk)
      okR daM lpA lnA hpA hnA
    res.qk = qk + 1 ∧
    res.aLoRem = aLoW >>> (20 * (qk + 1)) ∧
    res.aHiRem = aHiW >>> (20 * (qk + 1)) ∧
    res.pInfoRem = pInfoW >>> (40 * (qk + 1)) ∧
    res.btRem = btW >>> (128 * (qk + 1)) ∧
    res.h2AllRem = h2HiAllW >>> (80 * (sk + 1)) ∧
    res.h2228Rem = h2Hi228W >>> (80 * (sk + 1)) ∧
    res.h2LoRem = h2LoAllW >>> (80 * (sk + 1)) ∧
    res.vPAll = h2pRoll (h2pHiAllVal aHiW) (qk + 1) ∧
    res.vP228 = h2pRoll (h2pHi228Val aHiW) (qk + 1) ∧
    res.vPLo = h2pRoll (h2pLoAllVal aLoW) (qk + 1) ∧
    (res.okR, res.daM, res.lpA, res.lnA, res.hpA, res.hnA) =
      (let sh := 80 * qk
       let h2hV :=
         match Nat.ble 228 qk with
         | true => Nat.land (h2HiAllV >>> sh) ALL708_80
         | false => Nat.land (h2Hi228V >>> sh) LO228_80 + Nat.land (h2HiAllV >>> sh) HI480_80
       let m1 := match Nat.ble 228 qk with
         | true =>
           let a1 := match Nat.ble (216 + 2 * qk) (R0 + 1) with
             | true => R0 + 1 - (216 + 2 * qk) | false => 0
           rangeMask80 a1 (qk - 1)
         | false => 0
       let a2 := maxN (maxN 228 (qk + 1))
         (match Nat.ble (216 + qk) R0 with | true => (R0 - (216 + qk)) / 2 + 1 | false => 0)
       let m2 := rangeMask80 a2 707
       let mx3 := maxN 228 (qk + 1)
       let m3 := match Nat.ble (218 + qk + mx3) L0 && Nat.ble (219 + qk) L0 with
         | true => rangeMask80 0 (minN (L0 - (218 + qk + mx3)) ((L0 - (219 + qk)) / 2))
         | false => 0
       let h2lV := Nat.land (h2LoAllV >>> sh) (m1 + m2 + m3)
       let bdl := btBdlGet btW qk
       let bdh := btBdhGet btW qk
       let t1l := (h2lV * 100 + h34lV) * bdl
       let t1h := (h2hV * 100 + h34hV) * bdh
       let pw := getPacked40 pInfoW qk
       let (t2l, t2h) :=
         match pInfoHasP pw with
         | false => (0, 0)
         | true =>
           let strictP := pInfoStrictP pw
           let qpm := pInfoQpm pw
           let qpx := pInfoQpx pw
           let ipm := pInfoIpm pw
           let ipx := pInfoIpx pw
           let h34plV :=
             match strictP with
             | false => 0
             | true =>
               match Nat.ble (ipm + 1) ipx with
               | true => BTree.get 7 h34LoAdjS ipm
               | false => BTree.get 7 h34LoS ipm
           let h34phV :=
             match Nat.ble (ipm + 1) ipx with
             | true => BTree.get 7 h34HiAdjS ipm
             | false => BTree.get 7 h34HiS ipm
           let rsh := 80 * (707 - qk)
           let h2phV :=
             match Nat.ble 228 qpx with
             | true => Nat.land (h2pHiAllV >>> rsh) ALL708_80
             | false => Nat.land (h2pHi228V >>> rsh) LO228_80 + Nat.land (h2pHiAllV >>> rsh) HI480_80
           let h2plV :=
             match strictP && Nat.ble 73 qk with
             | false => 0
             | true =>
               let qk73 := qk - 73
               let mp1 := match Nat.ble 228 qpm with
                 | true =>
                   let p1a := match Nat.ble (70 + qpm) qk with
                     | true => qk - (70 + qpm) | false => 0
                   rangeMask80 p1a (minN (qpm - 1) qk73)
                 | false => 0
               let p2a := maxN (maxN 228 (qpx + 1))
                 (match Nat.ble 69 qk with | true => (qk - 69) / 2 | false => 0)
               let mp2 := rangeMask80 p2a qk73
               let pmx3 := maxN 228 (qpx + 1)
               let mp3 := match Nat.ble (73 + pmx3) qk && Nat.ble 74 qk with
                 | true => rangeMask80 0 (minN (qk - (73 + pmx3)) ((qk - 74) / 2))
                 | false => 0
               Nat.land (h2pLoAllV >>> rsh) (mp1 + mp2 + mp3)
           let bol := btBolGet btW qk
           let boh := btBohGet btW qk
           ((h2plV * 100 + h34plV) * bol, (h2phV * 100 + h34phV) * boh)
       let bloV := OFF_12_VEC + t1l - t2h
       let bhiV := OFF_12_VEC + t1h - t2l
       let okB := swarLe G80_708 BLO_MIN_VEC bloV && swarLe G80_708 bloV bhiV &&
         swarLe G80_708 bhiV BHI_MAX_VEC
       let (posH, negH) := swarPosNeg80 G80_708 bhiV fmV
       let (posL, negL) := swarPosNeg80 G80_708 bloV fmV
       let rad := swarMax80 G80_708 (posH + negH) (posL + negL)
       let radS6 := Nat.land
         (rad + (rad >>> 80) + (rad >>> 160) + (rad >>> 240) + (rad >>> 320) + (rad >>> 400))
         MASK6_80
       let daM' := swarMax80 G6_80 daM radS6
       let al := getPacked20 aLoW qk
       let ah := getPacked20 aHiW qk
       (okR && okB, daM', lpA + posL * al, lnA + negL * ah, hpA + posH * ah, hnA + negH * al)) := by
  have hfold_max_lt : ∀ (f : ℕ → ℕ) (lo hi : ℕ), (∀ q < 708, f q ≤ 350000) → hi < 708 →
      foldIcc lo hi 0 (fun acc qz => maxN acc (f qz)) < 2 ^ 80 := by
    intro f lo hi hfb hhi
    have : ∀ k s acc, s + k ≤ 708 → acc < 2 ^ 80 →
        foldRangeAux (fun a r => maxN a (f r)) k s acc < 2 ^ 80 := by
      intro k; induction k with
      | zero => intro s acc _ ha; simpa [foldRangeAux] using ha
      | succ k ih =>
        intro s acc hsk ha
        unfold foldRangeAux
        exact ih (s + 1) _ (by omega) (by have := hfb s (by omega); unfold maxN; split <;> omega)
    unfold foldIcc; cases hb : Nat.ble lo hi
    · exact Nat.two_pow_pos 80
    · exact this _ _ 0 (by have := Nat.le_of_ble_eq_true hb; omega) (Nat.two_pow_pos 80)
  have hmin707 : ∀ x, minN 707 x < 708 := fun x => by
    unfold minN; cases h : Nat.ble 707 x <;> dsimp only []
    · have := lt_of_ble_false h; omega
    · omega
  have hh2_1_lt : ∀ k < 1415, h2HiAllVal tL tR aHiW k < 2 ^ 80 := fun k _ => by
    unfold h2HiAllVal; dsimp only []; cases Nat.ble _ _
    · exact Nat.two_pow_pos 80
    · exact hfold_max_lt _ _ _ hHi_b (hmin707 _)
  have hh2_2_lt : ∀ k < 1415, h2Hi228Val tL tR aHiW k < 2 ^ 80 := fun k _ => by
    unfold h2Hi228Val; dsimp only []; cases Nat.ble _ _
    · exact Nat.two_pow_pos 80
    · exact hfold_max_lt _ _ _ hHi_b (hmin707 _)
  have hh2_3_lt : ∀ k < 1415, h2LoAllVal tL tR aLoW k < 2 ^ 80 := fun k _ => by
    unfold h2LoAllVal; dsimp only []
    cases Nat.ble _ _; · exact Nat.two_pow_pos 80
    · cases Nat.ble _ _; · exact Nat.two_pow_pos 80
      · cases Nat.ble _ _; · exact Nat.two_pow_pos 80
        · cases Nat.ble _ _; · exact Nat.two_pow_pos 80
          · simp only [Bool.true_and, Bool.and_true]
            unfold foldIcc
            split
            · exact Nat.two_pow_pos 80
            · refine Nat.lt_of_le_of_lt ?_ (by decide : 350001 < 2 ^ 80)
              split
              · exact foldIcc_minN_le _ _ _ 350001 (Nat.le_refl _)
              · exact Nat.le_refl _
  have hh2p_1_lt : ∀ k < 708, h2pHiAllVal aHiW k < 2 ^ 80 := fun k _ => by
    unfold h2pHiAllVal; dsimp only []; cases Nat.ble _ _
    · exact Nat.two_pow_pos 80
    · exact hfold_max_lt _ _ _ hHi_b (hmin707 _)
  have hh2p_2_lt : ∀ k < 708, h2pHi228Val aHiW k < 2 ^ 80 := fun k _ => by
    unfold h2pHi228Val; dsimp only []; cases Nat.ble _ _
    · exact Nat.two_pow_pos 80
    · exact hfold_max_lt _ _ _ hHi_b (hmin707 _)
  have hh2p_3_lt : ∀ k < 708, h2pLoAllVal aLoW k < 2 ^ 80 := fun k _ => by
    unfold h2pLoAllVal; dsimp only []
    cases Nat.ble _ _; · exact Nat.two_pow_pos 80
    · cases Nat.ble _ _; · exact Nat.two_pow_pos 80
      · simp only [Bool.and_true]
        unfold foldIcc; cases Nat.ble _ _; · exact (by decide : 350001 < 2 ^ 80)
        · exact Nat.lt_of_le_of_lt (foldIcc_minN_le _ _ _ 350001 (Nat.le_refl _)) (by decide : 350001 < 2 ^ 80)
  have hlt_eq : ∀ (x n : ℕ), x = (1 <<< n) - 1 → x < 2 ^ n := fun _ n hx => hx ▸ one_shl_sub_one_lt_pow n
  have hall_lt : ALL708_80 < 2 ^ (80 * 708) := by
    have h1 : ∀ n, (1 <<< n) - 1 < 2 ^ n := one_shl_sub_one_lt_pow
    unfold ALL708_80
    generalize 80 * 708 = K
    exact h1 K
  have hlo228_lt : LO228_80 < 2 ^ (80 * 708) := by
    have h1 : ∀ a b, a ≤ b → (1 <<< a) - 1 < 2 ^ b := fun a b h =>
      Nat.lt_of_lt_of_le (one_shl_sub_one_lt_pow a) (Nat.pow_le_pow_right (by omega) h)
    have hle : 80 * 228 ≤ 80 * 708 := by omega
    unfold LO228_80
    generalize 80 * 228 = J, 80 * 708 = K at hle ⊢
    exact h1 J K hle
  have hhi480_lt : HI480_80 < 2 ^ (80 * 708) := by
    unfold HI480_80
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hall_lt
  have hpos_k : 0 < 2 ^ (80 * 708) := by
    have h : ∀ n, 0 < 2 ^ n := Nat.two_pow_pos
    generalize 80 * 708 = K
    exact h K
  have hrm_lt : ∀ a b, rangeMask80 a b < 2 ^ (80 * 708) := by
    intro a b; unfold rangeMask80
    cases Nat.ble a b
    · exact hpos_k
    · dsimp only []
      cases hle : Nat.ble a (minN b 707)
      · exact hpos_k
      · have hab := Nat.le_of_ble_eq_true hle
        have hb' : minN b 707 ≤ 707 := by
          unfold minN; cases h : Nat.ble b 707 <;> dsimp only []
          · have := lt_of_ble_false h; omega
          · exact Nat.le_of_ble_eq_true h
        rw [Nat.shiftLeft_eq, one_shiftLeft_eq_pow]
        have hlt1 : 2 ^ (80 * (minN b 707 + 1 - a)) - 1 < 2 ^ (80 * (minN b 707 + 1 - a)) :=
          Nat.sub_lt (Nat.two_pow_pos _) (by omega)
        have hmul := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.two_pow_pos (80 * a))
        rw [← Nat.pow_add, show 80 * (minN b 707 + 1 - a) + 80 * a = 80 * (minN b 707 + 1) by omega] at hmul
        have hpow_le : ∀ x y, x ≤ y → 2 ^ x ≤ 2 ^ y := fun _ _ h => Nat.pow_le_pow_right (by omega) h
        have hle_exp : 80 * (minN b 707 + 1) ≤ 80 * 708 := by omega
        have hstep : ∀ z x y, z < 2 ^ x → x ≤ y → z < 2 ^ y := fun _ _ _ h1 h2 =>
          Nat.lt_of_lt_of_le h1 (hpow_le _ _ h2)
        generalize 80 * 708 = K at hle_exp ⊢
        exact hstep _ _ _ hmul hle_exp
  unfold rbSixLaneStepZ
  rw [h2pStepVals_eq aHiW aLoW qk hqk_lt hLo_b]
  dsimp only []
  simp only [withNat_eq, withProd_eq]
  rw [shr_step aLoW 20 qk, shr_step aHiW 20 qk, shr_step pInfoW 40 qk, shr_step btW 128 qk,
      shr_step h2HiAllW 80 sk, shr_step h2Hi228W 80 sk, shr_step h2LoAllW 80 sk]
  have hres_roll1 : (h2pRoll (h2pHiAllVal aHiW) qk <<< 80) + h2pHiAllVal aHiW qk = h2pRoll (h2pHiAllVal aHiW) (qk + 1) := rfl
  have hres_roll2 : (h2pRoll (h2pHi228Val aHiW) qk <<< 80) + h2pHi228Val aHiW qk = h2pRoll (h2pHi228Val aHiW) (qk + 1) := rfl
  have hres_roll3 : (h2pRoll (h2pLoAllVal aLoW) qk <<< 80) + h2pLoAllVal aLoW qk = h2pRoll (h2pLoAllVal aLoW) (qk + 1) := rfl
  refine ⟨trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hres_roll1, hres_roll2, hres_roll3, ?_⟩
  rw [hres_roll1, hres_roll2, hres_roll3]
  have hvPAll_land : Nat.land (h2pRoll (h2pHiAllVal aHiW) (qk + 1)) ALL708_80 =
      h2pRoll (h2pHiAllVal aHiW) (qk + 1) := by
    unfold ALL708_80
    have h1 := h2pRoll_lt _ hh2p_1_lt (qk + 1) (by omega)
    have hle : 80 * (qk + 1) ≤ 80 * 708 := by omega
    have hstep : ∀ z x y, z < 2 ^ x → x ≤ y → z < 2 ^ y := fun _ _ _ ha hb =>
      Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hb)
    have hlt_all : h2pRoll (h2pHiAllVal aHiW) (qk + 1) < 2 ^ (80 * 708) := by
      generalize 80 * 708 = K at hle ⊢
      exact hstep _ _ _ h1 hle
    exact land_two_pow_sub_one_eq _ (80 * 708) hlt_all
  rw [h2pRoll_eq_packStrictDCRev _ hh2p_1_lt qk hqk_lt] at hvPAll_land ⊢
  rw [h2pRoll_eq_packStrictDCRev _ hh2p_2_lt qk hqk_lt,
      h2pRoll_eq_packStrictDCRev _ hh2p_3_lt qk hqk_lt]
  rw [hh2_1, hh2_2, hh2_3,
      packStrictDC_window_land _ wStart wLen sk ALL708_80 hh2_1_lt hwLen hwEnd hsk hall_lt,
      packStrictDC_window_land _ wStart wLen sk LO228_80 hh2_2_lt hwLen hwEnd hsk hlo228_lt,
      packStrictDC_window_land _ wStart wLen sk HI480_80 hh2_1_lt hwLen hwEnd hsk hhi480_lt,
      ← hqk]
  simp only [swarPosNeg80S_eq, swarMax80S_eq, bgetS_eq, shr_add_eq]
  have hlo_land : ∀ a b,
      Nat.land (packStrictDC 80 wLen (fun k => h2LoAllVal tL tR aLoW (wStart + k)) 10 0 >>> (80 * sk))
        (rangeMask80 a b) =
      Nat.land (packStrictDC 80 1415 (h2LoAllVal tL tR aLoW) 11 0 >>> (80 * qk))
        (rangeMask80 a b) := by
    intro a b; rw [hqk]
    exact packStrictDC_window_land _ wStart wLen sk (rangeMask80 a b) hh2_3_lt hwLen hwEnd hsk (hrm_lt a b)
  let L0 := (3 * tL) / 16
  let R0 := (3 * tR) / 16
  have hm_sum_lt :
      ((match Nat.ble 228 qk with
        | true => rangeMask80 (match Nat.ble (216 + 2 * qk) (R0 + 1) with | true => R0 + 1 - (216 + 2 * qk) | false => 0) (qk - 1)
        | false => 0) +
       rangeMask80 (maxN (maxN 228 (qk + 1)) (match Nat.ble (216 + qk) R0 with | true => (R0 - (216 + qk)) / 2 + 1 | false => 0)) 707 +
       (match Nat.ble (218 + qk + maxN 228 (qk + 1)) L0 && Nat.ble (219 + qk) L0 with
        | true => rangeMask80 0 (minN (L0 - (218 + qk + maxN 228 (qk + 1))) ((L0 - (219 + qk)) / 2))
        | false => 0)) < 2 ^ (80 * 708) := by
    have le_maxN_l : ∀ a b, a ≤ maxN a b := fun a b => by
      unfold maxN; cases h : Nat.ble a b <;> dsimp only []
      · exact Nat.le_refl a
      · exact Nat.le_of_ble_eq_true h
    have le_maxN_r : ∀ a b, b ≤ maxN a b := fun a b => by
      unfold maxN; cases h : Nat.ble a b <;> dsimp only []
      · exact Nat.le_of_lt (lt_of_ble_false h)
      · exact Nat.le_refl b
    have hLR : L0 ≤ R0 := Nat.div_le_div_right (by omega)
    let a1 := match Nat.ble (216 + 2 * qk) (R0 + 1) with | true => R0 + 1 - (216 + 2 * qk) | false => 0
    let a2 := maxN (maxN 228 (qk + 1)) (match Nat.ble (216 + qk) R0 with | true => (R0 - (216 + qk)) / 2 + 1 | false => 0)
    let mx3 := maxN 228 (qk + 1)
    let b3 := minN (L0 - (218 + qk + mx3)) ((L0 - (219 + qk)) / 2)
    let m1 := match Nat.ble 228 qk with | true => rangeMask80 a1 (qk - 1) | false => 0
    let m2 := rangeMask80 a2 707
    let m3 := match Nat.ble (218 + qk + mx3) L0 && Nat.ble (219 + qk) L0 with | true => rangeMask80 0 b3 | false => 0
    have hdisj_lt : ∀ (x y p q : ℕ), p ≤ q → x < 2 ^ p → y < 2 ^ q → 2 ^ p ∣ y → x + y < 2 ^ q :=
      fun _ _ _ _ h1 h2 h3 h4 => add_disjoint_lt_le h1 h2 h3 h4
    have hm12_lt : m1 + m2 < 2 ^ (80 * 708) := by
      have hm2_lt : m2 < 2 ^ (80 * 708) := by
        have h := rangeMask80_lt_end a2 707
        rw [show minN 707 707 + 1 = 708 by decide] at h
        exact h
      have hm1_lt : m1 < 2 ^ (80 * a2) := by
        dsimp only [m1]
        cases h228 : Nat.ble 228 qk
        · exact Nat.two_pow_pos _
        · have hlt := rangeMask80_lt_end a1 (qk - 1)
          have hq_le : minN (qk - 1) 707 + 1 ≤ a2 := by
            have h228' := Nat.le_of_ble_eq_true h228
            have h1 : minN (qk - 1) 707 ≤ qk - 1 := minN_le_left _ _
            have h2 : qk + 1 ≤ maxN 228 (qk + 1) := le_maxN_r 228 (qk + 1)
            have h3 : maxN 228 (qk + 1) ≤ a2 := le_maxN_l (maxN 228 (qk + 1)) _
            exact Nat.le_trans (by omega : minN (qk - 1) 707 + 1 ≤ qk + 1) (Nat.le_trans h2 h3)
          exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
      by_cases ha2_le : a2 ≤ 708
      · have hle_k : 80 * a2 ≤ 80 * 708 := by omega
        have hd2 := rangeMask80_dvd_start a2 707
        generalize 80 * 708 = K at hle_k hm2_lt ⊢
        exact hdisj_lt m1 m2 (80 * a2) K hle_k hm1_lt hm2_lt hd2
      · have hm2_zero : m2 = 0 := by
          dsimp only [m2]; unfold rangeMask80
          have hf : Nat.ble a2 707 = false := ble_false_of_not_le (by omega)
          rw [hf]
        rw [hm2_zero, Nat.add_zero]
        dsimp only [m1]
        cases h228 : Nat.ble 228 qk
        · exact hpos_k
        · exact hrm_lt _ _
    change m1 + m2 + m3 < 2 ^ (80 * 708)
    rw [Nat.add_comm (m1 + m2) m3]
    cases hc3 : (Nat.ble (218 + qk + mx3) L0 && Nat.ble (219 + qk) L0)
    · dsimp only [m3]; rw [hc3]; rw [Nat.zero_add]; exact hm12_lt
    · dsimp only [m3]; rw [hc3]
      have hc3' := hc3
      simp only [Bool.and_eq_true, Nat.ble_eq] at hc3'
      have hm3_lt := rangeMask80_lt_end 0 b3
      let k := minN b3 707 + 1
      have hk_le_708 : k ≤ 708 := by
        dsimp only [k]; have := minN_le_right b3 707; omega
      have hk_le_a2 : k ≤ a2 := by
        have h1 : b3 ≤ (L0 - (219 + qk)) / 2 := minN_le_right _ _
        have h2 : (match Nat.ble (216 + qk) R0 with | true => (R0 - (216 + qk)) / 2 + 1 | false => 0) ≤ a2 :=
          le_maxN_r (maxN 228 (qk + 1)) _
        have hbleR : Nat.ble (216 + qk) R0 = true := Nat.ble_eq.mpr (by omega)
        rw [hbleR] at h2
        dsimp only [] at h2
        have hminb : minN b3 707 ≤ b3 := minN_le_left b3 707
        have hdiv : (L0 - (219 + qk)) / 2 ≤ (R0 - (216 + qk)) / 2 := Nat.div_le_div_right (by omega)
        exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hminb (Nat.le_trans h1 hdiv)) 1) h2
      have hdvd12 : 2 ^ (80 * k) ∣ (m1 + m2) := by
        apply Nat.dvd_add
        · dsimp only [m1]
          cases h228 : Nat.ble 228 qk
          · exact Nat.dvd_zero _
          · have h228' := Nat.le_of_ble_eq_true h228
            have hmx3_eq : mx3 = qk + 1 := by
              dsimp only [mx3]; unfold maxN
              cases h : Nat.ble 228 (qk + 1)
              · dsimp only []; have := lt_of_ble_false h; omega
              · rfl
            have hbleA1 : Nat.ble (216 + 2 * qk) (R0 + 1) = true := Nat.ble_eq.mpr (by omega)
            have hk_le_a1 : k ≤ a1 := by
              have h1 : b3 ≤ L0 - (218 + qk + mx3) := minN_le_left _ _
              have hminb : minN b3 707 ≤ b3 := minN_le_left b3 707
              rw [hmx3_eq] at h1
              have ha1_eq : a1 = R0 + 1 - (216 + 2 * qk) := by dsimp only [a1]; rw [hbleA1]
              rw [ha1_eq]
              dsimp only [k]; omega
            exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (rangeMask80_dvd_start a1 (qk - 1))
        · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (rangeMask80_dvd_start a2 707)
      have hle_k : 80 * k ≤ 80 * 708 := by omega
      generalize 80 * 708 = K at hle_k hm12_lt ⊢
      exact hdisj_lt (rangeMask80 0 b3) (m1 + m2) (80 * k) K hle_k hm3_lt hm12_lt hdvd12
  have hlo_congr : ∀ (mask : ℕ), mask < 2 ^ (80 * 708) →
      Nat.land (packStrictDC 80 wLen (fun k => h2LoAllVal tL tR aLoW (wStart + k)) 10 0 >>> (80 * sk)) mask =
      Nat.land (packStrictDC 80 1415 (h2LoAllVal tL tR aLoW) 11 0 >>> (80 * qk)) mask := by
    intro mask hmlt; rw [hqk]
    exact packStrictDC_window_land _ wStart wLen sk mask hh2_3_lt hwLen hwEnd hsk hmlt
  dsimp only [L0, R0] at hm_sum_lt
  rw [hlo_congr]
  rotate_left
  exact hm_sum_lt
  cases hhp : pInfoHasP (getPacked40 pInfoW qk)
  · dsimp only [getPacked40] at hhp ⊢; try rw [hhp]; rfl
  · rcases hp_cov hhp with ⟨hp1, hp2, hp3⟩
    have hp2_le : pInfoIpm (getPacked40 pInfoW qk) ≤ pHi := by
      cases hbl : Nat.ble (pInfoIpm (getPacked40 pInfoW qk) + 1) (pInfoIpx (getPacked40 pInfoW qk))
      · rw [hbl] at hp2; exact hp2
      · rw [hbl] at hp2; exact Nat.le_trans (Nat.le_succ _) hp2
    have hLo_r : BTree.get 7 h34LoT (pInfoIpm (getPacked40 pInfoW qk)) =
        BTree.get 7 h34LoS (pInfoIpm (getPacked40 pInfoW qk)) :=
      hLo_eq _ ⟨hp1, hp2_le, hp3⟩
    have hHi_r : BTree.get 7 h34HiT (pInfoIpm (getPacked40 pInfoW qk)) =
        BTree.get 7 h34HiS (pInfoIpm (getPacked40 pInfoW qk)) :=
      hHi_eq _ ⟨hp1, hp2_le, hp3⟩
    dsimp only []
    rw [hvPAll_land]
    dsimp only [getPacked40] at hhp hLo_r hHi_r
    rw [hhp, hLo_r, hHi_r]
    cases hadj : Nat.ble (pInfoIpm (getPacked40 pInfoW qk) + 1) (pInfoIpx (getPacked40 pInfoW qk))
    · dsimp only [getPacked40] at hadj; rw [hadj]; dsimp only []; rfl
    · rw [hadj] at hp2
      have hLoA_r := hLoA_eq _ ⟨hp1, hp2, hp3⟩
      have hHiA_r := hHiA_eq _ ⟨hp1, hp2, hp3⟩
      dsimp only [getPacked40] at hadj hLoA_r hHiA_r
      rw [hadj, hLoA_r, hHiA_r]; dsimp only []; rfl

private theorem rbSixLaneLoop_spec
    (tL tR aHiW aLoW pInfoW btW : ℕ) (htLR : tL ≤ tR)
    (h34LoT h34HiT h34LoAdjT h34HiAdjT : BTree ℕ)
    (h34LoS h34HiS h34LoAdjS h34HiAdjS : BTree ℕ)
    (pLo pHi : ℕ)
    (hLo_eq : ∀ r, (pLo ≤ r ∧ r ≤ pHi ∧ pHi ≤ 117) → BTree.get 7 h34LoT r = BTree.get 7 h34LoS r)
    (hHi_eq : ∀ r, (pLo ≤ r ∧ r ≤ pHi ∧ pHi ≤ 117) → BTree.get 7 h34HiT r = BTree.get 7 h34HiS r)
    (hLoA_eq : ∀ r, (pLo ≤ r ∧ r + 1 ≤ pHi ∧ pHi ≤ 117) → BTree.get 7 h34LoAdjT r = BTree.get 7 h34LoAdjS r)
    (hHiA_eq : ∀ r, (pLo ≤ r ∧ r + 1 ≤ pHi ∧ pHi ≤ 117) → BTree.get 7 h34HiAdjT r = BTree.get 7 h34HiAdjS r)
    (hLo_b : ∀ q < 708, getPacked20 aLoW q ≤ 350000)
    (hHi_b : ∀ q < 708, getPacked20 aHiW q ≤ 350000)
    (h2HiAllW h2Hi228W h2LoAllW : ℕ)
    (wStart wLen : ℕ) (hwLen : wLen ≤ 2 ^ 10) (hwEnd : wStart + wLen ≤ 1415)
    (hh2_1 : h2HiAllW = packStrictDC 80 wLen (fun k => h2HiAllVal tL tR aHiW (wStart + k)) 10 0)
    (hh2_2 : h2Hi228W = packStrictDC 80 wLen (fun k => h2Hi228Val tL tR aHiW (wStart + k)) 10 0)
    (hh2_3 : h2LoAllW = packStrictDC 80 wLen (fun k => h2LoAllVal tL tR aLoW (wStart + k)) 10 0)
    (fmV h34lV h34hV : ℕ) :
    let h2HiAllV := packStrictDC 80 1415 (h2HiAllVal tL tR aHiW) 11 0
    let h2Hi228V := packStrictDC 80 1415 (h2Hi228Val tL tR aHiW) 11 0
    let h2LoAllV := packStrictDC 80 1415 (h2LoAllVal tL tR aLoW) 11 0
    let h2pHiAllV := packStrictDCRev 80 708 (h2pHiAllVal aHiW) 10
    let h2pHi228V := packStrictDCRev 80 708 (h2pHi228Val aHiW) 10
    let h2pLoAllV := packStrictDCRev 80 708 (h2pLoAllVal aLoW) 10
    let L0 := (3 * tL) / 16
    let R0 := (3 * tR) / 16
    ∀ (skRem sk qk : ℕ) (okR : Bool) (daM lpA lnA hpA hnA : ℕ),
      qk = wStart + sk → qk + skRem ≤ 708 → sk + skRem + 707 ≤ wLen →
      (∀ q, qk ≤ q → q < qk + skRem → pInfoHasP (getPacked40 pInfoW q) = true →
        let pw := getPacked40 pInfoW q
        let ipm := pInfoIpm pw
        let ipx := pInfoIpx pw
        pLo ≤ ipm ∧ (match Nat.ble (ipm + 1) ipx with | true => ipm + 1 | false => ipm) ≤ pHi ∧ pHi ≤ 117) →
      let res := rbSixLaneLoop G80_708 ALL708_80 LO228_80 HI480_80 MASK6_80 G6_80
        OFF_12_VEC BLO_MIN_VEC BHI_MAX_VEC L0 R0 aHiW aLoW
        h34LoT h34HiT h34LoAdjT h34HiAdjT fmV h34lV h34hV
        skRem qk (aLoW >>> (20 * qk)) (aHiW >>> (20 * qk)) (pInfoW >>> (40 * qk)) (btW >>> (128 * qk))
        (h2HiAllW >>> (80 * sk)) (h2Hi228W >>> (80 * sk)) (h2LoAllW >>> (80 * sk))
        (h2pRoll (h2pHiAllVal aHiW) qk) (h2pRoll (h2pHi228Val aHiW) qk) (h2pRoll (h2pLoAllVal aLoW) qk)
        okR daM lpA lnA hpA hnA
      res.qk = qk + skRem ∧
      res.aLoRem = aLoW >>> (20 * (qk + skRem)) ∧
      res.aHiRem = aHiW >>> (20 * (qk + skRem)) ∧
      res.pInfoRem = pInfoW >>> (40 * (qk + skRem)) ∧
      res.btRem = btW >>> (128 * (qk + skRem)) ∧
      res.h2AllRem = h2HiAllW >>> (80 * (sk + skRem)) ∧
      res.h2228Rem = h2Hi228W >>> (80 * (sk + skRem)) ∧
      res.h2LoRem = h2LoAllW >>> (80 * (sk + skRem)) ∧
      res.vPAll = h2pRoll (h2pHiAllVal aHiW) (qk + skRem) ∧
      res.vP228 = h2pRoll (h2pHi228Val aHiW) (qk + skRem) ∧
      res.vPLo = h2pRoll (h2pLoAllVal aLoW) (qk + skRem) ∧
      (res.okR, res.daM, res.lpA, res.lnA, res.hpA, res.hnA) =
        foldRangeAux (fun (okR, daM, lpA, lnA, hpA, hnA) qk' =>
          let sh := 80 * qk'
          let h2hV :=
            match Nat.ble 228 qk' with
            | true => Nat.land (h2HiAllV >>> sh) ALL708_80
            | false => Nat.land (h2Hi228V >>> sh) LO228_80 + Nat.land (h2HiAllV >>> sh) HI480_80
          let m1 := match Nat.ble 228 qk' with
            | true =>
              let a1 := match Nat.ble (216 + 2 * qk') (R0 + 1) with
                | true => R0 + 1 - (216 + 2 * qk') | false => 0
              rangeMask80 a1 (qk' - 1)
            | false => 0
          let a2 := maxN (maxN 228 (qk' + 1))
            (match Nat.ble (216 + qk') R0 with | true => (R0 - (216 + qk')) / 2 + 1 | false => 0)
          let m2 := rangeMask80 a2 707
          let mx3 := maxN 228 (qk' + 1)
          let m3 := match Nat.ble (218 + qk' + mx3) L0 && Nat.ble (219 + qk') L0 with
            | true => rangeMask80 0 (minN (L0 - (218 + qk' + mx3)) ((L0 - (219 + qk')) / 2))
            | false => 0
          let h2lV := Nat.land (h2LoAllV >>> sh) (m1 + m2 + m3)
          let bdl := btBdlGet btW qk'
          let bdh := btBdhGet btW qk'
          let t1l := (h2lV * 100 + h34lV) * bdl
          let t1h := (h2hV * 100 + h34hV) * bdh
          let pw := getPacked40 pInfoW qk'
          let (t2l, t2h) :=
            match pInfoHasP pw with
            | false => (0, 0)
            | true =>
              let strictP := pInfoStrictP pw
              let qpm := pInfoQpm pw
              let qpx := pInfoQpx pw
              let ipm := pInfoIpm pw
              let ipx := pInfoIpx pw
              let h34plV :=
                match strictP with
                | false => 0
                | true =>
                  match Nat.ble (ipm + 1) ipx with
                  | true => BTree.get 7 h34LoAdjS ipm
                  | false => BTree.get 7 h34LoS ipm
              let h34phV :=
                match Nat.ble (ipm + 1) ipx with
                | true => BTree.get 7 h34HiAdjS ipm
                | false => BTree.get 7 h34HiS ipm
              let rsh := 80 * (707 - qk')
              let h2phV :=
                match Nat.ble 228 qpx with
                | true => Nat.land (h2pHiAllV >>> rsh) ALL708_80
                | false => Nat.land (h2pHi228V >>> rsh) LO228_80 + Nat.land (h2pHiAllV >>> rsh) HI480_80
              let h2plV :=
                match strictP && Nat.ble 73 qk' with
                | false => 0
                | true =>
                  let qk73 := qk' - 73
                  let mp1 := match Nat.ble 228 qpm with
                    | true =>
                      let p1a := match Nat.ble (70 + qpm) qk' with
                        | true => qk' - (70 + qpm) | false => 0
                      rangeMask80 p1a (minN (qpm - 1) qk73)
                    | false => 0
                  let p2a := maxN (maxN 228 (qpx + 1))
                    (match Nat.ble 69 qk' with | true => (qk' - 69) / 2 | false => 0)
                  let mp2 := rangeMask80 p2a qk73
                  let pmx3 := maxN 228 (qpx + 1)
                  let mp3 := match Nat.ble (73 + pmx3) qk' && Nat.ble 74 qk' with
                    | true => rangeMask80 0 (minN (qk' - (73 + pmx3)) ((qk' - 74) / 2))
                    | false => 0
                  Nat.land (h2pLoAllV >>> rsh) (mp1 + mp2 + mp3)
              let bol := btBolGet btW qk'
              let boh := btBohGet btW qk'
              ((h2plV * 100 + h34plV) * bol, (h2phV * 100 + h34phV) * boh)
          let bloV := OFF_12_VEC + t1l - t2h
          let bhiV := OFF_12_VEC + t1h - t2l
          let okB := swarLe G80_708 BLO_MIN_VEC bloV && swarLe G80_708 bloV bhiV &&
            swarLe G80_708 bhiV BHI_MAX_VEC
          let (posH, negH) := swarPosNeg80 G80_708 bhiV fmV
          let (posL, negL) := swarPosNeg80 G80_708 bloV fmV
          let rad := swarMax80 G80_708 (posH + negH) (posL + negL)
          let radS6 := Nat.land
            (rad + (rad >>> 80) + (rad >>> 160) + (rad >>> 240) + (rad >>> 320) + (rad >>> 400))
            MASK6_80
          let daM' := swarMax80 G6_80 daM radS6
          let al := getPacked20 aLoW qk'
          let ah := getPacked20 aHiW qk'
          (okR && okB, daM', lpA + posL * al, lnA + negL * ah, hpA + posH * ah, hnA + negH * al))
          skRem qk (okR, daM, lpA, lnA, hpA, hnA) := by
  intro h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV L0 R0 skRem
  induction skRem with
  | zero =>
    intro sk qk okR daM lpA lnA hpA hnA _ _ _ _
    simp [rbSixLaneLoop, foldRangeAux]
  | succ skRem ih =>
    intro sk qk okR daM lpA lnA hpA hnA hqk hq_le hsk_le hcov
    have hstep := rbSixLaneStepZ_spec tL tR aHiW aLoW pInfoW btW htLR
      h34LoT h34HiT h34LoAdjT h34HiAdjT h34LoS h34HiS h34LoAdjS h34HiAdjS
      pLo pHi hLo_eq hHi_eq hLoA_eq hHiA_eq hLo_b hHi_b
      h2HiAllW h2Hi228W h2LoAllW wStart wLen sk qk hqk (by omega) hwLen hwEnd (by omega)
      hh2_1 hh2_2 hh2_3 (hcov qk (Nat.le_refl _) (by omega))
      fmV h34lV h34hV okR daM lpA lnA hpA hnA
    unfold rbSixLaneLoop foldRangeAux
    rcases hres : rbSixLaneStepZ G80_708 ALL708_80 LO228_80 HI480_80 MASK6_80 G6_80
      OFF_12_VEC BLO_MIN_VEC BHI_MAX_VEC L0 R0 aHiW aLoW
      h34LoT h34HiT h34LoAdjT h34HiAdjT fmV h34lV h34hV qk
      (aLoW >>> (20 * qk)) (aHiW >>> (20 * qk)) (pInfoW >>> (40 * qk)) (btW >>> (128 * qk))
      (h2HiAllW >>> (80 * sk)) (h2Hi228W >>> (80 * sk)) (h2LoAllW >>> (80 * sk))
      (h2pRoll (h2pHiAllVal aHiW) qk) (h2pRoll (h2pHi228Val aHiW) qk) (h2pRoll (h2pLoAllVal aLoW) qk)
      okR daM lpA lnA hpA hnA with
      ⟨qk', aLo', aHi', pInfo', bt', h2All', h2228', h2Lo', vPAll', vP228', vPLo',
       okR', daM', lpA', lnA', hpA', hnA'⟩
    dsimp only [] at hstep
    rw [hres] at hstep
    rcases hstep with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩
    dsimp only [] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 ⊢
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
    have hrec := ih (sk + 1) (qk + 1) okR' daM' lpA' lnA' hpA' hnA'
      (by omega) (by omega) (by omega) (fun q h1 h2 => hcov q (by omega) (by omega))
    rw [e12] at hrec
    simpa only [show qk + 1 + skRem = qk + (skRem + 1) by omega,
                show sk + 1 + skRem = sk + (skRem + 1) by omega] using hrec

private theorem foldRangeAux_shift_eq {α : Type} (f : α → ℕ → α) (base : ℕ) :
    ∀ (n s : ℕ) (acc : α),
      foldRangeAux (fun a k => f a (base + k)) n s acc =
      foldRangeAux f n (base + s) acc
  | 0, _, _ => rfl
  | n + 1, s, acc => by
    unfold foldRangeAux
    have := foldRangeAux_shift_eq f base n (s + 1) (f acc (base + s))
    rwa [show base + (s + 1) = base + s + 1 by omega] at this

private theorem packRowBoundsSwarVal_eq_of_six
    (tL tR z_packed : ℕ) (FRowT : BTree ℕ)
    (aLoW aHiW aLoSP aHiSP aHiZP pInfoW btW : ℕ)
    (h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV : ℕ)
    (h34LoS h34HiS h34LoAdjS h34HiAdjS : BTree ℕ)
    (azMaxP i L0 R0 fmV h34lV h34hV : ℕ)
    (hL0 : L0 = (3 * tL) / 16) (hR0 : R0 = (3 * tR) / 16)
    (hfmV : fmV = mkFMRow80 (BTree.get 7 FRowT i))
    (hh34l : h34lV = BTree.get 7 h34LoS i) (hh34h : h34hV = BTree.get 7 h34HiS i)
    (okRow : Bool) (daMax lp ln hp hn : ℕ)
    (hfold :
      foldRangeAux (fun (okR, daM, lpA, lnA, hpA, hnA) qk' =>
          let sh := 80 * qk'
          let h2hV :=
            match Nat.ble 228 qk' with
            | true => Nat.land (h2HiAllV >>> sh) ALL708_80
            | false => Nat.land (h2Hi228V >>> sh) LO228_80 + Nat.land (h2HiAllV >>> sh) HI480_80
          let m1 := match Nat.ble 228 qk' with
            | true =>
              let a1 := match Nat.ble (216 + 2 * qk') (R0 + 1) with
                | true => R0 + 1 - (216 + 2 * qk') | false => 0
              rangeMask80 a1 (qk' - 1)
            | false => 0
          let a2 := maxN (maxN 228 (qk' + 1))
            (match Nat.ble (216 + qk') R0 with | true => (R0 - (216 + qk')) / 2 + 1 | false => 0)
          let m2 := rangeMask80 a2 707
          let mx3 := maxN 228 (qk' + 1)
          let m3 := match Nat.ble (218 + qk' + mx3) L0 && Nat.ble (219 + qk') L0 with
            | true => rangeMask80 0 (minN (L0 - (218 + qk' + mx3)) ((L0 - (219 + qk')) / 2))
            | false => 0
          let h2lV := Nat.land (h2LoAllV >>> sh) (m1 + m2 + m3)
          let bdl := btBdlGet btW qk'
          let bdh := btBdhGet btW qk'
          let t1l := (h2lV * 100 + h34lV) * bdl
          let t1h := (h2hV * 100 + h34hV) * bdh
          let pw := getPacked40 pInfoW qk'
          let (t2l, t2h) :=
            match pInfoHasP pw with
            | false => (0, 0)
            | true =>
              let strictP := pInfoStrictP pw
              let qpm := pInfoQpm pw
              let qpx := pInfoQpx pw
              let ipm := pInfoIpm pw
              let ipx := pInfoIpx pw
              let h34plV :=
                match strictP with
                | false => 0
                | true =>
                  match Nat.ble (ipm + 1) ipx with
                  | true => BTree.get 7 h34LoAdjS ipm
                  | false => BTree.get 7 h34LoS ipm
              let h34phV :=
                match Nat.ble (ipm + 1) ipx with
                | true => BTree.get 7 h34HiAdjS ipm
                | false => BTree.get 7 h34HiS ipm
              let rsh := 80 * (707 - qk')
              let h2phV :=
                match Nat.ble 228 qpx with
                | true => Nat.land (h2pHiAllV >>> rsh) ALL708_80
                | false => Nat.land (h2pHi228V >>> rsh) LO228_80 + Nat.land (h2pHiAllV >>> rsh) HI480_80
              let h2plV :=
                match strictP && Nat.ble 73 qk' with
                | false => 0
                | true =>
                  let qk73 := qk' - 73
                  let mp1 := match Nat.ble 228 qpm with
                    | true =>
                      let p1a := match Nat.ble (70 + qpm) qk' with
                        | true => qk' - (70 + qpm) | false => 0
                      rangeMask80 p1a (minN (qpm - 1) qk73)
                    | false => 0
                  let p2a := maxN (maxN 228 (qpx + 1))
                    (match Nat.ble 69 qk' with | true => (qk' - 69) / 2 | false => 0)
                  let mp2 := rangeMask80 p2a qk73
                  let pmx3 := maxN 228 (qpx + 1)
                  let mp3 := match Nat.ble (73 + pmx3) qk' && Nat.ble 74 qk' with
                    | true => rangeMask80 0 (minN (qk' - (73 + pmx3)) ((qk' - 74) / 2))
                    | false => 0
                  Nat.land (h2pLoAllV >>> rsh) (mp1 + mp2 + mp3)
              let bol := btBolGet btW qk'
              let boh := btBohGet btW qk'
              ((h2plV * 100 + h34plV) * bol, (h2phV * 100 + h34phV) * boh)
          let bloV := OFF_12_VEC + t1l - t2h
          let bhiV := OFF_12_VEC + t1h - t2l
          let okB := swarLe G80_708 BLO_MIN_VEC bloV && swarLe G80_708 bloV bhiV &&
            swarLe G80_708 bhiV BHI_MAX_VEC
          let (posH, negH) := swarPosNeg80 G80_708 bhiV fmV
          let (posL, negL) := swarPosNeg80 G80_708 bloV fmV
          let rad := swarMax80 G80_708 (posH + negH) (posL + negL)
          let radS6 := Nat.land
            (rad + (rad >>> 80) + (rad >>> 160) + (rad >>> 240) + (rad >>> 320) + (rad >>> 400))
            MASK6_80
          let daM' := swarMax80 G6_80 daM radS6
          let al := getPacked20 aLoW qk'
          let ah := getPacked20 aHiW qk'
          (okR && okB, daM', lpA + posL * al, lnA + negL * ah, hpA + posH * ah, hnA + negH * al)) 6 (6 * i) (true, 0, 0, 0, 0, 0) =
      (okRow, daMax, lp, ln, hp, hn)) :
    packRowBoundsSwarVal tL tR z_packed FRowT
      aLoW aHiW aLoSP aHiSP aHiZP pInfoW btW
      h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV
      h34LoS h34HiS h34LoAdjS h34HiAdjS azMaxP i =
    (let (dpL, dnL) := swarPosNeg80 G80_708 lp ln
     let (dpH, dnH) := swarPosNeg80 G80_708 hp hn
     let m1V := swarMax80 G80_708 (dpL + dnL) (dpH + dnH)
     let fRow := BTree.get 7 FRowT i
     let daDot := sumRangeNAux (fun j =>
       Nat.land (daMax >>> (480 * j)) MASK80 * getPacked44 azMaxP j) 118 0 0
     let m1Dot := sumRangeNAux (fun j =>
       let zj := getPacked20 z_packed j
       let b := 6 * j
       let sh := 480 * j
       let s :=
         Nat.land (m1V >>> sh) MASK80 * getPacked20 aHiW b +
         Nat.land (m1V >>> (sh + 80)) MASK80 * getPacked20 aHiW (b + 1) +
         Nat.land (m1V >>> (sh + 160)) MASK80 * getPacked20 aHiW (b + 2) +
         Nat.land (m1V >>> (sh + 240)) MASK80 * getPacked20 aHiW (b + 3) +
         Nat.land (m1V >>> (sh + 320)) MASK80 * getPacked20 aHiW (b + 4) +
         Nat.land (m1V >>> (sh + 400)) MASK80 * getPacked20 aHiW (b + 5)
       s * zj) 118 0 0
     let aRad2_i := getPacked24 aHiSP i - getPacked24 aLoSP i
     let numG := sumRangeNAux (fun j =>
       aRad2_i * absDiffN (getPacked18 fRow j) 50000 * getPacked44 aHiZP j) 118 0 0
     let daTerm := divCeilN daDot 12000000000000000000
     let gVec := divCeilN m1Dot 144000000000000000000000 + divCeilN numG 288000000000000
     let okF := okRow && Nat.ble daTerm MASK32 && Nat.ble gVec MASK44
     minN daTerm MASK32 + (minN gVec MASK44 <<< 32) +
     ((match okF with | true => 1 | false => 0) <<< 76)) := by
  have hind := packRowBoundsSwarVal_ind_v4 tL tR z_packed FRowT
    aLoW aHiW aLoSP aHiSP aHiZP pInfoW btW
    h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV
    h34LoS h34HiS h34LoAdjS h34HiAdjS azMaxP i
    (fun sk st => st = foldRangeAux (fun (okR, daM, lpA, lnA, hpA, hnA) qk' =>
          let sh := 80 * qk'
          let h2hV :=
            match Nat.ble 228 qk' with
            | true => Nat.land (h2HiAllV >>> sh) ALL708_80
            | false => Nat.land (h2Hi228V >>> sh) LO228_80 + Nat.land (h2HiAllV >>> sh) HI480_80
          let m1 := match Nat.ble 228 qk' with
            | true =>
              let a1 := match Nat.ble (216 + 2 * qk') (R0 + 1) with
                | true => R0 + 1 - (216 + 2 * qk') | false => 0
              rangeMask80 a1 (qk' - 1)
            | false => 0
          let a2 := maxN (maxN 228 (qk' + 1))
            (match Nat.ble (216 + qk') R0 with | true => (R0 - (216 + qk')) / 2 + 1 | false => 0)
          let m2 := rangeMask80 a2 707
          let mx3 := maxN 228 (qk' + 1)
          let m3 := match Nat.ble (218 + qk' + mx3) L0 && Nat.ble (219 + qk') L0 with
            | true => rangeMask80 0 (minN (L0 - (218 + qk' + mx3)) ((L0 - (219 + qk')) / 2))
            | false => 0
          let h2lV := Nat.land (h2LoAllV >>> sh) (m1 + m2 + m3)
          let bdl := btBdlGet btW qk'
          let bdh := btBdhGet btW qk'
          let t1l := (h2lV * 100 + h34lV) * bdl
          let t1h := (h2hV * 100 + h34hV) * bdh
          let pw := getPacked40 pInfoW qk'
          let (t2l, t2h) :=
            match pInfoHasP pw with
            | false => (0, 0)
            | true =>
              let strictP := pInfoStrictP pw
              let qpm := pInfoQpm pw
              let qpx := pInfoQpx pw
              let ipm := pInfoIpm pw
              let ipx := pInfoIpx pw
              let h34plV :=
                match strictP with
                | false => 0
                | true =>
                  match Nat.ble (ipm + 1) ipx with
                  | true => BTree.get 7 h34LoAdjS ipm
                  | false => BTree.get 7 h34LoS ipm
              let h34phV :=
                match Nat.ble (ipm + 1) ipx with
                | true => BTree.get 7 h34HiAdjS ipm
                | false => BTree.get 7 h34HiS ipm
              let rsh := 80 * (707 - qk')
              let h2phV :=
                match Nat.ble 228 qpx with
                | true => Nat.land (h2pHiAllV >>> rsh) ALL708_80
                | false => Nat.land (h2pHi228V >>> rsh) LO228_80 + Nat.land (h2pHiAllV >>> rsh) HI480_80
              let h2plV :=
                match strictP && Nat.ble 73 qk' with
                | false => 0
                | true =>
                  let qk73 := qk' - 73
                  let mp1 := match Nat.ble 228 qpm with
                    | true =>
                      let p1a := match Nat.ble (70 + qpm) qk' with
                        | true => qk' - (70 + qpm) | false => 0
                      rangeMask80 p1a (minN (qpm - 1) qk73)
                    | false => 0
                  let p2a := maxN (maxN 228 (qpx + 1))
                    (match Nat.ble 69 qk' with | true => (qk' - 69) / 2 | false => 0)
                  let mp2 := rangeMask80 p2a qk73
                  let pmx3 := maxN 228 (qpx + 1)
                  let mp3 := match Nat.ble (73 + pmx3) qk' && Nat.ble 74 qk' with
                    | true => rangeMask80 0 (minN (qk' - (73 + pmx3)) ((qk' - 74) / 2))
                    | false => 0
                  Nat.land (h2pLoAllV >>> rsh) (mp1 + mp2 + mp3)
              let bol := btBolGet btW qk'
              let boh := btBohGet btW qk'
              ((h2plV * 100 + h34plV) * bol, (h2phV * 100 + h34phV) * boh)
          let bloV := OFF_12_VEC + t1l - t2h
          let bhiV := OFF_12_VEC + t1h - t2l
          let okB := swarLe G80_708 BLO_MIN_VEC bloV && swarLe G80_708 bloV bhiV &&
            swarLe G80_708 bhiV BHI_MAX_VEC
          let (posH, negH) := swarPosNeg80 G80_708 bhiV fmV
          let (posL, negL) := swarPosNeg80 G80_708 bloV fmV
          let rad := swarMax80 G80_708 (posH + negH) (posL + negL)
          let radS6 := Nat.land
            (rad + (rad >>> 80) + (rad >>> 160) + (rad >>> 240) + (rad >>> 320) + (rad >>> 400))
            MASK6_80
          let daM' := swarMax80 G6_80 daM radS6
          let al := getPacked20 aLoW qk'
          let ah := getPacked20 aHiW qk'
          (okR && okB, daM', lpA + posL * al, lnA + negL * ah, hpA + posH * ah, hnA + negH * al))
      sk (6 * i) (true, 0, 0, 0, 0, 0))
    rfl
    (fun sk st _ hst => by
      dsimp only [] at hst ⊢
      rw [foldRangeAux_succ_right, ← hst]
      rw [hL0, hR0, hfmV, hh34l, hh34h]
      rfl)
  rcases hind with ⟨okR', daM', lp', ln', hp', hn', hP6, hEq⟩
  dsimp only [] at hP6
  have htuple := hP6.trans hfold
  rw [hEq, htuple]
  unfold rbPostOrig sumRangeN
  rfl

private theorem rbChunkRowLoop_spec
    (tL tR z_packed : ℕ) (htLR : tL ≤ tR) (FRowT : BTree ℕ) (fRowsAll : List ℕ)
    (hf_eq : ∀ i < 118, listGetDGen 0 fRowsAll i = BTree.get 7 FRowT i)
    (aLoW aHiW aLoSP aHiSP aHiZP azMaxP pInfoW btW : ℕ)
    (h34LoT h34HiT h34LoAdjT h34HiAdjT : BTree ℕ)
    (h34LoS h34HiS h34LoAdjS h34HiAdjS : BTree ℕ)
    (iLo iHi pLo pHi : ℕ)
    (hLo_eq : ∀ r, ((iLo ≤ r ∧ r ≤ iHi) ∨ (pLo ≤ r ∧ r ≤ pHi ∧ pHi ≤ 117)) → BTree.get 7 h34LoT r = BTree.get 7 h34LoS r)
    (hHi_eq : ∀ r, ((iLo ≤ r ∧ r ≤ iHi) ∨ (pLo ≤ r ∧ r ≤ pHi ∧ pHi ≤ 117)) → BTree.get 7 h34HiT r = BTree.get 7 h34HiS r)
    (hLoA_eq : ∀ r, (pLo ≤ r ∧ r + 1 ≤ pHi ∧ pHi ≤ 117) → BTree.get 7 h34LoAdjT r = BTree.get 7 h34LoAdjS r)
    (hHiA_eq : ∀ r, (pLo ≤ r ∧ r + 1 ≤ pHi ∧ pHi ≤ 117) → BTree.get 7 h34HiAdjT r = BTree.get 7 h34HiAdjS r)
    (hLo_b : ∀ q < 708, getPacked20 aLoW q ≤ 350000)
    (hHi_b : ∀ q < 708, getPacked20 aHiW q ≤ 350000)
    (h2HiAllW h2Hi228W h2LoAllW : ℕ)
    (wStart wLen : ℕ) (hwLen : wLen ≤ 2 ^ 10) (hwEnd : wStart + wLen ≤ 1415)
    (hh2_1 : h2HiAllW = packStrictDC 80 wLen (fun k => h2HiAllVal tL tR aHiW (wStart + k)) 10 0)
    (hh2_2 : h2Hi228W = packStrictDC 80 wLen (fun k => h2Hi228Val tL tR aHiW (wStart + k)) 10 0)
    (hh2_3 : h2LoAllW = packStrictDC 80 wLen (fun k => h2LoAllVal tL tR aLoW (wStart + k)) 10 0) :
    let h2HiAllV := packStrictDC 80 1415 (h2HiAllVal tL tR aHiW) 11 0
    let h2Hi228V := packStrictDC 80 1415 (h2Hi228Val tL tR aHiW) 11 0
    let h2LoAllV := packStrictDC 80 1415 (h2LoAllVal tL tR aLoW) 11 0
    let h2pHiAllV := packStrictDCRev 80 708 (h2pHiAllVal aHiW) 10
    let h2pHi228V := packStrictDCRev 80 708 (h2pHi228Val aHiW) 10
    let h2pLoAllV := packStrictDCRev 80 708 (h2pLoAllVal aLoW) 10
    let L0 := (3 * tL) / 16
    let R0 := (3 * tR) / 16
    ∀ (iRem i sk : ℕ) (acc : List ℕ),
      iLo ≤ i → i + iRem ≤ iHi + 1 → iHi ≤ 117 →
      6 * i = wStart + sk → sk + 6 * iRem + 707 ≤ wLen →
      (∀ q, 6 * i ≤ q → q < 6 * (i + iRem) → pInfoHasP (getPacked40 pInfoW q) = true →
        let pw := getPacked40 pInfoW q
        let ipm := pInfoIpm pw
        let ipx := pInfoIpx pw
        pLo ≤ ipm ∧ (match Nat.ble (ipm + 1) ipx with | true => ipm + 1 | false => ipm) ≤ pHi ∧ pHi ≤ 117) →
      rbChunkRowLoop G80_708 ALL708_80 LO228_80 HI480_80 SMEAR6_80 MASK6_80 G6_80
        OFF_12_VEC BLO_MIN_VEC BHI_MAX_VEC FM_BASE_VEC
        L0 R0 z_packed aHiW aLoW aHiZP azMaxP
        h34LoT h34HiT h34LoAdjT h34HiAdjT
        iRem i (fRowsAll.drop i) (listOfFn (fun j => getPacked24 aHiSP j - getPacked24 aLoSP j) iRem i)
        (6 * i) (aLoW >>> (20 * (6 * i))) (aHiW >>> (20 * (6 * i)))
        (pInfoW >>> (40 * (6 * i))) (btW >>> (128 * (6 * i)))
        (h2HiAllW >>> (80 * sk)) (h2Hi228W >>> (80 * sk)) (h2LoAllW >>> (80 * sk))
        (h2pRoll (h2pHiAllVal aHiW) (6 * i)) (h2pRoll (h2pHi228Val aHiW) (6 * i)) (h2pRoll (h2pLoAllVal aLoW) (6 * i))
        acc =
      acc.reverse ++ listOfFn (packRowBoundsSwarVal tL tR z_packed FRowT
        aLoW aHiW aLoSP aHiSP aHiZP pInfoW btW
        h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV
        h34LoS h34HiS h34LoAdjS h34HiAdjS azMaxP) iRem i := by
  intro h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV L0 R0 iRem
  induction iRem with
  | zero =>
    intro i sk acc _ _ _ _ _ _
    simp [rbChunkRowLoop, listOfFn]
  | succ iRem ih =>
    intro i sk acc hi1 hi2 hi3 hqk hsk_le hcov
    unfold rbChunkRowLoop
    rw [show listOfFn (packRowBoundsSwarVal tL tR z_packed FRowT
        aLoW aHiW aLoSP aHiSP aHiZP pInfoW btW
        h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV
        h34LoS h34HiS h34LoAdjS h34HiAdjS azMaxP) (iRem + 1) i = _ :: _ from rfl]
    have hF_hd : (match fRowsAll.drop i with | f :: _ => f | [] => 0) = BTree.get 7 FRowT i := by
      rw [list_drop_head_eq]; exact hf_eq i (by omega)
    have hF_tl : (match fRowsAll.drop i with | _ :: t => t | [] => []) = fRowsAll.drop (i + 1) :=
      list_drop_tail_eq fRowsAll i
    simp only [withNat_eq, withProd_eq]
    have hstep_f : ∀ (fRow : ℕ) (fRest : List ℕ),
        fRow = BTree.get 7 FRowT i → fRest = fRowsAll.drop (i + 1) →
        (let r6 := rbSixLaneLoop G80_708 ALL708_80 LO228_80 HI480_80 MASK6_80 G6_80
           OFF_12_VEC BLO_MIN_VEC BHI_MAX_VEC L0 R0 aHiW aLoW
           h34LoT h34HiT h34LoAdjT h34HiAdjT (mkFMRow80DC FM_BASE_VEC SMEAR6_80 fRow)
           (bgetS 7 h34LoT i) (bgetS 7 h34HiT i) 6 (6 * i)
           (aLoW >>> (20 * (6 * i))) (aHiW >>> (20 * (6 * i)))
           (pInfoW >>> (40 * (6 * i))) (btW >>> (128 * (6 * i)))
           (h2HiAllW >>> (80 * sk)) (h2Hi228W >>> (80 * sk)) (h2LoAllW >>> (80 * sk))
           (h2pRoll (h2pHiAllVal aHiW) (6 * i)) (h2pRoll (h2pHi228Val aHiW) (6 * i)) (h2pRoll (h2pLoAllVal aLoW) (6 * i))
           true 0 0 0 0 0
         let da := r6.daM
         let rad := swarMax80S G80_708
           ((swarPosNeg80S G80_708 r6.lpA r6.lnA).1 + (swarPosNeg80S G80_708 r6.lpA r6.lnA).2)
           ((swarPosNeg80S G80_708 r6.hpA r6.hnA).1 + (swarPosNeg80S G80_708 r6.hpA r6.hnA).2)
         let rp := rbPostShiftLoop 118 da rad fRow z_packed aHiW aHiZP azMaxP (getPacked24 aHiSP i - getPacked24 aLoSP i) 0 0 0
         let rpf := rbPostFinish r6.okR rp.1 rp.2.1 rp.2.2
         rbChunkRowLoop G80_708 ALL708_80 LO228_80 HI480_80 SMEAR6_80 MASK6_80 G6_80
           OFF_12_VEC BLO_MIN_VEC BHI_MAX_VEC FM_BASE_VEC L0 R0 z_packed aHiW aLoW aHiZP azMaxP
           h34LoT h34HiT h34LoAdjT h34HiAdjT iRem (i + 1) fRest
           (listOfFn (fun j => getPacked24 aHiSP j - getPacked24 aLoSP j) iRem (i + 1)) r6.qk
           r6.aLoRem r6.aHiRem r6.pInfoRem r6.btRem r6.h2AllRem r6.h2228Rem r6.h2LoRem
           r6.vPAll r6.vP228 r6.vPLo (rpf :: acc)) =
        acc.reverse ++ (packRowBoundsSwarVal tL tR z_packed FRowT
          aLoW aHiW aLoSP aHiSP aHiZP pInfoW btW
          h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV
          h34LoS h34HiS h34LoAdjS h34HiAdjS azMaxP i ::
        listOfFn (packRowBoundsSwarVal tL tR z_packed FRowT
          aLoW aHiW aLoSP aHiSP aHiZP pInfoW btW
          h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV
          h34LoS h34HiS h34LoAdjS h34HiAdjS azMaxP) iRem (i + 1)) := by
      intro fRow fRest hfRow hfRest
      subst hfRow hfRest
      dsimp only []
      rw [mkFMRow80DC_eq, bgetS_eq, bgetS_eq,
          hLo_eq i (Or.inl ⟨hi1, by omega⟩), hHi_eq i (Or.inl ⟨hi1, by omega⟩)]
      have hsix := rbSixLaneLoop_spec tL tR aHiW aLoW pInfoW btW htLR
        h34LoT h34HiT h34LoAdjT h34HiAdjT h34LoS h34HiS h34LoAdjS h34HiAdjS
        pLo pHi (fun r hr => hLo_eq r (Or.inr hr)) (fun r hr => hHi_eq r (Or.inr hr))
        hLoA_eq hHiA_eq hLo_b hHi_b
        h2HiAllW h2Hi228W h2LoAllW wStart wLen hwLen hwEnd hh2_1 hh2_2 hh2_3
        (mkFMRow80 (BTree.get 7 FRowT i)) (BTree.get 7 h34LoS i) (BTree.get 7 h34HiS i)
        6 sk (6 * i) true 0 0 0 0 0 hqk (by omega) (by omega)
        (fun q h1 h2 => hcov q h1 (by omega))
      rcases hres : rbSixLaneLoop G80_708 ALL708_80 LO228_80 HI480_80 MASK6_80 G6_80
        OFF_12_VEC BLO_MIN_VEC BHI_MAX_VEC L0 R0 aHiW aLoW
        h34LoT h34HiT h34LoAdjT h34HiAdjT (mkFMRow80 (BTree.get 7 FRowT i))
        (BTree.get 7 h34LoS i) (BTree.get 7 h34HiS i)
        6 (6 * i) (aLoW >>> (20 * (6 * i))) (aHiW >>> (20 * (6 * i)))
        (pInfoW >>> (40 * (6 * i))) (btW >>> (128 * (6 * i)))
        (h2HiAllW >>> (80 * sk)) (h2Hi228W >>> (80 * sk)) (h2LoAllW >>> (80 * sk))
        (h2pRoll (h2pHiAllVal aHiW) (6 * i)) (h2pRoll (h2pHi228Val aHiW) (6 * i)) (h2pRoll (h2pLoAllVal aLoW) (6 * i))
        true 0 0 0 0 0 with
        ⟨qk', aLo', aHi', pInfo', bt', h2All', h2228', h2Lo', vPAll', vP228', vPLo',
         okRow, daMax, lp, ln, hp, hn⟩
      rw [hres] at hsix
      rcases hsix with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩
      dsimp only [] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 ⊢
      rw [show 6 * i + 6 = 6 * (i + 1) by omega] at e1 e2 e3 e4 e5 e9 e10 e11
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
      have hpost := rbPostShiftLoop_eq daMax
        (swarMax80 G80_708 ((swarPosNeg80 G80_708 lp ln).1 + (swarPosNeg80 G80_708 lp ln).2)
                           ((swarPosNeg80 G80_708 hp hn).1 + (swarPosNeg80 G80_708 hp hn).2))
        (BTree.get 7 FRowT i) z_packed aHiW aHiZP azMaxP (getPacked24 aHiSP i - getPacked24 aLoSP i)
        118 0 0 0 0
      simp only [Nat.mul_zero, Nat.shiftRight_zero, swarPosNeg80S_eq, swarMax80S_eq] at hpost ⊢
      rw [hpost]; dsimp only []
      rw [rbPostFinish_eq]
      rw [ih (i + 1) (sk + 6) _ (by omega) (by omega) hi3 (by omega) (by omega)
        (fun q h1 h2 => hcov q (by omega) (by omega))]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      apply congrArg (List.append acc.reverse)
      refine congrFun (congrArg List.cons ?_) _
      rw [packRowBoundsSwarVal_eq_of_six tL tR z_packed FRowT
        aLoW aHiW aLoSP aHiSP aHiZP pInfoW btW
        h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV
        h34LoS h34HiS h34LoAdjS h34HiAdjS azMaxP i
        L0 R0 (mkFMRow80 (BTree.get 7 FRowT i)) (BTree.get 7 h34LoS i) (BTree.get 7 h34HiS i)
        rfl rfl rfl rfl rfl okRow daMax lp ln hp hn e12.symm]
      rfl
    cases hd : fRowsAll.drop i <;> rw [hd] at hF_hd hF_tl <;> exact hstep_f _ _ hF_hd hF_tl

private theorem checkV6Z_5_RowBounds_ok (c : CellCert) (aLoW aHiW pInfoW btW d i0 chunkW : ℕ)
    (htLR : c.tL_num ≤ c.tR_num)
    (hpw_eq : mkPInfoP c.tL_num c.tR_num = pInfoW)
    (hspan : checkPInfoSpan pInfoW = true)
    (hLo_lt : aLoW < 2 ^ (20 * 708)) (hHi_lt : aHiW < 2 ^ (20 * 708))
    (hLo_b : ∀ q < 708, getPacked20 aLoW q ≤ 350000)
    (hHi_b : ∀ q < 708, getPacked20 aHiW q ≤ 350000)
    (hd : d = 5) (hi0 : i0 ≤ 96)
    (h : checkV6Z_5_RowBounds c aLoW aHiW pInfoW btW d i0 chunkW = true) :
    chunkW = mkRowBoundsPAt c.tL_num c.tR_num c.z_packed (mkFRowT c) (mkH34LoColT c) (mkH34HiColT c)
      aLoW aHiW (mkALoSP aLoW) (mkAHiSP aHiW) (mkAHiZP (mkAHiSP aHiW) c.z_packed) pInfoW btW d i0 := by
  subst hd
  unfold checkV6Z_5_RowBounds at h
  have withSparse20_eq : ∀ {α : Type} (s : Sparse20) (k : Sparse20 → α), withSparse20 s k = k s :=
    fun _ _ => rfl
  simp only [withNat_eq, withBTree_eq, withSparse20_eq] at h
  let iHi := minN 117 (i0 + 31)
  let nRows := iHi + 1 - i0
  let qkLo := 6 * i0
  let nLanes := 6 * nRows
  have hi0_le : i0 ≤ 117 := by omega
  have h1d : (1 <<< 5 : ℕ) = 32 := by decide
  have hnRows_eq : (match Nat.ble i0 117 with | true => minN 117 (i0 + (1 <<< 5) - 1) + 1 - i0 | false => 0) = nRows := by
    rw [h1d, Nat.ble_eq.mpr hi0_le]; rfl
  have hnRows_le : nRows ≤ 32 := by
    dsimp only [nRows, iHi]
    unfold minN; cases h : Nat.ble 117 (i0 + 31)
    · dsimp only []; omega
    · have := Nat.le_of_ble_eq_true h; dsimp only []; omega
  have hnLanes_le : nLanes ≤ 192 := by omega
  have hEnd : qkLo + nLanes ≤ 708 := by
    dsimp only [qkLo, nLanes, nRows, iHi]
    unfold minN; cases h : Nat.ble 117 (i0 + 31)
    · have := lt_of_ble_false h; dsimp only []; omega
    · have := Nat.le_of_ble_eq_true h; dsimp only []; omega
  have hwLen_le : 707 + nLanes ≤ 2 ^ 10 := by omega
  have hwEnd_le : qkLo + (707 + nLanes) ≤ 1415 := by omega
  have hpad_F : ∀ i < 118, listGetDGen 0 (padList118 118 c.F_rows) i = BTree.get 7 (mkFRowT c) i := by
    intro i hi; rw [padList118_eq, listOfFn_get 0 (listGetDGen 0 c.F_rows) 118 0 i hi, Nat.zero_add]; unfold mkFRowT
    exact (btreeOfListFast_get 0 7 c.F_rows i (by omega)).symm
  have hpad_h34Lo : padList118 118 c.h34Lo_cols = listOfFn (fun col => BTree.get 7 (mkH34LoColT c) col) 118 0 := by
    rw [padList118_eq]; exact listOfFn_congr 118 0 fun j _ hj => by
      unfold mkH34LoColT; exact (btreeOfListFast_get 0 7 c.h34Lo_cols j (by omega)).symm
  have hpad_h34Hi : padList118 118 c.h34Hi_cols = listOfFn (fun col => BTree.get 7 (mkH34HiColT c) col) 118 0 := by
    rw [padList118_eq]; exact listOfFn_congr 118 0 fun j _ hj => by
      unfold mkH34HiColT; exact (btreeOfListFast_get 0 7 c.h34Hi_cols j (by omega)).symm
  rcases hscan : scanPartnerRowSpan nLanes (pInfoW >>> (40 * qkLo)) 118 0 with ⟨pLo, pHi⟩
  have hcov_all := scanPartnerRowSpan_covers c.tL_num c.tR_num pInfoW hpw_eq hspan qkLo nLanes hEnd
  rw [hscan] at hcov_all; dsimp only [] at hcov_all
  have hLo_rows := buildH34RowsNeededAux_spec (mkH34LoColT c) i0 iHi pLo pHi 118 0 [] rfl
  have hHi_rows := buildH34RowsNeededAux_spec (mkH34HiColT c) i0 iHi pLo pHi 118 0 [] rfl
  simp only [Nat.mul_zero, Nat.shiftRight_zero, List.reverse_nil, List.nil_append] at hLo_rows hHi_rows
  rw [hpad_h34Lo] at h; rw [hpad_h34Hi] at h
  have hLo_rows' : buildH34RowsNeededAux SMEAR6_80 i0 iHi pLo pHi 118 0
      (listOfFn (fun col => BTree.get 7 (mkH34LoColT c) col) 118 0)
      (listOfFn (fun col => BTree.get 7 (mkH34LoColT c) col) 118 0) [] =
      listOfFn (fun r =>
        match (Nat.ble i0 r && Nat.ble r iHi) || (Nat.ble pLo r && Nat.ble pHi 117 && Nat.ble r pHi) with
        | true => mkH34Row80 (mkH34LoColT c) r | false => 0) 118 0 := by
    simpa only [Nat.mul_zero, Nat.shiftRight_zero] using hLo_rows
  have hHi_rows' : buildH34RowsNeededAux SMEAR6_80 i0 iHi pLo pHi 118 0
      (listOfFn (fun col => BTree.get 7 (mkH34HiColT c) col) 118 0)
      (listOfFn (fun col => BTree.get 7 (mkH34HiColT c) col) 118 0) [] =
      listOfFn (fun r =>
        match (Nat.ble i0 r && Nat.ble r iHi) || (Nat.ble pLo r && Nat.ble pHi 117 && Nat.ble r pHi) with
        | true => mkH34Row80 (mkH34HiColT c) r | false => 0) 118 0 := by
    simpa only [Nat.mul_zero, Nat.shiftRight_zero] using hHi_rows
  rw [h1d, Nat.ble_eq.mpr hi0_le] at h
  dsimp only [] at h
  rw [show 6 * (minN 117 (i0 + 32 - 1) + 1 - i0) = nLanes from rfl,
      show 6 * i0 = qkLo from rfl] at h
  rw [hscan] at h
  dsimp only [] at h
  rw [show minN 117 (i0 + 32 - 1) = iHi from rfl] at h
  rw [hLo_rows', hHi_rows'] at h
  rw [buildAdjMinNeeded_eq pLo pHi _ 118 0, buildAdjMaxNeeded_eq pLo pHi _ 118 0] at h
  repeat rw [btreeOfListFastS_nat_eq] at h
  have harad := buildARadAndAzLists_spec aLoW aHiW c.z_packed 118 0 [] [] [] rfl
  simp only [Nat.mul_zero, Nat.shiftRight_zero, List.reverse_nil, List.nil_append] at harad
  rw [harad] at h
  rw [buildH2AllLists_spec c.tL_num c.tR_num aHiW aLoW hHi_lt hLo_lt hHi_b hLo_b (707 + nLanes) qkLo [] [] []] at h
  simp only [List.reverse_nil, List.nil_append] at h
  rw [initH2pRolling_spec aHiW aLoW hLo_b (qkLo - minN 71 qkLo) (minN 71 qkLo) 0 0 0 (by have := minN_le_right 71 qkLo; have := minN_le_left 71 qkLo; omega)
    (by have : ∀ m, m ≤ 71 → h2pRoll (h2pHiAllVal aHiW) m = 0 := fun m => by
          induction m with
          | zero => intro _; rfl
          | succ m ihm => intro hm; unfold h2pRoll; rw [ihm (by omega)]; unfold h2pHiAllVal; rw [ble_false_of_not_le (by omega)]; simp
        exact (this _ (minN_le_left _ _)).symm)
    (by have : ∀ m, m ≤ 71 → h2pRoll (h2pHi228Val aHiW) m = 0 := fun m => by
          induction m with
          | zero => intro _; rfl
          | succ m ihm => intro hm; unfold h2pRoll; rw [ihm (by omega)]; unfold h2pHi228Val; rw [ble_false_of_not_le (by omega)]; simp
        exact (this _ (minN_le_left _ _)).symm)
    (by have : ∀ m, m ≤ 71 → h2pRoll (h2pLoAllVal aLoW) m = 0 := fun m => by
          induction m with
          | zero => intro _; rfl
          | succ m ihm => intro hm; unfold h2pRoll; rw [ihm (by omega)]; unfold h2pLoAllVal; rw [ble_false_of_not_le (by omega)]; simp
        exact (this _ (minN_le_left _ _)).symm)] at h
  rw [show minN 71 qkLo + (qkLo - minN 71 qkLo) = qkLo by have := minN_le_right 71 qkLo; omega] at h
  repeat rw [packListDC_eq_packStrictDC] at h
  simp only [] at h
  rw [show (listOfFn (fun j => getPacked24 (mkAHiSP aHiW) j - getPacked24 (mkALoSP aLoW) j) 118 0).drop i0 =
      listOfFn (fun j => getPacked24 (mkAHiSP aHiW) j - getPacked24 (mkALoSP aLoW) j) (118 - i0) i0 by
        simpa using listOfFn_drop (fun j => getPacked24 (mkAHiSP aHiW) j - getPacked24 (mkALoSP aLoW) j) i0 118 0] at h
  let h34LoS := BTree.ofFn (fun i => match Nat.ble 118 i with | true => 0 | false => mkH34Row80 (mkH34LoColT c) i) 7 0
  let h34HiS := BTree.ofFn (fun i => match Nat.ble 118 i with | true => 0 | false => mkH34Row80 (mkH34HiColT c) i) 7 0
  let h34LoAdjS := BTree.ofFn (fun r => match Nat.ble 117 r with | true => 0 | false => swarMin80 G80_708 (BTree.get 7 h34LoS r) (BTree.get 7 h34LoS (r + 1))) 7 0
  let h34HiAdjS := BTree.ofFn (fun r => match Nat.ble 117 r with | true => 0 | false => swarMax80 G80_708 (BTree.get 7 h34HiS r) (BTree.get 7 h34HiS (r + 1))) 7 0
  let fLo := fun r => match (Nat.ble i0 r && Nat.ble r iHi) || (Nat.ble pLo r && Nat.ble pHi 117 && Nat.ble r pHi) with | true => mkH34Row80 (mkH34LoColT c) r | false => 0
  let fHi := fun r => match (Nat.ble i0 r && Nat.ble r iHi) || (Nat.ble pLo r && Nat.ble pHi 117 && Nat.ble r pHi) with | true => mkH34Row80 (mkH34HiColT c) r | false => 0
  have hLo_t_eq : ∀ r, ((i0 ≤ r ∧ r ≤ iHi) ∨ (pLo ≤ r ∧ r ≤ pHi ∧ pHi ≤ 117)) →
      BTree.get 7 (btreeOfListFast 0 7 (listOfFn fLo 118 0)) r = BTree.get 7 h34LoS r := by
    intro r hr
    have hr118 : r < 118 := by rcases hr with ⟨_, h⟩ | ⟨_, h1, h2⟩ <;> dsimp only [iHi] at * <;> omega
    rw [btreeOfListFast_get 0 7 _ r (by omega), listOfFn_get 0 _ 118 0 r hr118]
    dsimp only [fLo, h34LoS]
    rw [btree_ofFn_get _ 7 0 r (by omega), Nat.zero_add,
        ble_false_of_not_le (by omega : ¬(118 ≤ r))]
    have hcond : ((Nat.ble i0 r && Nat.ble r iHi) || (Nat.ble pLo r && Nat.ble pHi 117 && Nat.ble r pHi)) = true := by
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> simp [Nat.ble_eq, *]
    rw [hcond]
  have hHi_t_eq : ∀ r, ((i0 ≤ r ∧ r ≤ iHi) ∨ (pLo ≤ r ∧ r ≤ pHi ∧ pHi ≤ 117)) →
      BTree.get 7 (btreeOfListFast 0 7 (listOfFn fHi 118 0)) r = BTree.get 7 h34HiS r := by
    intro r hr
    have hr118 : r < 118 := by rcases hr with ⟨_, h⟩ | ⟨_, h1, h2⟩ <;> dsimp only [iHi] at * <;> omega
    rw [btreeOfListFast_get 0 7 _ r (by omega), listOfFn_get 0 _ 118 0 r hr118]
    dsimp only [fHi, h34HiS]
    rw [btree_ofFn_get _ 7 0 r (by omega), Nat.zero_add,
        ble_false_of_not_le (by omega : ¬(118 ≤ r))]
    have hcond : ((Nat.ble i0 r && Nat.ble r iHi) || (Nat.ble pLo r && Nat.ble pHi 117 && Nat.ble r pHi)) = true := by
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> simp [Nat.ble_eq, *]
    rw [hcond]
  have hLoA_t_eq : ∀ r, (pLo ≤ r ∧ r + 1 ≤ pHi ∧ pHi ≤ 117) →
      BTree.get 7 (btreeOfListFast 0 7 (listOfFn (fun r => match Nat.ble pLo r && Nat.ble (r + 1) pHi && Nat.ble pHi 117 with | true => swarMin80 G80_708 (fLo r) (fLo (r + 1)) | false => 0) 117 0)) r =
      BTree.get 7 h34LoAdjS r := by
    intro r ⟨h1, h2, h3⟩
    rw [btreeOfListFast_get 0 7 _ r (by omega), listOfFn_get 0 _ 117 0 r (by omega)]
    dsimp only [h34LoAdjS]
    rw [btree_ofFn_get _ 7 0 r (by omega), Nat.zero_add,
        ble_false_of_not_le (by omega : ¬(117 ≤ r))]
    have hc1 : (Nat.ble pLo r && Nat.ble (r + 1) pHi && Nat.ble pHi 117) = true := by simp [Nat.ble_eq, h1, h2, h3]
    have hf1 : fLo r = BTree.get 7 h34LoS r := by
      have := hLo_t_eq r (Or.inr ⟨h1, by omega, h3⟩)
      rwa [btreeOfListFast_get 0 7 _ r (by omega), listOfFn_get 0 _ 118 0 r (by omega), Nat.zero_add] at this
    have hf2 : fLo (r + 1) = BTree.get 7 h34LoS (r + 1) := by
      have := hLo_t_eq (r + 1) (Or.inr ⟨by omega, h2, h3⟩)
      rwa [btreeOfListFast_get 0 7 _ (r + 1) (by omega), listOfFn_get 0 _ 118 0 (r + 1) (by omega), Nat.zero_add] at this
    rw [hc1, hf1, hf2]
  have hHiA_t_eq : ∀ r, (pLo ≤ r ∧ r + 1 ≤ pHi ∧ pHi ≤ 117) →
      BTree.get 7 (btreeOfListFast 0 7 (listOfFn (fun r => match Nat.ble pLo r && Nat.ble (r + 1) pHi && Nat.ble pHi 117 with | true => swarMax80 G80_708 (fHi r) (fHi (r + 1)) | false => 0) 117 0)) r =
      BTree.get 7 h34HiAdjS r := by
    intro r ⟨h1, h2, h3⟩
    rw [btreeOfListFast_get 0 7 _ r (by omega), listOfFn_get 0 _ 117 0 r (by omega)]
    dsimp only [h34HiAdjS]
    rw [btree_ofFn_get _ 7 0 r (by omega), Nat.zero_add,
        ble_false_of_not_le (by omega : ¬(117 ≤ r))]
    have hc1 : (Nat.ble pLo r && Nat.ble (r + 1) pHi && Nat.ble pHi 117) = true := by simp [Nat.ble_eq, h1, h2, h3]
    have hf1 : fHi r = BTree.get 7 h34HiS r := by
      have := hHi_t_eq r (Or.inr ⟨h1, by omega, h3⟩)
      rwa [btreeOfListFast_get 0 7 _ r (by omega), listOfFn_get 0 _ 118 0 r (by omega), Nat.zero_add] at this
    have hf2 : fHi (r + 1) = BTree.get 7 h34HiS (r + 1) := by
      have := hHi_t_eq (r + 1) (Or.inr ⟨by omega, h2, h3⟩)
      rwa [btreeOfListFast_get 0 7 _ (r + 1) (by omega), listOfFn_get 0 _ 118 0 (r + 1) (by omega), Nat.zero_add] at this
    rw [hc1, hf1, hf2]
  have hge_i0 : i0 ≤ minN 117 (i0 + 31) := by
    unfold minN; cases h : Nat.ble 117 (i0 + 31) <;> dsimp only []
    · have := lt_of_ble_false h; omega
    · omega
  have hrb := rbChunkRowLoop_spec c.tL_num c.tR_num c.z_packed htLR (mkFRowT c) (padList118 118 c.F_rows) hpad_F
    aLoW aHiW (mkALoSP aLoW) (mkAHiSP aHiW) (mkAHiZP (mkAHiSP aHiW) c.z_packed)
    (packStrictDC 44 118 (fun j => foldRange 6 0 (fun acc sl => maxN acc (getPacked20 aHiW (6 * j + sl))) * getPacked20 c.z_packed j) 7 0)
    pInfoW btW
    _ _ _ _ h34LoS h34HiS h34LoAdjS h34HiAdjS
    i0 iHi pLo pHi hLo_t_eq hHi_t_eq hLoA_t_eq hHiA_t_eq hLo_b hHi_b
    _ _ _ qkLo (707 + nLanes) hwLen_le hwEnd_le rfl rfl rfl nRows i0 0 []
    (Nat.le_refl _) (by omega) (by dsimp only [nRows, iHi]; have := minN_le_left 117 (i0 + 31); have := minN_le_right 117 (i0 + 31); omega)
    (by omega) (by omega) (fun q h1 h2 => hcov_all q h1 (by omega))
  have hsub_len : (listOfFn (fun j => getPacked24 (mkAHiSP aHiW) j - getPacked24 (mkALoSP aLoW) j) (118 - i0) i0) =
      listOfFn (fun j => getPacked24 (mkAHiSP aHiW) j - getPacked24 (mkALoSP aLoW) j) nRows i0 ++
      listOfFn (fun j => getPacked24 (mkAHiSP aHiW) j - getPacked24 (mkALoSP aLoW) j) (118 - i0 - nRows) (i0 + nRows) := by
    have := listOfFn_add (fun j => getPacked24 (mkAHiSP aHiW) j - getPacked24 (mkALoSP aLoW) j) nRows (118 - i0 - nRows) i0
    rwa [show nRows + (118 - i0 - nRows) = 118 - i0 by omega] at this
  have hloop_ignore_tail : ∀ (aHiZP azMaxP : ℕ) (h34LoT h34HiT h34LoAdjT h34HiAdjT : BTree ℕ) rem i fRows rs1 rs2 qk aL aH pI bt h1 h2 h3 v1 v2 v3 acc,
      rem ≤ rs1.length →
      rbChunkRowLoop G80_708 ALL708_80 LO228_80 HI480_80 SMEAR6_80 MASK6_80 G6_80
        OFF_12_VEC BLO_MIN_VEC BHI_MAX_VEC FM_BASE_VEC
        ((3 * c.tL_num) / 16) ((3 * c.tR_num) / 16) c.z_packed aHiW aLoW aHiZP azMaxP h34LoT h34HiT h34LoAdjT h34HiAdjT
        rem i fRows (rs1 ++ rs2) qk aL aH pI bt h1 h2 h3 v1 v2 v3 acc =
      rbChunkRowLoop G80_708 ALL708_80 LO228_80 HI480_80 SMEAR6_80 MASK6_80 G6_80
        OFF_12_VEC BLO_MIN_VEC BHI_MAX_VEC FM_BASE_VEC
        ((3 * c.tL_num) / 16) ((3 * c.tR_num) / 16) c.z_packed aHiW aLoW aHiZP azMaxP h34LoT h34HiT h34LoAdjT h34HiAdjT
        rem i fRows rs1 qk aL aH pI bt h1 h2 h3 v1 v2 v3 acc := by
    intro aHiZP azMaxP h34LoT h34HiT h34LoAdjT h34HiAdjT rem; induction rem with
    | zero => intros; rfl
    | succ rem ih =>
      intro i fRows rs1 rs2 qk aL aH pI bt h1 h2 h3 v1 v2 v3 acc hlen
      cases rs1 with
      | nil => simp at hlen
      | cons r t =>
        simp only [List.cons_append, rbChunkRowLoop, withNat_eq, withProd_eq]
        exact ih (i + 1) _ t rs2 _ _ _ _ _ _ _ _ _ _ _ _ (by simp at hlen; omega)
  have hlen_sub : nRows ≤ (listOfFn (fun j => getPacked24 (mkAHiSP aHiW) j - getPacked24 (mkALoSP aLoW) j) nRows i0).length := by
    rw [listOfFn_length]; exact Nat.le_refl _
  have hzp_eq : packStrictDC 44 118 (fun j => getPacked44 (mkAHiZP (mkAHiSP aHiW) c.z_packed) j) 7 0 =
      mkAHiZP (mkAHiSP aHiW) c.z_packed := by
    unfold mkAHiZP
    have hcongr : ∀ (W d n off : ℕ) (f g : ℕ → ℕ),
        (∀ k, k < n → f k = g k) →
        packStrictDC W n f d off = packStrictDC W n g d off := by
      intro W d
      induction d with
      | zero =>
        intro n off f g hfg; unfold packStrictDC
        cases hle : Nat.ble (off + 1) n
        · rfl
        · exact hfg off (Nat.le_of_ble_eq_true hle)
      | succ d ih =>
        intro n off f g hfg; unfold packStrictDC
        dsimp only []
        cases hle : Nat.ble n (off + (1 <<< d))
        · dsimp only []
          rw [ih n off f g hfg, ih n (off + (1 <<< d)) f g hfg]
        · dsimp only []; exact ih n off f g hfg
    exact hcongr 44 7 118 0 (fun j => getPacked44 (mkAHiZP (mkAHiSP aHiW) c.z_packed) j)
      (fun j => getPacked24 (mkAHiSP aHiW) j * getPacked20 c.z_packed j)
      (fun j hj => getPacked44_mkAHiZP aHiW c.z_packed j (by omega))
  have hlistOfFn_shift : ∀ (g : ℕ → ℕ) n off m, listOfFn g n (off + m) = listOfFn (fun k => g (off + k)) n m := by
    intro g n; induction n with
    | zero => intro _ _; rfl
    | succ n ihn =>
      intro off m; unfold listOfFn
      rw [show off + m + 1 = off + (m + 1) by omega, ihn off (m + 1)]
  have hpack_shift : ∀ (g : ℕ → ℕ),
      (packListDC 80 10 (listOfFn g (707 + nLanes) qkLo)).1 =
      packStrictDC 80 (707 + nLanes) (fun k => g (qkLo + k)) 10 0 := by
    intro g
    have hs := hlistOfFn_shift g (707 + nLanes) qkLo 0
    rw [Nat.add_zero] at hs
    rw [hs, packListDC_eq_packStrictDC]
  simp only [Nat.mul_zero, Nat.shiftRight_zero, List.reverse_nil, List.nil_append] at hrb
  rw [hpack_shift (h2HiAllVal c.tL_num c.tR_num aHiW),
      hpack_shift (h2Hi228Val c.tL_num c.tR_num aHiW),
      hpack_shift (h2LoAllVal c.tL_num c.tR_num aLoW)] at h
  rw [hzp_eq, hsub_len, hloop_ignore_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlen_sub, hrb] at h
  have hbeq := Nat.eq_of_beq_eq_true h
  have hps_trunc : ∀ (W d n1 n2 off : ℕ) (f : ℕ → ℕ),
      minN n1 (off + (1 <<< d)) = minN n2 (off + (1 <<< d)) →
      packStrictDC W n1 f d off = packStrictDC W n2 f d off := by
    intro W d; induction d with
    | zero =>
      intro n1 n2 off f hmin; unfold packStrictDC
      have h1d0 : 1 <<< 0 = 1 := rfl
      rw [h1d0] at hmin
      have hiff : Nat.ble (off + 1) n1 = Nat.ble (off + 1) n2 := by
        apply Bool.eq_iff_iff.mpr
        simp only [Nat.ble_eq]
        have ml1 := minN_le_left n1 (off + 1); have mr1 := minN_le_right n1 (off + 1)
        have ml2 := minN_le_left n2 (off + 1); have mr2 := minN_le_right n2 (off + 1)
        constructor <;> intro h
        · have : off + 1 ≤ minN n1 (off + 1) := le_minN h (Nat.le_refl _); omega
        · have : off + 1 ≤ minN n2 (off + 1) := le_minN h (Nat.le_refl _); omega
      rw [hiff]
    | succ d ih =>
      intro n1 n2 off f hmin; unfold packStrictDC
      dsimp only []
      have hpow : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by
        simp only [one_shiftLeft_eq_pow, Nat.pow_succ]; omega
      rw [hpow] at hmin
      have hmin_sub : ∀ (n a b : ℕ), a ≤ b → minN n a = minN (minN n b) a := by
        intro n a b hab; unfold minN
        cases hA : Nat.ble n a <;> cases hB : Nat.ble n b <;> dsimp only []
        · cases hba : Nat.ble b a
          · rfl
          · have := Nat.le_of_ble_eq_true hba; dsimp only []; omega
        · rw [hA]
        · have := Nat.le_of_ble_eq_true hA; have := lt_of_ble_false hB; omega
        · rw [hA]
      have hab_lt : off + (1 <<< d) < off + ((1 <<< d) + (1 <<< d)) := by
        rw [one_shiftLeft_eq_pow]
        have hp := Nat.two_pow_pos d
        exact Nat.add_lt_add_left (Nat.lt_add_of_pos_right hp) off
      have hab : off + (1 <<< d) ≤ off + ((1 <<< d) + (1 <<< d)) := Nat.le_of_lt hab_lt
      have hm_le : minN n1 (off + (1 <<< d)) = minN n2 (off + (1 <<< d)) := by
        rw [hmin_sub n1 _ _ hab, hmin, ← hmin_sub n2 _ _ hab]
      have hL := ih n1 n2 off f hm_le
      have hiff_sub : ∀ (a b : ℕ), a < b → minN n1 b = minN n2 b → (n1 ≤ a ↔ n2 ≤ a) := by
        intro a b hab' hm
        have hstep : ∀ (x y : ℕ), minN x b = minN y b → x ≤ a → y ≤ a := by
          intro x y hxy hx
          have hxb : x ≤ b := Nat.le_of_lt (Nat.lt_of_le_of_lt hx hab')
          rw [minN_eq_left hxb] at hxy
          have hyb : y ≤ b := by
            unfold minN at hxy
            cases hby : Nat.ble y b
            · rw [hby] at hxy; dsimp only [] at hxy; omega
            · exact Nat.le_of_ble_eq_true hby
          rw [minN_eq_left hyb] at hxy
          omega
        exact ⟨hstep n1 n2 hm, hstep n2 n1 hm.symm⟩
      have hiff : Nat.ble n1 (off + (1 <<< d)) = Nat.ble n2 (off + (1 <<< d)) := by
        apply Bool.eq_iff_iff.mpr; simp only [Nat.ble_eq]
        exact hiff_sub _ _ hab_lt hmin
      rw [hL, hiff]
      cases hle : Nat.ble n2 (off + (1 <<< d))
      · dsimp only []
        have hR := ih n1 n2 (off + (1 <<< d)) f (by rw [Nat.add_assoc]; exact hmin)
        rw [hR]
      · rfl
  rw [← hbeq, show nRows = (i0 + nRows) - i0 by omega,
      packListDC_eq_packStrictDC_at 80 (i0 + nRows) 5 i0 _]
  unfold mkRowBoundsPAt
  exact hps_trunc 80 5 (i0 + nRows) 118 i0 _ (by
    dsimp only [nRows, iHi]
    have hl := minN_le_left 117 (i0 + 31); have hr := minN_le_right 117 (i0 + 31)
    rw [h1d]
    have heq : i0 + (minN 117 (i0 + 31) + 1 - i0) = minN 118 (i0 + 32) := by
      unfold minN; cases h1 : Nat.ble 117 (i0 + 31) <;> dsimp only []
      · have := lt_of_ble_false h1
        rw [ble_false_of_not_le (by omega)]; dsimp only []; omega
      · have := Nat.le_of_ble_eq_true h1
        rw [Nat.ble_eq.mpr (by omega)]; dsimp only []; omega
    rw [heq]
    unfold minN; cases h2 : Nat.ble 118 (i0 + 32) <;> dsimp only []
    · rw [Nat.ble_eq.mpr (Nat.le_refl _)]
    · rw [h2])

/-! ### Q6: Zero-BTree Shift-Streamed Contraction Check (`checkV6Z_6_Super_ok`) -/

private theorem extractRbMidList_eq (rbP : ℕ) :
    ∀ (k i : ℕ) (acc : List ℕ),
      extractRbMidList k (rbP >>> (80 * i)) acc =
      acc.reverse ++ listOfFn (fun u => rowGGet rbP u) k i
  | 0, _, acc => by unfold extractRbMidList listOfFn; simp
  | k + 1, i, acc => by
    unfold extractRbMidList listOfFn
    rw [withNat_eq, shr_step rbP 80 i, shr_add_eq rbP (80 * i) 32,
        extractRbMidList_eq rbP k (i + 1) _]
    simp [rowGGet, List.reverse_cons, List.append_assoc]

private theorem sumSuperDotList_eq (rRow rbP : ℕ) :
    ∀ (k u acc : ℕ),
      sumSuperDotList (rRow >>> (18 * u)) (listOfFn (fun j => rowGGet rbP j) k u) acc =
      sumRangeNAux (fun j => absDiffN (getPacked18 rRow j) 50000 * rowGGet rbP j) k u acc
  | 0, _, _ => rfl
  | k + 1, u, acc => by
    unfold listOfFn sumSuperDotList sumRangeNAux
    rw [withNat_eq, shr_step rRow 18 u]
    exact sumSuperDotList_eq rRow rbP k (u + 1) _

private def superRowOkPred (c : CellCert) (numRW bTotW rbP j : ℕ) : Bool :=
  match rowOkGet rbP j && bTotOkGet bTotW j with
  | false => false
  | true =>
    let daTerm := rowDaGet rbP j
    let bti := bTotValGet bTotW j
    let rRow := BTree.get 7 (mkRRowT c) j
    let num2 := sumRangeN 118 (fun u =>
      absDiffN (getPacked18 rRow u) 50000 * rowGGet rbP u)
    let kzi := daTerm + divCeilN (getPacked96 numRW j) 12000000000000 +
      divCeilN num2 1000000 + 100
    let zi := getPacked20 c.z_packed j
    Nat.ble (100 * kzi) (80 * zi) &&
    Nat.ble (bti + kzi) zi &&
    Nat.ble (zi * 1200 * c.tR_num)
      ((c.eta_num - 1) * (c.c0_num * 1200 * c.tR_num + (1000 - 5 * c.c0_num) * (72 + 6 * j) * 6400))

private theorem bool_match_ft_true (a b : Bool)
    (h : (match a with | false => false | true => b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

private theorem checkSuperLoopZ_spec (c : CellCert) (numRW bTotW rbP : ℕ)
    (rbMid : List ℕ) (hrb : rbMid = listOfFn (fun u => rowGGet rbP u) 118 0) :
    ∀ (rem i : ℕ), i + rem = 118 →
      checkSuperLoopZ c.tR_num c.c0_num (c.eta_num - 1) rbMid rem i
        (c.R_rows.drop i) (rbP >>> (80 * i)) (bTotW >>> (44 * i)) (numRW >>> (96 * i))
        (c.z_packed >>> (20 * i)) = true →
      allRangeAux (superRowOkPred c numRW bTotW rbP) rem i = true
  | 0, _, _, _ => rfl
  | rem + 1, i, hi, h => by
    unfold checkSuperLoopZ at h
    unfold allRangeAux
    have hok1 := getSubfield_of_getLane (v := rbP) (W := 80) (i := i) (off := 76) (M := 1) (by omega) rfl
    have hok2 := getSubfield_of_getLane (v := bTotW) (W := 44) (i := i) (off := 42) (M := 1) (by omega) rfl
    simp only [show (1 <<< 1 - 1 : ℕ) = 1 by decide,
               show (1 <<< 80 - 1 : ℕ) = MASK80 by unfold MASK80; rfl,
               show (1 <<< 44 - 1 : ℕ) = MASK44 by unfold MASK44; rfl] at hok1 hok2
    change Nat.land (rbP >>> (80 * i + 76)) 1 = Nat.land ((Nat.land (rbP >>> (80 * i)) MASK80) >>> 76) 1 at hok1
    change Nat.land (bTotW >>> (44 * i + 42)) 1 = Nat.land ((Nat.land (bTotW >>> (44 * i)) MASK44) >>> 42) 1 at hok2
    cases hokb : (rowOkGet rbP i && bTotOkGet bTotW i)
    · have hfb : (Nat.beq (Nat.land ((Nat.land (rbP >>> (80 * i)) MASK80) >>> 76) 1) 1 &&
          Nat.beq (Nat.land ((Nat.land (bTotW >>> (44 * i)) MASK44) >>> 42) 1) 1) = false := by
        rw [← hokb]; unfold rowOkGet bTotOkGet
        rw [← hok1, ← hok2]
      extract_lets rbw btw at h
      dsimp only [rbw, btw] at h
      rw [hfb] at h; exact Bool.noConfusion h
    · have htb : (Nat.beq (Nat.land ((Nat.land (rbP >>> (80 * i)) MASK80) >>> 76) 1) 1 &&
          Nat.beq (Nat.land ((Nat.land (bTotW >>> (44 * i)) MASK44) >>> 42) 1) 1) = true := by
        rw [← hokb]; unfold rowOkGet bTotOkGet
        rw [← hok1, ← hok2]
      extract_lets rbw btw rRow rRest daTerm bti numRi zi at h
      dsimp only [rbw, btw] at h
      rw [htb] at h
      dsimp only [rRow, rRest] at h
      repeat rw [withNat_eq] at h
      have hmask_sub : ∀ a b, a ≤ b → ((1 <<< b) - 1) &&& ((1 <<< a) - 1) = (1 <<< a) - 1 := by
        intro a b hab; apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, one_shiftLeft_eq_pow, one_shiftLeft_eq_pow,
            Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
        by_cases hk : k < a
        · simp [hk, show k < b by omega]
        · simp [hk]
      have hda_eq : daTerm = rowDaGet rbP i := by
        dsimp only [daTerm, rbw, rowDaGet]
        change (rbP >>> (80 * i)) &&& MASK80 &&& MASK32 = (rbP >>> (80 * i)) &&& MASK32
        rw [Nat.and_assoc]; unfold MASK80 MASK32; rw [hmask_sub 32 80 (by decide)]
      have hbti_eq : bti = bTotValGet bTotW i := by
        dsimp only [bti, btw, bTotValGet]
        change (bTotW >>> (44 * i)) &&& MASK44 &&& MASK42 = (bTotW >>> (44 * i)) &&& MASK42
        rw [Nat.and_assoc]; unfold MASK44 MASK42; rw [hmask_sub 42 44 (by decide)]
      have hnum_eq : numRi = getPacked96 numRW i := rfl
      have hzi_eq : zi = getPacked20 c.z_packed i := rfl
      rw [hda_eq, hbti_eq, hnum_eq, hzi_eq] at h
      have hR_hd : (match c.R_rows.drop i with | r :: _ => r | [] => 0) = BTree.get 7 (mkRRowT c) i := by
        rw [list_drop_head_eq]; unfold mkRRowT; exact (btreeOfListFast_get 0 7 c.R_rows i (by omega)).symm
      have hR_tl : (match c.R_rows.drop i with | _ :: t => t | [] => []) = c.R_rows.drop (i + 1) :=
        list_drop_tail_eq c.R_rows i
      have hdot : sumSuperDotList (BTree.get 7 (mkRRowT c) i) rbMid 0 =
          sumRangeN 118 (fun u => absDiffN (getPacked18 (BTree.get 7 (mkRRowT c) i) u) 50000 * rowGGet rbP u) := by
        rw [hrb]
        have hd0 := sumSuperDotList_eq (BTree.get 7 (mkRRowT c) i) rbP 118 0 0
        simp only [Nat.mul_zero, Nat.shiftRight_zero] at hd0
        exact hd0
      rcases bool_match_ft_true _ _ h with ⟨hchk, hrest⟩
      have hchk' : (Nat.ble (100 * (rowDaGet rbP i + divCeilN (getPacked96 numRW i) 12000000000000 +
          divCeilN (sumRangeN 118 (fun u => absDiffN (getPacked18 (BTree.get 7 (mkRRowT c) i) u) 50000 * rowGGet rbP u)) 1000000 + 100))
          (80 * getPacked20 c.z_packed i) &&
        Nat.ble (bTotValGet bTotW i + (rowDaGet rbP i + divCeilN (getPacked96 numRW i) 12000000000000 +
          divCeilN (sumRangeN 118 (fun u => absDiffN (getPacked18 (BTree.get 7 (mkRRowT c) i) u) 50000 * rowGGet rbP u)) 1000000 + 100))
          (getPacked20 c.z_packed i) &&
        Nat.ble (getPacked20 c.z_packed i * 1200 * c.tR_num)
          ((c.eta_num - 1) * (c.c0_num * 1200 * c.tR_num + (1000 - 5 * c.c0_num) * (72 + 6 * i) * 6400))) = true := by
        cases hd : c.R_rows.drop i with
        | nil =>
          rw [hd] at hchk hR_hd; dsimp only [] at hchk hR_hd
          rw [(congrArg (fun r => sumSuperDotList r rbMid 0) hR_hd).trans hdot] at hchk
          exact hchk
        | cons rHead rTail =>
          rw [hd] at hchk hR_hd; dsimp only [] at hchk hR_hd
          rw [(congrArg (fun r => sumSuperDotList r rbMid 0) hR_hd).trans hdot] at hchk
          exact hchk
      have hrest' : checkSuperLoopZ c.tR_num c.c0_num (c.eta_num - 1) rbMid rem (i + 1) (c.R_rows.drop (i + 1))
          (rbP >>> (80 * (i + 1))) (bTotW >>> (44 * (i + 1))) (numRW >>> (96 * (i + 1)))
          (c.z_packed >>> (20 * (i + 1))) = true := by
        cases hd : c.R_rows.drop i with
        | nil =>
          rw [hd] at hrest hR_tl; dsimp only [] at hrest hR_tl
          rw [hR_tl, shr_step rbP 80 i, shr_step bTotW 44 i, shr_step numRW 96 i, shr_step c.z_packed 20 i] at hrest
          exact hrest
        | cons rHead rTail =>
          rw [hd] at hrest hR_tl; dsimp only [] at hrest hR_tl
          rw [hR_tl, shr_step rbP 80 i, shr_step bTotW 44 i, shr_step numRW 96 i, shr_step c.z_packed 20 i] at hrest
          exact hrest
      have hpred : superRowOkPred c numRW bTotW rbP i = true := by
        unfold superRowOkPred; rw [hokb]; exact hchk'
      rw [hpred]
      exact checkSuperLoopZ_spec c numRW bTotW rbP rbMid hrb rem (i + 1) (by omega) hrest'

private theorem checkV6Z_6_Super_ok (c : CellCert) (numRW bTotW rb0W rb1W rb2W rb3W : ℕ)
    (h : checkV6Z_6_Super c numRW bTotW rb0W rb1W rb2W rb3W = true) :
    checkSuperKzZLe c (mkRRowT c) numRW bTotW (rbCombine4 rb0W rb1W rb2W rb3W) = true := by
  unfold checkV6Z_6_Super at h
  repeat rw [withNat_eq] at h
  rw [show rb0W + rb1W <<< 2560 + (rb2W + rb3W <<< 2560) <<< 5120 = rbCombine4 rb0W rb1W rb2W rb3W from rfl] at h
  have hext := extractRbMidList_eq (rbCombine4 rb0W rb1W rb2W rb3W) 118 0 []
  simp only [Nat.mul_zero, Nat.shiftRight_zero, List.reverse_nil, List.nil_append] at hext
  rw [hext] at h
  unfold checkSuperKzZLe allRange
  exact checkSuperLoopZ_spec c numRW bTotW (rbCombine4 rb0W rb1W rb2W rb3W)
    (listOfFn (fun u => rowGGet (rbCombine4 rb0W rb1W rb2W rb3W) u) 118 0) rfl 118 0 rfl h

private theorem rbCombine4_eq_packStrictDC (f : ℕ → ℕ) (rb0W rb1W rb2W rb3W : ℕ)
    (h0 : packStrictDC 80 32 (fun k => f k) 5 0 = rb0W)
    (h1 : packStrictDC 80 32 (fun k => f (32 + k)) 5 0 = rb1W)
    (h2 : packStrictDC 80 32 (fun k => f (64 + k)) 5 0 = rb2W)
    (h3 : packStrictDC 80 22 (fun k => f (96 + k)) 5 0 = rb3W) :
    rbCombine4 rb0W rb1W rb2W rb3W = packStrictDC 80 118 f 7 0 := by
  rw [← h0, ← h1, ← h2, ← h3]
  have hshift : ∀ n d src dst, packStrictDC 80 n (fun k => f (src + k)) d dst = packStrictDC 80 (src + n) f d (src + dst) := by
    intro n d; induction d with
    | zero =>
      intro src dst; unfold packStrictDC
      have hb : Nat.ble (dst + 1) n = Nat.ble (src + dst + 1) (src + n) := by
        by_cases h1 : dst + 1 ≤ n
        · rw [Nat.ble_eq.mpr h1, Nat.ble_eq.mpr (by omega)]
        · rw [ble_false_of_not_le h1, ble_false_of_not_le (by omega)]
      simp [hb, Nat.add_assoc]
    | succ d ih =>
      intro src dst; unfold packStrictDC
      rw [one_shiftLeft_eq_pow]; dsimp only []
      have hb : Nat.ble n (dst + 2 ^ d) = Nat.ble (src + n) (src + dst + 2 ^ d) := by
        by_cases h1 : n ≤ dst + 2 ^ d
        · rw [Nat.ble_eq.mpr h1, Nat.ble_eq.mpr (by omega)]
        · rw [ble_false_of_not_le h1, ble_false_of_not_le (by omega)]
      rw [hb, ih src dst, ih src (dst + 2 ^ d), Nat.add_assoc src dst (2 ^ d)]
  have hclamp : ∀ n1 n2 d i0, i0 + 2 ^ d ≤ n1 → n1 ≤ n2 →
      packStrictDC 80 n1 f d i0 = packStrictDC 80 n2 f d i0 := by
    intro n1 n2 d; induction d with
    | zero =>
      intro i0 h1 h2; unfold packStrictDC
      have hb1 : Nat.ble (i0 + 1) n1 = true := Nat.ble_eq.mpr (by omega)
      have hb2 : Nat.ble (i0 + 1) n2 = true := Nat.ble_eq.mpr (by omega)
      simp [hb1, hb2]
    | succ d ih =>
      intro i0 h1 h2; unfold packStrictDC
      rw [one_shiftLeft_eq_pow]; dsimp only []
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      have hb1 : Nat.ble n1 (i0 + 2 ^ d) = false := ble_false_of_not_le (by omega)
      have hb2 : Nat.ble n2 (i0 + 2 ^ d) = false := ble_false_of_not_le (by omega)
      rw [hb1, hb2, ih i0 (by omega) h2, ih (i0 + 2 ^ d) (by omega) h2]
  unfold rbCombine4
  have hf0 : (fun k => f k) = (fun k => f (0 + k)) := by funext k; rw [Nat.zero_add]
  rw [hf0, hshift 32 5 0 0, hshift 32 5 32 0, hshift 32 5 64 0, hshift 22 5 96 0]
  simp only [Nat.zero_add]
  rw [hclamp 32 118 5 0 (by decide) (by decide),
      hclamp 64 118 5 32 (by decide) (by decide),
      hclamp 96 118 5 64 (by decide) (by decide)]
  simp only [show 96 + 22 = 118 by decide]
  have h7 : packStrictDC 80 118 f 7 0 =
      (packStrictDC 80 118 f 5 0 + (packStrictDC 80 118 f 5 32 <<< 2560)) +
      ((packStrictDC 80 118 f 5 64 + (packStrictDC 80 118 f 5 96 <<< 2560)) <<< 5120) := by
    have h6_0 : packStrictDC 80 118 f 6 0 =
        packStrictDC 80 118 f 5 0 + (packStrictDC 80 118 f 5 32 <<< 2560) := by
      rw [packStrictDC]
      simp only [Nat.zero_add, show (1 <<< 5 : ℕ) = 32 by decide,
                 show Nat.ble 118 32 = false by decide, show 80 * 32 = 2560 by decide]
    have h6_64 : packStrictDC 80 118 f 6 64 =
        packStrictDC 80 118 f 5 64 + (packStrictDC 80 118 f 5 96 <<< 2560) := by
      rw [packStrictDC]
      simp only [show (1 <<< 5 : ℕ) = 32 by decide, show (64 : ℕ) + 32 = 96 by decide,
                 show Nat.ble 118 96 = false by decide, show 80 * 32 = 2560 by decide]
    rw [show packStrictDC 80 118 f 7 0 = packStrictDC 80 118 f 6 0 + (packStrictDC 80 118 f 6 64 <<< 5120) from by
      rw [packStrictDC]
      simp only [Nat.zero_add, show (1 <<< 6 : ℕ) = 64 by decide,
                 show Nat.ble 118 64 = false by decide, show 80 * 64 = 5120 by decide], h6_0, h6_64]
  exact h7.symm

/-- Public V6 Zero-`BTree` Shift-Streamed Soundness Theorem:
all 16 kernel-decided V6 checks imply `checkCell c = true`. -/
theorem checkCell_of_parts_v6 (c : CellCert)
    (aLoW aHiW pInfoW s3LoW s3W btW resW bTotW numRW rb0W rb1W rb2W rb3W : ℕ)
    (h0 : checkV6Z_0 c aLoW aHiW pInfoW = true)
    (h1a : checkV6Z_1a_S3Lo c aLoW s3LoW = true)
    (h1b : checkV6Z_1b_FinLo c aLoW pInfoW = true)
    (h2a : checkV6Z_2a_S3Hi c aHiW s3LoW s3W = true)
    (h1c1 : checkV6Z_1c_H34Lo c aLoW 0 58 = true)
    (h1c2 : checkV6Z_1c_H34Lo c aLoW 59 117 = true)
    (h2b1 : checkV6Z_2b_H34Hi c aHiW 0 58 = true)
    (h2b2 : checkV6Z_2b_H34Hi c aHiW 59 117 = true)
    (h3a : checkV6Z_3a c aLoW aHiW pInfoW s3W btW resW = true)
    (h3b : checkV6Z_3b c aLoW aHiW pInfoW btW resW bTotW = true)
    (h4 : checkV6Z_4_NumR c aLoW aHiW numRW = true)
    (h5_0 : checkV6Z_5_RowBounds c aLoW aHiW pInfoW btW 5 0 rb0W = true)
    (h5_1 : checkV6Z_5_RowBounds c aLoW aHiW pInfoW btW 5 32 rb1W = true)
    (h5_2 : checkV6Z_5_RowBounds c aLoW aHiW pInfoW btW 5 64 rb2W = true)
    (h5_3 : checkV6Z_5_RowBounds c aLoW aHiW pInfoW btW 5 96 rb3W = true)
    (h6 : checkV6Z_6_Super c numRW bTotW rb0W rb1W rb2W rb3W = true) :
    checkCell c = true := by
  rcases checkV6Z_0_ok c aLoW aHiW pInfoW h0 with
    ⟨hBasic, hALo, hAHi, hAB, hPInfo, hSpan, hExp, hALo_lt, hAHi_lt, hAB_q, _⟩
  have hS3Lo := checkV6Z_1a_S3Lo_ok c aLoW s3LoW h1a
  have hFin := checkV6Z_1b_FinLo_ok c aLoW pInfoW h1b
  have hS3Hi := checkV6Z_2a_S3Hi_ok c aHiW s3LoW s3W h2a
  have hH34Lo := checkV6Z_1c_H34Lo_ok c aLoW h1c1 h1c2
  have hH34Hi := checkV6Z_2b_H34Hi_ok c aHiW h2b1 h2b2
  have hS3 := mkS3P_of_parts c.tL_num c.tR_num s3LoW s3W hS3Lo rfl rfl hS3Hi
  have hH34 := checkH34Swar_of_Lo_Hi c.tL_num c.tR_num _ _ _ _ (mkH34LoColT c) (mkH34HiColT c) hH34Lo hH34Hi
  rcases checkV6Z_3a_ok c aLoW aHiW pInfoW s3W btW resW h3a with
    ⟨hS3Pos, hBtEq, hBtB, hResEq, hResB⟩
  rcases checkV6Z_3b_ok c aLoW aHiW pInfoW s3W btW resW bTotW hBasic hALo_lt hAB hBtEq h3b with
    ⟨hC2B, hEaFB, hBTotEq⟩
  rw [hResEq] at hC2B hBTotEq
  have hNumREq := checkV6Z_4_NumR_ok c aLoW aHiW numRW h4
  have htLR : c.tL_num ≤ c.tR_num := by
    unfold checkBasic at hBasic
    have h1 := bool_and_left hBasic
    exact Nat.le_of_ble_eq_true (by simp only [Bool.and_eq_true] at h1; exact h1.1.1.1.1.1.1.1.2)
  have hLo_b : ∀ q < 708, getPacked20 aLoW q ≤ 350000 := fun q hq =>
    Nat.le_trans (hAB_q q hq).2.1 (hAB_q q hq).2.2
  have hHi_b : ∀ q < 708, getPacked20 aHiW q ≤ 350000 := fun q hq => (hAB_q q hq).2.2
  have hRB0 := checkV6Z_5_RowBounds_ok c aLoW aHiW pInfoW btW 5 0 rb0W htLR hPInfo hSpan hALo_lt hAHi_lt hLo_b hHi_b rfl (by decide) h5_0
  have hRB1 := checkV6Z_5_RowBounds_ok c aLoW aHiW pInfoW btW 5 32 rb1W htLR hPInfo hSpan hALo_lt hAHi_lt hLo_b hHi_b rfl (by decide) h5_1
  have hRB2 := checkV6Z_5_RowBounds_ok c aLoW aHiW pInfoW btW 5 64 rb2W htLR hPInfo hSpan hALo_lt hAHi_lt hLo_b hHi_b rfl (by decide) h5_2
  have hRB3 := checkV6Z_5_RowBounds_ok c aLoW aHiW pInfoW btW 5 96 rb3W htLR hPInfo hSpan hALo_lt hAHi_lt hLo_b hHi_b rfl (by decide) h5_3
  have hRBEq : mkRowBoundsP c.tL_num c.tR_num c.z_packed (mkFRowT c) (mkH34LoColT c) (mkH34HiColT c)
      aLoW aHiW (mkALoSP aLoW) (mkAHiSP aHiW) (mkAHiZP (mkAHiSP aHiW) c.z_packed) pInfoW btW =
      rbCombine4 rb0W rb1W rb2W rb3W := by
    exact (rbCombine4_eq_packStrictDC _ rb0W rb1W rb2W rb3W hRB0.symm hRB1.symm hRB2.symm hRB3.symm).symm
  have hFinZ := checkV6Z_6_Super_ok c numRW bTotW rb0W rb1W rb2W rb3W h6
  let brMRowT := mkBrMRowT c
  let FRowT := mkFRowT c
  let RRowT := mkRRowT c
  let h34LoColT := mkH34LoColT c
  let h34HiColT := mkH34HiColT c
  let aLoSP := mkALoSP aLoW
  let aHiSP := mkAHiSP aHiW
  let resP := mkResP c.tL_num c.tR_num brMRowT pInfoW s3W
  let urC2P := mkUrC2P c.tL_num c.tR_num brMRowT aLoW aHiW pInfoW btW resP
  let errQP := mkErrQP
  let uraP := mkUraP btW resP urC2P
  let eaFP := mkEaFP c.tL_num c.tR_num brMRowT aHiW pInfoW btW errQP
  let eaP := mkEaP eaFP
  let evP := mkEvP c.tL_num c.tR_num brMRowT aLoW pInfoW btW errQP
  let aHiZP := mkAHiZP aHiSP c.z_packed
  let bTotP := mkBTotP RRowT urC2P uraP eaP evP
  let numRP := mkNumRP FRowT RRowT aLoSP aHiSP aHiZP
  let rbP := mkRowBoundsP c.tL_num c.tR_num c.z_packed FRowT h34LoColT h34HiColT
    aLoW aHiW aLoSP aHiSP aHiZP pInfoW btW
  unfold checkCell
  let pLoT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoW))
  let pHiT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW))
  let qLoT := btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoW) pLoT)
  let qHiT := btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiW) pHiT)
  exact v4_go1_ok c brMRowT FRowT RRowT h34LoColT h34HiColT hBasic
    (v4_go2a_ok c brMRowT FRowT RRowT h34LoColT h34HiColT _ _ aLoW aHiW hALo hAHi hAB
      (v4_go2b_ok c brMRowT FRowT RRowT h34LoColT h34HiColT aLoW aHiW pLoT pHiT pInfoW hPInfo hSpan
        (v4_go4_ok c brMRowT FRowT RRowT h34LoColT h34HiColT aLoW aHiW pLoT pHiT qLoT qHiT pInfoW _ s3W hS3 hS3Pos hFin hH34
          (v4_go5_ok c brMRowT FRowT RRowT h34LoColT h34HiColT aLoW aHiW pInfoW s3W _ btW hBtEq.symm hBtB
            (v4_go6_ok c brMRowT FRowT RRowT h34LoColT h34HiColT aLoW aHiW pInfoW btW resP (by dsimp only [resP]; rw [← hResEq]; exact hResB)
              (v4_go7_ok c brMRowT FRowT RRowT h34LoColT h34HiColT aLoW aHiW pInfoW btW resP urC2P errQP hC2B
                (v4_go8a_ok c brMRowT FRowT RRowT h34LoColT h34HiColT aLoW aHiW pInfoW btW urC2P uraP errQP eaFP hEaFB
                  (v4_go10_ok c RRowT aHiW bTotP numRP rbP bTotW numRW (rbCombine4 rb0W rb1W rb2W rb3W) hBTotEq.symm hNumREq.symm hRBEq hFinZ hExp))))))))


end V6BProofs

end Erdos390Stage4ShellsCertDec
