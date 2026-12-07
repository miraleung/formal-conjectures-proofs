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
public import Erdos390.Stage4ShellsCertCheckB

/-!
# Stage 4.2 Certificate Soundness Part C (`Erdos390Stage4ShellsCertCheckC`)

Section 4: Soundness of `bt`, `res`, `ur`, `c2`, `ura`, `ea_f`, `E_a`, `E_v`, and `b_tot`.
-/

@[expose] public section

namespace Erdos390Stage4ShellsCertCheck

open scoped BigOperators
open Finset
open Erdos390Stage4ShellsCore Erdos390Stage4ShellsBin Erdos390Stage4ShellsBridge Erdos390Stage4ShellsPeel
open Erdos390Stage4ShellsCertCommon Erdos390Stage4ShellsCertGeom Erdos390Stage4ShellsCertEdge
open Erdos390Stage4ShellsCertAlgo Erdos390Stage4ShellsCertOp Erdos390Stage4ShellsCertDec

/-! ### Section 4: Soundness of `bt`, `res`, `ur`, `c2`, `ura`, `ea_f`, `E_a`, `E_v`, `b_tot` -/

lemma bitfield_lo {a b s : ℕ} (ha : a < 2 ^ s) :
    Nat.land (a + (b <<< s)) ((1 <<< s) - 1) = a := by
  rw [land_mask_eq_mod, Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

lemma bitfield_hi {a b s : ℕ} (ha : a < 2 ^ s) :
    (a + (b <<< s)) >>> s = b := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s),
    Nat.div_eq_of_lt ha, zero_add]

lemma land_shift_add (x a b M : ℕ) :
    Nat.land (x >>> (a + b)) M = Nat.land ((x >>> a) >>> b) M := by
  rw [Nat.shiftRight_add]

private lemma pack_step_lt {a b s t : ℕ} (ha : a < 2 ^ s) (hb : b < 2 ^ t) :
    a + (b <<< s) < 2 ^ (s + t) := by
  rw [Nat.shiftLeft_eq, Nat.pow_add]
  have h1 : b + 1 ≤ 2 ^ t := hb
  calc a + b * 2 ^ s < 2 ^ s + b * 2 ^ s := Nat.add_lt_add_right ha _
    _ = (b + 1) * 2 ^ s := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ ≤ 2 ^ t * 2 ^ s := Nat.mul_le_mul_right _ h1
    _ = 2 ^ s * 2 ^ t := Nat.mul_comm _ _

private lemma pack_bool_lt (ok : Bool) : (match ok with | true => 1 | false => 0) < 2 ^ 2 := by
  cases ok <;> norm_num

private lemma pack_min_lt {x c s : ℕ} (hc : c < 2 ^ s) : minN x c < 2 ^ s := by
  rw [minN_eq]; exact lt_of_le_of_lt (min_le_right x c) hc

private lemma pack4_lt {a b c d e s t : ℕ}
    (ha : a < 2 ^ s) (hb : b < 2 ^ s) (hc : c < 2 ^ s) (hd : d < 2 ^ s) (he : e < 2 ^ t) :
    a + (b <<< s) + (c <<< (2 * s)) + (d <<< (3 * s)) + (e <<< (4 * s)) < 2 ^ (4 * s + t) := by
  have h1 : a + (b <<< s) < 2 ^ (2 * s) := by
    rw [show 2 * s = s + s by omega]; exact pack_step_lt ha hb
  have h2 : a + (b <<< s) + (c <<< (2 * s)) < 2 ^ (3 * s) := by
    rw [show 3 * s = 2 * s + s by omega]; exact pack_step_lt h1 hc
  have h3 : a + (b <<< s) + (c <<< (2 * s)) + (d <<< (3 * s)) < 2 ^ (4 * s) := by
    rw [show 4 * s = 3 * s + s by omega]; exact pack_step_lt h2 hd
  exact pack_step_lt h3 he

private lemma pack5_extract {a b c d s : ℕ} {ok : Bool}
    (ha : a < 2 ^ s) (hb : b < 2 ^ s) (hc : c < 2 ^ s) (hd : d < 2 ^ s) :
    let w := a + (b <<< s) + (c <<< (2 * s)) + (d <<< (3 * s)) +
      ((match ok with | true => 1 | false => 0) <<< (4 * s))
    Nat.land w ((1 <<< s) - 1) = a ∧
    Nat.land (w >>> s) ((1 <<< s) - 1) = b ∧
    Nat.land (w >>> (2 * s)) ((1 <<< s) - 1) = c ∧
    Nat.land (w >>> (3 * s)) ((1 <<< s) - 1) = d ∧
    Nat.beq (Nat.land (w >>> (4 * s)) 1) 1 = ok := by
  intro w
  set e := match ok with | true => 1 | false => 0
  have h2 : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, Nat.pow_add]
  have h3 : 2 ^ (3 * s) = 2 ^ s * 2 ^ s * 2 ^ s := by
    rw [show 3 * s = 2 * s + s by omega, Nat.pow_add, h2]
  have h4 : 2 ^ (4 * s) = 2 ^ s * 2 ^ s * 2 ^ s * 2 ^ s := by
    rw [show 4 * s = 3 * s + s by omega, Nat.pow_add, h3]
  have hw_eq : w = a + ((b + ((c + ((d + (e <<< s)) <<< s)) <<< s)) <<< s) := by
    dsimp only [w]; simp only [Nat.shiftLeft_eq, h2, h3, h4]; ring
  have hw1 : w >>> s = b + ((c + ((d + (e <<< s)) <<< s)) <<< s) := by rw [hw_eq, bitfield_hi ha]
  have hw2 : w >>> (2 * s) = c + ((d + (e <<< s)) <<< s) := by
    rw [show 2 * s = s + s by omega, Nat.shiftRight_add, hw1, bitfield_hi hb]
  have hw3 : w >>> (3 * s) = d + (e <<< s) := by
    rw [show 3 * s = 2 * s + s by omega, Nat.shiftRight_add, hw2, bitfield_hi hc]
  have hw4 : w >>> (4 * s) = e := by
    rw [show 4 * s = 3 * s + s by omega, Nat.shiftRight_add, hw3, bitfield_hi hd]
  refine ⟨by rw [hw_eq, bitfield_lo ha], by rw [hw1, bitfield_lo hb],
    by rw [hw2, bitfield_lo hc], by rw [hw3, bitfield_lo hd], ?_⟩
  rw [hw4]; dsimp only [e]; cases ok <;> rfl

private lemma pack5_from_eq {w x1 x2 x3 x4 a b c d s M : ℕ} {ok : Bool}
    (hM : M = (1 <<< s) - 1)
    (h1 : x1 = Nat.land w M)
    (h2 : x2 = Nat.land (w >>> s) M)
    (h3 : x3 = Nat.land (w >>> (2 * s)) M)
    (h4 : x4 = Nat.land (w >>> (3 * s)) M)
    (h5 : Nat.beq (Nat.land (w >>> (4 * s)) 1) 1 = true)
    (hw : w = a + (b <<< s) + (c <<< (2 * s)) + (d <<< (3 * s)) +
      ((match ok with | true => 1 | false => 0) <<< (4 * s)))
    (ha : a < 2 ^ s) (hb : b < 2 ^ s) (hc : c < 2 ^ s) (hd : d < 2 ^ s) :
    x1 = a ∧ x2 = b ∧ x3 = c ∧ x4 = d ∧ ok = true := by
  subst hM; subst hw
  rcases pack5_extract (s := s) ha hb hc hd with ⟨e1, e2, e3, e4, e5⟩
  exact ⟨h1.trans e1, h2.trans e2, h3.trans e3, h4.trans e4, e5.symm.trans h5⟩

private lemma foldIcc_inv {α : Type} (lo hi : ℕ) (init : α) (f : α → ℕ → α) (P : α → Prop)
    (h0 : P init) (hstep : ∀ i a, lo ≤ i → i ≤ hi → P a → P (f a i)) :
    P (foldIcc lo hi init f) := by
  have h := foldIcc_ind lo hi init f (fun _ a => P a) h0 hstep
  by_cases hle : lo ≤ hi
  · exact h.2 hle
  · rw [h.1 (by omega)]; exact h0

lemma packBtVal_lt (tL tR : ℕ) (brMRowT : BTree ℕ) (aLoP aHiP pInfoP s3P q : ℕ) :
    packBtVal tL tR brMRowT aLoP aHiP pInfoP s3P q < 2 ^ 128 := by
  unfold packBtVal
  have hc : (100000000 : ℕ) < 2 ^ 30 := by norm_num
  have hok : ∀ ok : Bool, (match ok with | true => 1 | false => 0) < 2 ^ 8 := fun ok => by cases ok <;> norm_num
  exact pack4_lt (s := 30) (t := 8)
    (pack_min_lt hc) (pack_min_lt hc) (pack_min_lt hc) (pack_min_lt hc) (hok _)

private lemma packBt_tuple_exists (t : ℕ × ℕ × ℕ × ℕ × Bool) :
    let (bdl, bdh, bol, boh, dok) := t
    let ok := dok && Nat.ble bdl bdh && Nat.ble bdh 100000000 &&
      Nat.ble bol boh && Nat.ble boh 100000000
    let w := minN bdl 100000000 + (minN bdh 100000000 <<< 30) +
      (minN bol 100000000 <<< 60) + (minN boh 100000000 <<< 90) +
      ((match ok with | true => 1 | false => 0) <<< 120)
    Nat.beq (Nat.land (w >>> 120) 1) 1 = true →
    ∃ bdl' bdh' bol' boh' dok',
      t = (bdl', bdh', bol', boh', dok') ∧
      Nat.land w MASK30 = bdl' ∧
      Nat.land (w >>> 30) MASK30 = bdh' ∧
      Nat.land (w >>> 60) MASK30 = bol' ∧
      Nat.land (w >>> 90) MASK30 = boh' ∧
      bdl' ≤ bdh' ∧ bdh' ≤ 100000000 ∧ bol' ≤ boh' ∧ boh' ≤ 100000000 ∧
      dok' = true := by
  rcases t with ⟨bdl, bdh, bol, boh, dok⟩
  intro hokw
  have hc30 : (100000000 : ℕ) < 2 ^ 30 := by norm_num
  rcases pack5_extract (s := 30)
    (pack_min_lt hc30) (pack_min_lt hc30) (pack_min_lt hc30) (pack_min_lt hc30)
    with ⟨e1, e2, e3, e4, e5⟩
  unfold MASK30
  rw [e1, e2, e3, e4]; rw [e5] at hokw
  simp only [Bool.and_eq_true, Nat.ble_eq] at hokw
  rcases hokw with ⟨⟨⟨⟨hdok, hle1⟩, hcap1⟩, hle2⟩, hcap2⟩
  simp only [minN_eq]
  exact ⟨bdl, bdh, bol, boh, dok, rfl,
    min_eq_left (by omega), min_eq_left hcap1, min_eq_left (by omega), min_eq_left hcap2,
    hle1, hcap1, hle2, hcap2, hdok⟩

private lemma bt_step_bd {a2l a2h s2l s2h akl akh denom_lo denom_hi bdl' bdh' bol' boh' : ℕ} {dok' : Bool}
    (ht :
      (let bdl := 1000000000000 / denom_hi
       let bdh := divCeilN 1000000000000 denom_lo
       let bol := (((a2l * 1000000) / (s2h + akh)) * 1000000) / denom_hi
       let boh := divCeilN (divCeilN (a2h * 1000000) (s2l + akl) * 1000000) denom_lo
       (bdl, bdh, bol, boh, Nat.ble 1 denom_lo && Nat.ble 1 (s2l + akl))) =
      (bdl', bdh', bol', boh', dok')) :
    bdl' = 1000000000000 / denom_hi ∧
    bdh' = divCeilN 1000000000000 denom_lo ∧
    bol' = (((a2l * 1000000) / (s2h + akh)) * 1000000) / denom_hi ∧
    boh' = divCeilN (divCeilN (a2h * 1000000) (s2l + akl) * 1000000) denom_lo ∧
    dok' = (Nat.ble 1 denom_lo && Nat.ble 1 (s2l + akl)) := by
  cases ht
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma bt_step_denom {s3l s3h a2l a2h s2l s2h akl akh ul uh bdl' bdh' bol' boh' : ℕ} {dok' : Bool}
    (ht :
      (let denom_lo := s3l + (a2l * ul) / 1000000
       let denom_hi := s3h + divCeilN (a2h * uh) 1000000
       let bdl := 1000000000000 / denom_hi
       let bdh := divCeilN 1000000000000 denom_lo
       let bol := (((a2l * 1000000) / (s2h + akh)) * 1000000) / denom_hi
       let boh := divCeilN (divCeilN (a2h * 1000000) (s2l + akl) * 1000000) denom_lo
       (bdl, bdh, bol, boh, Nat.ble 1 denom_lo && Nat.ble 1 (s2l + akl))) =
      (bdl', bdh', bol', boh', dok')) :
    ∃ denom_lo denom_hi,
      denom_lo = s3l + (a2l * ul) / 1000000 ∧
      denom_hi = s3h + divCeilN (a2h * uh) 1000000 ∧
      bdl' = 1000000000000 / denom_hi ∧
      bdh' = divCeilN 1000000000000 denom_lo ∧
      bol' = (((a2l * 1000000) / (s2h + akh)) * 1000000) / denom_hi ∧
      boh' = divCeilN (divCeilN (a2h * 1000000) (s2l + akl) * 1000000) denom_lo ∧
      dok' = (Nat.ble 1 denom_lo && Nat.ble 1 (s2l + akl)) :=
  ⟨_, _, rfl, rfl, bt_step_bd ht⟩

private lemma bt_step_u {s3l s3h a2l a2h s2l s2h akl akh bdl' bdh' bol' boh' : ℕ} {dok' : Bool}
    (ht :
      (let ul := (s2l * 1000000) / (s2l + akh)
       let uh := divCeilN (s2h * 1000000) (s2h + akl)
       let denom_lo := s3l + (a2l * ul) / 1000000
       let denom_hi := s3h + divCeilN (a2h * uh) 1000000
       let bdl := 1000000000000 / denom_hi
       let bdh := divCeilN 1000000000000 denom_lo
       let bol := (((a2l * 1000000) / (s2h + akh)) * 1000000) / denom_hi
       let boh := divCeilN (divCeilN (a2h * 1000000) (s2l + akl) * 1000000) denom_lo
       (bdl, bdh, bol, boh, Nat.ble 1 denom_lo && Nat.ble 1 (s2l + akl))) =
      (bdl', bdh', bol', boh', dok')) :
    ∃ ul uh denom_lo denom_hi,
      ul = (s2l * 1000000) / (s2l + akh) ∧
      uh = divCeilN (s2h * 1000000) (s2h + akl) ∧
      denom_lo = s3l + (a2l * ul) / 1000000 ∧
      denom_hi = s3h + divCeilN (a2h * uh) 1000000 ∧
      bdl' = 1000000000000 / denom_hi ∧
      bdh' = divCeilN 1000000000000 denom_lo ∧
      bol' = (((a2l * 1000000) / (s2h + akh)) * 1000000) / denom_hi ∧
      boh' = divCeilN (divCeilN (a2h * 1000000) (s2l + akl) * 1000000) denom_lo ∧
      dok' = (Nat.ble 1 denom_lo && Nat.ble 1 (s2l + akl)) := by
  rcases bt_step_denom ht with ⟨denom_lo, denom_hi, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨_, _, denom_lo, denom_hi, rfl, rfl, h1, h2, h3, h4, h5, h6, h7⟩

private lemma bt_true_tuple_unpack {s3l s3h aLo aHi : ℕ} {sp : Bool}
    {f1 : ℕ × ℕ × ℕ × ℕ} {f2 : Bool × ℕ × ℕ} {bdl' bdh' bol' boh' : ℕ} {dok' : Bool}
    (ht : (let (a2l_raw, a2h_raw, s2l, s2h) := f1
      let a2l := match sp with | true => a2l_raw * 100 | false => 0
      let a2h := a2h_raw * 100
      let (ak_fnd, akl_raw, akh_raw) := f2
      let akl := (match ak_fnd with | true => akl_raw | false => aLo) * 100
      let akh := (match ak_fnd with | true => akh_raw | false => aHi) * 100
      let ul := (s2l * 1000000) / (s2l + akh)
      let uh := divCeilN (s2h * 1000000) (s2h + akl)
      let denom_lo := s3l + (a2l * ul) / 1000000
      let denom_hi := s3h + divCeilN (a2h * uh) 1000000
      let bdl := 1000000000000 / denom_hi
      let bdh := divCeilN 1000000000000 denom_lo
      let bol := (((a2l * 1000000) / (s2h + akh)) * 1000000) / denom_hi
      let boh := divCeilN (divCeilN (a2h * 1000000) (s2l + akl) * 1000000) denom_lo
      (bdl, bdh, bol, boh, Nat.ble 1 denom_lo && Nat.ble 1 (s2l + akl))) =
      (bdl', bdh', bol', boh', dok')) :
    ∃ a2l_raw a2h_raw s2l s2h ak_fnd akl_raw akh_raw a2l a2h akl akh ul uh denom_lo denom_hi,
      f1 = (a2l_raw, a2h_raw, s2l, s2h) ∧
      f2 = (ak_fnd, akl_raw, akh_raw) ∧
      a2l = (if sp = true then a2l_raw * 100 else 0) ∧
      a2h = a2h_raw * 100 ∧
      akl = (if ak_fnd = true then akl_raw else aLo) * 100 ∧
      akh = (if ak_fnd = true then akh_raw else aHi) * 100 ∧
      ul = (s2l * 1000000) / (s2l + akh) ∧
      uh = divCeilN (s2h * 1000000) (s2h + akl) ∧
      denom_lo = s3l + (a2l * ul) / 1000000 ∧
      denom_hi = s3h + divCeilN (a2h * uh) 1000000 ∧
      bdl' = 1000000000000 / denom_hi ∧
      bdh' = divCeilN 1000000000000 denom_lo ∧
      bol' = (((a2l * 1000000) / (s2h + akh)) * 1000000) / denom_hi ∧
      boh' = divCeilN (divCeilN (a2h * 1000000) (s2l + akl) * 1000000) denom_lo ∧
      dok' = (Nat.ble 1 denom_lo && Nat.ble 1 (s2l + akl)) := by
  rcases f1 with ⟨a2l_raw, a2h_raw, s2l, s2h⟩
  rcases f2 with ⟨ak_fnd, akl_raw, akh_raw⟩
  cases sp <;> cases ak_fnd <;>
  · rcases bt_step_u ht with ⟨ul, uh, denom_lo, denom_hi, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨a2l_raw, a2h_raw, s2l, s2h, _, akl_raw, akh_raw, _, _, _, _, ul, uh, denom_lo, denom_hi,
      rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private lemma bt_extract_of_check {tL tR : ℕ} {brMRowT : BTree ℕ} {aLoP aHiP pInfoP s3P : ℕ}
    (hok : checkBtBounds (mkBtP tL tR brMRowT aLoP aHiP pInfoP s3P) = true) :
    let btP := mkBtP tL tR brMRowT aLoP aHiP pInfoP s3P
    ∀ q < 708,
      ∃ bdl' bdh' bol' boh' dok',
        (match pInfoHasP (getPacked40 pInfoP q) with
        | false => (1000000000000 / s3HiGet s3P q, divCeilN 1000000000000 (s3LoGet s3P q), 0, 0,
            Nat.ble 1 (s3LoGet s3P q))
        | true =>
          let pw := getPacked40 pInfoP q
          let sp := pInfoStrictP pw
          let qpm := pInfoQpm pw
          let qpx := pInfoQpx pw
          let rk := partnerRegN q
          let rkRow := BTree.get 2 brMRowT rk
          let (a2l_raw, a2h_raw, s2l, s2h) :=
            foldIcc qpm qpx (350001, 0, 1000000000000, 0) fun (al, ah, sl, sh) qp =>
              match isPartnerN tL tR q qp with
              | true =>
                let av := getPacked20 rkRow qp
                let ql := s3LoGet s3P qp
                let qh := s3HiGet s3P qp
                (minN al av, maxN ah av, minN sl ql, maxN sh qh)
              | false => (al, ah, sl, sh)
          let a2l := match sp with | true => a2l_raw * 100 | false => 0
          let a2h := a2h_raw * 100
          let (ak_fnd, akl_raw, akh_raw) :=
            foldIcc 1 3 (false, 350001, 0) fun (fnd, lo, hi) r =>
              match regMaskN tL tR q r with
              | true =>
                let av := brMGet brMRowT r q
                match fnd with
                | true => (true, minN lo av, maxN hi av)
                | false => (true, av, av)
              | false => (fnd, lo, hi)
          let akl := (match ak_fnd with | true => akl_raw | false => getPacked20 aLoP q) * 100
          let akh := (match ak_fnd with | true => akh_raw | false => getPacked20 aHiP q) * 100
          let ul := (s2l * 1000000) / (s2l + akh)
          let uh := divCeilN (s2h * 1000000) (s2h + akl)
          let denom_lo := s3LoGet s3P q + (a2l * ul) / 1000000
          let denom_hi := s3HiGet s3P q + divCeilN (a2h * uh) 1000000
          let bdl := 1000000000000 / denom_hi
          let bdh := divCeilN 1000000000000 denom_lo
          let bol := (((a2l * 1000000) / (s2h + akh)) * 1000000) / denom_hi
          let boh := divCeilN (divCeilN (a2h * 1000000) (s2l + akl) * 1000000) denom_lo
          (bdl, bdh, bol, boh, Nat.ble 1 denom_lo && Nat.ble 1 (s2l + akl))) =
        (bdl', bdh', bol', boh', dok') ∧
        btBdlGet btP q = bdl' ∧ btBdhGet btP q = bdh' ∧
        btBolGet btP q = bol' ∧ btBohGet btP q = boh' ∧
        bdl' ≤ bdh' ∧ bdh' ≤ 100000000 ∧ bol' ≤ boh' ∧ boh' ≤ 100000000 ∧
        dok' = true := by
  intro btP q hq
  unfold checkBtBounds at hok
  rw [allRange_iff] at hok
  have hlane : lane 128 btP q = packBtVal tL tR brMRowT aLoP aHiP pInfoP s3P q := by
    dsimp only [btP, mkBtP]
    rw [lane_packStrictDC 128 708 _ 10 (by norm_num) (fun k _ => packBtVal_lt _ _ _ _ _ _ _ k) q, ite_eq_left hq]
  have hget : ∀ (off M : ℕ), off + 30 ≤ 128 → M ≤ 2 ^ 30 - 1 →
      Nat.land (btP >>> (128 * q + off)) M = Nat.land ((lane 128 btP q) >>> off) M := by
    intro off M hoff hM
    apply Nat.eq_of_testBit_eq; intro b
    simp only [testBit_land, Nat.testBit_shiftRight, lane_testBit]
    by_cases hb : b < 30
    · have h1 : off + b < 128 := by omega
      simp only [decide_eq_true h1, Bool.true_and]
      have : 128 * q + off + b = 128 * q + (off + b) := by omega
      rw [this]
    · have hM0 : M.testBit b = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hM
        (lt_of_lt_of_le (by omega : 2 ^ 30 - 1 < 2 ^ 30) (Nat.pow_le_pow_right (by omega) (by omega))))
      simp [hM0]
  have h1 := hget 0 MASK30 (by omega) (by unfold MASK30; simp only [Nat.shiftLeft_eq]; norm_num)
  have h2 := hget 30 MASK30 (by omega) (by unfold MASK30; simp only [Nat.shiftLeft_eq]; norm_num)
  have h3 := hget 60 MASK30 (by omega) (by unfold MASK30; simp only [Nat.shiftLeft_eq]; norm_num)
  have h4 := hget 90 MASK30 (by omega) (by unfold MASK30; simp only [Nat.shiftLeft_eq]; norm_num)
  have h5 : Nat.land (btP >>> (128 * q + 120)) 1 = Nat.land ((lane 128 btP q) >>> 120) 1 := by
    apply Nat.eq_of_testBit_eq; intro b
    simp only [testBit_land, Nat.testBit_shiftRight, lane_testBit]
    cases b with
    | zero => simp [show 120 + 0 < 128 by omega]
    | succ b' => simp [Nat.testBit_lt_two_pow (show (1 : ℕ) < 2 ^ (b' + 1) from Nat.one_lt_two_pow (by omega))]
  have hokq := hok q hq
  unfold btOkGet at hokq
  unfold btBdlGet btBdhGet btBolGet btBohGet
  rw [add_zero] at h1
  rw [h1, h2, h3, h4, hlane]
  rw [h5, hlane] at hokq
  revert hokq
  unfold packBtVal
  exact packBt_tuple_exists _

private lemma bt_no_partner_of_check {tL tR : ℕ} {brMRowT : BTree ℕ} {aLoP aHiP pInfoP s3P : ℕ}
    (hPI : PInfoSpec tL tR pInfoP)
    (hs3_le : ∀ q < 708, s3LoGet s3P q ≤ s3HiGet s3P q ∧ s3HiGet s3P q ≤ 1000000000)
    (hok : checkBtBounds (mkBtP tL tR brMRowT aLoP aHiP pInfoP s3P) = true) :
    let btP := mkBtP tL tR brMRowT aLoP aHiP pInfoP s3P
    let S3_lo : ℕ → ℝ := fun q => (s3LoGet s3P q : ℝ) / 1000000
    let S3_hi : ℕ → ℝ := fun q => (s3HiGet s3P q : ℝ) / 1000000
    let bt_d_lo : ℕ → ℝ := fun q => (btBdlGet btP q : ℝ) / 1000000
    let bt_d_hi : ℕ → ℝ := fun q => (btBdhGet btP q : ℝ) / 1000000
    let bt_o_lo : ℕ → ℝ := fun q => (btBolGet btP q : ℝ) / 1000000
    ∀ q < 708, ¬strictPartnerIn tL tR q → ∀ s1, S3_lo q ≤ s1 → s1 ≤ S3_hi q →
      bt_d_lo q ≤ 1 / s1 ∧ 1 / s1 ≤ bt_d_hi q ∧ bt_o_lo q ≤ 0 := by
  intro btP S3_lo S3_hi bt_d_lo bt_d_hi bt_o_lo q hq hno s1 hs1_lo hs1_hi
  rcases bt_extract_of_check hok q hq with ⟨bdl', bdh', bol', boh', dok', ht, e1, e2, e3, _, _, _, _, _, hdok⟩
  have hSp := hPI.hstrictP q hq
  cases hhp : pInfoHasP (getPacked40 pInfoP q) with
  | false =>
    rw [hhp] at ht
    cases ht
    rw [Nat.ble_eq] at hdok
    have hs3_hi_pos : 0 < s3HiGet s3P q := by have := (hs3_le q hq).1; omega
    have hs3_lo_pos : 0 < s3LoGet s3P q := by omega
    have hs3_lo_Rpos : (0 : ℝ) < (s3LoGet s3P q : ℝ) / 1000000 :=
      div_pos (Nat.cast_pos.mpr hs3_lo_pos) (by norm_num)
    have hs1_pos : 0 < s1 := lt_of_lt_of_le hs3_lo_Rpos hs1_lo
    have hfl := divFloorN_le 1000000000000 hs3_hi_pos
    have hcl := le_divCeilN 1000000000000 hs3_lo_pos
    dsimp only [bt_d_lo, bt_d_hi, bt_o_lo, S3_lo, S3_hi] at hs1_lo hs1_hi ⊢
    rw [e1, e2, e3]
    refine ⟨?_, ?_, by norm_num⟩
    · calc ((1000000000000 / s3HiGet s3P q : ℕ) : ℝ) / 1000000
          ≤ (1000000000000 : ℝ) / (s3HiGet s3P q : ℝ) / 1000000 :=
            div_le_div_of_nonneg_right hfl (by norm_num)
        _ = 1 / ((s3HiGet s3P q : ℝ) / 1000000) := by field_simp; ring
        _ ≤ 1 / s1 := one_div_le_one_div_of_le hs1_pos hs1_hi
    · calc 1 / s1 ≤ 1 / ((s3LoGet s3P q : ℝ) / 1000000) :=
            one_div_le_one_div_of_le hs3_lo_Rpos hs1_lo
        _ = (1000000000000 : ℝ) / (s3LoGet s3P q : ℝ) / 1000000 := by field_simp; ring
        _ ≤ ((divCeilN 1000000000000 (s3LoGet s3P q) : ℕ) : ℝ) / 1000000 :=
            div_le_div_of_nonneg_right hcl (by norm_num)
  | true =>
    have hsp_f : pInfoStrictP (getPacked40 pInfoP q) = false := by
      cases hsp : pInfoStrictP (getPacked40 pInfoP q); rfl; exact absurd (hSp.mp hsp) hno
    rw [hhp] at ht
    rcases bt_true_tuple_unpack ht with
      ⟨_, _, _, _, _, _, _, a2l, _, _, _, _, _, denom_lo, denom_hi,
       _, _, ha2l, _, _, _, _, _, hdlo, hdhi, hbdl, hbdh, hbol, _, hdok'⟩
    rw [hsp_f] at ha2l
    have ha2l0 : a2l = 0 := by simpa using ha2l
    have hdenom_lo_eq : denom_lo = s3LoGet s3P q := by rw [hdlo, ha2l0]; simp
    have hbol_eq : bol' = 0 := by rw [hbol, ha2l0]; simp
    rw [hdok] at hdok'
    have hdok_and : Nat.ble 1 denom_lo = true ∧ Nat.ble 1 _ = true := Bool.and_eq_true_iff.mp hdok'.symm
    have hs3_pos : 1 ≤ s3LoGet s3P q := by
      have := Nat.ble_eq.mp hdok_and.1; omega
    have hden_ge : s3HiGet s3P q ≤ denom_hi := by omega
    have hden_pos : 0 < denom_hi := by have := (hs3_le q hq).1; omega
    have hs3lo_pos_R : (0 : ℝ) < (s3LoGet s3P q : ℝ) / 1000000 :=
      div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
    have hs1_pos : 0 < s1 := lt_of_lt_of_le hs3lo_pos_R hs1_lo
    have hfl := divFloorN_le 1000000000000 hden_pos
    have hcl := le_divCeilN 1000000000000 (by omega : 0 < s3LoGet s3P q)
    dsimp only [bt_d_lo, bt_d_hi, bt_o_lo, S3_lo, S3_hi] at hs1_lo hs1_hi ⊢
    rw [e1, e2, e3, hbdl, hbdh, hdenom_lo_eq, hbol_eq]
    refine ⟨?_, ?_, by norm_num⟩
    · calc ((1000000000000 / denom_hi : ℕ) : ℝ) / 1000000
          ≤ (1000000000000 : ℝ) / (denom_hi : ℝ) / 1000000 := div_le_div_of_nonneg_right hfl (by norm_num)
        _ = 1 / ((denom_hi : ℝ) / 1000000) := by field_simp; ring
        _ ≤ 1 / ((s3HiGet s3P q : ℝ) / 1000000) :=
            one_div_le_one_div_of_le (div_pos (Nat.cast_pos.mpr (by have := (hs3_le q hq).1; omega)) (by norm_num))
              (div_le_div_of_nonneg_right (by exact_mod_cast hden_ge) (by norm_num))
        _ ≤ 1 / s1 := one_div_le_one_div_of_le hs1_pos hs1_hi
    · calc 1 / s1 ≤ 1 / ((s3LoGet s3P q : ℝ) / 1000000) := one_div_le_one_div_of_le hs3lo_pos_R hs1_lo
        _ = (1000000000000 : ℝ) / (s3LoGet s3P q : ℝ) / 1000000 := by field_simp; ring
        _ ≤ ((divCeilN 1000000000000 (s3LoGet s3P q) : ℕ) : ℝ) / 1000000 :=
            div_le_div_of_nonneg_right hcl (by norm_num)

private lemma bt_with_partner_arith
    {s3l s3h a2l a2h s2l s2h akl akh ul uh denom_lo denom_hi bdl' bdh' bol' boh' : ℕ}
    {s1 s2 ak ap : ℝ}
    (hs1_lo : (s3l : ℝ) / 1000000 ≤ s1) (hs1_hi : s1 ≤ (s3h : ℝ) / 1000000)
    (hs2_l : (s2l : ℝ) / 1000000 ≤ s2) (hs2_h : s2 ≤ (s2h : ℝ) / 1000000)
    (hs2_le : s2l ≤ s2h)
    (hak_lo : (akl : ℝ) / 1000000 ≤ ak) (hak_hi : ak ≤ (akh : ℝ) / 1000000)
    (hap_lo : (a2l : ℝ) / 1000000 ≤ ap) (hap_hi : ap ≤ (a2h : ℝ) / 1000000)
    (hak_pos : 0 < ak) (hap_pos : 0 < ap)
    (hdenlo_pos : 1 ≤ denom_lo) (hs2ak_pos : 1 ≤ s2l + akl)
    (hul : ul = (s2l * 1000000) / (s2l + akh))
    (huh : uh = divCeilN (s2h * 1000000) (s2h + akl))
    (hdlo : denom_lo = s3l + (a2l * ul) / 1000000)
    (hdhi : denom_hi = s3h + divCeilN (a2h * uh) 1000000)
    (hbdl : bdl' = 1000000000000 / denom_hi)
    (hbdh : bdh' = divCeilN 1000000000000 denom_lo)
    (hbol : bol' = (((a2l * 1000000) / (s2h + akh)) * 1000000) / denom_hi)
    (hboh : boh' = divCeilN (divCeilN (a2h * 1000000) (s2l + akl) * 1000000) denom_lo) :
    let denom := s1 + ap * (s2 / (s2 + ak))
    (bdl' : ℝ) / 1000000 ≤ 1 / denom ∧ 1 / denom ≤ (bdh' : ℝ) / 1000000 ∧
    (bol' : ℝ) / 1000000 ≤ (ap / (s2 + ak)) / denom ∧ (ap / (s2 + ak)) / denom ≤ (boh' : ℝ) / 1000000 := by
  intro denom
  have hs2_nn : 0 ≤ s2 := le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hs2_l
  have hs2ak_pos_R : (0 : ℝ) < (s2l : ℝ) / 1000000 + (akl : ℝ) / 1000000 := by
    have : (0 : ℝ) < ((s2l + akl : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s2l + akl)
    push_cast at this; linarith
  have hakh_pos : 0 < akh := by
    have h1 : (0 : ℝ) < (akh : ℝ) / 1000000 := lt_of_lt_of_le hak_pos hak_hi
    have h2 : (0 : ℝ) < (akh : ℝ) := by linarith
    exact_mod_cast h2
  have hs2ak_hi_pos : (0 : ℝ) < (s2h : ℝ) / 1000000 + (akh : ℝ) / 1000000 :=
    add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) (by norm_num))
      (div_pos (Nat.cast_pos.mpr hakh_pos) (by norm_num))
  have hu_lo : (ul : ℝ) / 1000000 ≤ s2 / (s2 + ak) := by
    have hfl := divFloorN_le (s2l * 1000000) (by omega : 0 < s2l + akh)
    have h1 : (ul : ℝ) / 1000000 ≤ ((s2l : ℝ) / 1000000) / ((s2l : ℝ) / 1000000 + (akh : ℝ) / 1000000) := by
      have hfl' := div_le_div_of_nonneg_right hfl (by norm_num : (0 : ℝ) ≤ 1000000)
      have heq : ((s2l * 1000000 : ℕ) : ℝ) / ((s2l + akh : ℕ) : ℝ) / 1000000 =
          ((s2l : ℝ) / 1000000) / ((s2l : ℝ) / 1000000 + (akh : ℝ) / 1000000) := by
        push_cast; field_simp
      rw [hul]; linarith
    have h2 : ((s2l : ℝ) / 1000000) / ((s2l : ℝ) / 1000000 + (akh : ℝ) / 1000000) ≤ s2 / (s2 + ak) := by
      rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) (by norm_num))
        (div_pos (Nat.cast_pos.mpr hakh_pos) (by norm_num))) (by linarith)]
      have hmul := mul_le_mul hs2_l hak_hi hak_pos.le hs2_nn
      linarith
    exact le_trans h1 h2
  have hu_hi : s2 / (s2 + ak) ≤ (uh : ℝ) / 1000000 := by
    have hcl := le_divCeilN (s2h * 1000000) (by omega : 0 < s2h + akl)
    have h1 : ((s2h : ℝ) / 1000000) / ((s2h : ℝ) / 1000000 + (akl : ℝ) / 1000000) ≤ (uh : ℝ) / 1000000 := by
      have hcl' := div_le_div_of_nonneg_right hcl (by norm_num : (0 : ℝ) ≤ 1000000)
      have heq : ((s2h * 1000000 : ℕ) : ℝ) / ((s2h + akl : ℕ) : ℝ) / 1000000 =
          ((s2h : ℝ) / 1000000) / ((s2h : ℝ) / 1000000 + (akl : ℝ) / 1000000) := by
        push_cast; field_simp
      rw [huh]; linarith
    have h2 : s2 / (s2 + ak) ≤ ((s2h : ℝ) / 1000000) / ((s2h : ℝ) / 1000000 + (akl : ℝ) / 1000000) := by
      have hpos_d : (0 : ℝ) < (s2h : ℝ) / 1000000 + (akl : ℝ) / 1000000 := by
        have : (s2l : ℝ) ≤ (s2h : ℝ) := by exact_mod_cast hs2_le
        linarith
      rw [div_le_div_iff₀ (by linarith) hpos_d]
      have hmul := mul_le_mul hs2_h hak_lo (div_nonneg (Nat.cast_nonneg _) (by norm_num))
        (div_nonneg (Nat.cast_nonneg _) (by norm_num))
      linarith
    exact le_trans h2 h1
  have hdenom_lo : (denom_lo : ℝ) / 1000000 ≤ denom := by
    have hfl := divFloorN_le (a2l * ul) (by norm_num : 0 < 1000000)
    have hprod : ((a2l * ul / 1000000 : ℕ) : ℝ) / 1000000 ≤ ((a2l : ℝ) / 1000000) * ((ul : ℝ) / 1000000) := by
      have hfl' := div_le_div_of_nonneg_right hfl (by norm_num : (0 : ℝ) ≤ 1000000)
      push_cast at hfl'; linarith
    have hmul : ((a2l : ℝ) / 1000000) * ((ul : ℝ) / 1000000) ≤ ap * (s2 / (s2 + ak)) :=
      mul_le_mul hap_lo hu_lo (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hap_pos.le
    rw [hdlo]; dsimp only [denom]
    push_cast; linarith
  have hdenom_hi : denom ≤ (denom_hi : ℝ) / 1000000 := by
    have hcl := le_divCeilN (a2h * uh) (by norm_num : 0 < 1000000)
    have hprod : ((a2h : ℝ) / 1000000) * ((uh : ℝ) / 1000000) ≤ ((divCeilN (a2h * uh) 1000000 : ℕ) : ℝ) / 1000000 := by
      have hcl' := div_le_div_of_nonneg_right hcl (by norm_num : (0 : ℝ) ≤ 1000000)
      push_cast at hcl'; linarith
    have hmul : ap * (s2 / (s2 + ak)) ≤ ((a2h : ℝ) / 1000000) * ((uh : ℝ) / 1000000) :=
      mul_le_mul hap_hi hu_hi (div_nonneg hs2_nn (by linarith)) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
    rw [hdhi]; dsimp only [denom]
    push_cast; linarith
  have hdenom_lo_pos : (0 : ℝ) < (denom_lo : ℝ) / 1000000 := by
    have : (0 : ℝ) < (denom_lo : ℝ) := by exact_mod_cast (by omega : 0 < denom_lo)
    linarith
  have hdenom_pos : 0 < denom := lt_of_lt_of_le hdenom_lo_pos hdenom_lo
  have hdenom_hi_pos : 0 < denom_hi := by
    have : (0 : ℝ) < (denom_hi : ℝ) / 1000000 := lt_of_lt_of_le hdenom_pos hdenom_hi
    have : (0 : ℝ) < (denom_hi : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfl := divFloorN_le 1000000000000 hdenom_hi_pos
    rw [hbdl]
    calc ((1000000000000 / denom_hi : ℕ) : ℝ) / 1000000 ≤ (1000000000000 : ℝ) / (denom_hi : ℝ) / 1000000 :=
          div_le_div_of_nonneg_right hfl (by norm_num)
      _ = 1 / ((denom_hi : ℝ) / 1000000) := by field_simp; ring
      _ ≤ 1 / denom := one_div_le_one_div_of_le hdenom_pos hdenom_hi
  · have hcl := le_divCeilN 1000000000000 (by omega : 0 < denom_lo)
    rw [hbdh]
    calc 1 / denom ≤ 1 / ((denom_lo : ℝ) / 1000000) := one_div_le_one_div_of_le hdenom_lo_pos hdenom_lo
      _ = (1000000000000 : ℝ) / (denom_lo : ℝ) / 1000000 := by field_simp; ring
      _ ≤ ((divCeilN 1000000000000 denom_lo : ℕ) : ℝ) / 1000000 := div_le_div_of_nonneg_right hcl (by norm_num)
  · have hfl1 := divFloorN_le (a2l * 1000000) (by omega : 0 < s2h + akh)
    have hfl2 := divFloorN_le (((a2l * 1000000) / (s2h + akh)) * 1000000) hdenom_hi_pos
    have hstep1 : (((a2l * 1000000) / (s2h + akh) : ℕ) : ℝ) / 1000000 ≤ ap / (s2 + ak) := by
      have hfl1' := div_le_div_of_nonneg_right hfl1 (by norm_num : (0 : ℝ) ≤ 1000000)
      have heq : ((a2l * 1000000 : ℕ) : ℝ) / ((s2h + akh : ℕ) : ℝ) / 1000000 =
          ((a2l : ℝ) / 1000000) / ((s2h : ℝ) / 1000000 + (akh : ℝ) / 1000000) := by
        push_cast; field_simp
      have hdiv : ((a2l : ℝ) / 1000000) / ((s2h : ℝ) / 1000000 + (akh : ℝ) / 1000000) ≤ ap / (s2 + ak) := by
        rw [div_le_div_iff₀ hs2ak_hi_pos (by linarith)]
        exact mul_le_mul hap_lo (by linarith [hs2_h, hak_hi]) (by linarith [hs2_nn, hak_pos]) hap_pos.le
      linarith
    rw [hbol]
    calc (((a2l * 1000000) / (s2h + akh) * 1000000 / denom_hi : ℕ) : ℝ) / 1000000
        ≤ ((((a2l * 1000000) / (s2h + akh) * 1000000 : ℕ) : ℝ) / (denom_hi : ℝ)) / 1000000 :=
          div_le_div_of_nonneg_right hfl2 (by norm_num)
      _ = ((((a2l * 1000000) / (s2h + akh) : ℕ) : ℝ) / 1000000) / ((denom_hi : ℝ) / 1000000) := by
          push_cast; field_simp
      _ ≤ (ap / (s2 + ak)) / denom := by
          rw [div_le_div_iff₀ (div_pos (Nat.cast_pos.mpr hdenom_hi_pos) (by norm_num)) hdenom_pos]
          exact mul_le_mul hstep1 hdenom_hi hdenom_pos.le (div_nonneg hap_pos.le (by linarith))
  · have hcl1 := le_divCeilN (a2h * 1000000) (by omega : 0 < s2l + akl)
    have hcl2 := le_divCeilN (divCeilN (a2h * 1000000) (s2l + akl) * 1000000) (by omega : 0 < denom_lo)
    have hstep1 : ap / (s2 + ak) ≤ ((divCeilN (a2h * 1000000) (s2l + akl) : ℕ) : ℝ) / 1000000 := by
      have hcl1' := div_le_div_of_nonneg_right hcl1 (by norm_num : (0 : ℝ) ≤ 1000000)
      have heq : ((a2h * 1000000 : ℕ) : ℝ) / ((s2l + akl : ℕ) : ℝ) / 1000000 =
          ((a2h : ℝ) / 1000000) / ((s2l : ℝ) / 1000000 + (akl : ℝ) / 1000000) := by
        push_cast; field_simp
      have hdiv : ap / (s2 + ak) ≤ ((a2h : ℝ) / 1000000) / ((s2l : ℝ) / 1000000 + (akl : ℝ) / 1000000) := by
        rw [div_le_div_iff₀ (by linarith) hs2ak_pos_R]
        exact mul_le_mul hap_hi (by linarith [hs2_l, hak_lo]) hs2ak_pos_R.le (div_nonneg (Nat.cast_nonneg _) (by norm_num))
      linarith
    rw [hboh]
    calc (ap / (s2 + ak)) / denom
        ≤ (((divCeilN (a2h * 1000000) (s2l + akl) : ℕ) : ℝ) / 1000000) / ((denom_lo : ℝ) / 1000000) := by
          rw [div_le_div_iff₀ hdenom_pos hdenom_lo_pos]
          exact mul_le_mul hstep1 hdenom_lo hdenom_lo_pos.le (div_nonneg (Nat.cast_nonneg _) (by norm_num))
      _ = ((divCeilN (a2h * 1000000) (s2l + akl) * 1000000 : ℕ) : ℝ) / (denom_lo : ℝ) / 1000000 := by
          push_cast; field_simp
      _ ≤ ((divCeilN (divCeilN (a2h * 1000000) (s2l + akl) * 1000000) denom_lo : ℕ) : ℝ) / 1000000 :=
          div_le_div_of_nonneg_right hcl2 (by norm_num)

private lemma bt_with_partner_of_check {tL tR : ℕ} {brMRowT : BTree ℕ} {aLoP aHiP pInfoP s3P : ℕ}
    (hbrM : ∀ r < 4, ∀ q < 708, 1000 ≤ brMGet brMRowT r q ∧ brMGet brMRowT r q ≤ 350000)
    (hPI : PInfoSpec tL tR pInfoP)
    (hs3_le : ∀ q < 708, s3LoGet s3P q ≤ s3HiGet s3P q ∧ s3HiGet s3P q ≤ 1000000000)
    (hok : checkBtBounds (mkBtP tL tR brMRowT aLoP aHiP pInfoP s3P) = true) :
    let btP := mkBtP tL tR brMRowT aLoP aHiP pInfoP s3P
    let S3_lo : ℕ → ℝ := fun q => (s3LoGet s3P q : ℝ) / 1000000
    let S3_hi : ℕ → ℝ := fun q => (s3HiGet s3P q : ℝ) / 1000000
    let brM : Fin 4 → ℕ → ℝ := fun r q => (brMGet brMRowT r.1 q : ℝ) / 10000
    let bt_d_lo : ℕ → ℝ := fun q => (btBdlGet btP q : ℝ) / 1000000
    let bt_d_hi : ℕ → ℝ := fun q => (btBdhGet btP q : ℝ) / 1000000
    let bt_o_lo : ℕ → ℝ := fun q => (btBolGet btP q : ℝ) / 1000000
    let bt_o_hi : ℕ → ℝ := fun q => (btBohGet btP q : ℝ) / 1000000
    ∀ q < 708, hasPartnerCond tL tR q →
      ∀ r : Fin 4, regMask tL tR q r = true → r ≠ 0 →
      ∀ qp, isPartnerQ tL tR q qp →
      ∀ s1 s2, S3_lo q ≤ s1 → s1 ≤ S3_hi q → S3_lo qp ≤ s2 → s2 ≤ S3_hi qp →
        let ak := brM r q
        let ap := brM (partnerRegOf q) qp
        let denom := s1 + ap * (s2 / (s2 + ak))
        bt_d_lo q ≤ 1 / denom ∧ 1 / denom ≤ bt_d_hi q ∧
        bt_o_lo q ≤ (ap / (s2 + ak)) / denom ∧ (ap / (s2 + ak)) / denom ≤ bt_o_hi q := by
  intro btP S3_lo S3_hi brM bt_d_lo bt_d_hi bt_o_lo bt_o_hi q hq hhas r hreg hr0 qp hqp s1 s2 hs1_lo hs1_hi hs2_lo hs2_hi ak ap denom
  rcases bt_extract_of_check hok q hq with ⟨bdl', bdh', bol', boh', dok', ht, e1, e2, e3, e4, _, _, _, _, hdok⟩
  have hhp : pInfoHasP (getPacked40 pInfoP q) = true := (hPI.hhasP q hq).mpr hhas
  rw [hhp] at ht
  rcases bt_true_tuple_unpack ht with
    ⟨a2l_raw, a2h_raw, s2l, s2h, ak_fnd, akl_raw, akh_raw,
     a2l, a2h, akl, akh, ul, uh, denom_lo, denom_hi,
     hf1, hf2, ha2l, ha2h, hakl, hakh, hul, huh, hdlo, hdhi, hbdl, hbdh, hbol, hboh, hdok'⟩
  rw [hdok] at hdok'
  have hdenlo_pos : 1 ≤ denom_lo := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hdok'.symm).1
  have hs2ak_pos : 1 ≤ s2l + akl := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hdok'.symm).2
  have hqp_mem := hPI.hqpm_le q hq qp hqp
  have hqp_lt : qp < 708 := by have := hqp.2.2.1; omega
  have hrk_eq : partnerRegN q = (partnerRegOf q).1 := partnerRegN_eq q
  have hfold1_inv : a2l_raw ≤ brMGet brMRowT (partnerRegOf q).1 qp ∧
      brMGet brMRowT (partnerRegOf q).1 qp ≤ a2h_raw ∧
      s2l ≤ s3LoGet s3P qp ∧ s3HiGet s3P qp ≤ s2h := by
    set qpm := pInfoQpm (getPacked40 pInfoP q)
    set qpx := pInfoQpx (getPacked40 pInfoP q)
    set rk := partnerRegN q
    set rkRow := BTree.get 2 brMRowT rk
    set step1 : (ℕ × ℕ × ℕ × ℕ) → ℕ → (ℕ × ℕ × ℕ × ℕ) := fun (al, ah, sl, sh) qp' =>
      match isPartnerN tL tR q qp' with
      | true =>
        let av := getPacked20 rkRow qp'
        let ql := s3LoGet s3P qp'
        let qh := s3HiGet s3P qp'
        (minN al av, maxN ah av, minN sl ql, maxN sh qh)
      | false => (al, ah, sl, sh)
    have hP_qp : isPartnerN tL tR q qp = true := (isPartnerN_iff tL tR q qp).mpr hqp
    have hind := (foldIcc_ind
      (P := fun i st =>
        (qp < i → st.1 ≤ getPacked20 rkRow qp ∧ getPacked20 rkRow qp ≤ st.2.1 ∧
          st.2.2.1 ≤ s3LoGet s3P qp ∧ s3HiGet s3P qp ≤ st.2.2.2) ∧
        (∀ x, qpm ≤ x → x < i → isPartnerN tL tR q x = true →
          st.1 ≤ getPacked20 rkRow x ∧ getPacked20 rkRow x ≤ st.2.1 ∧
          st.2.2.1 ≤ s3LoGet s3P x ∧ s3HiGet s3P x ≤ st.2.2.2))
      qpm qpx (350001, 0, 1000000000000, 0) step1
      ⟨fun h => by omega, fun x h1 h2 => by omega⟩
      (fun i st _ _ ⟨ih1, ih2⟩ => by
        dsimp only [step1]
        cases hpi : isPartnerN tL tR q i with
        | false =>
          refine ⟨fun hlt => ih1 (by
            have hne : qp ≠ i := fun heq => by subst heq; rw [hP_qp] at hpi; exact Bool.noConfusion hpi
            omega),
            fun x hx1 hx2 hpx => ih2 x hx1 (by
              have hne : x ≠ i := fun heq => by subst heq; rw [hpx] at hpi; exact Bool.noConfusion hpi
              omega) hpx⟩
        | true =>
          have hle_b := hbrM rk (by rw [hrk_eq]; exact (partnerRegOf q).isLt) i (by
            have := (isPartnerN_iff tL tR q i).mp hpi; exact this.2.2.1)
          have hs3_b := hs3_le i (by have := (isPartnerN_iff tL tR q i).mp hpi; exact this.2.2.1)
          simp only [minN_eq, maxN_eq]
          refine ⟨fun hlt => ?_, fun x hx1 hx2 hpx => ?_⟩
          · by_cases heq : qp = i
            · subst heq; exact ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩
            · rcases ih1 (by omega) with ⟨a, b, c, d⟩
              exact ⟨le_trans (min_le_left _ _) a, le_trans b (le_max_left _ _),
                le_trans (min_le_left _ _) c, le_trans d (le_max_left _ _)⟩
          · by_cases heq : x = i
            · subst heq; exact ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩
            · rcases ih2 x hx1 (by omega) hpx with ⟨a, b, c, d⟩
              exact ⟨le_trans (min_le_left _ _) a, le_trans b (le_max_left _ _),
                le_trans (min_le_left _ _) c, le_trans d (le_max_left _ _)⟩)).2 (by omega)
    have hres := hind.1 (by omega)
    change (foldIcc qpm qpx (350001, 0, 1000000000000, 0) step1) = (a2l_raw, a2h_raw, s2l, s2h) at hf1
    rw [hf1] at hres
    have hbr_eq : getPacked20 rkRow qp = brMGet brMRowT (partnerRegOf q).1 qp := by
      dsimp only [rkRow, brMGet]; rw [hrk_eq]
    rwa [hbr_eq] at hres
  have hfold2_inv : ak_fnd = true ∧ akl_raw ≤ brMGet brMRowT r.1 q ∧ brMGet brMRowT r.1 q ≤ akh_raw := by
    set step2 : (Bool × ℕ × ℕ) → ℕ → (Bool × ℕ × ℕ) := fun (fnd, lo, hi) r' =>
      match regMaskN tL tR q r' with
      | true =>
        let av := brMGet brMRowT r' q
        match fnd with | true => (true, minN lo av, maxN hi av) | false => (true, av, av)
      | false => (fnd, lo, hi)
    have hr1 : 1 ≤ r.1 := by cases r with | mk rv hrv => by_contra h; exact hr0 (Fin.ext (by omega))
    have hr3 : r.1 ≤ 3 := by omega
    have hrm : regMaskN tL tR q r.1 = true := by rw [regMaskN_eq]; exact hreg
    have hind := (foldIcc_ind
      (P := fun i st => r.1 < i → st.1 = true ∧ st.2.1 ≤ brMGet brMRowT r.1 q ∧ brMGet brMRowT r.1 q ≤ st.2.2)
      1 3 (false, 350001, 0) step2 (fun h => by omega)
      (fun i st _ _ ih hlt => by
        dsimp only [step2]
        cases hri : regMaskN tL tR q i with
        | false =>
          have hne : r.1 ≠ i := fun heq => by rw [← heq, hrm] at hri; exact Bool.noConfusion hri
          exact ih (by omega)
        | true =>
          by_cases heq : r.1 = i
          · subst heq; cases st.1 <;> simp [minN_eq, maxN_eq]
          · rcases ih (by omega) with ⟨hf, hlo, hhi⟩
            rw [hf]; dsimp only; rw [minN_eq, maxN_eq]
            exact ⟨rfl, le_trans (min_le_left _ _) hlo, le_trans hhi (le_max_left _ _)⟩)).2 (by omega)
    have hres := hind (by omega)
    change (foldIcc 1 3 (false, 350001, 0) step2) = (ak_fnd, akl_raw, akh_raw) at hf2
    rw [hf2] at hres
    exact hres
  have hak_lo : (akl : ℝ) / 1000000 ≤ ak := by
    rw [hakl, hfold2_inv.1]; simp only [↓reduceIte]
    dsimp only [ak, brM]
    have : (akl_raw : ℝ) ≤ (brMGet brMRowT r.1 q : ℝ) := by exact_mod_cast hfold2_inv.2.1
    push_cast; linarith
  have hak_hi : ak ≤ (akh : ℝ) / 1000000 := by
    rw [hakh, hfold2_inv.1]; simp only [↓reduceIte]
    dsimp only [ak, brM]
    have : (brMGet brMRowT r.1 q : ℝ) ≤ (akh_raw : ℝ) := by exact_mod_cast hfold2_inv.2.2
    push_cast; linarith
  have hap_lo : (a2l : ℝ) / 1000000 ≤ ap := by
    rw [ha2l]
    dsimp only [ap, brM]
    cases pInfoStrictP (getPacked40 pInfoP q) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]
      exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    | true =>
      simp only [↓reduceIte]
      have : (a2l_raw : ℝ) ≤ (brMGet brMRowT (partnerRegOf q).1 qp : ℝ) := by exact_mod_cast hfold1_inv.1
      push_cast; linarith
  have hap_hi : ap ≤ (a2h : ℝ) / 1000000 := by
    rw [ha2h]
    dsimp only [ap, brM]
    have : (brMGet brMRowT (partnerRegOf q).1 qp : ℝ) ≤ (a2h_raw : ℝ) := by exact_mod_cast hfold1_inv.2.1
    push_cast; linarith
  have hs2_l : (s2l : ℝ) / 1000000 ≤ s2 :=
    le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hfold1_inv.2.2.1) (by norm_num)) hs2_lo
  have hs2_h : s2 ≤ (s2h : ℝ) / 1000000 :=
    le_trans hs2_hi (div_le_div_of_nonneg_right (by exact_mod_cast hfold1_inv.2.2.2) (by norm_num))
  have hs2_le : s2l ≤ s2h := le_trans hfold1_inv.2.2.1 (le_trans (hs3_le qp hqp_lt).1 hfold1_inv.2.2.2)
  have hak_pos : 0 < ak :=
    div_pos (Nat.cast_pos.mpr (by have := (hbrM r.1 r.isLt q hq).1; omega)) (by norm_num)
  have hap_pos : 0 < ap :=
    div_pos (Nat.cast_pos.mpr (by have := (hbrM (partnerRegOf q).1 (partnerRegOf q).isLt qp hqp_lt).1; omega)) (by norm_num)
  dsimp only [bt_d_lo, bt_d_hi, bt_o_lo, bt_o_hi]
  rw [e1, e2, e3, e4]
  exact bt_with_partner_arith hs1_lo hs1_hi hs2_l hs2_h hs2_le hak_lo hak_hi hap_lo hap_hi
    hak_pos hap_pos hdenlo_pos hs2ak_pos hul huh hdlo hdhi hbdl hbdh hbol hboh

lemma bt_bounds_of_check {tL tR : ℕ} {brMRowT : BTree ℕ} {aLoP aHiP pInfoP s3P : ℕ}
    (hbrM : ∀ r < 4, ∀ q < 708, 1000 ≤ brMGet brMRowT r q ∧ brMGet brMRowT r q ≤ 350000)
    (_ha_lo_le : ∀ q < 708, ∀ r : Fin 4, regMask tL tR q r = true → getPacked20 aLoP q ≤ brMGet brMRowT r.1 q)
    (_ha_hi_ge : ∀ q < 708, ∀ r : Fin 4, regMask tL tR q r = true → brMGet brMRowT r.1 q ≤ getPacked20 aHiP q)
    (hPI : PInfoSpec tL tR pInfoP)
    (hs3_le : ∀ q < 708, s3LoGet s3P q ≤ s3HiGet s3P q ∧ s3HiGet s3P q ≤ 1000000000)
    (hok : checkBtBounds (mkBtP tL tR brMRowT aLoP aHiP pInfoP s3P) = true) :
    let btP := mkBtP tL tR brMRowT aLoP aHiP pInfoP s3P
    let S3_lo : ℕ → ℝ := fun q => (s3LoGet s3P q : ℝ) / 1000000
    let S3_hi : ℕ → ℝ := fun q => (s3HiGet s3P q : ℝ) / 1000000
    let brM : Fin 4 → ℕ → ℝ := fun r q => (brMGet brMRowT r.1 q : ℝ) / 10000
    let bt_d_lo : ℕ → ℝ := fun q => (btBdlGet btP q : ℝ) / 1000000
    let bt_d_hi : ℕ → ℝ := fun q => (btBdhGet btP q : ℝ) / 1000000
    let bt_o_lo : ℕ → ℝ := fun q => (btBolGet btP q : ℝ) / 1000000
    let bt_o_hi : ℕ → ℝ := fun q => (btBohGet btP q : ℝ) / 1000000
    (∀ q < 708, btBdlGet btP q ≤ btBdhGet btP q ∧ btBdhGet btP q ≤ 100000000 ∧
      btBolGet btP q ≤ btBohGet btP q ∧ btBohGet btP q ≤ 100000000) ∧
    (∀ q < 708, 0 ≤ bt_d_lo q ∧ bt_d_lo q ≤ bt_d_hi q ∧ bt_d_hi q ≤ 100 ∧
      0 ≤ bt_o_lo q ∧ bt_o_lo q ≤ bt_o_hi q ∧ bt_o_hi q ≤ 100) ∧
    (∀ q < 708, ¬strictPartnerIn tL tR q → ∀ s1, S3_lo q ≤ s1 → s1 ≤ S3_hi q →
      bt_d_lo q ≤ 1 / s1 ∧ 1 / s1 ≤ bt_d_hi q ∧ bt_o_lo q ≤ 0) ∧
    (∀ q < 708, hasPartnerCond tL tR q →
      ∀ r : Fin 4, regMask tL tR q r = true → r ≠ 0 →
      ∀ qp, isPartnerQ tL tR q qp →
      ∀ s1 s2, S3_lo q ≤ s1 → s1 ≤ S3_hi q → S3_lo qp ≤ s2 → s2 ≤ S3_hi qp →
        let ak := brM r q
        let ap := brM (partnerRegOf q) qp
        let denom := s1 + ap * (s2 / (s2 + ak))
        bt_d_lo q ≤ 1 / denom ∧ 1 / denom ≤ bt_d_hi q ∧
        bt_o_lo q ≤ (ap / (s2 + ak)) / denom ∧ (ap / (s2 + ak)) / denom ≤ bt_o_hi q) := by
  intro btP S3_lo S3_hi brM bt_d_lo bt_d_hi bt_o_lo bt_o_hi
  have hbt_nat : ∀ q < 708, btBdlGet btP q ≤ btBdhGet btP q ∧ btBdhGet btP q ≤ 100000000 ∧
      btBolGet btP q ≤ btBohGet btP q ∧ btBohGet btP q ≤ 100000000 := by
    intro q hq
    rcases bt_extract_of_check hok q hq with ⟨_, _, _, _, _, _, e1, e2, e3, e4, hle1, hcap1, hle2, hcap2, _⟩
    rw [e1, e2, e3, e4]
    exact ⟨hle1, hcap1, hle2, hcap2⟩
  refine ⟨hbt_nat, ?_, bt_no_partner_of_check hPI hs3_le hok, bt_with_partner_of_check hbrM hPI hs3_le hok⟩
  intro q hq
  rcases hbt_nat q hq with ⟨h1, h2, h3, h4⟩
  dsimp only [bt_d_lo, bt_d_hi, bt_o_lo, bt_o_hi]
  refine ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast h1) (by norm_num),
    by have : (btBdhGet btP q : ℝ) ≤ 100000000 := Nat.cast_le.mpr h2; linarith,
    by positivity, div_le_div_of_nonneg_right (by exact_mod_cast h3) (by norm_num),
    by have : (btBohGet btP q : ℝ) ≤ 100000000 := Nat.cast_le.mpr h4; linarith⟩

lemma packResVal_lt (tL tR : ℕ) (brMRowT : BTree ℕ) (pInfoP s3P q : ℕ) :
    packResVal tL tR brMRowT pInfoP s3P q < 2 ^ 130 := by
  unfold packResVal
  have hc : 2 * OFF_RES < 2 ^ 32 := by unfold OFF_RES; norm_num
  exact pack4_lt (s := 32) (t := 2)
    (pack_min_lt hc) (pack_min_lt hc) (pack_min_lt hc) (pack_min_lt hc) (pack_bool_lt _)

private lemma unpack_res_word {a b c d e w1 w2 w3 w4 : ℕ}
    (h1 : w1 = Nat.land (minN a (2 * OFF_RES) + (minN b (2 * OFF_RES) <<< 32) +
      (minN c (2 * OFF_RES) <<< 64) + (minN d (2 * OFF_RES) <<< 96) + (e <<< 128)) MASK32)
    (h2 : w2 = Nat.land ((minN a (2 * OFF_RES) + (minN b (2 * OFF_RES) <<< 32) +
      (minN c (2 * OFF_RES) <<< 64) + (minN d (2 * OFF_RES) <<< 96) + (e <<< 128)) >>> 32) MASK32)
    (h3 : w3 = Nat.land ((minN a (2 * OFF_RES) + (minN b (2 * OFF_RES) <<< 32) +
      (minN c (2 * OFF_RES) <<< 64) + (minN d (2 * OFF_RES) <<< 96) + (e <<< 128)) >>> 64) MASK32)
    (h4 : w4 = Nat.land ((minN a (2 * OFF_RES) + (minN b (2 * OFF_RES) <<< 32) +
      (minN c (2 * OFF_RES) <<< 64) + (minN d (2 * OFF_RES) <<< 96) + (e <<< 128)) >>> 96) MASK32)
    (h5 : Nat.beq (Nat.land ((minN a (2 * OFF_RES) + (minN b (2 * OFF_RES) <<< 32) +
      (minN c (2 * OFF_RES) <<< 64) + (minN d (2 * OFF_RES) <<< 96) + (e <<< 128)) >>> 128) 1) 1 = true)
    (he : e ≤ 1) :
    w1 = minN a (2 * OFF_RES) ∧ w2 = minN b (2 * OFF_RES) ∧
    w3 = minN c (2 * OFF_RES) ∧ w4 = minN d (2 * OFF_RES) ∧ e = 1 := by
  have hc32 : 2 * OFF_RES < 2 ^ 32 := by unfold OFF_RES; norm_num
  have ha : minN a (2 * OFF_RES) < 2 ^ 32 := pack_min_lt hc32
  have hb : minN b (2 * OFF_RES) < 2 ^ 32 := pack_min_lt hc32
  have hc : minN c (2 * OFF_RES) < 2 ^ 32 := pack_min_lt hc32
  have hd : minN d (2 * OFF_RES) < 2 ^ 32 := pack_min_lt hc32
  set cap := 2 * OFF_RES
  set w := minN a cap + (minN b cap <<< 32) + (minN c cap <<< 64) + (minN d cap <<< 96) + (e <<< 128)
  have hw0 : w = minN a cap + ((minN b cap + ((minN c cap + ((minN d cap + (e <<< 32)) <<< 32)) <<< 32)) <<< 32) := by
    dsimp only [w]
    simp only [Nat.shiftLeft_eq, show (64 : ℕ) = 32 + 32 by rfl, show (96 : ℕ) = 32 + 32 + 32 by rfl,
      show (128 : ℕ) = 32 + 32 + 32 + 32 by rfl, Nat.pow_add]
    generalize (2 ^ 32 : ℕ) = B; ring
  have hw1 : w >>> 32 = minN b cap + ((minN c cap + ((minN d cap + (e <<< 32)) <<< 32)) <<< 32) := by
    rw [hw0, bitfield_hi ha]
  have hw2 : w >>> 64 = minN c cap + ((minN d cap + (e <<< 32)) <<< 32) := by
    rw [show (64 : ℕ) = 32 + 32 by rfl, Nat.shiftRight_add, hw1, bitfield_hi hb]
  have hw3 : w >>> 96 = minN d cap + (e <<< 32) := by
    rw [show (96 : ℕ) = 64 + 32 by rfl, Nat.shiftRight_add, hw2, bitfield_hi hc]
  have hw4 : w >>> 128 = e := by
    rw [show (128 : ℕ) = 96 + 32 by rfl, Nat.shiftRight_add, hw3, bitfield_hi hd]
  rw [hw4] at h5
  have he1 : e = 1 := by
    have : e = 0 ∨ e = 1 := by omega
    rcases this with rfl | rfl
    · simp at h5
    · rfl
  refine ⟨?_, ?_, ?_, ?_, he1⟩
  · rw [h1, hw0]; unfold MASK32; exact bitfield_lo ha
  · rw [h2, hw1]; unfold MASK32; exact bitfield_lo hb
  · rw [h3, hw2]; unfold MASK32; exact bitfield_lo hc
  · rw [h4, hw3]; unfold MASK32; exact bitfield_lo hd

private lemma res_q_spec {tL tR : ℕ} {brMRowT : BTree ℕ} {pInfoP s3P : ℕ}
    (hPI : PInfoSpec tL tR pInfoP)
    (hok : checkResBounds (mkResP tL tR brMRowT pInfoP s3P) = true)
    (q : ℕ) (hq : q < 708) :
    let resP := mkResP tL tR brMRowT pInfoP s3P
    let r1_lo := rstarLoN q (2 * (73 + q))
    let r1_lo_hi := rstarHiN q (2 * (73 + q))
    let r1_hi := rstarHiN q (2 * (72 + q))
    let r1_avg_lo := rstarLoN q (2 * (72 + q) + 1)
    let r1_avg_hi := divCeilN (r1_lo_hi + r1_hi) 2
    resLoGet resP q ≤ resHiGet resP q ∧ resHiGet resP q ≤ 2 * OFF_RES ∧
    resAvgLoGet resP q ≤ resAvgHiGet resP q ∧ resAvgHiGet resP q ≤ 2 * OFF_RES ∧
    (regMask tL tR q 0 = true →
      let lo_v := (brMGet brMRowT 0 q * s3LoGet s3P q) / 10000
      let hi_v := divCeilN (brMGet brMRowT 0 q * s3HiGet s3P q) 10000
      hi_v ≤ r1_lo + OFF_RES ∧ hi_v ≤ r1_avg_lo + OFF_RES ∧
      resLoGet resP q ≤ r1_lo + OFF_RES - hi_v ∧ r1_hi + OFF_RES - lo_v ≤ resHiGet resP q ∧
      resAvgLoGet resP q ≤ r1_avg_lo + OFF_RES - hi_v ∧ r1_avg_hi + OFF_RES - lo_v ≤ resAvgHiGet resP q) ∧
    (∀ r : Fin 4, regMask tL tR q r = true → r ≠ 0 →
      ∀ qp, isPartnerQ tL tR q qp → partnerInReg r qp →
      let lo_v := (brMGet brMRowT r.1 q * (s3LoGet s3P q + brMGet brMRowT (partnerRegOf q).1 qp * 100)) / 10000
      let hi_v := divCeilN (brMGet brMRowT r.1 q * (s3HiGet s3P q + brMGet brMRowT (partnerRegOf q).1 qp * 100)) 10000
      hi_v ≤ r1_lo + OFF_RES ∧ hi_v ≤ r1_avg_lo + OFF_RES ∧
      resLoGet resP q ≤ r1_lo + OFF_RES - hi_v ∧ r1_hi + OFF_RES - lo_v ≤ resHiGet resP q ∧
      resAvgLoGet resP q ≤ r1_avg_lo + OFF_RES - hi_v ∧ r1_avg_hi + OFF_RES - lo_v ≤ resAvgHiGet resP q) := by
  intro resP r1_lo r1_lo_hi r1_hi r1_avg_lo r1_avg_hi
  unfold checkResBounds at hok
  rw [allRange_iff] at hok
  have hlane : lane 130 resP q = packResVal tL tR brMRowT pInfoP s3P q := by
    dsimp only [resP, mkResP]
    rw [lane_packStrictDC 130 708 _ 10 (by norm_num) (fun k _ => packResVal_lt _ _ _ _ _ k) q, ite_eq_left hq]
  have hget : ∀ (off M : ℕ), off + 32 ≤ 130 → M ≤ 2 ^ 32 - 1 →
      Nat.land (resP >>> (130 * q + off)) M = Nat.land ((lane 130 resP q) >>> off) M := by
    intro off M hoff hM
    apply Nat.eq_of_testBit_eq; intro b
    simp only [testBit_land, Nat.testBit_shiftRight, lane_testBit]
    by_cases hb : b < 32
    · simp only [decide_eq_true (show off + b < 130 by omega), Bool.true_and]
      rw [show 130 * q + off + b = 130 * q + (off + b) by omega]
    · have hM0 : M.testBit b = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hM
        (lt_of_lt_of_le (by omega : 2 ^ 32 - 1 < 2 ^ 32) (Nat.pow_le_pow_right (by omega) (by omega))))
      simp [hM0]
  have hg1 := hget 0 MASK32 (by omega) (by unfold MASK32; simp only [Nat.shiftLeft_eq]; norm_num)
  have hg2 := hget 32 MASK32 (by omega) (by unfold MASK32; simp only [Nat.shiftLeft_eq]; norm_num)
  have hg3 := hget 64 MASK32 (by omega) (by unfold MASK32; simp only [Nat.shiftLeft_eq]; norm_num)
  have hg4 := hget 96 MASK32 (by omega) (by unfold MASK32; simp only [Nat.shiftLeft_eq]; norm_num)
  have hg5 : Nat.land (resP >>> (130 * q + 128)) 1 = Nat.land ((lane 130 resP q) >>> 128) 1 := by
    apply Nat.eq_of_testBit_eq; intro b
    simp only [testBit_land, Nat.testBit_shiftRight, lane_testBit]
    cases b with
    | zero => simp [show 128 + 0 < 130 by omega]
    | succ b' => simp [Nat.testBit_lt_two_pow (show (1 : ℕ) < 2 ^ (b' + 1) from Nat.one_lt_two_pow (by omega))]
  have h5 : Nat.beq (Nat.land ((packResVal tL tR brMRowT pInfoP s3P q) >>> 128) 1) 1 = true := by
    have hokq := hok q hq
    unfold resOkGet at hokq
    rwa [hg5, hlane] at hokq
  have h1 : resLoGet resP q = Nat.land (packResVal tL tR brMRowT pInfoP s3P q) MASK32 := by
    unfold resLoGet; rw [add_zero] at hg1; rw [hg1, Nat.shiftRight_zero, hlane]
  have h2 : resHiGet resP q = Nat.land ((packResVal tL tR brMRowT pInfoP s3P q) >>> 32) MASK32 := by
    unfold resHiGet; rw [hg2, hlane]
  have h3 : resAvgLoGet resP q = Nat.land ((packResVal tL tR brMRowT pInfoP s3P q) >>> 64) MASK32 := by
    unfold resAvgLoGet; rw [hg3, hlane]
  have h4 : resAvgHiGet resP q = Nat.land ((packResVal tL tR brMRowT pInfoP s3P q) >>> 96) MASK32 := by
    unfold resAvgHiGet; rw [hg4, hlane]
  unfold packResVal at h1 h2 h3 h4 h5; dsimp only at h1 h2 h3 h4 h5
  rcases unpack_res_word h1 h2 h3 h4 h5 (by split <;> omega) with ⟨h1, h2, h3, h4, h5⟩
  set s3l := s3LoGet s3P q
  set s3h := s3HiGet s3P q
  set pw := getPacked40 pInfoP q
  set qpm := pInfoQpm pw
  set qpx := pInfoQpx pw
  set rk := partnerRegN q
  set rkRow := BTree.get 2 brMRowT rk
  set big := 2 * OFF_RES + 1
  set stepRes : (ℕ × ℕ × ℕ × ℕ × Bool) → ℕ → (ℕ × ℕ × ℕ × ℕ × Bool) := fun (loA, hiA, alo, ahi, ok) r =>
    match regMaskN tL tR q r with
    | false => (loA, hiA, alo, ahi, ok)
    | true =>
      let aq := brMGet brMRowT r q
      match Nat.beq r 0 with
      | true =>
        let lo_v := (aq * s3l) / 10000
        let hi_v := divCeilN (aq * s3h) 10000
        let ok' := ok && Nat.ble hi_v (r1_lo + OFF_RES) && Nat.ble hi_v (r1_avg_lo + OFF_RES) &&
          Nat.ble (r1_hi + OFF_RES) (lo_v + 2 * OFF_RES) &&
          Nat.ble (r1_avg_hi + OFF_RES) (lo_v + 2 * OFF_RES)
        (minN loA (r1_lo + OFF_RES - hi_v), maxN hiA (r1_hi + OFF_RES - lo_v),
         minN alo (r1_avg_lo + OFF_RES - hi_v), maxN ahi (r1_avg_hi + OFF_RES - lo_v), ok')
      | false =>
        let (fnd, a2l_raw, a2h_raw) :=
          foldIcc qpm qpx (false, 350001, 0) fun (f, al, ah) qp =>
            match isPartnerN tL tR q qp && partnerInRegN r qp with
            | true =>
              let av := getPacked20 rkRow qp
              match f with | true => (true, minN al av, maxN ah av) | false => (true, av, av)
            | false => (f, al, ah)
        match fnd with
        | false => (loA, hiA, alo, ahi, ok)
        | true =>
          let lo_v := (aq * (s3l + a2l_raw * 100)) / 10000
          let hi_v := divCeilN (aq * (s3h + a2h_raw * 100)) 10000
          let ok' := ok && Nat.ble hi_v (r1_lo + OFF_RES) && Nat.ble hi_v (r1_avg_lo + OFF_RES) &&
            Nat.ble (r1_hi + OFF_RES) (lo_v + 2 * OFF_RES) &&
            Nat.ble (r1_avg_hi + OFF_RES) (lo_v + 2 * OFF_RES)
          (minN loA (r1_lo + OFF_RES - hi_v), maxN hiA (r1_hi + OFF_RES - lo_v),
           minN alo (r1_avg_lo + OFF_RES - hi_v), maxN ahi (r1_avg_hi + OFF_RES - lo_v), ok')
  have hst_bridge : ∀ (f1 f2 : (ℕ × ℕ × ℕ × ℕ × Bool) → ℕ → (ℕ × ℕ × ℕ × ℕ × Bool)),
      (∀ x r, f1 x r = f2 x r) →
      foldRange 4 (big, 0, big, 0, true) f1 = foldRange 4 (big, 0, big, 0, true) f2 :=
    fun _ _ h => congrArg _ (funext fun x => funext fun r => h x r)
  rw [hst_bridge _ stepRes (fun ⟨loA, hiA, alo, ahi, ok⟩ r => by
    dsimp only [stepRes]
    cases regMaskN tL tR q r
    · rfl
    · cases Nat.beq r 0
      · have hf : ∀ (g1 g2 : (Bool × ℕ × ℕ) → ℕ → (Bool × ℕ × ℕ)),
            (∀ y qp, g1 y qp = g2 y qp) →
            foldIcc qpm qpx (false, 350001, 0) g1 = foldIcc qpm qpx (false, 350001, 0) g2 :=
          fun _ _ h => congrArg _ (funext fun y => funext fun qp => h y qp)
        rw [hf _ (fun (f, al, ah) qp =>
          match isPartnerN tL tR q qp && partnerInRegN r qp with
          | true =>
            let av := getPacked20 rkRow qp
            match f with | true => (true, minN al av, maxN ah av) | false => (true, av, av)
          | false => (f, al, ah)) (fun ⟨f, al, ah⟩ qp => by
            cases (isPartnerN tL tR q qp && partnerInRegN r qp)
            · rfl
            · cases f <;> rfl)]
        cases (foldIcc qpm qpx (false, 350001, 0) _).1 <;> rfl
      · rfl)] at h1 h2 h3 h4 h5
  rcases hst : foldRange 4 (big, 0, big, 0, true) stepRes with ⟨loA, hiA, alo, ahi, ok⟩
  rw [hst] at h1 h2 h3 h4 h5
  dsimp only at h1 h2 h3 h4 h5
  have hokF : (ok && Nat.ble loA hiA && Nat.ble hiA (2 * OFF_RES) &&
      Nat.ble alo ahi && Nat.ble ahi (2 * OFF_RES)) = true := by
    split at h5
    · rename_i heq; exact heq
    · omega
  simp only [Bool.and_eq_true, Nat.ble_eq] at hokF
  rcases hokF with ⟨⟨⟨⟨hst_ok, hle1⟩, hcap1⟩, hle2⟩, hcap2⟩
  rw [minN_eq, min_eq_left (by omega)] at h1
  rw [minN_eq, min_eq_left hcap1] at h2
  rw [minN_eq, min_eq_left (by omega)] at h3
  rw [minN_eq, min_eq_left hcap2] at h4
  have h1' : resLoGet resP q = loA := h1
  have h2' : resHiGet resP q = hiA := h2
  have h3' : resAvgLoGet resP q = alo := h3
  have h4' : resAvgHiGet resP q = ahi := h4
  have hind := foldRange_ind
    (P := fun idx s =>
      s.2.2.2.2 = true →
      (0 < idx → regMask tL tR q 0 = true →
        let lo_v := (brMGet brMRowT 0 q * s3LoGet s3P q) / 10000
        let hi_v := divCeilN (brMGet brMRowT 0 q * s3HiGet s3P q) 10000
        hi_v ≤ r1_lo + OFF_RES ∧ hi_v ≤ r1_avg_lo + OFF_RES ∧
        s.1 ≤ r1_lo + OFF_RES - hi_v ∧ r1_hi + OFF_RES - lo_v ≤ s.2.1 ∧
        s.2.2.1 ≤ r1_avg_lo + OFF_RES - hi_v ∧ r1_avg_hi + OFF_RES - lo_v ≤ s.2.2.2.1) ∧
      (∀ r : Fin 4, r.1 < idx → regMask tL tR q r = true → r ≠ 0 →
        ∀ qp, isPartnerQ tL tR q qp → partnerInReg r qp →
        let lo_v := (brMGet brMRowT r.1 q * (s3LoGet s3P q + brMGet brMRowT (partnerRegOf q).1 qp * 100)) / 10000
        let hi_v := divCeilN (brMGet brMRowT r.1 q * (s3HiGet s3P q + brMGet brMRowT (partnerRegOf q).1 qp * 100)) 10000
        hi_v ≤ r1_lo + OFF_RES ∧ hi_v ≤ r1_avg_lo + OFF_RES ∧
        s.1 ≤ r1_lo + OFF_RES - hi_v ∧ r1_hi + OFF_RES - lo_v ≤ s.2.1 ∧
        s.2.2.1 ≤ r1_avg_lo + OFF_RES - hi_v ∧ r1_avg_hi + OFF_RES - lo_v ≤ s.2.2.2.1))
    4 (big, 0, big, 0, true) stepRes
    (fun _ => ⟨fun h => by omega, fun _ h => by omega⟩)
    (fun idx s hidx ih hs' => by
      dsimp only [stepRes] at hs' ⊢
      cases hrm : regMaskN tL tR q idx with
      | false =>
        rw [hrm] at hs'; dsimp only at hs' ⊢
        rcases ih hs' with ⟨ih0, ihp⟩
        refine ⟨fun h0 hreg0 => ih0 (by
            have hne : idx ≠ 0 := fun heq => by
              subst heq
              have hm0 := regMaskN_eq tL tR q (0 : Fin 4)
              simp only [Fin.val_zero] at hm0
              rw [hm0, hreg0] at hrm; exact Bool.noConfusion hrm
            omega) hreg0,
          fun r hr hregr hr0 qp hqp hpir => ihp r (by
            have hne : r.1 ≠ idx := fun heq => by rw [← heq, regMaskN_eq, hregr] at hrm; exact Bool.noConfusion hrm
            omega) hregr hr0 qp hqp hpir⟩
      | true =>
        rw [hrm] at hs'; dsimp only at hs' ⊢
        cases hidx0 : Nat.beq idx 0 with
        | true =>
          have h0 : idx = 0 := Nat.eq_of_beq_eq_true hidx0
          subst h0; rw [hidx0] at hs'; dsimp only at hs' ⊢
          simp only [Bool.and_eq_true, Nat.ble_eq] at hs'
          rcases hs' with ⟨⟨⟨⟨_, hhi1⟩, hhi2⟩, _⟩, _⟩
          simp only [minN_eq, maxN_eq]
          refine ⟨fun _ _ => ⟨hhi1, hhi2, min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩,
            fun r hr _ hr0 => by omega⟩
        | false =>
          have hne0 : idx ≠ 0 := fun heq => by subst heq; simp at hidx0
          rw [hidx0] at hs'; dsimp only at hs' ⊢
          set stepF2 : (Bool × ℕ × ℕ) → ℕ → (Bool × ℕ × ℕ) := fun (f, al, ah) qp =>
            match isPartnerN tL tR q qp && partnerInRegN idx qp with
            | true =>
              let av := getPacked20 rkRow qp
              match f with | true => (true, minN al av, maxN ah av) | false => (true, av, av)
            | false => (f, al, ah)
          set f2 := foldIcc qpm qpx (false, 350001, 0) stepF2
          have hf2_spec : ∀ qp, isPartnerQ tL tR q qp → partnerInReg ⟨idx, hidx⟩ qp →
              f2.1 = true ∧ f2.2.1 ≤ brMGet brMRowT (partnerRegOf q).1 qp ∧
              brMGet brMRowT (partnerRegOf q).1 qp ≤ f2.2.2 := by
            intro qp hqp hpir
            have hqpm : qpm ≤ qp ∧ qp ≤ qpx := hPI.hqpm_le q hq qp hqp
            have hcond : (isPartnerN tL tR q qp && partnerInRegN idx qp) = true := by
              simp only [Bool.and_eq_true]
              exact ⟨(isPartnerN_iff tL tR q qp).mpr hqp, (partnerInRegN_iff ⟨idx, hidx⟩ qp).mpr hpir⟩
            have hind2 := (foldIcc_ind
              (P := fun j st2 => qp < j → st2.1 = true ∧ st2.2.1 ≤ getPacked20 rkRow qp ∧ getPacked20 rkRow qp ≤ st2.2.2)
              qpm qpx (false, 350001, 0) stepF2 (fun h => by omega)
              (fun j st2 _ _ ih2 hlt => by
                dsimp only [stepF2]
                cases hc : isPartnerN tL tR q j && partnerInRegN idx j with
                | false =>
                  have hne : qp ≠ j := fun heq => by subst heq; rw [hcond] at hc; exact Bool.noConfusion hc
                  exact ih2 (by omega)
                | true =>
                  by_cases heq : qp = j
                  · subst heq; cases st2.1 <;> simp [minN_eq, maxN_eq]
                  · rcases ih2 (by omega) with ⟨hf, hlo, hhi⟩
                    rw [hf]; dsimp only; rw [minN_eq, maxN_eq]
                    exact ⟨rfl, le_trans (min_le_left _ _) hlo, le_trans hhi (le_max_left _ _)⟩)).2 (by omega)
            have hres := hind2 (by omega)
            have hbr_eq : getPacked20 rkRow qp = brMGet brMRowT (partnerRegOf q).1 qp := by
              dsimp only [rkRow, brMGet, rk]; rw [partnerRegN_eq q]
            rwa [hbr_eq] at hres
          cases hf2 : f2.1 with
          | false =>
            rw [hf2] at hs'; dsimp only at hs' ⊢
            rcases ih hs' with ⟨ih0, ihp⟩
            refine ⟨fun _ hreg0 => ih0 (by omega) hreg0, fun r hr hregr hr0 qp hqp hpir => ?_⟩
            have hne : r.1 ≠ idx := fun heq => by
              have hfin : r = ⟨idx, hidx⟩ := Fin.ext heq
              rw [hfin] at hpir
              have := (hf2_spec qp hqp hpir).1
              rw [hf2] at this; exact Bool.false_ne_true this
            exact ihp r (by omega) hregr hr0 qp hqp hpir
          | true =>
            rw [hf2] at hs'; dsimp only at hs' ⊢
            simp only [Bool.and_eq_true, Nat.ble_eq] at hs'
            rcases hs' with ⟨⟨⟨⟨hs_prev, hhi1⟩, hhi2⟩, _⟩, _⟩
            rcases ih hs_prev with ⟨ih0, ihp⟩
            simp only [minN_eq, maxN_eq]
            refine ⟨fun _ hreg0 => ?_, fun r hr hregr hr0 qp hqp hpir => ?_⟩
            · rcases ih0 (by omega) hreg0 with ⟨a1, a2, a3, a4, a5, a6⟩
              exact ⟨a1, a2, le_trans (min_le_left _ _) a3, le_trans a4 (le_max_left _ _),
                le_trans (min_le_left _ _) a5, le_trans a6 (le_max_left _ _)⟩
            · by_cases heq : r.1 = idx
              · have hfin : r = ⟨idx, hidx⟩ := Fin.ext heq
                rw [hfin] at hpir
                rcases hf2_spec qp hqp hpir with ⟨_, ha_lo, ha_hi⟩
                rw [heq]
                have hlov : (brMGet brMRowT idx q * (s3LoGet s3P q + f2.2.1 * 100)) / 10000 ≤
                    (brMGet brMRowT idx q * (s3LoGet s3P q + brMGet brMRowT (partnerRegOf q).1 qp * 100)) / 10000 :=
                  Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha_lo) _))
                have hhiv : divCeilN (brMGet brMRowT idx q * (s3HiGet s3P q + brMGet brMRowT (partnerRegOf q).1 qp * 100)) 10000 ≤
                    divCeilN (brMGet brMRowT idx q * (s3HiGet s3P q + f2.2.2 * 100)) 10000 := by
                  unfold divCeilN
                  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
                    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha_hi) _)) _) _)
                dsimp only [s3l, s3h] at hhi1 hhi2 ⊢
                exact ⟨le_trans hhiv hhi1, le_trans hhiv hhi2,
                  le_trans (min_le_right _ _) (Nat.sub_le_sub_left hhiv _),
                  le_trans (Nat.sub_le_sub_left hlov _) (le_max_right _ _),
                  le_trans (min_le_right _ _) (Nat.sub_le_sub_left hhiv _),
                  le_trans (Nat.sub_le_sub_left hlov _) (le_max_right _ _)⟩
              · rcases ihp r (by omega) hregr hr0 qp hqp hpir with ⟨a1, a2, a3, a4, a5, a6⟩
                exact ⟨a1, a2, le_trans (min_le_left _ _) a3, le_trans a4 (le_max_left _ _),
                  le_trans (min_le_left _ _) a5, le_trans a6 (le_max_left _ _)⟩)
  rw [hst] at hind
  rcases hind hst_ok with ⟨h0, hp_all⟩
  rw [h1', h2', h3', h4']
  exact ⟨hle1, hcap1, hle2, hcap2, h0 (by omega), fun r => hp_all r r.isLt⟩

lemma res_bounds_of_check {tL tR : ℕ} {brMRowT : BTree ℕ} {pInfoP s3P : ℕ}
    (hbrM : ∀ r < 4, ∀ q < 708, 1000 ≤ brMGet brMRowT r q ∧ brMGet brMRowT r q ≤ 350000)
    (hPI : PInfoSpec tL tR pInfoP)
    (hok : checkResBounds (mkResP tL tR brMRowT pInfoP s3P) = true) :
    let resP := mkResP tL tR brMRowT pInfoP s3P
    let S3_lo : ℕ → ℝ := fun q => (s3LoGet s3P q : ℝ) / 1000000
    let S3_hi : ℕ → ℝ := fun q => (s3HiGet s3P q : ℝ) / 1000000
    let brM : Fin 4 → ℕ → ℝ := fun r q => (brMGet brMRowT r.1 q : ℝ) / 10000
    let res_lo : ℕ → ℝ := fun q => (((resLoGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000
    let res_hi : ℕ → ℝ := fun q => (((resHiGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000
    let res_avg_lo : ℕ → ℝ := fun q => (((resAvgLoGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000
    let res_avg_hi : ℕ → ℝ := fun q => (((resAvgHiGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000
    (∀ q < 708, resLoGet resP q ≤ resHiGet resP q ∧ resHiGet resP q ≤ 2 * OFF_RES ∧
      resAvgLoGet resP q ≤ resAvgHiGet resP q ∧ resAvgHiGet resP q ≤ 2 * OFF_RES) ∧
    (∀ q < 708, |res_lo q| ≤ 1000 ∧ |res_hi q| ≤ 1000 ∧ |res_avg_lo q| ≤ 1000 ∧ |res_avg_hi q| ≤ 1000) ∧
    (∀ q < 708, regMask tL tR q 0 = true →
      res_lo q ≤ RstarQ q (losF q + 1 / 1200) - brM 0 q * S3_hi q ∧
      RstarQ q (losF q) - brM 0 q * S3_lo q ≤ res_hi q ∧
      res_avg_lo q ≤ RstarQ q (midsF q) - brM 0 q * S3_hi q ∧
      (RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2 - brM 0 q * S3_lo q ≤ res_avg_hi q) ∧
    (∀ q < 708, ∀ r : Fin 4, regMask tL tR q r = true → r ≠ 0 →
      ∀ qp, isPartnerQ tL tR q qp → partnerInReg r qp →
      res_lo q ≤ RstarQ q (losF q + 1 / 1200) - brM r q * (S3_hi q + brM (partnerRegOf q) qp) ∧
      RstarQ q (losF q) - brM r q * (S3_lo q + brM (partnerRegOf q) qp) ≤ res_hi q ∧
      res_avg_lo q ≤ RstarQ q (midsF q) - brM r q * (S3_hi q + brM (partnerRegOf q) qp) ∧
      (RstarQ q (losF q) + RstarQ q (losF q + 1 / 1200)) / 2 -
        brM r q * (S3_lo q + brM (partnerRegOf q) qp) ≤ res_avg_hi q) := by
  have _ := hbrM
  intro resP S3_lo S3_hi brM res_lo res_hi res_avg_lo res_avg_hi
  refine ⟨fun q hq =>
      let h := res_q_spec hPI hok q hq
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
    ?_, ?_, ?_⟩
  · intro q hq
    rcases res_q_spec hPI hok q hq with ⟨h1, h2, h3, h4, _, _⟩
    have habs : ∀ x : ℕ, x ≤ 2 * OFF_RES → |((x : ℝ) - (OFF_RES : ℝ)) / 1000000| ≤ 1000 := fun x hx => by
      have hxR : (x : ℝ) ≤ 2 * (OFF_RES : ℝ) := by exact_mod_cast hx
      have h0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
      have hoff : (OFF_RES : ℝ) = 1000000000 := by unfold OFF_RES; norm_num
      rw [hoff] at hxR ⊢
      rw [abs_le]; constructor <;> linarith
    exact ⟨habs _ (le_trans h1 h2), habs _ h2, habs _ (le_trans h3 h4), habs _ h4⟩
  · intro q hq hreg0
    rcases (res_q_spec hPI hok q hq).2.2.2.2.1 hreg0 with ⟨hhi1, hhi2, hlo, hhi, halo, hahi⟩
    have hr1 := rstarBoundsN_sound (q := q) (m := 2 * (73 + q)) (by omega) (by omega) (by omega)
    have hr2 := rstarBoundsN_sound (q := q) (m := 2 * (72 + q)) (by omega) (by omega) (by omega)
    have hr3 := rstarBoundsN_sound (q := q) (m := 2 * (72 + q) + 1) (by omega) (by omega) (by omega)
    have hm1 : ((2 * (73 + q) : ℕ) : ℝ) / 2400 = losF q + 1 / 1200 := by unfold losF; push_cast; ring
    have hm2 : ((2 * (72 + q) : ℕ) : ℝ) / 2400 = losF q := by unfold losF; push_cast; ring
    have hm3 : ((2 * (72 + q) + 1 : ℕ) : ℝ) / 2400 = midsF q := by unfold midsF; push_cast; ring
    rw [hm1] at hr1; rw [hm2] at hr2; rw [hm3] at hr3
    have hfl := divFloorN_le (brMGet brMRowT 0 q * s3LoGet s3P q) (by norm_num : 0 < 10000)
    have hcl := le_divCeilN (brMGet brMRowT 0 q * s3HiGet s3P q) (by norm_num : 0 < 10000)
    have hcl_avg := le_divCeilN (rstarHiN q (2 * (73 + q)) + rstarHiN q (2 * (72 + q))) (by norm_num : 0 < 2)
    have hlo_R : (resLoGet resP q : ℝ) ≤ (rstarLoN q (2 * (73 + q)) : ℝ) + (OFF_RES : ℝ) -
        ((divCeilN (brMGet brMRowT 0 q * s3HiGet s3P q) 10000 : ℕ) : ℝ) := by
      have : (resLoGet resP q : ℝ) ≤ ((rstarLoN q (2 * (73 + q)) + OFF_RES -
          divCeilN (brMGet brMRowT 0 q * s3HiGet s3P q) 10000 : ℕ) : ℝ) := by exact_mod_cast hlo
      rw [Nat.cast_sub hhi1, Nat.cast_add] at this; exact this
    have halo_R : (resAvgLoGet resP q : ℝ) ≤ (rstarLoN q (2 * (72 + q) + 1) : ℝ) + (OFF_RES : ℝ) -
        ((divCeilN (brMGet brMRowT 0 q * s3HiGet s3P q) 10000 : ℕ) : ℝ) := by
      have : (resAvgLoGet resP q : ℝ) ≤ ((rstarLoN q (2 * (72 + q) + 1) + OFF_RES -
          divCeilN (brMGet brMRowT 0 q * s3HiGet s3P q) 10000 : ℕ) : ℝ) := by exact_mod_cast halo
      rw [Nat.cast_sub hhi2, Nat.cast_add] at this; exact this
    have hhi_R : (rstarHiN q (2 * (72 + q)) : ℝ) + (OFF_RES : ℝ) -
        (((brMGet brMRowT 0 q * s3LoGet s3P q) / 10000 : ℕ) : ℝ) ≤ (resHiGet resP q : ℝ) := by
      have : ((rstarHiN q (2 * (72 + q)) + OFF_RES -
          (brMGet brMRowT 0 q * s3LoGet s3P q) / 10000 : ℕ) : ℝ) ≤ (resHiGet resP q : ℝ) := by exact_mod_cast hhi
      by_cases hle : (brMGet brMRowT 0 q * s3LoGet s3P q) / 10000 ≤ rstarHiN q (2 * (72 + q)) + OFF_RES
      · rw [Nat.cast_sub hle, Nat.cast_add] at this; exact this
      · have : (rstarHiN q (2 * (72 + q)) : ℝ) + (OFF_RES : ℝ) <
            (((brMGet brMRowT 0 q * s3LoGet s3P q) / 10000 : ℕ) : ℝ) := by exact_mod_cast (by omega : rstarHiN q (2 * (72 + q)) + OFF_RES < (brMGet brMRowT 0 q * s3LoGet s3P q) / 10000)
        have : (0 : ℝ) ≤ (resHiGet resP q : ℝ) := by positivity
        linarith
    have hahi_R : ((divCeilN (rstarHiN q (2 * (73 + q)) + rstarHiN q (2 * (72 + q))) 2 : ℕ) : ℝ) + (OFF_RES : ℝ) -
        (((brMGet brMRowT 0 q * s3LoGet s3P q) / 10000 : ℕ) : ℝ) ≤ (resAvgHiGet resP q : ℝ) := by
      have : ((divCeilN (rstarHiN q (2 * (73 + q)) + rstarHiN q (2 * (72 + q))) 2 + OFF_RES -
          (brMGet brMRowT 0 q * s3LoGet s3P q) / 10000 : ℕ) : ℝ) ≤ (resAvgHiGet resP q : ℝ) := by exact_mod_cast hahi
      by_cases hle : (brMGet brMRowT 0 q * s3LoGet s3P q) / 10000 ≤
          divCeilN (rstarHiN q (2 * (73 + q)) + rstarHiN q (2 * (72 + q))) 2 + OFF_RES
      · rw [Nat.cast_sub hle, Nat.cast_add] at this; exact this
      · have : ((divCeilN (rstarHiN q (2 * (73 + q)) + rstarHiN q (2 * (72 + q))) 2 : ℕ) : ℝ) + (OFF_RES : ℝ) <
            (((brMGet brMRowT 0 q * s3LoGet s3P q) / 10000 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : divCeilN (rstarHiN q (2 * (73 + q)) + rstarHiN q (2 * (72 + q))) 2 + OFF_RES < (brMGet brMRowT 0 q * s3LoGet s3P q) / 10000)
        have : (0 : ℝ) ≤ (resAvgHiGet resP q : ℝ) := by positivity
        linarith
    dsimp only [res_lo, res_hi, res_avg_lo, res_avg_hi, brM, S3_lo, S3_hi]
    simp only [Fin.val_zero]
    push_cast at hfl hcl hcl_avg
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro q hq r hreg hr0 qp hqp hpir
    rcases (res_q_spec hPI hok q hq).2.2.2.2.2 r hreg hr0 qp hqp hpir with ⟨hhi1, hhi2, hlo, hhi, halo, hahi⟩
    have hr1 := rstarBoundsN_sound (q := q) (m := 2 * (73 + q)) (by omega) (by omega) (by omega)
    have hr2 := rstarBoundsN_sound (q := q) (m := 2 * (72 + q)) (by omega) (by omega) (by omega)
    have hr3 := rstarBoundsN_sound (q := q) (m := 2 * (72 + q) + 1) (by omega) (by omega) (by omega)
    have hm1 : ((2 * (73 + q) : ℕ) : ℝ) / 2400 = losF q + 1 / 1200 := by unfold losF; push_cast; ring
    have hm2 : ((2 * (72 + q) : ℕ) : ℝ) / 2400 = losF q := by unfold losF; push_cast; ring
    have hm3 : ((2 * (72 + q) + 1 : ℕ) : ℝ) / 2400 = midsF q := by unfold midsF; push_cast; ring
    rw [hm1] at hr1; rw [hm2] at hr2; rw [hm3] at hr3
    set lo_v := (brMGet brMRowT r.1 q * (s3LoGet s3P q + brMGet brMRowT (partnerRegOf q).1 qp * 100)) / 10000
    set hi_v := divCeilN (brMGet brMRowT r.1 q * (s3HiGet s3P q + brMGet brMRowT (partnerRegOf q).1 qp * 100)) 10000
    have hfl := divFloorN_le (brMGet brMRowT r.1 q * (s3LoGet s3P q + brMGet brMRowT (partnerRegOf q).1 qp * 100)) (by norm_num : 0 < 10000)
    have hcl := le_divCeilN (brMGet brMRowT r.1 q * (s3HiGet s3P q + brMGet brMRowT (partnerRegOf q).1 qp * 100)) (by norm_num : 0 < 10000)
    have hcl_avg := le_divCeilN (rstarHiN q (2 * (73 + q)) + rstarHiN q (2 * (72 + q))) (by norm_num : 0 < 2)
    have hlo_R : (resLoGet resP q : ℝ) ≤ (rstarLoN q (2 * (73 + q)) : ℝ) + (OFF_RES : ℝ) - (hi_v : ℝ) := by
      have : (resLoGet resP q : ℝ) ≤ ((rstarLoN q (2 * (73 + q)) + OFF_RES - hi_v : ℕ) : ℝ) := by exact_mod_cast hlo
      rw [Nat.cast_sub hhi1, Nat.cast_add] at this; exact this
    have halo_R : (resAvgLoGet resP q : ℝ) ≤ (rstarLoN q (2 * (72 + q) + 1) : ℝ) + (OFF_RES : ℝ) - (hi_v : ℝ) := by
      have : (resAvgLoGet resP q : ℝ) ≤ ((rstarLoN q (2 * (72 + q) + 1) + OFF_RES - hi_v : ℕ) : ℝ) := by exact_mod_cast halo
      rw [Nat.cast_sub hhi2, Nat.cast_add] at this; exact this
    have hhi_R : (rstarHiN q (2 * (72 + q)) : ℝ) + (OFF_RES : ℝ) - (lo_v : ℝ) ≤ (resHiGet resP q : ℝ) := by
      have : ((rstarHiN q (2 * (72 + q)) + OFF_RES - lo_v : ℕ) : ℝ) ≤ (resHiGet resP q : ℝ) := by exact_mod_cast hhi
      by_cases hle : lo_v ≤ rstarHiN q (2 * (72 + q)) + OFF_RES
      · rw [Nat.cast_sub hle, Nat.cast_add] at this; exact this
      · have : (rstarHiN q (2 * (72 + q)) : ℝ) + (OFF_RES : ℝ) < (lo_v : ℝ) := by
          exact_mod_cast (by omega : rstarHiN q (2 * (72 + q)) + OFF_RES < lo_v)
        have : (0 : ℝ) ≤ (resHiGet resP q : ℝ) := by positivity
        linarith
    have hahi_R : ((divCeilN (rstarHiN q (2 * (73 + q)) + rstarHiN q (2 * (72 + q))) 2 : ℕ) : ℝ) +
        (OFF_RES : ℝ) - (lo_v : ℝ) ≤ (resAvgHiGet resP q : ℝ) := by
      have : ((divCeilN (rstarHiN q (2 * (73 + q)) + rstarHiN q (2 * (72 + q))) 2 + OFF_RES - lo_v : ℕ) : ℝ) ≤
          (resAvgHiGet resP q : ℝ) := by exact_mod_cast hahi
      by_cases hle : lo_v ≤ divCeilN (rstarHiN q (2 * (73 + q)) + rstarHiN q (2 * (72 + q))) 2 + OFF_RES
      · rw [Nat.cast_sub hle, Nat.cast_add] at this; exact this
      · have : ((divCeilN (rstarHiN q (2 * (73 + q)) + rstarHiN q (2 * (72 + q))) 2 : ℕ) : ℝ) + (OFF_RES : ℝ) < (lo_v : ℝ) := by
          exact_mod_cast (by omega : divCeilN (rstarHiN q (2 * (73 + q)) + rstarHiN q (2 * (72 + q))) 2 + OFF_RES < lo_v)
        have : (0 : ℝ) ≤ (resAvgHiGet resP q : ℝ) := by positivity
        linarith
    dsimp only [res_lo, res_hi, res_avg_lo, res_avg_hi, brM, S3_lo, S3_hi]
    push_cast at hfl hcl hcl_avg
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma boxDivPosSh_sound {a0 a1 b0_sh b1_sh d0 d1 : ℕ} {a b d : ℝ}
    (hd0 : 0 < d0) (ha0 : (a0 : ℝ) ≤ a) (ha1 : a ≤ (a1 : ℝ))
    (hb0 : (b0_sh : ℝ) - (OFF_RES : ℝ) ≤ b) (hb1 : b ≤ (b1_sh : ℝ) - (OFF_RES : ℝ))
    (hd_lo : (d0 : ℝ) ≤ d) (hd_hi : d ≤ (d1 : ℝ))
    (hok : (boxDivPosSh a0 a1 b0_sh b1_sh d0 d1).2.2 = true) :
    let res := boxDivPosSh a0 a1 b0_sh b1_sh d0 d1
    ((res.1 : ℝ) - (OFF_UR : ℝ)) ≤ a * b / d ∧ a * b / d ≤ ((res.2.1 : ℝ) - (OFF_UR : ℝ)) := by
  intro res
  dsimp only [res] at hok ⊢
  unfold boxDivPosSh at hok ⊢
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  have hd_pos : 0 < d := lt_of_lt_of_le (by exact_mod_cast hd0) hd_lo
  have hd1_pos : 0 < d1 := by
    have : (0 : ℝ) < (d1 : ℝ) := lt_of_lt_of_le hd_pos hd_hi
    exact_mod_cast this
  have hd0_nn : (0 : ℝ) ≤ (d0 : ℝ) := Nat.cast_nonneg d0
  have ha1_nn : (0 : ℝ) ≤ (a1 : ℝ) := Nat.cast_nonneg a1
  have ha_nn : 0 ≤ a := le_trans (Nat.cast_nonneg a0) ha0
  constructor
  · cases h0 : Nat.ble OFF_RES b0_sh with
    | true =>
      have hge : OFF_RES ≤ b0_sh := Nat.le_of_ble_eq_true h0
      simp only [h0] at hok ⊢
      have hfl := divFloorN_le (a0 * (b0_sh - OFF_RES)) hd1_pos
      have hsub : ((b0_sh - OFF_RES : ℕ) : ℝ) = (b0_sh : ℝ) - (OFF_RES : ℝ) := Nat.cast_sub hge
      have h1 : (((OFF_UR + a0 * (b0_sh - OFF_RES) / d1 : ℕ) : ℝ) - (OFF_UR : ℝ)) ≤
          (a0 : ℝ) * ((b0_sh : ℝ) - (OFF_RES : ℝ)) / (d1 : ℝ) := by
        rw [Nat.cast_add, ← hsub]; push_cast at hfl ⊢; linarith
      have h2 : (a0 : ℝ) * ((b0_sh : ℝ) - (OFF_RES : ℝ)) / (d1 : ℝ) ≤ a * b / d := by
        rw [div_le_div_iff₀ (by exact_mod_cast hd1_pos) hd_pos]
        have hb_nn : 0 ≤ (b0_sh : ℝ) - (OFF_RES : ℝ) := by rw [← hsub]; exact Nat.cast_nonneg _
        have hmul1 : (a0 : ℝ) * ((b0_sh : ℝ) - (OFF_RES : ℝ)) ≤ a * b :=
          mul_le_mul ha0 hb0 hb_nn ha_nn
        exact mul_le_mul hmul1 hd_hi hd_pos.le (mul_nonneg ha_nn (le_trans hb_nn hb0))
      exact le_trans h1 h2
    | false =>
      have hlt : b0_sh < OFF_RES := lt_of_ble_eq_false h0
      simp only [h0] at hok ⊢
      have hq_le : divCeilN (a1 * (OFF_RES - b0_sh)) d0 ≤ OFF_UR := Nat.le_of_ble_eq_true hok.1
      have hcl := le_divCeilN (a1 * (OFF_RES - b0_sh)) hd0
      have hsub : ((OFF_RES - b0_sh : ℕ) : ℝ) = (OFF_RES : ℝ) - (b0_sh : ℝ) := Nat.cast_sub hlt.le
      have hsub_nn : 0 ≤ (OFF_RES : ℝ) - (b0_sh : ℝ) := by rw [← hsub]; exact Nat.cast_nonneg _
      have h1 : -((a1 : ℝ) * ((OFF_RES : ℝ) - (b0_sh : ℝ)) / (d0 : ℝ)) ≤ a * b / d := by
        rw [← neg_div, div_le_div_iff₀ (by exact_mod_cast hd0) hd_pos]
        have hmb : -b ≤ (OFF_RES : ℝ) - (b0_sh : ℝ) := by linarith
        by_cases hb_sign : 0 ≤ b
        · have : 0 ≤ a * b * (d0 : ℝ) := mul_nonneg (mul_nonneg ha_nn hb_sign) hd0_nn
          have : 0 ≤ (a1 : ℝ) * ((OFF_RES : ℝ) - (b0_sh : ℝ)) * d := mul_nonneg (mul_nonneg ha1_nn hsub_nn) hd_pos.le
          linarith
        · have hmul1 : a * (-b) ≤ (a1 : ℝ) * ((OFF_RES : ℝ) - (b0_sh : ℝ)) :=
            mul_le_mul ha1 hmb (by linarith) ha1_nn
          have hmul2 : a * (-b) * (d0 : ℝ) ≤ (a1 : ℝ) * ((OFF_RES : ℝ) - (b0_sh : ℝ)) * d :=
            mul_le_mul hmul1 hd_lo hd0_nn (mul_nonneg ha1_nn hsub_nn)
          linarith
      have h2 : (((OFF_UR - divCeilN (a1 * (OFF_RES - b0_sh)) d0 : ℕ) : ℝ) - (OFF_UR : ℝ)) ≤
          -((a1 : ℝ) * ((OFF_RES : ℝ) - (b0_sh : ℝ)) / (d0 : ℝ)) := by
        rw [Nat.cast_sub hq_le, ← hsub]; push_cast at hcl ⊢; linarith
      exact le_trans h2 h1
  · cases h1 : Nat.ble OFF_RES b1_sh with
    | true =>
      have hge : OFF_RES ≤ b1_sh := Nat.le_of_ble_eq_true h1
      simp only [h1] at hok ⊢
      have hcl := le_divCeilN (a1 * (b1_sh - OFF_RES)) hd0
      have hsub : ((b1_sh - OFF_RES : ℕ) : ℝ) = (b1_sh : ℝ) - (OFF_RES : ℝ) := Nat.cast_sub hge
      have hsub_nn : 0 ≤ (b1_sh : ℝ) - (OFF_RES : ℝ) := by rw [← hsub]; exact Nat.cast_nonneg _
      have h2 : a * b / d ≤ (a1 : ℝ) * ((b1_sh : ℝ) - (OFF_RES : ℝ)) / (d0 : ℝ) := by
        rw [div_le_div_iff₀ hd_pos (by exact_mod_cast hd0)]
        by_cases hb_sign : 0 ≤ b
        · have hmul1 : a * b ≤ (a1 : ℝ) * ((b1_sh : ℝ) - (OFF_RES : ℝ)) :=
            mul_le_mul ha1 hb1 hb_sign ha1_nn
          exact mul_le_mul hmul1 hd_lo hd0_nn (mul_nonneg ha1_nn hsub_nn)
        · have : a * b * (d0 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha_nn (by linarith)) hd0_nn
          have : 0 ≤ (a1 : ℝ) * ((b1_sh : ℝ) - (OFF_RES : ℝ)) * d := mul_nonneg (mul_nonneg ha1_nn hsub_nn) hd_pos.le
          linarith
      have h3 : (a1 : ℝ) * ((b1_sh : ℝ) - (OFF_RES : ℝ)) / (d0 : ℝ) ≤
          (((OFF_UR + divCeilN (a1 * (b1_sh - OFF_RES)) d0 : ℕ) : ℝ) - (OFF_UR : ℝ)) := by
        rw [Nat.cast_add, ← hsub]; push_cast at hcl ⊢; linarith
      exact le_trans h2 h3
    | false =>
      have hlt : b1_sh < OFF_RES := lt_of_ble_eq_false h1
      simp only [h1] at hok ⊢
      have hq_le : a0 * (OFF_RES - b1_sh) / d1 ≤ OFF_UR := Nat.le_of_ble_eq_true hok.2
      have hfl := divFloorN_le (a0 * (OFF_RES - b1_sh)) hd1_pos
      have hsub : ((OFF_RES - b1_sh : ℕ) : ℝ) = (OFF_RES : ℝ) - (b1_sh : ℝ) := Nat.cast_sub hlt.le
      have h2 : a * b / d ≤ -((a0 : ℝ) * ((OFF_RES : ℝ) - (b1_sh : ℝ)) / (d1 : ℝ)) := by
        rw [← neg_div, div_le_div_iff₀ hd_pos (by exact_mod_cast hd1_pos)]
        have hmb : (OFF_RES : ℝ) - (b1_sh : ℝ) ≤ -b := by linarith
        have hmb_nn : 0 ≤ (OFF_RES : ℝ) - (b1_sh : ℝ) := by rw [← hsub]; exact Nat.cast_nonneg _
        have hmul1 : (a0 : ℝ) * ((OFF_RES : ℝ) - (b1_sh : ℝ)) ≤ a * (-b) :=
          mul_le_mul ha0 hmb hmb_nn ha_nn
        have hmul2 : (a0 : ℝ) * ((OFF_RES : ℝ) - (b1_sh : ℝ)) * d ≤ a * (-b) * (d1 : ℝ) :=
          mul_le_mul hmul1 hd_hi hd_pos.le (mul_nonneg ha_nn (by linarith))
        linarith
      have h3 : -((a0 : ℝ) * ((OFF_RES : ℝ) - (b1_sh : ℝ)) / (d1 : ℝ)) ≤
          (((OFF_UR - a0 * (OFF_RES - b1_sh) / d1 : ℕ) : ℝ) - (OFF_UR : ℝ)) := by
        rw [Nat.cast_sub hq_le, ← hsub]; push_cast at hfl ⊢; linarith
      exact le_trans h2 h3

lemma boxDivNegSh_sound {a0 a1 b0_sh b1_sh d0 d1 : ℕ} {a b d : ℝ}
    (hd0 : 0 < d0) (ha0 : (a0 : ℝ) ≤ a) (ha1 : a ≤ (a1 : ℝ))
    (hb0 : (b0_sh : ℝ) - (OFF_RES : ℝ) ≤ b) (hb1 : b ≤ (b1_sh : ℝ) - (OFF_RES : ℝ))
    (hd_lo : (d0 : ℝ) ≤ d) (hd_hi : d ≤ (d1 : ℝ))
    (hok : (boxDivNegSh a0 a1 b0_sh b1_sh d0 d1).2.2 = true) :
    let res := boxDivNegSh a0 a1 b0_sh b1_sh d0 d1
    ((res.1 : ℝ) - (OFF_UR : ℝ)) ≤ -(a * b / d) ∧ -(a * b / d) ≤ ((res.2.1 : ℝ) - (OFF_UR : ℝ)) := by
  -- Notice `boxDivNegSh` is exact negation of `boxDivPosSh`!
  intro res
  dsimp only [res] at hok ⊢
  unfold boxDivNegSh at hok ⊢
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  have hd_pos : 0 < d := lt_of_lt_of_le (by exact_mod_cast hd0) hd_lo
  have hd1_pos : 0 < d1 := by
    have : (0 : ℝ) < (d1 : ℝ) := lt_of_lt_of_le hd_pos hd_hi
    exact_mod_cast this
  have hd0_nn : (0 : ℝ) ≤ (d0 : ℝ) := Nat.cast_nonneg d0
  have ha1_nn : (0 : ℝ) ≤ (a1 : ℝ) := Nat.cast_nonneg a1
  have ha_nn : 0 ≤ a := le_trans (Nat.cast_nonneg a0) ha0
  constructor
  · cases h1 : Nat.ble OFF_RES b1_sh with
    | true =>
      have hge : OFF_RES ≤ b1_sh := Nat.le_of_ble_eq_true h1
      simp only [h1] at hok ⊢
      have hq_le : divCeilN (a1 * (b1_sh - OFF_RES)) d0 ≤ OFF_UR := Nat.le_of_ble_eq_true hok.1
      have hcl := le_divCeilN (a1 * (b1_sh - OFF_RES)) hd0
      have hsub : ((b1_sh - OFF_RES : ℕ) : ℝ) = (b1_sh : ℝ) - (OFF_RES : ℝ) := Nat.cast_sub hge
      have hsub_nn : 0 ≤ (b1_sh : ℝ) - (OFF_RES : ℝ) := by rw [← hsub]; exact Nat.cast_nonneg _
      have h2 : a * b / d ≤ (a1 : ℝ) * ((b1_sh : ℝ) - (OFF_RES : ℝ)) / (d0 : ℝ) := by
        rw [div_le_div_iff₀ hd_pos (by exact_mod_cast hd0)]
        by_cases hb_sign : 0 ≤ b
        · exact mul_le_mul (mul_le_mul ha1 hb1 hb_sign ha1_nn) hd_lo hd0_nn (mul_nonneg ha1_nn hsub_nn)
        · have : a * b * (d0 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha_nn (by linarith)) hd0_nn
          have : 0 ≤ (a1 : ℝ) * ((b1_sh : ℝ) - (OFF_RES : ℝ)) * d := mul_nonneg (mul_nonneg ha1_nn hsub_nn) hd_pos.le
          linarith
      rw [Nat.cast_sub hq_le]; rw [← hsub] at h2; push_cast at hcl ⊢; linarith
    | false =>
      have hlt : b1_sh < OFF_RES := lt_of_ble_eq_false h1
      simp only [h1] at hok ⊢
      have hfl := divFloorN_le (a0 * (OFF_RES - b1_sh)) hd1_pos
      have hsub : ((OFF_RES - b1_sh : ℕ) : ℝ) = (OFF_RES : ℝ) - (b1_sh : ℝ) := Nat.cast_sub hlt.le
      have h2 : (a0 : ℝ) * ((OFF_RES : ℝ) - (b1_sh : ℝ)) / (d1 : ℝ) ≤ -(a * b / d) := by
        rw [← neg_div, div_le_div_iff₀ (by exact_mod_cast hd1_pos) hd_pos]
        have hmb : (OFF_RES : ℝ) - (b1_sh : ℝ) ≤ -b := by linarith
        have hmb_nn : 0 ≤ (OFF_RES : ℝ) - (b1_sh : ℝ) := by rw [← hsub]; exact Nat.cast_nonneg _
        have hmul1 : (a0 : ℝ) * ((OFF_RES : ℝ) - (b1_sh : ℝ)) ≤ a * (-b) := mul_le_mul ha0 hmb hmb_nn ha_nn
        have hmul2 := mul_le_mul hmul1 hd_hi hd_pos.le (mul_nonneg ha_nn (by linarith))
        linarith
      rw [Nat.cast_add]; rw [← hsub] at h2; push_cast at hfl ⊢; linarith
  · cases h0 : Nat.ble OFF_RES b0_sh with
    | true =>
      have hge : OFF_RES ≤ b0_sh := Nat.le_of_ble_eq_true h0
      simp only [h0] at hok ⊢
      have hq_le : a0 * (b0_sh - OFF_RES) / d1 ≤ OFF_UR := Nat.le_of_ble_eq_true hok.2
      have hfl := divFloorN_le (a0 * (b0_sh - OFF_RES)) hd1_pos
      have hsub : ((b0_sh - OFF_RES : ℕ) : ℝ) = (b0_sh : ℝ) - (OFF_RES : ℝ) := Nat.cast_sub hge
      have h2 : (a0 : ℝ) * ((b0_sh : ℝ) - (OFF_RES : ℝ)) / (d1 : ℝ) ≤ a * b / d := by
        rw [div_le_div_iff₀ (by exact_mod_cast hd1_pos) hd_pos]
        have hb_nn : 0 ≤ (b0_sh : ℝ) - (OFF_RES : ℝ) := by rw [← hsub]; exact Nat.cast_nonneg _
        exact mul_le_mul (mul_le_mul ha0 hb0 hb_nn ha_nn) hd_hi hd_pos.le (mul_nonneg ha_nn (le_trans hb_nn hb0))
      rw [Nat.cast_sub hq_le]; rw [← hsub] at h2; push_cast at hfl ⊢; linarith
    | false =>
      have hlt : b0_sh < OFF_RES := lt_of_ble_eq_false h0
      simp only [h0] at hok ⊢
      have hcl := le_divCeilN (a1 * (OFF_RES - b0_sh)) hd0
      have hsub : ((OFF_RES - b0_sh : ℕ) : ℝ) = (OFF_RES : ℝ) - (b0_sh : ℝ) := Nat.cast_sub hlt.le
      have hsub_nn : 0 ≤ (OFF_RES : ℝ) - (b0_sh : ℝ) := by rw [← hsub]; exact Nat.cast_nonneg _
      have h2 : -(a * b / d) ≤ (a1 : ℝ) * ((OFF_RES : ℝ) - (b0_sh : ℝ)) / (d0 : ℝ) := by
        rw [← neg_div, div_le_div_iff₀ hd_pos (by exact_mod_cast hd0)]
        by_cases hb_sign : 0 ≤ b
        · have : -(a * b) * (d0 : ℝ) ≤ 0 := by
            have : 0 ≤ a * b * (d0 : ℝ) := mul_nonneg (mul_nonneg ha_nn hb_sign) hd0_nn
            linarith
          have : 0 ≤ (a1 : ℝ) * ((OFF_RES : ℝ) - (b0_sh : ℝ)) * d := mul_nonneg (mul_nonneg ha1_nn hsub_nn) hd_pos.le
          linarith
        · have hmul1 : a * (-b) ≤ (a1 : ℝ) * ((OFF_RES : ℝ) - (b0_sh : ℝ)) :=
            mul_le_mul ha1 (by linarith) (by linarith) ha1_nn
          have hmul2 := mul_le_mul hmul1 hd_lo hd0_nn (mul_nonneg ha1_nn hsub_nn)
          linarith
      rw [Nat.cast_add]; rw [← hsub] at h2; push_cast at hcl ⊢; linarith

lemma signedDivFloorSh_sound {pos neg d : ℕ} (hd : 0 < d)
    (hok : (signedDivFloorSh pos neg d).2 = true) :
    (((signedDivFloorSh pos neg d).1 : ℝ) - (OFF_UR : ℝ)) ≤ ((pos : ℝ) - (neg : ℝ)) / (d : ℝ) := by
  unfold signedDivFloorSh at hok ⊢
  cases h : Nat.ble neg pos with
  | true =>
    have hle : neg ≤ pos := Nat.le_of_ble_eq_true h
    simp only [h] at hok ⊢
    have hfl := divFloorN_le (pos - neg) hd
    rw [Nat.cast_add]; rw [Nat.cast_sub hle] at hfl; linarith
  | false =>
    have hlt : pos < neg := lt_of_ble_eq_false h
    simp only [h] at hok ⊢
    have hq_le : divCeilN (neg - pos) d ≤ OFF_UR := Nat.le_of_ble_eq_true hok
    have hcl := le_divCeilN (neg - pos) hd
    rw [Nat.cast_sub hq_le]; rw [Nat.cast_sub hlt.le] at hcl
    have hneg : ((pos : ℝ) - (neg : ℝ)) / (d : ℝ) = -(((neg : ℝ) - (pos : ℝ)) / (d : ℝ)) := by ring
    linarith

lemma signedDivCeilSh_sound {pos neg d : ℕ} (hd : 0 < d)
    (hok : (signedDivCeilSh pos neg d).2 = true) :
    ((pos : ℝ) - (neg : ℝ)) / (d : ℝ) ≤ (((signedDivCeilSh pos neg d).1 : ℝ) - (OFF_UR : ℝ)) := by
  unfold signedDivCeilSh at hok ⊢
  cases h : Nat.ble neg pos with
  | true =>
    have hle : neg ≤ pos := Nat.le_of_ble_eq_true h
    simp only [h] at hok ⊢
    have hcl := le_divCeilN (pos - neg) hd
    rw [Nat.cast_add]; rw [Nat.cast_sub hle] at hcl; linarith
  | false =>
    have hlt : pos < neg := lt_of_ble_eq_false h
    simp only [h] at hok ⊢
    have hq_le : (neg - pos) / d ≤ OFF_UR := Nat.le_of_ble_eq_true hok
    have hfl := divFloorN_le (neg - pos) hd
    rw [Nat.cast_sub hq_le]; rw [Nat.cast_sub hlt.le] at hfl
    have hneg : ((pos : ℝ) - (neg : ℝ)) / (d : ℝ) = -(((neg : ℝ) - (pos : ℝ)) / (d : ℝ)) := by ring
    linarith

lemma packUrC2Val_lt (tL tR : ℕ) (brMRowT : BTree ℕ) (aLoP aHiP pInfoP btP resP q : ℕ) :
    packUrC2Val tL tR brMRowT aLoP aHiP pInfoP btP resP q < 2 ^ 170 := by
  unfold packUrC2Val
  have hc : 2 * OFF_UR < 2 ^ 42 := by unfold OFF_UR; norm_num
  exact pack4_lt (s := 42) (t := 2)
    (pack_min_lt hc) (pack_min_lt hc) (pack_min_lt hc) (pack_min_lt hc) (pack_bool_lt _)

private lemma unpack_urc2_extract (a b c d e : ℕ) :
    let cap := 2 * OFF_UR
    let w := minN a cap + (minN b cap <<< 42) + (minN c cap <<< 84) + (minN d cap <<< 126) + (e <<< 168)
    Nat.land w MASK42 = minN a cap ∧
    Nat.land (w >>> 42) MASK42 = minN b cap ∧
    Nat.land (w >>> 84) MASK42 = minN c cap ∧
    Nat.land (w >>> 126) MASK42 = minN d cap ∧
    w >>> 168 = e := by
  intro cap w
  have hc42 : cap < 2 ^ 42 := by dsimp only [cap]; unfold OFF_UR; norm_num
  have ha : minN a cap < 2 ^ 42 := pack_min_lt hc42
  have hb : minN b cap < 2 ^ 42 := pack_min_lt hc42
  have hc : minN c cap < 2 ^ 42 := pack_min_lt hc42
  have hd : minN d cap < 2 ^ 42 := pack_min_lt hc42
  have hw0 : w = minN a cap + ((minN b cap + ((minN c cap + ((minN d cap + (e <<< 42)) <<< 42)) <<< 42)) <<< 42) := by
    dsimp only [w]
    simp only [Nat.shiftLeft_eq, show (84 : ℕ) = 42 + 42 by rfl, show (126 : ℕ) = 42 + 42 + 42 by rfl,
      show (168 : ℕ) = 42 + 42 + 42 + 42 by rfl, Nat.pow_add]
    generalize (2 ^ 42 : ℕ) = B; ring
  have hw1 : w >>> 42 = minN b cap + ((minN c cap + ((minN d cap + (e <<< 42)) <<< 42)) <<< 42) := by
    rw [hw0, bitfield_hi ha]
  have hw2 : w >>> 84 = minN c cap + ((minN d cap + (e <<< 42)) <<< 42) := by
    rw [show (84 : ℕ) = 42 + 42 by rfl, Nat.shiftRight_add, hw1, bitfield_hi hb]
  have hw3 : w >>> 126 = minN d cap + (e <<< 42) := by
    rw [show (126 : ℕ) = 84 + 42 by rfl, Nat.shiftRight_add, hw2, bitfield_hi hc]
  have hw4 : w >>> 168 = e := by
    rw [show (168 : ℕ) = 126 + 42 by rfl, Nat.shiftRight_add, hw3, bitfield_hi hd]
  refine ⟨?_, ?_, ?_, ?_, hw4⟩
  · rw [hw0]; unfold MASK42; exact bitfield_lo ha
  · rw [hw1]; unfold MASK42; exact bitfield_lo hb
  · rw [hw2]; unfold MASK42; exact bitfield_lo hc
  · rw [hw3]; unfold MASK42; exact bitfield_lo hd

lemma urC2_bounds_of_check {tL tR : ℕ} {brMRowT : BTree ℕ} {aLoP aHiP pInfoP btP resP : ℕ}
    (hbrM : ∀ r < 4, ∀ q < 708, 1000 ≤ brMGet brMRowT r q ∧ brMGet brMRowT r q ≤ 350000)
    (ha_lo : ∀ q < 708, 1000 ≤ getPacked20 aLoP q)
    (hPI : PInfoSpec tL tR pInfoP)
    (hok : checkC2Bounds (mkUrC2P tL tR brMRowT aLoP aHiP pInfoP btP resP) = true) :
    let urC2P := mkUrC2P tL tR brMRowT aLoP aHiP pInfoP btP resP
    let brM : Fin 4 → ℕ → ℝ := fun r q => (brMGet brMRowT r.1 q : ℝ) / 10000
    let a_lo : ℕ → ℝ := fun q => (getPacked20 aLoP q : ℝ) / 10000
    let a_hi : ℕ → ℝ := fun q => (getPacked20 aHiP q : ℝ) / 10000
    let bt_d_lo : ℕ → ℝ := fun q => (btBdlGet btP q : ℝ) / 1000000
    let bt_d_hi : ℕ → ℝ := fun q => (btBdhGet btP q : ℝ) / 1000000
    let bt_o_lo : ℕ → ℝ := fun q => (btBolGet btP q : ℝ) / 1000000
    let bt_o_hi : ℕ → ℝ := fun q => (btBohGet btP q : ℝ) / 1000000
    let res_lo : ℕ → ℝ := fun q => (((resLoGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000
    let res_hi : ℕ → ℝ := fun q => (((resHiGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000
    let ur_lo : ℕ → ℝ := fun q => (((urLoGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
    let ur_hi : ℕ → ℝ := fun q => (((urHiGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
    let c2_lo : ℕ → ℝ := fun q => (((c2LoGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
    let c2_hi : ℕ → ℝ := fun q => (((c2HiGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
    (∀ q < 708, ¬hasPartnerCond tL tR q →
      ∀ bd rv av, bt_d_lo q ≤ bd → bd ≤ bt_d_hi q →
        res_lo q ≤ rv → rv ≤ res_hi q → a_lo q ≤ av → av ≤ a_hi q →
        ur_lo q ≤ bd * rv / av ∧ bd * rv / av ≤ ur_hi q) ∧
    (∀ q < 708, hasPartnerCond tL tR q →
      ∀ bd bo rv av, bt_d_lo q ≤ bd → bd ≤ bt_d_hi q →
        bt_o_lo q ≤ bo → bo ≤ bt_o_hi q →
        res_lo q ≤ rv → rv ≤ res_hi q → a_lo q ≤ av → av ≤ a_hi q →
        ∀ rp ap,
          ((rp = 0 ∧ ap = 1) ∨
            ∃ qp, isPartnerQ tL tR q qp ∧
              res_lo qp ≤ rp ∧ rp ≤ res_hi qp ∧ ap = brM (partnerRegOf q) qp) →
        ur_lo q ≤ bd * rv / av - bo * rp / ap ∧ bd * rv / av - bo * rp / ap ≤ ur_hi q) ∧
    (∀ q < 708, ¬hasPartnerCond tL tR q → c2_lo q = 0 ∧ c2_hi q = 0) ∧
    (∀ q < 708, hasPartnerCond tL tR q → ¬strictPartnerIn tL tR q → c2_lo q ≤ 0 ∧ 0 ≤ c2_hi q) ∧
    (∀ q < 708, hasPartnerCond tL tR q →
      ∀ r : Fin 4, regMask tL tR q r = true → r ≠ 0 →
      ∀ qp, isPartnerQ tL tR q qp →
      ∀ bo rv, bt_o_lo q ≤ bo → bo ≤ bt_o_hi q → res_lo qp ≤ rv → rv ≤ res_hi qp →
        c2_lo q ≤ -(brM r q * bo * rv / brM (partnerRegOf q) qp) ∧
        -(brM r q * bo * rv / brM (partnerRegOf q) qp) ≤ c2_hi q) ∧
    (∀ q < 708, |c2_lo q| ≤ 10 ^ 6 ∧ |c2_hi q| ≤ 10 ^ 6) := by
  intro urC2P brM a_lo a_hi bt_d_lo bt_d_hi bt_o_lo bt_o_hi res_lo res_hi ur_lo ur_hi c2_lo c2_hi
  unfold checkC2Bounds at hok
  rw [allRange_iff] at hok
  have hc42 : 2 * OFF_UR < 2 ^ 42 := by unfold OFF_UR; norm_num
  have hunpack : ∀ q < 708,
      let w := packUrC2Val tL tR brMRowT aLoP aHiP pInfoP btP resP q
      urLoGet urC2P q = Nat.land w MASK42 ∧
      urHiGet urC2P q = Nat.land (w >>> 42) MASK42 ∧
      c2LoGet urC2P q = Nat.land (w >>> 84) MASK42 ∧
      c2HiGet urC2P q = Nat.land (w >>> 126) MASK42 ∧
      Nat.beq (Nat.land (w >>> 168) 1) 1 = true := by
    intro q hq
    have hlane : lane 170 urC2P q = packUrC2Val tL tR brMRowT aLoP aHiP pInfoP btP resP q := by
      dsimp only [urC2P, mkUrC2P]
      rw [lane_packStrictDC 170 708 _ 10 (by norm_num) (fun k _ => packUrC2Val_lt _ _ _ _ _ _ _ _ k) q, ite_eq_left hq]
    have hget : ∀ (off M : ℕ), off + 42 ≤ 170 → M ≤ 2 ^ 42 - 1 →
        Nat.land (urC2P >>> (170 * q + off)) M = Nat.land ((lane 170 urC2P q) >>> off) M := by
      intro off M hoff hM
      apply Nat.eq_of_testBit_eq; intro b
      simp only [testBit_land, Nat.testBit_shiftRight, lane_testBit]
      by_cases hb : b < 42
      · simp only [decide_eq_true (show off + b < 170 by omega), Bool.true_and]
        rw [show 170 * q + off + b = 170 * q + (off + b) by omega]
      · have hM0 : M.testBit b = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hM
          (lt_of_lt_of_le (by omega : 2 ^ 42 - 1 < 2 ^ 42) (Nat.pow_le_pow_right (by omega) (by omega))))
        simp [hM0]
    have h1 := hget 0 MASK42 (by omega) (by unfold MASK42; simp only [Nat.shiftLeft_eq]; norm_num)
    have h2 := hget 42 MASK42 (by omega) (by unfold MASK42; simp only [Nat.shiftLeft_eq]; norm_num)
    have h3 := hget 84 MASK42 (by omega) (by unfold MASK42; simp only [Nat.shiftLeft_eq]; norm_num)
    have h4 := hget 126 MASK42 (by omega) (by unfold MASK42; simp only [Nat.shiftLeft_eq]; norm_num)
    have h5 : Nat.land (urC2P >>> (170 * q + 168)) 1 = Nat.land ((lane 170 urC2P q) >>> 168) 1 := by
      apply Nat.eq_of_testBit_eq; intro b
      simp only [testBit_land, Nat.testBit_shiftRight, lane_testBit]
      cases b with
      | zero => simp [show 168 + 0 < 170 by omega]
      | succ b' => simp [Nat.testBit_lt_two_pow (show (1 : ℕ) < 2 ^ (b' + 1) from Nat.one_lt_two_pow (by omega))]
    have hokq := hok q hq
    unfold urC2OkGet at hokq
    unfold urLoGet urHiGet c2LoGet c2HiGet
    rw [add_zero] at h1
    rw [h1, h2, h3, h4, hlane]
    rw [h5, hlane] at hokq
    exact ⟨rfl, rfl, rfl, rfl, hokq⟩
  -- Helper for extracting `t1` (`boxDivPosSh`) and `t2`/`c2` (`boxDivNegSh`) cleanly.
  have ht1_sound : ∀ q < 708,
      let t1 := boxDivPosSh (btBdlGet btP q) (btBdhGet btP q) (resLoGet resP q) (resHiGet resP q)
        (getPacked20 aLoP q * 100) (getPacked20 aHiP q * 100)
      t1.2.2 = true →
      ∀ bd rv av, bt_d_lo q ≤ bd → bd ≤ bt_d_hi q →
        res_lo q ≤ rv → rv ≤ res_hi q → a_lo q ≤ av → av ≤ a_hi q →
        ((t1.1 : ℝ) - (OFF_UR : ℝ)) / 1000000 ≤ bd * rv / av ∧
        bd * rv / av ≤ ((t1.2.1 : ℝ) - (OFF_UR : ℝ)) / 1000000 := by
    intro q hq t1 hok1 bd rv av hbd1 hbd2 hrv1 hrv2 hav1 hav2
    have hbox := boxDivPosSh_sound
      (a0 := btBdlGet btP q) (a1 := btBdhGet btP q)
      (b0_sh := resLoGet resP q) (b1_sh := resHiGet resP q)
      (d0 := getPacked20 aLoP q * 100) (d1 := getPacked20 aHiP q * 100)
      (a := bd * 1000000) (b := rv * 1000000) (d := av * 1000000)
      (by have := ha_lo q hq; omega)
      (by dsimp only [bt_d_lo] at hbd1; linarith)
      (by dsimp only [bt_d_hi] at hbd2; linarith)
      (by dsimp only [res_lo] at hrv1; linarith)
      (by dsimp only [res_hi] at hrv2; linarith)
      (by dsimp only [a_lo] at hav1; push_cast; linarith)
      (by dsimp only [a_hi] at hav2; push_cast; linarith)
      hok1
    have heq : (bd * 1000000) * (rv * 1000000) / (av * 1000000) / 1000000 = bd * rv / av := by
      have hav_pos : 0 < av := lt_of_lt_of_le (by dsimp only [a_lo]; have := ha_lo q hq; positivity) hav1
      field_simp [hav_pos.ne']
    have h1 := div_le_div_of_nonneg_right hbox.1 (by norm_num : (0 : ℝ) ≤ 1000000)
    have h2 := div_le_div_of_nonneg_right hbox.2 (by norm_num : (0 : ℝ) ≤ 1000000)
    rw [heq] at h1 h2; exact ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `hur_no_partner`
    intro q hq hno bd rv av hbd1 hbd2 hrv1 hrv2 hav1 hav2
    rcases hunpack q hq with ⟨h1, h2, h3, h4, h5⟩
    have hhp : pInfoHasP (getPacked40 pInfoP q) = false := by
      cases h : pInfoHasP (getPacked40 pInfoP q); rfl; exact absurd ((hPI.hhasP q hq).mp h) hno
    set t1 := boxDivPosSh (btBdlGet btP q) (btBdhGet btP q) (resLoGet resP q) (resHiGet resP q)
      (getPacked20 aLoP q * 100) (getPacked20 aHiP q * 100)
    unfold packUrC2Val at h1 h2 h5; dsimp only at h1 h2 h5
    rw [hhp] at h1 h2 h5; dsimp only at h1 h2 h5
    rw [(unpack_urc2_extract _ _ _ _ _).1] at h1
    rw [(unpack_urc2_extract _ _ _ _ _).2.1] at h2
    rw [(unpack_urc2_extract _ _ _ _ _).2.2.2.2] at h5
    have hokF_all : t1.2.2 = true ∧ t1.1 ≤ 2 * OFF_UR ∧ t1.2.1 ≤ 2 * OFF_UR := by
      split at h5
      · rename_i hokF
        simp only [Bool.and_eq_true, Nat.ble_eq] at hokF
        exact ⟨hokF.1.1.1.1, hokF.1.1.1.2, hokF.1.1.2⟩
      · simp at h5
    rcases hokF_all with ⟨hok1, hcap1, hcap2⟩
    rw [minN_eq, min_eq_left hcap1] at h1
    rw [minN_eq, min_eq_left hcap2] at h2
    dsimp only [ur_lo, ur_hi]; rw [h1, h2]
    exact ht1_sound q hq hok1 bd rv av hbd1 hbd2 hrv1 hrv2 hav1 hav2
  · -- `hur_with_partner`
    intro q hq hhas bd bo rv av hbd1 hbd2 hbo1 hbo2 hrv1 hrv2 hav1 hav2 rp ap hrpap
    rcases hunpack q hq with ⟨h1, h2, h3, h4, h5⟩
    have hhp : pInfoHasP (getPacked40 pInfoP q) = true := (hPI.hhasP q hq).mpr hhas
    set t1 := boxDivPosSh (btBdlGet btP q) (btBdhGet btP q) (resLoGet resP q) (resHiGet resP q)
      (getPacked20 aLoP q * 100) (getPacked20 aHiP q * 100)
    set qpm := pInfoQpm (getPacked40 pInfoP q)
    set qpx := pInfoQpx (getPacked40 pInfoP q)
    set rk := partnerRegN q
    set rkRow := BTree.get 2 brMRowT rk
    set step1_ur : (ℕ × ℕ × ℕ × ℕ) → ℕ → (ℕ × ℕ × ℕ × ℕ) := fun (rlo, rhi, alo, ahi) qp =>
      match isPartnerN tL tR q qp with
      | true => (minN rlo (resLoGet resP qp), maxN rhi (resHiGet resP qp),
          minN alo (getPacked20 rkRow qp), maxN ahi (getPacked20 rkRow qp))
      | false => (rlo, rhi, alo, ahi)
    set fold1 := foldIcc qpm qpx (2 * OFF_RES + 1, 0, 350001, 0) step1_ur
    set t20 := boxDivNegSh (btBolGet btP q) (btBohGet btP q) fold1.1 fold1.2.1 (fold1.2.2.1 * 100) (fold1.2.2.2 * 100)
    set t2l := minN OFF_UR t20.1
    set t2h := maxN OFF_UR t20.2.1
    set url := t1.1 + t2l - OFF_UR
    set urh := t1.2.1 + t2h - OFF_UR
    unfold packUrC2Val at h1 h2 h5; dsimp only at h1 h2 h5
    rw [hhp] at h1 h2 h5; dsimp only at h1 h2 h5
    have hf1_bridge : ∀ (g1 g2 : (ℕ × ℕ × ℕ × ℕ) → ℕ → (ℕ × ℕ × ℕ × ℕ)),
        (∀ x qp, g1 x qp = g2 x qp) →
        foldIcc qpm qpx (2 * OFF_RES + 1, 0, 350001, 0) g1 = foldIcc qpm qpx (2 * OFF_RES + 1, 0, 350001, 0) g2 :=
      fun _ _ h => congrArg _ (funext fun x => funext fun qp => h x qp)
    rw [hf1_bridge _ step1_ur (fun ⟨a, b, c, d⟩ qp => by
      dsimp only [step1_ur]; cases isPartnerN tL tR q qp <;> rfl)] at h1 h2 h5
    rw [(unpack_urc2_extract _ _ _ _ _).1] at h1
    rw [(unpack_urc2_extract _ _ _ _ _).2.1] at h2
    rw [(unpack_urc2_extract _ _ _ _ _).2.2.2.2] at h5
    have hwp_res : urLoGet urC2P q = url ∧ urHiGet urC2P q = urh ∧
        t1.2.2 = true ∧ t20.2.2 = true ∧ OFF_UR ≤ t1.1 + t2l ∧ t1.2.1 + t2h ≤ 3 * OFF_UR := by
      split at h5
      · rename_i hokF
        simp only [Bool.and_eq_true, Nat.ble_eq] at hokF
        rcases hokF with ⟨⟨⟨⟨⟨⟨⟨hok1, hok2⟩, ⟨hsum1, hsum2⟩⟩, _⟩, hcap1⟩, hcap2⟩, _⟩, _⟩
        rw [minN_eq, min_eq_left hcap1] at h1
        rw [minN_eq, min_eq_left hcap2] at h2
        exact ⟨h1, h2, hok1, hok2, hsum1, hsum2⟩
      · simp at h5
    rcases hwp_res with ⟨h1, h2, hok1, hok2, hsum1, hsum2⟩
    have ht1_b := ht1_sound q hq hok1 bd rv av hbd1 hbd2 hrv1 hrv2 hav1 hav2
    have ht2_b : ((t2l : ℝ) - (OFF_UR : ℝ)) / 1000000 ≤ -(bo * rp / ap) ∧
        -(bo * rp / ap) ≤ ((t2h : ℝ) - (OFF_UR : ℝ)) / 1000000 := by
      rcases hrpap with ⟨rfl, rfl⟩ | ⟨qp, hqp, hrp1, hrp2, rfl⟩
      · simp only [mul_zero, zero_div, neg_zero]
        dsimp only [t2l, t2h]; rw [minN_eq, maxN_eq]
        have h1' : ((min OFF_UR t20.1 : ℕ) : ℝ) ≤ (OFF_UR : ℝ) := Nat.cast_le.mpr (min_le_left OFF_UR t20.1)
        have h2' : (OFF_UR : ℝ) ≤ ((max OFF_UR t20.2.1 : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left OFF_UR t20.2.1)
        exact ⟨by linarith, by linarith⟩
      · have hqpm := hPI.hqpm_le q hq qp hqp
        have hP_qp : isPartnerN tL tR q qp = true := (isPartnerN_iff tL tR q qp).mpr hqp
        have hind := (foldIcc_ind
          (P := fun i st =>
            (qp < i → st.1 ≤ resLoGet resP qp ∧ resHiGet resP qp ≤ st.2.1 ∧
              st.2.2.1 ≤ getPacked20 rkRow qp ∧ getPacked20 rkRow qp ≤ st.2.2.2) ∧
            (∀ x, qpm ≤ x → x < i → isPartnerN tL tR q x = true → 1000 ≤ st.2.2.1) ∧
            (1000 ≤ st.2.2.1))
          qpm qpx (2 * OFF_RES + 1, 0, 350001, 0) step1_ur
          ⟨fun h => by omega, fun _ _ _ _ => by omega, by dsimp only; omega⟩
          (fun i st _ _ ⟨ih1, _, ih3⟩ => by
            dsimp only [step1_ur]
            cases hpi : isPartnerN tL tR q i with
            | false =>
              have hne : qp ≠ i := fun heq => by subst heq; rw [hP_qp] at hpi; exact Bool.noConfusion hpi
              exact ⟨fun hlt => ih1 (by omega), fun _ _ _ _ => ih3, ih3⟩
            | true =>
              have hi_lt : i < 708 := ((isPartnerN_iff tL tR q i).mp hpi).2.2.1
              have hbi := (hbrM rk (by dsimp only [rk]; rw [partnerRegN_eq]; exact (partnerRegOf q).isLt) i hi_lt).1
              simp only [minN_eq, maxN_eq]
              have hge1000 : 1000 ≤ min st.2.2.1 (getPacked20 rkRow i) := le_min ih3 hbi
              refine ⟨fun hlt => ?_, fun _ _ _ _ => hge1000, hge1000⟩
              by_cases heq : qp = i
              · subst heq; exact ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩
              · rcases ih1 (by omega) with ⟨a, b, c, d⟩
                exact ⟨le_trans (min_le_left _ _) a, le_trans b (le_max_left _ _),
                  le_trans (min_le_left _ _) c, le_trans d (le_max_left _ _)⟩)).2 (by omega)
        rcases hind.1 (by omega) with ⟨hrl, hrh, hal, hah⟩
        have hbr_eq : getPacked20 rkRow qp = brMGet brMRowT (partnerRegOf q).1 qp := by
          dsimp only [rkRow, brMGet, rk]; rw [partnerRegN_eq q]
        rw [hbr_eq] at hal hah
        have hd0 : 0 < fold1.2.2.1 * 100 := by have := hind.2.2; dsimp only [fold1]; omega
        have hbox := boxDivNegSh_sound (a0 := btBolGet btP q) (a1 := btBohGet btP q)
          (b0_sh := fold1.1) (b1_sh := fold1.2.1)
          (d0 := fold1.2.2.1 * 100) (d1 := fold1.2.2.2 * 100)
          (a := bo * 1000000) (b := rp * 1000000) (d := brM (partnerRegOf q) qp * 1000000)
          hd0
          (by dsimp only [bt_o_lo] at hbo1; linarith)
          (by dsimp only [bt_o_hi] at hbo2; linarith)
          (by dsimp only [res_lo] at hrp1; have : (fold1.1 : ℝ) ≤ (resLoGet resP qp : ℝ) := (by exact_mod_cast hrl); linarith)
          (by dsimp only [res_hi] at hrp2; have : (resHiGet resP qp : ℝ) ≤ (fold1.2.1 : ℝ) := (by exact_mod_cast hrh); linarith)
          (by dsimp only [brM]; have : (fold1.2.2.1 : ℝ) ≤ (brMGet brMRowT (partnerRegOf q).1 qp : ℝ) := (by exact_mod_cast hal); push_cast; linarith)
          (by dsimp only [brM]; have : (brMGet brMRowT (partnerRegOf q).1 qp : ℝ) ≤ (fold1.2.2.2 : ℝ) := (by exact_mod_cast hah); push_cast; linarith)
          hok2
        have hap_pos : 0 < brM (partnerRegOf q) qp :=
          div_pos (Nat.cast_pos.mpr (by have := (hbrM (partnerRegOf q).1 (partnerRegOf q).isLt qp hqp.2.2.1).1; omega)) (by norm_num)
        have heq : -((bo * 1000000) * (rp * 1000000) / (brM (partnerRegOf q) qp * 1000000)) / 1000000 =
            -(bo * rp / brM (partnerRegOf q) qp) := by field_simp [hap_pos.ne']
        have h1' := div_le_div_of_nonneg_right hbox.1 (by norm_num : (0 : ℝ) ≤ 1000000)
        have h2' := div_le_div_of_nonneg_right hbox.2 (by norm_num : (0 : ℝ) ≤ 1000000)
        rw [heq] at h1' h2'
        have hmin : (t2l : ℝ) ≤ (t20.1 : ℝ) := by dsimp only [t2l]; rw [minN_eq]; exact_mod_cast min_le_right OFF_UR t20.1
        have hmax : (t20.2.1 : ℝ) ≤ (t2h : ℝ) := by dsimp only [t2h]; rw [maxN_eq]; exact_mod_cast le_max_right OFF_UR t20.2.1
        exact ⟨by linarith, by linarith⟩
    have hurl_cast : ((url : ℕ) : ℝ) = (t1.1 : ℝ) + (t2l : ℝ) - (OFF_UR : ℝ) := by
      dsimp only [url]; rw [Nat.cast_sub hsum1, Nat.cast_add]
    have hurh_ge : (t1.2.1 : ℝ) + (t2h : ℝ) - (OFF_UR : ℝ) ≤ ((urh : ℕ) : ℝ) := by
      dsimp only [urh]
      by_cases hle : OFF_UR ≤ t1.2.1 + t2h
      · rw [Nat.cast_sub hle, Nat.cast_add]
      · have : (t1.2.1 : ℝ) + (t2h : ℝ) < (OFF_UR : ℝ) := by exact_mod_cast (by omega : t1.2.1 + t2h < OFF_UR)
        have : (0 : ℝ) ≤ ((t1.2.1 + t2h - OFF_UR : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
    dsimp only [ur_lo, ur_hi]; rw [h1, h2, hurl_cast]
    exact ⟨by linarith, by linarith⟩
  · -- `hc2_no_partner`
    intro q hq hno
    rcases hunpack q hq with ⟨h1, h2, h3, h4, h5⟩
    have hhp : pInfoHasP (getPacked40 pInfoP q) = false := by
      cases h : pInfoHasP (getPacked40 pInfoP q); rfl; exact absurd ((hPI.hhasP q hq).mp h) hno
    unfold packUrC2Val at h3 h4; dsimp only at h3 h4; rw [hhp] at h3 h4; dsimp only at h3 h4
    rw [(unpack_urc2_extract _ _ _ _ _).2.2.1] at h3
    rw [(unpack_urc2_extract _ _ _ _ _).2.2.2.1] at h4
    have hminO : minN OFF_UR (2 * OFF_UR) = OFF_UR := by rw [minN_eq, min_eq_left (by omega)]
    rw [hminO] at h3 h4
    dsimp only [c2_lo, c2_hi]; rw [h3, h4]; simp
  · -- `hc2_zero_if_not_strict`
    intro q hq hhas hns
    rcases hunpack q hq with ⟨h1, h2, h3, h4, h5⟩
    have hhp : pInfoHasP (getPacked40 pInfoP q) = true := (hPI.hhasP q hq).mpr hhas
    have hsp : pInfoStrictP (getPacked40 pInfoP q) = false := by
      cases h : pInfoStrictP (getPacked40 pInfoP q); rfl; exact absurd ((hPI.hstrictP q hq).mp h) hns
    unfold packUrC2Val at h3 h4 h5; dsimp only at h3 h4 h5
    rw [hhp] at h3 h4 h5; dsimp only at h3 h4 h5
    rw [hsp] at h3 h4 h5; dsimp only at h3 h4 h5
    rw [(unpack_urc2_extract _ _ _ _ _).2.2.1] at h3
    rw [(unpack_urc2_extract _ _ _ _ _).2.2.2.1] at h4
    rw [(unpack_urc2_extract _ _ _ _ _).2.2.2.2] at h5
    split at h5
    · rename_i hokF
      simp only [Bool.and_eq_true, Nat.ble_eq] at hokF
      have hcap4 := hokF.2
      rw [minN_eq, min_eq_left hcap4] at h4
      have hlo : c2LoGet urC2P q ≤ OFF_UR := by
        rw [h3, minN_eq]; exact le_trans (min_le_left _ _) (by rw [minN_eq]; exact min_le_left _ _)
      have hhi : OFF_UR ≤ c2HiGet urC2P q := by rw [h4, maxN_eq]; exact le_max_left _ _
      dsimp only [c2_lo, c2_hi]
      have hloR : (c2LoGet urC2P q : ℝ) ≤ (OFF_UR : ℝ) := by exact_mod_cast hlo
      have hhiR : (OFF_UR : ℝ) ≤ (c2HiGet urC2P q : ℝ) := by exact_mod_cast hhi
      exact ⟨by linarith, by linarith⟩
    · simp at h5
  · -- `hc2_with_partner`
    intro q hq hhas r hreg hr0 qp hqp bo rv hbo1 hbo2 hrv1 hrv2
    rcases hunpack q hq with ⟨_, _, h3, h4, h5⟩
    have hhp : pInfoHasP (getPacked40 pInfoP q) = true := (hPI.hhasP q hq).mpr hhas
    unfold packUrC2Val at h3 h4 h5; dsimp only at h3 h4 h5
    rw [hhp] at h3 h4 h5; dsimp only at h3 h4 h5
    set sp := pInfoStrictP (getPacked40 pInfoP q)
    set qpm := pInfoQpm (getPacked40 pInfoP q)
    set qpx := pInfoQpx (getPacked40 pInfoP q)
    set rk := partnerRegN q
    set rkRow := BTree.get 2 brMRowT rk
    set step1_c2 : (ℕ × ℕ × ℕ × ℕ) → ℕ → (ℕ × ℕ × ℕ × ℕ) := fun (rlo, rhi, alo, ahi) qp' =>
      match isPartnerN tL tR q qp' with
      | true => (minN rlo (resLoGet resP qp'), maxN rhi (resHiGet resP qp'),
          minN alo (getPacked20 rkRow qp'), maxN ahi (getPacked20 rkRow qp'))
      | false => (rlo, rhi, alo, ahi)
    set step2_c2 : (Bool × ℕ × ℕ) → ℕ → (Bool × ℕ × ℕ) := fun (fnd, lo, hi) r' =>
      match regMaskN tL tR q r' with
      | true =>
        let av := brMGet brMRowT r' q
        match fnd with | true => (true, minN lo av, maxN hi av) | false => (true, av, av)
      | false => (fnd, lo, hi)
    have hf1_bridge : ∀ (g1 g2 : (ℕ × ℕ × ℕ × ℕ) → ℕ → (ℕ × ℕ × ℕ × ℕ)),
        (∀ x qp', g1 x qp' = g2 x qp') →
        foldIcc qpm qpx (2 * OFF_RES + 1, 0, 350001, 0) g1 = foldIcc qpm qpx (2 * OFF_RES + 1, 0, 350001, 0) g2 :=
      fun _ _ h => congrArg _ (funext fun x => funext fun qp' => h x qp')
    have hf2_bridge : ∀ (g1 g2 : (Bool × ℕ × ℕ) → ℕ → (Bool × ℕ × ℕ)),
        (∀ x r', g1 x r' = g2 x r') →
        foldIcc 1 3 (false, 350001, 0) g1 = foldIcc 1 3 (false, 350001, 0) g2 :=
      fun _ _ h => congrArg _ (funext fun x => funext fun r' => h x r')
    rw [hf1_bridge _ step1_c2 (fun ⟨a, b, c, d⟩ qp' => by
      dsimp only [step1_c2]; cases isPartnerN tL tR q qp' <;> rfl)] at h3 h4 h5
    rw [hf2_bridge _ step2_c2 (fun ⟨fnd, lo, hi⟩ r' => by
      dsimp only [step2_c2]
      cases regMaskN tL tR q r'
      · rfl
      · cases fnd <;> rfl)] at h3 h4 h5
    rw [(unpack_urc2_extract _ _ _ _ _).2.2.1] at h3
    rw [(unpack_urc2_extract _ _ _ _ _).2.2.2.1] at h4
    rw [(unpack_urc2_extract _ _ _ _ _).2.2.2.2] at h5
    rcases hf1 : foldIcc qpm qpx (2 * OFF_RES + 1, 0, 350001, 0) step1_c2 with ⟨f1_rl, f1_rh, f1_al, f1_ah⟩
    rcases hf2 : foldIcc 1 3 (false, 350001, 0) step2_c2 with ⟨f2_f, f2_l, f2_h⟩
    have hfold2_inv : f2_f = true ∧ f2_l ≤ brMGet brMRowT r.1 q ∧ brMGet brMRowT r.1 q ≤ f2_h := by
      have hr1 : 1 ≤ r.1 := by cases r with | mk rv hrv => by_contra h; exact hr0 (Fin.ext (by omega))
      have hrm : regMaskN tL tR q r.1 = true := by rw [regMaskN_eq]; exact hreg
      have hind2 := (foldIcc_ind
        (P := fun i st => r.1 < i → st.1 = true ∧ st.2.1 ≤ brMGet brMRowT r.1 q ∧ brMGet brMRowT r.1 q ≤ st.2.2)
        1 3 (false, 350001, 0) step2_c2 (fun h => by omega)
        (fun i st _ _ ih hlt => by
          dsimp only [step2_c2]
          cases hri : regMaskN tL tR q i with
          | false =>
            have hne : r.1 ≠ i := fun heq => by rw [← heq, regMaskN_eq, hreg] at hri; exact Bool.noConfusion hri
            exact ih (by omega)
          | true =>
            by_cases heq : r.1 = i
            · subst heq; cases st.1 <;> simp [minN_eq, maxN_eq]
            · rcases ih (by omega) with ⟨hf, hlo, hhi⟩
              rw [hf]; dsimp only; rw [minN_eq, maxN_eq]
              exact ⟨rfl, le_trans (min_le_left _ _) hlo, le_trans hhi (le_max_left _ _)⟩)).2 (by omega)
      rw [hf2] at hind2
      exact hind2 (by omega)
    rw [hf1, hf2] at h3 h4 h5
    dsimp only at h3 h4 h5
    rw [hfold2_inv.1] at h3 h4 h5
    dsimp only at h3 h4 h5
    rcases hc20 : boxDivNegSh (f2_l * btBolGet btP q) (f2_h * btBohGet btP q) f1_rl f1_rh
      (f1_al * 1000000) (f1_ah * 1000000) with ⟨c2l0, c2h0, ok3⟩
    rw [hc20] at h3 h4 h5
    dsimp only at h3 h4 h5
    have hc2_spec : c2LoGet urC2P q ≤ c2l0 ∧ c2h0 ≤ c2HiGet urC2P q ∧ ok3 = true := by
      rcases Bool.eq_false_or_eq_true sp with hsp | hsp <;>
        rw [hsp] at h3 h4 h5 <;> dsimp only at h3 h4 h5
      · split at h5
        · rename_i hokF
          simp only [Bool.and_eq_true, Nat.ble_eq, minN_eq, maxN_eq] at hokF h3 h4
          rw [min_eq_left hokF.1.2] at h3
          rw [min_eq_left hokF.2] at h4
          rw [h3, h4]
          exact ⟨le_rfl, le_rfl, hokF.1.1.1.1.2⟩
        · simp at h5
      · split at h5
        · rename_i hokF
          simp only [Bool.and_eq_true, Nat.ble_eq, minN_eq, maxN_eq] at hokF h3 h4
          rw [min_eq_left hokF.1.2] at h3
          rw [min_eq_left hokF.2] at h4
          rw [h3, h4]
          exact ⟨min_le_right _ _, le_max_right _ _, hokF.1.1.1.1.2⟩
        · simp at h5
    -- Fold invariant for `fold1` (at `qp`).
    have hqpm := hPI.hqpm_le q hq qp hqp
    have hP_qp : isPartnerN tL tR q qp = true := (isPartnerN_iff tL tR q qp).mpr hqp
    have hind1 := (foldIcc_ind
      (P := fun i st =>
        (qp < i → st.1 ≤ resLoGet resP qp ∧ resHiGet resP qp ≤ st.2.1 ∧
          st.2.2.1 ≤ getPacked20 rkRow qp ∧ getPacked20 rkRow qp ≤ st.2.2.2) ∧
        (1000 ≤ st.2.2.1))
      qpm qpx (2 * OFF_RES + 1, 0, 350001, 0) step1_c2
      ⟨fun h => by omega, by dsimp only; omega⟩
      (fun i st _ _ ⟨ih1, ih2⟩ => by
        dsimp only [step1_c2]
        cases hpi : isPartnerN tL tR q i with
        | false =>
          have hne : qp ≠ i := fun heq => by subst heq; rw [hP_qp] at hpi; exact Bool.noConfusion hpi
          exact ⟨fun hlt => ih1 (by omega), ih2⟩
        | true =>
          have hi_lt : i < 708 := ((isPartnerN_iff tL tR q i).mp hpi).2.2.1
          have hbi := (hbrM rk (by dsimp only [rk]; rw [partnerRegN_eq]; exact (partnerRegOf q).isLt) i hi_lt).1
          simp only [minN_eq, maxN_eq]
          refine ⟨fun hlt => ?_, le_min ih2 hbi⟩
          by_cases heq : qp = i
          · subst heq; exact ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩
          · rcases ih1 (by omega) with ⟨a, b, c, d⟩
            exact ⟨le_trans (min_le_left _ _) a, le_trans b (le_max_left _ _),
              le_trans (min_le_left _ _) c, le_trans d (le_max_left _ _)⟩)).2 (by omega)
    rw [hf1] at hind1; dsimp only at hind1
    rcases hind1.1 (by omega) with ⟨hrl, hrh, hal, hah⟩
    have hbr_eq : getPacked20 rkRow qp = brMGet brMRowT (partnerRegOf q).1 qp := by
      dsimp only [rkRow, brMGet, rk]; rw [partnerRegN_eq q]
    rw [hbr_eq] at hal hah
    have hak_l : (f2_l : ℝ) ≤ (brMGet brMRowT r.1 q : ℝ) := by exact_mod_cast hfold2_inv.2.1
    have hak_h : (brMGet brMRowT r.1 q : ℝ) ≤ (f2_h : ℝ) := by exact_mod_cast hfold2_inv.2.2
    have hbo_nn : 0 ≤ bo := le_trans (by dsimp only [bt_o_lo]; exact div_nonneg (Nat.cast_nonneg _) (by norm_num)) hbo1
    have hbox := boxDivNegSh_sound
      (a0 := f2_l * btBolGet btP q) (a1 := f2_h * btBohGet btP q)
      (b0_sh := f1_rl) (b1_sh := f1_rh)
      (d0 := f1_al * 1000000) (d1 := f1_ah * 1000000)
      (a := brM r q * 10000 * (bo * 1000000)) (b := rv * 1000000)
      (d := brM (partnerRegOf q) qp * 10000 * 1000000)
      (by have := hind1.2; omega)
      (by
        dsimp only [brM, bt_o_lo] at hbo1 ⊢
        push_cast
        have h1' : (btBolGet btP q : ℝ) ≤ bo * 1000000 := by linarith
        have h2' : (f2_l : ℝ) ≤ (brMGet brMRowT r.1 q : ℝ) / 10000 * 10000 := by linarith
        exact mul_le_mul h2' h1' (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) (brMGet brMRowT r.1 q)]))
      (by
        dsimp only [brM, bt_o_hi] at hbo2 ⊢
        push_cast
        have h1' : bo * 1000000 ≤ (btBohGet btP q : ℝ) := by linarith
        have h2' : (brMGet brMRowT r.1 q : ℝ) / 10000 * 10000 ≤ (f2_h : ℝ) := by linarith
        exact mul_le_mul h2' h1' (mul_nonneg hbo_nn (by norm_num)) (Nat.cast_nonneg _))
      (by dsimp only [res_lo] at hrv1; have : (f1_rl : ℝ) ≤ (resLoGet resP qp : ℝ) := (by exact_mod_cast hrl); linarith)
      (by dsimp only [res_hi] at hrv2; have : (resHiGet resP qp : ℝ) ≤ (f1_rh : ℝ) := (by exact_mod_cast hrh); linarith)
      (by dsimp only [brM]; have : (f1_al : ℝ) ≤ (brMGet brMRowT (partnerRegOf q).1 qp : ℝ) := (by exact_mod_cast hal); push_cast; linarith)
      (by dsimp only [brM]; have : (brMGet brMRowT (partnerRegOf q).1 qp : ℝ) ≤ (f1_ah : ℝ) := (by exact_mod_cast hah); push_cast; linarith)
      (by rw [hc20]; exact hc2_spec.2.2)
    rw [hc20] at hbox; dsimp only at hbox
    have hap_pos : 0 < brM (partnerRegOf q) qp := by
      dsimp only [brM]
      have h := (hbrM (partnerRegOf q).1 (partnerRegOf q).isLt qp hqp.2.2.1).1
      have hR : (1000 : ℝ) ≤ (brMGet brMRowT (partnerRegOf q).1 qp : ℝ) := (by exact_mod_cast h)
      linarith
    have heq : -((brM r q * 10000 * (bo * 1000000)) * (rv * 1000000) /
        (brM (partnerRegOf q) qp * 10000 * 1000000)) / 1000000 =
        -(brM r q * bo * rv / brM (partnerRegOf q) qp) := by field_simp [hap_pos.ne']
    have h1' := div_le_div_of_nonneg_right hbox.1 (by norm_num : (0 : ℝ) ≤ 1000000)
    have h2' := div_le_div_of_nonneg_right hbox.2 (by norm_num : (0 : ℝ) ≤ 1000000)
    rw [heq] at h1' h2'
    have hlo_le : (c2LoGet urC2P q : ℝ) ≤ (c2l0 : ℝ) := by exact_mod_cast hc2_spec.1
    have hhi_ge : (c2h0 : ℝ) ≤ (c2HiGet urC2P q : ℝ) := by exact_mod_cast hc2_spec.2.1
    dsimp only [c2_lo, c2_hi]
    exact ⟨by linarith, by linarith⟩
  · -- `hc2_abs_le`
    intro q hq
    rcases hunpack q hq with ⟨h1, h2, h3, h4, h5⟩
    have hle_cap : c2LoGet urC2P q ≤ 2 * OFF_UR ∧ c2HiGet urC2P q ≤ 2 * OFF_UR := by
      rw [h3, h4]
      unfold packUrC2Val
      cases pInfoHasP (getPacked40 pInfoP q)
      · dsimp only
        rw [(unpack_urc2_extract _ _ _ _ _).2.2.1, (unpack_urc2_extract _ _ _ _ _).2.2.2.1]
        simp only [minN_eq]; exact ⟨min_le_right _ _, min_le_right _ _⟩
      · dsimp only
        rw [(unpack_urc2_extract _ _ _ _ _).2.2.1, (unpack_urc2_extract _ _ _ _ _).2.2.2.1]
        simp only [minN_eq]; exact ⟨min_le_right _ _, min_le_right _ _⟩
    have habs : ∀ x : ℕ, x ≤ 2 * OFF_UR → |((x : ℝ) - (OFF_UR : ℝ)) / 1000000| ≤ 10 ^ 6 := fun x hx => by
      have hxR : (x : ℝ) ≤ 2 * (OFF_UR : ℝ) := by exact_mod_cast hx
      have h0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
      have hoff : (OFF_UR : ℝ) = 1000000000000 := by unfold OFF_UR; norm_num
      rw [hoff] at hxR ⊢
      rw [abs_le]; constructor <;> linarith
    exact ⟨habs _ hle_cap.1, habs _ hle_cap.2⟩

private lemma packUra_lt_aux (a b c : ℕ) (hc : c ≤ 1) :
    minN a (2 * OFF_UR) + (minN b (2 * OFF_UR) <<< 42) + (c <<< 84) < 2 ^ 86 := by
  have hcap : 2 * OFF_UR < 2 ^ 42 := by unfold OFF_UR; norm_num
  exact pack_step_lt (s := 84) (t := 2)
    (pack_step_lt (s := 42) (t := 42) (pack_min_lt hcap) (pack_min_lt hcap)) (by omega)

private def uraStep (btP resP urC2P i : ℕ) : (ℕ × ℕ × ℕ × ℕ) → ℕ → (ℕ × ℕ × ℕ × ℕ) :=
  fun (lp, ln, hp, hn) sk =>
    let q := 6 * i + sk
    let bdl := btBdlGet btP q
    let bdh := btBdhGet btP q
    let rl := resLoGet resP q
    let rh := resHiGet resP q
    let ral := resAvgLoGet resP q
    let rah := resAvgHiGet resP q
    let c2l := c2LoGet urC2P q
    let c2h := c2HiGet urC2P q
    let bdm2 := bdl + bdh
    let bdr2 := bdh - bdl
    let rabs := maxN (absDiffN rl OFF_RES) (absDiffN rh OFF_RES)
    (lp + bdm2 * ral + 2000000 * c2l,
     ln + bdm2 * OFF_RES + bdr2 * rabs + 2000000 * OFF_UR,
     hp + bdm2 * rah + bdr2 * rabs + 2000000 * c2h,
     hn + bdm2 * OFF_RES + 2000000 * OFF_UR)

private def uraAcc (btP resP urC2P i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  foldRange 6 (0, 0, 0, 0) (uraStep btP resP urC2P i)

private lemma uraAcc_eq (btP resP urC2P i : ℕ) :
    uraAcc btP resP urC2P i = foldRange 6 (0, 0, 0, 0) (uraStep btP resP urC2P i) := rfl

private def packUraBody (acc : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let ul := signedDivFloorSh acc.1 acc.2.1 2400000000
  let uh := signedDivCeilSh acc.2.2.1 acc.2.2.2 2400000000
  let cap := 2 * OFF_UR
  let okF := ul.2 && uh.2 && Nat.ble ul.1 cap && Nat.ble uh.1 cap
  minN ul.1 cap + (minN uh.1 cap <<< 42) + ((match okF with | true => 1 | false => 0) <<< 84)

private lemma packUraVal_eq_fun :
    packUraVal = fun btP resP urC2P i => packUraBody (uraAcc btP resP urC2P i) := by
  conv_lhs => delta packUraVal
  funext btP resP urC2P i
  have hfold : foldRange 6 (0, 0, 0, 0) (fun (lp, ln, hp, hn) sk =>
      let q := 6 * i + sk
      let bdl := btBdlGet btP q
      let bdh := btBdhGet btP q
      let rl := resLoGet resP q
      let rh := resHiGet resP q
      let ral := resAvgLoGet resP q
      let rah := resAvgHiGet resP q
      let c2l := c2LoGet urC2P q
      let c2h := c2HiGet urC2P q
      let bdm2 := bdl + bdh
      let bdr2 := bdh - bdl
      let rabs := maxN (absDiffN rl OFF_RES) (absDiffN rh OFF_RES)
      (lp + bdm2 * ral + 2000000 * c2l,
       ln + bdm2 * OFF_RES + bdr2 * rabs + 2000000 * OFF_UR,
       hp + bdm2 * rah + bdr2 * rabs + 2000000 * c2h,
       hn + bdm2 * OFF_RES + 2000000 * OFF_UR)) = uraAcc btP resP urC2P i := by
    rw [uraAcc_eq]
    exact congrArg (foldRange 6 (0, 0, 0, 0)) (funext fun ⟨lp, ln, hp, hn⟩ => funext fun sk => rfl)
  rw [hfold]
  generalize uraAcc btP resP urC2P i = acc
  unfold packUraBody
  rcases acc with ⟨lp, ln, hp, hn⟩
  dsimp only
  generalize signedDivFloorSh lp ln 2400000000 = ulp
  rcases ulp with ⟨ul, okL⟩
  generalize signedDivCeilSh hp hn 2400000000 = uhp
  rcases uhp with ⟨uh, okH⟩
  dsimp only
  rfl

private lemma packUraVal_eq (btP resP urC2P i : ℕ) :
    packUraVal btP resP urC2P i = packUraBody (uraAcc btP resP urC2P i) :=
  congrFun (congrFun (congrFun (congrFun packUraVal_eq_fun btP) resP) urC2P) i

private lemma packUraBody_lt (acc : ℕ × ℕ × ℕ × ℕ) : packUraBody acc < 2 ^ 86 := by
  unfold packUraBody
  exact packUra_lt_aux _ _ _ (by split <;> omega)

lemma packUraVal_lt (btP resP urC2P i : ℕ) :
    packUraVal btP resP urC2P i < 2 ^ 86 := by
  rw [packUraVal_eq]
  exact packUraBody_lt _

private lemma unpack_ura_word {a b c w1 w2 : ℕ}
    (h1 : w1 = Nat.land (minN a (2 * OFF_UR) + (minN b (2 * OFF_UR) <<< 42) + (c <<< 84)) MASK42)
    (h2 : w2 = Nat.land ((minN a (2 * OFF_UR) + (minN b (2 * OFF_UR) <<< 42) + (c <<< 84)) >>> 42) MASK42)
    (h3 : Nat.beq (Nat.land ((minN a (2 * OFF_UR) + (minN b (2 * OFF_UR) <<< 42) + (c <<< 84)) >>> 84) 1) 1 = true)
    (hc : c ≤ 1) :
    w1 = minN a (2 * OFF_UR) ∧ w2 = minN b (2 * OFF_UR) ∧ c = 1 := by
  have hcap : 2 * OFF_UR < 2 ^ 42 := by unfold OFF_UR; norm_num
  have ha : minN a (2 * OFF_UR) < 2 ^ 42 := pack_min_lt hcap
  have hb : minN b (2 * OFF_UR) < 2 ^ 42 := pack_min_lt hcap
  have hw_eq : minN a (2 * OFF_UR) + (minN b (2 * OFF_UR) <<< 42) + (c <<< 84) =
      minN a (2 * OFF_UR) + ((minN b (2 * OFF_UR) + (c <<< 42)) <<< 42) := by
    simp only [Nat.shiftLeft_eq]
    rw [show (84 : ℕ) = 42 + 42 by rfl, Nat.pow_add]
    generalize (2 ^ 42 : ℕ) = B; ring
  have hw1 : (minN a (2 * OFF_UR) + (minN b (2 * OFF_UR) <<< 42) + (c <<< 84)) >>> 42 =
      minN b (2 * OFF_UR) + (c <<< 42) := by rw [hw_eq, bitfield_hi ha]
  have hw2 : (minN a (2 * OFF_UR) + (minN b (2 * OFF_UR) <<< 42) + (c <<< 84)) >>> 84 = c := by
    rw [show (84 : ℕ) = 42 + 42 by rfl, Nat.shiftRight_add, hw1, bitfield_hi hb]
  rw [hw2] at h3
  have hc1 : c = 1 := by
    have : c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl
    · simp at h3
    · rfl
  refine ⟨?_, ?_, hc1⟩
  · rw [h1, hw_eq]; unfold MASK42; exact bitfield_lo ha
  · rw [h2, hw1]; unfold MASK42; exact bitfield_lo hb

private lemma ura_unpack_from_body {w1 w2 : ℕ} (acc : ℕ × ℕ × ℕ × ℕ)
    (hlo : w1 = Nat.land (packUraBody acc) MASK42)
    (hhi : w2 = Nat.land ((packUraBody acc) >>> 42) MASK42)
    (hok : Nat.beq (Nat.land ((packUraBody acc) >>> 84) 1) 1 = true) :
    ∃ lp ln hp hn, acc = (lp, ln, hp, hn) ∧
      w1 = (signedDivFloorSh lp ln 2400000000).1 ∧
      w2 = (signedDivCeilSh hp hn 2400000000).1 ∧
      (signedDivFloorSh lp ln 2400000000).2 = true ∧
      (signedDivCeilSh hp hn 2400000000).2 = true := by
  unfold packUraBody at hlo hhi hok
  dsimp only at hlo hhi hok
  rcases unpack_ura_word hlo hhi hok (by split <;> omega) with ⟨hlo_w, hhi_w, hok_i⟩
  rcases acc with ⟨lp, ln, hp, hn⟩
  dsimp only at hlo_w hhi_w hok_i ⊢
  refine ⟨lp, ln, hp, hn, rfl, ?_⟩
  generalize signedDivFloorSh lp ln 2400000000 = ul at hlo_w hok_i ⊢
  generalize signedDivCeilSh hp hn 2400000000 = uh at hhi_w hok_i ⊢
  rcases ul with ⟨ul1, okL⟩
  rcases uh with ⟨uh1, okH⟩
  dsimp only at hlo_w hhi_w hok_i ⊢
  have hokF : (okL && okH && Nat.ble ul1 (2 * OFF_UR) && Nat.ble uh1 (2 * OFF_UR)) = true := by
    split at hok_i
    · rename_i heq; exact heq
    · omega
  simp only [Bool.and_eq_true, Nat.ble_eq] at hokF
  rcases hokF with ⟨⟨⟨hokL_v, hokH_v⟩, hcapL⟩, hcapH⟩
  exact ⟨by rw [hlo_w, minN_eq, min_eq_left hcapL],
         by rw [hhi_w, minN_eq, min_eq_left hcapH], hokL_v, hokH_v⟩

private lemma ura_lane_eq (btP resP urC2P i : ℕ) (hi : i < 118) :
    lane 86 (mkUraP btP resP urC2P) i = packUraBody (uraAcc btP resP urC2P i) := by
  have h := lane_packStrictDC 86 118 (packUraVal btP resP urC2P) 7 (by norm_num)
    (fun k _ => packUraVal_lt btP resP urC2P k) i
  rw [ite_eq_left hi] at h
  exact h.trans (packUraVal_eq btP resP urC2P i)

private lemma ura_unpack_from_lane {uraP i : ℕ} {acc : ℕ × ℕ × ℕ × ℕ}
    (hlane : lane 86 uraP i = packUraBody acc)
    (hok_i : uraOkGet uraP i = true) :
    ∃ lp ln hp hn, acc = (lp, ln, hp, hn) ∧
      uraLoGet uraP i = (signedDivFloorSh lp ln 2400000000).1 ∧
      uraHiGet uraP i = (signedDivCeilSh hp hn 2400000000).1 ∧
      (signedDivFloorSh lp ln 2400000000).2 = true ∧
      (signedDivCeilSh hp hn 2400000000).2 = true := by
  have hget : ∀ (off M : ℕ), off + 42 ≤ 86 → M ≤ 2 ^ 42 - 1 →
      Nat.land (uraP >>> (86 * i + off)) M = Nat.land ((lane 86 uraP i) >>> off) M := by
    intro off M hoff hM
    apply Nat.eq_of_testBit_eq; intro b
    simp only [testBit_land, Nat.testBit_shiftRight, lane_testBit]
    by_cases hb : b < 42
    · simp only [decide_eq_true (show off + b < 86 by omega), Bool.true_and]
      rw [show 86 * i + off + b = 86 * i + (off + b) by omega]
    · have hM0 : M.testBit b = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hM
        (lt_of_lt_of_le (by omega : 2 ^ 42 - 1 < 2 ^ 42) (Nat.pow_le_pow_right (by omega) (by omega))))
      simp [hM0]
  have h1 := hget 0 MASK42 (by omega) (by unfold MASK42; simp only [Nat.shiftLeft_eq]; norm_num)
  have h2 := hget 42 MASK42 (by omega) (by unfold MASK42; simp only [Nat.shiftLeft_eq]; norm_num)
  have h3 : Nat.land (uraP >>> (86 * i + 84)) 1 = Nat.land ((lane 86 uraP i) >>> 84) 1 := by
    apply Nat.eq_of_testBit_eq; intro b
    simp only [testBit_land, Nat.testBit_shiftRight, lane_testBit]
    cases b with
    | zero => simp [show 84 + 0 < 86 by omega]
    | succ b' => simp [Nat.testBit_lt_two_pow (show (1 : ℕ) < 2 ^ (b' + 1) from Nat.one_lt_two_pow (by omega))]
  unfold uraOkGet at hok_i
  rw [add_zero] at h1; rw [h3, hlane] at hok_i
  have hlo_w : uraLoGet uraP i = Nat.land (packUraBody acc) MASK42 := by
    unfold uraLoGet; rw [h1, Nat.shiftRight_zero, hlane]
  have hhi_w : uraHiGet uraP i = Nat.land ((packUraBody acc) >>> 42) MASK42 := by
    unfold uraHiGet; rw [h2, hlane]
  exact ura_unpack_from_body acc hlo_w hhi_w hok_i

lemma ura_bounds_of_ok {btP resP urC2P : ℕ}
    (hbt : ∀ q < 708, btBdlGet btP q ≤ btBdhGet btP q)
    (hura_ok : ∀ i < 118, uraOkGet (mkUraP btP resP urC2P) i = true) :
    let uraP := mkUraP btP resP urC2P
    let bt_d_lo : ℕ → ℝ := fun q => (btBdlGet btP q : ℝ) / 1000000
    let bt_d_hi : ℕ → ℝ := fun q => (btBdhGet btP q : ℝ) / 1000000
    let res_lo : ℕ → ℝ := fun q => (((resLoGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000
    let res_hi : ℕ → ℝ := fun q => (((resHiGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000
    let res_avg_lo : ℕ → ℝ := fun q => (((resAvgLoGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000
    let res_avg_hi : ℕ → ℝ := fun q => (((resAvgHiGet resP q : ℕ) : ℝ) - (OFF_RES : ℝ)) / 1000000
    let c2_lo : ℕ → ℝ := fun q => (((c2LoGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
    let c2_hi : ℕ → ℝ := fun q => (((c2HiGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
    let ura_lo : ℕ → ℝ := fun i => (((uraLoGet uraP i : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
    let ura_hi : ℕ → ℝ := fun i => (((uraHiGet uraP i : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
    ∀ i < 118,
      let bdm := fun q => (bt_d_lo q + bt_d_hi q) / 2
      let bdr := fun q => (bt_d_hi q - bt_d_lo q) / 2
      let res_abs := fun q => max |res_lo q| |res_hi q|
      ura_lo i ≤ (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6,
        (bdm (6 * i + sk) * res_avg_lo (6 * i + sk) - bdr (6 * i + sk) * res_abs (6 * i + sk) + c2_lo (6 * i + sk)) ∧
      (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6,
        (bdm (6 * i + sk) * res_avg_hi (6 * i + sk) + bdr (6 * i + sk) * res_abs (6 * i + sk) + c2_hi (6 * i + sk)) ≤
        ura_hi i := by
  intro uraP bt_d_lo bt_d_hi res_lo res_hi res_avg_lo res_avg_hi c2_lo c2_hi ura_lo ura_hi i hi bdm bdr res_abs
  rcases ura_unpack_from_lane (ura_lane_eq btP resP urC2P i hi) (hura_ok i hi) with
    ⟨lp, ln, hp, hn, hacc, hlo_eq, hhi_eq, hokL, hokH⟩
  dsimp only [ura_lo, ura_hi]; rw [hlo_eq, hhi_eq]
  -- Evaluate `acc` as exact `Finset.range 6` sums.
  have hacc_eq :
      ((lp : ℝ) - (ln : ℝ)) / 2400000000000000 =
        (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6,
          (bdm (6 * i + sk) * res_avg_lo (6 * i + sk) - bdr (6 * i + sk) * res_abs (6 * i + sk) + c2_lo (6 * i + sk)) ∧
      ((hp : ℝ) - (hn : ℝ)) / 2400000000000000 =
        (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6,
          (bdm (6 * i + sk) * res_avg_hi (6 * i + sk) + bdr (6 * i + sk) * res_abs (6 * i + sk) + c2_hi (6 * i + sk)) := by
    have hind := foldRange_ind
      (P := fun k st =>
        (st.1 : ℝ) - (st.2.1 : ℝ) = ∑ sk ∈ Finset.range k,
          (((btBdlGet btP (6 * i + sk) + btBdhGet btP (6 * i + sk) : ℕ) : ℝ) *
            ((resAvgLoGet resP (6 * i + sk) : ℝ) - (OFF_RES : ℝ)) -
           ((btBdhGet btP (6 * i + sk) - btBdlGet btP (6 * i + sk) : ℕ) : ℝ) *
            ((maxN (absDiffN (resLoGet resP (6 * i + sk)) OFF_RES)
              (absDiffN (resHiGet resP (6 * i + sk)) OFF_RES) : ℕ) : ℝ) +
           2000000 * ((c2LoGet urC2P (6 * i + sk) : ℝ) - (OFF_UR : ℝ))) ∧
        (st.2.2.1 : ℝ) - (st.2.2.2 : ℝ) = ∑ sk ∈ Finset.range k,
          (((btBdlGet btP (6 * i + sk) + btBdhGet btP (6 * i + sk) : ℕ) : ℝ) *
            ((resAvgHiGet resP (6 * i + sk) : ℝ) - (OFF_RES : ℝ)) +
           ((btBdhGet btP (6 * i + sk) - btBdlGet btP (6 * i + sk) : ℕ) : ℝ) *
            ((maxN (absDiffN (resLoGet resP (6 * i + sk)) OFF_RES)
              (absDiffN (resHiGet resP (6 * i + sk)) OFF_RES) : ℕ) : ℝ) +
           2000000 * ((c2HiGet urC2P (6 * i + sk) : ℝ) - (OFF_UR : ℝ))))
      6 (0, 0, 0, 0) (uraStep btP resP urC2P i) (by simp)
      (fun k st _ ih => by
        dsimp only [uraStep]; rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih.1, ← ih.2]
        constructor <;> (push_cast; ring))
    rw [← uraAcc_eq, hacc] at hind
    have hterm : ∀ sk < 6,
        let q := 6 * i + sk
        (((btBdlGet btP q + btBdhGet btP q : ℕ) : ℝ) * ((resAvgLoGet resP q : ℝ) - (OFF_RES : ℝ)) -
         ((btBdhGet btP q - btBdlGet btP q : ℕ) : ℝ) *
          ((maxN (absDiffN (resLoGet resP q) OFF_RES) (absDiffN (resHiGet resP q) OFF_RES) : ℕ) : ℝ) +
         2000000 * ((c2LoGet urC2P q : ℝ) - (OFF_UR : ℝ))) =
          2000000000000 * (bdm q * res_avg_lo q - bdr q * res_abs q + c2_lo q) ∧
        (((btBdlGet btP q + btBdhGet btP q : ℕ) : ℝ) * ((resAvgHiGet resP q : ℝ) - (OFF_RES : ℝ)) +
         ((btBdhGet btP q - btBdlGet btP q : ℕ) : ℝ) *
          ((maxN (absDiffN (resLoGet resP q) OFF_RES) (absDiffN (resHiGet resP q) OFF_RES) : ℕ) : ℝ) +
         2000000 * ((c2HiGet urC2P q : ℝ) - (OFF_UR : ℝ))) =
          2000000000000 * (bdm q * res_avg_hi q + bdr q * res_abs q + c2_hi q) := by
      intro sk hsk q
      have hq708 : q < 708 := by omega
      have hsub : ((btBdhGet btP q - btBdlGet btP q : ℕ) : ℝ) =
          (btBdhGet btP q : ℝ) - (btBdlGet btP q : ℝ) := Nat.cast_sub (hbt q hq708)
      have hrabs : ((maxN (absDiffN (resLoGet resP q) OFF_RES) (absDiffN (resHiGet resP q) OFF_RES) : ℕ) : ℝ) =
          1000000 * res_abs q := by
        rw [maxN_eq, Nat.cast_max, absDiffN_real, absDiffN_real]
        dsimp only [res_abs, res_lo, res_hi]
        rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
        rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1000000)]
        congr 1 <;> field_simp
      rw [hsub, hrabs]
      dsimp only [bdm, bdr, bt_d_lo, bt_d_hi, res_avg_lo, res_avg_hi, c2_lo, c2_hi]
      constructor <;> (push_cast; ring)
    constructor
    · rw [hind.1, Finset.sum_congr rfl fun sk hsk => (hterm sk (Finset.mem_range.mp hsk)).1, ← Finset.mul_sum]
      ring
    · rw [hind.2, Finset.sum_congr rfl fun sk hsk => (hterm sk (Finset.mem_range.mp hsk)).2, ← Finset.mul_sum]
      ring
  have hfl := signedDivFloorSh_sound (by norm_num : 0 < 2400000000) hokL
  have hcl := signedDivCeilSh_sound (by norm_num : 0 < 2400000000) hokH
  rw [← hacc_eq.1, ← hacc_eq.2]
  constructor
  · have hfl' := div_le_div_of_nonneg_right hfl (by norm_num : (0 : ℝ) ≤ 1000000)
    linarith
  · have hcl' := div_le_div_of_nonneg_right hcl (by norm_num : (0 : ℝ) ≤ 1000000)
    linarith

lemma ea_ev_bounds_of_check {tL tR : ℕ} {brMRowT : BTree ℕ} {aLoP aHiP pInfoP btP : ℕ}
    (hbrM : ∀ r < 4, ∀ q < 708, 1000 ≤ brMGet brMRowT r q ∧ brMGet brMRowT r q ≤ 350000)
    (haLo : ∀ q < 708, 1000 ≤ getPacked20 aLoP q)
    (_haHi : ∀ q < 708, getPacked20 aHiP q ≤ 350000)
    (hPI : PInfoSpec tL tR pInfoP)
    (hbt : ∀ q < 708, btBdhGet btP q ≤ 100000000 ∧ btBohGet btP q ≤ 100000000)
    (hokEaF : checkEaFBounds (mkEaFP tL tR brMRowT aHiP pInfoP btP mkErrQP) = true) :
    let errQP := mkErrQP
    let eaFP := mkEaFP tL tR brMRowT aHiP pInfoP btP errQP
    let eaP := mkEaP eaFP
    let evP := mkEvP tL tR brMRowT aLoP pInfoP btP errQP
    let brM : Fin 4 → ℕ → ℝ := fun r q => (brMGet brMRowT r.1 q : ℝ) / 10000
    let a_lo : ℕ → ℝ := fun q => (getPacked20 aLoP q : ℝ) / 10000
    let bt_d_hi : ℕ → ℝ := fun q => (btBdhGet btP q : ℝ) / 1000000
    let bt_o_hi : ℕ → ℝ := fun q => (btBohGet btP q : ℝ) / 1000000
    let ea_f : ℕ → ℝ := fun q => (getPacked40 eaFP q : ℝ) / 1000000
    let E_a : ℕ → ℝ := fun i => (getPacked40 eaP i : ℝ) / 1000000
    let E_v : ℕ → ℝ := fun i => (getPacked40 evP i : ℝ) / 1000000
    (∀ i < 118, ∀ sk < 6, ¬hasPartnerCond tL tR (6 * i + sk) →
      bt_d_hi (6 * i + sk) * ErrFQ (6 * i + sk) / a_lo (6 * i + sk) ≤ E_v i) ∧
    (∀ i < 118, ∀ sk < 6, hasPartnerCond tL tR (6 * i + sk) →
      bt_d_hi (6 * i + sk) * ErrFQ (6 * i + sk) / a_lo (6 * i + sk) ≤ E_v i ∧
      ∀ qp, isPartnerQ tL tR (6 * i + sk) qp →
        bt_d_hi (6 * i + sk) * ErrFQ (6 * i + sk) / a_lo (6 * i + sk) +
          bt_o_hi (6 * i + sk) * ErrFQ qp / brM (partnerRegOf (6 * i + sk)) qp ≤ E_v i) ∧
    (∀ q < 708, ¬hasPartnerCond tL tR q → bt_d_hi q * ErrFQ q ≤ ea_f q) ∧
    (∀ q < 708, hasPartnerCond tL tR q →
      bt_d_hi q * ErrFQ q ≤ ea_f q ∧
      ∀ r : Fin 4, regMask tL tR q r = true → r ≠ 0 →
      ∀ qp, isPartnerQ tL tR q qp →
        bt_d_hi q * ErrFQ q + brM r q * bt_o_hi q * ErrFQ qp / brM (partnerRegOf q) qp ≤ ea_f q) ∧
    (∀ q < 708, ea_f q ≤ 10 ^ 5) ∧
    (∀ i < 118, (1 / 1200 : ℝ) * ∑ sk ∈ Finset.range 6, ea_f (6 * i + sk) ≤ E_a i) := by
  intro errQP eaFP eaP evP brM a_lo bt_d_hi bt_o_hi ea_f E_a E_v
  unfold checkEaFBounds at hokEaF
  rw [allRange_iff] at hokEaF
  have herr_le : ∀ q < 708, errFQHiN q ≤ 100000000 := fun q hq => by
    unfold errFQHiN divCeilN
    cases h : Nat.ble (q + 1) 348 with
    | false =>
      dsimp only
      have hd : 360 ≤ 5 * (72 + q) := by omega
      have hdiv : (126000000 + 5 * (72 + q) - 1) / (5 * (72 + q)) ≤ 1000000 := by
        apply Nat.div_le_of_le_mul
        have : 5 * (72 + q) * 1000000 ≥ 360 * 1000000 := Nat.mul_le_mul_right _ hd
        omega
      omega
    | true =>
      dsimp only
      have hd1 : 360 ≤ 5 * (72 + q) := by omega
      have hd2 : 420 ≤ 1128 - q := by omega
      have hd : 150000 ≤ 5 * (72 + q) * (1128 - q) :=
        le_trans (by norm_num) (Nat.mul_le_mul hd1 hd2)
      have hnum : 330 * (72 + q) + 36 * (1128 - q) ≤ 300000 := by omega
      have hdiv : ((330 * (72 + q) + 36 * (1128 - q)) * 1000000 + 5 * (72 + q) * (1128 - q) - 1) /
          (5 * (72 + q) * (1128 - q)) ≤ 2000001 := by
        apply Nat.div_le_of_le_mul
        have h1 : (330 * (72 + q) + 36 * (1128 - q)) * 1000000 ≤ 5 * (72 + q) * (1128 - q) * 2000000 := by
          calc (330 * (72 + q) + 36 * (1128 - q)) * 1000000
              ≤ 300000 * 1000000 := Nat.mul_le_mul_right _ hnum
            _ = 150000 * 2000000 := by norm_num
            _ ≤ 5 * (72 + q) * (1128 - q) * 2000000 := Nat.mul_le_mul_right _ hd
        have h2 : 5 * (72 + q) * (1128 - q) * 2000000 + 5 * (72 + q) * (1128 - q) =
            5 * (72 + q) * (1128 - q) * 2000001 := by ring
        omega
      omega
  have herr_get : ∀ q < 708, getPacked30 errQP q = errFQHiN q := fun q hq => by
    dsimp only [errQP, mkErrQP]
    rw [getPacked30_eq, lane_packStrictDC 30 708 _ 10 (by norm_num)
      (fun k hk => by have := herr_le k hk; omega) q, ite_eq_left hq]
  have heaF_get : ∀ q < 708, getPacked40 eaFP q = eaFVal tL tR brMRowT aHiP pInfoP btP errQP q ∧
      getPacked40 eaFP q ≤ 100000000000 := fun q hq => by
    have h1 : getPacked40 eaFP q = minN (eaFVal tL tR brMRowT aHiP pInfoP btP errQP q) 100000000001 := by
      dsimp only [eaFP, mkEaFP]
      rw [getPacked40_eq, lane_packStrictDC 40 708 _ 10 (by norm_num)
        (fun k _ => by rw [minN_eq]; omega) q, ite_eq_left hq]
    have hle := Nat.le_of_ble_eq_true (hokEaF q hq)
    rw [h1, minN_eq] at hle ⊢
    exact ⟨min_eq_left (by omega), hle⟩
  have hea_get : ∀ i < 118, getPacked40 eaP i =
      divCeilN (sumRangeN 6 (fun sk => getPacked40 eaFP (6 * i + sk))) 1200 := fun i hi => by
    dsimp only [eaP, mkEaP]
    rw [getPacked40_eq, lane_packStrictDC 40 118 _ 7 (by norm_num) (fun j hj => by
      have hsum : sumRangeN 6 (fun sk => getPacked40 eaFP (6 * j + sk)) ≤ 6 * 100000000000 := by
        rw [sumRangeN_eq]
        calc ∑ sk ∈ Finset.range 6, getPacked40 eaFP (6 * j + sk)
            ≤ ∑ _sk ∈ Finset.range 6, 100000000000 :=
              Finset.sum_le_sum fun sk hsk => (heaF_get (6 * j + sk) (by have := Finset.mem_range.mp hsk; omega)).2
          _ = 6 * 100000000000 := by simp
      unfold divCeilN; omega) i, ite_eq_left hi]
  have hev_le : ∀ i < 118, evVal tL tR brMRowT aLoP pInfoP btP errQP i < 2 ^ 40 := fun i hi => by
    unfold evVal
    exact foldRange_ind (P := fun _ acc => acc < 2 ^ 40) 6 0 _ (by norm_num) (fun sk ev hsk ih => by
      dsimp only
      set q := 6 * i + sk
      have hq708 : q < 708 := by omega
      have ht1 : divCeilN (btBdhGet btP q * getPacked30 errQP q) (getPacked20 aLoP q * 100) < 2 ^ 39 := by
        rw [herr_get q hq708]
        have h1 := (hbt q hq708).1; have h2 := herr_le q hq708; have h3 := haLo q hq708
        unfold divCeilN
        have hmul : btBdhGet btP q * errFQHiN q ≤ 100000000 * 100000000 := Nat.mul_le_mul h1 h2
        have hdiv : (btBdhGet btP q * errFQHiN q + getPacked20 aLoP q * 100 - 1) / (getPacked20 aLoP q * 100) ≤
            (100000000 * 100000000 + 1000 * 100 - 1) / (1000 * 100) + 1 := by
          have : (btBdhGet btP q * errFQHiN q + getPacked20 aLoP q * 100 - 1) / (getPacked20 aLoP q * 100) ≤
              (100000000 * 100000000) / (1000 * 100) + 1 := by
            have hd_pos : 0 < getPacked20 aLoP q * 100 := by omega
            have hle1 : btBdhGet btP q * errFQHiN q + getPacked20 aLoP q * 100 - 1 <
                ((100000000 * 100000000) / (1000 * 100) + 2) * (getPacked20 aLoP q * 100) := by
              omega
            exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (getPacked20 aLoP q * 100)]; exact hle1))
          omega
        omega
      cases hhp : pInfoHasP (getPacked40 pInfoP q) with
      | false => dsimp only; rw [maxN_eq]; omega
      | true =>
        have ht2 : foldIcc (pInfoQpm (getPacked40 pInfoP q)) (pInfoQpx (getPacked40 pInfoP q)) 0
            (fun acc qp => match isPartnerN tL tR q qp with
              | true => maxN acc (divCeilN (btBohGet btP q * getPacked30 errQP qp) (getPacked20 (BTree.get 2 brMRowT (partnerRegN q)) qp * 100))
              | false => acc) < 2 ^ 39 := by
          exact foldIcc_inv _ _ 0 _ (fun acc => acc < 2 ^ 39) (by norm_num) (fun qp acc _ _ ih2 => by
            cases hp : isPartnerN tL tR q qp with
            | false => exact ih2
            | true =>
              have hqp_lt : qp < 708 := ((isPartnerN_iff tL tR q qp).mp hp).2.2.1
              rw [maxN_eq, herr_get qp hqp_lt]
              have h1 := (hbt q hq708).2; have h2 := herr_le qp hqp_lt
              have h3 := (hbrM (partnerRegN q) (by rw [partnerRegN_eq]; exact (partnerRegOf q).isLt) qp hqp_lt).1
              have hmul : btBohGet btP q * errFQHiN qp ≤ 100000000 * 100000000 := Nat.mul_le_mul h1 h2
              have hdiv : divCeilN (btBohGet btP q * errFQHiN qp)
                  (getPacked20 (BTree.get 2 brMRowT (partnerRegN q)) qp * 100) < 2 ^ 39 := by
                unfold divCeilN
                have hlt : btBohGet btP q * errFQHiN qp + getPacked20 (BTree.get 2 brMRowT (partnerRegN q)) qp * 100 - 1 <
                    2 ^ 39 * (getPacked20 (BTree.get 2 brMRowT (partnerRegN q)) qp * 100) := by
                  unfold brMGet at h3; omega
                exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (getPacked20 (BTree.get 2 brMRowT (partnerRegN q)) qp * 100)]; exact hlt)
              exact max_lt ih2 hdiv)
        dsimp only; rw [maxN_eq]
        exact max_lt ih (lt_of_lt_of_le (Nat.add_lt_add ht1 ht2) (by norm_num)))
  have hev_get : ∀ i < 118, getPacked40 evP i = evVal tL tR brMRowT aLoP pInfoP btP errQP i := fun i hi => by
    dsimp only [evP, mkEvP]
    rw [getPacked40_eq, lane_packStrictDC 40 118 _ 7 (by norm_num) hev_le i, ite_eq_left hi]
  -- Helper: `evVal` dominates each `sk < 6` entry.
  have hev_step : ∀ i < 118, ∀ sk < 6,
      let q := 6 * i + sk
      let t1 := divCeilN (btBdhGet btP q * getPacked30 errQP q) (getPacked20 aLoP q * 100)
      t1 ≤ evVal tL tR brMRowT aLoP pInfoP btP errQP i ∧
      (hasPartnerCond tL tR q → ∀ qp, isPartnerQ tL tR q qp →
        t1 + divCeilN (btBohGet btP q * getPacked30 errQP qp) (brMGet brMRowT (partnerRegOf q).1 qp * 100) ≤
          evVal tL tR brMRowT aLoP pInfoP btP errQP i) := by
    intro i hi sk hsk q t1
    have hq708 : q < 708 := by omega
    unfold evVal
    exact foldRange_ind
      (P := fun idx acc => sk < idx →
        t1 ≤ acc ∧
        (hasPartnerCond tL tR q → ∀ qp, isPartnerQ tL tR q qp →
          t1 + divCeilN (btBohGet btP q * getPacked30 errQP qp) (brMGet brMRowT (partnerRegOf q).1 qp * 100) ≤ acc))
      6 0 _ (fun h => by omega)
      (fun idx acc hidx ih hlt => by
        dsimp only
        by_cases heq : sk = idx
        · subst heq
          cases hhp : pInfoHasP (getPacked40 pInfoP q) with
          | false =>
            dsimp only; rw [maxN_eq]
            exact ⟨le_max_right _ _, fun hhas => absurd ((hPI.hhasP q hq708).mpr hhas) (by rw [hhp]; exact Bool.false_ne_true)⟩
          | true =>
            dsimp only; rw [maxN_eq]
            refine ⟨le_trans (Nat.le_add_right _ _) (le_max_right _ _), fun _ qp hqp => ?_⟩
            have hqpm := hPI.hqpm_le q hq708 qp hqp
            have hP_qp : isPartnerN tL tR q qp = true := (isPartnerN_iff tL tR q qp).mpr hqp
            have ht2_ge : divCeilN (btBohGet btP q * getPacked30 errQP qp) (brMGet brMRowT (partnerRegOf q).1 qp * 100) ≤
                foldIcc (pInfoQpm (getPacked40 pInfoP q)) (pInfoQpx (getPacked40 pInfoP q)) 0 (fun a qp' =>
                  match isPartnerN tL tR q qp' with
                  | true => maxN a (divCeilN (btBohGet btP q * getPacked30 errQP qp') (getPacked20 (BTree.get 2 brMRowT (partnerRegN q)) qp' * 100))
                  | false => a) := by
              have hbr_eq : getPacked20 (BTree.get 2 brMRowT (partnerRegN q)) qp = brMGet brMRowT (partnerRegOf q).1 qp := by
                unfold brMGet; rw [partnerRegN_eq]
              exact (foldIcc_ind
                (P := fun j a => qp < j → divCeilN (btBohGet btP q * getPacked30 errQP qp) (brMGet brMRowT (partnerRegOf q).1 qp * 100) ≤ a)
                _ _ 0 _ (fun h => by omega)
                (fun j a _ _ ih2 hlt2 => by
                  cases hp : isPartnerN tL tR q j with
                  | false =>
                    have hne : qp ≠ j := fun h => by subst h; rw [hP_qp] at hp; exact Bool.noConfusion hp
                    exact ih2 (by omega)
                  | true =>
                    rw [maxN_eq]
                    by_cases hqj : qp = j
                    · subst hqj; rw [hbr_eq]; exact le_max_right _ _
                    · exact le_trans (ih2 (by omega)) (le_max_left _ _))).2 (by omega) (by omega)
            exact le_trans (Nat.add_le_add_left ht2_ge _) (le_max_right _ _)
        · rcases ih (by omega) with ⟨h1, h2⟩
          cases pInfoHasP (getPacked40 pInfoP (6 * i + idx)) <;>
            (dsimp only; rw [maxN_eq]; exact ⟨le_trans h1 (le_max_left _ _), fun hhas qp hqp => le_trans (h2 hhas qp hqp) (le_max_left _ _)⟩))
      hsk
  -- Helper inequalities for `t1`, `t2`, `e1`, `e2` in `ℝ`:
  have ht1_R : ∀ q < 708,
      bt_d_hi q * ErrFQ q / a_lo q ≤
        ((divCeilN (btBdhGet btP q * getPacked30 errQP q) (getPacked20 aLoP q * 100) : ℕ) : ℝ) / 1000000 := by
    intro q hq
    rw [herr_get q hq]
    have herr := errFQHiN_sound hq
    have hcl := le_divCeilN (btBdhGet btP q * errFQHiN q) (by have := haLo q hq; omega : 0 < getPacked20 aLoP q * 100)
    have hcl' := div_le_div_of_nonneg_right hcl (by norm_num : (0 : ℝ) ≤ 1000000)
    have ha_pos : (0 : ℝ) < a_lo q := by dsimp only [a_lo]; have := haLo q hq; positivity
    have hmul : bt_d_hi q * ErrFQ q ≤ bt_d_hi q * ((errFQHiN q : ℝ) / 1000000) :=
      mul_le_mul_of_nonneg_left herr (by dsimp only [bt_d_hi]; positivity)
    have hdiv := div_le_div_of_nonneg_right hmul ha_pos.le
    have heq : bt_d_hi q * ((errFQHiN q : ℝ) / 1000000) / a_lo q =
        ((btBdhGet btP q * errFQHiN q : ℕ) : ℝ) / ((getPacked20 aLoP q * 100 : ℕ) : ℝ) / 1000000 := by
      have hne : (getPacked20 aLoP q : ℝ) ≠ 0 := by have := haLo q hq; positivity
      dsimp only [bt_d_hi, a_lo]; push_cast; field_simp [hne]; ring
    linarith
  have ht2_R : ∀ q < 708, ∀ qp < 708,
      bt_o_hi q * ErrFQ qp / brM (partnerRegOf q) qp ≤
        ((divCeilN (btBohGet btP q * getPacked30 errQP qp) (brMGet brMRowT (partnerRegOf q).1 qp * 100) : ℕ) : ℝ) / 1000000 := by
    intro q hq qp hqp
    rw [herr_get qp hqp]
    have herr := errFQHiN_sound hqp
    have hbr_pos : 0 < brMGet brMRowT (partnerRegOf q).1 qp * 100 := by
      have := (hbrM (partnerRegOf q).1 (partnerRegOf q).isLt qp hqp).1; omega
    have hcl := le_divCeilN (btBohGet btP q * errFQHiN qp) hbr_pos
    have hcl' := div_le_div_of_nonneg_right hcl (by norm_num : (0 : ℝ) ≤ 1000000)
    have hap_pos : (0 : ℝ) < brM (partnerRegOf q) qp :=
      div_pos (Nat.cast_pos.mpr (by have := (hbrM (partnerRegOf q).1 (partnerRegOf q).isLt qp hqp).1; omega)) (by norm_num)
    have hmul : bt_o_hi q * ErrFQ qp ≤ bt_o_hi q * ((errFQHiN qp : ℝ) / 1000000) :=
      mul_le_mul_of_nonneg_left herr (by dsimp only [bt_o_hi]; positivity)
    have hdiv := div_le_div_of_nonneg_right hmul hap_pos.le
    have heq : bt_o_hi q * ((errFQHiN qp : ℝ) / 1000000) / brM (partnerRegOf q) qp =
        ((btBohGet btP q * errFQHiN qp : ℕ) : ℝ) / ((brMGet brMRowT (partnerRegOf q).1 qp * 100 : ℕ) : ℝ) / 1000000 := by
      have hne : (brMGet brMRowT (partnerRegOf q).1 qp : ℝ) ≠ 0 := by
        have := (hbrM (partnerRegOf q).1 (partnerRegOf q).isLt qp hqp).1; positivity
      dsimp only [bt_o_hi, brM]; push_cast; field_simp [hne]; ring
    linarith
  have he1_R : ∀ q < 708,
      bt_d_hi q * ErrFQ q ≤ ((divCeilN (btBdhGet btP q * getPacked30 errQP q) 1000000 : ℕ) : ℝ) / 1000000 := by
    intro q hq
    rw [herr_get q hq]
    have herr := errFQHiN_sound hq
    have hcl := le_divCeilN (btBdhGet btP q * errFQHiN q) (by norm_num : 0 < 1000000)
    have hcl' := div_le_div_of_nonneg_right hcl (by norm_num : (0 : ℝ) ≤ 1000000)
    have hmul : bt_d_hi q * ErrFQ q ≤ bt_d_hi q * ((errFQHiN q : ℝ) / 1000000) :=
      mul_le_mul_of_nonneg_left herr (by dsimp only [bt_d_hi]; positivity)
    have heq : bt_d_hi q * ((errFQHiN q : ℝ) / 1000000) =
        ((btBdhGet btP q * errFQHiN q : ℕ) : ℝ) / 1000000 / 1000000 := by
      dsimp only [bt_d_hi]; push_cast; ring
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi sk hsk _
    dsimp only [E_v]; rw [hev_get i hi]
    exact le_trans (ht1_R (6 * i + sk) (by omega))
      (div_le_div_of_nonneg_right (by exact_mod_cast (hev_step i hi sk hsk).1) (by norm_num))
  · intro i hi sk hsk hhas
    dsimp only [E_v]; rw [hev_get i hi]
    refine ⟨le_trans (ht1_R (6 * i + sk) (by omega))
      (div_le_div_of_nonneg_right (by exact_mod_cast (hev_step i hi sk hsk).1) (by norm_num)),
      fun qp hqp => ?_⟩
    have h1 := ht1_R (6 * i + sk) (by omega)
    have h2 := ht2_R (6 * i + sk) (by omega) qp hqp.2.2.1
    have h3 : ((divCeilN (btBdhGet btP (6 * i + sk) * getPacked30 errQP (6 * i + sk))
        (getPacked20 aLoP (6 * i + sk) * 100) +
        divCeilN (btBohGet btP (6 * i + sk) * getPacked30 errQP qp)
        (brMGet brMRowT (partnerRegOf (6 * i + sk)).1 qp * 100) : ℕ) : ℝ) / 1000000 ≤
        (evVal tL tR brMRowT aLoP pInfoP btP errQP i : ℝ) / 1000000 :=
      div_le_div_of_nonneg_right (by exact_mod_cast (hev_step i hi sk hsk).2 hhas qp hqp) (by norm_num)
    push_cast at h3; linarith
  · intro q hq _
    dsimp only [ea_f]; rw [(heaF_get q hq).1]; unfold eaFVal; dsimp only
    cases pInfoHasP (getPacked40 pInfoP q)
    · exact he1_R q hq
    · exact le_trans (he1_R q hq) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) (by norm_num))
  · intro q hq hhas
    dsimp only [ea_f]; rw [(heaF_get q hq).1]; unfold eaFVal; dsimp only
    have hhp : pInfoHasP (getPacked40 pInfoP q) = true := (hPI.hhasP q hq).mpr hhas
    rw [hhp]; dsimp only
    refine ⟨le_trans (he1_R q hq) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) (by norm_num)),
      fun r hreg hr0 qp hqp => ?_⟩
    set foldA := foldIcc 1 3 (false, 0) fun (fnd, hi) r' =>
      match regMaskN tL tR q r' with
      | true => match fnd with | true => (true, maxN hi (brMGet brMRowT r' q)) | false => (true, brMGet brMRowT r' q)
      | false => (fnd, hi)
    have hfoldA : foldA.1 = true ∧ brMGet brMRowT r.1 q ≤ foldA.2 := by
      have hr1 : 1 ≤ r.1 := by cases r with | mk rv hrv => by_contra h; exact hr0 (Fin.ext (by omega))
      have hrm : regMaskN tL tR q r.1 = true := by rw [regMaskN_eq]; exact hreg
      exact (foldIcc_ind (P := fun idx st => r.1 < idx → st.1 = true ∧ brMGet brMRowT r.1 q ≤ st.2)
        1 3 (false, 0) _ (fun h => by omega)
        (fun idx st _ _ ih hlt => by
          dsimp only
          cases hri : regMaskN tL tR q idx with
          | false =>
            have hne : r.1 ≠ idx := fun heq => by rw [← heq, regMaskN_eq, hreg] at hri; exact Bool.noConfusion hri
            exact ih (by omega)
          | true =>
            by_cases heq : r.1 = idx
            · subst heq; cases st.1 <;> simp [maxN_eq]
            · rcases ih (by omega) with ⟨hf, hhi⟩
              rw [hf, maxN_eq]; exact ⟨rfl, le_trans hhi (le_max_left _ _)⟩)).2 (by omega) (by omega)
    set akh := match foldA.1 with | true => foldA.2 | false => getPacked20 aHiP q
    have hakh_ge : brMGet brMRowT r.1 q ≤ akh := by dsimp only [akh]; rw [hfoldA.1]; exact hfoldA.2
    have hqpm := hPI.hqpm_le q hq qp hqp
    have hP_qp : isPartnerN tL tR q qp = true := (isPartnerN_iff tL tR q qp).mpr hqp
    have hbr_eq : getPacked20 (BTree.get 2 brMRowT (partnerRegN q)) qp = brMGet brMRowT (partnerRegOf q).1 qp := by
      unfold brMGet; rw [partnerRegN_eq]
    have he2_ge : divCeilN (akh * btBohGet btP q * getPacked30 errQP qp)
        (brMGet brMRowT (partnerRegOf q).1 qp * 1000000) ≤
        foldIcc (pInfoQpm (getPacked40 pInfoP q)) (pInfoQpx (getPacked40 pInfoP q)) 0 (fun acc qp' =>
          match isPartnerN tL tR q qp' with
          | true => maxN acc (divCeilN (akh * btBohGet btP q * getPacked30 errQP qp')
              (getPacked20 (BTree.get 2 brMRowT (partnerRegN q)) qp' * 1000000))
          | false => acc) := by
      exact (foldIcc_ind
        (P := fun j acc => qp < j → divCeilN (akh * btBohGet btP q * getPacked30 errQP qp)
          (brMGet brMRowT (partnerRegOf q).1 qp * 1000000) ≤ acc)
        _ _ 0 _ (fun h => by omega)
        (fun j acc _ _ ih hlt => by
          cases hp : isPartnerN tL tR q j with
          | false =>
            have hne : qp ≠ j := fun h => by subst h; rw [hP_qp] at hp; exact Bool.noConfusion hp
            exact ih (by omega)
          | true =>
            rw [maxN_eq]
            by_cases hqj : qp = j
            · subst hqj; rw [hbr_eq]; exact le_max_right _ _
            · exact le_trans (ih (by omega)) (le_max_left _ _))).2 (by omega) (by omega)
    have he2_R : brM r q * bt_o_hi q * ErrFQ qp / brM (partnerRegOf q) qp ≤
        ((divCeilN (akh * btBohGet btP q * getPacked30 errQP qp)
          (brMGet brMRowT (partnerRegOf q).1 qp * 1000000) : ℕ) : ℝ) / 1000000 := by
      rw [herr_get qp hqp.2.2.1]
      have herr := errFQHiN_sound hqp.2.2.1
      have hbr_pos : 0 < brMGet brMRowT (partnerRegOf q).1 qp * 1000000 := by
        have := (hbrM (partnerRegOf q).1 (partnerRegOf q).isLt qp hqp.2.2.1).1; omega
      have hcl := le_divCeilN (akh * btBohGet btP q * errFQHiN qp) hbr_pos
      have hcl' := div_le_div_of_nonneg_right hcl (by norm_num : (0 : ℝ) ≤ 1000000)
      have hap_pos : (0 : ℝ) < brM (partnerRegOf q) qp :=
        div_pos (Nat.cast_pos.mpr (by have := (hbrM (partnerRegOf q).1 (partnerRegOf q).isLt qp hqp.2.2.1).1; omega)) (by norm_num)
      have hmul1 : brM r q * bt_o_hi q * ErrFQ qp ≤ ((akh : ℝ) / 10000) * bt_o_hi q * ((errFQHiN qp : ℝ) / 1000000) := by
        have h1 : brM r q * bt_o_hi q ≤ ((akh : ℝ) / 10000) * bt_o_hi q :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hakh_ge) (by norm_num))
            (by dsimp only [bt_o_hi]; positivity)
        have hErr_nn : 0 ≤ ErrFQ qp := by
          unfold ErrFQ losF; split_ifs with h348
          · have hb_pos : (0 : ℝ) < (72 + (qp : ℝ)) / 1200 := by positivity
            have h1mb : (0 : ℝ) < 1 - (72 + (qp : ℝ)) / 1200 := by
              have : (qp : ℝ) < 348 := by exact_mod_cast h348
              linarith
            positivity
          · positivity
        exact mul_le_mul h1 herr hErr_nn (by dsimp only [bt_o_hi]; positivity)
      have hdiv := div_le_div_of_nonneg_right hmul1 hap_pos.le
      have heq : ((akh : ℝ) / 10000) * bt_o_hi q * ((errFQHiN qp : ℝ) / 1000000) / brM (partnerRegOf q) qp =
          ((akh * btBohGet btP q * errFQHiN qp : ℕ) : ℝ) /
            ((brMGet brMRowT (partnerRegOf q).1 qp * 1000000 : ℕ) : ℝ) / 1000000 := by
        have hne : (brMGet brMRowT (partnerRegOf q).1 qp : ℝ) ≠ 0 := by
          have := (hbrM (partnerRegOf q).1 (partnerRegOf q).isLt qp hqp.2.2.1).1; positivity
        dsimp only [bt_o_hi, brM]; push_cast; field_simp [hne]
      linarith
    have h1 := he1_R q hq
    have hsum_R : ((divCeilN (btBdhGet btP q * getPacked30 errQP q) 1000000 +
        divCeilN (akh * btBohGet btP q * getPacked30 errQP qp) (brMGet brMRowT (partnerRegOf q).1 qp * 1000000) : ℕ) : ℝ) / 1000000 ≤
        ((divCeilN (btBdhGet btP q * getPacked30 errQP q) 1000000 +
          foldIcc (pInfoQpm (getPacked40 pInfoP q)) (pInfoQpx (getPacked40 pInfoP q)) 0 (fun acc qp' =>
            match isPartnerN tL tR q qp' with
            | true => maxN acc (divCeilN (akh * btBohGet btP q * getPacked30 errQP qp')
                (getPacked20 (BTree.get 2 brMRowT (partnerRegN q)) qp' * 1000000))
            | false => acc) : ℕ) : ℝ) / 1000000 :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left he2_ge _) (by norm_num)
    have hadd : bt_d_hi q * ErrFQ q + brM r q * bt_o_hi q * ErrFQ qp / brM (partnerRegOf q) qp ≤
        ((divCeilN (btBdhGet btP q * getPacked30 errQP q) 1000000 +
          divCeilN (akh * btBohGet btP q * getPacked30 errQP qp) (brMGet brMRowT (partnerRegOf q).1 qp * 1000000) : ℕ) : ℝ) / 1000000 := by
      push_cast; linarith
    exact le_trans hadd hsum_R
  · intro q hq
    dsimp only [ea_f]
    have hle : (getPacked40 eaFP q : ℝ) ≤ 100000000000 := by exact_mod_cast (heaF_get q hq).2
    linarith
  · intro i hi
    dsimp only [E_a, ea_f]; rw [hea_get i hi, sumRangeN_eq]
    have hcl := le_divCeilN (∑ sk ∈ Finset.range 6, getPacked40 eaFP (6 * i + sk)) (by norm_num : 0 < 1200)
    have hcl' := div_le_div_of_nonneg_right hcl (by norm_num : (0 : ℝ) ≤ 1000000)
    rw [Nat.cast_sum] at hcl'
    rw [Finset.mul_sum]
    have heq : (∑ sk ∈ Finset.range 6, (getPacked40 eaFP (6 * i + sk) : ℝ)) / 1200 / 1000000 =
        ∑ sk ∈ Finset.range 6, (1 / 1200 : ℝ) * ((getPacked40 eaFP (6 * i + sk) : ℝ) / 1000000) := by
      rw [Finset.sum_div, Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
    linarith

private lemma packBTot_lt_aux (a c : ℕ) (hc : c ≤ 1) :
    minN a 1000000000000 + (c <<< 42) < 2 ^ 44 := by
  have hcap : (1000000000000 : ℕ) < 2 ^ 42 := by norm_num
  exact pack_step_lt (s := 42) (t := 2) (pack_min_lt hcap) (by omega)

lemma packBTotVal_lt (RRowT : BTree ℕ) (urC2P uraP eaP evP i : ℕ) :
    packBTotVal RRowT urC2P uraP eaP evP i < 2 ^ 44 := by
  unfold packBTotVal
  exact packBTot_lt_aux _ _ (by split <;> omega)

private def bTotStep (rRow uraP eaP : ℕ) :
    (ℕ × ℕ × ℕ × ℕ × ℕ × Bool) → ℕ → (ℕ × ℕ × ℕ × ℕ × ℕ × Bool) :=
  fun (lp, ln, hp, hn, re, ok) u =>
    let r_sh := getPacked18 rRow u
    let ul := uraLoGet uraP u
    let uh := uraHiGet uraP u
    let oku := uraOkGet uraP u
    match Nat.ble 50000 r_sh with
    | true =>
      let rm := r_sh - 50000
      (lp + rm * ul, ln + rm * OFF_UR,
       hp + rm * uh, hn + rm * OFF_UR,
       re + rm * getPacked40 eaP u, ok && oku)
    | false =>
      let rm := 50000 - r_sh
      (lp + rm * OFF_UR, ln + rm * uh,
       hp + rm * OFF_UR, hn + rm * ul,
       re + rm * getPacked40 eaP u, ok && oku)

private def bTotBtStep (urC2P i rlo1 rhi1 evi rerr : ℕ) : ℕ → ℕ → ℕ :=
  fun m sk =>
    let q := 6 * i + sk
    maxN m (maxN (absDiffN (urLoGet urC2P q + rlo1) (2 * OFF_UR))
      (absDiffN (urHiGet urC2P q + rhi1) (2 * OFF_UR)) + evi + rerr + 100)

private def bTotAcc (RRowT : BTree ℕ) (uraP eaP i : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × Bool :=
  foldRange 118 (0, 0, 0, 0, 0, true) (bTotStep (BTree.get 7 RRowT i) uraP eaP)

private def bTotBt (RRowT : BTree ℕ) (urC2P uraP eaP evP i : ℕ) : ℕ :=
  let acc := bTotAcc RRowT uraP eaP i
  let rlo := signedDivFloorSh acc.1 acc.2.1 1000
  let rhi := signedDivCeilSh acc.2.2.1 acc.2.2.2.1 1000
  let rerr := divCeilN acc.2.2.2.2.1 1000
  let evi := getPacked40 evP i
  foldRange 6 0 (bTotBtStep urC2P i rlo.1 rhi.1 evi rerr)

private lemma bTotAcc_eq (RRowT : BTree ℕ) (uraP eaP i : ℕ) :
    bTotAcc RRowT uraP eaP i =
    foldRange 118 (0, 0, 0, 0, 0, true) (bTotStep (BTree.get 7 RRowT i) uraP eaP) := rfl

private lemma bTotBt_eq (RRowT : BTree ℕ) (urC2P uraP eaP evP i : ℕ) :
    let acc := bTotAcc RRowT uraP eaP i
    let rlo := signedDivFloorSh acc.1 acc.2.1 1000
    let rhi := signedDivCeilSh acc.2.2.1 acc.2.2.2.1 1000
    let rerr := divCeilN acc.2.2.2.2.1 1000
    let evi := getPacked40 evP i
    bTotBt RRowT urC2P uraP eaP evP i =
    foldRange 6 0 (bTotBtStep urC2P i rlo.1 rhi.1 evi rerr) := rfl

attribute [irreducible] bTotAcc bTotBt

private lemma unpack_btot_word {bt c : ℕ}
    (hok0 : Nat.beq (Nat.land ((minN bt 1000000000000 + (c <<< 42)) >>> 42) 1) 1 = true)
    (hc : c ≤ 1) :
    c = 1 ∧ Nat.land (minN bt 1000000000000 + (c <<< 42)) MASK42 = minN bt 1000000000000 := by
  have hlo42 : minN bt 1000000000000 < 2 ^ 42 := by rw [minN_eq]; omega
  rw [bitfield_hi hlo42] at hok0
  have hc1 : c = 1 := by
    have : c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl
    · simp at hok0
    · rfl
  refine ⟨hc1, ?_⟩
  unfold MASK42; rw [bitfield_lo hlo42]

private lemma packBTotVal_unpack (RRowT : BTree ℕ) (urC2P uraP eaP evP i : ℕ)
    (hok0 : Nat.beq (Nat.land ((packBTotVal RRowT urC2P uraP eaP evP i) >>> 42) 1) 1 = true) :
    Nat.land (packBTotVal RRowT urC2P uraP eaP evP i) MASK42 = bTotBt RRowT urC2P uraP eaP evP i ∧
    (bTotAcc RRowT uraP eaP i).2.2.2.2.2 = true ∧
    (signedDivFloorSh (bTotAcc RRowT uraP eaP i).1 (bTotAcc RRowT uraP eaP i).2.1 1000).2 = true ∧
    (signedDivCeilSh (bTotAcc RRowT uraP eaP i).2.2.1 (bTotAcc RRowT uraP eaP i).2.2.2.1 1000).2 = true ∧
    bTotBt RRowT urC2P uraP eaP evP i ≤ 1000000000000 := by
  unfold packBTotVal at hok0 ⊢
  dsimp only at hok0 ⊢
  have h1 : ∀ (f1 f2 : (ℕ × ℕ × ℕ × ℕ × ℕ × Bool) → ℕ → (ℕ × ℕ × ℕ × ℕ × ℕ × Bool)),
      (∀ x u, f1 x u = f2 x u) →
      foldRange 118 (0, 0, 0, 0, 0, true) f1 = foldRange 118 (0, 0, 0, 0, 0, true) f2 :=
    fun _ _ h => congrArg _ (funext fun x => funext fun u => h x u)
  rw [h1 _ (bTotStep (BTree.get 7 RRowT i) uraP eaP) (fun ⟨lp, ln, hp, hn, re, ok⟩ u => by
    dsimp only [bTotStep]
    cases Nat.ble 50000 (getPacked18 (BTree.get 7 RRowT i) u) <;> rfl)] at hok0 ⊢
  rw [← bTotAcc_eq RRowT uraP eaP i] at hok0 ⊢
  have h2 : ∀ (g1 g2 : ℕ → ℕ → ℕ), (∀ m sk, g1 m sk = g2 m sk) →
      foldRange 6 0 g1 = foldRange 6 0 g2 :=
    fun _ _ h => congrArg _ (funext fun m => funext fun sk => h m sk)
  set acc := bTotAcc RRowT uraP eaP i
  set rlo := signedDivFloorSh acc.1 acc.2.1 1000
  set rhi := signedDivCeilSh acc.2.2.1 acc.2.2.2.1 1000
  set rerr := divCeilN acc.2.2.2.2.1 1000
  set evi := getPacked40 evP i
  have hbt_eq : foldRange 6 0 (fun m sk =>
      maxN m (maxN (absDiffN (urLoGet urC2P (6 * i + sk) + rlo.1) (2 * OFF_UR))
        (absDiffN (urHiGet urC2P (6 * i + sk) + rhi.1) (2 * OFF_UR)) + evi + rerr + 100)) =
      bTotBt RRowT urC2P uraP eaP evP i := by
    rw [bTotBt_eq]
    exact h2 _ _ (fun _ _ => rfl)
  rw [hbt_eq] at hok0 ⊢
  rcases unpack_btot_word hok0 (by split <;> omega) with ⟨hc1, hval⟩
  have hokF : (acc.2.2.2.2.2 && rlo.2 && rhi.2 &&
      Nat.ble (bTotBt RRowT urC2P uraP eaP evP i) 1000000000000) = true := by
    split at hc1
    · rename_i heq; exact heq
    · omega
  simp only [Bool.and_eq_true, Nat.ble_eq] at hokF
  rcases hokF with ⟨⟨⟨hokU, hokL⟩, hokH⟩, hcap⟩
  refine ⟨?_, hokU, hokL, hokH, hcap⟩
  rw [hval, minN_eq, min_eq_left hcap]

lemma uraOk_of_bTotOk {RRowT : BTree ℕ} {urC2P uraP eaP evP : ℕ}
    (hok : ∀ i < 118, bTotOkGet (mkBTotP RRowT urC2P uraP eaP evP) i = true) :
    ∀ u < 118, uraOkGet uraP u = true := by
  set bTotP := mkBTotP RRowT urC2P uraP eaP evP
  have hok0 := hok 0 (by omega)
  have hlane : lane 44 bTotP 0 = packBTotVal RRowT urC2P uraP eaP evP 0 := by
    dsimp only [bTotP, mkBTotP]
    rw [lane_packStrictDC 44 118 _ 7 (by norm_num) (fun k _ => packBTotVal_lt _ _ _ _ _ k) 0,
      ite_eq_left (by omega)]
  have h2 : Nat.land (bTotP >>> (44 * 0 + 42)) 1 = Nat.land ((lane 44 bTotP 0) >>> 42) 1 := by
    apply Nat.eq_of_testBit_eq; intro b
    simp only [testBit_land, Nat.testBit_shiftRight, lane_testBit]
    cases b with
    | zero => simp [show 42 + 0 < 44 by omega]
    | succ b' =>
      simp [Nat.testBit_lt_two_pow (show (1 : ℕ) < 2 ^ (b' + 1) from Nat.one_lt_two_pow (by omega))]
  unfold bTotOkGet at hok0
  rw [h2, hlane] at hok0
  set rRow := BTree.get 7 RRowT 0
  have hok_acc : (foldRange 118 (0, 0, 0, 0, 0, true) (bTotStep rRow uraP eaP)).2.2.2.2.2 = true := by
    have h := (packBTotVal_unpack RRowT urC2P uraP eaP evP 0 hok0).2.1
    rwa [bTotAcc_eq] at h
  have hind := foldRange_ind
    (P := fun k st => st.2.2.2.2.2 = true → ∀ u < k, uraOkGet uraP u = true)
    118 (0, 0, 0, 0, 0, true) (bTotStep rRow uraP eaP)
    (fun _ _ hu => by omega)
    (fun u st _ ih hok' v hv => by
      dsimp only [bTotStep] at hok'
      cases hge : Nat.ble 50000 (getPacked18 rRow u) <;> rw [hge] at hok' <;>
        dsimp only at hok' <;> simp only [Bool.and_eq_true] at hok'
      · by_cases hvu : v = u
        · subst hvu; exact hok'.2
        · exact ih hok'.1 v (by omega)
      · by_cases hvu : v = u
        · subst hvu; exact hok'.2
        · exact ih hok'.1 v (by omega))
  exact hind hok_acc

lemma bTot_bounds_of_ok {RRowT : BTree ℕ} {urC2P uraP eaP evP : ℕ}
    (hur_le : ∀ q < 708, urLoGet urC2P q ≤ urHiGet urC2P q)
    (hura_le : ∀ u < 118, uraLoGet uraP u ≤ uraHiGet uraP u)
    (hok : ∀ i < 118, bTotOkGet (mkBTotP RRowT urC2P uraP eaP evP) i = true) :
    let bTotP := mkBTotP RRowT urC2P uraP eaP evP
    let R_mat : ℕ → ℕ → ℝ := fun i u => (((getPacked18 (BTree.get 7 RRowT i) u : ℕ) : ℝ) - 50000) / 1000
    let ur_lo : ℕ → ℝ := fun q => (((urLoGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
    let ur_hi : ℕ → ℝ := fun q => (((urHiGet urC2P q : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
    let ura_lo : ℕ → ℝ := fun u => (((uraLoGet uraP u : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
    let ura_hi : ℕ → ℝ := fun u => (((uraHiGet uraP u : ℕ) : ℝ) - (OFF_UR : ℝ)) / 1000000
    let E_a : ℕ → ℝ := fun u => (getPacked40 eaP u : ℝ) / 1000000
    let E_v : ℕ → ℝ := fun i => (getPacked40 evP i : ℝ) / 1000000
    let b_tot : ℕ → ℝ := fun i => (bTotValGet bTotP i : ℝ) / 1000000
    (∀ u < 118, uraOkGet uraP u = true) ∧
    (∀ i < 118, ∀ sk < 6,
      let r_lo := ∑ u ∈ Finset.range 118, min (R_mat i u * ura_lo u) (R_mat i u * ura_hi u)
      let r_hi := ∑ u ∈ Finset.range 118, max (R_mat i u * ura_lo u) (R_mat i u * ura_hi u)
      let r_err := ∑ u ∈ Finset.range 118, |R_mat i u| * E_a u
      max |ur_lo (6 * i + sk) + r_lo| |ur_hi (6 * i + sk) + r_hi| + E_v i + r_err + 1 / 10000 ≤ b_tot i) := by
  intro bTotP R_mat ur_lo ur_hi ura_lo ura_hi E_a E_v b_tot
  have hunpack : ∀ i < 118,
      let w := packBTotVal RRowT urC2P uraP eaP evP i
      bTotValGet bTotP i = Nat.land w MASK42 ∧ Nat.beq (Nat.land (w >>> 42) 1) 1 = true := by
    intro i hi
    have hlane : lane 44 bTotP i = packBTotVal RRowT urC2P uraP eaP evP i := by
      dsimp only [bTotP, mkBTotP]
      rw [lane_packStrictDC 44 118 _ 7 (by norm_num) (fun k _ => packBTotVal_lt _ _ _ _ _ k) i, ite_eq_left hi]
    have h1 : Nat.land (bTotP >>> (44 * i)) MASK42 = Nat.land (lane 44 bTotP i) MASK42 := by
      apply Nat.eq_of_testBit_eq; intro b
      simp only [testBit_land, Nat.testBit_shiftRight, lane_testBit]
      by_cases hb : b < 42
      · simp [show b < 44 by omega]
      · have hM0 : MASK42.testBit b = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by unfold MASK42; simp only [Nat.shiftLeft_eq]; norm_num : MASK42 < 2 ^ 42)
          (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hM0]
    have h2 : Nat.land (bTotP >>> (44 * i + 42)) 1 = Nat.land ((lane 44 bTotP i) >>> 42) 1 := by
      apply Nat.eq_of_testBit_eq; intro b
      simp only [testBit_land, Nat.testBit_shiftRight, lane_testBit]
      cases b with
      | zero => simp [show 42 + 0 < 44 by omega]
      | succ b' => simp [Nat.testBit_lt_two_pow (show (1 : ℕ) < 2 ^ (b' + 1) from Nat.one_lt_two_pow (by omega))]
    have hoki := hok i hi
    unfold bTotOkGet at hoki
    unfold bTotValGet
    rw [h1, hlane]; rw [h2, hlane] at hoki
    exact ⟨rfl, hoki⟩
  have hrow_spec : ∀ i < 118,
      (∀ u < 118, uraOkGet uraP u = true) ∧
      (∀ sk < 6,
        let r_lo := ∑ u ∈ Finset.range 118, min (R_mat i u * ura_lo u) (R_mat i u * ura_hi u)
        let r_hi := ∑ u ∈ Finset.range 118, max (R_mat i u * ura_lo u) (R_mat i u * ura_hi u)
        let r_err := ∑ u ∈ Finset.range 118, |R_mat i u| * E_a u
        max |ur_lo (6 * i + sk) + r_lo| |ur_hi (6 * i + sk) + r_hi| + E_v i + r_err + 1 / 10000 ≤ b_tot i) := by
    intro i hi
    rcases hunpack i hi with ⟨hval, hok_w⟩
    set rRow := BTree.get 7 RRowT i
    set acc := bTotAcc RRowT uraP eaP i
    set rlo := signedDivFloorSh acc.1 acc.2.1 1000
    set rhi := signedDivCeilSh acc.2.2.1 acc.2.2.2.1 1000
    set rerr := divCeilN acc.2.2.2.2.1 1000
    set evi := getPacked40 evP i
    set bt := bTotBt RRowT urC2P uraP eaP evP i
    rcases packBTotVal_unpack RRowT urC2P uraP eaP evP i hok_w with ⟨hbt_eq, hokU, hokL, hokH, _⟩
    replace hval : bTotValGet bTotP i = bt := hval.trans hbt_eq
    have hind := foldRange_ind
      (P := fun k st =>
        (st.2.2.2.2.2 = true → ∀ u < k, uraOkGet uraP u = true) ∧
        (st.1 : ℝ) - (st.2.1 : ℝ) = ∑ u ∈ Finset.range k, 1000000000 * min (R_mat i u * ura_lo u) (R_mat i u * ura_hi u) ∧
        (st.2.2.1 : ℝ) - (st.2.2.2.1 : ℝ) = ∑ u ∈ Finset.range k, 1000000000 * max (R_mat i u * ura_lo u) (R_mat i u * ura_hi u) ∧
        (st.2.2.2.2.1 : ℝ) = ∑ u ∈ Finset.range k, 1000000000 * (|R_mat i u| * E_a u))
      118 (0, 0, 0, 0, 0, true) (bTotStep rRow uraP eaP)
      ⟨fun _ _ hu => by omega, by simp, by simp, by simp⟩
      (fun u st hu ⟨ih_ok, ih_lo, ih_hi, ih_err⟩ => by
        dsimp only [bTotStep]
        have hul_le : ura_lo u ≤ ura_hi u := by
          dsimp only [ura_lo, ura_hi]
          have : (uraLoGet uraP u : ℝ) ≤ (uraHiGet uraP u : ℝ) := by exact_mod_cast hura_le u hu
          linarith
        cases hge : Nat.ble 50000 (getPacked18 rRow u) with
        | true =>
          have h50 : 50000 ≤ getPacked18 rRow u := Nat.le_of_ble_eq_true hge
          have hR_eq : R_mat i u = ((getPacked18 rRow u - 50000 : ℕ) : ℝ) / 1000 := by
            rw [Nat.cast_sub h50]; dsimp only [R_mat, rRow]; push_cast; rfl
          have hR_nn : 0 ≤ R_mat i u := by
            rw [hR_eq]; exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
          have hmin : min (R_mat i u * ura_lo u) (R_mat i u * ura_hi u) = R_mat i u * ura_lo u :=
            min_eq_left (mul_le_mul_of_nonneg_left hul_le hR_nn)
          have hmax : max (R_mat i u * ura_lo u) (R_mat i u * ura_hi u) = R_mat i u * ura_hi u :=
            max_eq_right (mul_le_mul_of_nonneg_left hul_le hR_nn)
          have habs : |R_mat i u| = R_mat i u := abs_of_nonneg hR_nn
          refine ⟨fun hok' v hv => ?_, ?_, ?_, ?_⟩
          · simp only [Bool.and_eq_true] at hok'
            by_cases hvu : v = u
            · subst hvu; exact hok'.2
            · exact ih_ok hok'.1 v (by omega)
          · rw [Finset.sum_range_succ, ← ih_lo, hmin, hR_eq]
            dsimp only [ura_lo]; push_cast; ring
          · rw [Finset.sum_range_succ, ← ih_hi, hmax, hR_eq]
            dsimp only [ura_hi]; push_cast; ring
          · rw [Finset.sum_range_succ, ← ih_err, habs, hR_eq]
            dsimp only [E_a]; push_cast; ring
        | false =>
          have h50 : getPacked18 rRow u < 50000 := lt_of_ble_eq_false hge
          have hR_eq : R_mat i u = -(((50000 - getPacked18 rRow u : ℕ) : ℝ) / 1000) := by
            rw [Nat.cast_sub h50.le]; dsimp only [R_mat, rRow]; push_cast; ring
          have hR_np : R_mat i u ≤ 0 := by
            rw [hR_eq]; linarith [div_nonneg (Nat.cast_nonneg (50000 - getPacked18 rRow u)) (by norm_num : (0 : ℝ) ≤ 1000)]
          have hmin : min (R_mat i u * ura_lo u) (R_mat i u * ura_hi u) = R_mat i u * ura_hi u :=
            min_eq_right (mul_le_mul_of_nonpos_left hul_le hR_np)
          have hmax : max (R_mat i u * ura_lo u) (R_mat i u * ura_hi u) = R_mat i u * ura_lo u :=
            max_eq_left (mul_le_mul_of_nonpos_left hul_le hR_np)
          have habs : |R_mat i u| = ((50000 - getPacked18 rRow u : ℕ) : ℝ) / 1000 := by
            rw [abs_of_nonpos hR_np, hR_eq, neg_neg]
          refine ⟨fun hok' v hv => ?_, ?_, ?_, ?_⟩
          · simp only [Bool.and_eq_true] at hok'
            by_cases hvu : v = u
            · subst hvu; exact hok'.2
            · exact ih_ok hok'.1 v (by omega)
          · rw [Finset.sum_range_succ, ← ih_lo, hmin, hR_eq]
            dsimp only [ura_hi]; push_cast; ring
          · rw [Finset.sum_range_succ, ← ih_hi, hmax, hR_eq]
            dsimp only [ura_lo]; push_cast; ring
          · rw [Finset.sum_range_succ, ← ih_err, habs]
            dsimp only [E_a]; push_cast; ring)
    have hacc_eq : acc = foldRange 118 (0, 0, 0, 0, 0, true) (bTotStep rRow uraP eaP) :=
      bTotAcc_eq RRowT uraP eaP i
    rw [← hacc_eq] at hind
    refine ⟨hind.1 hokU, fun sk hsk => ?_⟩
    intro r_lo r_hi r_err
    have hrlo_le : (((rlo.1 : ℝ) - (OFF_UR : ℝ)) / 1000000) ≤ r_lo := by
      have hfl := signedDivFloorSh_sound (by norm_num : 0 < 1000) hokL
      have hfl' := div_le_div_of_nonneg_right hfl (by norm_num : (0 : ℝ) ≤ 1000000)
      have heq : ((acc.1 : ℝ) - (acc.2.1 : ℝ)) / 1000 / 1000000 = r_lo := by
        rw [hind.2.1, ← Finset.mul_sum]; dsimp only [r_lo]; ring
      linarith
    have hrhi_ge : r_hi ≤ (((rhi.1 : ℝ) - (OFF_UR : ℝ)) / 1000000) := by
      have hcl := signedDivCeilSh_sound (by norm_num : 0 < 1000) hokH
      have hcl' := div_le_div_of_nonneg_right hcl (by norm_num : (0 : ℝ) ≤ 1000000)
      have heq : ((acc.2.2.1 : ℝ) - (acc.2.2.2.1 : ℝ)) / 1000 / 1000000 = r_hi := by
        rw [hind.2.2.1, ← Finset.mul_sum]; dsimp only [r_hi]; ring
      linarith
    have hrerr_le : r_err ≤ (rerr : ℝ) / 1000000 := by
      have hcl := le_divCeilN acc.2.2.2.2.1 (by norm_num : 0 < 1000)
      have hcl' := div_le_div_of_nonneg_right hcl (by norm_num : (0 : ℝ) ≤ 1000000)
      have heq : (acc.2.2.2.2.1 : ℝ) / 1000 / 1000000 = r_err := by
        rw [hind.2.2.2, ← Finset.mul_sum]; dsimp only [r_err]; ring
      linarith
    set q := 6 * i + sk
    have hq708 : q < 708 := by omega
    have hbt_ge : maxN (absDiffN (urLoGet urC2P q + rlo.1) (2 * OFF_UR))
        (absDiffN (urHiGet urC2P q + rhi.1) (2 * OFF_UR)) + evi + rerr + 100 ≤ bt := by
      dsimp only [bt]
      rw [bTotBt_eq]
      exact foldRange_ind
        (P := fun idx m => sk < idx →
          maxN (absDiffN (urLoGet urC2P q + rlo.1) (2 * OFF_UR))
            (absDiffN (urHiGet urC2P q + rhi.1) (2 * OFF_UR)) + evi + rerr + 100 ≤ m)
        6 0 (bTotBtStep urC2P i rlo.1 rhi.1 evi rerr) (fun h => by omega)
        (fun idx m _ ih hlt => by
          dsimp only [bTotBtStep]; rw [maxN_eq m]
          by_cases heq : sk = idx
          · subst heq; exact le_max_right _ _
          · exact le_trans (ih (by omega)) (le_max_left _ _)) hsk
    have hbt_R : ((maxN (absDiffN (urLoGet urC2P q + rlo.1) (2 * OFF_UR))
        (absDiffN (urHiGet urC2P q + rhi.1) (2 * OFF_UR)) + evi + rerr + 100 : ℕ) : ℝ) / 1000000 ≤ b_tot i := by
      dsimp only [b_tot]; rw [hval]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hbt_ge) (by norm_num)
    set a := ur_lo q + ((rlo.1 : ℝ) - (OFF_UR : ℝ)) / 1000000
    set b := ur_hi q + ((rhi.1 : ℝ) - (OFF_UR : ℝ)) / 1000000
    have hax : a ≤ ur_lo q + r_lo := by dsimp only [a]; linarith
    have hxy : ur_lo q + r_lo ≤ ur_hi q + r_hi := by
      have hur : ur_lo q ≤ ur_hi q := by
        dsimp only [ur_lo, ur_hi]
        have : (urLoGet urC2P q : ℝ) ≤ (urHiGet urC2P q : ℝ) := by exact_mod_cast hur_le q hq708
        linarith
      have hrlh : r_lo ≤ r_hi := Finset.sum_le_sum fun u _ => le_trans (min_le_left _ _) (le_max_left _ _)
      linarith
    have hyb : ur_hi q + r_hi ≤ b := by dsimp only [b]; linarith
    have hmax_ab : max |ur_lo q + r_lo| |ur_hi q + r_hi| ≤ max |a| |b| := by
      apply max_le
      · rw [abs_le]; constructor
        · have : -|a| ≤ a := neg_abs_le a
          have : |a| ≤ max |a| |b| := le_max_left _ _
          linarith
        · have : b ≤ |b| := le_abs_self b
          have : |b| ≤ max |a| |b| := le_max_right _ _
          linarith
      · rw [abs_le]; constructor
        · have : -|a| ≤ a := neg_abs_le a
          have : |a| ≤ max |a| |b| := le_max_left _ _
          linarith
        · have : b ≤ |b| := le_abs_self b
          have : |b| ≤ max |a| |b| := le_max_right _ _
          linarith
    have ha_eq : |a| = (absDiffN (urLoGet urC2P q + rlo.1) (2 * OFF_UR) : ℝ) / 1000000 := by
      rw [absDiffN_real]; dsimp only [a, ur_lo]
      have : (((urLoGet urC2P q : ℝ) - (OFF_UR : ℝ)) / 1000000 + ((rlo.1 : ℝ) - (OFF_UR : ℝ)) / 1000000) =
          (((urLoGet urC2P q + rlo.1 : ℕ) : ℝ) - ((2 * OFF_UR : ℕ) : ℝ)) / 1000000 := by push_cast; ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
    have hb_eq : |b| = (absDiffN (urHiGet urC2P q + rhi.1) (2 * OFF_UR) : ℝ) / 1000000 := by
      rw [absDiffN_real]; dsimp only [b, ur_hi]
      have : (((urHiGet urC2P q : ℝ) - (OFF_UR : ℝ)) / 1000000 + ((rhi.1 : ℝ) - (OFF_UR : ℝ)) / 1000000) =
          (((urHiGet urC2P q + rhi.1 : ℕ) : ℝ) - ((2 * OFF_UR : ℕ) : ℝ)) / 1000000 := by push_cast; ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
    have hmax_eq : max |a| |b| =
        ((maxN (absDiffN (urLoGet urC2P q + rlo.1) (2 * OFF_UR))
          (absDiffN (urHiGet urC2P q + rhi.1) (2 * OFF_UR)) : ℕ) : ℝ) / 1000000 := by
      rw [ha_eq, hb_eq, maxN_eq, Nat.cast_max]
      have hpos : (0 : ℝ) ≤ 1000000 := by norm_num
      rcases le_total (absDiffN (urLoGet urC2P q + rlo.1) (2 * OFF_UR) : ℝ)
        (absDiffN (urHiGet urC2P q + rhi.1) (2 * OFF_UR) : ℝ) with h | h
      · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hpos)]
      · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hpos)]
    push_cast at hbt_R
    dsimp only [E_v, evi] at hbt_R ⊢
    linarith
  exact ⟨(hrow_spec 0 (by omega)).1, fun i hi => (hrow_spec i hi).2⟩



end Erdos390Stage4ShellsCertCheck
