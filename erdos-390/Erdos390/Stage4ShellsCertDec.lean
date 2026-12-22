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

public import Erdos390.Stage4ShellsCertPure

set_option Elab.async false

/-!
# Stage 4.2 Decidable Micro-Shell Certificate Verifier (`Erdos390Stage4ShellsCertDec`)

Defines the compact integer certificate record `CellCert` and the purely computable,
pure-`ℕ` + strict divide-and-conquer packed + 80-bit SWAR + Kronecker-accelerated
kernel-decidable verifier `checkCell : CellCert → Bool` and cover checker
`checkCover : List CellCert → Bool`.

Certificate shard modules (`Erdos390Stage4ShellsCert1..15`) import only this module (zero
`Mathlib` import overhead) and discharge each cell via small bounded-memory range-sliced
`decide +kernel` lemmas combined propositionally by `checkCell_of_parts`.
-/

@[expose] public section

namespace Erdos390Stage4ShellsCertDec

open Erdos390Stage4ShellsCertPure

local notation "ℕ" => Nat

/-! ### Section 1: Pure-`ℕ` Combinators, Strict D&C Packing, SWAR Primitives, and `CellCert` -/

/-- Pure-`ℕ` minimum using `Nat.ble` directly (avoids typeclass projections in kernel). -/
def minN (a b : ℕ) : ℕ :=
  match Nat.ble a b with
  | true => a
  | false => b

/-- Pure-`ℕ` maximum using `Nat.ble` directly. -/
def maxN (a b : ℕ) : ℕ :=
  match Nat.ble a b with
  | true => b
  | false => a

/-- Pure-`ℕ` absolute difference `|a - b|`. -/
def absDiffN (a b : ℕ) : ℕ :=
  match Nat.ble a b with
  | true => b - a
  | false => a - b

/-- Tail-recursive universal quantifier over `[start, start + k)`. -/
def allRangeAux (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, i =>
    match p i with
    | true => allRangeAux p k (i + 1)
    | false => false

/-- Universal quantifier over `i < n`. -/
def allRange (n : ℕ) (p : ℕ → Bool) : Bool := allRangeAux p n 0

/-- Universal quantifier over `[lo, hi]` (`lo ≤ i ≤ hi`). -/
def allIcc (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  match Nat.ble lo hi with
  | true => allRangeAux p (hi + 1 - lo) lo
  | false => true

/-- Tail-recursive `ℕ` sum over `[start, start + k)`. -/
def sumRangeNAux (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, i, acc => sumRangeNAux f k (i + 1) (acc + f i)

/-- Exact `ℕ` sum `∑ i < n, f i`. -/
def sumRangeN (n : ℕ) (f : ℕ → ℕ) : ℕ := sumRangeNAux f n 0 0

/-- Tail-recursive fold over `[start, start + k)`. -/
def foldRangeAux {α : Type} (f : α → ℕ → α) : ℕ → ℕ → α → α
  | 0, _, acc => acc
  | k + 1, i, acc => foldRangeAux f k (i + 1) (f acc i)

/-- Tail-recursive fold over `i < n`. -/
def foldRange {α : Type} (n : ℕ) (init : α) (f : α → ℕ → α) : α :=
  foldRangeAux f n 0 init

/-- Tail-recursive fold over `[lo, hi]`. -/
def foldIcc {α : Type} (lo hi : ℕ) (init : α) (f : α → ℕ → α) : α :=
  match Nat.ble lo hi with
  | true => foldRangeAux f (hi + 1 - lo) lo init
  | false => init

/-- Strict `O(N log N)` divide-and-conquer bit-packer: packs `f (i0 + k)` into lane `k`
of width `W` bits for `i0 + k < n`. Because `Nat.add` and `Nat.shiftLeft` are strict kernel
primitives, every `f i` is evaluated once and memoized in a single GMP `ℕ`. -/
def packStrictDC (W n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i0 =>
    match Nat.ble (i0 + 1) n with
    | true => f i0
    | false => 0
  | d + 1, i0 =>
    let half := 1 <<< d
    let lo := packStrictDC W n f d i0
    match Nat.ble n (i0 + half) with
    | true => lo
    | false => lo + (packStrictDC W n f d (i0 + half) <<< (W * half))

/-- Reversed strict D&C bit-packer: packs `f (n - 1 - k)` into lane `k` for `k < n`. -/
def packStrictDCRev (W n : ℕ) (f : ℕ → ℕ) (d : ℕ) : ℕ :=
  packStrictDC W n (fun k => f (n - 1 - k)) d 0

/-- Bottom-up pairwise grouping for linear-time `List α → BTree α` construction in kernel. -/
def btreePair {α : Type} (defT : BTree α) : List (BTree α) → List (BTree α)
  | [] => []
  | [x] => [.node x defT]
  | x :: y :: rest => .node x y :: btreePair defT rest

/-- Iterative bottom-up `BTree` builder (`O(N)` in kernel, no `O(3^d)` pair projection blowup). -/
def btreeLevels {α : Type} : ℕ → BTree α → List (BTree α) → BTree α
  | 0, defT, [] => defT
  | 0, _, x :: _ => x
  | d + 1, defT, ts => btreeLevels d (.node defT defT) (btreePair defT ts)

/-- Fast `O(N)` list-to-`BTree` converter of depth `d` (used only on already-strict lists). -/
def btreeOfListFast {α : Type} (defv : α) (d : ℕ) (xs : List α) : BTree α :=
  btreeLevels d (.leaf defv) (xs.map .leaf)

/-- Packed bit-width masks. -/
def MASK18 : ℕ := (1 <<< 18) - 1
def MASK20 : ℕ := (1 <<< 20) - 1
def MASK24 : ℕ := (1 <<< 24) - 1
def MASK30 : ℕ := (1 <<< 30) - 1
def MASK32 : ℕ := (1 <<< 32) - 1
def MASK40 : ℕ := (1 <<< 40) - 1
def MASK42 : ℕ := (1 <<< 42) - 1
def MASK44 : ℕ := (1 <<< 44) - 1
def MASK80 : ℕ := (1 <<< 80) - 1
def MASK96 : ℕ := (1 <<< 96) - 1
def MASK480 : ℕ := (1 <<< 480) - 1
def MASK_POLY : ℕ := B_POLY - 1
def MASK12_POLY : ℕ := (1 <<< (12 * W_POLY)) - 1
def MASK_MAT : ℕ := B_MAT - 1

/-- Direct bit-packed entry getters (zero `unpackPoly` overhead). -/
def getPacked18 (v j : ℕ) : ℕ := Nat.land (v >>> (18 * j)) MASK18
def getPacked20 (v j : ℕ) : ℕ := Nat.land (v >>> (20 * j)) MASK20
def getPacked24 (v j : ℕ) : ℕ := Nat.land (v >>> (24 * j)) MASK24
def getPacked30 (v j : ℕ) : ℕ := Nat.land (v >>> (30 * j)) MASK30
def getPacked32 (v j : ℕ) : ℕ := Nat.land (v >>> (32 * j)) MASK32
def getPacked40 (v j : ℕ) : ℕ := Nat.land (v >>> (40 * j)) MASK40
def getPacked44 (v j : ℕ) : ℕ := Nat.land (v >>> (44 * j)) MASK44
def getPacked80 (v j : ℕ) : ℕ := Nat.land (v >>> (80 * j)) MASK80
def getPacked96 (v j : ℕ) : ℕ := Nat.land (v >>> (96 * j)) MASK96
def getCoeffFast (p t : ℕ) : ℕ := Nat.land (p >>> (W_POLY * t)) MASK_POLY

/-- Extract a 12-coefficient Kronecker window starting at coefficient `base`. -/
def sliceWin12 (p base : ℕ) : ℕ := Nat.land (p >>> (W_POLY * base)) MASK12_POLY

/-- Geometric-series unit mask `∑_{k < N} 2^(W * k)` computed in one GMP division. -/
def unitMask (W N : ℕ) : ℕ := ((1 <<< (W * N)) - 1) / ((1 <<< W) - 1)

/-- SWAR guard mask `∑_{k < N} 2^(W * k + W - 1)` with top bit set in each of `N` lanes. -/
def guardMask (W N : ℕ) : ℕ := (unitMask W N) <<< (W - 1)

/-- Parallel SWAR lane-wise `≤` check (`∀ k, a_k ≤ b_k` when `a_k, b_k < 2^(W - 1)` and `a` has
zeros outside the guarded lanes). -/
def swarLe (G a b : ℕ) : Bool :=
  Nat.beq (Nat.land ((G + b) - a) G) G

/-- Branchless 80-bit SWAR lane-wise `max(x, y)` using only `+`, `-`, `>>>`, `Nat.land`. -/
def swarMax80 (G x y : ℕ) : ℕ :=
  let b := Nat.land ((G + x) - y) G
  let m := b - (b >>> 79)
  Nat.land x m + (y - Nat.land y m)

/-- Branchless 80-bit SWAR lane-wise `min(x, y)` using only `+`, `-`, `>>>`, `Nat.land`. -/
def swarMin80 (G x y : ℕ) : ℕ :=
  let b := Nat.land ((G + x) - y) G
  let m := b - (b >>> 79)
  Nat.land y m + (x - Nat.land x m)

/-- Branchless 80-bit SWAR simultaneous `(max(x - y, 0), max(y - x, 0))` across all lanes. -/
def swarPosNeg80 (G x y : ℕ) : ℕ × ℕ :=
  let b := Nat.land ((G + x) - y) G
  let m := b - (b >>> 79)
  let xm := Nat.land x m
  let ym := Nat.land y m
  (xm - ym, (y - ym) - (x - xm))

/-- Bitmask with all 80 bits set in lanes `[a, min(b, 707)]`, and `0` elsewhere. -/
def rangeMask80 (a b : ℕ) : ℕ :=
  match Nat.ble a b with
  | false => 0
  | true =>
    let b' := minN b 707
    match Nat.ble a b' with
    | false => 0
    | true => ((1 <<< (80 * (b' + 1 - a))) - 1) <<< (80 * a)

/-- Precomputed SWAR constants for `checkBasic`, half-cell `H34`, and 80-bit Stage 6. -/
def U20_708 : ℕ := unitMask 20 708
def G20_708 : ℕ := guardMask 20 708
def U18_118 : ℕ := unitMask 18 118
def G18_118 : ℕ := guardMask 18 118
def SMEAR6_POLY : ℕ := unitMask W_POLY 6
def GUARD_ALL_708 : ℕ := guardMask W_POLY 708
def UNIT6_118 : ℕ := unitMask (6 * W_POLY) 118
def MASK6_118 : ℕ := UNIT6_118 * MASK_POLY
def GUARD6_118 : ℕ := UNIT6_118 <<< (W_POLY - 1)

def U80_708 : ℕ := unitMask 80 708
def G80_708 : ℕ := guardMask 80 708
def ALL708_80 : ℕ := (1 <<< (80 * 708)) - 1
def LO228_80 : ℕ := (1 <<< (80 * 228)) - 1
def HI480_80 : ℕ := ALL708_80 - LO228_80
def SMEAR6_80 : ℕ := unitMask 80 6
def U480_118 : ℕ := unitMask 480 118
def MASK6_80 : ℕ := U480_118 * MASK80
def G6_80 : ℕ := U480_118 <<< 79

/-- Exact scale-`10^6` denominators `D_S3 / 10^6` and `D_H34 / 10^6` (both divide evenly). -/
def D_S3_S6 : ℕ := 40768634880000000000000000
def D_H34_S6 : ℕ := 70778880000000000

/-- Signed-to-`ℕ` shift offsets for `res`, `ur`/`c2`/`ura`, and 80-bit scale-`10^12` Stage 6. -/
def OFF_RES : ℕ := 1000000000
def OFF_UR : ℕ := 1000000000000
def OFF_12 : ℕ := 200000000000000000
def OFF_12_VEC : ℕ := OFF_12 * U80_708
def BLO_MIN_VEC : ℕ := (OFF_12 - 1000000000000000) * U80_708
def BHI_MAX_VEC : ℕ := (OFF_12 + 1000000000000000) * U80_708
def FM_BASE_VEC : ℕ := 199950000000000000 * U80_708

/-- Integer certificate data for a single `τ`-cell `[tL_num / 6400, tR_num / 6400]`.
Matrices are bit-packed per row/column (`20` bits/entry for `brM` and `z`; `18` bits/entry
shifted by `+50000` for `F_mid` and `R_mat`; `30` bits/entry for witnessed upper-triangle
`h34Lo_cols`/`h34Hi_cols`, verified via half-cell SWAR). -/
structure CellCert where
  tL_num : ℕ
  tR_num : ℕ
  c0_num : ℕ
  al_nat : ℕ
  eta_num : ℕ
  brM_rows : List ℕ
  F_rows : List ℕ
  R_rows : List ℕ
  h34Lo_cols : List ℕ
  h34Hi_cols : List ℕ
  z_packed : ℕ

/-! ### Section 2: Pure-`ℕ` Regime / Partner Geometry and Basic Range Checks -/

/-- Pure-`ℕ` equivalent of `regMask tL tR q r`. -/
def regMaskN (tL tR q r : ℕ) : Bool :=
  match r with
  | 0 => Nat.ble (16 * (852 + q)) (3 * tR) || Nat.ble (3 * tL) (16 * (145 + q))
  | 1 => Nat.ble (16 * (492 + q) + 1) (3 * tR) &&
           (Nat.ble (3 * tL + 1) (16 * (853 + q)) || Nat.ble 345 q)
  | 2 => Nat.ble (16 * (372 + q) + 1) (3 * tR) && Nat.ble (3 * tL) (16 * (493 + q))
  | _ => Nat.ble (16 * (144 + q) + 1) (3 * tR) && Nat.ble (3 * tL) (16 * (373 + q))

/-- Pure-`ℕ` equivalent of `partnerQMin tL q`. -/
def partnerQMinN (tL q : ℕ) : ℕ :=
  let sub := 16 * (145 + q) + 1
  match Nat.ble sub (3 * tL) with
  | true => (3 * tL - sub) / 16
  | false => 0

/-- Pure-`ℕ` equivalent of `partnerQMax tR q`. -/
def partnerQMaxN (tR q : ℕ) : ℕ :=
  let sub := 16 * (144 + q) + 1
  match Nat.ble sub (3 * tR) with
  | true => minN 707 ((3 * tR - sub) / 16)
  | false => 0

/-- Pure-`ℕ` equivalent of `(partnerRegOf q).1`. -/
def partnerRegN (q : ℕ) : ℕ :=
  match Nat.ble 348 q with
  | true => 1
  | false =>
    match Nat.ble 228 q with
    | true => 2
    | false => 3

/-- Pure-`ℕ` equivalent of `isPartnerQ tL tR q qp`. -/
def isPartnerN (tL tR q qp : ℕ) : Bool :=
  Nat.ble (partnerQMinN tL q) qp && Nat.ble qp (partnerQMaxN tR q) &&
    Nat.ble (qp + 1) 708 && regMaskN tL tR qp (partnerRegN q)

/-- Pure-`ℕ` equivalent of `partnerInReg r qp`. -/
def partnerInRegN (r qp : ℕ) : Bool :=
  match r with
  | 1 => Nat.ble 348 qp
  | 2 => Nat.ble 228 qp && Nat.ble (qp + 1) 348
  | 3 => Nat.ble (qp + 1) 228
  | _ => false

/-- Pure-`ℕ` equivalent of `rstarLoS6 q m` (always nonnegative for `q < 708`, `m ≤ 2*(72+q+1)`). -/
def rstarLoN (q m : ℕ) : ℕ :=
  match Nat.ble (q + 1) 348 with
  | true => (2400 * (2400 - 2 * m) * 1000000) / (m * (2400 - m))
  | false => 2370000000 / m

/-- Pure-`ℕ` equivalent of `rstarHiS6 q m`. -/
def rstarHiN (q m : ℕ) : ℕ :=
  match Nat.ble (q + 1) 348 with
  | true => divCeilN (2400 * (2400 - 2 * m) * 1000000) (m * (2400 - m))
  | false => divCeilN 2370000000 m

/-- Pure-`ℕ` equivalent of `errFQHiS6 q`. -/
def errFQHiN (q : ℕ) : ℕ :=
  match Nat.ble (q + 1) 348 with
  | true => divCeilN ((330 * (72 + q) + 36 * (1128 - q)) * 1000000) (5 * (72 + q) * (1128 - q)) + 100
  | false => divCeilN 126000000 (5 * (72 + q)) + 100

/-- Fast packed row/column `BTree` constructors on the already-literal lists in `CellCert`. -/
def mkBrMRowT (c : CellCert) : BTree ℕ := btreeOfListFast 0 2 c.brM_rows
def mkFRowT (c : CellCert) : BTree ℕ := btreeOfListFast 0 7 c.F_rows
def mkRRowT (c : CellCert) : BTree ℕ := btreeOfListFast 0 7 c.R_rows
def mkH34LoColT (c : CellCert) : BTree ℕ := btreeOfListFast 0 7 c.h34Lo_cols
def mkH34HiColT (c : CellCert) : BTree ℕ := btreeOfListFast 0 7 c.h34Hi_cols

/-- Extract `brM[r][q]` directly from the 4-row packed `BTree`. -/
def brMGet (brMRowT : BTree ℕ) (r q : ℕ) : ℕ :=
  getPacked20 (BTree.get 2 brMRowT r) q

/-- SWAR-accelerated basic range check (`brM`, `F_mid`, `R_mat`, `z`, scalar parameters). -/
def checkBasic (c : CellCert) (brMRowT FRowT RRowT : BTree ℕ) : Bool :=
  let loBr := 1000 * U20_708
  let hiBr := 350000 * U20_708
  let hiMat := 100000 * U18_118
  let maskBr := (1 <<< (20 * 708)) - 1
  let maskMat := (1 <<< (18 * 118)) - 1
  Nat.ble 4800 c.tL_num && Nat.ble c.tL_num c.tR_num && Nat.ble c.tR_num 6408 &&
  Nat.ble (5 * c.c0_num) 1000 && Nat.ble c.al_nat 16 &&
  Nat.ble 100 c.eta_num && Nat.ble c.eta_num 950 &&
  allRange 4 (fun r =>
    let row := Nat.land (BTree.get 2 brMRowT r) maskBr
    Nat.beq (Nat.land row G20_708) 0 && swarLe G20_708 loBr row && swarLe G20_708 row hiBr) &&
  allRange 118 (fun i =>
    let frow := Nat.land (BTree.get 7 FRowT i) maskMat
    let rrow := Nat.land (BTree.get 7 RRowT i) maskMat
    Nat.beq (Nat.land frow G18_118) 0 && swarLe G18_118 frow hiMat &&
    Nat.beq (Nat.land rrow G18_118) 0 && swarLe G18_118 rrow hiMat) &&
  allRange 118 (fun i =>
    let zv := getPacked20 c.z_packed i
    Nat.ble 10000 zv && Nat.ble zv 1000000)

/-- Regime-enveloped lower bound `a_lo[q]` (scale `10^4`). -/
def aLoVal (tL tR : ℕ) (r0 r1 r2 r3 : ℕ) (q : ℕ) : ℕ :=
  let sh := 20 * q
  let v0 := match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> sh) MASK20 | false => 350001
  let v1 := match regMaskN tL tR q 1 with | true => minN v0 (Nat.land (r1 >>> sh) MASK20) | false => v0
  let v2 := match regMaskN tL tR q 2 with | true => minN v1 (Nat.land (r2 >>> sh) MASK20) | false => v1
  match regMaskN tL tR q 3 with | true => minN v2 (Nat.land (r3 >>> sh) MASK20) | false => v2

/-- Regime-enveloped upper bound `a_hi[q]` (scale `10^4`). -/
def aHiVal (tL tR : ℕ) (r0 r1 r2 r3 : ℕ) (q : ℕ) : ℕ :=
  let sh := 20 * q
  let v0 := match regMaskN tL tR q 0 with | true => Nat.land (r0 >>> sh) MASK20 | false => 0
  let v1 := match regMaskN tL tR q 1 with | true => maxN v0 (Nat.land (r1 >>> sh) MASK20) | false => v0
  let v2 := match regMaskN tL tR q 2 with | true => maxN v1 (Nat.land (r2 >>> sh) MASK20) | false => v1
  match regMaskN tL tR q 3 with | true => maxN v2 (Nat.land (r3 >>> sh) MASK20) | false => v2

def mkALoP (tL tR : ℕ) (brMRowT : BTree ℕ) : ℕ :=
  let r0 := BTree.get 2 brMRowT 0
  let r1 := BTree.get 2 brMRowT 1
  let r2 := BTree.get 2 brMRowT 2
  let r3 := BTree.get 2 brMRowT 3
  packStrictDC 20 708 (aLoVal tL tR r0 r1 r2 r3) 10 0

def mkAHiP (tL tR : ℕ) (brMRowT : BTree ℕ) : ℕ :=
  let r0 := BTree.get 2 brMRowT 0
  let r1 := BTree.get 2 brMRowT 1
  let r2 := BTree.get 2 brMRowT 2
  let r3 := BTree.get 2 brMRowT 3
  packStrictDC 20 708 (aHiVal tL tR r0 r1 r2 r3) 10 0

def checkABounds (aLoP aHiP : ℕ) : Bool :=
  let loA := 1000 * U20_708
  let hiA := 350000 * U20_708
  Nat.beq (Nat.land aLoP G20_708) 0 && Nat.beq (Nat.land aHiP G20_708) 0 &&
  swarLe G20_708 loA aLoP && swarLe G20_708 aLoP aHiP && swarLe G20_708 aHiP hiA

/-! ### Section 3: Packed Partner Info, Windowed `S3`, Finishing Marginal, and Half-Cell SWAR `H34` -/

/-- Packed partner summary per fine bin `q` (40 bits):
bit 0 = `hasP`, bit 1 = `strictP`, bits 2..11 = `qpm`, bits 12..21 = `qpx`,
bits 22..29 = `ipm`, bits 30..37 = `ipx`, bit 38 = `spanOk` (`¬hasP ∨ ipx ≤ ipm + 1`). -/
def packPInfoVal (tL tR q : ℕ) : ℕ :=
  let sp := Nat.ble (16 * (145 + q) + 1) (3 * tL) && Nat.ble (3 * tR + 1) (16 * (852 + q))
  let qm := partnerQMinN tL q
  let qx := partnerQMaxN tR q
  let rk := partnerRegN q
  let (found, mn, mx) := foldIcc qm qx (false, 708, 0) fun (fnd, lo, hi) qp =>
    match Nat.ble (qp + 1) 708 && regMaskN tL tR qp rk with
    | true =>
      match fnd with
      | true => (true, minN lo qp, maxN hi qp)
      | false => (true, qp, qp)
    | false => (fnd, lo, hi)
  let hp := Nat.ble (16 * (144 + q) + 1) (3 * tR) &&
    (Nat.ble (3 * tL + 1) (16 * (853 + q)) || Nat.ble 345 q) && found
  let ipm := mn / 6
  let ipx := mx / 6
  let spanOk := !hp || (Nat.ble ipx (ipm + 1) && Nat.ble ipm ipx && Nat.ble (ipx + 1) 118)
  (match hp with | true => 1 | false => 0) +
  ((match sp with | true => 1 | false => 0) <<< 1) +
  (mn <<< 2) + (mx <<< 12) + (ipm <<< 22) + (ipx <<< 30) +
  ((match spanOk with | true => 1 | false => 0) <<< 38)

def mkPInfoP (tL tR : ℕ) : ℕ :=
  packStrictDC 40 708 (packPInfoVal tL tR) 10 0

def pInfoHasP (pw : ℕ) : Bool := Nat.beq (Nat.land pw 1) 1
def pInfoStrictP (pw : ℕ) : Bool := Nat.beq (Nat.land (pw >>> 1) 1) 1
def pInfoQpm (pw : ℕ) : ℕ := Nat.land (pw >>> 2) 1023
def pInfoQpx (pw : ℕ) : ℕ := Nat.land (pw >>> 12) 1023
def pInfoIpm (pw : ℕ) : ℕ := Nat.land (pw >>> 22) 255
def pInfoIpx (pw : ℕ) : ℕ := Nat.land (pw >>> 30) 255
def pInfoSpanOk (pw : ℕ) : Bool := Nat.beq (Nat.land (pw >>> 38) 1) 1

def checkPInfoSpan (pInfoP : ℕ) : Bool :=
  allRange 708 (fun q => pInfoSpanOk (getPacked40 pInfoP q))

/-- Windowed pure-`ℕ` unit-cell `[n, n+1]` `S3` evaluator on `[u/16, v/16]`
taking pre-sliced 12-coefficient Kronecker windows `w2, w3, w4` at bases `b2, b3, b4`. -/
def evalS3WinCell (w2 w3 w4 b2 b3 b4 n u v : ℕ) : ℕ × ℕ :=
  let su := u - 16 * n
  let sv := v - 16 * n
  let du := 16 - su
  let dv := 16 - sv
  let dv_u := v - u
  let dv2 := dv_u * dv_u
  let c20 := match Nat.ble 145 n && Nat.ble (n + 1) 1145 with
    | true => getCoeffFast w2 (n - 145 - b2) | false => 0
  let c21 := match Nat.ble 144 n && Nat.ble (n + 1) 1144 with
    | true => getCoeffFast w2 (n - 144 - b2) | false => 0
  let fu2 := (c20 * du + c21 * su) * C2_MUL_S3
  let fv2 := (c20 * dv + c21 * sv) * C2_MUL_S3
  let c30 := match Nat.ble 218 n && Nat.ble (n + 1) 1218 with
    | true => getCoeffFast w3 (n - 218 - b3) | false => 0
  let c31 := match Nat.ble 217 n && Nat.ble (n + 1) 1217 with
    | true => getCoeffFast w3 (n - 217 - b3) | false => 0
  let c32 := match Nat.ble 216 n && Nat.ble (n + 1) 1216 with
    | true => getCoeffFast w3 (n - 216 - b3) | false => 0
  let fu3 := (c30 * du * du + c31 * (256 + 2 * su * du) + c32 * su * su) * (4 * C3_MUL_S3)
  let fv3 := (c30 * dv * dv + c31 * (256 + 2 * sv * dv) + c32 * sv * sv) * (4 * C3_MUL_S3)
  let d3 := absDiffN (c30 + c32) (2 * c31)
  let err3 := d3 * dv2 * C3_MUL_S3
  let c40 := match Nat.ble 291 n && Nat.ble (n + 1) 1291 with
    | true => getCoeffFast w4 (n - 291 - b4) | false => 0
  let c41 := match Nat.ble 290 n && Nat.ble (n + 1) 1290 with
    | true => getCoeffFast w4 (n - 290 - b4) | false => 0
  let c42 := match Nat.ble 289 n && Nat.ble (n + 1) 1289 with
    | true => getCoeffFast w4 (n - 289 - b4) | false => 0
  let c43 := match Nat.ble 288 n && Nat.ble (n + 1) 1288 with
    | true => getCoeffFast w4 (n - 288 - b4) | false => 0
  let su2 := su * su
  let su3 := su2 * su
  let sv2 := sv * sv
  let sv3 := sv2 * sv
  let fu4 := (c40 * du * du * du + c41 * (3 * su3 + 16384 - 96 * su2) +
    c42 * (4096 + 768 * su + 48 * su2 - 3 * su3) + c43 * su3) * 4
  let fv4 := (c40 * dv * dv * dv + c41 * (3 * sv3 + 16384 - 96 * sv2) +
    c42 * (4096 + 768 * sv + 48 * sv2 - 3 * sv3) + c43 * sv3) * 4
  let d4 := maxN (absDiffN (c40 + c42) (2 * c41)) (absDiffN (c41 + c43) (2 * c42))
  let err4 := 48 * d4 * dv2
  let fu := fu2 + fu3 + fu4
  let fv := fv2 + fv3 + fv4
  let err := err3 + err4
  ((minN fu fv - err) / D_S3_S6, divCeilN (maxN fu fv + err) D_S3_S6)

/-- Windowed sweep across integer unit cells for `S3` on `[xlo/16, xhi/16]`. -/
def evalS3WinRange (w2 w3 w4 b2 b3 b4 xlo xhi : ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, acc => acc
  | k + 1, n, (blo, bhi) =>
    let u := maxN xlo (16 * n)
    let v := minN xhi (16 * (n + 1))
    let (nlo, nhi) :=
      match Nat.ble u v with
      | true =>
        let (lo_c, hi_c) := evalS3WinCell w2 w3 w4 b2 b3 b4 n u v
        (minN blo lo_c, maxN bhi hi_c)
      | false => (blo, bhi)
    evalS3WinRange w2 w3 w4 b2 b3 b4 xlo xhi k (n + 1) (nlo, nhi)

/-- Compute packed 64-bit `(s3Lo, s3Hi)` (`s3Lo` in bits 0..31, `s3Hi` in bits 32..63) via
12-coefficient windowed `evalS3WinRange`. -/
def packS3Val (tL tR : ℕ) (pLoT pHiT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qLoT qHiT : BTree (ℕ × ℕ × ℕ)) (q : ℕ) : ℕ :=
  let xlo := 3 * tL - 16 * (73 + q)
  let xhi := 3 * tR - 16 * (72 + q)
  let n_lo := xlo / 16
  let n_hi := xhi / 16
  let b2 := n_lo - 145
  let b3 := n_lo - 218
  let b4 := n_lo - 291
  let (_, p2l, p3l, p4l) := BTree.get 10 pLoT q
  let (q2l, q3l, q4l) := BTree.get 10 qLoT (q + 1)
  let qGe228 := Nat.ble 228 q
  let w2l := (match qGe228 with | true => sliceWin12 p2l b2 | false => 0) + 2 * sliceWin12 q2l b2
  let w3l := (match qGe228 with | true => sliceWin12 p3l b3 | false => 0) + 3 * sliceWin12 q3l b3
  let w4l := (match qGe228 with | true => sliceWin12 p4l b4 | false => 0) + 4 * sliceWin12 q4l b4
  let vlo := (evalS3WinRange w2l w3l w4l b2 b3 b4 xlo xhi (n_hi + 1 - n_lo) n_lo
    (1000000000000000000, 0)).1
  let (_, p2h, p3h, p4h) := BTree.get 10 pHiT (q + 1)
  let (q2h, q3h, q4h) := BTree.get 10 qHiT q
  let w2h := (match qGe228 with | true => sliceWin12 p2h b2 | false => 0) + 2 * sliceWin12 q2h b2
  let w3h := (match qGe228 with | true => sliceWin12 p3h b3 | false => 0) + 3 * sliceWin12 q3h b3
  let w4h := (match qGe228 with | true => sliceWin12 p4h b4 | false => 0) + 4 * sliceWin12 q4h b4
  let vhi := (evalS3WinRange w2h w3h w4h b2 b3 b4 xlo xhi (n_hi + 1 - n_lo) n_lo
    (1000000000000000000, 0)).2
  let s3l := vlo - 100
  let s3h := vhi + 100
  let okWin := Nat.ble (n_hi - n_lo) 8 && Nat.ble s3l s3h && Nat.ble s3h 1000000000
  let s3lC := minN s3l 1000000000
  let s3hC := minN s3h 1000000000
  s3lC + (s3hC <<< 32) + ((match okWin with | true => 1 | false => 0) <<< 64)

def mkS3P (tL tR : ℕ) (pLoT pHiT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qLoT qHiT : BTree (ℕ × ℕ × ℕ)) : ℕ :=
  packStrictDC 66 708 (packS3Val tL tR pLoT pHiT qLoT qHiT) 10 0

def s3LoGet (s3P q : ℕ) : ℕ := Nat.land (s3P >>> (66 * q)) MASK32
def s3HiGet (s3P q : ℕ) : ℕ := Nat.land (s3P >>> (66 * q + 32)) MASK32
def s3OkGet (s3P q : ℕ) : Bool := Nat.beq (Nat.land (s3P >>> (66 * q + 64)) 1) 1

def checkS3Pos (tL tR pInfoP s3P : ℕ) : Bool :=
  allRange 708 (fun q =>
    let s3l := s3LoGet s3P q
    let pw := getPacked40 pInfoP q
    let sp := pInfoStrictP pw
    let qpm := pInfoQpm pw
    let qpx := pInfoQpx pw
    s3OkGet s3P q &&
    (sp || Nat.ble 1 s3l) &&
    allIcc qpm qpx (fun qp =>
      match isPartnerN tL tR q qp with
      | true => Nat.ble 1 (s3l + s3LoGet s3P qp)
      | false => true))

/-- Pure-`ℕ` scale-`10^4` finishing partner lower bound `m1_fin_lo[q]`. -/
def m1FinNat (tL tR : ℕ) (brMRowT : BTree ℕ) (pInfoP q : ℕ) : ℕ :=
  match Nat.ble (16 * (145 + q) + 1) (3 * tL) && Nat.ble (3 * tR + 1) (16 * (144 + 2 * q)) with
  | false => 0
  | true =>
    let pw := getPacked40 pInfoP q
    let qpm := pInfoQpm pw
    let qpx := pInfoQpx pw
    let rk := partnerRegN q
    let rkRow := BTree.get 2 brMRowT rk
    let (fnd, mn) := foldIcc qpm qpx (false, 350001) fun (fnd, acc) qp =>
      match Nat.ble (qp + 1) q && isPartnerN tL tR q qp with
      | true =>
        let v := getPacked20 rkRow qp
        match fnd with | true => (true, minN acc v) | false => (true, v)
      | false => (fnd, acc)
    match fnd with | true => mn | false => 0

def checkFinLo (tL tR eta_num : ℕ) (brMRowT : BTree ℕ) (aLoP : ℕ)
    (pLoT : BTree (ℕ × ℕ × ℕ × ℕ)) (pInfoP : ℕ) : Bool :=
  allIcc 228 707 (fun q =>
    let ylo := 3 * tL - 16 * (73 + q)
    let yhi := 3 * tR - 16 * (72 + q)
    let n_lo := ylo / 16
    let n_hi := yhi / 16
    let b2 := n_lo - 145
    let b3 := n_lo - 218
    let b4 := n_lo - 291
    let m1 := m1FinNat tL tR brMRowT pInfoP q
    let (_, p2l, p3l, p4l) := BTree.get 10 pLoT q
    let w2 := sliceWin12 p2l b2
    let w3 := sliceWin12 p3l b3
    let w4 := sliceWin12 p4l b4
    let vlo := (evalS3WinRange w2 w3 w4 b2 b3 b4 ylo yhi (n_hi + 1 - n_lo) n_lo
      (1000000000000000000, 0)).1
    let lhs := rstarHiN q (2 * (72 + q)) + errFQHiN q
    let prod := (getPacked20 aLoP q * (m1 * 100 + vlo)) / 10000
    Nat.ble (n_hi - n_lo) 8 && Nat.ble 101 prod && Nat.ble lhs ((1000 - eta_num) * (prod - 100)))

/-! #### Half-Cell SWAR `H34` Verifier -/

/-- Unpack column `j`'s off-diagonal entries `i = 0..j-1` in reverse order into stride-`6*W_POLY`
lanes, validating `0 ≤ lo ≤ hi ≤ 10^9` and `100 ≤ hi`, and return
`(ok, loVec, hiVec, diagLoEff, diagHiEff)`. -/
def packH34ColAux : ℕ → ℕ → ℕ → Bool → ℕ → ℕ → Bool × ℕ × ℕ × ℕ × ℕ
  | 0, cLo, cHi, ok, accLo, accHi =>
    let dl := Nat.land cLo MASK30
    let dh := Nat.land cHi MASK30
    let dok := ok && Nat.ble dl dh && Nat.ble 100 dh && Nat.ble dh 1000000000
    let dlEff := match Nat.beq dl 0 with | true => 0 | false => (dl + 100) * D_H34_S6
    let dhEff := (dh - 100) * D_H34_S6
    (dok, accLo, accHi, dlEff, dhEff)
  | k + 1, cLo, cHi, ok, accLo, accHi =>
    let vl := Nat.land cLo MASK30
    let vh := Nat.land cHi MASK30
    let ok' := ok && Nat.ble vl vh && Nat.ble 100 vh && Nat.ble vh 1000000000
    let vlEff := match Nat.beq vl 0 with | true => 0 | false => (vl + 100) * D_H34_S6
    let vhEff := (vh - 100) * D_H34_S6
    packH34ColAux k (cLo >>> 30) (cHi >>> 30) ok'
      ((accLo <<< (6 * W_POLY)) + vlEff)
      ((accHi <<< (6 * W_POLY)) + vhEff)

/-- Check overlapping 6-knot chunks covering `[off, last + 5]`. -/
def checkH34Chunks (fuel off last : ℕ) (chk : ℕ → Bool) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match Nat.ble last off with
    | true => chk last
    | false =>
      match chk off with
      | true => checkH34Chunks fuel' (off + 6) last chk
      | false => false

/-- Half-cell SWAR verification for a single polynomial pair `(G2, G3)` (either lower or upper)
over `count` parallel rows (stride `6` knots) covering biased half-knot range `[kLoB, kHiB]`. -/
def checkH34HalfSwar (G2 G3 : ℕ) (isHi : Bool) (count : ℕ)
    (vCol : ℕ) (kLoB kHiB : ℕ) : Bool :=
  let c2_0 := G2 <<< (865 * W_POLY)
  let c2_1 := G2 <<< (864 * W_POLY)
  let c3_0 := G3 <<< (938 * W_POLY)
  let c3_1 := G3 <<< (937 * W_POLY)
  let c3_2 := G3 <<< (936 * W_POLY)
  let F0 := c2_0 * (16 * C2_MUL_H34) + (c3_0 + c3_1) * 1024
  let Fh := (c2_0 + c2_1) * (8 * C2_MUL_H34) + (c3_0 + c3_1 * 6 + c3_2) * 256
  let F1 := F0 >>> W_POLY
  let Epos := (c3_0 + c3_2) * 64
  let Eneg := c3_1 * 128
  let F0_pN := F0 + Eneg
  let F0_pP := F0 + Epos
  let Fh_pN := Fh + Eneg
  let Fh_pP := Fh + Epos
  let F1_pN := F1 + Eneg
  let F1_pP := F1 + Epos
  let M_k := (1 <<< (6 * count * W_POLY)) - 1
  let G_k := Nat.land GUARD_ALL_708 M_k
  let vSm := vCol * SMEAR6_POLY
  let nFullLo := (kLoB + 1) / 2
  let nFullHi := (kHiB - 1) / 2
  let chkChunk : ℕ → Bool := fun off =>
    let sh := off * W_POLY
    match isHi with
    | false =>
      let Lp := vSm + Nat.land (Epos >>> sh) M_k
      let Ln := vSm + Nat.land (Eneg >>> sh) M_k
      swarLe G_k Lp (F0_pN >>> sh) && swarLe G_k Ln (F0_pP >>> sh) &&
      swarLe G_k Lp (Fh_pN >>> sh) && swarLe G_k Ln (Fh_pP >>> sh) &&
      swarLe G_k Lp (F1_pN >>> sh) && swarLe G_k Ln (F1_pP >>> sh)
    | true =>
      let Hp := vSm + (Epos >>> sh)
      let Hn := vSm + (Eneg >>> sh)
      swarLe G_k (Nat.land (F0_pP >>> sh) M_k) Hn && swarLe G_k (Nat.land (F0_pN >>> sh) M_k) Hp &&
      swarLe G_k (Nat.land (Fh_pP >>> sh) M_k) Hn && swarLe G_k (Nat.land (Fh_pN >>> sh) M_k) Hp &&
      swarLe G_k (Nat.land (F1_pP >>> sh) M_k) Hn && swarLe G_k (Nat.land (F1_pN >>> sh) M_k) Hp
  let okMain := Nat.ble (nFullLo + 5) nFullHi && checkH34Chunks 6 nFullLo (nFullHi - 5) chkChunk
  match okMain with
  | false => false
  | true =>
    let M_sp := Nat.land MASK6_118 M_k
    let G_sp := Nat.land GUARD6_118 M_k
    let okLoEdge :=
      match Nat.beq (kLoB % 2) 1 with
      | false => true
      | true =>
        let sh := (kLoB / 2) * W_POLY
        match isHi with
        | false =>
          let Lp := vCol + Nat.land (Epos >>> sh) M_sp
          let Ln := vCol + Nat.land (Eneg >>> sh) M_sp
          swarLe G_sp Lp (Fh_pN >>> sh) && swarLe G_sp Ln (Fh_pP >>> sh) &&
          swarLe G_sp Lp (F1_pN >>> sh) && swarLe G_sp Ln (F1_pP >>> sh)
        | true =>
          let Hp := vCol + (Epos >>> sh)
          let Hn := vCol + (Eneg >>> sh)
          swarLe G_sp (Nat.land (Fh_pP >>> sh) M_sp) Hn && swarLe G_sp (Nat.land (Fh_pN >>> sh) M_sp) Hp &&
          swarLe G_sp (Nat.land (F1_pP >>> sh) M_sp) Hn && swarLe G_sp (Nat.land (F1_pN >>> sh) M_sp) Hp
    match okLoEdge with
    | false => false
    | true =>
      match Nat.beq (kHiB % 2) 0 with
      | false => true
      | true =>
        let sh := (kHiB / 2) * W_POLY
        match isHi with
        | false =>
          let Lp := vCol + Nat.land (Epos >>> sh) M_sp
          let Ln := vCol + Nat.land (Eneg >>> sh) M_sp
          swarLe G_sp Lp (F0_pN >>> sh) && swarLe G_sp Ln (F0_pP >>> sh) &&
          swarLe G_sp Lp (Fh_pN >>> sh) && swarLe G_sp Ln (Fh_pP >>> sh)
        | true =>
          let Hp := vCol + (Epos >>> sh)
          let Hn := vCol + (Eneg >>> sh)
          swarLe G_sp (Nat.land (F0_pP >>> sh) M_sp) Hn && swarLe G_sp (Nat.land (F0_pN >>> sh) M_sp) Hp &&
          swarLe G_sp (Nat.land (Fh_pP >>> sh) M_sp) Hn && swarLe G_sp (Nat.land (Fh_pN >>> sh) M_sp) Hp

/-- Verify all 7,021 upper-triangle `H34` witnesses via 118-column half-cell SWAR. -/
def checkH34Swar (tL tR : ℕ) (pLoT pHiT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qLoT qHiT : BTree (ℕ × ℕ × ℕ)) (h34LoColT h34HiColT : BTree ℕ) : Bool :=
  allRange 118 (fun j =>
    let cLo := BTree.get 7 h34LoColT j
    let cHi := BTree.get 7 h34HiColT j
    let (okPack, loVec, hiVec, dlEff, dhEff) := packH34ColAux j cLo cHi true 0 0
    match okPack with
    | false => false
    | true =>
      let (_, p2l, p3l, _) := BTree.get 10 pLoT (6 * j)
      let (q2l, q3l, _) := BTree.get 10 qLoT (6 * (j + 1))
      let (_, p2h, p3h, _) := BTree.get 10 pHiT (6 * (j + 1))
      let (q2h, q3h, _) := BTree.get 10 qHiT (6 * j)
      let jGe38 := Nat.ble 38 j
      let xloD := 3 * tL + 11520 - 16 * (144 + 12 * (j + 1))
      let xhiD := 3 * tR + 11520 - 16 * (144 + 12 * j)
      let kLoD := xloD / 8
      let kHiD := (xhiD - 1) / 8
      let g2lD := q2l * 6
      let g3lD := q3l * 12
      let g2hD := (match jGe38 with | true => p2h * 6 | false => 0) + q2h * 6
      let g3hD := (match jGe38 with | true => p3h * 8 | false => 0) + q3h * 12
      let okDiag :=
        checkH34HalfSwar g2lD g3lD false 1 dlEff kLoD kHiD &&
        checkH34HalfSwar g2hD g3hD true 1 dhEff kLoD kHiD
      match okDiag with
      | false => false
      | true =>
        match Nat.beq j 0 with
        | true => true
        | false =>
          let xloL := 3 * tL + 11520 - 16 * (144 + 6 * j + 6 * (j + 1))
          let xhiL := 3 * tR + 11520 - 16 * (144 + 6 * (j - 1) + 6 * j)
          let kLoL := xloL / 8
          let kHiL := (xhiL - 1) / 8
          let g2lO := (match jGe38 with | true => p2l * 3 | false => 0) + q2l * 6
          let g3lO := (match jGe38 with | true => p3l * 4 | false => 0) + q3l * 12
          let g2hO := (match jGe38 with | true => p2h * 3 | false => 0) + q2h * 6
          let g3hO := (match jGe38 with | true => p3h * 4 | false => 0) + q3h * 12
          checkH34HalfSwar g2lO g3lO false j loVec kLoL kHiL &&
          checkH34HalfSwar g2hO g3hO true j hiVec kLoL kHiL)

/-! ### Section 4: Strictly Packed `bt`, `res`, `ur`, `c2`, `ura`, `ea_f`, `E_a`, `E_v`, `b_tot` -/

/-- Packed 128-bit `(bt_d_lo, bt_d_hi, bt_o_lo, bt_o_hi, ok)` (30 bits each + bit 120 = `ok`). -/
def packBtVal (tL tR : ℕ) (brMRowT : BTree ℕ) (aLoP aHiP pInfoP s3P q : ℕ) : ℕ :=
  let s3l := s3LoGet s3P q
  let s3h := s3HiGet s3P q
  let pw := getPacked40 pInfoP q
  let (bdl, bdh, bol, boh, dok) :=
    match pInfoHasP pw with
    | false =>
      (1000000000000 / s3h, divCeilN 1000000000000 s3l, 0, 0, Nat.ble 1 s3l)
    | true =>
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
      let denom_lo := s3l + (a2l * ul) / 1000000
      let denom_hi := s3h + divCeilN (a2h * uh) 1000000
      let bdl := 1000000000000 / denom_hi
      let bdh := divCeilN 1000000000000 denom_lo
      let bol := (((a2l * 1000000) / (s2h + akh)) * 1000000) / denom_hi
      let boh := divCeilN (divCeilN (a2h * 1000000) (s2l + akl) * 1000000) denom_lo
      (bdl, bdh, bol, boh, Nat.ble 1 denom_lo && Nat.ble 1 (s2l + akl))
  let ok := dok && Nat.ble bdl bdh && Nat.ble bdh 100000000 &&
    Nat.ble bol boh && Nat.ble boh 100000000
  minN bdl 100000000 + (minN bdh 100000000 <<< 30) +
  (minN bol 100000000 <<< 60) + (minN boh 100000000 <<< 90) +
  ((match ok with | true => 1 | false => 0) <<< 120)

def mkBtP (tL tR : ℕ) (brMRowT : BTree ℕ) (aLoP aHiP pInfoP s3P : ℕ) : ℕ :=
  packStrictDC 128 708 (packBtVal tL tR brMRowT aLoP aHiP pInfoP s3P) 10 0

def btBdlGet (btP q : ℕ) : ℕ := Nat.land (btP >>> (128 * q)) MASK30
def btBdhGet (btP q : ℕ) : ℕ := Nat.land (btP >>> (128 * q + 30)) MASK30
def btBolGet (btP q : ℕ) : ℕ := Nat.land (btP >>> (128 * q + 60)) MASK30
def btBohGet (btP q : ℕ) : ℕ := Nat.land (btP >>> (128 * q + 90)) MASK30
def btOkGet (btP q : ℕ) : Bool := Nat.beq (Nat.land (btP >>> (128 * q + 120)) 1) 1

def checkBtBounds (btP : ℕ) : Bool :=
  allRange 708 (fun q => btOkGet btP q)

/-- Packed 130-bit shifted `(res_lo, res_hi, res_avg_lo, res_avg_hi, ok)` (32 bits each + bit 128). -/
def packResVal (tL tR : ℕ) (brMRowT : BTree ℕ) (pInfoP s3P q : ℕ) : ℕ :=
  let r1_lo := rstarLoN q (2 * (73 + q))
  let r1_lo_hi := rstarHiN q (2 * (73 + q))
  let r1_hi := rstarHiN q (2 * (72 + q))
  let r1_avg_lo := rstarLoN q (2 * (72 + q) + 1)
  let r1_avg_hi := divCeilN (r1_lo_hi + r1_hi) 2
  let s3l := s3LoGet s3P q
  let s3h := s3HiGet s3P q
  let pw := getPacked40 pInfoP q
  let qpm := pInfoQpm pw
  let qpx := pInfoQpx pw
  let rk := partnerRegN q
  let rkRow := BTree.get 2 brMRowT rk
  let big := 2 * OFF_RES + 1
  let (loA, hiA, alo, ahi, ok) :=
    foldRange 4 (big, 0, big, 0, true) fun (loA, hiA, alo, ahi, ok) r =>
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
                match f with
                | true => (true, minN al av, maxN ah av)
                | false => (true, av, av)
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
  let okF := ok && Nat.ble loA hiA && Nat.ble hiA (2 * OFF_RES) &&
    Nat.ble alo ahi && Nat.ble ahi (2 * OFF_RES)
  let cap := 2 * OFF_RES
  minN loA cap + (minN hiA cap <<< 32) + (minN alo cap <<< 64) + (minN ahi cap <<< 96) +
  ((match okF with | true => 1 | false => 0) <<< 128)

def mkResP (tL tR : ℕ) (brMRowT : BTree ℕ) (pInfoP s3P : ℕ) : ℕ :=
  packStrictDC 130 708 (packResVal tL tR brMRowT pInfoP s3P) 10 0

def resLoGet (resP q : ℕ) : ℕ := Nat.land (resP >>> (130 * q)) MASK32
def resHiGet (resP q : ℕ) : ℕ := Nat.land (resP >>> (130 * q + 32)) MASK32
def resAvgLoGet (resP q : ℕ) : ℕ := Nat.land (resP >>> (130 * q + 64)) MASK32
def resAvgHiGet (resP q : ℕ) : ℕ := Nat.land (resP >>> (130 * q + 96)) MASK32
def resOkGet (resP q : ℕ) : Bool := Nat.beq (Nat.land (resP >>> (130 * q + 128)) 1) 1

def checkResBounds (resP : ℕ) : Bool :=
  allRange 708 (fun q => resOkGet resP q)

/-- Pure-`ℕ` interval enclosure of `(a * b) / d` (shifted by `+OFF_UR`). -/
def boxDivPosSh (a0 a1 b0_sh b1_sh d0 d1 : ℕ) : ℕ × ℕ × Bool :=
  let (lo_sh, okL) :=
    match Nat.ble OFF_RES b0_sh with
    | true =>
      let q := (a0 * (b0_sh - OFF_RES)) / d1
      (OFF_UR + q, Nat.ble q OFF_UR)
    | false =>
      let q := divCeilN (a1 * (OFF_RES - b0_sh)) d0
      (OFF_UR - q, Nat.ble q OFF_UR)
  let (hi_sh, okH) :=
    match Nat.ble OFF_RES b1_sh with
    | true =>
      let q := divCeilN (a1 * (b1_sh - OFF_RES)) d0
      (OFF_UR + q, Nat.ble q OFF_UR)
    | false =>
      let q := (a0 * (OFF_RES - b1_sh)) / d1
      (OFF_UR - q, Nat.ble q OFF_UR)
  (lo_sh, hi_sh, okL && okH)

/-- Pure-`ℕ` interval enclosure of `-(a * b) / d` (shifted by `+OFF_UR`). -/
def boxDivNegSh (a0 a1 b0_sh b1_sh d0 d1 : ℕ) : ℕ × ℕ × Bool :=
  let (lo_sh, okL) :=
    match Nat.ble OFF_RES b1_sh with
    | true =>
      let q := divCeilN (a1 * (b1_sh - OFF_RES)) d0
      (OFF_UR - q, Nat.ble q OFF_UR)
    | false =>
      let q := (a0 * (OFF_RES - b1_sh)) / d1
      (OFF_UR + q, Nat.ble q OFF_UR)
  let (hi_sh, okH) :=
    match Nat.ble OFF_RES b0_sh with
    | true =>
      let q := (a0 * (b0_sh - OFF_RES)) / d1
      (OFF_UR - q, Nat.ble q OFF_UR)
    | false =>
      let q := divCeilN (a1 * (OFF_RES - b0_sh)) d0
      (OFF_UR + q, Nat.ble q OFF_UR)
  (lo_sh, hi_sh, okL && okH)

/-- Packed 170-bit shifted `(ur_lo, ur_hi, c2_lo, c2_hi, ok)` (42 bits each + bit 168). -/
def packUrC2Val (tL tR : ℕ) (brMRowT : BTree ℕ) (aLoP aHiP pInfoP btP resP q : ℕ) : ℕ :=
  let bdl := btBdlGet btP q
  let bdh := btBdhGet btP q
  let bol := btBolGet btP q
  let boh := btBohGet btP q
  let rl := resLoGet resP q
  let rh := resHiGet resP q
  let al := getPacked20 aLoP q
  let ah := getPacked20 aHiP q
  let (t1l, t1h, ok1) := boxDivPosSh bdl bdh rl rh (al * 100) (ah * 100)
  let pw := getPacked40 pInfoP q
  let (url, urh, c2l, c2h, ok) :=
    match pInfoHasP pw with
    | false => (t1l, t1h, OFF_UR, OFF_UR, ok1)
    | true =>
      let sp := pInfoStrictP pw
      let qpm := pInfoQpm pw
      let qpx := pInfoQpx pw
      let rk := partnerRegN q
      let rkRow := BTree.get 2 brMRowT rk
      let (rpl, rph, apl, aph) :=
        foldIcc qpm qpx (2 * OFF_RES + 1, 0, 350001, 0) fun (rlo, rhi, alo, ahi) qp =>
          match isPartnerN tL tR q qp with
          | true =>
            let ql := resLoGet resP qp
            let qh := resHiGet resP qp
            let av := getPacked20 rkRow qp
            (minN rlo ql, maxN rhi qh, minN alo av, maxN ahi av)
          | false => (rlo, rhi, alo, ahi)
      let (t2l0, t2h0, ok2) := boxDivNegSh bol boh rpl rph (apl * 100) (aph * 100)
      let t2l := minN OFF_UR t2l0
      let t2h := maxN OFF_UR t2h0
      let okSum := Nat.ble OFF_UR (t1l + t2l) && Nat.ble (t1h + t2h) (3 * OFF_UR)
      let url := t1l + t2l - OFF_UR
      let urh := t1h + t2h - OFF_UR
      let (ak_fnd, akl_raw, akh_raw) :=
        foldIcc 1 3 (false, 350001, 0) fun (fnd, lo, hi) r =>
          match regMaskN tL tR q r with
          | true =>
            let av := brMGet brMRowT r q
            match fnd with
            | true => (true, minN lo av, maxN hi av)
            | false => (true, av, av)
          | false => (fnd, lo, hi)
      let akl := match ak_fnd with | true => akl_raw | false => al
      let akh := match ak_fnd with | true => akh_raw | false => ah
      let (c2l0, c2h0, ok3) :=
        boxDivNegSh (akl * bol) (akh * boh) rpl rph (apl * 1000000) (aph * 1000000)
      let c2l := match sp with | true => c2l0 | false => minN OFF_UR c2l0
      let c2h := match sp with | true => c2h0 | false => maxN OFF_UR c2h0
      (url, urh, c2l, c2h, ok1 && ok2 && okSum && ok3)
  let cap := 2 * OFF_UR
  let okF := ok && Nat.ble url cap && Nat.ble urh cap && Nat.ble c2l cap && Nat.ble c2h cap
  minN url cap + (minN urh cap <<< 42) + (minN c2l cap <<< 84) + (minN c2h cap <<< 126) +
  ((match okF with | true => 1 | false => 0) <<< 168)

def mkUrC2P (tL tR : ℕ) (brMRowT : BTree ℕ) (aLoP aHiP pInfoP btP resP : ℕ) : ℕ :=
  packStrictDC 170 708 (packUrC2Val tL tR brMRowT aLoP aHiP pInfoP btP resP) 10 0

def urLoGet (urC2P q : ℕ) : ℕ := Nat.land (urC2P >>> (170 * q)) MASK42
def urHiGet (urC2P q : ℕ) : ℕ := Nat.land (urC2P >>> (170 * q + 42)) MASK42
def c2LoGet (urC2P q : ℕ) : ℕ := Nat.land (urC2P >>> (170 * q + 84)) MASK42
def c2HiGet (urC2P q : ℕ) : ℕ := Nat.land (urC2P >>> (170 * q + 126)) MASK42
def urC2OkGet (urC2P q : ℕ) : Bool := Nat.beq (Nat.land (urC2P >>> (170 * q + 168)) 1) 1

def checkC2Bounds (urC2P : ℕ) : Bool :=
  allRange 708 (fun q => urC2OkGet urC2P q)

/-- Floor/ceil division of signed `pos - neg` by `d > 0`, shifted by `+OFF_UR`. -/
def signedDivFloorSh (pos neg d : ℕ) : ℕ × Bool :=
  match Nat.ble neg pos with
  | true =>
    let q := (pos - neg) / d
    (OFF_UR + q, Nat.ble q OFF_UR)
  | false =>
    let q := divCeilN (neg - pos) d
    (OFF_UR - q, Nat.ble q OFF_UR)

def signedDivCeilSh (pos neg d : ℕ) : ℕ × Bool :=
  match Nat.ble neg pos with
  | true =>
    let q := divCeilN (pos - neg) d
    (OFF_UR + q, Nat.ble q OFF_UR)
  | false =>
    let q := (neg - pos) / d
    (OFF_UR - q, Nat.ble q OFF_UR)

/-- Packed 86-bit shifted `(ura_lo, ura_hi, ok)` (42 bits each + bit 84). -/
def packUraPost (p : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let (lp, ln, hp, hn) := p
  let (ul, okL) := signedDivFloorSh lp ln 2400000000
  let (uh, okH) := signedDivCeilSh hp hn 2400000000
  let cap := 2 * OFF_UR
  let okF := okL && okH && Nat.ble ul cap && Nat.ble uh cap
  minN ul cap + (minN uh cap <<< 42) + ((match okF with | true => 1 | false => 0) <<< 84)

def packUraVal (btP resP urC2P i : ℕ) : ℕ :=
  packUraPost (foldRange 6 (0, 0, 0, 0) fun (lp, ln, hp, hn) sk =>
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
     hn + bdm2 * OFF_RES + 2000000 * OFF_UR))

def mkUraP (btP resP urC2P : ℕ) : ℕ :=
  packStrictDC 86 118 (packUraVal btP resP urC2P) 7 0

def uraLoGet (uraP u : ℕ) : ℕ := Nat.land (uraP >>> (86 * u)) MASK42
def uraHiGet (uraP u : ℕ) : ℕ := Nat.land (uraP >>> (86 * u + 42)) MASK42
def uraOkGet (uraP u : ℕ) : Bool := Nat.beq (Nat.land (uraP >>> (86 * u + 84)) 1) 1

def mkErrQP : ℕ := packStrictDC 30 708 errFQHiN 10 0

def eaFVal (tL tR : ℕ) (brMRowT : BTree ℕ) (aHiP pInfoP btP errQP q : ℕ) : ℕ :=
  let bdh := btBdhGet btP q
  let boh := btBohGet btP q
  let e1 := divCeilN (bdh * getPacked30 errQP q) 1000000
  let pw := getPacked40 pInfoP q
  match pInfoHasP pw with
  | false => e1
  | true =>
    let qpm := pInfoQpm pw
    let qpx := pInfoQpx pw
    let rk := partnerRegN q
    let rkRow := BTree.get 2 brMRowT rk
    let (ak_fnd, akh_raw) :=
      foldIcc 1 3 (false, 0) fun (fnd, hi) r =>
        match regMaskN tL tR q r with
        | true =>
          let av := brMGet brMRowT r q
          match fnd with | true => (true, maxN hi av) | false => (true, av)
        | false => (fnd, hi)
    let akh := match ak_fnd with | true => akh_raw | false => getPacked20 aHiP q
    let e2 := foldIcc qpm qpx 0 fun acc qp =>
      match isPartnerN tL tR q qp with
      | true =>
        maxN acc (divCeilN (akh * boh * getPacked30 errQP qp) (getPacked20 rkRow qp * 1000000))
      | false => acc
    e1 + e2

def mkEaFP (tL tR : ℕ) (brMRowT : BTree ℕ) (aHiP pInfoP btP errQP : ℕ) : ℕ :=
  packStrictDC 40 708 (fun q => minN (eaFVal tL tR brMRowT aHiP pInfoP btP errQP q) 100000000001) 10 0

def checkEaFBounds (eaFP : ℕ) : Bool :=
  allRange 708 (fun q => Nat.ble (getPacked40 eaFP q) 100000000000)

def mkEaP (eaFP : ℕ) : ℕ :=
  packStrictDC 40 118 (fun i =>
    divCeilN (sumRangeN 6 (fun sk => getPacked40 eaFP (6 * i + sk))) 1200) 7 0

def evVal (tL tR : ℕ) (brMRowT : BTree ℕ) (aLoP pInfoP btP errQP i : ℕ) : ℕ :=
  foldRange 6 0 fun ev sk =>
    let q := 6 * i + sk
    let bdh := btBdhGet btP q
    let boh := btBohGet btP q
    let t1 := divCeilN (bdh * getPacked30 errQP q) (getPacked20 aLoP q * 100)
    let pw := getPacked40 pInfoP q
    match pInfoHasP pw with
    | false => maxN ev t1
    | true =>
      let qpm := pInfoQpm pw
      let qpx := pInfoQpx pw
      let rk := partnerRegN q
      let rkRow := BTree.get 2 brMRowT rk
      let t2 := foldIcc qpm qpx 0 fun acc qp =>
        match isPartnerN tL tR q qp with
        | true =>
          maxN acc (divCeilN (boh * getPacked30 errQP qp) (getPacked20 rkRow qp * 100))
        | false => acc
      maxN ev (t1 + t2)

def mkEvP (tL tR : ℕ) (brMRowT : BTree ℕ) (aLoP pInfoP btP errQP : ℕ) : ℕ :=
  packStrictDC 40 118 (evVal tL tR brMRowT aLoP pInfoP btP errQP) 7 0

/-- Packed 44-bit `(b_tot_i, ok)` (`b_tot_i` in bits 0..41, `ok` in bit 42). -/
def packBTotVal (RRowT : BTree ℕ) (urC2P uraP eaP evP i : ℕ) : ℕ :=
  let rRow := BTree.get 7 RRowT i
  let (lp, ln, hp, hn, rerr_num, okU) :=
    foldRange 118 (0, 0, 0, 0, 0, true) fun (lp, ln, hp, hn, re, ok) u =>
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
  let (rlo_sh, okL) := signedDivFloorSh lp ln 1000
  let (rhi_sh, okH) := signedDivCeilSh hp hn 1000
  let rerr := divCeilN rerr_num 1000
  let evi := getPacked40 evP i
  let bt := foldRange 6 0 fun acc sk =>
    let q := 6 * i + sk
    let url := urLoGet urC2P q
    let urh := urHiGet urC2P q
    let v := maxN (absDiffN (url + rlo_sh) (2 * OFF_UR))
                  (absDiffN (urh + rhi_sh) (2 * OFF_UR)) + evi + rerr + 100
    maxN acc v
  let okF := okU && okL && okH && Nat.ble bt 1000000000000
  minN bt 1000000000000 + ((match okF with | true => 1 | false => 0) <<< 42)

def mkBTotP (RRowT : BTree ℕ) (urC2P uraP eaP evP : ℕ) : ℕ :=
  packStrictDC 44 118 (packBTotVal RRowT urC2P uraP eaP evP) 7 0

def bTotValGet (bTotP i : ℕ) : ℕ := Nat.land (bTotP >>> (44 * i)) MASK42
def bTotOkGet (bTotP i : ℕ) : Bool := Nat.beq (Nat.land (bTotP >>> (44 * i + 42)) 1) 1

/-! ### Section 5: Coarse Sums and Divide-and-Conquer Kronecker `num_r` (`Eq_abs`) -/

def mkALoSP (aLoP : ℕ) : ℕ :=
  packStrictDC 24 118 (fun i => sumRangeN 6 (fun sk => getPacked20 aLoP (6 * i + sk))) 7 0

def mkAHiSP (aHiP : ℕ) : ℕ :=
  packStrictDC 24 118 (fun i => sumRangeN 6 (fun sk => getPacked20 aHiP (6 * i + sk))) 7 0

def mkAHiZP (aHiSP z_packed : ℕ) : ℕ :=
  packStrictDC 44 118 (fun j => getPacked24 aHiSP j * getPacked20 z_packed j) 7 0

/-- Compute `num_r[i]` for all `i < 118` via Row-SWAR 64-bit AXPY (each row of `F` scaled by
`aMid2[u]` is packed at 64-bit stride in a depth-7 `BTree`, then accumulated by `BIG * small`
AXPY with `R[i, u]`), strictly packed at 96 bits per entry. -/
def mkNumRP (FRowT RRowT : BTree ℕ) (aLoSP aHiSP aHiZP : ℕ) : ℕ :=
  let aMid2P := packStrictDC 24 118 (fun u => getPacked24 aLoSP u + getPacked24 aHiSP u) 7 0
  let totA25 := 2500000000 * sumRangeN 118 (fun u => getPacked24 aMid2P u)
  let fRow64AT := BTree.ofFn (fun u =>
    match Nat.ble 118 u with
    | true => 0
    | false =>
      let fRow := BTree.get 7 FRowT u
      let f64 := packStrictDC 64 118 (fun j => getPacked18 fRow j) 7 0
      f64 * getPacked24 aMid2P u) 7 0
  let sumF64A := sumRangeN 118 (fun u => BTree.get 7 fRow64AT u)
  let SF50P := packStrictDC 80 118 (fun j =>
    50000 * Nat.land (sumF64A >>> (64 * j)) MASK_MAT) 7 0
  packStrictDC 96 118 (fun i =>
    let rowR := BTree.get 7 RRowT i
    let rowF := BTree.get 7 FRowT i
    let dotRow64 := sumRangeN 118 (fun u =>
      BTree.get 7 fRow64AT u * getPacked18 rowR u)
    let SR50 := 50000 * sumRangeN 118 (fun u => getPacked18 rowR u * getPacked24 aMid2P u)
    sumRangeN 118 (fun j =>
      let dot_nat := Nat.land (dotRow64 >>> (64 * j)) MASK_MAT
      let r_sh := getPacked18 rowR j
      let f_sh := getPacked18 rowF j
      let pos := dot_nat + totA25 + (r_sh + f_sh) * 24000000000
      let neg := SR50 + getPacked80 SF50P j + 2400000000000000
      let eq_ij := (absDiffN pos neg + 23999999) / 24000000
      eq_ij * getPacked44 aHiZP j)) 7 0

/-! ### Section 6: Full-SWAR 80-bit Stage 6 (`ModeX`), Contraction, and Exponential Cap -/

/-- 1D `h2(s)` upper-bound table (all `qz ∈ [loN, hiN]`), scale `10^4`. -/
def h2HiAllVal (tL tR aHiP s : ℕ) : ℕ :=
  let subHi := 16 * (216 + s)
  match Nat.ble subHi (3 * tR) with
  | false => 0
  | true =>
    let subLo := 16 * (218 + s)
    let loN := match Nat.ble subLo (3 * tL) with | true => (3 * tL - subLo) / 16 | false => 0
    let hiN := minN 707 ((3 * tR - subHi) / 16)
    foldIcc loN hiN 0 fun acc qz => maxN acc (getPacked20 aHiP qz)

/-- 1D `h2(s)` upper-bound table restricted to `qz ≥ 228`, scale `10^4`. -/
def h2Hi228Val (tL tR aHiP s : ℕ) : ℕ :=
  let subHi := 16 * (216 + s)
  match Nat.ble subHi (3 * tR) with
  | false => 0
  | true =>
    let subLo := 16 * (218 + s)
    let loN := maxN 228 (match Nat.ble subLo (3 * tL) with | true => (3 * tL - subLo) / 16 | false => 0)
    let hiN := minN 707 ((3 * tR - subHi) / 16)
    foldIcc loN hiN 0 fun acc qz => maxN acc (getPacked20 aHiP qz)

/-- 1D `h2(s)` lower-bound table (`min_{qz ∈ [loN, hiN]} a_lo[qz]` when interior), scale `10^4`. -/
def h2LoAllVal (tL tR aLoP s : ℕ) : ℕ :=
  let subHi := 16 * (216 + s)
  let subLo := 16 * (218 + s)
  match Nat.ble (subLo + 1) (3 * tL) && Nat.ble (3 * tR + 1) (16 * (924 + s)) && Nat.ble subHi (3 * tR) with
  | false => 0
  | true =>
    let loN := (3 * tL - subLo) / 16
    let hiN := minN 707 ((3 * tR - subHi) / 16)
    match Nat.ble loN hiN && Nat.ble (loN + 1) 708 with
    | false => 0
    | true => foldIcc loN hiN 350001 fun acc qz => minN acc (getPacked20 aLoP qz)

/-- 1D `h2p(d)` upper-bound table (all `qz ∈ [d - 73, min(707, d - 71)]`), scale `10^4`. -/
def h2pHiAllVal (aHiP d : ℕ) : ℕ :=
  match Nat.ble 71 d with
  | false => 0
  | true =>
    let loN := d - 73
    let hiN := minN 707 (d - 71)
    foldIcc loN hiN 0 fun acc qz => maxN acc (getPacked20 aHiP qz)

/-- 1D `h2p(d)` upper-bound table restricted to `qz ≥ 228`, scale `10^4`. -/
def h2pHi228Val (aHiP d : ℕ) : ℕ :=
  match Nat.ble 71 d with
  | false => 0
  | true =>
    let loN := maxN 228 (d - 73)
    let hiN := minN 707 (d - 71)
    foldIcc loN hiN 0 fun acc qz => maxN acc (getPacked20 aHiP qz)

/-- 1D `h2p(d)` lower-bound table (`min_{qz ∈ [d - 73, min(707, d - 71)]} a_lo[qz]`), scale `10^4`. -/
def h2pLoAllVal (aLoP d : ℕ) : ℕ :=
  match Nat.ble 73 d && Nat.ble (d + 2) 780 with
  | false => 0
  | true =>
    let loN := d - 73
    let hiN := minN 707 (d - 71)
    foldIcc loN hiN 350001 fun acc qz => minN acc (getPacked20 aLoP qz)

/-- Unpack coarse symmetric `H34` row `i` into a 708-lane 80-bit smeared SWAR vector (`56,640` bits). -/
def mkH34Row80 (h34ColT : BTree ℕ) (i : ℕ) : ℕ :=
  let c := packStrictDC 480 118 (fun j =>
    match Nat.ble i j with
    | true => getPacked30 (BTree.get 7 h34ColT j) i
    | false => getPacked30 (BTree.get 7 h34ColT i) j) 7 0
  c * SMEAR6_80

/-- Unpack coarse `F_mid` row `i` shifted by `+OFF_12` into a 708-lane 80-bit smeared SWAR vector. -/
def mkFMRow80 (fRow : ℕ) : ℕ :=
  let c := packStrictDC 480 118 (fun j => getPacked18 fRow j * 1000000000) 7 0
  FM_BASE_VEC + c * SMEAR6_80

/-- Single-row Full-SWAR 80-bit `ModeX` Stage 6 accumulator: processes all `6 × 708 = 4,248` fine
entries in row `i` simultaneously in 80-bit SWAR lanes and returns packed 80-bit
`(daTerm_i, gVec_i, okRow)` (`daTerm_i` bits 0..31, `gVec_i` bits 32..75, `okRow` bit 76). -/
def packRowBoundsSwarVal (tL tR z_packed : ℕ) (FRowT : BTree ℕ)
    (aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP : ℕ)
    (h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV : ℕ)
    (h34LoT h34HiT h34LoAdjT h34HiAdjT : BTree ℕ)
    (azMaxP : ℕ) (i : ℕ) : ℕ :=
  let R0 := (3 * tR) / 16
  let L0 := (3 * tL) / 16
  let fRow := BTree.get 7 FRowT i
  let fmV := mkFMRow80 fRow
  let h34lV := BTree.get 7 h34LoT i
  let h34hV := BTree.get 7 h34HiT i
  let (okRow, daMax, lp, ln, hp, hn) :=
    foldRange 6 (true, 0, 0, 0, 0, 0) fun (okR, daM, lpA, lnA, hpA, hnA) sk =>
      let qk := 6 * i + sk
      let sh := 80 * qk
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
      let bdl := btBdlGet btP qk
      let bdh := btBdhGet btP qk
      let t1l := (h2lV * 100 + h34lV) * bdl
      let t1h := (h2hV * 100 + h34hV) * bdh
      let pw := getPacked40 pInfoP qk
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
              | true => BTree.get 7 h34LoAdjT ipm
              | false => BTree.get 7 h34LoT ipm
          let h34phV :=
            match Nat.ble (ipm + 1) ipx with
            | true => BTree.get 7 h34HiAdjT ipm
            | false => BTree.get 7 h34HiT ipm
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
          let bol := btBolGet btP qk
          let boh := btBohGet btP qk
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
      let al := getPacked20 aLoP qk
      let ah := getPacked20 aHiP qk
      (okR && okB, daM', lpA + posL * al, lnA + negL * ah, hpA + posH * ah, hnA + negH * al)
  let (dpL, dnL) := swarPosNeg80 G80_708 lp ln
  let (dpH, dnH) := swarPosNeg80 G80_708 hp hn
  let m1V := swarMax80 G80_708 (dpL + dnL) (dpH + dnH)
  let daDot := sumRangeN 118 (fun j =>
    Nat.land (daMax >>> (480 * j)) MASK80 * getPacked44 azMaxP j)
  let m1Dot := sumRangeN 118 (fun j =>
    let zj := getPacked20 z_packed j
    let b := 6 * j
    let sh := 480 * j
    let s :=
      Nat.land (m1V >>> sh) MASK80 * getPacked20 aHiP b +
      Nat.land (m1V >>> (sh + 80)) MASK80 * getPacked20 aHiP (b + 1) +
      Nat.land (m1V >>> (sh + 160)) MASK80 * getPacked20 aHiP (b + 2) +
      Nat.land (m1V >>> (sh + 240)) MASK80 * getPacked20 aHiP (b + 3) +
      Nat.land (m1V >>> (sh + 320)) MASK80 * getPacked20 aHiP (b + 4) +
      Nat.land (m1V >>> (sh + 400)) MASK80 * getPacked20 aHiP (b + 5)
    s * zj)
  let aRad2_i := getPacked24 aHiSP i - getPacked24 aLoSP i
  let numG := sumRangeN 118 (fun j =>
    aRad2_i * absDiffN (getPacked18 fRow j) 50000 * getPacked44 aHiZP j)
  let daTerm := divCeilN daDot 12000000000000000000
  let gVec := divCeilN m1Dot 144000000000000000000000 + divCeilN numG 288000000000000
  let okF := okRow && Nat.ble daTerm MASK32 && Nat.ble gVec MASK44
  minN daTerm MASK32 + (minN gVec MASK44 <<< 32) +
  ((match okF with | true => 1 | false => 0) <<< 76)

/-- Build strictly packed 80-bit `rowBoundsP` for all 118 coarse rows via Full-SWAR `ModeX`. -/
def mkRowBoundsP (tL tR z_packed : ℕ) (FRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP : ℕ) : ℕ :=
  let h2HiAllV := packStrictDC 80 1415 (h2HiAllVal tL tR aHiP) 11 0
  let h2Hi228V := packStrictDC 80 1415 (h2Hi228Val tL tR aHiP) 11 0
  let h2LoAllV := packStrictDC 80 1415 (h2LoAllVal tL tR aLoP) 11 0
  let h2pHiAllV := packStrictDCRev 80 708 (h2pHiAllVal aHiP) 10
  let h2pHi228V := packStrictDCRev 80 708 (h2pHi228Val aHiP) 10
  let h2pLoAllV := packStrictDCRev 80 708 (h2pLoAllVal aLoP) 10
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
  let azMaxP := packStrictDC 44 118 (fun j =>
    let am := foldRange 6 0 (fun acc sl => maxN acc (getPacked20 aHiP (6 * j + sl)))
    am * getPacked20 z_packed j) 7 0
  packStrictDC 80 118
    (packRowBoundsSwarVal tL tR z_packed FRowT aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP
      h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV
      h34LoT h34HiT h34LoAdjT h34HiAdjT
      azMaxP) 7 0

def rowDaGet (rowBoundsP i : ℕ) : ℕ := Nat.land (rowBoundsP >>> (80 * i)) MASK32
def rowGGet (rowBoundsP i : ℕ) : ℕ := Nat.land (rowBoundsP >>> (80 * i + 32)) MASK44
def rowOkGet (rowBoundsP i : ℕ) : Bool := Nat.beq (Nat.land (rowBoundsP >>> (80 * i + 76)) 1) 1

def checkSuperKzZLe (c : CellCert) (RRowT : BTree ℕ) (numRP bTotP rowBoundsP : ℕ) : Bool :=
  let eta_m1 := c.eta_num - 1
  allRange 118 (fun i =>
    match rowOkGet rowBoundsP i && bTotOkGet bTotP i with
    | false => false
    | true =>
      let daTerm := rowDaGet rowBoundsP i
      let bti := bTotValGet bTotP i
      let rRow := BTree.get 7 RRowT i
      let num2 := sumRangeN 118 (fun u =>
        absDiffN (getPacked18 rRow u) 50000 * rowGGet rowBoundsP u)
      let kzi := daTerm + divCeilN (getPacked96 numRP i) 12000000000000 +
        divCeilN num2 1000000 + 100
      let zi := getPacked20 c.z_packed i
      Nat.ble (100 * kzi) (80 * zi) &&
      Nat.ble (bti + kzi) zi &&
      Nat.ble (zi * 1200 * c.tR_num)
        (eta_m1 * (c.c0_num * 1200 * c.tR_num + (1000 - 5 * c.c0_num) * (72 + 6 * i) * 6400)))

/-- Compute `(M_all_S6, M_fin_S6)` via `pow1024Ceil`. -/
def computeMAllFin (al_nat aHiP : ℕ) : ℕ × ℕ :=
  foldRange 708 (0, 0) fun (mAll, mFin) q =>
    let eq := pow1024Ceil 1228800 (1228800 - al_nat * (73 + q))
    let v := divCeilN (getPacked20 aHiP q * eq) 10000000
    (maxN mAll v, match Nat.ble 228 q with | true => maxN mFin v | false => mFin)

/-- Compute `C_w0` at scale `10^6` via `pow1024Ceil`. -/
def computeCW0 (tL al_nat mAll mFin : ℕ) : ℕ :=
  let g_tL := pow1024Ceil 6553600 (6553600 + al_nat * tL)
  let mp1 := mAll
  let mp2 := divCeilN (mp1 * mAll) 1000000
  let mp3 := divCeilN (mp2 * mAll) 1000000
  let mp4 := divCeilN (mp3 * mAll) 1000000
  let v1 := divCeilN (g_tL * mp1 * mFin) 1000000000000000
  let v2 := divCeilN (g_tL * mp2 * mFin) 2000000000000000
  let v3 := divCeilN (g_tL * mp3 * mFin) 6000000000000000
  let v4 := divCeilN (g_tL * mp4 * mFin) 24000000000000000
  maxN (maxN v1 v2) (maxN v3 v4)

def checkExpCap (tL al_nat aHiP : ℕ) : Bool :=
  let (mAll, mFin) := computeMAllFin al_nat aHiP
  let cw0 := computeCW0 tL al_nat mAll mFin
  Nat.ble (39 * cw0) 380000000000

/-! ### Section 7: Top-Level `checkCell` and `checkCover` -/

def checkCell_go10 (c : CellCert) (RRowT : BTree ℕ) (aHiP bTotP numRP rowBoundsP : ℕ) : Bool :=
  match checkSuperKzZLe c RRowT numRP bTotP rowBoundsP with
  | false => false
  | true => checkExpCap c.tL_num c.al_nat aHiP

def checkCell_go9 (c : CellCert) (FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP bTotP aLoSP aHiSP aHiZP : ℕ) : Bool :=
  checkCell_go10 c RRowT aHiP bTotP
    (mkNumRP FRowT RRowT aLoSP aHiSP aHiZP)
    (mkRowBoundsP c.tL_num c.tR_num c.z_packed
      FRowT h34LoColT h34HiColT aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP)

def checkCell_go8b (c : CellCert) (FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP urC2P uraP eaP evP aLoSP aHiSP : ℕ) : Bool :=
  checkCell_go9 c FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP
    (mkBTotP RRowT urC2P uraP eaP evP)
    aLoSP aHiSP (mkAHiZP aHiSP c.z_packed)

def checkCell_go8a (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP urC2P uraP errQP eaFP : ℕ) : Bool :=
  match checkEaFBounds eaFP with
  | false => false
  | true =>
    checkCell_go8b c FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP urC2P uraP
      (mkEaP eaFP)
      (mkEvP c.tL_num c.tR_num brMRowT aLoP pInfoP btP errQP)
      (mkALoSP aLoP)
      (mkAHiSP aHiP)

def checkCell_go7 (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP resP urC2P errQP : ℕ) : Bool :=
  match checkC2Bounds urC2P with
  | false => false
  | true =>
    checkCell_go8a c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP urC2P
      (mkUraP btP resP urC2P) errQP
      (mkEaFP c.tL_num c.tR_num brMRowT aHiP pInfoP btP errQP)

def checkCell_go6 (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP resP : ℕ) : Bool :=
  match checkResBounds resP with
  | false => false
  | true =>
    checkCell_go7 c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP resP
      (mkUrC2P c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP btP resP)
      mkErrQP

def checkCell_go5 (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP s3P btP : ℕ) : Bool :=
  match checkBtBounds btP with
  | false => false
  | true =>
    checkCell_go6 c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP
      (mkResP c.tL_num c.tR_num brMRowT pInfoP s3P)

def checkCell_go4 (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP : ℕ) (pLoT pHiT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qLoT qHiT : BTree (ℕ × ℕ × ℕ)) (pInfoP s3P : ℕ) : Bool :=
  match checkS3Pos c.tL_num c.tR_num pInfoP s3P with
  | false => false
  | true =>
    match checkFinLo c.tL_num c.tR_num c.eta_num brMRowT aLoP pLoT pInfoP with
    | false => false
    | true =>
      match checkH34Swar c.tL_num c.tR_num pLoT pHiT qLoT qHiT h34LoColT h34HiColT with
      | false => false
      | true =>
        checkCell_go5 c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP s3P
          (mkBtP c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP s3P)

def checkCell_go3 (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP : ℕ) (pLoT pHiT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qLoT qHiT : BTree (ℕ × ℕ × ℕ)) (pInfoP : ℕ) : Bool :=
  match checkPInfoSpan pInfoP with
  | false => false
  | true =>
    checkCell_go4 c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pLoT pHiT qLoT qHiT pInfoP
      (mkS3P c.tL_num c.tR_num pLoT pHiT qLoT qHiT)

def checkCell_go2b (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP : ℕ) (pLoT pHiT : BTree (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  checkCell_go3 c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pLoT pHiT
    (btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoP) pLoT))
    (btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiP) pHiT))
    (mkPInfoP c.tL_num c.tR_num)

def checkCell_go2a (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP : ℕ) : Bool :=
  match checkABounds aLoP aHiP with
  | false => false
  | true =>
    checkCell_go2b c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP
      (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoP)))
      (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiP)))

def checkCell_go1 (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ) : Bool :=
  match checkBasic c brMRowT FRowT RRowT with
  | false => false
  | true =>
    checkCell_go2a c brMRowT FRowT RRowT h34LoColT h34HiColT
      (mkALoP c.tL_num c.tR_num brMRowT)
      (mkAHiP c.tL_num c.tR_num brMRowT)

/-- Complete kernel-decidable verifier for a single Stage 4.2 micro-shell cell certificate. -/
def checkCell (c : CellCert) : Bool :=
  checkCell_go1 c (mkBrMRowT c) (mkFRowT c) (mkRRowT c) (mkH34LoColT c) (mkH34HiColT c)

/-- Check that `certs` contiguously covers `[cur, 6408]` with no gaps. -/
def checkCoverAux : ℕ → List CellCert → Bool
  | cur, [] => Nat.ble 6408 cur
  | cur, c :: cs => Nat.ble c.tL_num cur && checkCoverAux (maxN cur c.tR_num) cs

/-- Check that `certs` covers `[4800, 6408]` (`τ ∈ [0.75, 1.00125]`). -/
def checkCover (certs : List CellCert) : Bool :=
  checkCoverAux 4800 certs


/-! ### Section 8: Range-Sliced Certificate Decomposition (`checkCell_of_parts` & `checkCell_to_and`) -/

theorem allRangeAux_split (p : ℕ → Bool) :
    ∀ (a b i : ℕ), allRangeAux p a i = true → allRangeAux p b (i + a) = true →
      allRangeAux p (a + b) i = true
  | 0, _, _, _, hb => by
    rw [Nat.add_zero] at hb
    rw [Nat.zero_add]
    exact hb
  | a + 1, b, i, ha, hb => by
    rw [Nat.succ_add]
    unfold allRangeAux at ha ⊢
    cases hpi : p i
    · rw [hpi] at ha
      contradiction
    · simp only [hpi] at ha
      have hEq : i + (a + 1) = (i + 1) + a := by
        rw [← Nat.add_assoc, Nat.add_right_comm i a 1]
      rw [hEq] at hb
      exact allRangeAux_split p a b (i + 1) ha hb

theorem shiftLeft_eq_one_shiftLeft_mul (a sh : ℕ) : a <<< sh = (1 <<< sh) * a := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_comm]

theorem packStrictDC_step_false (W n : ℕ) (f : ℕ → ℕ) (d i0 sh half : ℕ)
    (hHalf : 1 <<< d = half) (hBle : Nat.ble n (i0 + half) = false) (hSh : W * half = sh) :
    packStrictDC W n f (d + 1) i0 =
      packStrictDC W n f d i0 + (1 <<< sh) * packStrictDC W n f d (i0 + half) := by
  rw [packStrictDC]
  rw [hHalf, hBle, hSh, shiftLeft_eq_one_shiftLeft_mul]

theorem packStrictDC_step_true (W n : ℕ) (f : ℕ → ℕ) (d i0 half : ℕ)
    (hHalf : 1 <<< d = half) (hBle : Nat.ble n (i0 + half) = true) :
    packStrictDC W n f (d + 1) i0 = packStrictDC W n f d i0 := by
  rw [packStrictDC]
  rw [hHalf, hBle]

theorem bool_and_eq_true_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> simp_all

theorem bool_and_eq_true_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> simp_all


def mkRowBoundsPAt (tL tR z_packed : ℕ) (FRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP d i0 : ℕ) : ℕ :=
  let h2HiAllV := packStrictDC 80 1415 (h2HiAllVal tL tR aHiP) 11 0
  let h2Hi228V := packStrictDC 80 1415 (h2Hi228Val tL tR aHiP) 11 0
  let h2LoAllV := packStrictDC 80 1415 (h2LoAllVal tL tR aLoP) 11 0
  let h2pHiAllV := packStrictDCRev 80 708 (h2pHiAllVal aHiP) 10
  let h2pHi228V := packStrictDCRev 80 708 (h2pHi228Val aHiP) 10
  let h2pLoAllV := packStrictDCRev 80 708 (h2pLoAllVal aLoP) 10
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
  let azMaxP := packStrictDC 44 118 (fun j =>
    let am := foldRange 6 0 (fun acc sl => maxN acc (getPacked20 aHiP (6 * j + sl)))
    am * getPacked20 z_packed j) 7 0
  packStrictDC 80 118
    (packRowBoundsSwarVal tL tR z_packed FRowT aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP
      h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV
      h34LoT h34HiT h34LoAdjT h34HiAdjT
      azMaxP) d i0

/-! ### 1. `unpackTree`, `btreeMap`, and Bitwise Extraction Equivalences -/

def unpackTree (mask W : ℕ) : ℕ → ℕ → BTree ℕ
  | 0, v => .leaf (Nat.land v mask)
  | d + 1, v =>
    let sh := W * (1 <<< d)
    .node (unpackTree mask W d (Nat.land v ((1 <<< sh) - 1))) (unpackTree mask W d (v >>> sh))

def btreeMap {α β : Type} (g : α → β) : BTree α → BTree β
  | .leaf v => .leaf (g v)
  | .node l r => .node (btreeMap g l) (btreeMap g r)

theorem btreeMap_get {α β : Type} (g : α → β) :
    ∀ (d : ℕ) (t : BTree α) (i : ℕ), BTree.get d (btreeMap g t) i = g (BTree.get d t i)
  | 0, .leaf _, _ => rfl
  | d + 1, .node l r, i => by
    unfold btreeMap BTree.get
    dsimp only []
    split
    · exact btreeMap_get g d l i
    · exact btreeMap_get g d r _
  | _ + 1, .leaf _, _ => rfl
  | 0, .node l _, _ => btreeMap_get g 0 l 0

theorem one_shiftLeft_eq_pow (k : ℕ) : 1 <<< k = 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem shiftLeft_eq_one_shiftLeft_mul' (a sh : ℕ) : a <<< sh = (1 <<< sh) * a := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_comm]

theorem land_eq_and (a b : ℕ) : Nat.land a b = a &&& b := rfl

theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> simp_all

theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> simp_all

theorem congrArg2 {α β γ : Type _} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by
  subst ha hb; rfl

theorem congrArg3 {α₁ α₂ α₃ β : Type _} (f : α₁ → α₂ → α₃ → β)
    {a₁ b₁ : α₁} {a₂ b₂ : α₂} {a₃ b₃ : α₃}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) :
    f a₁ a₂ a₃ = f b₁ b₂ b₃ := by
  subst h₁ h₂ h₃; rfl

theorem congrArg4 {α₁ α₂ α₃ α₄ β : Type _} (f : α₁ → α₂ → α₃ → α₄ → β)
    {a₁ b₁ : α₁} {a₂ b₂ : α₂} {a₃ b₃ : α₃} {a₄ b₄ : α₄}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) :
    f a₁ a₂ a₃ a₄ = f b₁ b₂ b₃ b₄ := by
  subst h₁ h₂ h₃ h₄; rfl

def MyEq {α : Type _} (a b : α) : Prop := a = b

theorem MyEq.elim {α : Type _} {a b : α} (h : MyEq a b) : a = b := h

theorem lt_of_ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  have hnot : ¬(a ≤ b) := by
    intro hab
    have := Nat.ble_eq.mpr hab
    rw [h] at this
    contradiction
  omega

theorem btree_get_unpackTree (M W : ℕ) (hMW : M ≤ W) (d v i : ℕ) (hi : i < 2 ^ d) :
    BTree.get d (unpackTree ((1 <<< M) - 1) W d v) i =
      Nat.land (v >>> (W * i)) ((1 <<< M) - 1) := by
  induction d generalizing v i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [unpackTree, BTree.get]
  | succ d ih =>
    unfold unpackTree BTree.get
    dsimp only []
    have hpow : 1 <<< d = 2 ^ d := one_shiftLeft_eq_pow d
    split
    · next hlt =>
      have hlt' : i < 2 ^ d := by rwa [hpow] at hlt
      rw [ih _ i hlt']
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [land_eq_and, Nat.testBit_and, Nat.testBit_shiftRight, one_shiftLeft_eq_pow,
        Nat.testBit_two_pow_sub_one, hpow]
      by_cases hk : k < M
      · have hlt_sh : W * i + k < W * 2 ^ d := by
          have hi1 : i + 1 ≤ 2 ^ d := by omega
          have hmul : W * (i + 1) ≤ W * 2 ^ d := Nat.mul_le_mul_left W hi1
          have hexp : W * (i + 1) = W * i + W := Nat.mul_succ W i
          omega
        simp [hk, hlt_sh]
      · simp [hk]
    · next hge =>
      have hi' : i - (1 <<< d) < 2 ^ d := by
        rw [hpow]
        rw [Nat.pow_succ] at hi
        rw [hpow] at hge
        omega
      rw [ih _ (i - (1 <<< d)) hi']
      rw [← Nat.shiftRight_add]
      have hmul : W * (1 <<< d) + W * (i - (1 <<< d)) = W * i := by
        have hle : (1 <<< d) ≤ i := Nat.le_of_not_lt hge
        calc W * (1 <<< d) + W * (i - (1 <<< d))
            = W * ((1 <<< d) + (i - (1 <<< d))) := (Nat.mul_add W _ _).symm
          _ = W * i := by rw [Nat.add_sub_of_le hle]
      rw [hmul]

theorem sub_field_unpackTree (M off W : ℕ) (hOff : off + M ≤ W) (d v i : ℕ) (hi : i < 2 ^ d) :
    Nat.land ((BTree.get d (unpackTree ((1 <<< W) - 1) W d v) i) >>> off) ((1 <<< M) - 1) =
      Nat.land (v >>> (W * i + off)) ((1 <<< M) - 1) := by
  rw [btree_get_unpackTree W W (Nat.le_refl W) d v i hi]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [land_eq_and, Nat.testBit_and, Nat.testBit_shiftRight, one_shiftLeft_eq_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases hk : k < M
  · have hlt : off + k < W := by omega
    have hadd : W * i + (off + k) = W * i + off + k := by omega
    simp [hk, hlt, hadd]
  · simp [hk]

theorem sub_field0_unpackTree (M W : ℕ) (hMW : M ≤ W) (d v i : ℕ) (hi : i < 2 ^ d) :
    Nat.land (BTree.get d (unpackTree ((1 <<< W) - 1) W d v) i) ((1 <<< M) - 1) =
      Nat.land (v >>> (W * i)) ((1 <<< M) - 1) := by
  have h := sub_field_unpackTree M 0 W (by omega) d v i hi
  simpa [Nat.shiftRight_zero, Nat.add_zero] using h

/-! ### 2. `packStrictDC` Round-Trip via `unpackTree` -/

theorem packStrictDC_lt (W n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ W) :
    ∀ (d i0 : ℕ), packStrictDC W n f d i0 < 2 ^ (W * 2 ^ d)
  | 0, i0 => by
    unfold packStrictDC
    rw [Nat.pow_zero, Nat.mul_one]
    cases h : Nat.ble (i0 + 1) n
    · dsimp only []; exact Nat.two_pow_pos W
    · dsimp only []; exact hf i0 (Nat.le_of_ble_eq_true h)
  | d + 1, i0 => by
    unfold packStrictDC
    dsimp only []
    have hpow : 1 <<< d = 2 ^ d := one_shiftLeft_eq_pow d
    have hlo : packStrictDC W n f d i0 < 2 ^ (W * 2 ^ d) := packStrictDC_lt W n f hf d i0
    have hexp : W * 2 ^ (d + 1) = W * 2 ^ d + W * 2 ^ d := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    cases h : Nat.ble n (i0 + (1 <<< d))
    · dsimp only []
      rw [hpow, Nat.shiftLeft_eq, hexp, Nat.pow_add]
      have hhi : packStrictDC W n f d (i0 + 2 ^ d) < 2 ^ (W * 2 ^ d) :=
        packStrictDC_lt W n f hf d (i0 + 2 ^ d)
      have hhi_le : packStrictDC W n f d (i0 + 2 ^ d) + 1 ≤ 2 ^ (W * 2 ^ d) := hhi
      have hmul : (packStrictDC W n f d (i0 + 2 ^ d) + 1) * 2 ^ (W * 2 ^ d) ≤
          2 ^ (W * 2 ^ d) * 2 ^ (W * 2 ^ d) :=
        Nat.mul_le_mul_right _ hhi_le
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · dsimp only []
      rw [hexp, Nat.pow_add]
      have hpos : 1 ≤ 2 ^ (W * 2 ^ d) := Nat.two_pow_pos _
      have h1 : 2 ^ (W * 2 ^ d) * 1 ≤ 2 ^ (W * 2 ^ d) * 2 ^ (W * 2 ^ d) :=
        Nat.mul_le_mul_left _ hpos
      rw [Nat.mul_one] at h1
      omega

theorem unpackTree_packStrictDC (W n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ W) :
    ∀ (d i0 k : ℕ), k < 2 ^ d →
      BTree.get d (unpackTree ((1 <<< W) - 1) W d (packStrictDC W n f d i0)) k =
        if i0 + k < n then f (i0 + k) else 0
  | 0, i0, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    unfold unpackTree packStrictDC BTree.get
    rw [Nat.add_zero, land_eq_and, one_shiftLeft_eq_pow, Nat.and_two_pow_sub_one_eq_mod]
    cases h : Nat.ble (i0 + 1) n
    · dsimp only []
      have hge : n ≤ i0 := by have := lt_of_ble_false h; omega
      have hnot : ¬(i0 < n) := by omega
      simp [hnot]
    · dsimp only []
      have hlt : i0 < n := Nat.le_of_ble_eq_true h
      simp [hlt, Nat.mod_eq_of_lt (hf i0 hlt)]
  | d + 1, i0, k, hk => by
    unfold unpackTree packStrictDC BTree.get
    dsimp only []
    have hpow : 1 <<< d = 2 ^ d := one_shiftLeft_eq_pow d
    have hlo_lt : packStrictDC W n f d i0 < 2 ^ (W * 2 ^ d) := packStrictDC_lt W n f hf d i0
    cases hble : Nat.ble n (i0 + (1 <<< d))
    · dsimp only []
      have hland : Nat.land (packStrictDC W n f d i0 +
          (packStrictDC W n f d (i0 + (1 <<< d)) <<< (W * (1 <<< d))))
          ((1 <<< (W * (1 <<< d))) - 1) = packStrictDC W n f d i0 := by
        rw [hpow, land_eq_and, one_shiftLeft_eq_pow, Nat.and_two_pow_sub_one_eq_mod,
          Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt]
      have hshr : (packStrictDC W n f d i0 +
          (packStrictDC W n f d (i0 + (1 <<< d)) <<< (W * (1 <<< d)))) >>> (W * (1 <<< d)) =
          packStrictDC W n f d (i0 + (1 <<< d)) := by
        rw [hpow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos (W * 2 ^ d)),
          Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
      split
      · next hlt =>
        have hlt' : k < 2 ^ d := by rwa [hpow] at hlt
        rw [hland, unpackTree_packStrictDC W n f hf d i0 k hlt']
      · next hge =>
        have hk' : k - (1 <<< d) < 2 ^ d := by
          rw [hpow] at hge ⊢; rw [Nat.pow_succ] at hk; omega
        rw [hshr, unpackTree_packStrictDC W n f hf d (i0 + (1 <<< d)) (k - (1 <<< d)) hk']
        have hle : (1 <<< d) ≤ k := Nat.le_of_not_lt hge
        have hadd : i0 + (1 <<< d) + (k - (1 <<< d)) = i0 + k := by omega
        rw [hadd]
    · dsimp only []
      have hn_le : n ≤ i0 + 2 ^ d := by rw [hpow] at hble; exact Nat.le_of_ble_eq_true hble
      have hland : Nat.land (packStrictDC W n f d i0) ((1 <<< (W * (1 <<< d))) - 1) =
          packStrictDC W n f d i0 := by
        rw [hpow, land_eq_and, one_shiftLeft_eq_pow, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt hlo_lt]
      have hshr : (packStrictDC W n f d i0) >>> (W * (1 <<< d)) = 0 := by
        rw [hpow, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlo_lt]
      split
      · next hlt =>
        have hlt' : k < 2 ^ d := by rwa [hpow] at hlt
        rw [hland, unpackTree_packStrictDC W n f hf d i0 k hlt']
      · next hge =>
        have hk' : k - (1 <<< d) < 2 ^ d := by
          rw [hpow] at hge ⊢; rw [Nat.pow_succ] at hk; omega
        rw [hshr, btree_get_unpackTree W W (Nat.le_refl W) d 0 (k - (1 <<< d)) hk']
        have hle : 2 ^ d ≤ k := by rw [hpow] at hge; exact Nat.le_of_not_lt hge
        have hnot : ¬(i0 + k < n) := by omega
        simp [hnot, Nat.zero_shiftRight]

/-! ### 3. Bounded Congruence & Combinator Lemmas -/

theorem allRangeAux_congr {p1 p2 : ℕ → Bool} :
    ∀ (k start : ℕ), (∀ i, start ≤ i → i < start + k → p1 i = p2 i) →
      allRangeAux p1 k start = allRangeAux p2 k start
  | 0, _, _ => rfl
  | k + 1, start, h => by
    unfold allRangeAux
    rw [h start (Nat.le_refl _) (by omega)]
    cases p2 start
    · rfl
    · exact allRangeAux_congr k (start + 1) (fun i h1 h2 => h i (by omega) (by omega))

theorem allRange_congr {n : ℕ} {p1 p2 : ℕ → Bool} (h : ∀ i < n, p1 i = p2 i) :
    allRange n p1 = allRange n p2 :=
  allRangeAux_congr n 0 (fun i _ hi => h i (by omega))

theorem allIcc_congr {lo hi : ℕ} {p1 p2 : ℕ → Bool} (h : ∀ i, lo ≤ i → i ≤ hi → p1 i = p2 i) :
    allIcc lo hi p1 = allIcc lo hi p2 := by
  unfold allIcc
  cases hble : Nat.ble lo hi
  · rfl
  · have hle : lo ≤ hi := Nat.le_of_ble_eq_true hble
    exact allRangeAux_congr (hi + 1 - lo) lo (fun i h1 h2 => h i h1 (by omega))

theorem allRangeAux_and_imp {p1 p2 p3 : ℕ → Bool} :
    ∀ (k start : ℕ),
      (∀ i, start ≤ i → i < start + k → p1 i = true → p2 i = true → p3 i = true) →
      allRangeAux p1 k start = true → allRangeAux p2 k start = true →
      allRangeAux p3 k start = true
  | 0, _, _, _, _ => rfl
  | k + 1, start, himp, h1, h2 => by
    unfold allRangeAux at h1 h2 ⊢
    cases hp1 : p1 start <;> rw [hp1] at h1
    · contradiction
    · cases hp2 : p2 start <;> rw [hp2] at h2
      · contradiction
      · rw [himp start (Nat.le_refl _) (by omega) hp1 hp2]
        exact allRangeAux_and_imp k (start + 1)
          (fun i ha hb => himp i (by omega) (by omega)) h1 h2

theorem sumRangeNAux_congr {f1 f2 : ℕ → ℕ} :
    ∀ (k start acc : ℕ), (∀ i, start ≤ i → i < start + k → f1 i = f2 i) →
      sumRangeNAux f1 k start acc = sumRangeNAux f2 k start acc
  | 0, _, _, _ => rfl
  | k + 1, start, acc, h => by
    unfold sumRangeNAux
    rw [h start (Nat.le_refl _) (by omega)]
    exact sumRangeNAux_congr k (start + 1) (acc + f2 start) (fun i h1 h2 => h i (by omega) (by omega))

theorem sumRangeN_congr {n : ℕ} {f1 f2 : ℕ → ℕ} (h : ∀ i < n, f1 i = f2 i) :
    sumRangeN n f1 = sumRangeN n f2 :=
  sumRangeNAux_congr n 0 0 (fun i _ hi => h i (by omega))

theorem foldRangeAux_congr {α : Type} {f1 f2 : α → ℕ → α} :
    ∀ (k start : ℕ) (acc : α), (∀ a i, start ≤ i → i < start + k → f1 a i = f2 a i) →
      foldRangeAux f1 k start acc = foldRangeAux f2 k start acc
  | 0, _, _, _ => rfl
  | k + 1, start, acc, h => by
    unfold foldRangeAux
    rw [h acc start (Nat.le_refl _) (by omega)]
    exact foldRangeAux_congr k (start + 1) (f2 acc start) (fun a i h1 h2 => h a i (by omega) (by omega))

theorem foldRange_congr {α : Type} {n : ℕ} {init : α} {f1 f2 : α → ℕ → α}
    (h : ∀ a i, i < n → f1 a i = f2 a i) :
    foldRange n init f1 = foldRange n init f2 :=
  foldRangeAux_congr n 0 init (fun a i _ hi => h a i (by omega))

theorem foldIcc_congr {α : Type} {lo hi : ℕ} {init : α} {f1 f2 : α → ℕ → α}
    (h : ∀ a i, lo ≤ i → i ≤ hi → f1 a i = f2 a i) :
    foldIcc lo hi init f1 = foldIcc lo hi init f2 := by
  unfold foldIcc
  cases hble : Nat.ble lo hi
  · rfl
  · have hle : lo ≤ hi := Nat.le_of_ble_eq_true hble
    exact foldRangeAux_congr (hi + 1 - lo) lo init (fun a i h1 h2 => h a i h1 (by omega))

theorem packStrictDC_congr {W n : ℕ} {f1 f2 : ℕ → ℕ} (h : ∀ i < n, f1 i = f2 i) :
    ∀ (d i0 : ℕ), packStrictDC W n f1 d i0 = packStrictDC W n f2 d i0
  | 0, i0 => by
    unfold packStrictDC
    cases hble : Nat.ble (i0 + 1) n
    · rfl
    · exact h i0 (Nat.le_of_ble_eq_true hble)
  | d + 1, i0 => by
    unfold packStrictDC
    dsimp only []
    rw [packStrictDC_congr h d i0]
    cases Nat.ble n (i0 + (1 <<< d))
    · rw [packStrictDC_congr h d (i0 + (1 <<< d))]
    · rfl

theorem packStrictDCRev_congr {W n : ℕ} {f1 f2 : ℕ → ℕ} (h : ∀ i < n, f1 i = f2 i) (d : ℕ) :
    packStrictDCRev W n f1 d = packStrictDCRev W n f2 d :=
  packStrictDC_congr (fun k hk => h (n - 1 - k) (by omega)) d 0

theorem BTree.ofFn_congr {α : Type} {f1 f2 : ℕ → α} :
    ∀ (d base : ℕ), (∀ i, base ≤ i → i < base + 2 ^ d → f1 i = f2 i) →
      BTree.ofFn f1 d base = BTree.ofFn f2 d base
  | 0, base, h => by
    unfold BTree.ofFn
    rw [h base (Nat.le_refl _) (by omega)]
  | d + 1, base, h => by
    unfold BTree.ofFn
    have hpow : 1 <<< d = 2 ^ d := one_shiftLeft_eq_pow d
    have hexp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    rw [BTree.ofFn_congr d base (fun i h1 h2 => h i h1 (by omega))]
    rw [BTree.ofFn_congr d (base + (1 <<< d)) (fun i h1 h2 => h i (by omega) (by omega))]

def clamp708 (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < 708 then a i else 0

theorem clamp708_apply (a : ℕ → ℕ) (i : ℕ) (hi : i < 708) :
    clamp708 a i = a i := by
  unfold clamp708
  simp only [hi, ↓reduceIte]

theorem clamp708_congr {a1 a2 : ℕ → ℕ} (h : ∀ i < 708, a1 i = a2 i) :
    clamp708 a1 = clamp708 a2 := by
  funext i
  unfold clamp708
  by_cases hi : i < 708
  · simp only [hi, ↓reduceIte, h i hi]
  · simp only [hi, ↓reduceIte]

theorem buildPListAux_clamp (a : ℕ → ℕ) :
    ∀ (n u p1 p2 p3 p4 : ℕ) (acc : List (ℕ × ℕ × ℕ × ℕ)),
      u + n ≤ 708 →
      buildPListAux (clamp708 a) n u p1 p2 p3 p4 acc = buildPListAux a n u p1 p2 p3 p4 acc
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, u, p1, p2, p3, p4, acc, hle => by
    unfold buildPListAux
    rewrite [clamp708_apply a u (by omega)]
    dsimp only []
    exact buildPListAux_clamp a n (u + 1) _ _ _ _ ((p1, p2, p3, p4) :: acc) (by omega)

theorem buildPList_congr {a1 a2 : ℕ → ℕ} (h : ∀ i < 708, a1 i = a2 i) :
    buildPList a1 = buildPList a2 := by
  unfold buildPList
  rw [← buildPListAux_clamp a1 708 0 0 0 0 0 [] (by omega),
      ← buildPListAux_clamp a2 708 0 0 0 0 0 [] (by omega),
      clamp708_congr h]

theorem buildQLoAux_clamp (a : ℕ → ℕ) (pT : BTree (ℕ × ℕ × ℕ × ℕ)) :
    ∀ (k q2 q3 q4 : ℕ) (acc : List (ℕ × ℕ × ℕ)),
      k ≤ 708 →
      buildQLoAux (clamp708 a) pT k q2 q3 q4 acc = buildQLoAux a pT k q2 q3 q4 acc
  | 0, _, _, _, _, _ => rfl
  | bi + 1, q2, q3, q4, acc, hle => by
    unfold buildQLoAux
    generalize BTree.get 10 pT bi = pt
    rcases pt with ⟨p1, p2, p3, p4⟩
    rewrite [clamp708_apply a bi (by omega)]
    by_cases h228 : 228 ≤ bi
    · simp only [h228, ↓reduceIte]
      exact buildQLoAux_clamp a pT bi _ _ _ ((q2, q3, q4) :: acc) (by omega)
    · simp only [h228, ↓reduceIte]
      exact buildQLoAux_clamp a pT bi q2 q3 q4 ((q2, q3, q4) :: acc) (by omega)

theorem buildQLoList_fn_congr {a1 a2 : ℕ → ℕ} (pT : BTree (ℕ × ℕ × ℕ × ℕ))
    (h : ∀ i < 708, a1 i = a2 i) :
    buildQLoList a1 pT = buildQLoList a2 pT := by
  unfold buildQLoList
  rw [← buildQLoAux_clamp a1 pT 708 0 0 0 [] (by omega),
      ← buildQLoAux_clamp a2 pT 708 0 0 0 [] (by omega),
      clamp708_congr h]

theorem buildQHiAux_clamp (a : ℕ → ℕ) (pT : BTree (ℕ × ℕ × ℕ × ℕ)) :
    ∀ (k q2 q3 q4 : ℕ) (acc : List (ℕ × ℕ × ℕ)),
      k ≤ 708 →
      buildQHiAux (clamp708 a) pT k q2 q3 q4 acc = buildQHiAux a pT k q2 q3 q4 acc
  | 0, _, _, _, _, _ => rfl
  | bi + 1, q2, q3, q4, acc, hle => by
    unfold buildQHiAux
    generalize BTree.get 10 pT (bi + 1) = pt
    rcases pt with ⟨p1, p2, p3, p4⟩
    rewrite [clamp708_apply a bi (by omega)]
    by_cases h228 : 228 ≤ bi
    · simp only [h228, ↓reduceIte]
      exact buildQHiAux_clamp a pT bi _ _ _ ((q2, q3, q4) :: acc) (by omega)
    · simp only [h228, ↓reduceIte]
      exact buildQHiAux_clamp a pT bi q2 q3 q4 ((q2, q3, q4) :: acc) (by omega)

theorem buildQHiList_fn_congr {a1 a2 : ℕ → ℕ} (pT : BTree (ℕ × ℕ × ℕ × ℕ))
    (h : ∀ i < 708, a1 i = a2 i) :
    buildQHiList a1 pT = buildQHiList a2 pT := by
  unfold buildQHiList
  rw [← buildQHiAux_clamp a1 pT 708 0 0 0 [] (by omega),
      ← buildQHiAux_clamp a2 pT 708 0 0 0 [] (by omega),
      clamp708_congr h]

theorem lt_708_of_isPartnerN {tL tR q qp : ℕ} (h : isPartnerN tL tR q qp = true) : qp < 708 := by
  unfold isPartnerN at h
  have h1 := bool_and_left h
  have h2 := bool_and_right h1
  have h3 := Nat.le_of_ble_eq_true h2
  omega

theorem minN_le_left (a b : ℕ) : minN a b ≤ a := by
  unfold minN
  cases h : Nat.ble a b
  · dsimp only []; have := lt_of_ble_false h; omega
  · dsimp only []; exact Nat.le_refl a

theorem minN_le_right (a b : ℕ) : minN a b ≤ b := by
  unfold minN
  cases h : Nat.ble a b
  · dsimp only []; exact Nat.le_refl b
  · dsimp only []; exact Nat.le_of_ble_eq_true h

/-! ### 4. Direct Getter Specializations -/

theorem get18_7 (v j : ℕ) (hj : j < 118) :
    BTree.get 7 (unpackTree MASK18 18 7 v) j = getPacked18 v j :=
  btree_get_unpackTree 18 18 (Nat.le_refl _) 7 v j (by omega)

theorem get20_7 (v j : ℕ) (hj : j < 118) :
    BTree.get 7 (unpackTree MASK20 20 7 v) j = getPacked20 v j :=
  btree_get_unpackTree 20 20 (Nat.le_refl _) 7 v j (by omega)

theorem get20_10 (v q : ℕ) (hq : q < 708) :
    BTree.get 10 (unpackTree MASK20 20 10 v) q = getPacked20 v q :=
  btree_get_unpackTree 20 20 (Nat.le_refl _) 10 v q (by omega)

theorem get24_7 (v j : ℕ) (hj : j < 118) :
    BTree.get 7 (unpackTree MASK24 24 7 v) j = getPacked24 v j :=
  btree_get_unpackTree 24 24 (Nat.le_refl _) 7 v j (by omega)

theorem get30_7 (v j : ℕ) (hj : j < 118) :
    BTree.get 7 (unpackTree MASK30 30 7 v) j = getPacked30 v j :=
  btree_get_unpackTree 30 30 (Nat.le_refl _) 7 v j (by omega)

theorem get30_10 (v q : ℕ) (hq : q < 708) :
    BTree.get 10 (unpackTree MASK30 30 10 v) q = getPacked30 v q :=
  btree_get_unpackTree 30 30 (Nat.le_refl _) 10 v q (by omega)

theorem get40_7 (v j : ℕ) (hj : j < 118) :
    BTree.get 7 (unpackTree MASK40 40 7 v) j = getPacked40 v j :=
  btree_get_unpackTree 40 40 (Nat.le_refl _) 7 v j (by omega)

theorem get40_10 (v q : ℕ) (hq : q < 708) :
    BTree.get 10 (unpackTree MASK40 40 10 v) q = getPacked40 v q :=
  btree_get_unpackTree 40 40 (Nat.le_refl _) 10 v q (by omega)

theorem get44_7 (v j : ℕ) (hj : j < 118) :
    BTree.get 7 (unpackTree MASK44 44 7 v) j = getPacked44 v j :=
  btree_get_unpackTree 44 44 (Nat.le_refl _) 7 v j (by omega)

theorem get80_7 (v j : ℕ) (hj : j < 118) :
    BTree.get 7 (unpackTree MASK80 80 7 v) j = getPacked80 v j :=
  btree_get_unpackTree 80 80 (Nat.le_refl _) 7 v j (by omega)

theorem get96_7 (v j : ℕ) (hj : j < 118) :
    BTree.get 7 (unpackTree MASK96 96 7 v) j = getPacked96 v j :=
  btree_get_unpackTree 96 96 (Nat.le_refl _) 7 v j (by omega)

theorem map20_10 (t : BTree ℕ) (r q : ℕ) (hq : q < 708) :
    BTree.get 10 (BTree.get 2 (btreeMap (unpackTree MASK20 20 10) t) r) q =
      getPacked20 (BTree.get 2 t r) q := by
  rw [btreeMap_get, get20_10 _ q hq]

theorem map18_7 (t : BTree ℕ) (i j : ℕ) (hj : j < 118) :
    BTree.get 7 (BTree.get 7 (btreeMap (unpackTree MASK18 18 7) t) i) j =
      getPacked18 (BTree.get 7 t i) j := by
  rw [btreeMap_get, get18_7 _ j hj]

theorem map30_7 (t : BTree ℕ) (j i : ℕ) (hi : i < 118) :
    BTree.get 7 (BTree.get 7 (btreeMap (unpackTree MASK30 30 7) t) j) i =
      getPacked30 (BTree.get 7 t j) i := by
  rw [btreeMap_get, get30_7 _ i hi]


def packS3LoVal (tL tR : ℕ) (pLoT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qLoT : BTree (ℕ × ℕ × ℕ)) (q : ℕ) : ℕ :=
  let xlo := 3 * tL - 16 * (73 + q)
  let xhi := 3 * tR - 16 * (72 + q)
  let n_lo := xlo / 16
  let n_hi := xhi / 16
  let b2 := n_lo - 145
  let b3 := n_lo - 218
  let b4 := n_lo - 291
  let (_, p2l, p3l, p4l) := BTree.get 10 pLoT q
  let (q2l, q3l, q4l) := BTree.get 10 qLoT (q + 1)
  let qGe228 := Nat.ble 228 q
  let w2l := (match qGe228 with | true => sliceWin12 p2l b2 | false => 0) + 2 * sliceWin12 q2l b2
  let w3l := (match qGe228 with | true => sliceWin12 p3l b3 | false => 0) + 3 * sliceWin12 q3l b3
  let w4l := (match qGe228 with | true => sliceWin12 p4l b4 | false => 0) + 4 * sliceWin12 q4l b4
  let vlo := (evalS3WinRange w2l w3l w4l b2 b3 b4 xlo xhi (n_hi + 1 - n_lo) n_lo
    (1000000000000000000, 0)).1
  minN (vlo - 100) 1000000001

def mkS3LoP (tL tR : ℕ) (pLoT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qLoT : BTree (ℕ × ℕ × ℕ)) : ℕ :=
  packStrictDC 32 708 (packS3LoVal tL tR pLoT qLoT) 10 0

def packS3FromLoVal (tL tR : ℕ) (s3LoT : BTree ℕ) (pHiT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qHiT : BTree (ℕ × ℕ × ℕ)) (q : ℕ) : ℕ :=
  let xlo := 3 * tL - 16 * (73 + q)
  let xhi := 3 * tR - 16 * (72 + q)
  let n_lo := xlo / 16
  let n_hi := xhi / 16
  let b2 := n_lo - 145
  let b3 := n_lo - 218
  let b4 := n_lo - 291
  let qGe228 := Nat.ble 228 q
  let (_, p2h, p3h, p4h) := BTree.get 10 pHiT (q + 1)
  let (q2h, q3h, q4h) := BTree.get 10 qHiT q
  let w2h := (match qGe228 with | true => sliceWin12 p2h b2 | false => 0) + 2 * sliceWin12 q2h b2
  let w3h := (match qGe228 with | true => sliceWin12 p3h b3 | false => 0) + 3 * sliceWin12 q3h b3
  let w4h := (match qGe228 with | true => sliceWin12 p4h b4 | false => 0) + 4 * sliceWin12 q4h b4
  let vhi := (evalS3WinRange w2h w3h w4h b2 b3 b4 xlo xhi (n_hi + 1 - n_lo) n_lo
    (1000000000000000000, 0)).2
  let r := BTree.get 10 s3LoT q
  let s3h := vhi + 100
  let okWin := Nat.ble (n_hi - n_lo) 8 && Nat.ble r s3h && Nat.ble s3h 1000000000
  let s3lC := minN r 1000000000
  let s3hC := minN s3h 1000000000
  s3lC + (s3hC <<< 32) + ((match okWin with | true => 1 | false => 0) <<< 64)

def mkS3FromLo (tL tR : ℕ) (s3LoT : BTree ℕ) (pHiT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qHiT : BTree (ℕ × ℕ × ℕ)) : ℕ :=
  packStrictDC 66 708 (packS3FromLoVal tL tR s3LoT pHiT qHiT) 10 0

theorem minN_cap_1e9 (s3l : ℕ) :
    minN (minN s3l 1000000001) 1000000000 = minN s3l 1000000000 := by
  unfold minN
  cases h1 : Nat.ble s3l 1000000001
  · dsimp only []
    cases h2 : Nat.ble s3l 1000000000
    · rfl
    · dsimp only []
      have := Nat.le_of_ble_eq_true h2
      have := lt_of_ble_false h1
      omega
  · rfl

theorem ble_cap_1e9 (a s3l s3h : ℕ) :
    (Nat.ble a 8 && Nat.ble (minN s3l 1000000001) s3h && Nat.ble s3h 1000000000) =
      (Nat.ble a 8 && Nat.ble s3l s3h && Nat.ble s3h 1000000000) := by
  cases h3 : Nat.ble s3h 1000000000
  · simp
  · have hs3h : s3h ≤ 1000000000 := Nat.le_of_ble_eq_true h3
    have hble : Nat.ble (minN s3l 1000000001) s3h = Nat.ble s3l s3h := by
      unfold minN
      cases h1 : Nat.ble s3l 1000000001
      · dsimp only []
        have hgt : 1000000001 < s3l := lt_of_ble_false h1
        cases h2 : Nat.ble 1000000001 s3h <;> cases h4 : Nat.ble s3l s3h
        · rfl
        · have := Nat.le_of_ble_eq_true h4; omega
        · have := Nat.le_of_ble_eq_true h2; omega
        · rfl
      · rfl
    rw [hble]

theorem minN_lt_two_pow_32 (a : ℕ) : minN a 1000000001 < 2 ^ 32 := by
  have := minN_le_right a 1000000001
  omega

theorem mkS3FromLo_eq (tL tR : ℕ) (pLoT pHiT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qLoT qHiT : BTree (ℕ × ℕ × ℕ)) :
    mkS3FromLo tL tR (unpackTree MASK32 32 10 (mkS3LoP tL tR pLoT qLoT)) pHiT qHiT =
      mkS3P tL tR pLoT pHiT qLoT qHiT := by
  have hlt32 : ∀ q < 708, packS3LoVal tL tR pLoT qLoT q < 2 ^ 32 := by
    intro q _
    unfold packS3LoVal
    exact minN_lt_two_pow_32 _
  unfold mkS3FromLo mkS3P
  refine packStrictDC_congr (fun q hq => ?_) 10 0
  unfold packS3FromLoVal packS3Val
  dsimp only []
  have hget : BTree.get 10 (unpackTree MASK32 32 10 (mkS3LoP tL tR pLoT qLoT)) q =
      packS3LoVal tL tR pLoT qLoT q := by
    unfold mkS3LoP MASK32
    have h := unpackTree_packStrictDC 32 708 (packS3LoVal tL tR pLoT qLoT) hlt32 10 0 q (by omega)
    simp only [Nat.zero_add, hq, ↓reduceIte] at h
    exact h
  rw [hget]
  unfold packS3LoVal
  dsimp only []
  rw [minN_cap_1e9, ble_cap_1e9]


def checkH34LoSwar (tL tR : ℕ) (pLoT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qLoT : BTree (ℕ × ℕ × ℕ)) (h34LoColT h34HiColT : BTree ℕ) : Bool :=
  allRange 118 (fun j =>
    let cLo := BTree.get 7 h34LoColT j
    let cHi := BTree.get 7 h34HiColT j
    let (okPack, loVec, _, dlEff, _) := packH34ColAux j cLo cHi true 0 0
    match okPack with
    | false => false
    | true =>
      let (_, p2l, p3l, _) := BTree.get 10 pLoT (6 * j)
      let (q2l, q3l, _) := BTree.get 10 qLoT (6 * (j + 1))
      let jGe38 := Nat.ble 38 j
      let xloD := 3 * tL + 11520 - 16 * (144 + 12 * (j + 1))
      let xhiD := 3 * tR + 11520 - 16 * (144 + 12 * j)
      let kLoD := xloD / 8
      let kHiD := (xhiD - 1) / 8
      let g2lD := q2l * 6
      let g3lD := q3l * 12
      match checkH34HalfSwar g2lD g3lD false 1 dlEff kLoD kHiD with
      | false => false
      | true =>
        match Nat.beq j 0 with
        | true => true
        | false =>
          let xloL := 3 * tL + 11520 - 16 * (144 + 6 * j + 6 * (j + 1))
          let xhiL := 3 * tR + 11520 - 16 * (144 + 6 * (j - 1) + 6 * j)
          let kLoL := xloL / 8
          let kHiL := (xhiL - 1) / 8
          let g2lO := (match jGe38 with | true => p2l * 3 | false => 0) + q2l * 6
          let g3lO := (match jGe38 with | true => p3l * 4 | false => 0) + q3l * 12
          checkH34HalfSwar g2lO g3lO false j loVec kLoL kHiL)

def checkH34HiSwar (tL tR : ℕ) (pHiT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qHiT : BTree (ℕ × ℕ × ℕ)) (h34LoColT h34HiColT : BTree ℕ) : Bool :=
  allRange 118 (fun j =>
    let cLo := BTree.get 7 h34LoColT j
    let cHi := BTree.get 7 h34HiColT j
    let (okPack, _, hiVec, _, dhEff) := packH34ColAux j cLo cHi true 0 0
    match okPack with
    | false => false
    | true =>
      let (_, p2h, p3h, _) := BTree.get 10 pHiT (6 * (j + 1))
      let (q2h, q3h, _) := BTree.get 10 qHiT (6 * j)
      let jGe38 := Nat.ble 38 j
      let xloD := 3 * tL + 11520 - 16 * (144 + 12 * (j + 1))
      let xhiD := 3 * tR + 11520 - 16 * (144 + 12 * j)
      let kLoD := xloD / 8
      let kHiD := (xhiD - 1) / 8
      let g2hD := (match jGe38 with | true => p2h * 6 | false => 0) + q2h * 6
      let g3hD := (match jGe38 with | true => p3h * 8 | false => 0) + q3h * 12
      match checkH34HalfSwar g2hD g3hD true 1 dhEff kLoD kHiD with
      | false => false
      | true =>
        match Nat.beq j 0 with
        | true => true
        | false =>
          let xloL := 3 * tL + 11520 - 16 * (144 + 6 * j + 6 * (j + 1))
          let xhiL := 3 * tR + 11520 - 16 * (144 + 6 * (j - 1) + 6 * j)
          let kLoL := xloL / 8
          let kHiL := (xhiL - 1) / 8
          let g2hO := (match jGe38 with | true => p2h * 3 | false => 0) + q2h * 6
          let g3hO := (match jGe38 with | true => p3h * 4 | false => 0) + q3h * 12
          checkH34HalfSwar g2hO g3hO true j hiVec kLoL kHiL)

theorem checkH34Swar_of_Lo_Hi (tL tR : ℕ) (pLoT pHiT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qLoT qHiT : BTree (ℕ × ℕ × ℕ)) (h34LoColT h34HiColT : BTree ℕ)
    (hLo : checkH34LoSwar tL tR pLoT qLoT h34LoColT h34HiColT = true)
    (hHi : checkH34HiSwar tL tR pHiT qHiT h34LoColT h34HiColT = true) :
    checkH34Swar tL tR pLoT pHiT qLoT qHiT h34LoColT h34HiColT = true := by
  unfold checkH34LoSwar allRange at hLo
  unfold checkH34HiSwar allRange at hHi
  unfold checkH34Swar allRange
  refine allRangeAux_and_imp 118 0 (fun j _ _ h1 h2 => ?_) hLo hHi
  dsimp only [] at h1 h2 ⊢
  rcases hpack : packH34ColAux j (BTree.get 7 h34LoColT j) (BTree.get 7 h34HiColT j) true 0 0 with
    ⟨okPack, loVec, hiVec, dlEff, dhEff⟩
  rw [hpack] at h1 h2
  cases okPack <;> dsimp only [] at h1 h2 ⊢
  · contradiction
  · rcases hplo : BTree.get 10 pLoT (6 * j) with ⟨_, p2l, p3l, _⟩
    rcases hqlo : BTree.get 10 qLoT (6 * (j + 1)) with ⟨q2l, q3l, _⟩
    rcases hphi : BTree.get 10 pHiT (6 * (j + 1)) with ⟨_, p2h, p3h, _⟩
    rcases hqhi : BTree.get 10 qHiT (6 * j) with ⟨q2h, q3h, _⟩
    rw [hplo, hqlo] at h1
    rw [hphi, hqhi] at h2
    dsimp only [] at h1 h2 ⊢
    cases hdl : checkH34HalfSwar (q2l * 6) (q3l * 12) false 1 dlEff
      ((3 * tL + 11520 - 16 * (144 + 12 * (j + 1))) / 8)
      (((3 * tR + 11520 - 16 * (144 + 12 * j)) - 1) / 8) <;> rw [hdl] at h1
    · contradiction
    · cases hdh : checkH34HalfSwar
        ((match Nat.ble 38 j with | true => p2h * 6 | false => 0) + q2h * 6)
        ((match Nat.ble 38 j with | true => p3h * 8 | false => 0) + q3h * 12) true 1 dhEff
        ((3 * tL + 11520 - 16 * (144 + 12 * (j + 1))) / 8)
        (((3 * tR + 11520 - 16 * (144 + 12 * j)) - 1) / 8) <;> rw [hdh] at h2
      · contradiction
      · dsimp only [] at h1 h2 ⊢
        cases hbeq : Nat.beq j 0 <;> rw [hbeq] at h1 h2 <;> dsimp only [] at h1 h2 ⊢
        · rw [h1, h2]; rfl
        · rfl

def MASK66 : ℕ := (1 <<< 66) - 1
def MASK86 : ℕ := (1 <<< 86) - 1
def MASK128 : ℕ := (1 <<< 128) - 1
def MASK130 : ℕ := (1 <<< 130) - 1
def MASK170 : ℕ := (1 <<< 170) - 1

def rbPostOrig (z_packed : ℕ) (FRowT : BTree ℕ)
    (aHiP aLoSP aHiSP aHiZP azMaxP i : ℕ)
    (x : Bool × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let fRow := BTree.get 7 FRowT i
  let (okRow, daMax, lp, ln, hp, hn) := x
  let (dpL, dnL) := swarPosNeg80 G80_708 lp ln
  let (dpH, dnH) := swarPosNeg80 G80_708 hp hn
  let m1V := swarMax80 G80_708 (dpL + dnL) (dpH + dnH)
  let daDot := sumRangeN 118 (fun j =>
    Nat.land (daMax >>> (480 * j)) MASK80 * getPacked44 azMaxP j)
  let m1Dot := sumRangeN 118 (fun j =>
    let zj := getPacked20 z_packed j
    let b := 6 * j
    let sh := 480 * j
    let s :=
      Nat.land (m1V >>> sh) MASK80 * getPacked20 aHiP b +
      Nat.land (m1V >>> (sh + 80)) MASK80 * getPacked20 aHiP (b + 1) +
      Nat.land (m1V >>> (sh + 160)) MASK80 * getPacked20 aHiP (b + 2) +
      Nat.land (m1V >>> (sh + 240)) MASK80 * getPacked20 aHiP (b + 3) +
      Nat.land (m1V >>> (sh + 320)) MASK80 * getPacked20 aHiP (b + 4) +
      Nat.land (m1V >>> (sh + 400)) MASK80 * getPacked20 aHiP (b + 5)
    s * zj)
  let aRad2_i := getPacked24 aHiSP i - getPacked24 aLoSP i
  let numG := sumRangeN 118 (fun j =>
    aRad2_i * absDiffN (getPacked18 fRow j) 50000 * getPacked44 aHiZP j)
  let daTerm := divCeilN daDot 12000000000000000000
  let gVec := divCeilN m1Dot 144000000000000000000000 + divCeilN numG 288000000000000
  let okF := okRow && Nat.ble daTerm MASK32 && Nat.ble gVec MASK44
  minN daTerm MASK32 + (minN gVec MASK44 <<< 32) +
  ((match okF with | true => 1 | false => 0) <<< 76)

def rbPostFinish (okRow : Bool) (daDot m1Dot numG : ℕ) : ℕ :=
  let daTerm := divCeilN daDot 12000000000000000000
  let gVec := divCeilN m1Dot 144000000000000000000000 + divCeilN numG 288000000000000
  let okF := okRow && Nat.ble daTerm MASK32 && Nat.ble gVec MASK44
  minN daTerm MASK32 + (minN gVec MASK44 <<< 32) +
  ((match okF with | true => 1 | false => 0) <<< 76)


theorem rbPostFinish_eq (okRow : Bool) (daDot m1Dot numG : ℕ) :
    rbPostFinish okRow daDot m1Dot numG =
      (let daTerm := divCeilN daDot 12000000000000000000
       let gVec := divCeilN m1Dot 144000000000000000000000 + divCeilN numG 288000000000000
       let okF := okRow && Nat.ble daTerm MASK32 && Nat.ble gVec MASK44
       minN daTerm MASK32 + (minN gVec MASK44 <<< 32) +
       ((match okF with | true => 1 | false => 0) <<< 76)) := by
  cases okRow <;> rfl


theorem foldRangeAux_ind_v4 {α : Type} (f : α → ℕ → α) (P : ℕ → α → Prop) :
    ∀ (k s : ℕ) (acc : α),
      P s acc →
      (∀ i a, s ≤ i → i < s + k → P i a → P (i + 1) (f a i)) →
      P (s + k) (foldRangeAux f k s acc)
  | 0, s, acc, h0, _ => by unfold foldRangeAux; simpa only [Nat.add_zero] using h0
  | k + 1, s, acc, h0, hstep => by
    unfold foldRangeAux
    have h1 : P (s + 1) (f acc s) := hstep s acc (Nat.le_refl s) (by omega) h0
    have h2 := foldRangeAux_ind_v4 f P k (s + 1) (f acc s) h1
      (fun i a hi1 hi2 hp => hstep i a (by omega) (by omega) hp)
    have heq : s + 1 + k = s + (k + 1) := by omega
    rwa [heq] at h2

theorem foldRange_ind_v4 {α : Type} (n : ℕ) (init : α) (f : α → ℕ → α)
    (P : ℕ → α → Prop) (h0 : P 0 init)
    (hstep : ∀ i a, i < n → P i a → P (i + 1) (f a i)) :
    P n (foldRange n init f) := by
  unfold foldRange
  have h := foldRangeAux_ind_v4 f P n 0 init h0 (fun i a _ hi hp => hstep i a (by omega) hp)
  simpa only [Nat.zero_add] using h

theorem foldRangeAux_succ_right {α : Type} (f : α → ℕ → α) :
    ∀ (k s : ℕ) (acc : α),
      foldRangeAux f (k + 1) s acc = f (foldRangeAux f k s acc) (s + k)
  | 0, s, acc => by
    unfold foldRangeAux
    unfold foldRangeAux
    simp only [Nat.add_zero]
  | k + 1, s, acc => by
    unfold foldRangeAux
    rw [foldRangeAux_succ_right f k (s + 1) (f acc s)]
    have heq : s + 1 + k = s + (k + 1) := by omega
    rw [heq]

theorem foldRange_succ_v4 {α : Type} (k : ℕ) (init : α) (f : α → ℕ → α) :
    foldRange (k + 1) init f = f (foldRange k init f) k := by
  unfold foldRange
  simpa only [Nat.zero_add] using foldRangeAux_succ_right f k 0 init

theorem packRowBoundsSwarVal_ind_v4 (tL tR z_packed : ℕ) (FRowT : BTree ℕ)
    (aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP : ℕ)
    (h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV : ℕ)
    (h34LoT h34HiT h34LoAdjT h34HiAdjT : BTree ℕ)
    (azMaxP i : ℕ)
    (P : ℕ → Bool × ℕ × ℕ × ℕ × ℕ × ℕ → Prop)
    (hP0 : P 0 (true, 0, 0, 0, 0, 0))
    (hPstep : ∀ sk st, sk < 6 → P sk st → P (sk + 1) (
      let R0 := (3 * tR) / 16
      let L0 := (3 * tL) / 16
      let fRow := BTree.get 7 FRowT i
      let fmV := mkFMRow80 fRow
      let h34lV := BTree.get 7 h34LoT i
      let h34hV := BTree.get 7 h34HiT i
      let (okR, daM, lpA, lnA, hpA, hnA) := st
      let qk := 6 * i + sk
      let sh := 80 * qk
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
      let bdl := btBdlGet btP qk
      let bdh := btBdhGet btP qk
      let t1l := (h2lV * 100 + h34lV) * bdl
      let t1h := (h2hV * 100 + h34hV) * bdh
      let pw := getPacked40 pInfoP qk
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
              | true => BTree.get 7 h34LoAdjT ipm
              | false => BTree.get 7 h34LoT ipm
          let h34phV :=
            match Nat.ble (ipm + 1) ipx with
            | true => BTree.get 7 h34HiAdjT ipm
            | false => BTree.get 7 h34HiT ipm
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
          let bol := btBolGet btP qk
          let boh := btBohGet btP qk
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
      let al := getPacked20 aLoP qk
      let ah := getPacked20 aHiP qk
      (okR && okB, daM', lpA + posL * al, lnA + negL * ah, hpA + posH * ah, hnA + negH * al))) :
    ∃ okRow daMax lp ln hp hn,
      P 6 (okRow, daMax, lp, ln, hp, hn) ∧
      packRowBoundsSwarVal tL tR z_packed FRowT aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP
        h2HiAllV h2Hi228V h2LoAllV h2pHiAllV h2pHi228V h2pLoAllV
        h34LoT h34HiT h34LoAdjT h34HiAdjT azMaxP i =
      rbPostOrig z_packed FRowT aHiP aLoSP aHiSP aHiZP azMaxP i (okRow, daMax, lp, ln, hp, hn) := by
  delta packRowBoundsSwarVal
  extract_lets R0 L0 fRow fmV h34lV h34hV
  generalize hst_eq : foldRange 6 (true, 0, 0, 0, 0, 0) _ = st
  have hP6 : P 6 st := by
    rw [← hst_eq]
    refine foldRange_ind_v4 6 (true, 0, 0, 0, 0, 0) _ P hP0 fun sk s hsk hs => ?_
    exact hPstep sk s hsk hs
  rcases st with ⟨okRow, daMax, lp, ln, hp, hn⟩
  refine ⟨okRow, daMax, lp, ln, hp, hn, hP6, ?_⟩
  unfold rbPostOrig
  dsimp only []


theorem eq_true_of_eq {a b : Bool} (e : a = b) (ha : a = true) : b = true := by
  subst e; exact ha

theorem mkS3P_of_parts (tL tR s3LoW s3W : ℕ)
    {pLo pHi pHiF : BTree (ℕ × ℕ × ℕ × ℕ)} {qLo qHi qHiF : BTree (ℕ × ℕ × ℕ)}
    (hLo : mkS3LoP tL tR pLo qLo = s3LoW)
    (hpHi : pHiF = pHi)
    (hqHi : qHiF = qHi)
    (hHi : mkS3FromLo tL tR (unpackTree MASK32 32 10 s3LoW) pHiF qHiF = s3W) :
    mkS3P tL tR pLo pHi qLo qHi = s3W := by
  subst hLo
  rw [hpHi, hqHi] at hHi
  exact (mkS3FromLo_eq tL tR pLo pHi qLo qHi).symm.trans hHi

theorem v4_go10_ok (c : CellCert) (RRowT : BTree ℕ)
    (aHiP bTotP numRP rowBoundsP bTotW numRW rbW : ℕ)
    (hBTot : bTotP = bTotW) (hNumR : numRP = numRW) (hRB : rowBoundsP = rbW)
    (hFinZ : checkSuperKzZLe c RRowT numRW bTotW rbW = true)
    (hExp : checkExpCap c.tL_num c.al_nat aHiP = true) :
    checkCell_go10 c RRowT aHiP bTotP numRP rowBoundsP = true := by
  subst hBTot hNumR hRB
  unfold checkCell_go10
  rw [hFinZ]
  exact hExp


theorem v4_go8a_ok (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP urC2P uraP errQP eaFP : ℕ)
    (hEaF : checkEaFBounds eaFP = true)
    (hg : checkCell_go8b c FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP urC2P uraP
      (mkEaP eaFP) (mkEvP c.tL_num c.tR_num brMRowT aLoP pInfoP btP errQP)
      (mkALoSP aLoP) (mkAHiSP aHiP) = true) :
    checkCell_go8a c brMRowT FRowT RRowT h34LoColT h34HiColT
      aLoP aHiP pInfoP btP urC2P uraP errQP eaFP = true := by
  unfold checkCell_go8a
  rw [hEaF]
  exact hg

theorem v4_go7_ok (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP resP urC2P errQP : ℕ)
    (hC2 : checkC2Bounds urC2P = true)
    (hg : checkCell_go8a c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP urC2P
      (mkUraP btP resP urC2P) errQP
      (mkEaFP c.tL_num c.tR_num brMRowT aHiP pInfoP btP errQP) = true) :
    checkCell_go7 c brMRowT FRowT RRowT h34LoColT h34HiColT
      aLoP aHiP pInfoP btP resP urC2P errQP = true := by
  unfold checkCell_go7
  rw [hC2]
  exact hg

theorem v4_go6_ok (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP resP : ℕ)
    (hRes : checkResBounds resP = true)
    (hg : checkCell_go7 c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP resP
      (mkUrC2P c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP btP resP) mkErrQP = true) :
    checkCell_go6 c brMRowT FRowT RRowT h34LoColT h34HiColT
      aLoP aHiP pInfoP btP resP = true := by
  unfold checkCell_go6
  rw [hRes]
  exact hg

theorem v4_go5_ok (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP s3P btP btW : ℕ)
    (hBtEq : btP = btW)
    (hBt : checkBtBounds btW = true)
    (hg : checkCell_go6 c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP btW
      (mkResP c.tL_num c.tR_num brMRowT pInfoP s3P) = true) :
    checkCell_go5 c brMRowT FRowT RRowT h34LoColT h34HiColT
      aLoP aHiP pInfoP s3P btP = true := by
  subst hBtEq
  unfold checkCell_go5
  rw [hBt]
  exact hg

theorem v4_go4_ok (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP : ℕ) (pLoT pHiT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qLoT qHiT : BTree (ℕ × ℕ × ℕ)) (pInfoP s3P s3W : ℕ)
    (hS3Eq : s3P = s3W)
    (hS3Pos : checkS3Pos c.tL_num c.tR_num pInfoP s3W = true)
    (hFin : checkFinLo c.tL_num c.tR_num c.eta_num brMRowT aLoP pLoT pInfoP = true)
    (hH34 : checkH34Swar c.tL_num c.tR_num pLoT pHiT qLoT qHiT h34LoColT h34HiColT = true)
    (hg : checkCell_go5 c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP s3W
      (mkBtP c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP s3W) = true) :
    checkCell_go4 c brMRowT FRowT RRowT h34LoColT h34HiColT
      aLoP aHiP pLoT pHiT qLoT qHiT pInfoP s3P = true := by
  subst hS3Eq
  unfold checkCell_go4
  rw [hS3Pos, hFin, hH34]
  exact hg

theorem v4_go3_ok (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP : ℕ) (pLoT pHiT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qLoT qHiT : BTree (ℕ × ℕ × ℕ)) (pInfoP pInfoW : ℕ)
    (hPInfoEq : pInfoP = pInfoW)
    (hPInfo : checkPInfoSpan pInfoW = true)
    (hg : checkCell_go4 c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pLoT pHiT
      qLoT qHiT pInfoW (mkS3P c.tL_num c.tR_num pLoT pHiT qLoT qHiT) = true) :
    checkCell_go3 c brMRowT FRowT RRowT h34LoColT h34HiColT
      aLoP aHiP pLoT pHiT qLoT qHiT pInfoP = true := by
  subst hPInfoEq
  unfold checkCell_go3
  rw [hPInfo]
  exact hg

theorem v4_go2b_ok (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP : ℕ) (pLoT pHiT : BTree (ℕ × ℕ × ℕ × ℕ)) (pInfoW : ℕ)
    (hPInfoEq : mkPInfoP c.tL_num c.tR_num = pInfoW)
    (hPInfo : checkPInfoSpan pInfoW = true)
    (hg : checkCell_go4 c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pLoT pHiT
      (btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoP) pLoT))
      (btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiP) pHiT))
      pInfoW
      (mkS3P c.tL_num c.tR_num pLoT pHiT
        (btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoP) pLoT))
        (btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiP) pHiT))) = true) :
    checkCell_go2b c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pLoT pHiT = true :=
  v4_go3_ok c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pLoT pHiT
    _ _ (mkPInfoP c.tL_num c.tR_num) pInfoW hPInfoEq hPInfo hg

theorem v4_go2a_ok (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP aLoW aHiW : ℕ)
    (hALoEq : aLoP = aLoW) (hAHiEq : aHiP = aHiW)
    (hAB : checkABounds aLoW aHiW = true)
    (hg : checkCell_go2b c brMRowT FRowT RRowT h34LoColT h34HiColT aLoW aHiW
      (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoW)))
      (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiW))) = true) :
    checkCell_go2a c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP = true := by
  subst hALoEq hAHiEq
  unfold checkCell_go2a
  rw [hAB]
  exact hg

theorem v4_go1_ok (c : CellCert) (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (hBasic : checkBasic c brMRowT FRowT RRowT = true)
    (hg : checkCell_go2a c brMRowT FRowT RRowT h34LoColT h34HiColT
      (mkALoP c.tL_num c.tR_num brMRowT) (mkAHiP c.tL_num c.tR_num brMRowT) = true) :
    checkCell_go1 c brMRowT FRowT RRowT h34LoColT h34HiColT = true := by
  unfold checkCell_go1
  rw [hBasic]
  exact hg


section StrictEquivProofs

attribute [local irreducible]
  W_POLY OFF_RES OFF_UR D_S3_S6 C2_MUL_S3 C3_MUL_S3
  MASK18 MASK20 MASK24 MASK30 MASK32 MASK40 MASK42 MASK44
  MASK66 MASK80 MASK86 MASK96 MASK128 MASK130 MASK170 MASK_MAT
  GUARD_ALL_708 SMEAR6_POLY MASK_POLY MASK1000_POLY MASK12_POLY
  MASK6_118 GUARD6_118 C2_MUL_H34 D_H34_S6
  G80_708 ALL708_80 LO228_80 HI480_80 SMEAR6_80 MASK6_80 G6_80
  OFF_12_VEC BLO_MIN_VEC BHI_MAX_VEC FM_BASE_VEC U20_708 G20_708 U18_118 G18_118

def withNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn (Nat.add 1 n) (k 0) k

theorem withNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : withNat n k = k n := by
  have h : Nat.add 1 n = n + 1 := Nat.add_comm 1 n
  unfold withNat
  rw [h]

def withBool {α : Type} (b : Bool) (k : Bool → α) : α :=
  Bool.casesOn b (k false) (k true)

theorem withBool_eq {α : Type} (b : Bool) (k : Bool → α) : withBool b k = k b := by
  cases b <;> rfl

def withBTree {α β : Type} (t : BTree α) (k : BTree α → β) : β :=
  BTree.casesOn t (fun v => k (.leaf v)) (fun l r => k (.node l r))

theorem withBTree_eq {α β : Type} (t : BTree α) (k : BTree α → β) :
    withBTree t k = k t := by
  cases t <;> rfl

def withProd {α β γ : Type} (p : α × β) (k : α → β → γ) : γ :=
  Prod.casesOn p k

theorem withProd_eq {α β γ : Type} (p : α × β) (k : α → β → γ) :
    withProd p k = k p.1 p.2 := by
  cases p; rfl

def withList {α β : Type} (xs : List α) (k : List α → β) : β :=
  List.casesOn xs (k []) (fun h t => k (h :: t))

theorem withList_eq {α β : Type} (xs : List α) (k : List α → β) :
    withList xs k = k xs := by
  cases xs <;> rfl

def strictLeafNat (v : ℕ) : BTree ℕ :=
  withNat v BTree.leaf

theorem strictLeafNat_eq (v : ℕ) : strictLeafNat v = .leaf v :=
  withNat_eq v BTree.leaf

def strictNode {α : Type} (l r : BTree α) : BTree α :=
  withBTree l fun l' => withBTree r fun r' => .node l' r'

theorem strictNode_eq {α : Type} (l r : BTree α) : strictNode l r = .node l r := by
  unfold strictNode
  rw [withBTree_eq, withBTree_eq]

def strictPairNat (a b : ℕ) : ℕ × ℕ :=
  withNat a fun a' => withNat b fun b' => (a', b')

theorem strictPairNat_eq (a b : ℕ) : strictPairNat a b = (a, b) := by
  unfold strictPairNat
  rw [withNat_eq, withNat_eq]

def withPairNat {β : Type} (p : ℕ × ℕ) (k : (ℕ × ℕ) → β) : β :=
  match p with
  | (a, b) => withNat a fun a' => withNat b fun b' => k (a', b')

theorem withPairNat_eq {β : Type} (p : ℕ × ℕ) (k : (ℕ × ℕ) → β) :
    withPairNat p k = k p := by
  rcases p with ⟨a, b⟩
  unfold withPairNat; try dsimp only []
  rw [withNat_eq, withNat_eq]


theorem ite_true_of {α : Type} {c : Prop} [Decidable c] (h : c) (t e : α) :
    (if c then t else e) = t := by
  split
  · rfl
  · next h' => exact absurd h h'

theorem ite_false_of {α : Type} {c : Prop} [Decidable c] (h : ¬c) (t e : α) :
    (if c then t else e) = e := by
  split
  · next h' => exact absurd h' h
  · rfl

theorem match_ble_lt_eq {α : Type} (a b : ℕ) (t e : α) :
    (match Nat.ble b a with | false => t | true => e) = (if a < b then t else e) := by
  cases h : Nat.ble b a
  · have hlt : a < b := lt_of_ble_false h
    try dsimp only []
    rw [ite_true_of hlt]
  · have hle : b ≤ a := Nat.le_of_ble_eq_true h
    have hnot : ¬(a < b) := Nat.not_lt.mpr hle
    try dsimp only []
    rw [ite_false_of hnot]

def bval0 {α : Type} : BTree α → α
  | .leaf v => v
  | .node l _ => bval0 l

theorem bval0_eq_get_zero {α : Type} :
    ∀ (t : BTree α) (i : ℕ), bval0 t = BTree.get 0 t i
  | .leaf _, _ => rfl
  | .node l _, _ => by
    unfold bval0 BTree.get
    exact bval0_eq_get_zero l 0

def bgetS {α : Type} : ℕ → BTree α → ℕ → α
  | 0 => fun t _ => bval0 t
  | d + 1 => fun t i =>
    match t with
    | .leaf v => v
    | .node l r =>
      withNat (1 <<< d) fun half =>
      match Nat.ble half i with
      | false => bgetS d l i
      | true =>
        withNat (i - half) fun i' =>
        bgetS d r i'

theorem bgetS_eq {α : Type} :
    ∀ (d : ℕ) (t : BTree α) (i : ℕ), bgetS d t i = BTree.get d t i
  | 0, t, i => bval0_eq_get_zero t i
  | _ + 1, .leaf _, _ => rfl
  | d + 1, .node l r, i => by
    unfold bgetS BTree.get
    try dsimp only []
    rw [withNat_eq]
    try dsimp only []
    cases h : Nat.ble (1 <<< d) i
    · have hlt : i < (1 <<< d) := lt_of_ble_false h
      try dsimp only []
      rw [ite_true_of hlt]
      exact bgetS_eq d l i
    · have hle : (1 <<< d) ≤ i := Nat.le_of_ble_eq_true h
      have hnot : ¬(i < (1 <<< d)) := Nat.not_lt.mpr hle
      try dsimp only []
      rw [withNat_eq, ite_false_of hnot]
      exact bgetS_eq d r (i - (1 <<< d))

theorem bgetS_fn_eq {α : Type} (d : ℕ) (t : BTree α) :
    bgetS d t = BTree.get d t := by
  funext i
  exact bgetS_eq d t i


def packStrictDCS (W n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i0 =>
    match Nat.ble (i0 + 1) n with
    | true => withNat (f i0) fun v => v
    | false => 0
  | d + 1, i0 =>
    withNat (1 <<< d) fun half =>
    withNat (packStrictDCS W n f d i0) fun lo =>
    withNat (i0 + half) fun i1 =>
    match Nat.ble n i1 with
    | true => lo
    | false =>
      withNat (W * half) fun sh =>
      withNat (packStrictDCS W n f d i1) fun hi =>
      lo + (hi <<< sh)

theorem packStrictDCS_congr {W n : ℕ} {f1 f2 : ℕ → ℕ} (h : ∀ i < n, f1 i = f2 i) :
    ∀ (d i0 : ℕ), packStrictDCS W n f1 d i0 = packStrictDC W n f2 d i0
  | 0, i0 => by
    unfold packStrictDCS packStrictDC
    cases hble : Nat.ble (i0 + 1) n
    · rfl
    · try dsimp only []
      rw [withNat_eq]
      exact h i0 (Nat.le_of_ble_eq_true hble)
  | d + 1, i0 => by
    unfold packStrictDCS packStrictDC
    try dsimp only []
    rw [withNat_eq, withNat_eq, withNat_eq]
    try dsimp only []
    rw [packStrictDCS_congr h d i0]
    cases Nat.ble n (i0 + (1 <<< d))
    · try dsimp only []
      rw [withNat_eq, withNat_eq, packStrictDCS_congr h d (i0 + (1 <<< d))]
    · rfl


def mapLeafS {α : Type} (withVal : α → (α → List (BTree α)) → List (BTree α)) :
    List α → List (BTree α)
  | [] => []
  | x :: xs =>
    withVal x fun x' =>
    withList (mapLeafS withVal xs) fun rest =>
    BTree.leaf x' :: rest

theorem mapLeafS_eq {α : Type}
    (withVal : α → (α → List (BTree α)) → List (BTree α))
    (hw : ∀ (x : α) (k : α → List (BTree α)), withVal x k = k x) :
    ∀ (xs : List α), mapLeafS withVal xs = xs.map BTree.leaf
  | [] => rfl
  | x :: xs => by
    unfold mapLeafS List.map
    rw [hw, withList_eq, mapLeafS_eq withVal hw xs]

def btreePairS {α : Type} (defT : BTree α) : List (BTree α) → List (BTree α)
  | [] => []
  | [x] =>
    withBTree (strictNode x defT) fun n => [n]
  | x :: y :: rest =>
    withBTree (strictNode x y) fun n =>
    withList (btreePairS defT rest) fun tail =>
    n :: tail

theorem btreePairS_eq {α : Type} (defT : BTree α) :
    ∀ (ts : List (BTree α)), btreePairS defT ts = btreePair defT ts
  | [] => rfl
  | [x] => by
    unfold btreePairS btreePair
    rw [withBTree_eq, strictNode_eq]
  | x :: y :: rest => by
    unfold btreePairS btreePair
    rw [withBTree_eq, strictNode_eq, withList_eq, btreePairS_eq defT rest]

def btreeLevelsS {α : Type} : ℕ → BTree α → List (BTree α) → BTree α
  | 0, defT, [] => defT
  | 0, _, x :: _ => x
  | d + 1, defT, ts =>
    withBTree (strictNode defT defT) fun defT2 =>
    withList (btreePairS defT ts) fun ts2 =>
    btreeLevelsS d defT2 ts2

theorem btreeLevelsS_eq {α : Type} :
    ∀ (d : ℕ) (defT : BTree α) (ts : List (BTree α)),
      btreeLevelsS d defT ts = btreeLevels d defT ts
  | 0, _, [] => rfl
  | 0, _, _ :: _ => rfl
  | d + 1, defT, ts => by
    unfold btreeLevelsS btreeLevels
    rw [withBTree_eq, strictNode_eq, withList_eq, btreePairS_eq, btreeLevelsS_eq d]

def btreeOfListFastS {α : Type}
    (withVal : α → (α → List (BTree α)) → List (BTree α))
    (defv : α) (d : ℕ) (xs : List α) : BTree α :=
  withList (mapLeafS withVal xs) fun ts0 =>
  btreeLevelsS d (.leaf defv) ts0

theorem btreeOfListFastS_eq {α : Type}
    (withVal : α → (α → List (BTree α)) → List (BTree α))
    (hw : ∀ (x : α) (k : α → List (BTree α)), withVal x k = k x)
    (defv : α) (d : ℕ) (xs : List α) :
    btreeOfListFastS withVal defv d xs = btreeOfListFast defv d xs := by
  unfold btreeOfListFastS btreeOfListFast
  rw [withList_eq, mapLeafS_eq withVal hw, btreeLevelsS_eq]

theorem btreeOfListFastS_nat_eq (defv d : ℕ) (xs : List ℕ) :
    btreeOfListFastS withNat defv d xs = btreeOfListFast defv d xs :=
  btreeOfListFastS_eq withNat (fun x k => withNat_eq x k) defv d xs

def mulShiftMask1000S (mask1000 p c u : ℕ) : ℕ :=
  Nat.land ((p * c) <<< (W_POLY * u)) mask1000

theorem mulShiftMask1000S_eq (p c u : ℕ) :
    mulShiftMask1000S MASK1000_POLY p c u = mulShiftMask1000 p c u := rfl

def getCoeffFastS (maskPoly p t : ℕ) : ℕ :=
  Nat.land (p >>> (W_POLY * t)) maskPoly

theorem getCoeffFastS_eq (p t : ℕ) :
    getCoeffFastS MASK_POLY p t = getCoeffFast p t := rfl

def evalS3WinCellS (maskPoly w2 w3 w4 b2 b3 b4 n u v : ℕ) : ℕ × ℕ :=
  withNat (u - 16 * n) fun su =>
  withNat (v - 16 * n) fun sv =>
  withNat (16 - su) fun du =>
  withNat (16 - sv) fun dv =>
  withNat (v - u) fun dv_u =>
  withNat (dv_u * dv_u) fun dv2 =>
  withNat (match Nat.ble 145 n && Nat.ble (n + 1) 1145 with
    | true => getCoeffFastS maskPoly w2 (n - 145 - b2) | false => 0) fun c20 =>
  withNat (match Nat.ble 144 n && Nat.ble (n + 1) 1144 with
    | true => getCoeffFastS maskPoly w2 (n - 144 - b2) | false => 0) fun c21 =>
  withNat ((c20 * du + c21 * su) * C2_MUL_S3) fun fu2 =>
  withNat ((c20 * dv + c21 * sv) * C2_MUL_S3) fun fv2 =>
  withNat (match Nat.ble 218 n && Nat.ble (n + 1) 1218 with
    | true => getCoeffFastS maskPoly w3 (n - 218 - b3) | false => 0) fun c30 =>
  withNat (match Nat.ble 217 n && Nat.ble (n + 1) 1217 with
    | true => getCoeffFastS maskPoly w3 (n - 217 - b3) | false => 0) fun c31 =>
  withNat (match Nat.ble 216 n && Nat.ble (n + 1) 1216 with
    | true => getCoeffFastS maskPoly w3 (n - 216 - b3) | false => 0) fun c32 =>
  withNat ((c30 * du * du + c31 * (256 + 2 * su * du) + c32 * su * su) * (4 * C3_MUL_S3)) fun fu3 =>
  withNat ((c30 * dv * dv + c31 * (256 + 2 * sv * dv) + c32 * sv * sv) * (4 * C3_MUL_S3)) fun fv3 =>
  withNat (absDiffN (c30 + c32) (2 * c31)) fun d3 =>
  withNat (d3 * dv2 * C3_MUL_S3) fun err3 =>
  withNat (match Nat.ble 291 n && Nat.ble (n + 1) 1291 with
    | true => getCoeffFastS maskPoly w4 (n - 291 - b4) | false => 0) fun c40 =>
  withNat (match Nat.ble 290 n && Nat.ble (n + 1) 1290 with
    | true => getCoeffFastS maskPoly w4 (n - 290 - b4) | false => 0) fun c41 =>
  withNat (match Nat.ble 289 n && Nat.ble (n + 1) 1289 with
    | true => getCoeffFastS maskPoly w4 (n - 289 - b4) | false => 0) fun c42 =>
  withNat (match Nat.ble 288 n && Nat.ble (n + 1) 1288 with
    | true => getCoeffFastS maskPoly w4 (n - 288 - b4) | false => 0) fun c43 =>
  withNat (su * su) fun su2 =>
  withNat (su2 * su) fun su3 =>
  withNat (sv * sv) fun sv2 =>
  withNat (sv2 * sv) fun sv3 =>
  withNat ((c40 * du * du * du + c41 * (3 * su3 + 16384 - 96 * su2) +
    c42 * (4096 + 768 * su + 48 * su2 - 3 * su3) + c43 * su3) * 4) fun fu4 =>
  withNat ((c40 * dv * dv * dv + c41 * (3 * sv3 + 16384 - 96 * sv2) +
    c42 * (4096 + 768 * sv + 48 * sv2 - 3 * sv3) + c43 * sv3) * 4) fun fv4 =>
  withNat (maxN (absDiffN (c40 + c42) (2 * c41)) (absDiffN (c41 + c43) (2 * c42))) fun d4 =>
  withNat (48 * d4 * dv2) fun err4 =>
  withNat (fu2 + fu3 + fu4) fun fu =>
  withNat (fv2 + fv3 + fv4) fun fv =>
  withNat (err3 + err4) fun err =>
  strictPairNat ((minN fu fv - err) / D_S3_S6) (divCeilN (maxN fu fv + err) D_S3_S6)

theorem evalS3WinCellS_eq (w2 w3 w4 b2 b3 b4 n u v : ℕ) :
    evalS3WinCellS MASK_POLY w2 w3 w4 b2 b3 b4 n u v =
      evalS3WinCell w2 w3 w4 b2 b3 b4 n u v := by
  unfold evalS3WinCellS evalS3WinCell
  repeat rw [withNat_eq]
  try dsimp only []
  rw [strictPairNat_eq]
  rfl

def evalS3WinRangeS (maskPoly w2 w3 w4 b2 b3 b4 xlo xhi : ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, acc => acc
  | k + 1, n, (blo, bhi) =>
    withNat (n + 1) fun n1 =>
    withNat (maxN xlo (16 * n)) fun u =>
    withNat (minN xhi (16 * n1)) fun v =>
    withPairNat
      (match Nat.ble u v with
       | true =>
         withProd (evalS3WinCellS maskPoly w2 w3 w4 b2 b3 b4 n u v) fun lo_c hi_c =>
         strictPairNat (minN blo lo_c) (maxN bhi hi_c)
       | false => (blo, bhi))
      fun acc' =>
      evalS3WinRangeS maskPoly w2 w3 w4 b2 b3 b4 xlo xhi k n1 acc'

theorem evalS3WinRangeS_eq (w2 w3 w4 b2 b3 b4 xlo xhi : ℕ) :
    ∀ (k n : ℕ) (acc : ℕ × ℕ),
      evalS3WinRangeS MASK_POLY w2 w3 w4 b2 b3 b4 xlo xhi k n acc =
        evalS3WinRange w2 w3 w4 b2 b3 b4 xlo xhi k n acc
  | 0, _, _ => rfl
  | k + 1, n, (blo, bhi) => by
    unfold evalS3WinRangeS evalS3WinRange
    repeat rw [withNat_eq]
    rw [withPairNat_eq]
    try dsimp only []
    cases Nat.ble (maxN xlo (16 * n)) (minN xhi (16 * (n + 1)))
    · exact evalS3WinRangeS_eq w2 w3 w4 b2 b3 b4 xlo xhi k (n + 1) (blo, bhi)
    · try dsimp only []
      rw [withProd_eq, evalS3WinCellS_eq]
      rcases evalS3WinCell w2 w3 w4 b2 b3 b4 n (maxN xlo (16 * n)) (minN xhi (16 * (n + 1))) with
        ⟨_, _⟩
      try dsimp only []
      rw [strictPairNat_eq]
      exact evalS3WinRangeS_eq w2 w3 w4 b2 b3 b4 xlo xhi k (n + 1) _

def sliceWin12S (mask12Poly p base : ℕ) : ℕ :=
  Nat.land (p >>> (W_POLY * base)) mask12Poly

theorem sliceWin12S_eq (p base : ℕ) :
    sliceWin12S MASK12_POLY p base = sliceWin12 p base := rfl

def packH34ColAuxS (dH34S6 : ℕ) : ℕ → ℕ → ℕ → Bool → ℕ → ℕ → Bool × ℕ × ℕ × ℕ × ℕ
  | 0, cLo, cHi, ok, accLo, accHi =>
    withNat (Nat.land cLo MASK30) fun dl =>
    withNat (Nat.land cHi MASK30) fun dh =>
    withBool (ok && Nat.ble dl dh && Nat.ble 100 dh && Nat.ble dh 1000000000) fun dok =>
    withNat (match Nat.beq dl 0 with | true => 0 | false => (dl + 100) * dH34S6) fun dlEff =>
    withNat ((dh - 100) * dH34S6) fun dhEff =>
    (dok, accLo, accHi, dlEff, dhEff)
  | k + 1, cLo, cHi, ok, accLo, accHi =>
    withNat (Nat.land cLo MASK30) fun vl =>
    withNat (Nat.land cHi MASK30) fun vh =>
    withBool (ok && Nat.ble vl vh && Nat.ble 100 vh && Nat.ble vh 1000000000) fun ok' =>
    withNat (match Nat.beq vl 0 with | true => 0 | false => (vl + 100) * dH34S6) fun vlEff =>
    withNat ((vh - 100) * dH34S6) fun vhEff =>
    withNat (cLo >>> 30) fun cLo' =>
    withNat (cHi >>> 30) fun cHi' =>
    withNat ((accLo <<< (6 * W_POLY)) + vlEff) fun accLo' =>
    withNat ((accHi <<< (6 * W_POLY)) + vhEff) fun accHi' =>
    packH34ColAuxS dH34S6 k cLo' cHi' ok' accLo' accHi'

theorem packH34ColAuxS_eq :
    ∀ (k cLo cHi : ℕ) (ok : Bool) (accLo accHi : ℕ),
      packH34ColAuxS D_H34_S6 k cLo cHi ok accLo accHi =
        packH34ColAux k cLo cHi ok accLo accHi
  | 0, cLo, cHi, ok, accLo, accHi => by
    unfold packH34ColAuxS packH34ColAux
    repeat (first | rw [withNat_eq] | rw [withBool_eq])
  | k + 1, cLo, cHi, ok, accLo, accHi => by
    unfold packH34ColAuxS packH34ColAux
    repeat (first | rw [withNat_eq] | rw [withBool_eq])
    try dsimp only []
    exact packH34ColAuxS_eq k _ _ _ _ _

attribute [local irreducible] packH34ColAux packH34ColAuxS

def checkH34ChunksS (fuel off last : ℕ) (chk : ℕ → Bool) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match Nat.ble last off with
    | true => chk last
    | false =>
      match chk off with
      | true => withNat (off + 6) fun off6 => checkH34ChunksS fuel' off6 last chk
      | false => false

theorem checkH34ChunksS_congr {chk1 chk2 : ℕ → Bool} (h : ∀ x, chk1 x = chk2 x) :
    ∀ (fuel off last : ℕ), checkH34ChunksS fuel off last chk1 = checkH34Chunks fuel off last chk2
  | 0, _, _ => rfl
  | fuel' + 1, off, last => by
    unfold checkH34ChunksS checkH34Chunks
    cases Nat.ble last off
    · try dsimp only []
      rw [h off]
      cases chk2 off
      · rfl
      · try dsimp only []
        rw [withNat_eq]
        exact checkH34ChunksS_congr h fuel' (off + 6) last
    · exact h last

def checkH34HalfSwarS (guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34 : ℕ)
    (G2 G3 : ℕ) (isHi : Bool) (count : ℕ) (vCol : ℕ) (kLoB kHiB : ℕ) : Bool :=
  withNat (G2 <<< (865 * W_POLY)) fun c2_0 =>
  withNat (G2 <<< (864 * W_POLY)) fun c2_1 =>
  withNat (G3 <<< (938 * W_POLY)) fun c3_0 =>
  withNat (G3 <<< (937 * W_POLY)) fun c3_1 =>
  withNat (G3 <<< (936 * W_POLY)) fun c3_2 =>
  withNat (c2_0 * (16 * c2MulH34) + (c3_0 + c3_1) * 1024) fun F0 =>
  withNat ((c2_0 + c2_1) * (8 * c2MulH34) + (c3_0 + c3_1 * 6 + c3_2) * 256) fun Fh =>
  withNat (F0 >>> W_POLY) fun F1 =>
  withNat ((c3_0 + c3_2) * 64) fun Epos =>
  withNat (c3_1 * 128) fun Eneg =>
  withNat (F0 + Eneg) fun F0_pN =>
  withNat (F0 + Epos) fun F0_pP =>
  withNat (Fh + Eneg) fun Fh_pN =>
  withNat (Fh + Epos) fun Fh_pP =>
  withNat (F1 + Eneg) fun F1_pN =>
  withNat (F1 + Epos) fun F1_pP =>
  withNat ((1 <<< (6 * count * W_POLY)) - 1) fun M_k =>
  withNat (Nat.land guardAll708 M_k) fun G_k =>
  withNat (vCol * smear6Poly) fun vSm =>
  withNat ((kLoB + 1) / 2) fun nFullLo =>
  withNat ((kHiB - 1) / 2) fun nFullHi =>
  let chkChunk : ℕ → Bool := fun off =>
    withNat (off * W_POLY) fun sh =>
    match isHi with
    | false =>
      withNat (vSm + Nat.land (Epos >>> sh) M_k) fun Lp =>
      withNat (vSm + Nat.land (Eneg >>> sh) M_k) fun Ln =>
      swarLe G_k Lp (F0_pN >>> sh) && swarLe G_k Ln (F0_pP >>> sh) &&
      swarLe G_k Lp (Fh_pN >>> sh) && swarLe G_k Ln (Fh_pP >>> sh) &&
      swarLe G_k Lp (F1_pN >>> sh) && swarLe G_k Ln (F1_pP >>> sh)
    | true =>
      withNat (vSm + (Epos >>> sh)) fun Hp =>
      withNat (vSm + (Eneg >>> sh)) fun Hn =>
      swarLe G_k (Nat.land (F0_pP >>> sh) M_k) Hn && swarLe G_k (Nat.land (F0_pN >>> sh) M_k) Hp &&
      swarLe G_k (Nat.land (Fh_pP >>> sh) M_k) Hn && swarLe G_k (Nat.land (Fh_pN >>> sh) M_k) Hp &&
      swarLe G_k (Nat.land (F1_pP >>> sh) M_k) Hn && swarLe G_k (Nat.land (F1_pN >>> sh) M_k) Hp
  match Nat.ble (nFullLo + 5) nFullHi && checkH34ChunksS 6 nFullLo (nFullHi - 5) chkChunk with
  | false => false
  | true =>
    withNat (Nat.land mask6_118 M_k) fun M_sp =>
    withNat (Nat.land guard6_118 M_k) fun G_sp =>
    let okLoEdge :=
      match Nat.beq (kLoB % 2) 1 with
      | false => true
      | true =>
        withNat ((kLoB / 2) * W_POLY) fun sh =>
        match isHi with
        | false =>
          withNat (vCol + Nat.land (Epos >>> sh) M_sp) fun Lp =>
          withNat (vCol + Nat.land (Eneg >>> sh) M_sp) fun Ln =>
          swarLe G_sp Lp (Fh_pN >>> sh) && swarLe G_sp Ln (Fh_pP >>> sh) &&
          swarLe G_sp Lp (F1_pN >>> sh) && swarLe G_sp Ln (F1_pP >>> sh)
        | true =>
          withNat (vCol + (Epos >>> sh)) fun Hp =>
          withNat (vCol + (Eneg >>> sh)) fun Hn =>
          swarLe G_sp (Nat.land (Fh_pP >>> sh) M_sp) Hn && swarLe G_sp (Nat.land (Fh_pN >>> sh) M_sp) Hp &&
          swarLe G_sp (Nat.land (F1_pP >>> sh) M_sp) Hn && swarLe G_sp (Nat.land (F1_pN >>> sh) M_sp) Hp
    match okLoEdge with
    | false => false
    | true =>
      match Nat.beq (kHiB % 2) 0 with
      | false => true
      | true =>
        withNat ((kHiB / 2) * W_POLY) fun sh =>
        match isHi with
        | false =>
          withNat (vCol + Nat.land (Epos >>> sh) M_sp) fun Lp =>
          withNat (vCol + Nat.land (Eneg >>> sh) M_sp) fun Ln =>
          swarLe G_sp Lp (F0_pN >>> sh) && swarLe G_sp Ln (F0_pP >>> sh) &&
          swarLe G_sp Lp (Fh_pN >>> sh) && swarLe G_sp Ln (Fh_pP >>> sh)
        | true =>
          withNat (vCol + (Epos >>> sh)) fun Hp =>
          withNat (vCol + (Eneg >>> sh)) fun Hn =>
          swarLe G_sp (Nat.land (F0_pP >>> sh) M_sp) Hn && swarLe G_sp (Nat.land (F0_pN >>> sh) M_sp) Hp &&
          swarLe G_sp (Nat.land (Fh_pP >>> sh) M_sp) Hn && swarLe G_sp (Nat.land (Fh_pN >>> sh) M_sp) Hp

theorem checkH34HalfSwarS_eq (G2 G3 : ℕ) (isHi : Bool) (count vCol kLoB kHiB : ℕ) :
    checkH34HalfSwarS GUARD_ALL_708 SMEAR6_POLY MASK6_118 GUARD6_118 C2_MUL_H34
      G2 G3 isHi count vCol kLoB kHiB =
    checkH34HalfSwar G2 G3 isHi count vCol kLoB kHiB := by
  unfold checkH34HalfSwarS checkH34HalfSwar
  repeat rewrite [withNat_eq]
  cases isHi
  · dsimp only []
    rewrite [checkH34ChunksS_congr (fun off => by simp only [withNat_eq]; exact rfl)]
    cases (((kLoB + 1) / 2 + 5).ble ((kHiB - 1) / 2) &&
      checkH34Chunks 6 ((kLoB + 1) / 2) ((kHiB - 1) / 2 - 5) _)
    · rfl
    · (repeat rewrite [withNat_eq])
      dsimp only []
  · dsimp only []
    rewrite [checkH34ChunksS_congr (fun off => by simp only [withNat_eq]; exact rfl)]
    cases (((kLoB + 1) / 2 + 5).ble ((kHiB - 1) / 2) &&
      checkH34Chunks 6 ((kLoB + 1) / 2) ((kHiB - 1) / 2 - 5) _)
    · rfl
    · (repeat rewrite [withNat_eq])
      dsimp only []

attribute [local irreducible] checkH34HalfSwar checkH34HalfSwarS

def mkErrQPS : ℕ := packStrictDCS 30 708 errFQHiN 10 0

theorem mkErrQPS_eq : mkErrQPS = mkErrQP :=
  packStrictDCS_congr (fun _ _ => rfl) 10 0

def swarMax80S (G x y : ℕ) : ℕ :=
  withNat x fun x' =>
  withNat y fun y' =>
  withNat (Nat.land ((G + x') - y') G) fun b =>
  withNat (b - (b >>> 79)) fun m =>
  Nat.land x' m + (y' - Nat.land y' m)

theorem swarMax80S_eq (G x y : ℕ) : swarMax80S G x y = swarMax80 G x y := by
  unfold swarMax80S swarMax80
  repeat rw [withNat_eq]

def swarMin80S (G x y : ℕ) : ℕ :=
  withNat x fun x' =>
  withNat y fun y' =>
  withNat (Nat.land ((G + x') - y') G) fun b =>
  withNat (b - (b >>> 79)) fun m =>
  Nat.land y' m + (x' - Nat.land x' m)

theorem swarMin80S_eq (G x y : ℕ) : swarMin80S G x y = swarMin80 G x y := by
  unfold swarMin80S swarMin80
  repeat rw [withNat_eq]

def swarPosNeg80S (G x y : ℕ) : ℕ × ℕ :=
  withNat x fun x' =>
  withNat y fun y' =>
  withNat (Nat.land ((G + x') - y') G) fun b =>
  withNat (b - (b >>> 79)) fun m =>
  withNat (Nat.land x' m) fun xm =>
  withNat (Nat.land y' m) fun ym =>
  strictPairNat (xm - ym) ((y' - ym) - (x' - xm))

theorem swarPosNeg80S_eq (G x y : ℕ) : swarPosNeg80S G x y = swarPosNeg80 G x y := by
  unfold swarPosNeg80S swarPosNeg80
  repeat rw [withNat_eq]
  try dsimp only []
  rw [strictPairNat_eq]

/-! ### V6 Zero-BTree Shift-Streamed Verifier Definitions -/

def packListDC (W : ℕ) : ℕ → List ℕ → ℕ × List ℕ
  | 0 => fun xs =>
    match xs with
    | [] => (0, [])
    | v :: rest => (v, rest)
  | d + 1 => fun xs =>
    match packListDC W d xs with
    | (lo, xs1) =>
      match xs1 with
      | [] => (lo, [])
      | _ =>
        match packListDC W d xs1 with
        | (hi, xs2) => (lo + (hi <<< (W * (1 <<< d))), xs2)

def prependRev {α : Type} : List α → List α → List α
  | [] => fun ys => ys
  | x :: xs => fun ys => prependRev xs (x :: ys)

def unpackRevList (W mask : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0 => fun _ acc => acc
  | k + 1 => fun remBits acc =>
    withNat (Nat.land remBits mask) fun v =>
    unpackRevList W mask k (remBits >>> W) (v :: acc)


def listGetDGen {α : Type} (defv : α) : List α → ℕ → α
  | [], _ => defv
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetDGen defv xs k

def getBrRow4 (rows : List ℕ) (rk : ℕ) : ℕ :=
  match rk, rows with
  | 0, r0 :: _ => r0
  | 1, _ :: r1 :: _ => r1
  | 2, _ :: _ :: r2 :: _ => r2
  | 3, _ :: _ :: _ :: r3 :: _ => r3
  | _, _ => 0

def checkBrRowsBasic (loBr hiBr maskBr g20 : ℕ) : ℕ → List ℕ → Bool
  | 0 => fun _ => true
  | k + 1 => fun rows =>
    match rows with
    | [] => Nat.beq (Nat.land 0 g20) 0 && swarLe g20 loBr 0 && swarLe g20 0 hiBr &&
            checkBrRowsBasic loBr hiBr maskBr g20 k []
    | r :: rs =>
      withNat (Nat.land r maskBr) fun row =>
      match Nat.beq (Nat.land row g20) 0 && swarLe g20 loBr row && swarLe g20 row hiBr with
      | false => false
      | true => checkBrRowsBasic loBr hiBr maskBr g20 k rs

def checkMatRowsBasic (hiMat maskMat g18 : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0 => fun _ _ => true
  | k + 1 => fun fs rs =>
    let f0 := match fs with | f :: _ => f | [] => 0
    let r0 := match rs with | r :: _ => r | [] => 0
    let fs' := match fs with | _ :: t => t | [] => []
    let rs' := match rs with | _ :: t => t | [] => []
    withNat (Nat.land f0 maskMat) fun frow =>
    withNat (Nat.land r0 maskMat) fun rrow =>
    match Nat.beq (Nat.land frow g18) 0 && swarLe g18 frow hiMat &&
          Nat.beq (Nat.land rrow g18) 0 && swarLe g18 rrow hiMat with
    | false => false
    | true => checkMatRowsBasic hiMat maskMat g18 k fs' rs'

def checkZBasic : ℕ → ℕ → Bool
  | 0 => fun _ => true
  | k + 1 => fun zRem =>
    let zv := Nat.land zRem MASK20
    match Nat.ble 10000 zv && Nat.ble zv 1000000 with
    | false => false
    | true => checkZBasic k (zRem >>> 20)

def buildQ0Loop (tL tR al_nat : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ →
    Bool × ℕ × ℕ × List ℕ × List ℕ × List ℕ
  | 0 => fun _ _ _ _ _ mAll mFin aLoAcc aHiAcc pAcc =>
    (true, mAll, mFin, aLoAcc.reverse, aHiAcc.reverse, pAcc.reverse)
  | rem + 1 => fun q r0Rem r1Rem r2Rem r3Rem mAll mFin aLoAcc aHiAcc pAcc =>
    let b0 := Nat.land r0Rem MASK20
    let b1 := Nat.land r1Rem MASK20
    let b2 := Nat.land r2Rem MASK20
    let b3 := Nat.land r3Rem MASK20
    let m0 := regMaskN tL tR q 0
    let m1 := regMaskN tL tR q 1
    let m2 := regMaskN tL tR q 2
    let m3 := regMaskN tL tR q 3
    let lo0 := match m0 with | true => b0 | false => 350001
    let lo1 := match m1 with | true => minN lo0 b1 | false => lo0
    let lo2 := match m2 with | true => minN lo1 b2 | false => lo1
    withNat (match m3 with | true => minN lo2 b3 | false => lo2) fun alq =>
    let hi0 := match m0 with | true => b0 | false => 0
    let hi1 := match m1 with | true => maxN hi0 b1 | false => hi0
    let hi2 := match m2 with | true => maxN hi1 b2 | false => hi1
    withNat (match m3 with | true => maxN hi2 b3 | false => hi2) fun ahq =>
    withNat (packPInfoVal tL tR q) fun pw =>
    match pInfoSpanOk pw with
    | false => (false, 0, 0, [], [], [])
    | true =>
      withNat (pow1024Ceil 1228800 (1228800 - al_nat * (73 + q))) fun eq =>
      withNat (divCeilN (ahq * eq) 10000000) fun v =>
      withNat (maxN mAll v) fun mAll' =>
      withNat (match Nat.ble 228 q with | true => maxN mFin v | false => mFin) fun mFin' =>
      buildQ0Loop tL tR al_nat rem (q + 1)
        (r0Rem >>> 20) (r1Rem >>> 20) (r2Rem >>> 20) (r3Rem >>> 20)
        mAll' mFin' (alq :: aLoAcc) (ahq :: aHiAcc) (pw :: pAcc)

def checkV6Z_0 (c : CellCert) (aLoW aHiW pInfoW : ℕ) : Bool :=
  withNat U20_708 fun u20 =>
  withNat G20_708 fun g20 =>
  withNat U18_118 fun u18 =>
  withNat G18_118 fun g18 =>
  withNat (1000 * u20) fun loBr =>
  withNat (350000 * u20) fun hiBr =>
  withNat (100000 * u18) fun hiMat =>
  withNat ((1 <<< (20 * 708)) - 1) fun maskBr =>
  withNat ((1 <<< (18 * 118)) - 1) fun maskMat =>
  match Nat.ble 4800 c.tL_num && Nat.ble c.tL_num c.tR_num && Nat.ble c.tR_num 6408 &&
        Nat.ble (5 * c.c0_num) 1000 && Nat.ble c.al_nat 16 &&
        Nat.ble 100 c.eta_num && Nat.ble c.eta_num 950 &&
        checkBrRowsBasic loBr hiBr maskBr g20 4 c.brM_rows &&
        checkMatRowsBasic hiMat maskMat g18 118 c.F_rows c.R_rows &&
        checkZBasic 118 c.z_packed &&
        Nat.beq (Nat.land aLoW g20) 0 && Nat.beq (Nat.land aHiW g20) 0 &&
        swarLe g20 loBr aLoW && swarLe g20 aLoW aHiW && swarLe g20 aHiW hiBr with
  | false => false
  | true =>
    let r0 := getBrRow4 c.brM_rows 0
    let r1 := getBrRow4 c.brM_rows 1
    let r2 := getBrRow4 c.brM_rows 2
    let r3 := getBrRow4 c.brM_rows 3
    match buildQ0Loop c.tL_num c.tR_num c.al_nat 708 0 r0 r1 r2 r3 0 0 [] [] [] with
    | (false, _, _, _, _, _) => false
    | (true, mAll, mFin, aLoL, aHiL, pInfoL) =>
      Nat.beq (packListDC 20 10 aLoL).1 aLoW &&
      Nat.beq (packListDC 20 10 aHiL).1 aHiW &&
      Nat.beq (packListDC 40 10 pInfoL).1 pInfoW &&
      Nat.ble (39 * computeCW0 c.tL_num c.al_nat mAll mFin) 380000000000

-- ============================================================================
-- Slices q1a, q1b (Zero-BTree!), q1c, q2a (Zero-BTree!), q2b
-- ============================================================================

def buildS3LoFwd (mask1000 mask12Poly tL : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  | 0 => fun _ _ _ _ _ _ acc => acc
  | rem + 1 => fun u aRem p1 p2 p3 p4 acc =>
    withNat (Nat.land aRem MASK20) fun au =>
    let item :=
      match Nat.ble 228 u with
      | false => (0, 0, 0, 0, 0, 0, 0)
      | true =>
        let n_lo := (3 * tL - 16 * (73 + u)) / 16
        withNat (sliceWin12S mask12Poly p2 (n_lo - 145)) fun wp2 =>
        withNat (sliceWin12S mask12Poly p3 (n_lo - 218)) fun wp3 =>
        withNat (sliceWin12S mask12Poly p4 (n_lo - 291)) fun wp4 =>
        (au, p1, p2, p3, wp2, wp3, wp4)
    withNat (au * au) fun au2 =>
    withNat (au2 * au) fun au3 =>
    let au4 := au2 * au2
    withNat (W_POLY * u) fun s1 =>
    withNat (p1 + (match Nat.ble 1000 u with | false => au <<< s1 | true => 0)) fun np1 =>
    withNat (Nat.land (p2 + mulShiftMask1000S mask1000 p1 (2 * au) u +
      (match Nat.ble 1000 (2 * u) with | false => au2 <<< (2 * s1) | true => 0)) mask1000) fun np2 =>
    withNat (Nat.land (p3 + mulShiftMask1000S mask1000 p2 (3 * au) u +
      mulShiftMask1000S mask1000 p1 (3 * au2) (2 * u) +
      (match Nat.ble 1000 (3 * u) with | false => au3 <<< (3 * s1) | true => 0)) mask1000) fun np3 =>
    withNat (Nat.land (p4 + mulShiftMask1000S mask1000 p3 (4 * au) u +
      mulShiftMask1000S mask1000 p2 (6 * au2) (2 * u) +
      mulShiftMask1000S mask1000 p1 (4 * au3) (3 * u) +
      (match Nat.ble 1000 (4 * u) with | false => au4 <<< (4 * s1) | true => 0)) mask1000) fun np4 =>
    buildS3LoFwd mask1000 mask12Poly tL rem (u + 1) (aRem >>> 20) np1 np2 np3 np4 (item :: acc)

def evalS3LoBwd (maskPoly mask1000 mask12Poly tL tR : ℕ) :
    ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0 => fun _ _ _ _ acc => acc
  | bi1 + 1 => fun revItems q2 q3 q4 acc =>
    match revItems with
    | [] => acc
    | (abi, p1, p2, p3, wp2, wp3, wp4) :: rest =>
      let xlo := 3 * tL - 16 * (73 + bi1)
      let xhi := 3 * tR - 16 * (72 + bi1)
      withNat (xlo / 16) fun n_lo =>
      withNat (xhi / 16) fun n_hi =>
      withNat (n_lo - 145) fun b2 =>
      withNat (n_lo - 218) fun b3 =>
      withNat (n_lo - 291) fun b4 =>
      let w2l := wp2 + 2 * sliceWin12S mask12Poly q2 b2
      let w3l := wp3 + 3 * sliceWin12S mask12Poly q3 b3
      let w4l := wp4 + 4 * sliceWin12S mask12Poly q4 b4
      let vlo := (evalS3WinRangeS maskPoly w2l w3l w4l b2 b3 b4 xlo xhi (n_hi + 1 - n_lo) n_lo
        (1000000000000000000, 0)).1
      withNat (minN (vlo - 100) 1000000001) fun v =>
      match Nat.ble 228 bi1 with
      | true =>
        withNat (Nat.land (q2 + mulShiftMask1000S mask1000 p1 abi bi1) mask1000) fun nq2 =>
        withNat (Nat.land (q3 + mulShiftMask1000S mask1000 p2 abi bi1) mask1000) fun nq3 =>
        withNat (Nat.land (q4 + mulShiftMask1000S mask1000 p3 abi bi1) mask1000) fun nq4 =>
        evalS3LoBwd maskPoly mask1000 mask12Poly tL tR bi1 rest nq2 nq3 nq4 (v :: acc)
      | false =>
        evalS3LoBwd maskPoly mask1000 mask12Poly tL tR bi1 rest q2 q3 q4 (v :: acc)

def checkV6Z_1a_S3Lo (c : CellCert) (aLoW s3LoW : ℕ) : Bool :=
  withNat MASK_POLY fun maskPoly =>
  withNat MASK1000_POLY fun mask1000 =>
  withNat MASK12_POLY fun mask12Poly =>
  let revItems := buildS3LoFwd mask1000 mask12Poly c.tL_num 708 0 aLoW 0 0 0 0 []
  let vals := evalS3LoBwd maskPoly mask1000 mask12Poly c.tL_num c.tR_num 708 revItems 0 0 0 []
  Nat.beq (packListDC 32 10 vals).1 s3LoW

-- Zero-BTree m1FinNat helper (shifts rkRow >>> (20 * qpm) once, then steps >>> 20 <= 17 times!)
def m1FinPartnerLoop (tL tR q : ℕ) : ℕ → ℕ → ℕ → Bool → ℕ → ℕ
  | 0 => fun _ _ fnd mn => match fnd with | true => mn | false => 0
  | k + 1 => fun qp rkRem fnd mn =>
    let av := Nat.land rkRem MASK20
    match Nat.ble (qp + 1) q && isPartnerN tL tR q qp with
    | true =>
      let mn' := match fnd with | true => minN mn av | false => av
      m1FinPartnerLoop tL tR q k (qp + 1) (rkRem >>> 20) true mn'
    | false =>
      m1FinPartnerLoop tL tR q k (qp + 1) (rkRem >>> 20) fnd mn

def m1FinShift (tL tR br1 br2 br3 pw q : ℕ) : ℕ :=
  match Nat.ble (16 * (145 + q) + 1) (3 * tL) && Nat.ble (3 * tR + 1) (16 * (144 + 2 * q)) with
  | false => 0
  | true =>
    let qpm := pInfoQpm pw
    let qpx := pInfoQpx pw
    match Nat.ble qpm qpx with
    | false => 0
    | true =>
      let rkRow := match partnerRegN q with | 1 => br1 | 2 => br2 | _ => br3
      m1FinPartnerLoop tL tR q (qpx + 1 - qpm) qpm (rkRow >>> (20 * qpm)) false 350001

def checkFinLoShiftAux (maskPoly mask1000 mask12Poly tL tR eta_num br1 br2 br3 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => fun _ _ _ _ _ _ _ => true
  | rem + 1 => fun u aRem pInfoRem p1 p2 p3 p4 =>
    withNat (Nat.land aRem MASK20) fun au =>
    withNat (Nat.land pInfoRem MASK40) fun pw =>
    let okHere :=
      match Nat.ble 228 u with
      | false => true
      | true =>
        let ylo := 3 * tL - 16 * (73 + u)
        let yhi := 3 * tR - 16 * (72 + u)
        withNat (ylo / 16) fun n_lo =>
        withNat (yhi / 16) fun n_hi =>
        withNat (n_lo - 145) fun b2 =>
        withNat (n_lo - 218) fun b3 =>
        withNat (n_lo - 291) fun b4 =>
        withNat (m1FinShift tL tR br1 br2 br3 pw u) fun m1 =>
        let w2 := sliceWin12S mask12Poly p2 b2
        let w3 := sliceWin12S mask12Poly p3 b3
        let w4 := sliceWin12S mask12Poly p4 b4
        let vlo := (evalS3WinRangeS maskPoly w2 w3 w4 b2 b3 b4 ylo yhi (n_hi + 1 - n_lo) n_lo
          (1000000000000000000, 0)).1
        let lhs := rstarHiN u (2 * (72 + u)) + errFQHiN u
        withNat ((au * (m1 * 100 + vlo)) / 10000) fun prod =>
        Nat.ble (n_hi - n_lo) 8 && Nat.ble 101 prod && Nat.ble lhs ((1000 - eta_num) * (prod - 100))
    match okHere with
    | false => false
    | true =>
      withNat (au * au) fun au2 =>
      withNat (au2 * au) fun au3 =>
      let au4 := au2 * au2
      withNat (W_POLY * u) fun s1 =>
      withNat (p1 + (match Nat.ble 1000 u with | false => au <<< s1 | true => 0)) fun np1 =>
      withNat (Nat.land (p2 + mulShiftMask1000S mask1000 p1 (2 * au) u +
        (match Nat.ble 1000 (2 * u) with | false => au2 <<< (2 * s1) | true => 0)) mask1000) fun np2 =>
      withNat (Nat.land (p3 + mulShiftMask1000S mask1000 p2 (3 * au) u +
        mulShiftMask1000S mask1000 p1 (3 * au2) (2 * u) +
        (match Nat.ble 1000 (3 * u) with | false => au3 <<< (3 * s1) | true => 0)) mask1000) fun np3 =>
      withNat (Nat.land (p4 + mulShiftMask1000S mask1000 p3 (4 * au) u +
        mulShiftMask1000S mask1000 p2 (6 * au2) (2 * u) +
        mulShiftMask1000S mask1000 p1 (4 * au3) (3 * u) +
        (match Nat.ble 1000 (4 * u) with | false => au4 <<< (4 * s1) | true => 0)) mask1000) fun np4 =>
      checkFinLoShiftAux maskPoly mask1000 mask12Poly tL tR eta_num br1 br2 br3
        rem (u + 1) (aRem >>> 20) (pInfoRem >>> 40) np1 np2 np3 np4

def checkV6Z_1b_FinLo (c : CellCert) (aLoW pInfoW : ℕ) : Bool :=
  withNat MASK_POLY fun maskPoly =>
  withNat MASK1000_POLY fun mask1000 =>
  withNat MASK12_POLY fun mask12Poly =>
  let br1 := getBrRow4 c.brM_rows 1
  let br2 := getBrRow4 c.brM_rows 2
  let br3 := getBrRow4 c.brM_rows 3
  checkFinLoShiftAux maskPoly mask1000 mask12Poly c.tL_num c.tR_num c.eta_num
    br1 br2 br3 708 0 aLoW pInfoW 0 0 0 0

-- Zero-BTree q2a (pops s3LoRev list directly instead of unpacking s3LoT BTree!)
def buildS3HiFwd (mask1000 mask12Poly tL : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  | 0 => fun _ _ _ _ _ _ acc => acc
  | rem + 1 => fun u aRem p1 p2 p3 p4 acc =>
    withNat (Nat.land aRem MASK20) fun au =>
    withNat (au * au) fun au2 =>
    withNat (au2 * au) fun au3 =>
    let au4 := au2 * au2
    withNat (W_POLY * u) fun s1 =>
    withNat (p1 + (match Nat.ble 1000 u with | false => au <<< s1 | true => 0)) fun np1 =>
    withNat (Nat.land (p2 + mulShiftMask1000S mask1000 p1 (2 * au) u +
      (match Nat.ble 1000 (2 * u) with | false => au2 <<< (2 * s1) | true => 0)) mask1000) fun np2 =>
    withNat (Nat.land (p3 + mulShiftMask1000S mask1000 p2 (3 * au) u +
      mulShiftMask1000S mask1000 p1 (3 * au2) (2 * u) +
      (match Nat.ble 1000 (3 * u) with | false => au3 <<< (3 * s1) | true => 0)) mask1000) fun np3 =>
    withNat (Nat.land (p4 + mulShiftMask1000S mask1000 p3 (4 * au) u +
      mulShiftMask1000S mask1000 p2 (6 * au2) (2 * u) +
      mulShiftMask1000S mask1000 p1 (4 * au3) (3 * u) +
      (match Nat.ble 1000 (4 * u) with | false => au4 <<< (4 * s1) | true => 0)) mask1000) fun np4 =>
    let item :=
      match Nat.ble 228 u with
      | false => (0, 0, 0, 0, 0, 0, 0)
      | true =>
        let n_lo := (3 * tL - 16 * (73 + u)) / 16
        withNat (sliceWin12S mask12Poly np2 (n_lo - 145)) fun wp2 =>
        withNat (sliceWin12S mask12Poly np3 (n_lo - 218)) fun wp3 =>
        withNat (sliceWin12S mask12Poly np4 (n_lo - 291)) fun wp4 =>
        (au, np1, np2, np3, wp2, wp3, wp4)
    buildS3HiFwd mask1000 mask12Poly tL rem (u + 1) (aRem >>> 20) np1 np2 np3 np4 (item :: acc)

def evalS3HiBwdZ (maskPoly mask1000 mask12Poly tL tR : ℕ) :
    ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → List ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0 => fun _ _ _ _ _ acc => acc
  | bi1 + 1 => fun revItems s3LoRev q2 q3 q4 acc =>
    match revItems, s3LoRev with
    | (abi, np1, np2, np3, wp2, wp3, wp4) :: rest, r :: restLo =>
      let nq2 := match Nat.ble 228 bi1 with
        | true => Nat.land (q2 + mulShiftMask1000S mask1000 np1 abi bi1) mask1000 | false => q2
      let nq3 := match Nat.ble 228 bi1 with
        | true => Nat.land (q3 + mulShiftMask1000S mask1000 np2 abi bi1) mask1000 | false => q3
      let nq4 := match Nat.ble 228 bi1 with
        | true => Nat.land (q4 + mulShiftMask1000S mask1000 np3 abi bi1) mask1000 | false => q4
      withNat nq2 fun nq2' =>
      withNat nq3 fun nq3' =>
      withNat nq4 fun nq4' =>
      let xlo := 3 * tL - 16 * (73 + bi1)
      let xhi := 3 * tR - 16 * (72 + bi1)
      withNat (xlo / 16) fun n_lo =>
      withNat (xhi / 16) fun n_hi =>
      withNat (n_lo - 145) fun b2 =>
      withNat (n_lo - 218) fun b3 =>
      withNat (n_lo - 291) fun b4 =>
      let w2h := wp2 + 2 * sliceWin12S mask12Poly nq2' b2
      let w3h := wp3 + 3 * sliceWin12S mask12Poly nq3' b3
      let w4h := wp4 + 4 * sliceWin12S mask12Poly nq4' b4
      let vhi := (evalS3WinRangeS maskPoly w2h w3h w4h b2 b3 b4 xlo xhi (n_hi + 1 - n_lo) n_lo
        (1000000000000000000, 0)).2
      withNat (vhi + 100) fun s3h =>
      let okWin := Nat.ble (n_hi - n_lo) 8 && Nat.ble r s3h && Nat.ble s3h 1000000000
      withNat (minN r 1000000000 + (minN s3h 1000000000 <<< 32) +
        ((match okWin with | true => 1 | false => 0) <<< 64)) fun v =>
      evalS3HiBwdZ maskPoly mask1000 mask12Poly tL tR bi1 rest restLo nq2' nq3' nq4' (v :: acc)
    | _, _ => acc

def checkV6Z_2a_S3Hi (c : CellCert) (aHiW s3LoW s3W : ℕ) : Bool :=
  withNat MASK_POLY fun maskPoly =>
  withNat MASK1000_POLY fun mask1000 =>
  withNat MASK12_POLY fun mask12Poly =>
  let s3LoRev := unpackRevList 32 MASK32 708 s3LoW []
  let revItems := buildS3HiFwd mask1000 mask12Poly c.tL_num 708 0 aHiW 0 0 0 0 []
  let vals := evalS3HiBwdZ maskPoly mask1000 mask12Poly c.tL_num c.tR_num 708 revItems s3LoRev 0 0 0 []
  Nat.beq (packListDC 66 10 vals).1 s3W

-- Zero-BTree q1c & q2b using checkH34HalfSwarS and reversed h34Lo_cols / h34Hi_cols lists!
def padRev118 : ℕ → List ℕ → List ℕ → List ℕ
  | 0 => fun _ acc => acc
  | k + 1 => fun xs acc =>
    match xs with
    | x :: rest => padRev118 k rest (x :: acc)
    | [] => padRev118 k [] (0 :: acc)

def buildH34LoFwd (mask1000 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)
  | 0 => fun _ _ _ _ _ revU p6Rev => (revU, p6Rev)
  | rem + 1 => fun u aRem p1 p2 p3 revU p6Rev =>
    withNat (Nat.land aRem MASK20) fun au =>
    let uItem := match Nat.ble 228 u with | true => (au, p1, p2) | false => (0, 0, 0)
    let p6Rev' := match Nat.beq (u % 6) 0 with
      | true =>
        match Nat.ble 228 u with
        | true => (p2, p3) :: p6Rev
        | false => (0, 0) :: p6Rev
      | false => p6Rev
    withNat (au * au) fun au2 =>
    withNat (W_POLY * u) fun s1 =>
    withNat (p1 + (match Nat.ble 1000 u with | false => au <<< s1 | true => 0)) fun np1 =>
    withNat (Nat.land (p2 + mulShiftMask1000S mask1000 p1 (2 * au) u +
      (match Nat.ble 1000 (2 * u) with | false => au2 <<< (2 * s1) | true => 0)) mask1000) fun np2 =>
    withNat (Nat.land (p3 + mulShiftMask1000S mask1000 p2 (3 * au) u +
      mulShiftMask1000S mask1000 p1 (3 * au2) (2 * u) +
      (match Nat.ble 1000 (3 * u) with | false => (au2 * au) <<< (3 * s1) | true => 0)) mask1000) fun np3 =>
    buildH34LoFwd mask1000 rem (u + 1) (aRem >>> 20) np1 np2 np3 (uItem :: revU) p6Rev'

def h34LoColComb (r : Bool × ℕ × ℕ × ℕ × ℕ) (fD : ℕ → Bool) (j : ℕ) (fO : ℕ → Bool) : Bool :=
  match r with
  | (false, _, _, _, _) => false
  | (true, loVec, _, dlEff, _) =>
    match fD dlEff with
    | false => false
    | true =>
      match Nat.beq j 0 with
      | true => true
      | false => fO loVec

theorem h34LoColComb_congr {r1 r2 : Bool × ℕ × ℕ × ℕ × ℕ} {fD1 fD2 : ℕ → Bool}
    {j : ℕ} {fO1 fO2 : ℕ → Bool}
    (hr : r1 = r2) (hD : ∀ x, fD1 x = fD2 x) (hO : ∀ x, fO1 x = fO2 x) :
    h34LoColComb r1 fD1 j fO1 = h34LoColComb r2 fD2 j fO2 := by
  subst hr
  rcases r1 with ⟨okP, loVec, hiVec, dlEff, dhEff⟩
  cases okP
  · rfl
  · simp only [h34LoColComb, hD, hO]

def h34LoColStep (dH34S6 guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34 tL tR jLo jHi bi : ℕ)
    (p6Rev : List (ℕ × ℕ)) (colsLoRev colsHiRev : List ℕ) (q2 q3 : ℕ) :
    Bool × List (ℕ × ℕ) × List ℕ × List ℕ :=
  match Nat.beq ((bi + 1) % 6) 0 with
  | false => (true, p6Rev, colsLoRev, colsHiRev)
  | true =>
    match p6Rev, colsLoRev, colsHiRev with
    | (p2j, p3j) :: restP6, cLo :: restCLo, cHi :: restCHi =>
      let j := bi / 6
      let ok := match Nat.ble jLo j && Nat.ble j jHi with
      | false => true
      | true =>
        let jGe38 := Nat.ble 38 j
        let kLoD := (3 * tL + 11520 - 16 * (144 + 12 * (j + 1))) / 8
        let kHiD := ((3 * tR + 11520 - 16 * (144 + 12 * j)) - 1) / 8
        h34LoColComb (packH34ColAuxS dH34S6 j cLo cHi true 0 0)
          (fun dlEff => checkH34HalfSwarS guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34
            (q2 * 6) (q3 * 12) false 1 dlEff kLoD kHiD)
          j
          (fun loVec => checkH34HalfSwarS guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34
            ((match jGe38 with | true => p2j * 3 | false => 0) + q2 * 6)
            ((match jGe38 with | true => p3j * 4 | false => 0) + q3 * 12)
            false j loVec
            ((3 * tL + 11520 - 16 * (144 + 6 * j + 6 * (j + 1))) / 8)
            (((3 * tR + 11520 - 16 * (144 + 6 * (j - 1) + 6 * j)) - 1) / 8))
      (ok, restP6, restCLo, restCHi)
    | _, _, _ => (false, [], [], [])

def checkH34LoBwdZ (mask1000 dH34S6 guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34
    tL tR jLo jHi : ℕ) :
    ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → List ℕ → List ℕ → ℕ → ℕ → Bool
  | 0 => fun _ _ _ _ _ _ => true
  | bi + 1 => fun revU p6Rev colsLoRev colsHiRev q2 q3 =>
    match revU with
    | [] => false
    | (abi, p1, p2) :: restU =>
      match h34LoColStep dH34S6 guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34
          tL tR jLo jHi bi p6Rev colsLoRev colsHiRev q2 q3 with
      | (false, _, _, _) => false
      | (true, p6RevNext, colsLoNext, colsHiNext) =>
        match Nat.ble (6 * jLo) bi with
        | false => true
        | true =>
          match Nat.ble 228 bi with
          | true =>
            withNat (Nat.land (q2 + mulShiftMask1000S mask1000 p1 abi bi) mask1000) fun nq2 =>
            withNat (Nat.land (q3 + mulShiftMask1000S mask1000 p2 abi bi) mask1000) fun nq3 =>
            checkH34LoBwdZ mask1000 dH34S6 guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34
              tL tR jLo jHi bi restU p6RevNext colsLoNext colsHiNext nq2 nq3
          | false =>
            checkH34LoBwdZ mask1000 dH34S6 guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34
              tL tR jLo jHi bi restU p6RevNext colsLoNext colsHiNext q2 q3

def checkV6Z_1c_H34Lo (c : CellCert) (aLoW jLo jHi : ℕ) : Bool :=
  withNat MASK1000_POLY fun mask1000 =>
  withNat D_H34_S6 fun dH34S6 =>
  withNat GUARD_ALL_708 fun guardAll708 =>
  withNat SMEAR6_POLY fun smear6Poly =>
  withNat MASK6_118 fun mask6_118 =>
  withNat GUARD6_118 fun guard6_118 =>
  withNat C2_MUL_H34 fun c2MulH34 =>
  let colsLoRev := padRev118 118 c.h34Lo_cols []
  let colsHiRev := padRev118 118 c.h34Hi_cols []
  match buildH34LoFwd mask1000 708 0 aLoW 0 0 0 [] [] with
  | (revU, p6Rev) =>
    checkH34LoBwdZ mask1000 dH34S6 guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34
      c.tL_num c.tR_num jLo jHi 708 revU p6Rev colsLoRev colsHiRev 0 0

def buildH34HiFwd (mask1000 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)
  | 0 => fun _ _ _ _ _ revU p6Rev => (revU, p6Rev)
  | rem + 1 => fun u aRem p1 p2 p3 revU p6Rev =>
    withNat (Nat.land aRem MASK20) fun au =>
    withNat (au * au) fun au2 =>
    withNat (W_POLY * u) fun s1 =>
    withNat (p1 + (match Nat.ble 1000 u with | false => au <<< s1 | true => 0)) fun np1 =>
    withNat (Nat.land (p2 + mulShiftMask1000S mask1000 p1 (2 * au) u +
      (match Nat.ble 1000 (2 * u) with | false => au2 <<< (2 * s1) | true => 0)) mask1000) fun np2 =>
    withNat (Nat.land (p3 + mulShiftMask1000S mask1000 p2 (3 * au) u +
      mulShiftMask1000S mask1000 p1 (3 * au2) (2 * u) +
      (match Nat.ble 1000 (3 * u) with | false => (au2 * au) <<< (3 * s1) | true => 0)) mask1000) fun np3 =>
    let uItem := match Nat.ble 228 u with | true => (au, np1, np2) | false => (0, 0, 0)
    let p6Rev' := match Nat.beq ((u + 1) % 6) 0 with
      | true =>
        match Nat.ble 38 (u / 6) with
        | true => (np2, np3) :: p6Rev
        | false => (0, 0) :: p6Rev
      | false => p6Rev
    buildH34HiFwd mask1000 rem (u + 1) (aRem >>> 20) np1 np2 np3 (uItem :: revU) p6Rev'

def h34HiColComb (r : Bool × ℕ × ℕ × ℕ × ℕ) (fD : ℕ → Bool) (j : ℕ) (fO : ℕ → Bool) : Bool :=
  match r with
  | (false, _, _, _, _) => false
  | (true, _, hiVec, _, dhEff) =>
    match fD dhEff with
    | false => false
    | true =>
      match Nat.beq j 0 with
      | true => true
      | false => fO hiVec

theorem h34HiColComb_congr {r1 r2 : Bool × ℕ × ℕ × ℕ × ℕ} {fD1 fD2 : ℕ → Bool}
    {j : ℕ} {fO1 fO2 : ℕ → Bool}
    (hr : r1 = r2) (hD : ∀ x, fD1 x = fD2 x) (hO : ∀ x, fO1 x = fO2 x) :
    h34HiColComb r1 fD1 j fO1 = h34HiColComb r2 fD2 j fO2 := by
  subst hr
  rcases r1 with ⟨okP, loVec, hiVec, dlEff, dhEff⟩
  cases okP
  · rfl
  · simp only [h34HiColComb, hD, hO]

def h34HiColStep (dH34S6 guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34 tL tR jLo jHi bi : ℕ)
    (p6Rev : List (ℕ × ℕ)) (colsLoRev colsHiRev : List ℕ) (nq2' nq3' : ℕ) :
    Bool × List (ℕ × ℕ) × List ℕ × List ℕ :=
  match Nat.beq (bi % 6) 0 && Nat.ble bi 702 with
  | false => (true, p6Rev, colsLoRev, colsHiRev)
  | true =>
    match p6Rev, colsLoRev, colsHiRev with
    | (p2j1, p3j1) :: restP6, cLo :: restCLo, cHi :: restCHi =>
      let j := bi / 6
      let ok := match Nat.ble jLo j && Nat.ble j jHi with
      | false => true
      | true =>
        let jGe38 := Nat.ble 38 j
        let kLoD := (3 * tL + 11520 - 16 * (144 + 12 * (j + 1))) / 8
        let kHiD := ((3 * tR + 11520 - 16 * (144 + 12 * j)) - 1) / 8
        h34HiColComb (packH34ColAuxS dH34S6 j cLo cHi true 0 0)
          (fun dhEff => checkH34HalfSwarS guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34
            ((match jGe38 with | true => p2j1 * 6 | false => 0) + nq2' * 6)
            ((match jGe38 with | true => p3j1 * 8 | false => 0) + nq3' * 12)
            true 1 dhEff kLoD kHiD)
          j
          (fun hiVec => checkH34HalfSwarS guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34
            ((match jGe38 with | true => p2j1 * 3 | false => 0) + nq2' * 6)
            ((match jGe38 with | true => p3j1 * 4 | false => 0) + nq3' * 12)
            true j hiVec
            ((3 * tL + 11520 - 16 * (144 + 6 * j + 6 * (j + 1))) / 8)
            (((3 * tR + 11520 - 16 * (144 + 6 * (j - 1) + 6 * j)) - 1) / 8))
      (ok, restP6, restCLo, restCHi)
    | _, _, _ => (false, [], [], [])

def checkH34HiBwdZ (mask1000 dH34S6 guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34
    tL tR jLo jHi : ℕ) :
    ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ) → List ℕ → List ℕ → ℕ → ℕ → Bool
  | 0 => fun _ _ _ _ _ _ => true
  | bi + 1 => fun revU p6Rev colsLoRev colsHiRev q2 q3 =>
    match revU with
    | [] => false
    | (abi, np1, np2) :: restU =>
      let nq2 := match Nat.ble 228 bi with
        | true => Nat.land (q2 + mulShiftMask1000S mask1000 np1 abi bi) mask1000 | false => q2
      let nq3 := match Nat.ble 228 bi with
        | true => Nat.land (q3 + mulShiftMask1000S mask1000 np2 abi bi) mask1000 | false => q3
      withNat nq2 fun nq2' =>
      withNat nq3 fun nq3' =>
      match h34HiColStep dH34S6 guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34
          tL tR jLo jHi bi p6Rev colsLoRev colsHiRev nq2' nq3' with
      | (false, _, _, _) => false
      | (true, p6RevNext, colsLoNext, colsHiNext) =>
        match Nat.ble (6 * jLo + 1) bi with
        | false => true
        | true =>
          checkH34HiBwdZ mask1000 dH34S6 guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34
            tL tR jLo jHi bi restU p6RevNext colsLoNext colsHiNext nq2' nq3'

def checkV6Z_2b_H34Hi (c : CellCert) (aHiW jLo jHi : ℕ) : Bool :=
  withNat MASK1000_POLY fun mask1000 =>
  withNat D_H34_S6 fun dH34S6 =>
  withNat GUARD_ALL_708 fun guardAll708 =>
  withNat SMEAR6_POLY fun smear6Poly =>
  withNat MASK6_118 fun mask6_118 =>
  withNat GUARD6_118 fun guard6_118 =>
  withNat C2_MUL_H34 fun c2MulH34 =>
  let colsLoRev := padRev118 118 c.h34Lo_cols []
  let colsHiRev := padRev118 118 c.h34Hi_cols []
  match buildH34HiFwd mask1000 708 0 aHiW 0 0 0 [] [] with
  | (revU, p6Rev) =>
    checkH34HiBwdZ mask1000 dH34S6 guardAll708 smear6Poly mask6_118 guard6_118 c2MulH34
      c.tL_num c.tR_num jLo jHi 708 revU p6Rev colsLoRev colsHiRev 0 0

-- ============================================================================
-- Slice q3 (Zero-BTree Shift-Streamed!):
-- Test BOTH 1-slice `checkV6Z_3_All` (ZERO extra witnesses!) and 2-slice `checkV6Z_3a` + `checkV6Z_3b`
-- ============================================================================

def s3BtPartnerLoop (tL tR q s3l : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool → ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ × ℕ × ℕ
  | 0 => fun _ _ _ ok al ah sl sh => (ok, al, ah, sl, sh)
  | k + 1 => fun qp rkRem s3Rem ok al ah sl sh =>
    match isPartnerN tL tR q qp with
    | false => s3BtPartnerLoop tL tR q s3l k (qp + 1) (rkRem >>> 20) (s3Rem >>> 66) ok al ah sl sh
    | true =>
      let av := Nat.land rkRem MASK20
      let ql := Nat.land s3Rem MASK32
      let qh := Nat.land (s3Rem >>> 32) MASK32
      match ok && Nat.ble 1 (s3l + ql) with
      | false => (false, 0, 0, 0, 0)
      | true =>
        s3BtPartnerLoop tL tR q s3l k (qp + 1) (rkRem >>> 20) (s3Rem >>> 66)
          true (minN al av) (maxN ah av) (minN sl ql) (maxN sh qh)

def resPartnerLoop (tL tR q r : ℕ) :
    ℕ → ℕ → ℕ → Bool → ℕ → ℕ → Bool × ℕ × ℕ
  | 0 => fun _ _ fnd al ah => (fnd, al, ah)
  | k + 1 => fun qp rkRem fnd al ah =>
    match isPartnerN tL tR q qp && partnerInRegN r qp with
    | false => resPartnerLoop tL tR q r k (qp + 1) (rkRem >>> 20) fnd al ah
    | true =>
      let av := Nat.land rkRem MASK20
      let al' := match fnd with | true => minN al av | false => av
      let ah' := match fnd with | true => maxN ah av | false => av
      resPartnerLoop tL tR q r k (qp + 1) (rkRem >>> 20) true al' ah'

def akMinMax3 (tL tR q b1 b2 b3 defLo defHi : ℕ) : ℕ × ℕ :=
  let (f1, l1, h1) := match regMaskN tL tR q 1 with
    | true => (true, b1, b1) | false => (false, 350001, 0)
  let (f2, l2, h2) := match regMaskN tL tR q 2 with
    | true => (true, match f1 with | true => minN l1 b2 | false => b2,
                     match f1 with | true => maxN h1 b2 | false => b2)
    | false => (f1, l1, h1)
  let (f3, l3, h3) := match regMaskN tL tR q 3 with
    | true => (true, match f2 with | true => minN l2 b3 | false => b3,
                     match f2 with | true => maxN h2 b3 | false => b3)
    | false => (f2, l2, h2)
  match f3 with
  | true => (l3, h3)
  | false => (defLo, defHi)

def btResStepZ (tL tR br1 br2 br3 s3P q aLoRem aHiRem pInfoRem s3Rem r0Rem r1Rem r2Rem r3Rem : ℕ) :
    Bool × ℕ × ℕ :=
  let al := Nat.land aLoRem MASK20
  let ah := Nat.land aHiRem MASK20
  let pw := Nat.land pInfoRem MASK40
  let s3l := Nat.land s3Rem MASK32
  let s3h := Nat.land (s3Rem >>> 32) MASK32
  let s3ok := Nat.beq (Nat.land (s3Rem >>> 64) 1) 1
  let sp := pInfoStrictP pw
  let qpm := pInfoQpm pw
  let qpx := pInfoQpx pw
  let rk := partnerRegN q
  let rkRow := match rk with | 1 => br1 | 2 => br2 | _ => br3
  let cnt := match Nat.ble qpm qpx with | true => qpx + 1 - qpm | false => 0
  let rkSh := rkRow >>> (20 * qpm)
  match s3BtPartnerLoop tL tR q s3l cnt qpm rkSh (s3P >>> (66 * qpm))
          (s3ok && (sp || Nat.ble 1 s3l)) 350001 0 1000000000000 0 with
  | (false, _, _, _, _) => (false, 0, 0)
  | (true, a2l_raw, a2h_raw, s2l, s2h) =>
    let b0 := Nat.land r0Rem MASK20
    let b1 := Nat.land r1Rem MASK20
    let b2 := Nat.land r2Rem MASK20
    let b3 := Nat.land r3Rem MASK20
    let (bdl, bdh, bol, boh, dok) :=
      match pInfoHasP pw with
      | false =>
        (1000000000000 / s3h, divCeilN 1000000000000 s3l, 0, 0, Nat.ble 1 s3l)
      | true =>
        let a2l := match sp with | true => a2l_raw * 100 | false => 0
        let a2h := a2h_raw * 100
        let (akl0, akh0) := akMinMax3 tL tR q b1 b2 b3 al ah
        let akl := akl0 * 100
        let akh := akh0 * 100
        let ul := (s2l * 1000000) / (s2l + akh)
        let uh := divCeilN (s2h * 1000000) (s2h + akl)
        let denom_lo := s3l + (a2l * ul) / 1000000
        let denom_hi := s3h + divCeilN (a2h * uh) 1000000
        let bdl := 1000000000000 / denom_hi
        let bdh := divCeilN 1000000000000 denom_lo
        let bol := (((a2l * 1000000) / (s2h + akh)) * 1000000) / denom_hi
        let boh := divCeilN (divCeilN (a2h * 1000000) (s2l + akl) * 1000000) denom_lo
        (bdl, bdh, bol, boh, Nat.ble 1 denom_lo && Nat.ble 1 (s2l + akl))
    let btOk := dok && Nat.ble bdl bdh && Nat.ble bdh 100000000 &&
      Nat.ble bol boh && Nat.ble boh 100000000
    match btOk with
    | false => (false, 0, 0)
    | true =>
      withNat (bdl + (bdh <<< 30) + (bol <<< 60) + (boh <<< 90) + (1 <<< 120)) fun btVal =>
      let r1_lo := rstarLoN q (2 * (73 + q))
      let r1_lo_hi := rstarHiN q (2 * (73 + q))
      let r1_hi := rstarHiN q (2 * (72 + q))
      let r1_avg_lo := rstarLoN q (2 * (72 + q) + 1)
      let r1_avg_hi := divCeilN (r1_lo_hi + r1_hi) 2
      let big := 2 * OFF_RES + 1
      let stepReg := fun (acc : ℕ × ℕ × ℕ × ℕ × Bool) (r : ℕ) (aq : ℕ) =>
        match acc with
        | (loA, hiA, alo, ahi, ok) =>
          match regMaskN tL tR q r with
          | false => (loA, hiA, alo, ahi, ok)
          | true =>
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
              match resPartnerLoop tL tR q r cnt qpm rkSh false 350001 0 with
              | (false, _, _) => (loA, hiA, alo, ahi, ok)
              | (true, a2l_r, a2h_r) =>
                let lo_v := (aq * (s3l + a2l_r * 100)) / 10000
                let hi_v := divCeilN (aq * (s3h + a2h_r * 100)) 10000
                let ok' := ok && Nat.ble hi_v (r1_lo + OFF_RES) && Nat.ble hi_v (r1_avg_lo + OFF_RES) &&
                  Nat.ble (r1_hi + OFF_RES) (lo_v + 2 * OFF_RES) &&
                  Nat.ble (r1_avg_hi + OFF_RES) (lo_v + 2 * OFF_RES)
                (minN loA (r1_lo + OFF_RES - hi_v), maxN hiA (r1_hi + OFF_RES - lo_v),
                 minN alo (r1_avg_lo + OFF_RES - hi_v), maxN ahi (r1_avg_hi + OFF_RES - lo_v), ok')
      let s0 := stepReg (big, 0, big, 0, true) 0 b0
      let s1 := stepReg s0 1 b1
      let s2 := stepReg s1 2 b2
      match stepReg s2 3 b3 with
      | (loA, hiA, alo, ahi, okR) =>
        let resOk := okR && Nat.ble loA hiA && Nat.ble hiA (2 * OFF_RES) &&
          Nat.ble alo ahi && Nat.ble ahi (2 * OFF_RES)
        match resOk with
        | false => (false, 0, 0)
        | true =>
          withNat (loA + (hiA <<< 32) + (alo <<< 64) + (ahi <<< 96) + (1 <<< 128)) fun resVal =>
          (true, btVal, resVal)

def buildBtResListsZ (tL tR br1 br2 br3 s3P : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ →
    Bool × List ℕ × List ℕ
  | 0 => fun _ _ _ _ _ _ _ _ _ btAcc resAcc => (true, btAcc.reverse, resAcc.reverse)
  | rem + 1 => fun q aLoRem aHiRem pInfoRem s3Rem r0Rem r1Rem r2Rem r3Rem btAcc resAcc =>
    match btResStepZ tL tR br1 br2 br3 s3P q aLoRem aHiRem pInfoRem s3Rem r0Rem r1Rem r2Rem r3Rem with
    | (false, _, _) => (false, [], [])
    | (true, btVal, resVal) =>
      buildBtResListsZ tL tR br1 br2 br3 s3P rem (q + 1)
        (aLoRem >>> 20) (aHiRem >>> 20) (pInfoRem >>> 40) (s3Rem >>> 66)
        (r0Rem >>> 20) (r1Rem >>> 20) (r2Rem >>> 20) (r3Rem >>> 20)
        (btVal :: btAcc) (resVal :: resAcc)

def urEaEvPartnerLoop (tL tR q akh boh : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => fun _ _ _ _ rlo rhi alo ahi e2 t2 => (rlo, rhi, alo, ahi, e2, t2)
  | k + 1 => fun qp rkRem resRem errRem rlo rhi alo ahi e2 t2 =>
    match isPartnerN tL tR q qp with
    | false =>
      urEaEvPartnerLoop tL tR q akh boh k (qp + 1)
        (rkRem >>> 20) (resRem >>> 130) (errRem >>> 30) rlo rhi alo ahi e2 t2
    | true =>
      let av := Nat.land rkRem MASK20
      let ql := Nat.land resRem MASK32
      let qh := Nat.land (resRem >>> 32) MASK32
      let eqp := Nat.land errRem MASK30
      let e2' := maxN e2 (divCeilN (akh * boh * eqp) (av * 1000000))
      let t2' := maxN t2 (divCeilN (boh * eqp) (av * 100))
      urEaEvPartnerLoop tL tR q akh boh k (qp + 1)
        (rkRem >>> 20) (resRem >>> 130) (errRem >>> 30)
        (minN rlo ql) (maxN rhi qh) (minN alo av) (maxN ahi av) e2' t2'

structure UrInnerRes where
  ok : Bool
  q : ℕ
  aLoRem : ℕ
  aHiRem : ℕ
  pInfoRem : ℕ
  btRem : ℕ
  resRem : ℕ
  errRem : ℕ
  r1Rem : ℕ
  r2Rem : ℕ
  r3Rem : ℕ
  lp : ℕ
  ln : ℕ
  hp : ℕ
  hn : ℕ
  eaSum : ℕ
  evMax : ℕ
  urPairs : List (ℕ × ℕ)

def urUraEaEvStepZ (tL tR br1 br2 br3 resP errQP q aLoRem aHiRem pInfoRem btRem resRem errRem
    r1Rem r2Rem r3Rem lp ln hp hn eaSum evMax : ℕ) :
    Bool × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let al := Nat.land aLoRem MASK20
  let ah := Nat.land aHiRem MASK20
  let pw := Nat.land pInfoRem MASK40
  let bdl := Nat.land btRem MASK30
  let bdh := Nat.land (btRem >>> 30) MASK30
  let bol := Nat.land (btRem >>> 60) MASK30
  let boh := Nat.land (btRem >>> 90) MASK30
  let rl := Nat.land resRem MASK32
  let rh := Nat.land (resRem >>> 32) MASK32
  let ral := Nat.land (resRem >>> 64) MASK32
  let rah := Nat.land (resRem >>> 96) MASK32
  let eq := Nat.land errRem MASK30
  let b1 := Nat.land r1Rem MASK20
  let b2 := Nat.land r2Rem MASK20
  let b3 := Nat.land r3Rem MASK20
  let (t1l, t1h, ok1) := boxDivPosSh bdl bdh rl rh (al * 100) (ah * 100)
  let e1 := divCeilN (bdh * eq) 1000000
  let t1_ev := divCeilN (bdh * eq) (al * 100)
  let (url, urh, c2l, c2h, okUr, eaf, ev_q) :=
    match pInfoHasP pw with
    | false => (t1l, t1h, OFF_UR, OFF_UR, ok1, e1, t1_ev)
    | true =>
      let sp := pInfoStrictP pw
      let qpm := pInfoQpm pw
      let qpx := pInfoQpx pw
      let rkRow := match partnerRegN q with | 1 => br1 | 2 => br2 | _ => br3
      let (akl, akh) := akMinMax3 tL tR q b1 b2 b3 al ah
      let cnt := match Nat.ble qpm qpx with | true => qpx + 1 - qpm | false => 0
      match urEaEvPartnerLoop tL tR q akh boh cnt qpm
              (rkRow >>> (20 * qpm)) (resP >>> (130 * qpm)) (errQP >>> (30 * qpm))
              (2 * OFF_RES + 1) 0 350001 0 0 0 with
      | (rpl, rph, apl, aph, e2, t2_ev) =>
        let (t2l0, t2h0, ok2) := boxDivNegSh bol boh rpl rph (apl * 100) (aph * 100)
        let t2l := minN OFF_UR t2l0
        let t2h := maxN OFF_UR t2h0
        let okSum := Nat.ble OFF_UR (t1l + t2l) && Nat.ble (t1h + t2h) (3 * OFF_UR)
        let url := t1l + t2l - OFF_UR
        let urh := t1h + t2h - OFF_UR
        let (c2l0, c2h0, ok3) :=
          boxDivNegSh (akl * bol) (akh * boh) rpl rph (apl * 1000000) (aph * 1000000)
        let c2l := match sp with | true => c2l0 | false => minN OFF_UR c2l0
        let c2h := match sp with | true => c2h0 | false => maxN OFF_UR c2h0
        (url, urh, c2l, c2h, ok1 && ok2 && okSum && ok3, e1 + e2, t1_ev + t2_ev)
  let cap := 2 * OFF_UR
  let okAll := okUr && Nat.ble url cap && Nat.ble urh cap &&
    Nat.ble c2l cap && Nat.ble c2h cap && Nat.ble eaf 100000000000
  match okAll with
  | false => (false, 0, 0, 0, 0, 0, 0, 0, 0)
  | true =>
    let bdm2 := bdl + bdh
    let bdr2 := bdh - bdl
    let rabs := maxN (absDiffN rl OFF_RES) (absDiffN rh OFF_RES)
    withNat (lp + bdm2 * ral + 2000000 * c2l) fun lp' =>
    withNat (ln + bdm2 * OFF_RES + bdr2 * rabs + 2000000 * OFF_UR) fun ln' =>
    withNat (hp + bdm2 * rah + bdr2 * rabs + 2000000 * c2h) fun hp' =>
    withNat (hn + bdm2 * OFF_RES + 2000000 * OFF_UR) fun hn' =>
    withNat (eaSum + eaf) fun eaSum' =>
    withNat (maxN evMax ev_q) fun evMax' =>
    (true, lp', ln', hp', hn', eaSum', evMax', url, urh)

def buildUrUraEaEvInner (tL tR br1 br2 br3 resP errQP : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → UrInnerRes
  | 0 => fun q aLoRem aHiRem pInfoRem btRem resRem errRem r1Rem r2Rem r3Rem
             lp ln hp hn eaSum evMax urPairs =>
    ⟨true, q, aLoRem, aHiRem, pInfoRem, btRem, resRem, errRem, r1Rem, r2Rem, r3Rem,
     lp, ln, hp, hn, eaSum, evMax, urPairs⟩
  | skRem + 1 => fun q aLoRem aHiRem pInfoRem btRem resRem errRem r1Rem r2Rem r3Rem
                     lp ln hp hn eaSum evMax urPairs =>
    match urUraEaEvStepZ tL tR br1 br2 br3 resP errQP q aLoRem aHiRem pInfoRem btRem resRem errRem
            r1Rem r2Rem r3Rem lp ln hp hn eaSum evMax with
    | (false, _, _, _, _, _, _, _, _) =>
      ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
    | (true, lp', ln', hp', hn', eaSum', evMax', url, urh) =>
      buildUrUraEaEvInner tL tR br1 br2 br3 resP errQP skRem (q + 1)
        (aLoRem >>> 20) (aHiRem >>> 20) (pInfoRem >>> 40) (btRem >>> 128)
        (resRem >>> 130) (errRem >>> 30) (r1Rem >>> 20) (r2Rem >>> 20) (r3Rem >>> 20)
        lp' ln' hp' hn' eaSum' evMax' ((url, urh) :: urPairs)

def buildUrUraEaEvRows (tL tR br1 br2 br3 resP errQP : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    List (ℕ × ℕ × ℕ) → List ℕ → List (List (ℕ × ℕ)) →
    Bool × List (ℕ × ℕ × ℕ) × List ℕ × List (List (ℕ × ℕ))
  | 0 => fun _ _ _ _ _ _ _ _ _ _ uraEaAcc evAcc ur6Acc =>
    (true, uraEaAcc.reverse, evAcc.reverse, ur6Acc.reverse)
  | iRem + 1 => fun q aLoRem aHiRem pInfoRem btRem resRem errRem r1Rem r2Rem r3Rem
                    uraEaAcc evAcc ur6Acc =>
    match buildUrUraEaEvInner tL tR br1 br2 br3 resP errQP 6 q
            aLoRem aHiRem pInfoRem btRem resRem errRem r1Rem r2Rem r3Rem
            0 0 0 0 0 0 [] with
    | ⟨false, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ => (false, [], [], [])
    | ⟨true, q', aLo', aHi', pInfo', bt', res', err', r1', r2', r3',
       lp, ln, hp, hn, eaSum, evMax, urPairs⟩ =>
      let (ul, okL) := signedDivFloorSh lp ln 2400000000
      let (uh, okH) := signedDivCeilSh hp hn 2400000000
      let cap := 2 * OFF_UR
      match okL && okH && Nat.ble ul cap && Nat.ble uh cap with
      | false => (false, [], [], [])
      | true =>
        withNat ul fun ul' =>
        withNat uh fun uh' =>
        withNat (divCeilN eaSum 1200) fun ea_i =>
        buildUrUraEaEvRows tL tR br1 br2 br3 resP errQP iRem q'
          aLo' aHi' pInfo' bt' res' err' r1' r2' r3'
          ((ul', uh', ea_i) :: uraEaAcc) (evMax :: evAcc) (urPairs :: ur6Acc)

def bTotDotList : ℕ → List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | _, [] => fun lp ln hp hn re => (lp, ln, hp, hn, re)
  | rRem, (ul, uh, eau) :: rest => fun lp ln hp hn re =>
    let r_sh := Nat.land rRem MASK18
    match Nat.ble 50000 r_sh with
    | true =>
      let rm := r_sh - 50000
      withNat (lp + rm * ul) fun lp' =>
      withNat (ln + rm * OFF_UR) fun ln' =>
      withNat (hp + rm * uh) fun hp' =>
      withNat (hn + rm * OFF_UR) fun hn' =>
      withNat (re + rm * eau) fun re' =>
      bTotDotList (rRem >>> 18) rest lp' ln' hp' hn' re'
    | false =>
      let rm := 50000 - r_sh
      withNat (lp + rm * OFF_UR) fun lp' =>
      withNat (ln + rm * uh) fun ln' =>
      withNat (hp + rm * OFF_UR) fun hp' =>
      withNat (hn + rm * ul) fun hn' =>
      withNat (re + rm * eau) fun re' =>
      bTotDotList (rRem >>> 18) rest lp' ln' hp' hn' re'

def maxUr6Pairs (rlo_sh rhi_sh baseAdd : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (url, urh) :: rest, acc =>
    let v := maxN (absDiffN (url + rlo_sh) (2 * OFF_UR))
                  (absDiffN (urh + rhi_sh) (2 * OFF_UR)) + baseAdd
    maxUr6Pairs rlo_sh rhi_sh baseAdd rest (maxN acc v)

def buildBTotListZ (uraEaList : List (ℕ × ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → List (List (ℕ × ℕ)) → List ℕ → List ℕ
  | 0 => fun _ _ _ acc => acc.reverse
  | iRem + 1 => fun rRows evs ur6s acc =>
    let rRow := match rRows with | r :: _ => r | [] => 0
    let rRest := match rRows with | _ :: t => t | [] => []
    let evi := match evs with | e :: _ => e | [] => 0
    let evRest := match evs with | _ :: t => t | [] => []
    let urPairs := match ur6s with | u :: _ => u | [] => []
    let urRest := match ur6s with | _ :: t => t | [] => []
    match bTotDotList rRow uraEaList 0 0 0 0 0 with
    | (lp, ln, hp, hn, rerr_num) =>
      let (rlo_sh, okL) := signedDivFloorSh lp ln 1000
      let (rhi_sh, okH) := signedDivCeilSh hp hn 1000
      withNat (divCeilN rerr_num 1000) fun rerr =>
      withNat (maxUr6Pairs rlo_sh rhi_sh (evi + rerr + 100) urPairs 0) fun bt =>
      let okF := okL && okH && Nat.ble bt 1000000000000
      withNat (minN bt 1000000000000 + ((match okF with | true => 1 | false => 0) <<< 42)) fun w =>
      buildBTotListZ uraEaList iRem rRest evRest urRest (w :: acc)


def checkV6Z_3a (c : CellCert) (aLoW aHiW pInfoW s3W btW resW : ℕ) : Bool :=
  let br0 := getBrRow4 c.brM_rows 0
  let br1 := getBrRow4 c.brM_rows 1
  let br2 := getBrRow4 c.brM_rows 2
  let br3 := getBrRow4 c.brM_rows 3
  match buildBtResListsZ c.tL_num c.tR_num br1 br2 br3 s3W 708 0
          aLoW aHiW pInfoW s3W br0 br1 br2 br3 [] [] with
  | (false, _, _) => false
  | (true, btL, resL) =>
    Nat.beq (packListDC 128 10 btL).1 btW &&
    Nat.beq (packListDC 130 10 resL).1 resW

def checkV6Z_3b (c : CellCert) (aLoW aHiW pInfoW btW resW bTotW : ℕ) : Bool :=
  let br1 := getBrRow4 c.brM_rows 1
  let br2 := getBrRow4 c.brM_rows 2
  let br3 := getBrRow4 c.brM_rows 3
  withNat mkErrQPS fun errQP =>
  match buildUrUraEaEvRows c.tL_num c.tR_num br1 br2 br3 resW errQP 118 0
          aLoW aHiW pInfoW btW resW errQP br1 br2 br3 [] [] [] with
  | (false, _, _, _) => false
  | (true, uraEaL, evL, ur6L) =>
    let bTotL := buildBTotListZ uraEaL 118 c.R_rows evL ur6L []
    Nat.beq (packListDC 44 7 bTotL).1 bTotW

-- ============================================================================
-- Slice q4 (1 Single Zero-BTree Slice covering ALL 118 rows of numRW!)
-- ============================================================================

def unpackRow18RawRev : ℕ → ℕ → List ℕ → List ℕ
  | 0 => fun _ acc => acc
  | k + 1 => fun fRem acc =>
    withNat (Nat.land fRem MASK18) fun v =>
    unpackRow18RawRev k (fRem >>> 18) (v :: acc)

def buildNumRSetup :
    ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ →
    ℕ × ℕ × List ℕ × List ℕ × List ℕ
  | 0 => fun _ _ _ _ totSum sumF64 f64AAcc aMidAcc aHiZAcc =>
    (2500000000 * totSum, sumF64, f64AAcc.reverse, aMidAcc.reverse, aHiZAcc.reverse)
  | rem + 1 => fun aLoRem aHiRem zRem fRows totSum sumF64 f64AAcc aMidAcc aHiZAcc =>
    let fRow := match fRows with | f :: _ => f | [] => 0
    let fRest := match fRows with | _ :: t => t | [] => []
    let loS := Nat.land aLoRem MASK20 + Nat.land (aLoRem >>> 20) MASK20 +
      Nat.land (aLoRem >>> 40) MASK20 + Nat.land (aLoRem >>> 60) MASK20 +
      Nat.land (aLoRem >>> 80) MASK20 + Nat.land (aLoRem >>> 100) MASK20
    let hiS := Nat.land aHiRem MASK20 + Nat.land (aHiRem >>> 20) MASK20 +
      Nat.land (aHiRem >>> 40) MASK20 + Nat.land (aHiRem >>> 60) MASK20 +
      Nat.land (aHiRem >>> 80) MASK20 + Nat.land (aHiRem >>> 100) MASK20
    withNat (loS + hiS) fun aMid2 =>
    withNat (hiS * Nat.land zRem MASK20) fun aHiZ =>
    let fVals := (unpackRow18RawRev 118 fRow []).reverse
    withNat ((packListDC 64 7 fVals).1 * aMid2) fun f64A =>
    withNat (totSum + aMid2) fun totSum' =>
    withNat (sumF64 + f64A) fun sumF64' =>
    buildNumRSetup rem (aLoRem >>> 120) (aHiRem >>> 120) (zRem >>> 20) fRest
      totSum' sumF64' (f64A :: f64AAcc) (aMid2 :: aMidAcc) (aHiZ :: aHiZAcc)

def unpackSF50List : ℕ → ℕ → List ℕ → List ℕ
  | 0 => fun _ acc => acc.reverse
  | k + 1 => fun sfRem acc =>
    withNat (50000 * Nat.land sfRem MASK_MAT) fun v =>
    unpackSF50List k (sfRem >>> 64) (v :: acc)

def numRDotRow : ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ × ℕ
  | _, [], _ => fun dotAcc srAcc => (dotAcc, 50000 * srAcc)
  | rRem, f64A :: fRest, aMid :: aRest => fun dotAcc srAcc =>
    let r_u := Nat.land rRem MASK18
    withNat (dotAcc + f64A * r_u) fun dotAcc' =>
    withNat (srAcc + r_u * aMid) fun srAcc' =>
    numRDotRow (rRem >>> 18) fRest aRest dotAcc' srAcc'
  | _, _, _ => fun dotAcc srAcc => (dotAcc, 50000 * srAcc)

def numRSumRow (totA25 SR50 : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ → ℕ
  | _, _, _, [], _ => fun acc => acc
  | dotRem, rRem, fRem, sf50 :: sfRest, az :: azRest => fun acc =>
    let dot_nat := Nat.land dotRem MASK_MAT
    let r_sh := Nat.land rRem MASK18
    let f_sh := Nat.land fRem MASK18
    let pos := dot_nat + totA25 + (r_sh + f_sh) * 24000000000
    let neg := SR50 + sf50 + 2400000000000000
    let eq_ij := (absDiffN pos neg + 23999999) / 24000000
    withNat (acc + eq_ij * az) fun acc' =>
    numRSumRow totA25 SR50 (dotRem >>> 64) (rRem >>> 18) (fRem >>> 18) sfRest azRest acc'
  | _, _, _, _, _ => fun acc => acc

def buildNumRRows (totA25 : ℕ) (f64AList aMidList sf50List aHiZList : List ℕ) :
    ℕ → List ℕ → List ℕ → List ℕ → List ℕ
  | 0 => fun _ _ acc => acc.reverse
  | iRem + 1 => fun rRows fRows acc =>
    let rowR := match rRows with | r :: _ => r | [] => 0
    let rRest := match rRows with | _ :: t => t | [] => []
    let rowF := match fRows with | f :: _ => f | [] => 0
    let fRest := match fRows with | _ :: t => t | [] => []
    match numRDotRow rowR f64AList aMidList 0 0 with
    | (dotRow64, SR50) =>
      withNat (numRSumRow totA25 SR50 dotRow64 rowR rowF sf50List aHiZList 0) fun rowSum =>
      buildNumRRows totA25 f64AList aMidList sf50List aHiZList iRem rRest fRest (rowSum :: acc)

def checkV6Z_4_NumR (c : CellCert) (aLoW aHiW numRW : ℕ) : Bool :=
  match buildNumRSetup 118 aLoW aHiW c.z_packed c.F_rows 0 0 [] [] [] with
  | (totA25, sumF64A, f64AList, aMidList, aHiZList) =>
    let sf50List := unpackSF50List 118 sumF64A []
    let numRList := buildNumRRows totA25 f64AList aMidList sf50List aHiZList 118 c.R_rows c.F_rows []
    Nat.beq (packListDC 96 7 numRList).1 numRW

-- ============================================================================
-- Slice q5 (Zero-Depth-10-BTree + Windowed/Step-Shifted H2 & Rolling H2p at d=5!)
-- ============================================================================

def swarMax20S (g20 x y : ℕ) : ℕ :=
  withNat (Nat.land ((g20 + x) - y) g20) fun b =>
  withNat (b - (b >>> 19)) fun m =>
  Nat.land x m + (y - Nat.land y m)

def swarMin20S (g20 x y : ℕ) : ℕ :=
  withNat (Nat.land ((g20 + x) - y) g20) fun b =>
  withNat (b - (b >>> 19)) fun m =>
  Nat.land y m + (x - Nat.land x m)

structure Sparse20 where
  s0 : ℕ
  s1 : ℕ
  s2 : ℕ
  s3 : ℕ
  s4 : ℕ
  s5 : ℕ
  s6 : ℕ
  s7 : ℕ
  s8 : ℕ
  s9 : ℕ

def withSparse20 {α : Type} (st : Sparse20) (k : Sparse20 → α) : α :=
  Sparse20.casesOn st fun s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 =>
    k ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩

def mkSparseMax20 (g20 aW : ℕ) : Sparse20 :=
  withNat (Nat.land aW ((1 <<< (20 * 708)) - 1 - g20)) fun s0 =>
  withNat (swarMax20S g20 s0 (s0 >>> 20)) fun s1 =>
  withNat (swarMax20S g20 s1 (s1 >>> 40)) fun s2 =>
  withNat (swarMax20S g20 s2 (s2 >>> 80)) fun s3 =>
  withNat (swarMax20S g20 s3 (s3 >>> 160)) fun s4 =>
  withNat (swarMax20S g20 s4 (s4 >>> 320)) fun s5 =>
  withNat (swarMax20S g20 s5 (s5 >>> 640)) fun s6 =>
  withNat (swarMax20S g20 s6 (s6 >>> 1280)) fun s7 =>
  withNat (swarMax20S g20 s7 (s7 >>> 2560)) fun s8 =>
  withNat (swarMax20S g20 s8 (s8 >>> 5120)) fun s9 =>
  ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩

def mkSparseMin20 (g20 aW : ℕ) : Sparse20 :=
  withNat (Nat.land aW ((1 <<< (20 * 708)) - 1 - g20)) fun s0 =>
  withNat (swarMin20S g20 s0 (s0 >>> 20)) fun s1 =>
  withNat (swarMin20S g20 s1 (s1 >>> 40)) fun s2 =>
  withNat (swarMin20S g20 s2 (s2 >>> 80)) fun s3 =>
  withNat (swarMin20S g20 s3 (s3 >>> 160)) fun s4 =>
  withNat (swarMin20S g20 s4 (s4 >>> 320)) fun s5 =>
  withNat (swarMin20S g20 s5 (s5 >>> 640)) fun s6 =>
  withNat (swarMin20S g20 s6 (s6 >>> 1280)) fun s7 =>
  withNat (swarMin20S g20 s7 (s7 >>> 2560)) fun s8 =>
  withNat (swarMin20S g20 s8 (s8 >>> 5120)) fun s9 =>
  ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩

def pickSparseRow (st : Sparse20) (len : ℕ) : ℕ × ℕ :=
  if Nat.ble 512 len then (st.s9, 512)
  else if Nat.ble 256 len then (st.s8, 256)
  else if Nat.ble 128 len then (st.s7, 128)
  else if Nat.ble 64 len then (st.s6, 64)
  else if Nat.ble 32 len then (st.s5, 32)
  else if Nat.ble 16 len then (st.s4, 16)
  else if Nat.ble 8 len then (st.s3, 8)
  else if Nat.ble 4 len then (st.s2, 4)
  else if Nat.ble 2 len then (st.s1, 2)
  else (st.s0, 1)

def querySparseMax20 (st : Sparse20) (lo hi : ℕ) : ℕ :=
  match pickSparseRow st (hi + 1 - lo) with
  | (row, pw) =>
    maxN (Nat.land (row >>> (20 * lo)) MASK20) (Nat.land (row >>> (20 * (hi + 1 - pw))) MASK20)

def querySparseMin20 (st : Sparse20) (lo hi : ℕ) : ℕ :=
  match pickSparseRow st (hi + 1 - lo) with
  | (row, pw) =>
    minN (Nat.land (row >>> (20 * lo)) MASK20) (Nat.land (row >>> (20 * (hi + 1 - pw))) MASK20)

-- Windowed H2 builder starting at `s = qkLo` for `count = 707 + nQk` entries (`<= 899 <= 1024`, depth 10!)
def buildH2AllLists (tL tR : ℕ) (stHi stLo : Sparse20) :
    ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ × List ℕ × List ℕ
  | 0 => fun _ acc1 acc2 acc3 => (acc1.reverse, acc2.reverse, acc3.reverse)
  | rem + 1 => fun s acc1 acc2 acc3 =>
    let subHi := 16 * (216 + s)
    let subLo := 16 * (218 + s)
    match Nat.ble subHi (3 * tR) with
    | false => buildH2AllLists tL tR stHi stLo rem (s + 1) (0 :: acc1) (0 :: acc2) (0 :: acc3)
    | true =>
      let loBase := match Nat.ble subLo (3 * tL) with | true => (3 * tL - subLo) / 16 | false => 0
      let hiN := minN 707 ((3 * tR - subHi) / 16)
      withNat (match Nat.ble loBase hiN with | true => querySparseMax20 stHi loBase hiN | false => 0) fun v1 =>
      let lo228 := maxN 228 loBase
      withNat (match Nat.ble lo228 hiN with | true => querySparseMax20 stHi lo228 hiN | false => 0) fun v2 =>
      let okLo := Nat.ble (subLo + 1) (3 * tL) && Nat.ble (3 * tR + 1) (16 * (924 + s)) &&
                  Nat.ble loBase hiN && Nat.ble (loBase + 1) 708
      withNat (match okLo with | true => querySparseMin20 stLo loBase hiN | false => 0) fun v3 =>
      buildH2AllLists tL tR stHi stLo rem (s + 1) (v1 :: acc1) (v2 :: acc2) (v3 :: acc3)

-- O(1) 3-element H2p step (`V(d) = (V(d-1) <<< 80) + f(d)`) using direct 60-bit shift on `aHiW`/`aLoW`!
def h2pStepVals (aHiW aLoW d : ℕ) : ℕ × ℕ × ℕ :=
  match Nat.ble 71 d with
  | false => (0, 0, 0)
  | true =>
    match Nat.beq d 71 with
    | true =>
      let h0 := Nat.land aHiW MASK20
      (h0, 0, 0)
    | false =>
      match Nat.beq d 72 with
      | true =>
        let h0 := Nat.land aHiW MASK20
        let h1 := Nat.land (aHiW >>> 20) MASK20
        (maxN h0 h1, 0, 0)
      | false =>
        -- d >= 73: loN = d - 73, hiN = min(707, d - 71)
        let loN := d - 73
        let hiN := minN 707 (d - 71)
        let cnt := hiN + 1 - loN
        let ahSh := aHiW >>> (20 * loN)
        let h0 := Nat.land ahSh MASK20
        let h1 := match Nat.ble 2 cnt with | true => Nat.land (ahSh >>> 20) MASK20 | false => 0
        let h2 := match Nat.ble 3 cnt with | true => Nat.land (ahSh >>> 40) MASK20 | false => 0
        let vAll := maxN (maxN h0 h1) h2
        let m0 := match Nat.ble 228 loN with | true => h0 | false => 0
        let m1 := match Nat.ble 2 cnt && Nat.ble 228 (loN + 1) with | true => h1 | false => 0
        let m2 := match Nat.ble 3 cnt && Nat.ble 228 (loN + 2) with | true => h2 | false => 0
        let v228 := maxN (maxN m0 m1) m2
        let vLo :=
          match Nat.ble (d + 2) 780 && Nat.ble loN hiN with
          | false => 0
          | true =>
            let alSh := aLoW >>> (20 * loN)
            let l0 := Nat.land alSh MASK20
            let l1 := match Nat.ble 2 cnt with | true => Nat.land (alSh >>> 20) MASK20 | false => 350001
            let l2 := match Nat.ble 3 cnt with | true => Nat.land (alSh >>> 40) MASK20 | false => 350001
            minN (minN l0 l1) l2
        (vAll, v228, vLo)

def initH2pRolling (aHiW aLoW : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0 => fun _ v1 v2 v3 => (v1, v2, v3)
  | rem + 1 => fun d v1 v2 v3 =>
    match h2pStepVals aHiW aLoW d with
    | (f1, f2, f3) =>
      withNat ((v1 <<< 80) + f1) fun v1' =>
      withNat ((v2 <<< 80) + f2) fun v2' =>
      withNat ((v3 <<< 80) + f3) fun v3' =>
      initH2pRolling aHiW aLoW rem (d + 1) v1' v2' v3'

def scanPartnerRowSpan : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0 => fun _ mn mx => (mn, mx)
  | rem + 1 => fun pRem mn mx =>
    let pw := Nat.land pRem MASK40
    match pInfoHasP pw with
    | false => scanPartnerRowSpan rem (pRem >>> 40) mn mx
    | true =>
      let ipm := pInfoIpm pw
      let ipx := pInfoIpx pw
      let hiNeed := match Nat.ble (ipm + 1) ipx with | true => ipm + 1 | false => ipm
      scanPartnerRowSpan rem (pRem >>> 40) (minN mn ipm) (maxN mx hiNeed)

def padList118 : ℕ → List ℕ → List ℕ
  | 0 => fun _ => []
  | k + 1 => fun xs =>
    match xs with
    | x :: rest => x :: padList118 k rest
    | [] => 0 :: padList118 k []

def unpackPrefix30Rev : ℕ → ℕ → List ℕ → List ℕ
  | 0 => fun _ acc => acc
  | k + 1 => fun cRem acc =>
    withNat (Nat.land cRem MASK30) fun v =>
    unpackPrefix30Rev k (cRem >>> 30) (v :: acc)

def stepUpperCols30 : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | s :: rest =>
    withNat (Nat.land s MASK30) fun v =>
    withNat (s >>> 30) fun s' =>
    match stepUpperCols30 rest with
    | (vals, nextS) => (v :: vals, s' :: nextS)

def stepUpperColsSkip30 : List ℕ → List ℕ
  | [] => []
  | s :: rest =>
    withNat (s >>> 30) fun s' =>
    s' :: stepUpperColsSkip30 rest

def buildH34RowsNeededAux (smear6_80 iLo iHi pLo pHi : ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → List ℕ → List ℕ
  | 0 => fun _ _ _ accRows => accRows.reverse
  | rem + 1 => fun i origCols shiftedCols accRows =>
    match origCols, shiftedCols with
    | col_i :: origRest, s_i :: shiftedRest =>
      let needed := (Nat.ble iLo i && Nat.ble i iHi) || (Nat.ble pLo i && Nat.ble pHi 117 && Nat.ble i pHi)
      match needed with
      | false =>
        let nextShifted := stepUpperColsSkip30 shiftedRest
        buildH34RowsNeededAux smear6_80 iLo iHi pLo pHi rem (i + 1) origRest nextShifted (0 :: accRows)
      | true =>
        let lowerRev := unpackPrefix30Rev i col_i []
        withNat (Nat.land s_i MASK30) fun diagV =>
        match stepUpperCols30 shiftedRest with
        | (upperAfterDiag, nextShifted) =>
          let rowVals := prependRev lowerRev (diagV :: upperAfterDiag)
          withNat ((packListDC 480 7 rowVals).1 * smear6_80) fun rowVec =>
          buildH34RowsNeededAux smear6_80 iLo iHi pLo pHi rem (i + 1) origRest nextShifted (rowVec :: accRows)
    | _, _ => accRows.reverse

def buildAdjMinNeeded (g80 pLo pHi : ℕ) : ℕ → List ℕ → List ℕ
  | i, r0 :: r1 :: rest =>
    match Nat.ble pLo i && Nat.ble (i + 1) pHi && Nat.ble pHi 117 with
    | false => 0 :: buildAdjMinNeeded g80 pLo pHi (i + 1) (r1 :: rest)
    | true =>
      withNat (swarMin80S g80 r0 r1) fun m =>
      m :: buildAdjMinNeeded g80 pLo pHi (i + 1) (r1 :: rest)
  | _, _ => []

def buildAdjMaxNeeded (g80 pLo pHi : ℕ) : ℕ → List ℕ → List ℕ
  | i, r0 :: r1 :: rest =>
    match Nat.ble pLo i && Nat.ble (i + 1) pHi && Nat.ble pHi 117 with
    | false => 0 :: buildAdjMaxNeeded g80 pLo pHi (i + 1) (r1 :: rest)
    | true =>
      withNat (swarMax80S g80 r0 r1) fun m =>
      m :: buildAdjMaxNeeded g80 pLo pHi (i + 1) (r1 :: rest)
  | _, _ => []

def unpackRow18ScaledRev : ℕ → ℕ → List ℕ → List ℕ
  | 0 => fun _ acc => acc
  | k + 1 => fun fRem acc =>
    withNat (Nat.land fRem MASK18 * 1000000000) fun v =>
    unpackRow18ScaledRev k (fRem >>> 18) (v :: acc)

def mkFMRow80DC (fmBaseVec smear6_80 fRowP : ℕ) : ℕ :=
  let vals := (unpackRow18ScaledRev 118 fRowP []).reverse
  fmBaseVec + (packListDC 480 7 vals).1 * smear6_80

def buildARadAndAzLists : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ →
    List ℕ × List ℕ × List ℕ
  | 0 => fun _ _ _ accRad accHiZ accAz =>
    (accRad.reverse, accHiZ.reverse, accAz.reverse)
  | rem + 1 => fun aLoRem aHiRem zRem accRad accHiZ accAz =>
    withNat (Nat.land zRem MASK20) fun zj =>
    let loS := Nat.land aLoRem MASK20 + Nat.land (aLoRem >>> 20) MASK20 +
      Nat.land (aLoRem >>> 40) MASK20 + Nat.land (aLoRem >>> 60) MASK20 +
      Nat.land (aLoRem >>> 80) MASK20 + Nat.land (aLoRem >>> 100) MASK20
    let h0 := Nat.land aHiRem MASK20
    let h1 := Nat.land (aHiRem >>> 20) MASK20
    let h2 := Nat.land (aHiRem >>> 40) MASK20
    let h3 := Nat.land (aHiRem >>> 60) MASK20
    let h4 := Nat.land (aHiRem >>> 80) MASK20
    let h5 := Nat.land (aHiRem >>> 100) MASK20
    withNat (h0 + h1 + h2 + h3 + h4 + h5) fun hiS =>
    withNat (hiS - loS) fun rad =>
    withNat (hiS * zj) fun hiZ =>
    withNat (maxN (maxN (maxN h0 h1) (maxN h2 h3)) (maxN h4 h5) * zj) fun azM =>
    buildARadAndAzLists rem (aLoRem >>> 120) (aHiRem >>> 120) (zRem >>> 20)
      (rad :: accRad) (hiZ :: accHiZ) (azM :: accAz)

def rbPostShiftLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0 => fun _ _ _ _ _ _ _ _ daAcc m1Acc gAcc => (daAcc, m1Acc, gAcc)
  | rem + 1 => fun daRem m1Rem fRem zRem aHiRem aHiZRem azMaxRem aRad2_i daAcc m1Acc gAcc =>
    withNat (Nat.land daRem MASK80) fun daj =>
    withNat (Nat.land azMaxRem MASK44) fun azm =>
    withNat (daAcc + daj * azm) fun daAcc' =>
    withNat (Nat.land zRem MASK20) fun zj =>
    withNat (
      (Nat.land m1Rem MASK80 * Nat.land aHiRem MASK20 +
       Nat.land (m1Rem >>> 80) MASK80 * Nat.land (aHiRem >>> 20) MASK20 +
       Nat.land (m1Rem >>> 160) MASK80 * Nat.land (aHiRem >>> 40) MASK20 +
       Nat.land (m1Rem >>> 240) MASK80 * Nat.land (aHiRem >>> 60) MASK20 +
       Nat.land (m1Rem >>> 320) MASK80 * Nat.land (aHiRem >>> 80) MASK20 +
       Nat.land (m1Rem >>> 400) MASK80 * Nat.land (aHiRem >>> 100) MASK20) * zj) fun m1Term =>
    withNat (m1Acc + m1Term) fun m1Acc' =>
    withNat (Nat.land fRem MASK18) fun fvj =>
    withNat (Nat.land aHiZRem MASK44) fun ahzj =>
    withNat (gAcc + aRad2_i * absDiffN fvj 50000 * ahzj) fun gAcc' =>
    rbPostShiftLoop rem (daRem >>> 480) (m1Rem >>> 480) (fRem >>> 18) (zRem >>> 20)
      (aHiRem >>> 120) (aHiZRem >>> 44) (azMaxRem >>> 44) aRad2_i daAcc' m1Acc' gAcc'

structure RbInnerRes where
  qk : ℕ
  aLoRem : ℕ
  aHiRem : ℕ
  pInfoRem : ℕ
  btRem : ℕ
  h2AllRem : ℕ
  h2228Rem : ℕ
  h2LoRem : ℕ
  vPAll : ℕ
  vP228 : ℕ
  vPLo : ℕ
  okR : Bool
  daM : ℕ
  lpA : ℕ
  lnA : ℕ
  hpA : ℕ
  hnA : ℕ

def rbSixLaneStepZ (g80 all708 lo228 hi480 mask6_80 g6_80 off12Vec bloMinVec bhiMaxVec
    L0 R0 aHiW aLoW : ℕ)
    (h34LoT h34HiT h34LoAdjT h34HiAdjT : BTree ℕ)
    (fmV h34lV h34hV qk aLoRem aHiRem pInfoRem btRem h2AllRem h2228Rem h2LoRem vPAll vP228 vPLo : ℕ)
    (okR : Bool) (daM lpA lnA hpA hnA : ℕ) : RbInnerRes :=
  match h2pStepVals aHiW aLoW qk with
  | (fp1, fp2, fp3) =>
    withNat ((vPAll <<< 80) + fp1) fun vPAll' =>
    withNat ((vP228 <<< 80) + fp2) fun vP228' =>
    withNat ((vPLo <<< 80) + fp3) fun vPLo' =>
    let h2hV :=
      match Nat.ble 228 qk with
      | true => Nat.land h2AllRem all708
      | false => Nat.land h2228Rem lo228 + Nat.land h2AllRem hi480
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
    let h2lV := Nat.land h2LoRem (m1 + m2 + m3)
    let bdl := Nat.land btRem MASK30
    let bdh := Nat.land (btRem >>> 30) MASK30
    withNat ((h2lV * 100 + h34lV) * bdl) fun t1l =>
    withNat ((h2hV * 100 + h34hV) * bdh) fun t1h =>
    let pw := Nat.land pInfoRem MASK40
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
            | true => bgetS 7 h34LoAdjT ipm
            | false => bgetS 7 h34LoT ipm
        let h34phV :=
          match Nat.ble (ipm + 1) ipx with
          | true => bgetS 7 h34HiAdjT ipm
          | false => bgetS 7 h34HiT ipm
        let h2phV :=
          match Nat.ble 228 qpx with
          | true => vPAll'
          | false => Nat.land vP228' lo228 + Nat.land vPAll' hi480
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
            Nat.land vPLo' (mp1 + mp2 + mp3)
        let bol := Nat.land (btRem >>> 60) MASK30
        let boh := Nat.land (btRem >>> 90) MASK30
        ((h2plV * 100 + h34plV) * bol, (h2phV * 100 + h34phV) * boh)
    withNat (off12Vec + t1l - t2h) fun bloV =>
    withNat (off12Vec + t1h - t2l) fun bhiV =>
    let okB := swarLe g80 bloMinVec bloV && swarLe g80 bloV bhiV && swarLe g80 bhiV bhiMaxVec
    withProd (swarPosNeg80S g80 bhiV fmV) fun posH negH =>
    withProd (swarPosNeg80S g80 bloV fmV) fun posL negL =>
    withNat (swarMax80S g80 (posH + negH) (posL + negL)) fun rad =>
    withNat (Nat.land
      (rad + (rad >>> 80) + (rad >>> 160) + (rad >>> 240) + (rad >>> 320) + (rad >>> 400))
      mask6_80) fun radS6 =>
    withNat (swarMax80S g6_80 daM radS6) fun daM' =>
    let al := Nat.land aLoRem MASK20
    let ah := Nat.land aHiRem MASK20
    withNat (lpA + posL * al) fun lpA' =>
    withNat (lnA + negL * ah) fun lnA' =>
    withNat (hpA + posH * ah) fun hpA' =>
    withNat (hnA + negH * al) fun hnA' =>
    ⟨qk + 1, aLoRem >>> 20, aHiRem >>> 20, pInfoRem >>> 40, btRem >>> 128,
     h2AllRem >>> 80, h2228Rem >>> 80, h2LoRem >>> 80, vPAll', vP228', vPLo',
     okR && okB, daM', lpA', lnA', hpA', hnA'⟩

def rbSixLaneLoop (g80 all708 lo228 hi480 mask6_80 g6_80 off12Vec bloMinVec bhiMaxVec
    L0 R0 aHiW aLoW : ℕ)
    (h34LoT h34HiT h34LoAdjT h34HiAdjT : BTree ℕ)
    (fmV h34lV h34hV : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    Bool → ℕ → ℕ → ℕ → ℕ → ℕ → RbInnerRes
  | 0 => fun qk aLoRem aHiRem pInfoRem btRem h2AllRem h2228Rem h2LoRem vPAll vP228 vPLo
             okR daM lpA lnA hpA hnA =>
    ⟨qk, aLoRem, aHiRem, pInfoRem, btRem, h2AllRem, h2228Rem, h2LoRem, vPAll, vP228, vPLo,
     okR, daM, lpA, lnA, hpA, hnA⟩
  | skRem + 1 => fun qk aLoRem aHiRem pInfoRem btRem h2AllRem h2228Rem h2LoRem vPAll vP228 vPLo
                     okR daM lpA lnA hpA hnA =>
    match rbSixLaneStepZ g80 all708 lo228 hi480 mask6_80 g6_80 off12Vec bloMinVec bhiMaxVec
            L0 R0 aHiW aLoW h34LoT h34HiT h34LoAdjT h34HiAdjT fmV h34lV h34hV
            qk aLoRem aHiRem pInfoRem btRem h2AllRem h2228Rem h2LoRem vPAll vP228 vPLo
            okR daM lpA lnA hpA hnA with
    | ⟨qk', aLo', aHi', pInfo', bt', h2All', h2228', h2Lo', vPAll', vP228', vPLo',
       okR', daM', lpA', lnA', hpA', hnA'⟩ =>
      rbSixLaneLoop g80 all708 lo228 hi480 mask6_80 g6_80 off12Vec bloMinVec bhiMaxVec
        L0 R0 aHiW aLoW h34LoT h34HiT h34LoAdjT h34HiAdjT fmV h34lV h34hV
        skRem qk' aLo' aHi' pInfo' bt' h2All' h2228' h2Lo' vPAll' vP228' vPLo'
        okR' daM' lpA' lnA' hpA' hnA'

def rbChunkRowLoop (g80 all708 lo228 hi480 smear6_80 mask6_80 g6_80 off12Vec bloMinVec bhiMaxVec fmBaseVec
    L0 R0 z_packed aHiW aLoW aHiZP azMaxP : ℕ)
    (h34LoT h34HiT h34LoAdjT h34HiAdjT : BTree ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ acc => acc.reverse
  | iRem + 1 => fun i fRows aRadRows qk aLoRem aHiRem pInfoRem btRem
                    h2AllRem h2228Rem h2LoRem vPAll vP228 vPLo acc =>
    let fRowP := match fRows with | f :: _ => f | [] => 0
    let fRest := match fRows with | _ :: t => t | [] => []
    let aRad2_i := match aRadRows with | r :: _ => r | [] => 0
    let aRadRest := match aRadRows with | _ :: t => t | [] => []
    withNat (mkFMRow80DC fmBaseVec smear6_80 fRowP) fun fmV =>
    withNat (bgetS 7 h34LoT i) fun h34lV =>
    withNat (bgetS 7 h34HiT i) fun h34hV =>
    match rbSixLaneLoop g80 all708 lo228 hi480 mask6_80 g6_80 off12Vec bloMinVec bhiMaxVec
            L0 R0 aHiW aLoW h34LoT h34HiT h34LoAdjT h34HiAdjT fmV h34lV h34hV
            6 qk aLoRem aHiRem pInfoRem btRem h2AllRem h2228Rem h2LoRem vPAll vP228 vPLo
            true 0 0 0 0 0 with
    | ⟨qk', aLo', aHi', pInfo', bt', h2All', h2228', h2Lo', vPAll', vP228', vPLo',
       okRow, daMax, lp, ln, hp, hn⟩ =>
      withProd (swarPosNeg80S g80 lp ln) fun dpL dnL =>
      withProd (swarPosNeg80S g80 hp hn) fun dpH dnH =>
      withNat (swarMax80S g80 (dpL + dnL) (dpH + dnH)) fun m1V =>
      match rbPostShiftLoop 118 daMax m1V fRowP z_packed aHiW aHiZP azMaxP aRad2_i 0 0 0 with
      | (daDot, m1Dot, numG) =>
        withNat (rbPostFinish okRow daDot m1Dot numG) fun rbVal =>
        rbChunkRowLoop g80 all708 lo228 hi480 smear6_80 mask6_80 g6_80 off12Vec bloMinVec bhiMaxVec fmBaseVec
          L0 R0 z_packed aHiW aLoW aHiZP azMaxP h34LoT h34HiT h34LoAdjT h34HiAdjT
          iRem (i + 1) fRest aRadRest qk' aLo' aHi' pInfo' bt'
          h2All' h2228' h2Lo' vPAll' vP228' vPLo' (rbVal :: acc)

def checkV6Z_5_RowBounds (c : CellCert) (aLoW aHiW pInfoW btW d i0 chunkW : ℕ) : Bool :=
  withNat G20_708 fun g20 =>
  withNat G80_708 fun g80 =>
  withNat ALL708_80 fun all708 =>
  withNat LO228_80 fun lo228 =>
  withNat HI480_80 fun hi480 =>
  withNat SMEAR6_80 fun smear6_80 =>
  withNat MASK6_80 fun mask6_80 =>
  withNat G6_80 fun g6_80 =>
  withNat OFF_12_VEC fun off12Vec =>
  withNat BLO_MIN_VEC fun bloMinVec =>
  withNat BHI_MAX_VEC fun bhiMaxVec =>
  withNat FM_BASE_VEC fun fmBaseVec =>
  let iHi := minN 117 (i0 + (1 <<< d) - 1)
  let nRows := match Nat.ble i0 117 with | true => iHi + 1 - i0 | false => 0
  let qkLo := 6 * i0
  let nLanes := 6 * nRows
  withNat (pInfoW >>> (40 * qkLo)) fun pInfoStart =>
  match scanPartnerRowSpan nLanes pInfoStart 118 0 with
  | (pLo, pHi) =>
    let colsLo := padList118 118 c.h34Lo_cols
    let rowsLo := buildH34RowsNeededAux smear6_80 i0 iHi pLo pHi 118 0 colsLo colsLo []
    let colsHi := padList118 118 c.h34Hi_cols
    let rowsHi := buildH34RowsNeededAux smear6_80 i0 iHi pLo pHi 118 0 colsHi colsHi []
    withBTree (btreeOfListFastS withNat 0 7 rowsLo) fun h34LoT =>
    withBTree (btreeOfListFastS withNat 0 7 rowsHi) fun h34HiT =>
    withBTree (btreeOfListFastS withNat 0 7 (buildAdjMinNeeded g80 pLo pHi 0 rowsLo)) fun h34LoAdjT =>
    withBTree (btreeOfListFastS withNat 0 7 (buildAdjMaxNeeded g80 pLo pHi 0 rowsHi)) fun h34HiAdjT =>
    match buildARadAndAzLists 118 aLoW aHiW c.z_packed [] [] [] with
    | (aRadList, hiZList, azList) =>
      withNat (packListDC 44 7 hiZList).1 fun aHiZP =>
      withNat (packListDC 44 7 azList).1 fun azMaxP =>
      withSparse20 (mkSparseMax20 g20 aHiW) fun stHi =>
      withSparse20 (mkSparseMin20 g20 aLoW) fun stLo =>
      match buildH2AllLists c.tL_num c.tR_num stHi stLo (707 + nLanes) qkLo [] [] [] with
      | (h2HiAllL, h2Hi228L, h2LoAllL) =>
        withNat (packListDC 80 10 h2HiAllL).1 fun h2HiAllWin =>
        withNat (packListDC 80 10 h2Hi228L).1 fun h2Hi228Win =>
        withNat (packListDC 80 10 h2LoAllL).1 fun h2LoAllWin =>
        let initStart := minN 71 qkLo
        match initH2pRolling aHiW aLoW (qkLo - initStart) initStart 0 0 0 with
        | (vPAll0, vP2280, vPLo0) =>
          let L0 := (3 * c.tL_num) / 16
          let R0 := (3 * c.tR_num) / 16
          let fRowsSub := (padList118 118 c.F_rows).drop i0
          let aRadSub := aRadList.drop i0
          let rbVals := rbChunkRowLoop g80 all708 lo228 hi480 smear6_80 mask6_80 g6_80
            off12Vec bloMinVec bhiMaxVec fmBaseVec
            L0 R0 c.z_packed aHiW aLoW aHiZP azMaxP
            h34LoT h34HiT h34LoAdjT h34HiAdjT
            nRows i0 fRowsSub aRadSub qkLo
            (aLoW >>> (20 * qkLo)) (aHiW >>> (20 * qkLo)) pInfoStart (btW >>> (128 * qkLo))
            h2HiAllWin h2Hi228Win h2LoAllWin vPAll0 vP2280 vPLo0 []
          Nat.beq (packListDC 80 d rbVals).1 chunkW

-- ============================================================================
-- Slice q6 (Zero-BTree Shift-Streamed Contraction Check!)
-- ============================================================================

def extractRbMidList : ℕ → ℕ → List ℕ → List ℕ
  | 0 => fun _ acc => acc.reverse
  | k + 1 => fun rbRem acc =>
    withNat (Nat.land (rbRem >>> 32) MASK44) fun m =>
    extractRbMidList k (rbRem >>> 80) (m :: acc)

def sumSuperDotList : ℕ → List ℕ → ℕ → ℕ
  | _, [] => fun acc => acc
  | rRem, rbm :: rest => fun acc =>
    let rv := Nat.land rRem MASK18
    withNat (acc + absDiffN rv 50000 * rbm) fun acc' =>
    sumSuperDotList (rRem >>> 18) rest acc'

def checkSuperLoopZ (tR_num c0_num eta_m1 : ℕ) (rbMidList : List ℕ) :
    ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => fun _ _ _ _ _ _ => true
  | rem + 1 => fun i rRows rbRem bTotRem numRRem zRem =>
    let rbw := Nat.land rbRem MASK80
    let btw := Nat.land bTotRem MASK44
    match Nat.beq (Nat.land (rbw >>> 76) 1) 1 && Nat.beq (Nat.land (btw >>> 42) 1) 1 with
    | false => false
    | true =>
      let rRow := match rRows with | r :: _ => r | [] => 0
      let rRest := match rRows with | _ :: t => t | [] => []
      let daTerm := Nat.land rbw MASK32
      let bti := Nat.land btw MASK42
      let numRi := Nat.land numRRem MASK96
      let zi := Nat.land zRem MASK20
      withNat (sumSuperDotList rRow rbMidList 0) fun num2 =>
      withNat (daTerm + divCeilN numRi 12000000000000 + divCeilN num2 1000000 + 100) fun kzi =>
      match Nat.ble (100 * kzi) (80 * zi) &&
            Nat.ble (bti + kzi) zi &&
            Nat.ble (zi * 1200 * tR_num)
              (eta_m1 * (c0_num * 1200 * tR_num + (1000 - 5 * c0_num) * (72 + 6 * i) * 6400)) with
      | false => false
      | true =>
        checkSuperLoopZ tR_num c0_num eta_m1 rbMidList rem (i + 1) rRest
          (rbRem >>> 80) (bTotRem >>> 44) (numRRem >>> 96) (zRem >>> 20)

def checkV6Z_6_Super (c : CellCert) (numRW bTotW rb0W rb1W rb2W rb3W : ℕ) : Bool :=
  withNat ((rb0W + (rb1W <<< 2560)) + ((rb2W + (rb3W <<< 2560)) <<< 5120)) fun rbP =>
  let rbMidList := extractRbMidList 118 rbP []
  withNat (c.eta_num - 1) fun eta_m1 =>
  checkSuperLoopZ c.tR_num c.c0_num eta_m1 rbMidList 118 0 c.R_rows rbP bTotW numRW c.z_packed


def rbCombine4 (rb0 rb1 rb2 rb3 : ℕ) : ℕ :=
  (rb0 + (rb1 <<< 2560)) + ((rb2 + (rb3 <<< 2560)) <<< 5120)


/-! ### V6 Proof Part: part0_foundations.lean -/
/-! #### Foundational List / Shift / BTree / Pack / SWAR-20 Lemmas -/

theorem getBrRow4_eq (rows : List ℕ) (rk : ℕ) (hrk : rk < 4) :
    getBrRow4 rows rk = listGetDGen 0 rows rk := by
  rcases rows with _ | ⟨r0, rs0⟩
  · match rk with | 0 | 1 | 2 | 3 => rfl
  · rcases rs0 with _ | ⟨r1, rs1⟩
    · match rk with | 0 | 1 | 2 | 3 => rfl
    · rcases rs1 with _ | ⟨r2, rs2⟩
      · match rk with | 0 | 1 | 2 | 3 => rfl
      · rcases rs2 with _ | ⟨r3, _⟩
        · match rk with | 0 | 1 | 2 | 3 => rfl
        · match rk with | 0 | 1 | 2 | 3 => rfl

theorem listGetDGen_map {α β : Type} (f : α → β) (defv : α) :
    ∀ (xs : List α) (i : ℕ), listGetDGen (f defv) (xs.map f) i = f (listGetDGen defv xs i)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => listGetDGen_map f defv xs k

theorem listGetDGen_append_left {α : Type} (defv : α) :
    ∀ (xs ys : List α) (i : ℕ), i < xs.length →
      listGetDGen defv (xs ++ ys) i = listGetDGen defv xs i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, k + 1, hi => listGetDGen_append_left defv xs ys k (by simp at hi; omega)

theorem listGetDGen_append_right {α : Type} (defv : α) :
    ∀ (xs ys : List α) (i : ℕ), xs.length ≤ i →
      listGetDGen defv (xs ++ ys) i = listGetDGen defv ys (i - xs.length)
  | [], _, i, _ => by simp
  | _ :: xs, ys, 0, hi => by simp at hi
  | _ :: xs, ys, k + 1, hi => by
    simp only [List.length_cons] at hi ⊢
    have hsub : k + 1 - (xs.length + 1) = k - xs.length := by omega
    rw [hsub]
    exact listGetDGen_append_right defv xs ys k (by omega)

theorem listGetDGen_btreePair {α : Type} (defT : BTree α) :
    ∀ (ts : List (BTree α)) (q : ℕ),
      listGetDGen (.node defT defT) (btreePair defT ts) q =
        .node (listGetDGen defT ts (2 * q)) (listGetDGen defT ts (2 * q + 1))
  | [], q => by
    cases q <;> rfl
  | [x], 0 => rfl
  | [x], q + 1 => by
    unfold btreePair listGetDGen
    have h1 : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
    rw [h1]
    simp only [listGetDGen]
  | x :: y :: rest, 0 => rfl
  | x :: y :: rest, q + 1 => by
    simp only [btreePair]
    have h1 : 2 * (q + 1) = (2 * q) + 2 := by omega
    have h2 : 2 * q + 2 + 1 = (2 * q + 1) + 2 := by omega
    rw [h1, h2]
    simp only [listGetDGen]
    exact listGetDGen_btreePair defT rest q

theorem btree_get_node_div2 {α : Type} (m : ℕ) (l r : BTree α) (i : ℕ)
    (_hi : i < 2 ^ (m + 1)) :
    BTree.get (m + 1) (.node l r) i =
      if i < 2 ^ m then BTree.get m l i else BTree.get m r (i - 2 ^ m) := by
  simp only [BTree.get, one_shiftLeft_eq_pow]

theorem btree_get_levels_aux {α : Type} :
    ∀ (d m : ℕ) (defT : BTree α) (ts : List (BTree α)) (i : ℕ),
      i < 2 ^ (d + m) →
      BTree.get (d + m) (btreeLevels d defT ts) i =
        BTree.get m (listGetDGen defT ts (i / 2 ^ m)) (i % 2 ^ m)
  | 0, m, defT, [], i, _ => by
    simp only [Nat.zero_add, btreeLevels, listGetDGen]
    have h1 : i < 2 ^ m → i % 2 ^ m = i := Nat.mod_eq_of_lt
    -- wait: when i < 2^m, i % 2^m = i
    -- Actually BTree.get m defT i vs BTree.get m defT (i % 2^m)
    -- since d=0, i < 2^(0+m) = 2^m!
    have hm : i < 2 ^ m := by simpa using ‹i < 2 ^ (0 + m)›
    rw [Nat.mod_eq_of_lt hm]
  | 0, m, defT, x :: xs, i, hi => by
    have hm : i < 2 ^ m := by simpa using hi
    have hdiv : i / 2 ^ m = 0 := Nat.div_eq_of_lt hm
    simp only [Nat.zero_add, btreeLevels, hdiv, listGetDGen, Nat.mod_eq_of_lt hm]
  | d + 1, m, defT, ts, i, hi => by
    have hexp : d + 1 + m = d + (m + 1) := by omega
    rw [hexp] at hi ⊢
    unfold btreeLevels
    rw [btree_get_levels_aux d (m + 1) (.node defT defT) (btreePair defT ts) i hi]
    rw [listGetDGen_btreePair]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod_lt : i % 2 ^ (m + 1) < 2 ^ (m + 1) := Nat.mod_lt i (Nat.two_pow_pos _)
    rw [btree_get_node_div2 m _ _ (i % 2 ^ (m + 1)) hmod_lt]
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hdm : i % 2 ^ (m + 1) = (i / 2 ^ m % 2) * 2 ^ m + i % 2 ^ m := by
      have h1 : i = 2 ^ m * (i / 2 ^ m) + i % 2 ^ m := (Nat.div_add_mod i (2 ^ m)).symm
      have h2 : i / 2 ^ m = 2 * (i / 2 ^ m / 2) + i / 2 ^ m % 2 := (Nat.div_add_mod _ 2).symm
      have h3 : i / 2 ^ (m + 1) = i / 2 ^ m / 2 := by rw [hpow, Nat.mul_comm, Nat.div_div_eq_div_mul]
      have hrem : i % 2 ^ m < 2 ^ m := Nat.mod_lt i hpos
      have hbit : i / 2 ^ m % 2 < 2 := Nat.mod_lt _ (by omega)
      have hmul : i = (2 ^ (m + 1)) * (i / 2 ^ (m + 1)) + ((i / 2 ^ m % 2) * 2 ^ m + i % 2 ^ m) := by
        rw [h3, hpow]
        calc i = 2 ^ m * (2 * (i / 2 ^ m / 2) + i / 2 ^ m % 2) + i % 2 ^ m := by
                conv => lhs; rw [h1, h2]
          _ = 2 * 2 ^ m * (i / 2 ^ m / 2) + ((i / 2 ^ m % 2) * 2 ^ m + i % 2 ^ m) := by
                rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ m) 2, Nat.mul_comm (2 ^ m), Nat.add_assoc]
      have hlt_s : (i / 2 ^ m % 2) * 2 ^ m + i % 2 ^ m < 2 ^ (m + 1) := by
        rw [hpow]
        have : i / 2 ^ m % 2 ≤ 1 := by omega
        have : (i / 2 ^ m % 2) * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ this
        omega
      have hmod2 : i % 2 ^ (m + 1) = ((2 ^ (m + 1)) * (i / 2 ^ (m + 1)) + ((i / 2 ^ m % 2) * 2 ^ m + i % 2 ^ m)) % 2 ^ (m + 1) := by
        rw [← hmul]
      rw [hmod2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_s]
    have hq_eq : 2 * (i / 2 ^ (m + 1)) + i / 2 ^ m % 2 = i / 2 ^ m := by
      have h3 : i / 2 ^ (m + 1) = i / 2 ^ m / 2 := by rw [hpow, Nat.mul_comm, Nat.div_div_eq_div_mul]
      rw [h3]
      exact Nat.div_add_mod (i / 2 ^ m) 2
    have hrem : i % 2 ^ m < 2 ^ m := Nat.mod_lt i hpos
    by_cases hbit0 : i / 2 ^ m % 2 = 0
    · have hlt : i % 2 ^ (m + 1) < 2 ^ m := by rw [hdm, hbit0]; omega
      rw [ite_true_of hlt]
      have hq0 : 2 * (i / 2 ^ (m + 1)) = i / 2 ^ m := by omega
      rw [hq0, hdm, hbit0, Nat.zero_mul, Nat.zero_add]
    · have hbit1 : i / 2 ^ m % 2 = 1 := by
        have := Nat.mod_lt (i / 2 ^ m) (show 0 < 2 by omega); omega
      have hge : ¬(i % 2 ^ (m + 1) < 2 ^ m) := by rw [hdm, hbit1, Nat.one_mul]; omega
      rw [ite_false_of hge]
      have hq1 : 2 * (i / 2 ^ (m + 1)) + 1 = i / 2 ^ m := by omega
      have hsub : i % 2 ^ (m + 1) - 2 ^ m = i % 2 ^ m := by rw [hdm, hbit1, Nat.one_mul]; omega
      rw [hq1, hsub]

theorem btreeOfListFast_get {α : Type} (defv : α) (d : ℕ) (xs : List α) (i : ℕ)
    (hi : i < 2 ^ d) :
    BTree.get d (btreeOfListFast defv d xs) i = listGetDGen defv xs i := by
  unfold btreeOfListFast
  have h := btree_get_levels_aux d 0 (.leaf defv) (xs.map .leaf) i (by simpa using hi)
  simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.mod_one] at h
  have hmap : listGetDGen (BTree.leaf defv) (List.map BTree.leaf xs) i = BTree.leaf (listGetDGen defv xs i) :=
    listGetDGen_map BTree.leaf defv xs i
  rw [h, hmap]
  rfl

def listOfFn {α : Type} (f : ℕ → α) : ℕ → ℕ → List α
  | 0, _ => []
  | k + 1, i => f i :: listOfFn f k (i + 1)

theorem listOfFn_length {α : Type} (f : ℕ → α) :
    ∀ (k i : ℕ), (listOfFn f k i).length = k
  | 0, _ => rfl
  | k + 1, i => by simp [listOfFn, listOfFn_length f k (i + 1)]

theorem listOfFn_get {α : Type} (defv : α) (f : ℕ → α) :
    ∀ (k i j : ℕ), j < k → listGetDGen defv (listOfFn f k i) j = f (i + j)
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ + 1, i, 0, _ => by simp [listOfFn, listGetDGen]
  | k + 1, i, j + 1, hj => by
    unfold listOfFn listGetDGen
    rw [listOfFn_get defv f k (i + 1) j (by omega)]
    congr 1; omega

theorem listOfFn_add {α : Type} (f : ℕ → α) :
    ∀ (a b i : ℕ), listOfFn f (a + b) i = listOfFn f a i ++ listOfFn f b (i + a)
  | 0, b, i => by simp [listOfFn]
  | a + 1, b, i => by
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [listOfFn, List.cons_append]
    rw [listOfFn_add f a b (i + 1)]
    have h2 : i + 1 + a = i + (a + 1) := by omega
    rw [h2]

theorem listOfFn_succ_right {α : Type} (f : ℕ → α) (k i : ℕ) :
    listOfFn f (k + 1) i = listOfFn f k i ++ [f (i + k)] := by
  simpa [listOfFn] using listOfFn_add f k 1 i

theorem listOfFn_reverse_cons {α : Type} (f : ℕ → α) (k : ℕ) :
    f k :: (listOfFn f k 0).reverse = (listOfFn f (k + 1) 0).reverse := by
  rw [listOfFn_succ_right, Nat.zero_add, List.reverse_append]
  rfl

theorem listOfFn_drop {α : Type} (f : ℕ → α) :
    ∀ (d k i : ℕ), (listOfFn f k i).drop d = listOfFn f (k - d) (i + d)
  | 0, k, i => by simp
  | d + 1, 0, i => by simp [listOfFn]
  | d + 1, k + 1, i => by
    simp only [listOfFn, List.drop_succ_cons]
    rw [listOfFn_drop f d k (i + 1)]
    have h1 : k + 1 - (d + 1) = k - d := by omega
    have h2 : i + 1 + d = i + (d + 1) := by omega
    rw [h1, h2]

theorem listOfFn_congr {α : Type} {f1 f2 : ℕ → α} :
    ∀ (k i : ℕ), (∀ j, i ≤ j → j < i + k → f1 j = f2 j) →
      listOfFn f1 k i = listOfFn f2 k i
  | 0, _, _ => rfl
  | k + 1, i, h => by
    unfold listOfFn
    rw [h i (Nat.le_refl _) (by omega),
        listOfFn_congr k (i + 1) (fun j h1 h2 => h j (by omega) (by omega))]

theorem prependRev_eq {α : Type} :
    ∀ (xs ys : List α), prependRev xs ys = xs.reverse ++ ys
  | [], ys => by simp [prependRev]
  | x :: xs, ys => by
    unfold prependRev
    rw [prependRev_eq xs (x :: ys)]
    simp [List.reverse_cons, List.append_assoc]

theorem listOfFn_shift {α : Type} (f : ℕ → α) :
    ∀ (k i s : ℕ), listOfFn (fun j => f (j + s)) k i = listOfFn f k (i + s)
  | 0, _, _ => rfl
  | k + 1, i, s => by
    unfold listOfFn
    rw [listOfFn_shift f k (i + 1) s]
    have : i + 1 + s = i + s + 1 := by omega
    rw [this]

theorem padList118_eq :
    ∀ (k : ℕ) (xs : List ℕ), padList118 k xs = listOfFn (listGetDGen 0 xs) k 0
  | 0, _ => rfl
  | k + 1, [] => by
    simp only [padList118, listOfFn]
    rw [padList118_eq k []]
    congr 1
    have h := listOfFn_shift (listGetDGen 0 ([] : List ℕ)) k 0 1
    rw [Nat.zero_add] at h
    rw [← h]
    exact listOfFn_congr k 0 (fun _ _ _ => rfl)
  | k + 1, x :: rest => by
    simp only [padList118, listOfFn]
    rw [padList118_eq k rest]
    congr 1
    have h := listOfFn_shift (listGetDGen 0 (x :: rest)) k 0 1
    rw [Nat.zero_add] at h
    rw [← h]
    exact listOfFn_congr k 0 (fun _ _ _ => rfl)

theorem padRev118_eq :
    ∀ (k : ℕ) (xs acc : List ℕ),
      padRev118 k xs acc = (listOfFn (listGetDGen 0 xs) k 0).reverse ++ acc
  | 0, _, acc => by simp [padRev118, listOfFn]
  | k + 1, [], acc => by
    simp only [padRev118, listOfFn, listGetDGen]
    rw [padRev118_eq k [] (0 :: acc)]
    have h := listOfFn_shift (listGetDGen 0 ([] : List ℕ)) k 0 1
    rw [Nat.zero_add] at h
    have h2 : listOfFn (listGetDGen 0 ([] : List ℕ)) k 0 = listOfFn (listGetDGen 0 ([] : List ℕ)) k 1 := by
      rw [← h]; exact listOfFn_congr k 0 (fun _ _ _ => rfl)
    rw [h2, List.reverse_cons, List.append_assoc]
    rfl
  | k + 1, x :: rest, acc => by
    simp only [padRev118, listOfFn, listGetDGen]
    rw [padRev118_eq k rest (x :: acc)]
    have h := listOfFn_shift (listGetDGen 0 (x :: rest)) k 0 1
    rw [Nat.zero_add] at h
    have h2 : listOfFn (listGetDGen 0 rest) k 0 = listOfFn (listGetDGen 0 (x :: rest)) k 1 := by
      rw [← h]; exact listOfFn_congr k 0 (fun _ _ _ => rfl)
    rw [h2, List.reverse_cons, List.append_assoc]
    rfl

theorem packListDC_listOfFn (W n : ℕ) (f : ℕ → ℕ) :
    ∀ (d i0 : ℕ),
      packListDC W d (listOfFn f (n - i0) i0) =
        (packStrictDC W n f d i0, listOfFn f (n - (i0 + 2 ^ d)) (i0 + 2 ^ d))
  | 0, i0 => by
    simp only [packListDC, packStrictDC, Nat.pow_zero]
    cases hble : Nat.ble (i0 + 1) n
    · have hge : n ≤ i0 := by have := lt_of_ble_false hble; omega
      have hsub1 : n - i0 = 0 := by omega
      have hsub2 : n - (i0 + 1) = 0 := by omega
      rw [hsub1, hsub2]
      rfl
    · have hlt : i0 + 1 ≤ n := Nat.le_of_ble_eq_true hble
      have hsub1 : n - i0 = (n - (i0 + 1)) + 1 := by omega
      rw [hsub1]
      rfl
  | d + 1, i0 => by
    simp only [packListDC, packStrictDC]
    have hpow : 1 <<< d = 2 ^ d := one_shiftLeft_eq_pow d
    have hexp : i0 + 2 ^ (d + 1) = i0 + 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two, Nat.add_assoc]
    rw [packListDC_listOfFn W n f d i0]
    dsimp only []
    cases hble : Nat.ble n (i0 + (1 <<< d))
    · have hgt : i0 + 2 ^ d < n := by rw [hpow] at hble; exact lt_of_ble_false hble
      have hne : n - (i0 + 2 ^ d) = (n - (i0 + 2 ^ d) - 1) + 1 := by omega
      have hcons : listOfFn f (n - (i0 + 2 ^ d)) (i0 + 2 ^ d) =
          f (i0 + 2 ^ d) :: listOfFn f (n - (i0 + 2 ^ d) - 1) (i0 + 2 ^ d + 1) := by
        conv => lhs; rw [hne]
        rfl
      cases hL : listOfFn f (n - (i0 + 2 ^ d)) (i0 + 2 ^ d) with
      | nil => rw [hcons] at hL; contradiction
      | cons hd tl =>
        dsimp only []
        rw [← hL, packListDC_listOfFn W n f d (i0 + 2 ^ d), hpow, hexp]
    · have hle : n ≤ i0 + 2 ^ d := by rw [hpow] at hble; exact Nat.le_of_ble_eq_true hble
      have hsub1 : n - (i0 + 2 ^ d) = 0 := by omega
      have hsub2 : n - (i0 + 2 ^ (d + 1)) = 0 := by
        rw [hexp]
        exact Nat.sub_eq_zero_of_le (Nat.le_trans hle (Nat.le_add_right _ _))
      rw [hsub1, hsub2]
      rfl

theorem packListDC_eq_packStrictDC (W n d : ℕ) (f : ℕ → ℕ) :
    (packListDC W d (listOfFn f n 0)).1 = packStrictDC W n f d 0 := by
  have h := packListDC_listOfFn W n f d 0
  simp only [Nat.sub_zero] at h
  rw [h]

theorem packListDC_eq_packStrictDC_at (W n d i0 : ℕ) (f : ℕ → ℕ) :
    (packListDC W d (listOfFn f (n - i0) i0)).1 = packStrictDC W n f d i0 := by
  rw [packListDC_listOfFn W n f d i0]

theorem getPacked_packStrictDC (W n d : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ W) (hn : n ≤ 2 ^ d) (i : ℕ) (hi : i < n) :
    Nat.land ((packStrictDC W n f d 0) >>> (W * i)) ((1 <<< W) - 1) = f i := by
  rw [← btree_get_unpackTree W W (Nat.le_refl W) d _ i (by omega)]
  have h := unpackTree_packStrictDC W n f hf d 0 i (by omega)
  simp only [Nat.zero_add, hi, ↓reduceIte] at h
  exact h

theorem shr_step (v W q : ℕ) : (v >>> (W * q)) >>> W = v >>> (W * (q + 1)) := by
  rw [← Nat.shiftRight_add, Nat.mul_succ]

theorem shr_add_eq (v a b : ℕ) : (v >>> a) >>> b = v >>> (a + b) := by
  rw [← Nat.shiftRight_add]

theorem unpackRevList_eq (W mask : ℕ) :
    ∀ (k v base : ℕ) (acc : List ℕ),
      unpackRevList W mask k (v >>> (W * base)) acc =
        (listOfFn (fun i => Nat.land (v >>> (W * i)) mask) k base).reverse ++ acc
  | 0, _, _, acc => by simp [unpackRevList, listOfFn]
  | k + 1, v, base, acc => by
    unfold unpackRevList listOfFn
    rw [withNat_eq, shr_step v W base]
    rw [unpackRevList_eq W mask k v (base + 1)]
    simp [List.reverse_cons, List.append_assoc]

theorem unpackRow18RawRev_eq :
    ∀ (k v base : ℕ) (acc : List ℕ),
      unpackRow18RawRev k (v >>> (18 * base)) acc =
        (listOfFn (fun i => getPacked18 v i) k base).reverse ++ acc
  | 0, _, _, acc => by simp [unpackRow18RawRev, listOfFn]
  | k + 1, v, base, acc => by
    unfold unpackRow18RawRev listOfFn
    rw [withNat_eq, shr_step v 18 base]
    rw [unpackRow18RawRev_eq k v (base + 1)]
    simp [List.reverse_cons, List.append_assoc, getPacked18]

theorem unpackRow18ScaledRev_eq :
    ∀ (k v base : ℕ) (acc : List ℕ),
      unpackRow18ScaledRev k (v >>> (18 * base)) acc =
        (listOfFn (fun i => getPacked18 v i * 1000000000) k base).reverse ++ acc
  | 0, _, _, acc => by simp [unpackRow18ScaledRev, listOfFn]
  | k + 1, v, base, acc => by
    unfold unpackRow18ScaledRev listOfFn
    rw [withNat_eq, shr_step v 18 base]
    rw [unpackRow18ScaledRev_eq k v (base + 1)]
    simp [List.reverse_cons, List.append_assoc, getPacked18]

theorem unpackPrefix30Rev_eq :
    ∀ (k v base : ℕ) (acc : List ℕ),
      unpackPrefix30Rev k (v >>> (30 * base)) acc =
        (listOfFn (fun i => getPacked30 v i) k base).reverse ++ acc
  | 0, _, _, acc => by simp [unpackPrefix30Rev, listOfFn]
  | k + 1, v, base, acc => by
    unfold unpackPrefix30Rev listOfFn
    rw [withNat_eq, shr_step v 30 base]
    rw [unpackPrefix30Rev_eq k v (base + 1)]
    simp [List.reverse_cons, List.append_assoc, getPacked30]

theorem maxN_comm (a b : ℕ) : maxN a b = maxN b a := by
  unfold maxN
  cases h1 : Nat.ble a b <;> cases h2 : Nat.ble b a <;> dsimp only [] <;> try rfl
  · have := lt_of_ble_false h1; have := lt_of_ble_false h2; omega
  · have := Nat.le_of_ble_eq_true h1; have := Nat.le_of_ble_eq_true h2; omega

theorem maxN_assoc (a b c : ℕ) : maxN (maxN a b) c = maxN a (maxN b c) := by
  unfold maxN
  cases h1 : Nat.ble a b <;> cases h2 : Nat.ble b c <;> cases h3 : Nat.ble a c <;>
    dsimp only [] <;>
    repeat (first
      | rw [h1] | rw [h2] | rw [h3]
      | (have := Nat.le_of_ble_eq_true h1; omega)
      | (have := lt_of_ble_false h1; omega))
  all_goals
    try (have := Nat.le_of_ble_eq_true h1)
    try (have := lt_of_ble_false h1)
    try (have := Nat.le_of_ble_eq_true h2)
    try (have := lt_of_ble_false h2)
    try (have := Nat.le_of_ble_eq_true h3)
    try (have := lt_of_ble_false h3)
    try omega

theorem maxN_idem (a : ℕ) : maxN a a = a := by
  unfold maxN; cases Nat.ble a a <;> rfl

theorem maxN_zero_left (a : ℕ) : maxN 0 a = a := by
  unfold maxN; rw [Nat.ble_eq.mpr (Nat.zero_le a)]

theorem minN_comm (a b : ℕ) : minN a b = minN b a := by
  unfold minN
  cases h1 : Nat.ble a b <;> cases h2 : Nat.ble b a <;> dsimp only [] <;> try rfl
  · have := lt_of_ble_false h1; have := lt_of_ble_false h2; omega
  · have := Nat.le_of_ble_eq_true h1; have := Nat.le_of_ble_eq_true h2; omega

theorem minN_assoc (a b c : ℕ) : minN (minN a b) c = minN a (minN b c) := by
  unfold minN
  cases h1 : Nat.ble a b <;> cases h2 : Nat.ble b c <;> cases h3 : Nat.ble a c <;>
    dsimp only []
  all_goals
    try rw [h1]
    try rw [h2]
    try rw [h3]
    try (have := Nat.le_of_ble_eq_true h1)
    try (have := lt_of_ble_false h1)
    try (have := Nat.le_of_ble_eq_true h2)
    try (have := lt_of_ble_false h2)
    try (have := Nat.le_of_ble_eq_true h3)
    try (have := lt_of_ble_false h3)
    try omega

theorem minN_idem (a : ℕ) : minN a a = a := by
  unfold minN; cases Nat.ble a a <;> rfl

theorem minN_eq_left {a b : ℕ} (h : a ≤ b) : minN a b = a := by
  unfold minN; rw [Nat.ble_eq.mpr h]

theorem minN_eq_right {a b : ℕ} (h : b ≤ a) : minN a b = b := by
  rw [minN_comm]; exact minN_eq_left h

theorem maxN_eq_left {a b : ℕ} (h : b ≤ a) : maxN a b = a := by
  rw [maxN_comm]; unfold maxN; rw [Nat.ble_eq.mpr h]

theorem maxN_eq_right {a b : ℕ} (h : a ≤ b) : maxN a b = b := by
  unfold maxN; rw [Nat.ble_eq.mpr h]

theorem land_lt_two_pow (x M : ℕ) : Nat.land x ((1 <<< M) - 1) < 2 ^ M := by
  rw [land_eq_and, one_shiftLeft_eq_pow, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt x (Nat.two_pow_pos M)

theorem mask20_eq : MASK20 = (1 <<< 20) - 1 := by
  unfold MASK20; rfl

theorem mask20_lt : ∀ x, Nat.land x MASK20 < 2 ^ 20 := by
  intro x
  rw [mask20_eq]; exact land_lt_two_pow x 20

theorem getPacked20_lt (v q : ℕ) : getPacked20 v q < 2 ^ 20 := mask20_lt _

/-! #### 20-bit SWAR Lane Isolation (for `swarLe G20_708`, `swarMax20S`, `swarMin20S`) -/

def unitMaskRec (W : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + (unitMaskRec W n <<< W)

def guardMaskRec (W : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (1 <<< (W - 1)) + (guardMaskRec W n <<< W)

theorem unitMaskRec_mul (W : ℕ) (hW : 1 ≤ W) :
    ∀ n, ((1 <<< W) - 1) * unitMaskRec W n = (1 <<< (W * n)) - 1
  | 0 => by simp [unitMaskRec]
  | n + 1 => by
    simp only [unitMaskRec]
    rw [Nat.mul_add, Nat.mul_one]
    have hshift : ((1 <<< W) - 1) * (unitMaskRec W n <<< W) = (((1 <<< W) - 1) * unitMaskRec W n) * 2 ^ W := by
      rw [Nat.shiftLeft_eq (unitMaskRec W n) W, Nat.mul_assoc]
    rw [hshift, unitMaskRec_mul W hW n]
    simp only [one_shiftLeft_eq_pow]
    have h1 : 1 ≤ 2 ^ W := Nat.two_pow_pos W
    have h2 : 1 ≤ 2 ^ (W * n) := Nat.two_pow_pos (W * n)
    have hexp : 2 ^ (W * (n + 1)) = 2 ^ (W * n) * 2 ^ W := by
      rw [Nat.mul_succ, Nat.pow_add]
    rw [hexp, Nat.mul_sub_right_distrib, Nat.one_mul]
    have hge : 2 ^ W ≤ 2 ^ (W * n) * 2 ^ W := Nat.le_mul_of_pos_left _ h2
    omega

theorem unitMask_eq_rec (W n : ℕ) (hW : 1 ≤ W) : unitMask W n = unitMaskRec W n := by
  unfold unitMask
  rw [← unitMaskRec_mul W hW n]
  have hpos : 0 < (1 <<< W) - 1 := by
    rw [one_shiftLeft_eq_pow]
    have : 2 ≤ 2 ^ W := Nat.le_trans (by omega) (Nat.pow_le_pow_right (by omega) hW)
    omega
  rw [Nat.mul_comm, Nat.mul_div_cancel _ hpos]

theorem guardMaskRec_eq (W : ℕ) (hW : 1 ≤ W) :
    ∀ n, guardMaskRec W n = unitMaskRec W n <<< (W - 1)
  | 0 => by simp [guardMaskRec, unitMaskRec]
  | n + 1 => by
    simp only [guardMaskRec, unitMaskRec]
    rw [guardMaskRec_eq W hW n]
    simp only [Nat.shiftLeft_eq, Nat.add_mul, Nat.one_mul]
    congr 1
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (W - 1)) (2 ^ W), ← Nat.mul_assoc]

theorem guardMask_eq_rec (W n : ℕ) (hW : 1 ≤ W) : guardMask W n = guardMaskRec W n := by
  unfold guardMask
  rw [unitMask_eq_rec W n hW, guardMaskRec_eq W hW n]

theorem G20_708_eq : G20_708 = guardMaskRec 20 708 := by
  unfold G20_708
  exact guardMask_eq_rec 20 708 (by omega)

theorem testBit_one_shiftLeft (m k : ℕ) : (1 <<< m).testBit k = decide (m = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : m ≤ k
  · simp only [show k ≥ m by omega, decide_true, Bool.true_and]
    cases hsub : k - m with
    | zero =>
      have : m = k := by omega
      simp [this]
    | succ d =>
      have hne : m ≠ k := by omega
      have h0 : (1 : ℕ).testBit (d + 1) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hne, h0]
  · have hne : m ≠ k := by omega
    have hnot : ¬(k ≥ m) := by omega
    simp [hne, hnot]

theorem testBit_add_mul_two_pow_lt (a b W k : ℕ) (hk : k < W) :
    (a + 2 ^ W * b).testBit k = a.testBit k := by
  have hdiv : 2 ^ W = 2 ^ k * 2 ^ (W - k) := by rw [← Nat.pow_add]; congr 1; omega
  have heven : (2 ^ (W - k) * b) % 2 = 0 := by
    have h2 : 2 ^ (W - k) = 2 * 2 ^ (W - k - 1) := by
      conv => lhs; rw [show W - k = (W - k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [h2, Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h1 : (a + 2 ^ W * b) / 2 ^ k = 2 ^ (W - k) * b + a / 2 ^ k := by
    rw [Nat.add_comm, hdiv, Nat.mul_assoc, Nat.mul_add_div (Nat.two_pow_pos k)]
  rw [h1]
  have hmod1 : (1 &&& (2 ^ (W - k) * b + a / 2 ^ k)) = (2 ^ (W - k) * b + a / 2 ^ k) % 2 := by
    rw [Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have hmod2 : (1 &&& (a / 2 ^ k)) = (a / 2 ^ k) % 2 := by
    rw [Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
  rw [hmod1, hmod2, Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]

theorem testBit_add_mul_two_pow_ge (a b W k : ℕ) (ha : a < 2 ^ W) (hk : W ≤ k) :
    (a + 2 ^ W * b).testBit k = b.testBit (k - W) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ k = 2 ^ W * 2 ^ (k - W) := by rw [← Nat.pow_add]; congr 1; omega
  have h1 : (a + 2 ^ W * b) / 2 ^ k = b / 2 ^ (k - W) := by
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos W),
        Nat.div_eq_of_lt ha, Nat.add_zero]
  rw [h1]

theorem guardMaskRec_testBit (W : ℕ) (hW : 1 ≤ W) :
    ∀ (n k : ℕ), (guardMaskRec W n).testBit k = (decide (k / W < n) && decide (k % W = W - 1))
  | 0, k => by simp [guardMaskRec]
  | n + 1, k => by
    simp only [guardMaskRec]
    have hdisj : (1 <<< (W - 1)) < 2 ^ W := by
      rw [one_shiftLeft_eq_pow]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have hadd : (1 <<< (W - 1)) + (guardMaskRec W n <<< W) =
        (1 <<< (W - 1)) ||| (guardMaskRec W n <<< W) := by
      rw [Nat.shiftLeft_eq (guardMaskRec W n) W]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_or, Nat.testBit_mul_two_pow, Nat.mul_comm (guardMaskRec W n) (2 ^ W)]
      by_cases hj : j < W
      · have hgt : ¬(W ≤ j) := by omega
        have hfalse : decide (W ≤ j) = false := decide_eq_false hgt
        rw [hfalse, Bool.false_and, Bool.or_false]
        exact testBit_add_mul_two_pow_lt (1 <<< (W - 1)) (guardMaskRec W n) W j hj
      · have hge : W ≤ j := by omega
        have hlow : (1 <<< (W - 1)).testBit j = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hdisj (Nat.pow_le_pow_right (by omega) hge))
        have htrue : decide (W ≤ j) = true := decide_eq_true hge
        rw [htrue, Bool.true_and, hlow, Bool.false_or]
        exact testBit_add_mul_two_pow_ge (1 <<< (W - 1)) (guardMaskRec W n) W j hdisj hge
    rw [hadd, Nat.testBit_or, testBit_one_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hk : k < W
    · have hdiv0 : k / W = 0 := Nat.div_eq_of_lt hk
      have hmodk : k % W = k := Nat.mod_eq_of_lt hk
      have hnot : ¬(k ≥ W) := by omega
      simp only [hnot, decide_false, Bool.false_and, Bool.or_false, hdiv0, hmodk,
                 Nat.zero_lt_succ, decide_true, Bool.true_and]
      by_cases heq : k = W - 1
      · simp [heq]
      · have hne : W - 1 ≠ k := fun h => heq h.symm
        simp [heq, hne]
    · have hge : W ≤ k := by omega
      have hne : W - 1 ≠ k := by omega
      simp only [hne, decide_false, Bool.false_or, show k ≥ W by omega, decide_true, Bool.true_and]
      rw [guardMaskRec_testBit W hW n (k - W)]
      have hdiv : (k - W) / W + 1 = k / W := by
        have := Nat.div_eq_sub_div (by omega : 0 < W) hge
        omega
      have hmod : (k - W) % W = k % W := by
        have := Nat.mod_eq_sub_mod hge
        omega
      rw [hmod]
      congr 1
      by_cases hlt : (k - W) / W < n
      · have hlt' : k / W < n + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬(k / W < n + 1) := by omega
        simp [hlt, hlt']

theorem lt_two_pow19_of_testBit19_false {v : ℕ} (hlt : v < 2 ^ 20) (h19 : v.testBit 19 = false) :
    v < 2 ^ 19 := by
  match Nat.lt_or_ge v (2 ^ 19) with
  | .inl h => exact h
  | .inr hge =>
    have hd : v / 2 ^ 19 = 1 := by omega
    have ht : v.testBit 19 = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hd]; rfl
    rw [h19] at ht; contradiction

theorem swar20_sub_lane (n : ℕ) :
    ∀ (x y : ℕ),
      x < 2 ^ (20 * n) → y < 2 ^ (20 * n) →
      Nat.land x (guardMaskRec 20 n) = 0 →
      Nat.land y (guardMaskRec 20 n) = 0 →
      ∀ q < n,
        Nat.land (((guardMaskRec 20 n + x) - y) >>> (20 * q)) MASK20 =
          (2 ^ 19 + getPacked20 x q) - getPacked20 y q := by
  induction n with
  | zero => intro _ _ _ _ _ hq; omega
  | succ n ih =>
    intro x y hx hy hgx hgy q hq
    let x0 := x % 2 ^ 20
    let x1 := x / 2 ^ 20
    let y0 := y % 2 ^ 20
    let y1 := y / 2 ^ 20
    have hx_eq : x = x0 + 2 ^ 20 * x1 := by rw [Nat.add_comm]; exact (Nat.div_add_mod x (2 ^ 20)).symm
    have hy_eq : y = y0 + 2 ^ 20 * y1 := by rw [Nat.add_comm]; exact (Nat.div_add_mod y (2 ^ 20)).symm
    have hgx_bit : ∀ k, (x.testBit k && (guardMaskRec 20 (n + 1)).testBit k) = false := by
      intro k
      have h := congrArg (fun v => v.testBit k) hgx
      simpa [land_eq_and, Nat.testBit_and] using h
    have hgy_bit : ∀ k, (y.testBit k && (guardMaskRec 20 (n + 1)).testBit k) = false := by
      intro k
      have h := congrArg (fun v => v.testBit k) hgy
      simpa [land_eq_and, Nat.testBit_and] using h
    have hx0_lt : x0 < 2 ^ 19 := by
      have h19 : x0.testBit 19 = false := by
        have h := hgx_bit 19
        rw [guardMaskRec_testBit 20 (by omega) (n + 1) 19] at h
        have hd : 19 / 20 < n + 1 := by omega
        have hm : 19 % 20 = 20 - 1 := by omega
        simp only [hd, hm, decide_true, Bool.and_true] at h
        have hx0b : x0.testBit 19 = x.testBit 19 := by
          show (x % 2 ^ 20).testBit 19 = x.testBit 19
          rw [Nat.testBit_mod_two_pow]; simp
        rwa [hx0b]
      exact lt_two_pow19_of_testBit19_false (Nat.mod_lt x (Nat.two_pow_pos 20)) h19
    have hy0_lt : y0 < 2 ^ 19 := by
      have h19 : y0.testBit 19 = false := by
        have h := hgy_bit 19
        rw [guardMaskRec_testBit 20 (by omega) (n + 1) 19] at h
        have hd : 19 / 20 < n + 1 := by omega
        have hm : 19 % 20 = 20 - 1 := by omega
        simp only [hd, hm, decide_true, Bool.and_true] at h
        have hy0b : y0.testBit 19 = y.testBit 19 := by
          show (y % 2 ^ 20).testBit 19 = y.testBit 19
          rw [Nat.testBit_mod_two_pow]; simp
        rwa [hy0b]
      exact lt_two_pow19_of_testBit19_false (Nat.mod_lt y (Nat.two_pow_pos 20)) h19
    have hx1_lt : x1 < 2 ^ (20 * n) := by
      have hexp : 2 ^ (20 * (n + 1)) = 2 ^ (20 * n) * 2 ^ 20 := by rw [Nat.mul_succ, Nat.pow_add]
      rw [hexp] at hx
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
    have hy1_lt : y1 < 2 ^ (20 * n) := by
      have hexp : 2 ^ (20 * (n + 1)) = 2 ^ (20 * n) * 2 ^ 20 := by rw [Nat.mul_succ, Nat.pow_add]
      rw [hexp] at hy
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hy)
    have hgx1 : Nat.land x1 (guardMaskRec 20 n) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit]
      have h := hgx_bit (k + 20)
      rw [guardMaskRec_testBit 20 (by omega) (n + 1) (k + 20)] at h
      rw [guardMaskRec_testBit 20 (by omega) n k]
      have hx1b : x1.testBit k = x.testBit (k + 20) := by
        show (x / 2 ^ 20).testBit k = x.testBit (k + 20)
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm]
      have hd : (k + 20) / 20 = k / 20 + 1 := by omega
      have hm : (k + 20) % 20 = k % 20 := by omega
      rw [hd, hm] at h
      have hlt_eq : decide (k / 20 + 1 < n + 1) = decide (k / 20 < n) := by
        by_cases hc : k / 20 < n <;> simp [hc]
      rw [hlt_eq] at h
      rwa [hx1b]
    have hgy1 : Nat.land y1 (guardMaskRec 20 n) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit]
      have h := hgy_bit (k + 20)
      rw [guardMaskRec_testBit 20 (by omega) (n + 1) (k + 20)] at h
      rw [guardMaskRec_testBit 20 (by omega) n k]
      have hy1b : y1.testBit k = y.testBit (k + 20) := by
        show (y / 2 ^ 20).testBit k = y.testBit (k + 20)
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm]
      have hd : (k + 20) / 20 = k / 20 + 1 := by omega
      have hm : (k + 20) % 20 = k % 20 := by omega
      rw [hd, hm] at h
      have hlt_eq : decide (k / 20 + 1 < n + 1) = decide (k / 20 < n) := by
        by_cases hc : k / 20 < n <;> simp [hc]
      rw [hlt_eq] at h
      rwa [hy1b]
    have hge_hi : y1 ≤ guardMaskRec 20 n + x1 := by
      have hle_g : ∀ m z, z < 2 ^ (20 * m) → Nat.land z (guardMaskRec 20 m) = 0 → z ≤ guardMaskRec 20 m := by
        intro m
        induction m with
        | zero => intro z hz _; omega
        | succ m ihm =>
          intro z hz hgz
          let z0 := z % 2 ^ 20
          let z1 := z / 2 ^ 20
          have hz_eq : z = z0 + 2 ^ 20 * z1 := by rw [Nat.add_comm]; exact (Nat.div_add_mod z (2 ^ 20)).symm
          have hgz_b : ∀ k, (z.testBit k && (guardMaskRec 20 (m + 1)).testBit k) = false := by
            intro k; have h := congrArg (fun v => v.testBit k) hgz; simpa [land_eq_and, Nat.testBit_and] using h
          have hz0_lt : z0 < 2 ^ 19 := by
            have h19 : z0.testBit 19 = false := by
              have h := hgz_b 19
              rw [guardMaskRec_testBit 20 (by omega) (m + 1) 19] at h
              simp only [show 19 / 20 < m + 1 by omega, show 19 % 20 = 19 by omega, decide_true, Bool.and_true] at h
              have : z0.testBit 19 = z.testBit 19 := by
                show Nat.testBit (z % 2 ^ 20) 19 = z.testBit 19
                rw [Nat.testBit_mod_two_pow]; simp
              rwa [this]
            exact lt_two_pow19_of_testBit19_false (Nat.mod_lt z (Nat.two_pow_pos 20)) h19
          have hz1_lt : z1 < 2 ^ (20 * m) := by
            have hexp : 2 ^ (20 * (m + 1)) = 2 ^ (20 * m) * 2 ^ 20 := by rw [Nat.mul_succ, Nat.pow_add]
            rw [hexp] at hz
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hz)
          have hgz1 : Nat.land z1 (guardMaskRec 20 m) = 0 := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit]
            have h := hgz_b (k + 20)
            rw [guardMaskRec_testBit 20 (by omega) (m + 1) (k + 20)] at h
            rw [guardMaskRec_testBit 20 (by omega) m k]
            have hz1b : z1.testBit k = z.testBit (k + 20) := by
              show Nat.testBit (z / 2 ^ 20) k = Nat.testBit z (k + 20)
              rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm]
            have hd : (k + 20) / 20 = k / 20 + 1 := by omega
            have hm : (k + 20) % 20 = k % 20 := by omega
            rw [hd, hm] at h
            have hlt_eq : decide (k / 20 + 1 < m + 1) = decide (k / 20 < m) := by
              by_cases hc : k / 20 < m <;> simp [hc]
            rw [hlt_eq] at h; rwa [hz1b]
          have h1 := ihm z1 hz1_lt hgz1
          simp only [guardMaskRec]
          rw [one_shiftLeft_eq_pow, Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 20)]
          have hmul : 2 ^ 20 * z1 ≤ 2 ^ 20 * guardMaskRec 20 m := Nat.mul_le_mul_left _ h1
          omega
      have := hle_g n y1 hy1_lt hgy1
      omega
    have hsplit : (guardMaskRec 20 (n + 1) + x) - y =
        ((2 ^ 19 + x0) - y0) + 2 ^ 20 * ((guardMaskRec 20 n + x1) - y1) := by
      simp only [guardMaskRec]
      rw [one_shiftLeft_eq_pow, Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 20)]
      conv => lhs; rw [hx_eq, hy_eq]
      have hlo : y0 ≤ 2 ^ 19 + x0 := by omega
      have hmul_sub : 2 ^ 20 * ((guardMaskRec 20 n + x1) - y1) =
          2 ^ 20 * (guardMaskRec 20 n + x1) - 2 ^ 20 * y1 :=
        Nat.mul_sub_left_distrib (2 ^ 20) (guardMaskRec 20 n + x1) y1
      have hge_mul : 2 ^ 20 * y1 ≤ 2 ^ 20 * (guardMaskRec 20 n + x1) :=
        Nat.mul_le_mul_left _ hge_hi
      rw [hmul_sub, Nat.mul_add]
      omega
    have hlow_lt : (2 ^ 19 + x0) - y0 < 2 ^ 20 := by omega
    cases q with
    | zero =>
      rw [Nat.mul_zero, Nat.shiftRight_zero, hsplit]
      rw [mask20_eq, land_eq_and, one_shiftLeft_eq_pow, Nat.and_two_pow_sub_one_eq_mod,
          Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow_lt]
      unfold getPacked20
      rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftRight_zero, mask20_eq,
          land_eq_and, land_eq_and, one_shiftLeft_eq_pow,
          Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    | succ q' =>
      have hsh : 20 * (q' + 1) = 20 + 20 * q' := by omega
      rw [hsh, ← shr_add_eq, hsplit]
      have hdiv20 : (((2 ^ 19 + x0) - y0) + 2 ^ 20 * ((guardMaskRec 20 n + x1) - y1)) >>> 20 =
          (guardMaskRec 20 n + x1) - y1 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos 20),
            Nat.div_eq_of_lt hlow_lt, Nat.add_zero]
      rw [hdiv20, ih x1 y1 hx1_lt hy1_lt hgx1 hgy1 q' (by omega)]
      unfold getPacked20
      rw [hsh, ← shr_add_eq, ← shr_add_eq]
      have hx_sh : x >>> 20 = x1 := Nat.shiftRight_eq_div_pow x 20
      have hy_sh : y >>> 20 = y1 := Nat.shiftRight_eq_div_pow y 20
      rw [hx_sh, hy_sh]

theorem swarLe_G20_lane (x y : ℕ)
    (hx : x < 2 ^ (20 * 708)) (hy : y < 2 ^ (20 * 708))
    (hgx : Nat.land x G20_708 = 0) (hgy : Nat.land y G20_708 = 0)
    (hle : swarLe G20_708 x y = true) :
    ∀ q < 708, getPacked20 x q ≤ getPacked20 y q := by
  intro q hq
  unfold swarLe at hle
  have heq : Nat.land ((G20_708 + y) - x) G20_708 = G20_708 := Nat.eq_of_beq_eq_true hle
  rw [G20_708_eq] at heq hgx hgy
  have hbit := congrArg (fun v => v.testBit (20 * q + 19)) heq
  rw [land_eq_and, Nat.testBit_and] at hbit
  have hg1 : (guardMaskRec 20 708).testBit (20 * q + 19) = true := by
    rw [guardMaskRec_testBit 20 (by omega) 708 (20 * q + 19)]
    have hd : (20 * q + 19) / 20 = q := by omega
    have hm : (20 * q + 19) % 20 = 19 := by omega
    simp [hd, hm, hq]
  rw [hg1, Bool.and_true] at hbit
  have hlane := swar20_sub_lane 708 y x hy hx hgy hgx q hq
  have hb_lane : (Nat.land (((guardMaskRec 20 708 + y) - x) >>> (20 * q)) MASK20).testBit 19 = true := by
    rw [mask20_eq, land_eq_and, Nat.testBit_and, one_shiftLeft_eq_pow,
        Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
    simpa using hbit
  rw [hlane] at hb_lane
  match Nat.lt_or_ge (getPacked20 y q) (getPacked20 x q) with
  | .inr h => exact h
  | .inl hgt =>
    have hlt19 : (2 ^ 19 + getPacked20 y q) - getPacked20 x q < 2 ^ 19 := by omega
    have hf := Nat.testBit_lt_two_pow hlt19
    exact Bool.noConfusion (hb_lane.symm.trans hf)

theorem mul_mask19_spec :
    ∀ (n t : ℕ),
      (∀ j, t.testBit j = true → j % 20 = 0 ∧ j / 20 < n) →
      (∀ k, (t * ((1 <<< 19) - 1)).testBit k = (decide (k % 20 < 19) && t.testBit (20 * (k / 20)))) ∧
      t * ((1 <<< 19) - 1) < 2 ^ (20 * n)
  | 0, t, ht => by
    have ht0 : t = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.zero_testBit]
      cases hj : t.testBit j
      · rfl
      · have := (ht j hj).2; omega
    subst ht0
    refine ⟨fun k => by simp, by omega⟩
  | n' + 1, t, ht => by
    let t0 := t % 2
    let t1 := t / 2 ^ 20
    have ht0_lt2 : t0 < 2 := Nat.mod_lt t (by omega)
    have ht0_lt20 : t0 < 2 ^ 20 := by omega
    have ht_eq : t = t0 + 2 ^ 20 * t1 := by
      apply Nat.eq_of_testBit_eq; intro j
      by_cases hj : j < 20
      · rw [testBit_add_mul_two_pow_lt t0 t1 20 j hj]
        cases j with
        | zero =>
          simp only [t0, Nat.testBit, Nat.shiftRight_zero]
          have h1 : 1 &&& (t % 2) = t % 2 := by
            rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod (t % 2) 1, Nat.mod_mod]
          have h2 : 1 &&& t = t % 2 := by
            rw [Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod t 1
          rw [h1, h2]
        | succ j' =>
          have hpow : 2 ≤ 2 ^ (j' + 1) :=
            Nat.le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
          have h0 : t0.testBit (j' + 1) = false := Nat.testBit_lt_two_pow (by omega)
          rw [h0]
          cases htj : t.testBit (j' + 1)
          · rfl
          · have := (ht (j' + 1) htj).1; omega
      · have hge : 20 ≤ j := by omega
        rw [testBit_add_mul_two_pow_ge t0 t1 20 j ht0_lt20 hge]
        symm
        show Nat.testBit (t / 2 ^ 20) (j - 20) = Nat.testBit t j
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, show 20 + (j - 20) = j by omega]
    have ht1_prop : ∀ j, t1.testBit j = true → j % 20 = 0 ∧ j / 20 < n' := by
      intro j hj
      have : t.testBit (j + 20) = true := by
        have h : t1.testBit j = t.testBit (j + 20) := by
          show Nat.testBit (t / 2 ^ 20) j = Nat.testBit t (j + 20)
          rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm]
        rwa [← h]
      have h := ht (j + 20) this
      omega
    rcases mul_mask19_spec n' t1 ht1_prop with ⟨ih_bit, ih_lt⟩
    have hprod : t * ((1 <<< 19) - 1) = t0 * ((1 <<< 19) - 1) + 2 ^ 20 * (t1 * ((1 <<< 19) - 1)) := by
      conv => lhs; rw [ht_eq]
      rw [Nat.add_mul, Nat.mul_assoc]
    have hlow_lt : t0 * ((1 <<< 19) - 1) < 2 ^ 20 := by
      rw [one_shiftLeft_eq_pow]
      have hle1 : t0 * (2 ^ 19 - 1) ≤ 1 * (2 ^ 19 - 1) := Nat.mul_le_mul_right _ (by omega)
      exact Nat.lt_of_le_of_lt hle1 (by decide)
    refine ⟨fun k => ?_, ?_⟩
    · rw [hprod]
      by_cases hk : k < 20
      · rw [testBit_add_mul_two_pow_lt _ _ 20 k hk, show k / 20 = 0 by omega, Nat.mul_zero,
            show k % 20 = k by omega]
        have ht0_b : t.testBit 0 = decide (t0 = 1) := by
          simp only [t0, Nat.testBit, Nat.shiftRight_zero]
          have : 1 &&& t = t % 2 := by rw [Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod t 1
          rw [this]
          by_cases h0 : t % 2 = 1
          · simp [h0]
          · have : t % 2 = 0 := by omega
            simp [this]
        rw [ht0_b]
        by_cases h1 : t0 = 1
        · rw [h1, Nat.one_mul, one_shiftLeft_eq_pow, Nat.testBit_two_pow_sub_one]; simp
        · have h0 : t0 = 0 := by omega
          rw [h0, Nat.zero_mul]; simp
      · have hge : 20 ≤ k := by omega
        rw [testBit_add_mul_two_pow_ge _ _ 20 k hlow_lt hge, ih_bit (k - 20)]
        have hmod : (k - 20) % 20 = k % 20 := by omega
        rw [hmod]
        congr 1
        show Nat.testBit (t / 2 ^ 20) (20 * ((k - 20) / 20)) = Nat.testBit t (20 * (k / 20))
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
            show 20 + 20 * ((k - 20) / 20) = 20 * (k / 20) by omega]
    · rw [hprod]
      have hexp : 2 ^ (20 * (n' + 1)) = 2 ^ 20 * 2 ^ (20 * n') := by
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
      rw [hexp]
      have h1 : t1 * ((1 <<< 19) - 1) + 1 ≤ 2 ^ (20 * n') := ih_lt
      have h2 : 2 ^ 20 * (t1 * ((1 <<< 19) - 1) + 1) ≤ 2 ^ 20 * 2 ^ (20 * n') :=
        Nat.mul_le_mul_left _ h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlow_lt _) (by rw [Nat.add_comm]; exact h2)

theorem swar20_mask_lane (n : ℕ) (x y : ℕ)
    (hx : x < 2 ^ (20 * n)) (hy : y < 2 ^ (20 * n))
    (hgx : Nat.land x (guardMaskRec 20 n) = 0)
    (hgy : Nat.land y (guardMaskRec 20 n) = 0) :
    let G := guardMaskRec 20 n
    let b := Nat.land ((G + x) - y) G
    let m := b - (b >>> 19)
    (∀ q < n,
      (getPacked20 y q ≤ getPacked20 x q →
        Nat.land (m >>> (20 * q)) MASK20 = (1 <<< 19) - 1) ∧
      (getPacked20 x q < getPacked20 y q →
        Nat.land (m >>> (20 * q)) MASK20 = 0)) ∧
    m < 2 ^ (20 * n) ∧ Nat.land m G = 0 := by
  intro G b m
  have hb_bit : ∀ k, b.testBit k =
      (decide (k / 20 < n) && decide (k % 20 = 19) && decide (getPacked20 y (k / 20) ≤ getPacked20 x (k / 20))) := by
    intro k
    simp only [b, land_eq_and, Nat.testBit_and, G, guardMaskRec_testBit 20 (by omega) n k]
    by_cases h1 : k / 20 < n
    · by_cases h2 : k % 20 = 19
      · simp only [h1, h2, decide_true, Bool.true_and, Bool.and_true]
        have hk : k = 20 * (k / 20) + 19 := by omega
        have hlane := swar20_sub_lane n x y hx hy hgx hgy (k / 20) h1
        have ht : (((guardMaskRec 20 n + x) - y).testBit k) =
            ((2 ^ 19 + getPacked20 x (k / 20)) - getPacked20 y (k / 20)).testBit 19 := by
          rw [← hlane]
          rw [mask20_eq, land_eq_and, Nat.testBit_and, one_shiftLeft_eq_pow,
              Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, ← hk]
          simp
        rw [ht]
        have hgx_q : getPacked20 x (k / 20) < 2 ^ 19 := by
          have hb19 := congrArg (fun v => v.testBit (20 * (k / 20) + 19)) hgx
          rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit,
              guardMaskRec_testBit 20 (by omega) n (20 * (k / 20) + 19)] at hb19
          simp only [show (20 * (k / 20) + 19) / 20 = k / 20 by omega,
                     show (20 * (k / 20) + 19) % 20 = 19 by omega, h1, decide_true, Bool.and_true] at hb19
          have h19 : (getPacked20 x (k / 20)).testBit 19 = false := by
            unfold getPacked20
            rw [mask20_eq, land_eq_and, Nat.testBit_and, one_shiftLeft_eq_pow,
                Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
            simp [hb19]
          exact lt_two_pow19_of_testBit19_false (getPacked20_lt x (k / 20)) h19
        have hgy_q : getPacked20 y (k / 20) < 2 ^ 19 := by
          have hb19 := congrArg (fun v => v.testBit (20 * (k / 20) + 19)) hgy
          rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit,
              guardMaskRec_testBit 20 (by omega) n (20 * (k / 20) + 19)] at hb19
          simp only [show (20 * (k / 20) + 19) / 20 = k / 20 by omega,
                     show (20 * (k / 20) + 19) % 20 = 19 by omega, h1, decide_true, Bool.and_true] at hb19
          have h19 : (getPacked20 y (k / 20)).testBit 19 = false := by
            unfold getPacked20
            rw [mask20_eq, land_eq_and, Nat.testBit_and, one_shiftLeft_eq_pow,
                Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
            simp [hb19]
          exact lt_two_pow19_of_testBit19_false (getPacked20_lt y (k / 20)) h19
        by_cases hle : getPacked20 y (k / 20) ≤ getPacked20 x (k / 20)
        · simp only [hle, decide_true]
          have hd : ((2 ^ 19 + getPacked20 x (k / 20)) - getPacked20 y (k / 20)) / 2 ^ 19 = 1 := by omega
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hd]; rfl
        · simp only [hle, decide_false]
          exact Nat.testBit_lt_two_pow (by omega)
      · simp [h1, h2]
    · simp [h1]
  -- Now prove `m = b - (b >>> 19)` has bit `k` equal to `(k / 20 < n) && (k % 20 < 19) && (y[k/20] <= x[k/20])`!
  -- Because `b = (b >>> 19) * 2^19` (all bits of `b` are at `20*q + 19`), `b - (b >>> 19) = (b >>> 19) * (2^19 - 1)`.
  have hb_mul : b = (b >>> 19) * 2 ^ 19 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mul_two_pow, Nat.testBit_shiftRight, hb_bit k]
    by_cases hk : 19 ≤ k
    · simp only [hk, decide_true, Bool.true_and]
      have : 19 + (k - 19) = k := by omega
      rw [this, hb_bit k]
    · have hm : k % 20 ≠ 19 := by omega
      simp [hk, hm]
  have hm_eq : m = (b >>> 19) * ((1 <<< 19) - 1) := by
    show b - (b >>> 19) = (b >>> 19) * ((1 <<< 19) - 1)
    rw [one_shiftLeft_eq_pow, Nat.mul_sub_left_distrib, Nat.mul_one, ← hb_mul]
  have ht_prop : ∀ j, (b >>> 19).testBit j = true → j % 20 = 0 ∧ j / 20 < n := by
    intro j hj
    rw [Nat.testBit_shiftRight, hb_bit (19 + j)] at hj
    have h1 := bool_and_left (bool_and_left hj)
    have h2 := bool_and_right (bool_and_left hj)
    have h1' : (19 + j) / 20 < n := of_decide_eq_true h1
    have h2' : (19 + j) % 20 = 19 := of_decide_eq_true h2
    omega
  rcases mul_mask19_spec n (b >>> 19) ht_prop with ⟨hm_bit, hm_lt⟩
  rw [← hm_eq] at hm_bit hm_lt
  refine ⟨fun q hq => ⟨fun hle => ?_, fun hlt => ?_⟩, hm_lt, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro k
    rw [mask20_eq, land_eq_and, Nat.testBit_and, one_shiftLeft_eq_pow, one_shiftLeft_eq_pow,
        Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, hm_bit]
    by_cases hk : k < 19
    · have hk20 : k < 20 := by omega
      have hmod : (20 * q + k) % 20 = k := by omega
      have hdiv : (20 * q + k) / 20 = q := by omega
      simp only [hk, hk20, hmod, hdiv, decide_true, Bool.and_true, Bool.true_and]
      rw [Nat.testBit_shiftRight, hb_bit (19 + 20 * q)]
      simp [show (19 + 20 * q) / 20 = q by omega, show (19 + 20 * q) % 20 = 19 by omega, hq, hle]
    · by_cases hk20 : k < 20
      · have hmod : (20 * q + k) % 20 = k := by omega
        simp [hk, hmod]
      · simp [hk, hk20]
  · apply Nat.eq_of_testBit_eq; intro k
    rw [mask20_eq, land_eq_and, Nat.testBit_and, one_shiftLeft_eq_pow,
        Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, hm_bit, Nat.zero_testBit]
    by_cases hk : k < 19
    · have hdiv : (20 * q + k) / 20 = q := by omega
      rw [hdiv, Nat.testBit_shiftRight, hb_bit (19 + 20 * q)]
      have hnot : ¬(getPacked20 y q ≤ getPacked20 x q) := by omega
      simp [show (19 + 20 * q) / 20 = q by omega, hnot]
    · by_cases hk20 : k < 20
      · have hmod : (20 * q + k) % 20 = k := by omega
        simp [hk, hmod]
      · simp [hk20]
  · apply Nat.eq_of_testBit_eq; intro k
    rw [land_eq_and, Nat.testBit_and, hm_bit, guardMaskRec_testBit 20 (by omega) n k, Nat.zero_testBit]
    by_cases h1 : k % 20 = 19
    · simp [h1]
    · simp [h1]

theorem add_eq_or_of_and_eq_zero_aux :
    ∀ (N a b : ℕ), a < 2 ^ N → b < 2 ^ N → a &&& b = 0 → a + b = a ||| b
  | 0, a, b, ha, hb, _ => by
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; rfl
  | N + 1, a, b, ha, hb, hand => by
    have ha1 : a / 2 < 2 ^ N := by rw [Nat.pow_succ] at ha; omega
    have hb1 : b / 2 < 2 ^ N := by rw [Nat.pow_succ] at hb; omega
    have hand1 : (a / 2) &&& (b / 2) = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.zero_testBit]
      have h := congrArg (fun v => v.testBit (k + 1)) hand
      rw [Nat.testBit_and, Nat.zero_testBit] at h
      have hta : (a / 2).testBit k = a.testBit (k + 1) := by
        have : a / 2 = a >>> 1 := (Nat.shiftRight_eq_div_pow a 1).symm
        rw [this, Nat.testBit_shiftRight, Nat.add_comm]
      have htb : (b / 2).testBit k = b.testBit (k + 1) := by
        have : b / 2 = b >>> 1 := (Nat.shiftRight_eq_div_pow b 1).symm
        rw [this, Nat.testBit_shiftRight, Nat.add_comm]
      rw [hta, htb]; exact h
    have h0 : a % 2 + b % 2 ≤ 1 := by
      have h := congrArg (fun v => v.testBit 0) hand
      rw [Nat.testBit_and, Nat.zero_testBit] at h
      have hta : a.testBit 0 = decide (a % 2 = 1) := by
        simp only [Nat.testBit, Nat.shiftRight_zero]; have := Nat.mod_lt a (by omega : 0 < 2)
        by_cases hc : a % 2 = 1
        · simp [hc]
        · have : a % 2 = 0 := by omega
          simp [this]
      have htb : b.testBit 0 = decide (b % 2 = 1) := by
        simp only [Nat.testBit, Nat.shiftRight_zero]; have := Nat.mod_lt b (by omega : 0 < 2)
        by_cases hc : b % 2 = 1
        · simp [hc]
        · have : b % 2 = 0 := by omega
          simp [this]
      rw [hta, htb] at h
      have := Nat.mod_lt a (by omega : 0 < 2)
      have := Nat.mod_lt b (by omega : 0 < 2)
      by_cases ha0 : a % 2 = 1 <;> by_cases hb0 : b % 2 = 1 <;> simp [ha0, hb0] at h <;> omega
    have ih := add_eq_or_of_and_eq_zero_aux N (a / 2) (b / 2) ha1 hb1 hand1
    have hsum : a + b = 2 * ((a / 2) ||| (b / 2)) + (a % 2 + b % 2) := by
      have hae := Nat.div_add_mod a 2
      have hbe := Nat.div_add_mod b 2
      rw [← ih]; omega
    rw [hsum]
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
      rw [Nat.testBit_or]
      have hmod : (2 * ((a / 2) ||| (b / 2)) + (a % 2 + b % 2)) % 2 = a % 2 + b % 2 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hl : (2 * ((a / 2) ||| (b / 2)) + (a % 2 + b % 2)).testBit 0 = decide (a % 2 + b % 2 = 1) := by
        simp only [Nat.testBit, Nat.shiftRight_zero]
        have hand1 : (1 &&& (2 * (a / 2 ||| b / 2) + (a % 2 + b % 2))) = (2 * (a / 2 ||| b / 2) + (a % 2 + b % 2)) % 2 := by
          rw [Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
        rw [hand1, hmod]
        by_cases h1 : a % 2 + b % 2 = 1
        · simp [h1]
        · have : a % 2 + b % 2 = 0 := by omega
          simp [this]
      have ha_t : a.testBit 0 = decide (a % 2 = 1) := by
        simp only [Nat.testBit, Nat.shiftRight_zero]
        have : 1 &&& a = a % 2 := by rw [Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod a 1
        rw [this]; have := Nat.mod_lt a (by omega : 0 < 2)
        by_cases hc : a % 2 = 1
        · simp [hc]
        · have : a % 2 = 0 := by omega
          simp [this]
      have hb_t : b.testBit 0 = decide (b % 2 = 1) := by
        simp only [Nat.testBit, Nat.shiftRight_zero]
        have : 1 &&& b = b % 2 := by rw [Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod b 1
        rw [this]; have := Nat.mod_lt b (by omega : 0 < 2)
        by_cases hc : b % 2 = 1
        · simp [hc]
        · have : b % 2 = 0 := by omega
          simp [this]
      rw [hl, ha_t, hb_t]
      have := Nat.mod_lt a (by omega : 0 < 2)
      have := Nat.mod_lt b (by omega : 0 < 2)
      by_cases ha0 : a % 2 = 1 <;> by_cases hb0 : b % 2 = 1
      · omega
      · have hb_z : b % 2 = 0 := by omega
        simp [ha0, hb_z]
      · have ha_z : a % 2 = 0 := by omega
        simp [ha_z, hb0]
      · have ha_z : a % 2 = 0 := by omega
        have hb_z : b % 2 = 0 := by omega
        simp [ha_z, hb_z]
    | succ k' =>
      rw [Nat.testBit_or]
      have hdiv : (2 * ((a / 2) ||| (b / 2)) + (a % 2 + b % 2)) / 2 = (a / 2) ||| (b / 2) := by
        rw [Nat.mul_add_div (by omega : 0 < 2), Nat.div_eq_of_lt (by omega : a % 2 + b % 2 < 2), Nat.add_zero]
      have hstep : (2 * ((a / 2) ||| (b / 2)) + (a % 2 + b % 2)).testBit (k' + 1) =
          ((a / 2) ||| (b / 2)).testBit k' := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm (2 ^ k') 2,
            ← Nat.div_div_eq_div_mul, hdiv, ← Nat.shiftRight_eq_div_pow]; rfl
      rw [hstep, Nat.testBit_or]
      have hta : (a / 2).testBit k' = a.testBit (k' + 1) := by
        have : a / 2 = a >>> 1 := (Nat.shiftRight_eq_div_pow a 1).symm
        rw [this, Nat.testBit_shiftRight, Nat.add_comm]
      have htb : (b / 2).testBit k' = b.testBit (k' + 1) := by
        have : b / 2 = b >>> 1 := (Nat.shiftRight_eq_div_pow b 1).symm
        rw [this, Nat.testBit_shiftRight, Nat.add_comm]
      rw [hta, htb]

theorem swar20_blend_testBit (N x y m : ℕ)
    (hx : x < 2 ^ N) (hy : y < 2 ^ N) (hm : m < 2 ^ N) :
    (∀ k, (Nat.land x m + (y - Nat.land y m)).testBit k =
      if m.testBit k then x.testBit k else y.testBit k) ∧
    Nat.land x m + (y - Nat.land y m) < 2 ^ N := by
  let c := y &&& ((2 ^ N - 1) ^^^ m)
  have hc_lt : c < 2 ^ N := by
    have : c ≤ y := Nat.and_le_left
    omega
  have hym_lt : Nat.land y m < 2 ^ N := by
    rw [land_eq_and]; have : y &&& m ≤ y := Nat.and_le_left; omega
  have hdisj_y : (y &&& m) &&& c = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [c, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hk : k < N
    · simp only [hk, decide_true]
      cases y.testBit k <;> cases m.testBit k <;> rfl
    · have hyk : y.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hyk]
  have hor_y : (y &&& m) ||| c = y := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [c, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < N
    · simp only [hk, decide_true]
      cases y.testBit k <;> cases m.testBit k <;> rfl
    · have hyk : y.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hyk]
  have hsub : y - Nat.land y m = c := by
    have hsum : (y &&& m) + c = y := by
      rw [add_eq_or_of_and_eq_zero_aux N (y &&& m) c (by simpa [land_eq_and] using hym_lt) hc_lt hdisj_y, hor_y]
    rw [land_eq_and]; omega
  have hxm_lt : (x &&& m) < 2 ^ N := by have : x &&& m ≤ x := Nat.and_le_left; omega
  have hdisj_xy : (x &&& m) &&& c = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [c, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hk : k < N
    · simp only [hk, decide_true]
      cases x.testBit k <;> cases y.testBit k <;> cases m.testBit k <;> rfl
    · have hyk : y.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hyk]
  have hblend : Nat.land x m + (y - Nat.land y m) = (x &&& m) ||| c := by
    rw [hsub, land_eq_and]
    exact add_eq_or_of_and_eq_zero_aux N (x &&& m) c hxm_lt hc_lt hdisj_xy
  refine ⟨fun k => ?_, ?_⟩
  · rw [hblend]
    simp only [c, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < N
    · simp only [hk, decide_true]
      cases m.testBit k <;> cases x.testBit k <;> cases y.testBit k <;> rfl
    · have hxk : x.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      have hyk : y.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))
      have hmk : m.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hxk, hyk, hmk]
  · rw [hblend]
    exact Nat.or_lt_two_pow hxm_lt hc_lt

theorem swar20_blend_spec (x y m : ℕ) (cond : ℕ → Bool)
    (hx : x < 2 ^ (20 * 708)) (hy : y < 2 ^ (20 * 708)) (hm : m < 2 ^ (20 * 708))
    (hgx : Nat.land x (guardMaskRec 20 708) = 0)
    (hgy : Nat.land y (guardMaskRec 20 708) = 0)
    (hm_lane : ∀ q < 708,
      (cond q = true → Nat.land (m >>> (20 * q)) MASK20 = (1 <<< 19) - 1) ∧
      (cond q = false → Nat.land (m >>> (20 * q)) MASK20 = 0)) :
    let r := Nat.land x m + (y - Nat.land y m)
    r < 2 ^ (20 * 708) ∧ Nat.land r (guardMaskRec 20 708) = 0 ∧
    ∀ q < 708, getPacked20 r q =
      if cond q = true then getPacked20 x q else getPacked20 y q := by
  rcases swar20_blend_testBit (20 * 708) x y m hx hy hm with ⟨hbit, hlt⟩
  refine ⟨hlt, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro k
    rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit, hbit]
    have hxb := congrArg (fun v => v.testBit k) hgx
    have hyb := congrArg (fun v => v.testBit k) hgy
    rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit] at hxb hyb
    cases m.testBit k <;> simp [hxb, hyb]
  · intro q hq
    apply Nat.eq_of_testBit_eq; intro k
    have hgx19 : (getPacked20 x q).testBit 19 = false := by
      have hxb := congrArg (fun v => v.testBit (20 * q + 19)) hgx
      rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit,
          guardMaskRec_testBit 20 (by omega) 708 (20 * q + 19)] at hxb
      simp only [show (20 * q + 19) / 20 = q by omega, show (20 * q + 19) % 20 = 19 by omega,
                 hq, decide_true, Bool.and_true] at hxb
      unfold getPacked20
      rw [mask20_eq, land_eq_and, Nat.testBit_and, one_shiftLeft_eq_pow,
          Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
      simp [hxb]
    have hgy19 : (getPacked20 y q).testBit 19 = false := by
      have hyb := congrArg (fun v => v.testBit (20 * q + 19)) hgy
      rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit,
          guardMaskRec_testBit 20 (by omega) 708 (20 * q + 19)] at hyb
      simp only [show (20 * q + 19) / 20 = q by omega, show (20 * q + 19) % 20 = 19 by omega,
                 hq, decide_true, Bool.and_true] at hyb
      unfold getPacked20
      rw [mask20_eq, land_eq_and, Nat.testBit_and, one_shiftLeft_eq_pow,
          Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
      simp [hyb]
    by_cases hk20 : k < 20
    · by_cases hk19 : k < 19
      · unfold getPacked20
        rw [mask20_eq, land_eq_and, Nat.testBit_and, one_shiftLeft_eq_pow,
            Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, hbit]
        simp only [hk20, decide_true, Bool.and_true]
        cases hc : cond q
        · have hm0 := (hm_lane q hq).2 hc
          have hmk : m.testBit (20 * q + k) = false := by
            have hb := congrArg (fun v => v.testBit k) hm0
            rw [mask20_eq, land_eq_and, Nat.testBit_and, one_shiftLeft_eq_pow,
                Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, Nat.zero_testBit] at hb
            simpa [hk20] using hb
          simp only [Bool.false_eq_true, ↓reduceIte, hmk]
          rw [land_eq_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
          simp [hk20]
        · have hm1 := (hm_lane q hq).1 hc
          have hmk : m.testBit (20 * q + k) = true := by
            have hb := congrArg (fun v => v.testBit k) hm1
            rw [mask20_eq, land_eq_and, Nat.testBit_and, one_shiftLeft_eq_pow, one_shiftLeft_eq_pow,
                Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at hb
            simpa [hk20, hk19] using hb
          simp only [↓reduceIte, hmk]
          rw [land_eq_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
          simp [hk20]
      · have hk_eq : k = 19 := by omega
        subst hk_eq
        have hgr19 : (getPacked20 (Nat.land x m + (y - Nat.land y m)) q).testBit 19 = false := by
          unfold getPacked20
          rw [mask20_eq, land_eq_and, Nat.testBit_and, one_shiftLeft_eq_pow,
              Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, hbit]
          have hxb := congrArg (fun v => v.testBit (20 * q + 19)) hgx
          have hyb := congrArg (fun v => v.testBit (20 * q + 19)) hgy
          rw [land_eq_and, Nat.testBit_and, Nat.zero_testBit,
              guardMaskRec_testBit 20 (by omega) 708 (20 * q + 19)] at hxb hyb
          simp only [show (20 * q + 19) / 20 = q by omega, show (20 * q + 19) % 20 = 19 by omega,
                     hq, decide_true, Bool.and_true] at hxb hyb
          cases m.testBit (20 * q + 19) <;> simp [hxb, hyb]
        rw [hgr19]
        split <;> simp [hgx19, hgy19]
    · have hge20 : 20 ≤ k := by omega
      have h1 : (getPacked20 (Nat.land x m + (y - Nat.land y m)) q).testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (getPacked20_lt _ _) (Nat.pow_le_pow_right (by omega) hge20))
      have h2 : (getPacked20 x q).testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (getPacked20_lt _ _) (Nat.pow_le_pow_right (by omega) hge20))
      have h3 : (getPacked20 y q).testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (getPacked20_lt _ _) (Nat.pow_le_pow_right (by omega) hge20))
      rw [h1]; split <;> simp [h2, h3]

theorem swarMax20S_spec (x y : ℕ)
    (hx : x < 2 ^ (20 * 708)) (hy : y < 2 ^ (20 * 708))
    (hgx : Nat.land x G20_708 = 0) (hgy : Nat.land y G20_708 = 0) :
    let r := swarMax20S G20_708 x y
    r < 2 ^ (20 * 708) ∧ Nat.land r G20_708 = 0 ∧
    ∀ q < 708, getPacked20 r q = maxN (getPacked20 x q) (getPacked20 y q) := by
  unfold swarMax20S
  rw [withNat_eq, withNat_eq]
  rw [G20_708_eq] at hgx hgy ⊢
  rcases swar20_mask_lane 708 x y hx hy hgx hgy with ⟨hm_lane, hm_lt, _⟩
  have hml : ∀ q < 708,
      (decide (getPacked20 y q ≤ getPacked20 x q) = true →
        Nat.land ((Nat.land ((guardMaskRec 20 708 + x) - y) (guardMaskRec 20 708) -
          (Nat.land ((guardMaskRec 20 708 + x) - y) (guardMaskRec 20 708) >>> 19)) >>> (20 * q)) MASK20 = (1 <<< 19) - 1) ∧
      (decide (getPacked20 y q ≤ getPacked20 x q) = false →
        Nat.land ((Nat.land ((guardMaskRec 20 708 + x) - y) (guardMaskRec 20 708) -
          (Nat.land ((guardMaskRec 20 708 + x) - y) (guardMaskRec 20 708) >>> 19)) >>> (20 * q)) MASK20 = 0) :=
    fun q hq => ⟨fun ht => (hm_lane q hq).1 (of_decide_eq_true ht),
      fun hf => (hm_lane q hq).2 (by have := of_decide_eq_false hf; omega)⟩
  rcases swar20_blend_spec x y _ (fun q => decide (getPacked20 y q ≤ getPacked20 x q))
      hx hy hm_lt hgx hgy hml with ⟨hr_lt, hr_g, hr_q⟩
  refine ⟨hr_lt, hr_g, fun q hq => ?_⟩
  rw [hr_q q hq]
  by_cases hle : getPacked20 y q ≤ getPacked20 x q
  · simp [hle, maxN_eq_left hle]
  · simp [hle, maxN_eq_right (by omega : getPacked20 x q ≤ getPacked20 y q)]

theorem swarMin20S_spec (x y : ℕ)
    (hx : x < 2 ^ (20 * 708)) (hy : y < 2 ^ (20 * 708))
    (hgx : Nat.land x G20_708 = 0) (hgy : Nat.land y G20_708 = 0) :
    let r := swarMin20S G20_708 x y
    r < 2 ^ (20 * 708) ∧ Nat.land r G20_708 = 0 ∧
    ∀ q < 708, getPacked20 r q = minN (getPacked20 x q) (getPacked20 y q) := by
  unfold swarMin20S
  rw [withNat_eq, withNat_eq]
  rw [G20_708_eq] at hgx hgy ⊢
  rcases swar20_mask_lane 708 x y hx hy hgx hgy with ⟨hm_lane, hm_lt, _⟩
  have hml : ∀ q < 708,
      (decide (getPacked20 y q ≤ getPacked20 x q) = true →
        Nat.land ((Nat.land ((guardMaskRec 20 708 + x) - y) (guardMaskRec 20 708) -
          (Nat.land ((guardMaskRec 20 708 + x) - y) (guardMaskRec 20 708) >>> 19)) >>> (20 * q)) MASK20 = (1 <<< 19) - 1) ∧
      (decide (getPacked20 y q ≤ getPacked20 x q) = false →
        Nat.land ((Nat.land ((guardMaskRec 20 708 + x) - y) (guardMaskRec 20 708) -
          (Nat.land ((guardMaskRec 20 708 + x) - y) (guardMaskRec 20 708) >>> 19)) >>> (20 * q)) MASK20 = 0) :=
    fun q hq => ⟨fun ht => (hm_lane q hq).1 (of_decide_eq_true ht),
      fun hf => (hm_lane q hq).2 (by have := of_decide_eq_false hf; omega)⟩
  rcases swar20_blend_spec y x _ (fun q => decide (getPacked20 y q ≤ getPacked20 x q))
      hy hx hm_lt hgy hgx hml with ⟨hr_lt, hr_g, hr_q⟩
  refine ⟨hr_lt, hr_g, fun q hq => ?_⟩
  rw [hr_q q hq]
  by_cases hle : getPacked20 y q ≤ getPacked20 x q
  · simp [hle, minN_eq_right hle]
  · simp [hle, minN_eq_left (by omega : getPacked20 x q ≤ getPacked20 y q)]


end StrictEquivProofs

/-! #### Layered `checkCell_goK_spec` Destructors (Zero `generalize`, O(1) Kernel Depth) -/

private theorem checkCell_go1_spec (c : CellCert)
    (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (hok : checkCell_go1 c brMRowT FRowT RRowT h34LoColT h34HiColT = true) :
    checkBasic c brMRowT FRowT RRowT = true ∧
    checkCell_go2a c brMRowT FRowT RRowT h34LoColT h34HiColT
      (mkALoP c.tL_num c.tR_num brMRowT) (mkAHiP c.tL_num c.tR_num brMRowT) = true := by
  unfold checkCell_go1 at hok
  cases h : checkBasic c brMRowT FRowT RRowT <;> rw [h] at hok
  · contradiction
  · exact ⟨rfl, hok⟩

private theorem checkCell_go2a_spec (c : CellCert)
    (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP : ℕ)
    (hok : checkCell_go2a c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP = true) :
    checkABounds aLoP aHiP = true ∧
    checkCell_go2b c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP
      (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoP)))
      (btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiP))) = true := by
  unfold checkCell_go2a at hok
  cases h : checkABounds aLoP aHiP <;> rw [h] at hok
  · contradiction
  · exact ⟨rfl, hok⟩

private theorem checkCell_go3_spec (c : CellCert)
    (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP : ℕ) (pLoT pHiT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qLoT qHiT : BTree (ℕ × ℕ × ℕ)) (pInfoP : ℕ)
    (hok : checkCell_go3 c brMRowT FRowT RRowT h34LoColT h34HiColT
      aLoP aHiP pLoT pHiT qLoT qHiT pInfoP = true) :
    checkPInfoSpan pInfoP = true ∧
    checkCell_go4 c brMRowT FRowT RRowT h34LoColT h34HiColT
      aLoP aHiP pLoT pHiT qLoT qHiT pInfoP
      (mkS3P c.tL_num c.tR_num pLoT pHiT qLoT qHiT) = true := by
  unfold checkCell_go3 at hok
  cases h : checkPInfoSpan pInfoP <;> rw [h] at hok
  · contradiction
  · exact ⟨rfl, hok⟩

private theorem checkCell_go4_spec (c : CellCert)
    (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP : ℕ) (pLoT pHiT : BTree (ℕ × ℕ × ℕ × ℕ))
    (qLoT qHiT : BTree (ℕ × ℕ × ℕ)) (pInfoP s3P : ℕ)
    (hok : checkCell_go4 c brMRowT FRowT RRowT h34LoColT h34HiColT
      aLoP aHiP pLoT pHiT qLoT qHiT pInfoP s3P = true) :
    checkS3Pos c.tL_num c.tR_num pInfoP s3P = true ∧
    checkFinLo c.tL_num c.tR_num c.eta_num brMRowT aLoP pLoT pInfoP = true ∧
    checkH34Swar c.tL_num c.tR_num pLoT pHiT qLoT qHiT h34LoColT h34HiColT = true ∧
    checkCell_go5 c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP s3P
      (mkBtP c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP s3P) = true := by
  unfold checkCell_go4 at hok
  cases h1 : checkS3Pos c.tL_num c.tR_num pInfoP s3P <;> rw [h1] at hok
  · contradiction
  · cases h2 : checkFinLo c.tL_num c.tR_num c.eta_num brMRowT aLoP pLoT pInfoP <;> rw [h2] at hok
    · contradiction
    · cases h3 : checkH34Swar c.tL_num c.tR_num pLoT pHiT qLoT qHiT h34LoColT h34HiColT <;>
          rw [h3] at hok
      · contradiction
      · exact ⟨rfl, rfl, rfl, hok⟩

private theorem checkCell_go5_spec (c : CellCert)
    (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP s3P btP : ℕ)
    (hok : checkCell_go5 c brMRowT FRowT RRowT h34LoColT h34HiColT
      aLoP aHiP pInfoP s3P btP = true) :
    checkBtBounds btP = true ∧
    checkCell_go6 c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP
      (mkResP c.tL_num c.tR_num brMRowT pInfoP s3P) = true := by
  unfold checkCell_go5 at hok
  cases h : checkBtBounds btP <;> rw [h] at hok
  · contradiction
  · exact ⟨rfl, hok⟩

private theorem checkCell_go6_spec (c : CellCert)
    (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP resP : ℕ)
    (hok : checkCell_go6 c brMRowT FRowT RRowT h34LoColT h34HiColT
      aLoP aHiP pInfoP btP resP = true) :
    checkResBounds resP = true ∧
    checkCell_go7 c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP resP
      (mkUrC2P c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP btP resP)
      mkErrQP = true := by
  unfold checkCell_go6 at hok
  cases h : checkResBounds resP <;> rw [h] at hok
  · contradiction
  · exact ⟨rfl, hok⟩

private theorem checkCell_go7_spec (c : CellCert)
    (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP resP urC2P errQP : ℕ)
    (hok : checkCell_go7 c brMRowT FRowT RRowT h34LoColT h34HiColT
      aLoP aHiP pInfoP btP resP urC2P errQP = true) :
    checkC2Bounds urC2P = true ∧
    checkCell_go8a c brMRowT FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP urC2P
      (mkUraP btP resP urC2P) errQP
      (mkEaFP c.tL_num c.tR_num brMRowT aHiP pInfoP btP errQP) = true := by
  unfold checkCell_go7 at hok
  cases h : checkC2Bounds urC2P <;> rw [h] at hok
  · contradiction
  · exact ⟨rfl, hok⟩

private theorem checkCell_go8a_spec (c : CellCert)
    (brMRowT FRowT RRowT h34LoColT h34HiColT : BTree ℕ)
    (aLoP aHiP pInfoP btP urC2P uraP errQP eaFP : ℕ)
    (hok : checkCell_go8a c brMRowT FRowT RRowT h34LoColT h34HiColT
      aLoP aHiP pInfoP btP urC2P uraP errQP eaFP = true) :
    checkEaFBounds eaFP = true ∧
    checkCell_go8b c FRowT RRowT h34LoColT h34HiColT aLoP aHiP pInfoP btP urC2P uraP
      (mkEaP eaFP)
      (mkEvP c.tL_num c.tR_num brMRowT aLoP pInfoP btP errQP)
      (mkALoSP aLoP)
      (mkAHiSP aHiP) = true := by
  unfold checkCell_go8a at hok
  cases h : checkEaFBounds eaFP <;> rw [h] at hok
  · contradiction
  · exact ⟨rfl, hok⟩

private theorem checkCell_go10_spec (c : CellCert) (RRowT : BTree ℕ)
    (aHiP bTotP numRP rowBoundsP : ℕ)
    (hok : checkCell_go10 c RRowT aHiP bTotP numRP rowBoundsP = true) :
    checkSuperKzZLe c RRowT numRP bTotP rowBoundsP = true ∧
    checkExpCap c.tL_num c.al_nat aHiP = true := by
  unfold checkCell_go10 at hok
  cases h : checkSuperKzZLe c RRowT numRP bTotP rowBoundsP <;> rw [h] at hok
  · contradiction
  · exact ⟨rfl, hok⟩

theorem checkCell_to_and (c : CellCert) (hok : checkCell c = true) :
    let brMRowT := mkBrMRowT c
    let FRowT := mkFRowT c
    let RRowT := mkRRowT c
    let h34LoColT := mkH34LoColT c
    let h34HiColT := mkH34HiColT c
    let aLoP := mkALoP c.tL_num c.tR_num brMRowT
    let aHiP := mkAHiP c.tL_num c.tR_num brMRowT
    let pLoT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoP))
    let qLoT := btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoP) pLoT)
    let pHiT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiP))
    let qHiT := btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiP) pHiT)
    let pInfoP := mkPInfoP c.tL_num c.tR_num
    let s3P := mkS3P c.tL_num c.tR_num pLoT pHiT qLoT qHiT
    let btP := mkBtP c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP s3P
    let resP := mkResP c.tL_num c.tR_num brMRowT pInfoP s3P
    let urC2P := mkUrC2P c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP btP resP
    let uraP := mkUraP btP resP urC2P
    let errQP := mkErrQP
    let eaFP := mkEaFP c.tL_num c.tR_num brMRowT aHiP pInfoP btP errQP
    let eaP := mkEaP eaFP
    let evP := mkEvP c.tL_num c.tR_num brMRowT aLoP pInfoP btP errQP
    let bTotP := mkBTotP RRowT urC2P uraP eaP evP
    let aLoSP := mkALoSP aLoP
    let aHiSP := mkAHiSP aHiP
    let aHiZP := mkAHiZP aHiSP c.z_packed
    let numRP := mkNumRP FRowT RRowT aLoSP aHiSP aHiZP
    let rowBoundsP := mkRowBoundsP c.tL_num c.tR_num c.z_packed
      FRowT h34LoColT h34HiColT aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP
    checkBasic c brMRowT FRowT RRowT = true ∧
    checkABounds aLoP aHiP = true ∧
    checkPInfoSpan pInfoP = true ∧
    checkS3Pos c.tL_num c.tR_num pInfoP s3P = true ∧
    checkFinLo c.tL_num c.tR_num c.eta_num brMRowT aLoP pLoT pInfoP = true ∧
    checkH34Swar c.tL_num c.tR_num pLoT pHiT qLoT qHiT h34LoColT h34HiColT = true ∧
    checkBtBounds btP = true ∧
    checkResBounds resP = true ∧
    checkC2Bounds urC2P = true ∧
    checkEaFBounds eaFP = true ∧
    checkSuperKzZLe c RRowT numRP bTotP rowBoundsP = true ∧
    checkExpCap c.tL_num c.al_nat aHiP = true := by
  unfold checkCell at hok
  rcases checkCell_go1_spec c _ _ _ _ _ hok with ⟨hBasic, hok⟩
  rcases checkCell_go2a_spec c _ _ _ _ _ _ _ hok with ⟨hABounds, hok⟩
  unfold checkCell_go2b at hok
  rcases checkCell_go3_spec c _ _ _ _ _ _ _ _ _ _ _ _ hok with ⟨hPInfo, hok⟩
  rcases checkCell_go4_spec c _ _ _ _ _ _ _ _ _ _ _ _ _ hok with ⟨hS3, hFin, hH34, hok⟩
  rcases checkCell_go5_spec c _ _ _ _ _ _ _ _ _ _ hok with ⟨hBt, hok⟩
  rcases checkCell_go6_spec c _ _ _ _ _ _ _ _ _ _ hok with ⟨hRes, hok⟩
  rcases checkCell_go7_spec c _ _ _ _ _ _ _ _ _ _ _ _ hok with ⟨hC2, hok⟩
  rcases checkCell_go8a_spec c _ _ _ _ _ _ _ _ _ _ _ _ _ hok with ⟨hEaF, hok⟩
  unfold checkCell_go8b checkCell_go9 at hok
  rcases checkCell_go10_spec c _ _ _ _ _ hok with ⟨hSuper, hExp⟩
  exact ⟨hBasic, hABounds, hPInfo, hS3, hFin, hH34, hBt, hRes, hC2, hEaF, hSuper, hExp⟩

end Erdos390Stage4ShellsCertDec
