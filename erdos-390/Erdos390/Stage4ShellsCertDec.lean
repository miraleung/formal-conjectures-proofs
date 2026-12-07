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
public import Erdos390.Stage4ShellsCertAlgo

/-!
# Stage 4.2 Decidable Micro-Shell Certificate Verifier (`Erdos390Stage4ShellsCertDec`)

Defines the compact integer certificate record `CellCert` and the purely computable,
pure-`ℕ` + strict divide-and-conquer packed + 80-bit SWAR + Kronecker-accelerated
kernel-decidable verifier `checkCell : CellCert → Bool` and cover checker
`checkCover : List CellCert → Bool`.

Certificate shard modules (`Erdos390Stage4ShellsCert1..15`) import only this module and discharge
`checkCell c = true` via `by decide +kernel`, allowing parallel compilation independently of the
continuous soundness proof in `Erdos390Stage4ShellsCertCheck`.
-/

@[expose] public section

namespace Erdos390Stage4ShellsCertDec

open Erdos390Stage4ShellsCertGeom
open Erdos390Stage4ShellsCertAlgo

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
def packUraVal (btP resP urC2P i : ℕ) : ℕ :=
  let (lp, ln, hp, hn) := foldRange 6 (0, 0, 0, 0) fun (lp, ln, hp, hn) sk =>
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
  let (ul, okL) := signedDivFloorSh lp ln 2400000000
  let (uh, okH) := signedDivCeilSh hp hn 2400000000
  let cap := 2 * OFF_UR
  let okF := okL && okH && Nat.ble ul cap && Nat.ble uh cap
  minN ul cap + (minN uh cap <<< 42) + ((match okF with | true => 1 | false => 0) <<< 84)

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

/-- Complete kernel-decidable verifier for a single Stage 4.2 micro-shell cell certificate. -/
def checkCell (c : CellCert) : Bool :=
  let brMRowT := mkBrMRowT c
  let FRowT := mkFRowT c
  let RRowT := mkRRowT c
  let h34LoColT := mkH34LoColT c
  let h34HiColT := mkH34HiColT c
  match checkBasic c brMRowT FRowT RRowT with
  | false => false
  | true =>
    let aLoP := mkALoP c.tL_num c.tR_num brMRowT
    let aHiP := mkAHiP c.tL_num c.tR_num brMRowT
    match checkABounds aLoP aHiP with
    | false => false
    | true =>
      let pLoT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aLoP))
      let qLoT := btreeOfListFast (0, 0, 0) 10 (buildQLoList (getPacked20 aLoP) pLoT)
      let pHiT := btreeOfListFast (0, 0, 0, 0) 10 (buildPList (getPacked20 aHiP))
      let qHiT := btreeOfListFast (0, 0, 0) 10 (buildQHiList (getPacked20 aHiP) pHiT)
      let pInfoP := mkPInfoP c.tL_num c.tR_num
      match checkPInfoSpan pInfoP with
      | false => false
      | true =>
        let s3P := mkS3P c.tL_num c.tR_num pLoT pHiT qLoT qHiT
        match checkS3Pos c.tL_num c.tR_num pInfoP s3P with
        | false => false
        | true =>
          match checkFinLo c.tL_num c.tR_num c.eta_num brMRowT aLoP pLoT pInfoP with
          | false => false
          | true =>
            match checkH34Swar c.tL_num c.tR_num pLoT pHiT qLoT qHiT h34LoColT h34HiColT with
            | false => false
            | true =>
              let btP := mkBtP c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP s3P
              match checkBtBounds btP with
              | false => false
              | true =>
                let resP := mkResP c.tL_num c.tR_num brMRowT pInfoP s3P
                match checkResBounds resP with
                | false => false
                | true =>
                  let urC2P := mkUrC2P c.tL_num c.tR_num brMRowT aLoP aHiP pInfoP btP resP
                  match checkC2Bounds urC2P with
                  | false => false
                  | true =>
                    let uraP := mkUraP btP resP urC2P
                    let errQP := mkErrQP
                    let eaFP := mkEaFP c.tL_num c.tR_num brMRowT aHiP pInfoP btP errQP
                    match checkEaFBounds eaFP with
                    | false => false
                    | true =>
                      let eaP := mkEaP eaFP
                      let evP := mkEvP c.tL_num c.tR_num brMRowT aLoP pInfoP btP errQP
                      let bTotP := mkBTotP RRowT urC2P uraP eaP evP
                      let aLoSP := mkALoSP aLoP
                      let aHiSP := mkAHiSP aHiP
                      let aHiZP := mkAHiZP aHiSP c.z_packed
                      let numRP := mkNumRP FRowT RRowT aLoSP aHiSP aHiZP
                      let rowBoundsP := mkRowBoundsP c.tL_num c.tR_num c.z_packed
                        FRowT h34LoColT h34HiColT aLoP aHiP aLoSP aHiSP aHiZP pInfoP btP
                      match checkSuperKzZLe c RRowT numRP bTotP rowBoundsP with
                      | false => false
                      | true => checkExpCap c.tL_num c.al_nat aHiP

/-- Check that `certs` contiguously covers `[cur, 6408]` with no gaps. -/
def checkCoverAux : ℕ → List CellCert → Bool
  | cur, [] => Nat.ble 6408 cur
  | cur, c :: cs => Nat.ble c.tL_num cur && checkCoverAux (maxN cur c.tR_num) cs

/-- Check that `certs` covers `[4800, 6408]` (`τ ∈ [0.75, 1.00125]`). -/
def checkCover (certs : List CellCert) : Bool :=
  checkCoverAux 4800 certs

end Erdos390Stage4ShellsCertDec
