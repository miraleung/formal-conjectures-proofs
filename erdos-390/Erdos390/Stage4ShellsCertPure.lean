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

/-!
# Stage 4.2 Pure-`Init` Certificate Primitives (`Erdos390Stage4ShellsCertPure`)

Zero-`Mathlib` pure `Init` definitions shared between the kernel-decidable certificate
verifier (`Erdos390.Stage4ShellsCertDec`, `Erdos390.Stage4ShellsCert1..15`) and the
real-valued soundness proofs (`Erdos390.Stage4ShellsCertAlgo`):

1. Ceiling `Nat` division (`divCeilN`) and balanced binary trees (`BTree`).
2. Pre-masked Kronecker polynomial shift (`mulShiftMask1000`), avoiding oversized
   transient big-`Nat` allocations above `1000 * W_POLY` bits during kernel `decide` reduction.
3. Single-pass big-`Nat` Kronecker builders (`buildPList`, `buildQLoList`, `buildQHiList`),
   common B-spline integer denominators, matrix bit-width constants, and `pow1024Ceil`.
-/

@[expose] public section

namespace Erdos390Stage4ShellsCertPure

local notation "ℕ" => Nat

/-- Exact ceiling division `⌈a / d⌉` for `a d : ℕ` (`d > 0`). -/
def divCeilN (a d : ℕ) : ℕ := (a + d - 1) / d

/-- Complete balanced binary tree for `O(log N)` lookups in Lean kernel `decide`. -/
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)

/-- `O(d)` lookup in a depth-`d` `BTree`. -/
def BTree.get {α : Type} : ℕ → BTree α → ℕ → α
  | 0, .leaf v, _ => v
  | d + 1, .node l r, i =>
    let half := 1 <<< d
    if i < half then BTree.get d l i else BTree.get d r (i - half)
  | _, .leaf v, _ => v
  | 0, .node l _, _ => BTree.get 0 l 0

/-- Build a depth-`d` `BTree` directly from a function `f : ℕ → α`. -/
def BTree.ofFn {α : Type} (f : ℕ → α) : ℕ → ℕ → BTree α
  | 0, base => .leaf (f base)
  | d + 1, base => .node (BTree.ofFn f d base) (BTree.ofFn f d (base + (1 <<< d)))

/-- Build a depth-`d` `BTree` from a `List α` in a single `O(2^d)` pass. -/
def BTree.ofListAux {α : Type} (defv : α) : ℕ → List α → BTree α × List α
  | 0, [] => (.leaf defv, [])
  | 0, x :: xs => (.leaf x, xs)
  | d + 1, xs =>
    let (l, xs1) := BTree.ofListAux defv d xs
    let (r, xs2) := BTree.ofListAux defv d xs1
    (.node l r, xs2)

/-- Top-level `O(2^d)` list-to-`BTree` converter. -/
def BTree.ofList {α : Type} (defv : α) (d : ℕ) (xs : List α) : BTree α :=
  (BTree.ofListAux defv d xs).1

/-- Divide-and-conquer unpacking of a `W`-bit-packed big-`Nat` polynomial into a depth-`d` `BTree`. -/
def unpackPoly (W : ℕ) : ℕ → ℕ → BTree ℕ
  | 0, p => .leaf p
  | d + 1, p =>
    let sh := W * (1 <<< d)
    .node (unpackPoly W d (p % (1 <<< sh))) (unpackPoly W d (p >>> sh))

/-- Bit width per polynomial coefficient (`2^116 > 5 * (708 * 350000)^4`). -/
def W_POLY : ℕ := 116

/-- Base `2^116` for Kronecker polynomial packing. -/
def B_POLY : ℕ := 1 <<< W_POLY

/-- Truncation modulus `2^(1000 * 116)` keeping coefficients `t < 1000`. -/
def M1000_POLY : ℕ := 1 <<< (1000 * W_POLY)

/-- Bitmask `2^(1000 * 116) - 1` for fast `Nat.land` truncation to coefficients `t < 1000`. -/
def MASK1000_POLY : ℕ := M1000_POLY - 1

/-- Extract coefficient `t` from a `W_POLY`-bit-packed big-`Nat` polynomial. -/
def getCoeff (p t : ℕ) : ℕ := (p >>> (W_POLY * t)) % B_POLY

/-- Multiply `p * c`, mask to `1000 - u` coefficients, and shift left by
`W_POLY * u`, avoiding any intermediate big-`Nat` wider than `1000 * W_POLY` bits. -/
def mulShiftMask1000 (p c u : ℕ) : ℕ :=
  Nat.land ((p * c) <<< (W_POLY * u)) MASK1000_POLY

/-- Fast single-pass big-`Nat` Kronecker builder for `(P_1(u), P_2(u), P_3(u), P_4(u))` (`u = 0..708`). -/
def buildPListAux (a : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ)
  | 0, _, p1, p2, p3, p4, acc => ((p1, p2, p3, p4) :: acc).reverse
  | n + 1, u, p1, p2, p3, p4, acc =>
    let au := a u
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
    buildPListAux a n (u + 1) np1 np2 np3 np4 ((p1, p2, p3, p4) :: acc)

/-- Top-level Kronecker `P` table builder (`length = 709`). -/
def buildPList (a : ℕ → ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  buildPListAux a 708 0 0 0 0 0 []

/-- Fast reverse-pass big-`Nat` Kronecker builder for `Q_lo` (`u0 = 0..708`). -/
def buildQLoAux (a : ℕ → ℕ) (pTree : BTree (ℕ × ℕ × ℕ × ℕ)) :
    ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | 0, q2, q3, q4, acc => (q2, q3, q4) :: acc
  | bi + 1, q2, q3, q4, acc =>
    let (nq2, nq3, nq4) :=
      if 228 ≤ bi then
        let abi := a bi
        let (p1, p2, p3, _) := BTree.get 10 pTree bi
        (Nat.land (q2 + mulShiftMask1000 p1 abi bi) MASK1000_POLY,
         Nat.land (q3 + mulShiftMask1000 p2 abi bi) MASK1000_POLY,
         Nat.land (q4 + mulShiftMask1000 p3 abi bi) MASK1000_POLY)
      else (q2, q3, q4)
    buildQLoAux a pTree bi nq2 nq3 nq4 ((q2, q3, q4) :: acc)

/-- Top-level Kronecker `Q_lo` table builder (`length = 709`). -/
def buildQLoList (a : ℕ → ℕ) (pTree : BTree (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  buildQLoAux a pTree 708 0 0 0 []

/-- Fast reverse-pass big-`Nat` Kronecker builder for `Q_hi` (`u0 = 0..708`). -/
def buildQHiAux (a : ℕ → ℕ) (pTree : BTree (ℕ × ℕ × ℕ × ℕ)) :
    ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | 0, q2, q3, q4, acc => (q2, q3, q4) :: acc
  | bi + 1, q2, q3, q4, acc =>
    let (nq2, nq3, nq4) :=
      if 228 ≤ bi then
        let abi := a bi
        let (p1, p2, p3, _) := BTree.get 10 pTree (bi + 1)
        (Nat.land (q2 + mulShiftMask1000 p1 abi bi) MASK1000_POLY,
         Nat.land (q3 + mulShiftMask1000 p2 abi bi) MASK1000_POLY,
         Nat.land (q4 + mulShiftMask1000 p3 abi bi) MASK1000_POLY)
      else (q2, q3, q4)
    buildQHiAux a pTree bi nq2 nq3 nq4 ((q2, q3, q4) :: acc)

/-- Top-level Kronecker `Q_hi` table builder (`length = 709`). -/
def buildQHiList (a : ℕ → ℕ) (pTree : BTree (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  buildQHiAux a pTree 708 0 0 0 []

/-- Common integer denominator for `evalS3Int`: `24 * 4096 * 24 * 1200^3 * 10^16`. -/
def D_S3 : ℕ := 40768634880000000000000000000000
def C2_MUL_S3 : ℕ := 10616832000000000000
def C3_MUL_S3 : ℕ := 2304000000

/-- Common integer denominator for `evalH34Int`: `8 * 256 * 24 * 1200^2 * 10^12`. -/
def D_H34 : ℕ := 70778880000000000000000
def C2_MUL_H34 : ℕ := 6144000000

/-- Bit width per entry in `118 × 118` Kronecker matmul (`118 * 4.2e11 * 1e5 < 5e18 < 2^64`). -/
def W_MAT : ℕ := 64
def B_MAT : ℕ := 1 <<< W_MAT

/-- Compute `⌈(num / den)^1024 * 10^9⌉` via 10 ceiling squarings at scale `10^9`. -/
def pow1024Ceil (num den : ℕ) : ℕ :=
  let step := fun v => divCeilN (v * v) 1000000000
  let v0 := divCeilN (num * 1000000000) den
  let v1 := step v0
  let v2 := step v1
  let v3 := step v2
  let v4 := step v3
  let v5 := step v4
  let v6 := step v5
  let v7 := step v6
  let v8 := step v7
  let v9 := step v8
  step v9

end Erdos390Stage4ShellsCertPure
