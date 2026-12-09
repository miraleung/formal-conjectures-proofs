/-
Copyright 2025 The Formal Conjectures Authors.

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

public import Erdos1062.Ws43.Erdos1062ClosureCheck

/-!
# Erdős Problem 1062 — Fast Closure Refutation Row Definition
-/


@[expose] public section

namespace Erdos1062Closure

def fastRowOk (ix : Nat) : Bool :=
  let xl := listGetD xBps ix (0, 1)
  let xr := listGetD xBps (ix + 1) (0, 1)
  let info4 := listGetD xInfos ix []
  (List.range 69).all fun iy =>
    if certPairs0.contains (ix, iy) then true
    else
      let yl := listGetD yBps iy (0, 1)
      let yr := listGetD yBps (iy + 1) (0, 1)
      let info3 := listGetD yInfos iy []
      fastRefute21c false xl xr yl yr info4 info3 &&
      (noEpsDep ix iy || fastRefute21c true xl xr yl yr info4 info3)

def fastCellsOptOk : Bool :=
  (List.range 48).all fastRowOk

-- Bucketed lookup table for `certPairs0` indexed by `ix ∈ [0, 48)`
def certYByX : List (List Nat) := [
  [0, 1, 2, 3, 4, 30, 31, 32, 33, 34, 35, 36, 37, 67, 68],
  [0, 1, 2, 3, 4, 62, 63, 64, 65, 66, 67, 68],
  [0, 1, 2, 3, 4, 62, 63, 64, 65, 66, 67, 68],
  [0, 1, 2, 3, 4, 62, 63, 64, 65, 66, 67, 68],
  [0, 1, 2, 3, 4, 30, 31, 32, 33, 34, 35, 36, 37, 62, 63, 64, 65, 66, 67, 68],
  [0, 1, 2, 3, 4, 30, 31, 32, 33, 34, 35, 36, 37, 62, 63, 64, 65, 66, 67, 68],
  [0, 1, 2, 3, 4, 30, 31, 32, 33, 34, 35, 36, 37, 62, 63, 64, 65, 66, 67, 68],
  [0, 1, 2, 3, 4, 30, 31, 32, 33, 34, 35, 36, 37, 62, 63, 64, 65, 66, 67, 68],
  [20, 21, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37],
  [20, 21, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37],
  [20, 21, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37],
  [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37],
  [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37],
  [4, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 34, 35, 36],
  [4, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 34, 35, 36],
  [4, 5, 6, 7],
  [4, 5, 6, 7],
  [4, 5, 6, 7],
  [4, 5, 6, 7],
  [4, 5, 6, 7],
  [13, 14, 15, 16, 17, 18, 19],
  [13, 14, 15, 16, 17, 18, 19],
  [13, 14, 15, 16, 17, 18, 19],
  [13, 14, 15, 16, 17, 18, 19],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [38, 39, 40, 41],
  [38, 39, 40, 41],
  [38, 39, 40, 41],
  [38, 39, 40, 41, 58, 59, 60, 61],
  [38, 39, 40, 41, 58, 59, 60, 61],
  [38, 39, 40, 41, 58, 59, 60, 61],
  [38, 39, 40, 41],
  [38, 39, 40, 41],
  [0, 1, 2, 3, 4, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 67, 68],
  [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53],
  [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53],
  [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53],
  [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 52, 53],
  [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 52, 53],
  [0, 1, 2, 3, 4, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 52, 53, 67, 68],
  [0, 1, 2, 3, 4, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 52, 53, 67, 68],
  [0, 1, 2, 3, 4, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 52, 53, 67, 68]
]

private theorem certYByX_flatten :
    (List.range 48).flatMap (fun ix => (listGetD certYByX ix []).map (fun iy => (ix, iy))) =
      certPairs0 := by
  decide +kernel

private theorem certYByX_contains_eq {ix iy : Nat} (hix : ix < 48) :
    (listGetD certYByX ix []).contains iy = certPairs0.contains (ix, iy) := by
  apply Bool.eq_iff_iff.mpr
  rw [← certYByX_flatten, List.contains_iff_mem, List.contains_iff_mem, List.mem_flatMap]
  constructor
  · intro h
    exact ⟨ix, List.mem_range.mpr hix, List.mem_map.mpr ⟨iy, h, rfl⟩⟩
  · rintro ⟨ix', _, hmem⟩
    rcases List.mem_map.mp hmem with ⟨iy', hiy', heq⟩
    injection heq with h1 h2
    subst h1; subst h2
    exact hiy'

-- Pure-NRat window bounds for `fastRefute21c` (avoids QRat/Int/Ineq construction in kernel)
def pow4NRat : Int → NRat
  | Int.ofNat n => (Nat.pow 4 n, 1)
  | Int.negSucc n => (1, Nat.pow 4 (Nat.add n 1))

def pow3NRat : Int → NRat
  | Int.ofNat n => (Nat.pow 3 n, 1)
  | Int.negSucc n => (1, Nat.pow 3 (Nat.add n 1))

structure FastWin where
  loMin : NRat
  loMax : NRat
  hiLo : NRat
  hiHi : NRat
  hiStrict : Bool

def toFastWin (pw : PreWin) : FastWin :=
  ⟨pw.loMin, pw.loMax, pw.hiLo, pw.hiHi, pw.hiStrict⟩

def fastWindowExprs (ij : Nat × Nat) (p epsRoot : Bool)
    (info4 : List Info4) (info3 : List Info3)
    (xln xrn yln yrn : NRat) : List FastWin :=
  let k := Nat.sub (nodeIdx ij) 2
  let i4 := listGetD info4 k ⟨0, false, 0, false⟩
  let i3 := listGetD info3 k ⟨0, false, 0, false⟩
  let epsNu := if Nat.beq ij.1 0 then epsRoot else true
  let d1 : Int := if i4.p4 && i3.d3 then 1 else 0
  let d2 : Int := if epsNu && i4.q4 && i3.q3 then 1 else 0
  let delta : Int := Int.sub d1 d2
  let effDelta : Int := if p then Int.sub delta 1 else delta
  let scale : NRat := if p then (2, 1) else (1, 1)
  let c4 := nMul scale (pow4NRat i4.a4)
  let c3 := nMul scale (pow3NRat i3.b3)
  let t4Lo := nMul c4 xln; let t4Hi := nMul c4 xrn
  let t3Lo := nMul c3 yln; let t3Hi := nMul c3 yrn
  let c4Up := nMul (4, 1) c4; let c3Up := nMul (3, 1) c3
  let t4UpLo := nMul c4Up xln; let t4UpHi := nMul c4Up xrn
  let t3UpLo := nMul c3Up yln; let t3UpHi := nMul c3Up yrn
  let c4Dn := nMul (1, 4) c4; let c3Dn := nMul (1, 3) c3
  let t4DnLo := nMul c4Dn xln; let t4DnHi := nMul c4Dn xrn
  let t3DnLo := nMul c3Dn yln; let t3DnHi := nMul c3Dn yrn
  if effDelta == 0 then
    let lMin := nMax t4Lo t3Lo
    let lMax := nMax t4Hi t3Hi
    (if nLe t4UpLo t3UpHi then [⟨lMin, lMax, t4UpLo, t4UpHi, true⟩] else []) ++
    (if nLt t3UpLo t4UpHi then [⟨lMin, lMax, t3UpLo, t3UpHi, true⟩] else [])
  else if effDelta == 1 then
    (if nLt t4UpLo t3UpHi then [⟨t4UpLo, t4UpHi, t3UpLo, t3UpHi, true⟩] else []) ++
    (if nLt t3UpLo t4UpHi then [⟨t3UpLo, t3UpHi, t4UpLo, t4UpHi, true⟩] else [])
  else if effDelta == -1 then
    (if nLt t4Lo t3Hi then [⟨t4Lo, t4Hi, t3Lo, t3Hi, true⟩] else []) ++
    (if nLt t3Lo t4Hi then [⟨t3Lo, t3Hi, t4Lo, t4Hi, true⟩] else [])
  else if effDelta == -2 then
    let lMin := nMax t4DnLo t3DnLo
    let lMax := nMax t4DnHi t3DnHi
    (if nLe t4Lo t3Hi then [⟨lMin, lMax, t4Lo, t4Hi, true⟩] else []) ++
    (if nLt t3Lo t4Hi then [⟨lMin, lMax, t3Lo, t3Hi, true⟩] else [])
  else []

def fastRefutePropFast (info4 : List Info4) (winMap : List (List FastWin)) :
    List (Nat × Nat) → List (Nat × Bool × Bool × NRat × NRat) → Bool
  | [], st =>
    let getWins (ij : Nat × Nat) (p : Bool) : List FastWin :=
      listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []
    let i4 := listGetD info4 0 ⟨0, false, 0, false⟩
    let pPref := i4.p4
    let idx5 := nodeIdx (1, 0)
    let idx7 := nodeIdx (0, 1)
    let getSt (idx : Nat) : Bool × Bool × NRat × NRat :=
      match st.find? (fun (k, _) => k == idx) with
      | some (_, b) => b
      | none => (true, true, (0, 1), (1, 1))
    let (f5, t5, _, z5h) := getSt idx5
    let (f7, t7, _, z7h) := getSt idx7
    [pPref, !pPref].any fun pr =>
      let ws := getWins (0, 0) pr
      let g5 : Nat := if pr then (if f5 then 6 else 4) else (if t5 then 6 else 4)
      let g7 : Nat := if pr then (if f7 then 6 else 4) else (if t7 then 6 else 4)
      !ws.isEmpty && ws.all fun pw =>
        let ub := nMax (nMax (3, 4) pw.loMax)
          (nMax (g5 * z5h.1, z5h.2) (g7 * z7h.1, z7h.2))
        nLe ub (1, 1) && (if pw.hiStrict then nLt ub pw.hiLo else nLe ub pw.hiLo)
  | ij :: rest, st =>
    let getWins (ij : Nat × Nat) (p : Bool) : List FastWin :=
      listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []
    let zIdx := nodeIdx ij
    let vn : NRat := (1, 5 ^ ij.1 * 7 ^ ij.2)
    let baseVn : NRat := (3, 4 * (5 ^ ij.1 * 7 ^ ij.2))
    if ij.1 + ij.2 == 5 then
      let evalP (p : Bool) : Bool × NRat × NRat :=
        (getWins ij p).foldl (fun (ok, zlo, zhi) pw =>
          let loMin := nMax baseVn pw.loMin
          let hiB := nMin vn pw.hiHi
          if (if pw.hiStrict then nLe hiB loMin else nLt hiB loMin) then (ok, zlo, zhi)
          else (true, nMin zlo loMin, nMax zhi hiB)) (false, vn, (0, 1))
      let (okF, loF, hiF) := evalP false
      let (okT, loT, hiT) := evalP true
      if !okF && !okT then true
      else
        let zlo := if okF && okT then nMin loF loT else if okF then loF else loT
        let zhi := if okF && okT then nMax hiF hiT else if okF then hiF else hiT
        fastRefutePropFast info4 winMap rest ((zIdx, (okF, okT, zlo, zhi)) :: st)
    else
      let i4 := listGetD info4 (zIdx - 2) ⟨0, false, 0, false⟩
      let pPref := i4.p4
      let idx5 := nodeIdx (ij.1 + 1, ij.2)
      let idx7 := nodeIdx (ij.1, ij.2 + 1)
      let getSt (idx : Nat) : Bool × Bool × NRat × NRat :=
        match st.find? (fun (k, _) => k == idx) with
        | some (_, b) => b
        | none => (true, true, (0, 1), (1, 1))
      let (f5, t5, z5l, z5h) := getSt idx5
      let (f7, t7, z7l, z7h) := getSt idx7
      let wsPref := getWins ij pPref
      let g5n : Nat := if pPref then (if t5 then 4 else 6) else (if f5 then 4 else 6)
      let g5x : Nat := if pPref then (if f5 then 6 else 4) else (if t5 then 6 else 4)
      let g7n : Nat := if pPref then (if t7 then 4 else 6) else (if f7 then 4 else 6)
      let g7x : Nat := if pPref then (if f7 then 6 else 4) else (if t7 then 6 else 4)
      let (allOk, pLo, pHi) := wsPref.foldl (fun (aok, zlo, zhi) pw =>
        let lb := nMax (nMax baseVn pw.loMin)
          (nMax (g5n * z5l.1, z5l.2) (g7n * z7l.1, z7l.2))
        let ub := nMax (nMax baseVn pw.loMax)
          (nMax (g5x * z5h.1, z5h.2) (g7x * z7h.1, z7h.2))
        let ok1 := nLe ub vn && (if pw.hiStrict then nLt ub pw.hiLo else nLe ub pw.hiLo)
        (aok && ok1, nMin zlo lb, nMax zhi (nMin vn (nMin pw.hiHi ub))))
        (!wsPref.isEmpty, vn, (0, 1))
      if allOk then
        let ent := if pPref then (false, true, pLo, pHi) else (true, false, pLo, pHi)
        fastRefutePropFast info4 winMap rest ((zIdx, ent) :: st)
      else
        let evalP (p : Bool) : Bool × NRat × NRat :=
          let g5n2 : Nat := if p then (if t5 then 4 else 6) else (if f5 then 4 else 6)
          let g5x2 : Nat := if p then (if f5 then 6 else 4) else (if t5 then 6 else 4)
          let g7n2 : Nat := if p then (if t7 then 4 else 6) else (if f7 then 4 else 6)
          let g7x2 : Nat := if p then (if f7 then 6 else 4) else (if t7 then 6 else 4)
          (getWins ij p).foldl (fun (ok, zlo, zhi) pw =>
            let lb := nMax (nMax baseVn pw.loMin)
              (nMax (g5n2 * z5l.1, z5l.2) (g7n2 * z7l.1, z7l.2))
            let ub := nMax (nMax baseVn pw.loMax)
              (nMax (g5x2 * z5h.1, z5h.2) (g7x2 * z7h.1, z7h.2))
            let hiB := nMin vn pw.hiHi
            if (if pw.hiStrict then nLe hiB lb else nLt hiB lb) then (ok, zlo, zhi)
            else (true, nMin zlo lb, nMax zhi (nMin hiB ub))) (false, vn, (0, 1))
        let (okF, loF, hiF) := evalP false
        let (okT, loT, hiT) := evalP true
        if !okF && !okT then true
        else
          let zlo := if okF && okT then nMin loF loT else if okF then loF else loT
          let zhi := if okF && okT then nMax hiF hiT else if okF then hiF else hiT
          fastRefutePropFast info4 winMap rest ((zIdx, (okF, okT, zlo, zhi)) :: st)

def fastRefute21cFast (epsRoot : Bool) (xln xrn yln yrn : NRat)
    (info4 : List Info4) (info3 : List Info3) : Bool :=
  let winMap : List (List FastWin) :=
    allNodes.flatMap fun ij =>
      [fastWindowExprs ij false epsRoot info4 info3 xln xrn yln yrn,
       fastWindowExprs ij true epsRoot info4 info3 xln xrn yln yrn]
  fastRefutePropFast info4 winMap fullOrder []

private theorem int_pow_ofNat (b n : Nat) : ((Int.ofNat b) ^ n) = Int.ofNat (b ^ n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ, Nat.pow_succ, ih]
    rfl

private theorem pow4NRat_eq (a : Int) : pow4NRat a = toNRat (pow4Z a) := by
  cases a with
  | ofNat n =>
    simp only [pow4NRat, pow4Z, toNRat]
    have h0 : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
    have htn : (Int.ofNat n).toNat = n := rfl
    simp only [h0, ↓reduceIte, htn]
    have hp : ((4 : Int) ^ n) = Int.ofNat (4 ^ n) := int_pow_ofNat 4 n
    rw [hp]
    rfl
  | negSucc n =>
    simp only [pow4NRat, pow4Z, toNRat]
    have h0 : ¬((0 : Int) ≤ Int.negSucc n) := by omega
    simp only [h0, ↓reduceIte]
    have hneg : (-Int.negSucc n).toNat = n + 1 := by omega
    rw [hneg]
    rfl

private theorem pow3NRat_eq (b : Int) : pow3NRat b = toNRat (pow3Z b) := by
  cases b with
  | ofNat n =>
    simp only [pow3NRat, pow3Z, toNRat]
    have h0 : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
    have htn : (Int.ofNat n).toNat = n := rfl
    simp only [h0, ↓reduceIte, htn]
    have hp : ((3 : Int) ^ n) = Int.ofNat (3 ^ n) := int_pow_ofNat 3 n
    rw [hp]
    rfl
  | negSucc n =>
    simp only [pow3NRat, pow3Z, toNRat]
    have h0 : ¬((0 : Int) ≤ Int.negSucc n) := by omega
    simp only [h0, ↓reduceIte]
    have hneg : (-Int.negSucc n).toNat = n + 1 := by omega
    rw [hneg]
    rfl

private theorem pow4Z_nonneg (a : Int) : 0 ≤ (pow4Z a).1 := by
  cases a with
  | ofNat n =>
    unfold pow4Z
    have h0 : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
    have htn : (Int.ofNat n).toNat = n := rfl
    simp only [h0, ↓reduceIte, htn]
    have hp : ((4 : Int) ^ n) = Int.ofNat (4 ^ n) := int_pow_ofNat 4 n
    rw [hp]; exact Int.natCast_nonneg _
  | negSucc n =>
    unfold pow4Z
    have h0 : ¬((0 : Int) ≤ Int.negSucc n) := by omega
    simp [h0]

private theorem pow3Z_nonneg (b : Int) : 0 ≤ (pow3Z b).1 := by
  cases b with
  | ofNat n =>
    unfold pow3Z
    have h0 : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
    have htn : (Int.ofNat n).toNat = n := rfl
    simp only [h0, ↓reduceIte, htn]
    have hp : ((3 : Int) ^ n) = Int.ofNat (3 ^ n) := int_pow_ofNat 3 n
    rw [hp]; exact Int.natCast_nonneg _
  | negSucc n =>
    unfold pow3Z
    have h0 : ¬((0 : Int) ≤ Int.negSucc n) := by omega
    simp [h0]

private theorem qMul_nonneg {a b : QRat} (ha : 0 ≤ a.1) (hb : 0 ≤ b.1) : 0 ≤ (qMul a b).1 := by
  unfold qMul
  split
  · omega
  · split <;> exact Int.mul_nonneg ha hb

private theorem toNRat_qMul {a b : QRat} (ha : 0 ≤ a.1) (hb : 0 ≤ b.1) :
    toNRat (qMul a b) = nMul (toNRat a) (toNRat b) := by
  rcases a with ⟨an, ad⟩; rcases b with ⟨bn, bd⟩
  cases an with
  | negSucc _ => omega
  | ofNat an =>
    cases bn with
    | negSucc _ => omega
    | ofNat bn =>
      unfold qMul nMul toNRat
      dsimp only
      have h1 : (Int.ofNat an).toNat = an := rfl
      have h2 : (Int.ofNat bn).toNat = bn := rfl
      have h0 : ((Int.ofNat an == 0) || (Int.ofNat bn == 0)) = ((an == 0) || (bn == 0)) := by
        cases an <;> cases bn <;> rfl
      rw [h1, h2, h0]
      cases ((an == 0) || (bn == 0)) <;> cases (ad == 1 && bd == 1) <;> rfl

private theorem qLe_eq_nLe {a b : QRat} (ha : 0 ≤ a.1) (hb : 0 ≤ b.1) :
    qLe a b = nLe (toNRat a) (toNRat b) := by
  rcases a with ⟨an, ad⟩; rcases b with ⟨bn, bd⟩
  cases an with
  | negSucc _ => omega
  | ofNat an =>
    cases bn with
    | negSucc _ => omega
    | ofNat bn =>
      unfold qLe nLe toNRat
      have h1 : (Int.ofNat an).toNat = an := rfl
      have h2 : (Int.ofNat bn).toNat = bn := rfl
      rw [h1, h2]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, Nat.ble_eq]
      change Int.ofNat (an * bd) ≤ Int.ofNat (bn * ad) ↔ an * bd ≤ bn * ad
      exact Int.ofNat_le

private theorem qLt_eq_nLt {a b : QRat} (ha : 0 ≤ a.1) (hb : 0 ≤ b.1) :
    qLt a b = nLt (toNRat a) (toNRat b) := by
  rcases a with ⟨an, ad⟩; rcases b with ⟨bn, bd⟩
  cases an with
  | negSucc _ => omega
  | ofNat an =>
    cases bn with
    | negSucc _ => omega
    | ofNat bn =>
      unfold qLt nLt toNRat
      have h1 : (Int.ofNat an).toNat = an := rfl
      have h2 : (Int.ofNat bn).toNat = bn := rfl
      rw [h1, h2]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, Nat.ble_eq]
      exact Int.ofNat_lt.trans Nat.lt_iff_add_one_le

private theorem nMax_zero_left (x : NRat) : nMax (0, 1) x = x := by
  unfold nMax nLe
  simp

private theorem evalTermBounds_var0 (c xl xr yl yr : QRat) (hc : 0 ≤ c.1) :
    evalTermBounds ([(0, c)], (0, 1)) xl xr yl yr = (qMul c xl, qMul c xr) := by
  unfold evalTermBounds
  simp only [List.foldl_cons, List.foldl_nil, beq_self_eq_true, ↓reduceIte]
  have hle : qLe (0, 1) c = true := by
    unfold qLe; rw [decide_eq_true_eq]; omega
  simp only [hle, ↓reduceIte, qAdd, beq_self_eq_true]

private theorem evalTermBounds_var1 (c xl xr yl yr : QRat) (hc : 0 ≤ c.1) :
    evalTermBounds ([(1, c)], (0, 1)) xl xr yl yr = (qMul c yl, qMul c yr) := by
  unfold evalTermBounds
  simp only [List.foldl_cons, List.foldl_nil, show (1 == 0) = false from rfl,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have hle : qLe (0, 1) c = true := by
    unfold qLe; rw [decide_eq_true_eq]; omega
  simp only [hle, ↓reduceIte, qAdd, beq_self_eq_true]

private theorem cmpPossible_01 (c d xl xr yl yr : QRat) (strict : Bool)
    (hc : 0 ≤ c.1) (hd : 0 ≤ d.1) (hxl : 0 ≤ xl.1) (hyr : 0 ≤ yr.1) :
    cmpPossible ([(0, c)], (0, 1)) ([(1, d)], (0, 1)) strict xl xr yl yr =
      if strict then nLt (nMul (toNRat c) (toNRat xl)) (nMul (toNRat d) (toNRat yr))
      else nLe (nMul (toNRat c) (toNRat xl)) (nMul (toNRat d) (toNRat yr)) := by
  unfold cmpPossible
  rw [evalTermBounds_var0 c xl xr yl yr hc, evalTermBounds_var1 d xl xr yl yr hd]
  cases strict with
  | true =>
    simp only [↓reduceIte]
    rw [qLt_eq_nLt (qMul_nonneg hc hxl) (qMul_nonneg hd hyr),
      toNRat_qMul hc hxl, toNRat_qMul hd hyr]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [qLe_eq_nLe (qMul_nonneg hc hxl) (qMul_nonneg hd hyr),
      toNRat_qMul hc hxl, toNRat_qMul hd hyr]

private theorem cmpPossible_10 (c d xl xr yl yr : QRat) (strict : Bool)
    (hc : 0 ≤ c.1) (hd : 0 ≤ d.1) (hyl : 0 ≤ yl.1) (hxr : 0 ≤ xr.1) :
    cmpPossible ([(1, c)], (0, 1)) ([(0, d)], (0, 1)) strict xl xr yl yr =
      if strict then nLt (nMul (toNRat c) (toNRat yl)) (nMul (toNRat d) (toNRat xr))
      else nLe (nMul (toNRat c) (toNRat yl)) (nMul (toNRat d) (toNRat xr)) := by
  unfold cmpPossible
  rw [evalTermBounds_var1 c xl xr yl yr hc, evalTermBounds_var0 d xl xr yl yr hd]
  cases strict with
  | true =>
    simp only [↓reduceIte]
    rw [qLt_eq_nLt (qMul_nonneg hc hyl) (qMul_nonneg hd hxr),
      toNRat_qMul hc hyl, toNRat_qMul hd hxr]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [qLe_eq_nLe (qMul_nonneg hc hyl) (qMul_nonneg hd hxr),
      toNRat_qMul hc hyl, toNRat_qMul hd hxr]

private theorem map_append_ite {α β : Type} (f : α → β) (b1 b2 : Bool) (x1 x2 : α) :
    ((if b1 then [x1] else []) ++ (if b2 then [x2] else [])).map f =
      (if b1 then [f x1] else []) ++ (if b2 then [f x2] else []) := by
  cases b1 <;> cases b2 <;> rfl

private theorem fastWindowExprs_eq (ij : Nat × Nat) (p epsRoot : Bool)
    (info4 : List Info4) (info3 : List Info3) (xl xr yl yr : QRat)
    (hxl : 0 ≤ xl.1) (hxr : 0 ≤ xr.1) (hyl : 0 ≤ yl.1) (hyr : 0 ≤ yr.1) :
    (windowExprs ij p epsRoot info4 info3 xl xr yl yr).map
        (fun w => toFastWin (precomputeWin xl xr yl yr w)) =
      fastWindowExprs ij p epsRoot info4 info3 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) := by
  unfold windowExprs fastWindowExprs
  dsimp only
  let k := nodeIdx ij - 2
  let i4 := listGetD info4 k ⟨0, false, 0, false⟩
  let i3 := listGetD info3 k ⟨0, false, 0, false⟩
  let scale : QRat := if p then (2, 1) else (1, 1)
  have hsc : 0 ≤ scale.1 := by cases p <;> simp [scale]
  have hscN : toNRat scale = if p then (2, 1) else (1, 1) := by cases p <;> rfl
  let c4 := qMul scale (pow4Z i4.a4)
  let c3 := qMul scale (pow3Z i3.b3)
  have hc4 : 0 ≤ c4.1 := qMul_nonneg hsc (pow4Z_nonneg i4.a4)
  have hc3 : 0 ≤ c3.1 := qMul_nonneg hsc (pow3Z_nonneg i3.b3)
  have hc4N : toNRat c4 = nMul (if p then (2, 1) else (1, 1)) (pow4NRat i4.a4) := by
    rw [toNRat_qMul hsc (pow4Z_nonneg i4.a4), hscN, pow4NRat_eq]
  have hc3N : toNRat c3 = nMul (if p then (2, 1) else (1, 1)) (pow3NRat i3.b3) := by
    rw [toNRat_qMul hsc (pow3Z_nonneg i3.b3), hscN, pow3NRat_eq]
  have hc4Up : 0 ≤ (qMul (4, 1) c4).1 := qMul_nonneg (by omega) hc4
  have hc3Up : 0 ≤ (qMul (3, 1) c3).1 := qMul_nonneg (by omega) hc3
  have hc4UpN : toNRat (qMul (4, 1) c4) = nMul (4, 1) (toNRat c4) := toNRat_qMul (by omega) hc4
  have hc3UpN : toNRat (qMul (3, 1) c3) = nMul (3, 1) (toNRat c3) := toNRat_qMul (by omega) hc3
  have hc4DnN : toNRat (qMul (1, 4) c4) = nMul (1, 4) (toNRat c4) := toNRat_qMul (by omega) hc4
  have hc3DnN : toNRat (qMul (1, 3) c3) = nMul (1, 3) (toNRat c3) := toNRat_qMul (by omega) hc3
  dsimp only [c4, c3, scale, i4, i3, k] at hc4N hc3N hc4UpN hc3UpN hc4DnN hc3DnN
  have heps : (if Nat.beq ij.1 0 then epsRoot else true) = (if (ij.1 == 0) then epsRoot else true) := rfl
  rw [heps]
  generalize ((if p then ((if i4.p4 && i3.d3 then (1 : Int) else 0) -
      (if (if (ij.1 == 0) then epsRoot else true) && i4.q4 && i3.q3 then 1 else 0)) - 1
    else (if i4.p4 && i3.d3 then (1 : Int) else 0) -
      (if (if (ij.1 == 0) then epsRoot else true) && i4.q4 && i3.q3 then 1 else 0))) = ed
  by_cases h0 : (ed == 0) = true
  · simp only [h0, ↓reduceIte]
    rw [map_append_ite,
        cmpPossible_01 _ _ xl xr yl yr false hc4Up hc3Up hxl hyr,
        cmpPossible_10 _ _ xl xr yl yr true hc3Up hc4Up hyl hxr]
    simp only [Bool.false_eq_true, ↓reduceIte, toFastWin, precomputeWin, evalTermBoundsN,
      nMax_zero_left, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, beq_self_eq_true,
      show (1 == 0) = false from rfl, c4, c3, scale, i4, i3, k, hc4UpN, hc3UpN, hc4N, hc3N]
    rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (ed == 1) = true
    · simp only [h1, ↓reduceIte]
      rw [map_append_ite,
          cmpPossible_01 _ _ xl xr yl yr true hc4Up hc3Up hxl hyr,
          cmpPossible_10 _ _ xl xr yl yr true hc3Up hc4Up hyl hxr]
      simp only [Bool.false_eq_true, ↓reduceIte, toFastWin, precomputeWin, evalTermBoundsN,
        nMax_zero_left, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, beq_self_eq_true,
        show (1 == 0) = false from rfl, c4, c3, scale, i4, i3, k, hc4UpN, hc3UpN, hc4N, hc3N]
      rfl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases hm1 : (ed == -1) = true
      · simp only [hm1, ↓reduceIte]
        rw [map_append_ite,
            cmpPossible_01 _ _ xl xr yl yr true hc4 hc3 hxl hyr,
            cmpPossible_10 _ _ xl xr yl yr true hc3 hc4 hyl hxr]
        simp only [Bool.false_eq_true, ↓reduceIte, toFastWin, precomputeWin, evalTermBoundsN,
          nMax_zero_left, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, beq_self_eq_true,
          show (1 == 0) = false from rfl, c4, c3, scale, i4, i3, k, hc4N, hc3N]
        rfl
      · simp only [hm1, Bool.false_eq_true, ↓reduceIte]
        by_cases hm2 : (ed == -2) = true
        · simp only [hm2, ↓reduceIte]
          rw [map_append_ite,
              cmpPossible_01 _ _ xl xr yl yr false hc4 hc3 hxl hyr,
              cmpPossible_10 _ _ xl xr yl yr true hc3 hc4 hyl hxr]
          simp only [Bool.false_eq_true, ↓reduceIte, toFastWin, precomputeWin, evalTermBoundsN,
            nMax_zero_left, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, beq_self_eq_true,
            show (1 == 0) = false from rfl, c4, c3, scale, i4, i3, k, hc4DnN, hc3DnN, hc4N, hc3N]
          rfl
        · simp only [hm2, Bool.false_eq_true, ↓reduceIte, List.map_nil]

private theorem listGetD_map_fast (l : List (List PreWin)) (n : Nat) :
    listGetD (l.map (List.map toFastWin)) n [] = (listGetD l n []).map toFastWin := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

private theorem foldl_map_eq {α β γ : Type} (l : List α) (g : α → β) (f : γ → β → γ) (init : γ) :
    (l.map g).foldl f init = l.foldl (fun acc x => f acc (g x)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih => exact ih (f init (g x))

private def postLeaf (cont : (Bool × Bool × NRat × NRat) → Bool)
    (rF rT : Bool × NRat × NRat) : Bool :=
  if !rF.1 && !rT.1 then true
  else
    let zlo := if rF.1 && rT.1 then nMin rF.2.1 rT.2.1 else if rF.1 then rF.2.1 else rT.2.1
    let zhi := if rF.1 && rT.1 then nMax rF.2.2 rT.2.2 else if rF.1 then rF.2.2 else rT.2.2
    cont (rF.1, rT.1, zlo, zhi)

private theorem postLeaf_congr {cont1 cont2 : (Bool × Bool × NRat × NRat) → Bool}
    (hcont : ∀ e, cont1 e = cont2 e) {rF1 rF2 rT1 rT2 : Bool × NRat × NRat}
    (hF : rF1 = rF2) (hT : rT1 = rT2) :
    postLeaf cont1 rF1 rT1 = postLeaf cont2 rF2 rT2 := by
  subst hF; subst hT
  unfold postLeaf
  by_cases h : (!rF1.1 && !rT1.1) = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact hcont _

private def postStep (pPref : Bool) (cont : (Bool × Bool × NRat × NRat) → Bool)
    (rP rF rT : Bool × NRat × NRat) : Bool :=
  if rP.1 then
    let ent := if pPref then (false, true, rP.2.1, rP.2.2) else (true, false, rP.2.1, rP.2.2)
    cont ent
  else postLeaf cont rF rT

private theorem postStep_congr (pPref : Bool) {cont1 cont2 : (Bool × Bool × NRat × NRat) → Bool}
    (hcont : ∀ e, cont1 e = cont2 e) {rP1 rP2 rF1 rF2 rT1 rT2 : Bool × NRat × NRat}
    (hP : rP1 = rP2) (hF : rF1 = rF2) (hT : rT1 = rT2) :
    postStep pPref cont1 rP1 rF1 rT1 = postStep pPref cont2 rP2 rF2 rT2 := by
  subst hP
  unfold postStep
  by_cases hp : rP1.1 = true
  · simp only [hp, ↓reduceIte]
    exact hcont _
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    exact postLeaf_congr hcont hF hT

private theorem fastLeaf_eq (vn baseVn : NRat) (wsF wsT : List PreWin)
    (cont1 cont2 : (Bool × Bool × NRat × NRat) → Bool)
    (hcont : ∀ e, cont1 e = cont2 e) :
    (let evalP (ws : List FastWin) : Bool × NRat × NRat :=
        ws.foldl (fun (ok, zlo, zhi) pw =>
          let loMin := nMax baseVn pw.loMin
          let hiB := nMin vn pw.hiHi
          if (if pw.hiStrict then nLe hiB loMin else nLt hiB loMin) then (ok, zlo, zhi)
          else (true, nMin zlo loMin, nMax zhi hiB)) (false, vn, (0, 1))
      let (okF, loF, hiF) := evalP (wsF.map toFastWin)
      let (okT, loT, hiT) := evalP (wsT.map toFastWin)
      if !okF && !okT then true
      else
        let zlo := if okF && okT then nMin loF loT else if okF then loF else loT
        let zhi := if okF && okT then nMax hiF hiT else if okF then hiF else hiT
        cont1 (okF, okT, zlo, zhi)) =
    (let evalP (ws : List PreWin) : Bool × NRat × NRat :=
        ws.foldl (fun (ok, zlo, zhi) pw =>
          let loMin := nMax baseVn pw.loMin
          let hiB := nMin vn pw.hiHi
          if (if pw.hiStrict then nLe hiB loMin else nLt hiB loMin) then (ok, zlo, zhi)
          else (true, nMin zlo loMin, nMax zhi hiB)) (false, vn, (0, 1))
      let (okF, loF, hiF) := evalP wsF
      let (okT, loT, hiT) := evalP wsT
      if !okF && !okT then true
      else
        let zlo := if okF && okT then nMin loF loT else if okF then loF else loT
        let zhi := if okF && okT then nMax hiF hiT else if okF then hiF else hiT
        cont2 (okF, okT, zlo, zhi)) :=
  postLeaf_congr hcont (foldl_map_eq wsF toFastWin _ _) (foldl_map_eq wsT toFastWin _ _)

private theorem fastStep_eq (pPref f5 t5 f7 t7 : Bool) (z5l z5h z7l z7h vn baseVn : NRat)
    (wsPref wsF wsT : List PreWin)
    (cont1 cont2 : (Bool × Bool × NRat × NRat) → Bool)
    (hcont : ∀ e, cont1 e = cont2 e) :
    (let g5n : Nat := if pPref then (if t5 then 4 else 6) else (if f5 then 4 else 6)
      let g5x : Nat := if pPref then (if f5 then 6 else 4) else (if t5 then 6 else 4)
      let g7n : Nat := if pPref then (if t7 then 4 else 6) else (if f7 then 4 else 6)
      let g7x : Nat := if pPref then (if f7 then 6 else 4) else (if t7 then 6 else 4)
      let (allOk, pLo, pHi) := (wsPref.map toFastWin).foldl (fun (aok, zlo, zhi) pw =>
        let lb := nMax (nMax baseVn pw.loMin)
          (nMax (g5n * z5l.1, z5l.2) (g7n * z7l.1, z7l.2))
        let ub := nMax (nMax baseVn pw.loMax)
          (nMax (g5x * z5h.1, z5h.2) (g7x * z7h.1, z7h.2))
        let ok1 := nLe ub vn && (if pw.hiStrict then nLt ub pw.hiLo else nLe ub pw.hiLo)
        (aok && ok1, nMin zlo lb, nMax zhi (nMin vn (nMin pw.hiHi ub))))
        (!(wsPref.map toFastWin).isEmpty, vn, (0, 1))
      if allOk then
        let ent := if pPref then (false, true, pLo, pHi) else (true, false, pLo, pHi)
        cont1 ent
      else
        let evalP (p : Bool) (ws : List FastWin) : Bool × NRat × NRat :=
          let g5n2 : Nat := if p then (if t5 then 4 else 6) else (if f5 then 4 else 6)
          let g5x2 : Nat := if p then (if f5 then 6 else 4) else (if t5 then 6 else 4)
          let g7n2 : Nat := if p then (if t7 then 4 else 6) else (if f7 then 4 else 6)
          let g7x2 : Nat := if p then (if f7 then 6 else 4) else (if t7 then 6 else 4)
          ws.foldl (fun (ok, zlo, zhi) (pw : FastWin) =>
            let lb := nMax (nMax baseVn pw.loMin)
              (nMax (g5n2 * z5l.1, z5l.2) (g7n2 * z7l.1, z7l.2))
            let ub := nMax (nMax baseVn pw.loMax)
              (nMax (g5x2 * z5h.1, z5h.2) (g7x2 * z7h.1, z7h.2))
            let hiB := nMin vn pw.hiHi
            if (if pw.hiStrict then nLe hiB lb else nLt hiB lb) then (ok, zlo, zhi)
            else (true, nMin zlo lb, nMax zhi (nMin hiB ub))) (false, vn, (0, 1))
        let (okF, loF, hiF) := evalP false (wsF.map toFastWin)
        let (okT, loT, hiT) := evalP true (wsT.map toFastWin)
        if !okF && !okT then true
        else
          let zlo := if okF && okT then nMin loF loT else if okF then loF else loT
          let zhi := if okF && okT then nMax hiF hiT else if okF then hiF else hiT
          cont1 (okF, okT, zlo, zhi)) =
    (let g5n : Nat := if pPref then (if t5 then 4 else 6) else (if f5 then 4 else 6)
      let g5x : Nat := if pPref then (if f5 then 6 else 4) else (if t5 then 6 else 4)
      let g7n : Nat := if pPref then (if t7 then 4 else 6) else (if f7 then 4 else 6)
      let g7x : Nat := if pPref then (if f7 then 6 else 4) else (if t7 then 6 else 4)
      let (allOk, pLo, pHi) := wsPref.foldl (fun (aok, zlo, zhi) pw =>
        let lb := nMax (nMax baseVn pw.loMin)
          (nMax (g5n * z5l.1, z5l.2) (g7n * z7l.1, z7l.2))
        let ub := nMax (nMax baseVn pw.loMax)
          (nMax (g5x * z5h.1, z5h.2) (g7x * z7h.1, z7h.2))
        let ok1 := nLe ub vn && (if pw.hiStrict then nLt ub pw.hiLo else nLe ub pw.hiLo)
        (aok && ok1, nMin zlo lb, nMax zhi (nMin vn (nMin pw.hiHi ub))))
        (!wsPref.isEmpty, vn, (0, 1))
      if allOk then
        let ent := if pPref then (false, true, pLo, pHi) else (true, false, pLo, pHi)
        cont2 ent
      else
        let evalP (p : Bool) (ws : List PreWin) : Bool × NRat × NRat :=
          let g5n2 : Nat := if p then (if t5 then 4 else 6) else (if f5 then 4 else 6)
          let g5x2 : Nat := if p then (if f5 then 6 else 4) else (if t5 then 6 else 4)
          let g7n2 : Nat := if p then (if t7 then 4 else 6) else (if f7 then 4 else 6)
          let g7x2 : Nat := if p then (if f7 then 6 else 4) else (if t7 then 6 else 4)
          ws.foldl (fun (ok, zlo, zhi) (pw : PreWin) =>
            let lb := nMax (nMax baseVn pw.loMin)
              (nMax (g5n2 * z5l.1, z5l.2) (g7n2 * z7l.1, z7l.2))
            let ub := nMax (nMax baseVn pw.loMax)
              (nMax (g5x2 * z5h.1, z5h.2) (g7x2 * z7h.1, z7h.2))
            let hiB := nMin vn pw.hiHi
            if (if pw.hiStrict then nLe hiB lb else nLt hiB lb) then (ok, zlo, zhi)
            else (true, nMin zlo lb, nMax zhi (nMin hiB ub))) (false, vn, (0, 1))
        let (okF, loF, hiF) := evalP false wsF
        let (okT, loT, hiT) := evalP true wsT
        if !okF && !okT then true
        else
          let zlo := if okF && okT then nMin loF loT else if okF then loF else loT
          let zhi := if okF && okT then nMax hiF hiT else if okF then hiF else hiT
          cont2 (okF, okT, zlo, zhi)) :=
  postStep_congr pPref hcont
    (by rw [List.isEmpty_map, foldl_map_eq]; rfl)
    (foldl_map_eq wsF toFastWin _ _)
    (foldl_map_eq wsT toFastWin _ _)

private theorem fastRefutePropFast_eq (info4 : List Info4) (winMap : List (List PreWin))
    (order : List (Nat × Nat)) (st : List (Nat × Bool × Bool × NRat × NRat)) :
    fastRefutePropFast info4 (winMap.map (List.map toFastWin)) order st =
      fastRefuteProp info4 winMap order st := by
  induction order generalizing st with
  | nil =>
    unfold fastRefutePropFast fastRefuteProp
    simp only [listGetD_map_fast, List.isEmpty_map, List.all_map, Function.comp_def, toFastWin]
    rfl
  | cons ij rest ih =>
    unfold fastRefutePropFast fastRefuteProp
    by_cases h5 : (ij.1 + ij.2 == 5) = true
    · simp -zeta only [h5, ↓reduceIte, listGetD_map_fast]
      exact fastLeaf_eq _ _ _ _ _ _ (fun e => ih ((nodeIdx ij, e) :: st))
    · simp -zeta only [h5, Bool.false_eq_true, ↓reduceIte, listGetD_map_fast]
      exact fastStep_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun e => ih ((nodeIdx ij, e) :: st))

private theorem fastRefute21cFast_eq (epsRoot : Bool) (xl xr yl yr : QRat)
    (info4 : List Info4) (info3 : List Info3)
    (hxl : 0 ≤ xl.1) (hxr : 0 ≤ xr.1) (hyl : 0 ≤ yl.1) (hyr : 0 ≤ yr.1) :
    fastRefute21cFast epsRoot (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) info4 info3 =
      fastRefute21c epsRoot xl xr yl yr info4 info3 := by
  unfold fastRefute21cFast fastRefute21c
  have hwm :
      (allNodes.flatMap fun ij =>
        [fastWindowExprs ij false epsRoot info4 info3 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr),
         fastWindowExprs ij true epsRoot info4 info3 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)]) =
      (allNodes.flatMap fun ij =>
        [(windowExprs ij false epsRoot info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr),
         (windowExprs ij true epsRoot info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr)]).map
        (List.map toFastWin) := by
    rw [List.map_flatMap]
    congr 1
    funext ij
    simp only [List.map_cons, List.map_nil, List.map_map, Function.comp_def]
    rw [fastWindowExprs_eq ij false epsRoot info4 info3 xl xr yl yr hxl hxr hyl hyr,
        fastWindowExprs_eq ij true epsRoot info4 info3 xl xr yl yr hxl hxr hyl hyr]
  rw [hwm]
  exact fastRefutePropFast_eq info4 _ fullOrder []

private theorem xBps_nonneg_all : xBps.all (fun q => decide (0 ≤ q.1)) = true := by decide +kernel
private theorem yBps_nonneg_all : yBps.all (fun q => decide (0 ≤ q.1)) = true := by decide +kernel

private theorem listGetD_nonneg (l : List QRat) (hl : l.all (fun q => decide (0 ≤ q.1)) = true)
    (n : Nat) : 0 ≤ (listGetD l n (0, 1)).1 := by
  induction l generalizing n with
  | nil => simp [listGetD]
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    cases n with
    | zero => exact hl.1
    | succ k => exact ih hl.2 k

def fastCellOk (ix iy : Nat) : Bool :=
  let xl := listGetD xBps ix (0, 1)
  let xr := listGetD xBps (ix + 1) (0, 1)
  let info4 := listGetD xInfos ix []
  if (listGetD certYByX ix []).contains iy then true
  else
    let yl := listGetD yBps iy (0, 1)
    let yr := listGetD yBps (iy + 1) (0, 1)
    let info3 := listGetD yInfos iy []
    fastRefute21cFast false (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) info4 info3 &&
    (noEpsDep ix iy ||
      fastRefute21cFast true (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) info4 info3)

def fastRowChunkOk (ix start len : Nat) : Bool :=
  (List.range len).all fun k => fastCellOk ix (start + k)

private theorem fastCellOk_eq {ix iy : Nat} (hix : ix < 48) :
    fastCellOk ix iy =
      (if certPairs0.contains (ix, iy) then true
       else
         let xl := listGetD xBps ix (0, 1)
         let xr := listGetD xBps (ix + 1) (0, 1)
         let info4 := listGetD xInfos ix []
         let yl := listGetD yBps iy (0, 1)
         let yr := listGetD yBps (iy + 1) (0, 1)
         let info3 := listGetD yInfos iy []
         fastRefute21c false xl xr yl yr info4 info3 &&
         (noEpsDep ix iy || fastRefute21c true xl xr yl yr info4 info3)) := by
  unfold fastCellOk
  dsimp only
  rw [certYByX_contains_eq hix]
  have hxl := listGetD_nonneg xBps xBps_nonneg_all ix
  have hxr := listGetD_nonneg xBps xBps_nonneg_all (ix + 1)
  have hyl := listGetD_nonneg yBps yBps_nonneg_all iy
  have hyr := listGetD_nonneg yBps yBps_nonneg_all (iy + 1)
  rw [fastRefute21cFast_eq false _ _ _ _ _ _ hxl hxr hyl hyr,
      fastRefute21cFast_eq true _ _ _ _ _ _ hxl hxr hyl hyr]

private theorem range_all_append {p : Nat → Bool} {a b : Nat}
    (ha : (List.range a).all p = true)
    (hb : (List.range b).all (fun k => p (a + k)) = true) :
    (List.range (a + b)).all p = true := by
  rw [List.all_eq_true] at ha hb ⊢
  intro i hi
  rw [List.mem_range] at hi
  by_cases h : i < a
  · exact ha i (List.mem_range.mpr h)
  · have hlt : i - a < b := by omega
    have hres := hb (i - a) (List.mem_range.mpr hlt)
    have heq : a + (i - a) = i := by omega
    rw [heq] at hres
    exact hres

theorem fastRowOk_of_chunks (ix : Nat)
    (h0 : fastRowChunkOk ix 0 10 = true)
    (h1 : fastRowChunkOk ix 10 10 = true)
    (h2 : fastRowChunkOk ix 20 10 = true)
    (h3 : fastRowChunkOk ix 30 10 = true)
    (h4 : fastRowChunkOk ix 40 10 = true)
    (h5 : fastRowChunkOk ix 50 10 = true)
    (h6 : fastRowChunkOk ix 60 9 = true)
    (hix : ix < 48 := by decide) :
    fastRowOk ix = true := by
  have ha0 : (List.range 10).all (fastCellOk ix) = true := by
    simpa [fastRowChunkOk] using h0
  have ha1 : (List.range 20).all (fastCellOk ix) = true := range_all_append ha0 h1
  have ha2 : (List.range 30).all (fastCellOk ix) = true := range_all_append ha1 h2
  have ha3 : (List.range 40).all (fastCellOk ix) = true := range_all_append ha2 h3
  have ha4 : (List.range 50).all (fastCellOk ix) = true := range_all_append ha3 h4
  have ha5 : (List.range 60).all (fastCellOk ix) = true := range_all_append ha4 h5
  have ha6 : (List.range 69).all (fastCellOk ix) = true := range_all_append ha5 h6
  unfold fastRowOk
  rw [List.all_eq_true] at ha6 ⊢
  intro iy hiy
  have h := ha6 iy hiy
  rwa [fastCellOk_eq hix] at h

end Erdos1062Closure
