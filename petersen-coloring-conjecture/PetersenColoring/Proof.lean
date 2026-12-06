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

public import PetersenColoring.Defs

open SimpleGraph Finset

namespace PetersenColoringConjecture

/- ### Explicit 52-vertex counterexample and multipole refutation -/

/-- Canonical enumeration of the `10` vertices of `petersenGraph` (`K(5, 2)`). -/
private def pVert : Fin 10 → PetersenVertex
  | 0 => ⟨{0, 1}, by decide⟩
  | 1 => ⟨{0, 2}, by decide⟩
  | 2 => ⟨{0, 3}, by decide⟩
  | 3 => ⟨{0, 4}, by decide⟩
  | 4 => ⟨{1, 2}, by decide⟩
  | 5 => ⟨{1, 3}, by decide⟩
  | 6 => ⟨{1, 4}, by decide⟩
  | 7 => ⟨{2, 3}, by decide⟩
  | 8 => ⟨{2, 4}, by decide⟩
  | 9 => ⟨{3, 4}, by decide⟩

/-- Fast lookup of vertex index from a `2`-element subset of `Fin 5`. -/
private def pVertIdxSet (s : Finset (Fin 5)) : Fin 10 :=
  if (0 : Fin 5) ∈ s then
    if (1 : Fin 5) ∈ s then 0
    else if (2 : Fin 5) ∈ s then 1
    else if (3 : Fin 5) ∈ s then 2
    else 3
  else if (1 : Fin 5) ∈ s then
    if (2 : Fin 5) ∈ s then 4
    else if (3 : Fin 5) ∈ s then 5
    else 6
  else if (2 : Fin 5) ∈ s then
    if (3 : Fin 5) ∈ s then 7
    else 8
  else 9

/-- Fast inverse to `pVert`. -/
private def pVertIdx (w : PetersenVertex) : Fin 10 := pVertIdxSet w.1

private lemma pVert_pVertIdx (w : PetersenVertex) : pVert (pVertIdx w) = w := by
  rcases w with ⟨s, hs⟩
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
  apply Subtype.ext
  change (pVert (pVertIdxSet {x, y})).1 = {x, y}
  fin_cases x <;> fin_cases y
  all_goals first | exact absurd rfl hxy | decide

private lemma pVertIdx_pVert (i : Fin 10) : pVertIdx (pVert i) = i := by
  fin_cases i <;> decide

/-- Neighbor triples of the `10` vertices of `petersenGraph` in `Fin 10`. -/
private def pNbrs : Fin 10 → Fin 10 × Fin 10 × Fin 10
  | 0 => (7, 8, 9) | 1 => (5, 6, 9) | 2 => (4, 6, 8) | 3 => (4, 5, 7)
  | 4 => (2, 3, 9) | 5 => (1, 3, 8) | 6 => (1, 2, 7) | 7 => (0, 3, 6)
  | 8 => (0, 2, 5) | 9 => (0, 1, 4)

/-- Endpoints (in `Fin 10`) of the `15` edges of `petersenGraph`. -/
private def pEdgeEnds : Fin 15 → Fin 10 × Fin 10
  | 0  => (0, 7) | 1  => (0, 8) | 2  => (0, 9)
  | 3  => (1, 5) | 4  => (1, 6) | 5  => (1, 9)
  | 6  => (2, 4) | 7  => (2, 6) | 8  => (2, 8)
  | 9  => (3, 4) | 10 => (3, 5) | 11 => (3, 7)
  | 12 => (4, 9) | 13 => (5, 8) | 14 => (6, 7)

/-- O(1) symmetric edge index lookup from two `Fin 10` vertex indices. -/
private def pEdgeOfPairOpt (u v : Fin 10) : Option (Fin 15) :=
  match u.val, v.val with
  | 0, 7 | 7, 0 => some 0  | 0, 8 | 8, 0 => some 1  | 0, 9 | 9, 0 => some 2
  | 1, 5 | 5, 1 => some 3  | 1, 6 | 6, 1 => some 4  | 1, 9 | 9, 1 => some 5
  | 2, 4 | 4, 2 => some 6  | 2, 6 | 6, 2 => some 7  | 2, 8 | 8, 2 => some 8
  | 3, 4 | 4, 3 => some 9  | 3, 5 | 5, 3 => some 10 | 3, 7 | 7, 3 => some 11
  | 4, 9 | 9, 4 => some 12 | 5, 8 | 8, 5 => some 13 | 6, 7 | 7, 6 => some 14
  | _, _ => none

/-- Total symmetric edge index lookup from two `Fin 10` vertex indices. -/
private def pEdgeOfPair (u v : Fin 10) : Fin 15 :=
  (pEdgeOfPairOpt u v).getD 0

private lemma pEdgeOfPair_symm (u v : Fin 10) : pEdgeOfPair u v = pEdgeOfPair v u := by
  fin_cases u <;> fin_cases v <;> decide

/-- The `15` edges of `petersenGraph` as elements of `Sym2 PetersenVertex`. -/
private def pEdge (e : Fin 15) : Sym2 PetersenVertex :=
  let (u, v) := pEdgeEnds e
  s(pVert u, pVert v)

/-- Fast left inverse to `pEdge` on edges of `petersenGraph`. -/
private def pEdgeIdx : Sym2 PetersenVertex → Fin 15 :=
  Sym2.lift ⟨fun s t => pEdgeOfPair (pVertIdx s) (pVertIdx t),
    fun s t => pEdgeOfPair_symm (pVertIdx s) (pVertIdx t)⟩

private lemma pEdgeIdx_pEdge (k : Fin 15) : pEdgeIdx (pEdge k) = k := by
  fin_cases k <;> decide

/-- The `3` edges (in `Fin 15`) incident to each vertex `w : Fin 10` of `petersenGraph`. -/
private def pIncTriple : Fin 10 → Fin 15 × Fin 15 × Fin 15
  | 0 => (0, 1, 2)   | 1 => (3, 4, 5)   | 2 => (6, 7, 8)
  | 3 => (9, 10, 11) | 4 => (6, 9, 12)  | 5 => (3, 10, 13)
  | 6 => (4, 7, 14)  | 7 => (0, 11, 14) | 8 => (1, 8, 13)
  | 9 => (2, 5, 12)

private lemma incidenceFinset_eq_triple {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {v a b c : W}
    (hnb : G.neighborFinset v = {a, b, c}) :
    G.incidenceFinset v = {s(v, a), s(v, b), s(v, c)} := by
  have hadj (u : W) : G.Adj v u ↔ u = a ∨ u = b ∨ u = c := by
    rw [← SimpleGraph.mem_neighborFinset, hnb]
    simp [Finset.mem_insert, Finset.mem_singleton]
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_incidenceFinset]
    change (G.Adj x y ∧ v ∈ s(x, y)) ↔ s(x, y) ∈ ({s(v, a), s(v, b), s(v, c)} : Finset (Sym2 W))
    simp only [Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨hxy, rfl | rfl⟩
      · rcases (hadj y).mp hxy with rfl | rfl | rfl <;> simp
      · rcases (hadj x).mp hxy.symm with rfl | rfl | rfl <;> simp
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · exact ⟨(hadj _).mpr (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨((hadj _).mpr (Or.inl rfl)).symm, Or.inr rfl⟩
      · exact ⟨(hadj _).mpr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
      · exact ⟨((hadj _).mpr (Or.inr (Or.inl rfl))).symm, Or.inr rfl⟩
      · exact ⟨(hadj _).mpr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
      · exact ⟨((hadj _).mpr (Or.inr (Or.inr rfl))).symm, Or.inr rfl⟩

private lemma petersenGraph_adj_pVert (u v : Fin 10) :
    petersenGraph.Adj (pVert u) (pVert v) ↔
      let (a, b, c) := pNbrs u
      v = a ∨ v = b ∨ v = c := by
  fin_cases u <;> fin_cases v <;> decide

private lemma petersen_neighborFinset_eq (w : Fin 10) :
    petersenGraph.neighborFinset (pVert w) =
      let (a, b, c) := pNbrs w
      {pVert a, pVert b, pVert c} := by
  ext t
  rw [← pVert_pVertIdx t, SimpleGraph.mem_neighborFinset, petersenGraph_adj_pVert]
  rcases pNbrs w with ⟨a, b, c⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h) <;> simp [h]
  · rintro (h | h | h)
    · left; simpa [pVertIdx_pVert] using congrArg pVertIdx h
    · right; left; simpa [pVertIdx_pVert] using congrArg pVertIdx h
    · right; right; simpa [pVertIdx_pVert] using congrArg pVertIdx h

private lemma petersen_incidenceFinset_eq (w : Fin 10) :
    petersenGraph.incidenceFinset (pVert w) =
      let (a, b, c) := pIncTriple w
      {pEdge a, pEdge b, pEdge c} := by
  have hnb := petersen_neighborFinset_eq w
  fin_cases w <;>
    simpa [pNbrs, pIncTriple, pEdge, pEdgeEnds, Sym2.eq_swap] using
      incidenceFinset_eq_triple petersenGraph hnb

/-- All `6` ordered triples of the `3` edges incident to `w : Fin 10`. -/
private def pStarsAt (w : Fin 10) : List (Fin 15 × Fin 15 × Fin 15) :=
  let (a, b, c) := pIncTriple w
  [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)]

/-- The `2` other edges incident to `w` besides `e`. -/
private def pOtherTwo (w : Fin 10) (e : Fin 15) : Fin 15 × Fin 15 :=
  let (a, b, c) := pIncTriple w
  if e == a then (b, c) else if e == b then (a, c) else (a, b)

/-- The remaining edge incident to `w` besides distinct edges `a` and `b`. -/
private def pOtherOne (w : Fin 10) (a b : Fin 15) : Fin 15 :=
  let (x, y, z) := pIncTriple w
  if x != a && x != b then x else if y != a && y != b then y else z

/-- The `4` ordered pairs `(b, c)` completing `e` to a star in `petersenGraph`. -/
private def pEdgeExt (e : Fin 15) : List (Fin 15 × Fin 15) :=
  let (u, v) := pEdgeEnds e
  let (u1, u2) := pOtherTwo u e
  let (v1, v2) := pOtherTwo v e
  [(u1, u2), (u2, u1), (v1, v2), (v2, v1)]

/-- O(1) unique third edge at the common endpoint of two distinct adjacent edges of `petersenGraph`. -/
private def pPairThird (a b : Fin 15) : Option (Fin 15) :=
  if a == b then none
  else
    let (u1, v1) := pEdgeEnds a
    let (u2, v2) := pEdgeEnds b
    if u1 == u2 || u1 == v2 then some (pOtherOne u1 a b)
    else if v1 == u2 || v1 == v2 then some (pOtherOne v1 a b)
    else none

/-- The unique missing element of `Fin 5` for an edge of `K(5, 2)`. -/
private def pColor : Fin 15 → Fin 5
  | 0  => 4 | 1  => 3 | 2  => 2
  | 3  => 4 | 4  => 3 | 5  => 1
  | 6  => 4 | 7  => 2 | 8  => 1
  | 9  => 3 | 10 => 2 | 11 => 1
  | 12 => 0 | 13 => 0 | 14 => 0

/-- O(1) unique edge of `petersenGraph` sharing endpoints with both `o1` and `o2` at distance `1`. -/
private def pBridge (o1 o2 : Fin 15) : Option (Fin 15) :=
  let (u1, v1) := pEdgeEnds o1
  let (u2, v2) := pEdgeEnds o2
  match pEdgeOfPairOpt u1 u2 with
  | some x => some x
  | none =>
    match pEdgeOfPairOpt u1 v2 with
    | some x => some x
    | none =>
      match pEdgeOfPairOpt v1 u2 with
      | some x => some x
      | none => pEdgeOfPairOpt v1 v2

/-- Exact set of input pairs `(i1, i2)` achievable by the 4-pole `W` for outputs `(o1, o2)`. -/
private def wFrom (o1 o2 : Fin 15) : List (Fin 15 × Fin 15) :=
  if o1 == o2 then [(o1, o2)]
  else if pColor o1 == pColor o2 then []
  else if (pPairThird o1 o2).isSome then [(o1, o2)]
  else
    match pBridge o1 o2 with
    | none => []
    | some x =>
      match pPairThird x o1, pPairThird x o2 with
      | some y, some z => [(o1, o2), (y, z)]
      | _, _ => []

private lemma pStarsAt_mem_edgeExt {w : Fin 10} {a b c : Fin 15}
    (h : (a, b, c) ∈ pStarsAt w) :
    (b, c) ∈ pEdgeExt a ∧ (c, b) ∈ pEdgeExt a ∧
    (a, c) ∈ pEdgeExt b ∧ (c, a) ∈ pEdgeExt b ∧
    (a, b) ∈ pEdgeExt c ∧ (b, a) ∈ pEdgeExt c := by
  have hall : (List.finRange 10).all fun w => (pStarsAt w).all fun (a, b, c) =>
      decide ((b, c) ∈ pEdgeExt a ∧ (c, b) ∈ pEdgeExt a ∧
        (a, c) ∈ pEdgeExt b ∧ (c, a) ∈ pEdgeExt b ∧
        (a, b) ∈ pEdgeExt c ∧ (b, a) ∈ pEdgeExt c) := by decide
  rw [List.all_eq_true] at hall
  have hw := hall w (List.mem_finRange w)
  rw [List.all_eq_true] at hw
  exact of_decide_eq_true (hw (a, b, c) h)

private lemma pStarsAt_pairThird {w : Fin 10} {a b c : Fin 15}
    (h : (a, b, c) ∈ pStarsAt w) :
    pPairThird a b = some c ∧ pPairThird b a = some c ∧
    pPairThird a c = some b ∧ pPairThird c a = some b ∧
    pPairThird b c = some a ∧ pPairThird c b = some a := by
  have hall : (List.finRange 10).all fun w => (pStarsAt w).all fun (a, b, c) =>
      decide (pPairThird a b = some c ∧ pPairThird b a = some c ∧
        pPairThird a c = some b ∧ pPairThird c a = some b ∧
        pPairThird b c = some a ∧ pPairThird c b = some a) := by decide
  rw [List.all_eq_true] at hall
  have hw := hall w (List.mem_finRange w)
  rw [List.all_eq_true] at hw
  exact of_decide_eq_true (hw (a, b, c) h)

private lemma pStarsAt_rot {w : Fin 10} {a b c : Fin 15}
    (h : (a, b, c) ∈ pStarsAt w) :
    (b, c, a) ∈ pStarsAt w := by
  simp only [pStarsAt, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp

private lemma wFrom_symm {a b c d : Fin 15} (h : (a, b) ∈ wFrom c d) :
    (c, d) ∈ wFrom a b := by
  have hall : (List.finRange 15).all fun x => (List.finRange 15).all fun y =>
      (wFrom x y).all fun p => decide ((x, y) ∈ wFrom p.1 p.2) := by decide
  rw [List.all_eq_true] at hall
  have h1 := hall c (List.mem_finRange c)
  rw [List.all_eq_true] at h1
  have h2 := h1 d (List.mem_finRange d)
  rw [List.all_eq_true] at h2
  exact of_decide_eq_true (h2 (a, b) h)

/-- Exhaustive check of the 4-pole `W` for a fixed Petersen image `w4` of internal vertex `4`. -/
private def checkWAt (w4 : Fin 10) : Bool :=
  (pStarsAt w4).all fun (e24, e34, e47) =>
    (pEdgeExt e47).all fun (e07, e17) =>
      (pEdgeExt e17).all fun (e16, i2) =>
        (pEdgeExt e16).all fun (e26, e56) =>
          match pPairThird e24 e26 with
          | none => true
          | some o1 =>
            (pEdgeExt e56).all fun (e05, e35) =>
              match pPairThird e07 e05, pPairThird e34 e35 with
              | some i1, some o2 => decide ((i1, i2) ∈ wFrom o1 o2)
              | _, _ => true

private lemma checkWAt_eq_true (w4 : Fin 10) : checkWAt w4 = true := by
  fin_cases w4 <;> decide

/-- Multipole lemma for the 4-pole `W`: any valid star assignment on its `8` vertices forces
`(i1, i2) ∈ wFrom o1 o2`. -/
private lemma w_pole_spec
    {i1 i2 o1 o2 e05 e07 e16 e17 e24 e26 e34 e35 e47 e56 : Fin 15}
    (h0 : ∃ w, (e05, e07, i1) ∈ pStarsAt w)
    (h1 : ∃ w, (e16, e17, i2) ∈ pStarsAt w)
    (h2 : ∃ w, (e24, e26, o1) ∈ pStarsAt w)
    (h3 : ∃ w, (e34, e35, o2) ∈ pStarsAt w)
    (h4 : ∃ w, (e24, e34, e47) ∈ pStarsAt w)
    (h5 : ∃ w, (e05, e35, e56) ∈ pStarsAt w)
    (h6 : ∃ w, (e16, e26, e56) ∈ pStarsAt w)
    (h7 : ∃ w, (e07, e17, e47) ∈ pStarsAt w) :
    (i1, i2) ∈ wFrom o1 o2 := by
  rcases h0 with ⟨w0, hw0⟩
  rcases h1 with ⟨w1, hw1⟩
  rcases h2 with ⟨w2, hw2⟩
  rcases h3 with ⟨w3, hw3⟩
  rcases h4 with ⟨w4, hw4⟩
  rcases h5 with ⟨w5, hw5⟩
  rcases h6 with ⟨w6, hw6⟩
  rcases h7 with ⟨w7, hw7⟩
  have hchk := checkWAt_eq_true w4
  simp only [checkWAt, List.all_eq_true] at hchk
  have s1 := hchk (e24, e34, e47) hw4 (e07, e17) (pStarsAt_mem_edgeExt hw7).2.2.2.2.1
    (e16, i2) (pStarsAt_mem_edgeExt hw1).2.2.1 (e26, e56) (pStarsAt_mem_edgeExt hw6).1
  dsimp only at s1
  rw [(pStarsAt_pairThird hw2).1] at s1
  dsimp only at s1
  rw [List.all_eq_true] at s1
  have s2 := s1 (e05, e35) (pStarsAt_mem_edgeExt hw5).2.2.2.2.1
  dsimp only at s2
  rw [(pStarsAt_pairThird hw0).2.1, (pStarsAt_pairThird hw3).1] at s2
  exact of_decide_eq_true s2

/-- Canonical sorted pair of two Petersen edge indices. -/
private def normPair (a b : Fin 15) : Fin 15 × Fin 15 :=
  if a ≤ b then (a, b) else (b, a)

/-- All deduplicated `(R, B)` multiset-pair transitions of the 5-pole `F` for green edge `g`. -/
private def fPairs (g : Fin 15) : List ((Fin 15 × Fin 15) × (Fin 15 × Fin 15)) :=
  ((pEdgeExt g).flatMap fun (eRT, eRB) =>
    (List.finRange 15).flatMap fun eL =>
      (wFrom eRT eL).flatMap fun (r1, b1) =>
        (wFrom eL eRB).map fun (b2, r2) =>
          (normPair r1 r2, normPair b1 b2)).eraseDups

/-- Check that `f1 → f2 → f3 → f1` has no closed 3-cycle of red/blue edge pairs. -/
private def noCycle3
    (f1 f2 f3 : List ((Fin 15 × Fin 15) × (Fin 15 × Fin 15))) : Bool :=
  f1.all fun (R1, B1) =>
    f2.all fun (R2, B2) =>
      if R2 == B1 then
        f3.all fun (R3, B3) => !(R3 == B2 && B3 == R1)
      else true

/-- Check that no star ordering at central vertex image `w : Fin 10` admits a global coloring. -/
private def checkGAt (w : Fin 10) : Bool :=
  let (a, b, c) := pIncTriple w
  let fa := fPairs a
  let fb := fPairs b
  let fc := fPairs c
  noCycle3 fa fb fc && noCycle3 fa fc fb &&
  noCycle3 fb fa fc && noCycle3 fb fc fa &&
  noCycle3 fc fa fb && noCycle3 fc fb fa

private lemma checkGAt_0 : checkGAt 0 = true := by decide
private lemma checkGAt_1 : checkGAt 1 = true := by decide
private lemma checkGAt_2 : checkGAt 2 = true := by decide
private lemma checkGAt_3 : checkGAt 3 = true := by decide
private lemma checkGAt_4 : checkGAt 4 = true := by decide
private lemma checkGAt_5 : checkGAt 5 = true := by decide
private lemma checkGAt_6 : checkGAt 6 = true := by decide
private lemma checkGAt_7 : checkGAt 7 = true := by decide
private lemma checkGAt_8 : checkGAt 8 = true := by decide
private lemma checkGAt_9 : checkGAt 9 = true := by decide

private lemma checkGAt_eq_true (w : Fin 10) : checkGAt w = true := by
  fin_cases w
  · exact checkGAt_0
  · exact checkGAt_1
  · exact checkGAt_2
  · exact checkGAt_3
  · exact checkGAt_4
  · exact checkGAt_5
  · exact checkGAt_6
  · exact checkGAt_7
  · exact checkGAt_8
  · exact checkGAt_9

private lemma noCycle3_of_mem_pStarsAt {w : Fin 10} {g1 g2 g3 : Fin 15}
    (hg : (g1, g2, g3) ∈ pStarsAt w) :
    noCycle3 (fPairs g1) (fPairs g2) (fPairs g3) = true := by
  have hchk := checkGAt_eq_true w
  simp only [checkGAt, Bool.and_eq_true] at hchk
  simp only [pStarsAt, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
  rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hchk.1.1.1.1.1
  · exact hchk.1.1.1.1.2
  · exact hchk.1.1.1.2
  · exact hchk.1.1.2
  · exact hchk.1.2
  · exact hchk.2

/-- Exact neighbor triples of the 52-vertex bridgeless cubic counterexample `G`. -/
private def counterNbrs (v : Fin 52) : Fin 52 × Fin 52 × Fin 52 :=
  match v.val with
  | 0  => (5, 7, 35)   | 1  => (6, 7, 17)   | 2  => (4, 6, 16)   | 3  => (4, 5, 8)
  | 4  => (2, 3, 7)    | 5  => (0, 3, 6)    | 6  => (1, 2, 5)    | 7  => (0, 1, 4)
  | 8  => (3, 13, 15)  | 9  => (14, 15, 16) | 10 => (12, 14, 28) | 11 => (12, 13, 44)
  | 12 => (10, 11, 15) | 13 => (8, 11, 14)  | 14 => (9, 10, 13)  | 15 => (8, 9, 12)
  | 16 => (2, 9, 51)
  | 17 => (1, 22, 24)  | 18 => (23, 24, 34) | 19 => (21, 23, 33) | 20 => (21, 22, 25)
  | 21 => (19, 20, 24) | 22 => (17, 20, 23) | 23 => (18, 19, 22) | 24 => (17, 18, 21)
  | 25 => (20, 30, 32) | 26 => (31, 32, 33) | 27 => (29, 31, 45) | 28 => (10, 29, 30)
  | 29 => (27, 28, 32) | 30 => (25, 28, 31) | 31 => (26, 27, 30) | 32 => (25, 26, 29)
  | 33 => (19, 26, 51)
  | 34 => (18, 39, 41) | 35 => (0, 40, 41)  | 36 => (38, 40, 50) | 37 => (38, 39, 42)
  | 38 => (36, 37, 41) | 39 => (34, 37, 40) | 40 => (35, 36, 39) | 41 => (34, 35, 38)
  | 42 => (37, 47, 49) | 43 => (48, 49, 50) | 44 => (11, 46, 48) | 45 => (27, 46, 47)
  | 46 => (44, 45, 49) | 47 => (42, 45, 48) | 48 => (43, 44, 47) | 49 => (42, 43, 46)
  | 50 => (36, 43, 51) | _  => (16, 33, 50)

/-- Boolean adjacency test for the 52-vertex counterexample graph. -/
private def counterAdj (u v : Fin 52) : Bool :=
  let (a, b, c) := counterNbrs u
  v == a || v == b || v == c

private lemma counterAdj_symm (u v : Fin 52) (h : counterAdj u v = true) :
    counterAdj v u = true := by
  have hall : (List.finRange 52).all fun x =>
      let (a, b, c) := counterNbrs x
      counterAdj a x && counterAdj b x && counterAdj c x := by decide
  rw [List.all_eq_true] at hall
  have hx := hall u (List.mem_finRange u)
  simp only [Bool.and_eq_true] at hx
  simp only [counterAdj, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl
  · exact hx.1.1
  · exact hx.1.2
  · exact hx.2

private lemma counterAdj_loopless : ∀ u : Fin 52, counterAdj u u = false := by
  decide

private lemma counterNbrs_distinct :
    ∀ u : Fin 52, let (a, b, c) := counterNbrs u; a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  decide

/-- The 52-vertex bridgeless cubic counterexample to Jaeger's Petersen colouring conjecture. -/
private def counterGraph : SimpleGraph (Fin 52) where
  Adj u v := counterAdj u v = true
  symm := ⟨fun u v h => counterAdj_symm u v h⟩
  loopless := ⟨fun u h => by simp [counterAdj_loopless u] at h⟩

private instance : DecidableRel counterGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (counterAdj u v = true))

private lemma counterGraph_neighborFinset (v : Fin 52) :
    counterGraph.neighborFinset v =
      let (a, b, c) := counterNbrs v
      {a, b, c} := by
  ext x
  rw [SimpleGraph.mem_neighborFinset]
  change counterAdj v x = true ↔ _
  simp only [counterAdj, Bool.or_eq_true, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma counterGraph_degree (v : Fin 52) : counterGraph.degree v = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, counterGraph_neighborFinset]
  have hd := counterNbrs_distinct v
  rcases h : counterNbrs v with ⟨a, b, c⟩
  rw [h] at hd
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hd.2.2]
  · simp [hd.1, hd.2.1]

private lemma counterGraph_incidenceFinset (v : Fin 52) :
    counterGraph.incidenceFinset v =
      let (a, b, c) := counterNbrs v
      {s(v, a), s(v, b), s(v, c)} := by
  have hnb := counterGraph_neighborFinset v
  rcases h : counterNbrs v with ⟨a, b, c⟩
  rw [h] at hnb
  exact incidenceFinset_eq_triple counterGraph hnb

/-- Three-fold rotational symmetry of `counterGraph`. -/
private def rot52 (v : Fin 52) : Fin 52 :=
  if h : v.val < 51 then ⟨(v.val + 17) % 51, by omega⟩ else 51

/-- The `26` sector-0 detour walks avoiding each sector-0 edge of `counterGraph`. -/
private def baseDetours : List (List (Fin 52)) :=
  [ [0, 7, 1, 6, 5], [0, 5, 3, 4, 7], [1, 7, 0, 5, 6], [1, 6, 2, 4, 7],
    [2, 6, 1, 7, 4], [2, 4, 3, 5, 6], [3, 5, 0, 7, 4], [3, 4, 2, 6, 5],
    [4, 2, 6, 1, 7], [5, 0, 7, 1, 6],
    [8, 15, 9, 14, 13], [8, 13, 11, 12, 15], [9, 15, 8, 13, 14], [9, 14, 10, 12, 15],
    [10, 14, 9, 15, 12], [10, 12, 11, 13, 14], [11, 13, 8, 15, 12], [11, 12, 10, 14, 13],
    [12, 10, 14, 9, 15], [13, 8, 15, 9, 14],
    [2, 4, 3, 8, 15, 9, 16], [3, 4, 2, 16, 9, 15, 8], [9, 15, 8, 3, 4, 2, 16],
    [1, 7, 0, 35, 41, 34, 18, 24, 17], [10, 12, 11, 44, 46, 45, 27, 29, 28],
    [16, 2, 4, 7, 0, 35, 40, 36, 50, 51] ]

/-- All `156` directed edge detours obtained by rotating and reversing `baseDetours`. -/
private def allDetours : List (List (Fin 52)) :=
  baseDetours.flatMap fun p =>
    let p1 := p.map rot52
    let p2 := p1.map rot52
    [p, p.reverse, p1, p1.reverse, p2, p2.reverse]

/-- Verify that `cur :: rest` is a walk in `counterGraph` ending at `v` and avoiding `s(u, v)`. -/
private def validDetourAux (u v : Fin 52) : Fin 52 → List (Fin 52) → Bool
  | cur, [] => cur == v
  | cur, next :: rest =>
    counterAdj cur next && !((cur == u && next == v) || (cur == v && next == u)) &&
      validDetourAux u v next rest

private lemma exists_walk_of_validDetourAux {u v cur : Fin 52} {rest : List (Fin 52)}
    (h : validDetourAux u v cur rest = true) :
    ∃ p : counterGraph.Walk cur v, s(u, v) ∉ p.edges := by
  induction rest generalizing cur with
  | nil =>
    simp only [validDetourAux, beq_iff_eq] at h
    subst h
    exact ⟨.nil, by simp⟩
  | cons next rest ih =>
    simp only [validDetourAux, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    rcases h with ⟨⟨hadj, hne⟩, hrest⟩
    obtain ⟨p, hp⟩ := ih hrest
    have hadj' : counterGraph.Adj cur next := hadj
    refine ⟨.cons hadj' p, ?_⟩
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨?_, hp⟩
    rw [Sym2.eq_iff]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hne.1.elim (fun hc => hc rfl) (fun hc => hc rfl)
    · exact hne.2.elim (fun hc => hc rfl) (fun hc => hc rfl)

/-- Check that every incident edge `(u, v)` of `counterGraph` has a certified detour walk. -/
private def allEdgesHaveDetour : Bool :=
  (List.finRange 52).all fun u =>
    let (a, b, c) := counterNbrs u
    let du := allDetours.filter fun l => match l with | x :: _ => x == u | [] => false
    let ok (v : Fin 52) : Bool :=
      du.any fun l => match l with | x :: rest => x == u && validDetourAux u v x rest | [] => false
    ok a && ok b && ok c

private lemma allEdgesHaveDetour_eq_true : allEdgesHaveDetour = true := by
  decide

private lemma counterGraph_isBridgeless : counterGraph.IsBridgeless := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges, not_forall]
    have hall := allEdgesHaveDetour_eq_true
    simp only [allEdgesHaveDetour, List.all_eq_true, Bool.and_eq_true] at hall
    have hu := hall u (List.mem_finRange u)
    have hadj : v = (counterNbrs u).1 ∨ v = (counterNbrs u).2.1 ∨ v = (counterNbrs u).2.2 := by
      simpa [counterGraph, counterAdj, Bool.or_eq_true, beq_iff_eq, or_assoc] using he
    have hex :
        (allDetours.filter fun l => match l with | x :: _ => x == u | [] => false).any
          (fun l => match l with | x :: rest => x == u && validDetourAux u v x rest | [] => false) =
        true := by
      rcases hadj with rfl | rfl | rfl
      · exact hu.1.1
      · exact hu.1.2
      · exact hu.2
    rw [List.any_eq_true] at hex
    rcases hex with ⟨l, _, hl⟩
    cases l with
    | nil => simp at hl
    | cons x rest =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hl
      rcases hl with ⟨rfl, hval⟩
      obtain ⟨p, hp⟩ := exists_walk_of_validDetourAux hval
      exact ⟨p, hp⟩

/-- Helper lemma extracting a star membership in `pStarsAt` from a `3`-element image equality. -/
private lemma mem_pStarsAt_of_triple_image
    {α : Type*} [DecidableEq α] {f : α → Sym2 PetersenVertex} {e1 e2 e3 : α} {w : Fin 10}
    (hne12 : e1 ≠ e2) (hne13 : e1 ≠ e3) (hne23 : e2 ≠ e3)
    (him : ({e1, e2, e3} : Finset α).image f =
      let (a, b, c) := pIncTriple w; {pEdge a, pEdge b, pEdge c})
    (hinj : Set.InjOn f ({e1, e2, e3} : Finset α)) :
    (pEdgeIdx (f e1), pEdgeIdx (f e2), pEdgeIdx (f e3)) ∈ pStarsAt w := by
  rcases hw : pIncTriple w with ⟨a, b, c⟩
  rw [hw] at him
  have hf12 : f e1 ≠ f e2 := fun h => hne12 (hinj (by simp) (by simp) h)
  have hf13 : f e1 ≠ f e3 := fun h => hne13 (hinj (by simp) (by simp) h)
  have hf23 : f e2 ≠ f e3 := fun h => hne23 (hinj (by simp) (by simp) h)
  have hmem (e : α) (he : e ∈ ({e1, e2, e3} : Finset α)) :
      f e = pEdge a ∨ f e = pEdge b ∨ f e = pEdge c := by
    have h1 : f e ∈ ({e1, e2, e3} : Finset α).image f := Finset.mem_image_of_mem f he
    rw [him] at h1
    simpa [Finset.mem_insert, Finset.mem_singleton] using h1
  have h1 := hmem e1 (by simp)
  have h2 := hmem e2 (by simp)
  have h3 := hmem e3 (by simp)
  simp only [pStarsAt, hw, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  · exact absurd (h1.trans h2.symm) hf12
  · exact absurd (h1.trans h2.symm) hf12
  · exact absurd (h1.trans h2.symm) hf12
  · exact absurd (h1.trans h3.symm) hf13
  · exact absurd (h2.trans h3.symm) hf23
  · left; simp [h1, h2, h3, pEdgeIdx_pEdge]
  · exact absurd (h1.trans h3.symm) hf13
  · right; left; simp [h1, h2, h3, pEdgeIdx_pEdge]
  · exact absurd (h2.trans h3.symm) hf23
  · exact absurd (h2.trans h3.symm) hf23
  · exact absurd (h1.trans h3.symm) hf13
  · right; right; left; simp [h1, h2, h3, pEdgeIdx_pEdge]
  · exact absurd (h1.trans h2.symm) hf12
  · exact absurd (h1.trans h2.symm) hf12
  · exact absurd (h1.trans h2.symm) hf12
  · right; right; right; left; simp [h1, h2, h3, pEdgeIdx_pEdge]
  · exact absurd (h1.trans h3.symm) hf13
  · exact absurd (h2.trans h3.symm) hf23
  · exact absurd (h2.trans h3.symm) hf23
  · right; right; right; right; left; simp [h1, h2, h3, pEdgeIdx_pEdge]
  · exact absurd (h1.trans h3.symm) hf13
  · right; right; right; right; right; simp [h1, h2, h3, pEdgeIdx_pEdge]
  · exact absurd (h2.trans h3.symm) hf23
  · exact absurd (h1.trans h3.symm) hf13
  · exact absurd (h1.trans h2.symm) hf12
  · exact absurd (h1.trans h2.symm) hf12
  · exact absurd (h1.trans h2.symm) hf12

/-- At every vertex `v` of `counterGraph`, any Petersen colouring induces a valid star in `Fin 15`. -/
private lemma counterGraph_star_at
    (φ : Sym2 (Fin 52) → Sym2 PetersenVertex) (hφ : IsPetersenColoring counterGraph φ)
    (v : Fin 52) :
    ∃ w : Fin 10,
      let (a, b, c) := counterNbrs v
      (pEdgeIdx (φ s(v, a)), pEdgeIdx (φ s(v, b)), pEdgeIdx (φ s(v, c))) ∈ pStarsAt w := by
  obtain ⟨w', him, hinj⟩ := hφ v
  rw [← pVert_pVertIdx w'] at him
  rw [counterGraph_incidenceFinset] at him hinj
  rw [petersen_incidenceFinset_eq] at him
  have hd := counterNbrs_distinct v
  rcases h : counterNbrs v with ⟨a, b, c⟩
  rw [h] at him hinj hd
  refine ⟨pVertIdx w', mem_pStarsAt_of_triple_image ?_ ?_ ?_ him hinj⟩
  · intro heq; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hab⟩ | ⟨hvb, hav⟩
    · exact hd.1 hab
    · exact hd.1 (hav.trans hvb)
  · intro heq; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hac⟩ | ⟨hvc, hav⟩
    · exact hd.2.1 hac
    · exact hd.2.1 (hav.trans hvc)
  · intro heq; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hbc⟩ | ⟨hvc, hbv⟩
    · exact hd.2.2 hbc
    · exact hd.2.2 (hbv.trans hvc)

/-- Multipole lemma for each of the three 5-poles `F` inside `counterGraph`. -/
private lemma f_pole_spec
    {c : Sym2 (Fin 52) → Fin 15}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 r1v b1v b2v r2v zv : Fin 52}
    (h0  : ∃ w, (c s(v0, v5), c s(v0, v7), c s(v0, r1v)) ∈ pStarsAt w)
    (h1  : ∃ w, (c s(v1, v6), c s(v1, v7), c s(v1, b1v)) ∈ pStarsAt w)
    (h2  : ∃ w, (c s(v2, v4), c s(v2, v6), c s(v2, v16)) ∈ pStarsAt w)
    (h3  : ∃ w, (c s(v3, v4), c s(v3, v5), c s(v3, v8)) ∈ pStarsAt w)
    (h4  : ∃ w, (c s(v4, v2), c s(v4, v3), c s(v4, v7)) ∈ pStarsAt w)
    (h5  : ∃ w, (c s(v5, v0), c s(v5, v3), c s(v5, v6)) ∈ pStarsAt w)
    (h6  : ∃ w, (c s(v6, v1), c s(v6, v2), c s(v6, v5)) ∈ pStarsAt w)
    (h7  : ∃ w, (c s(v7, v0), c s(v7, v1), c s(v7, v4)) ∈ pStarsAt w)
    (h8  : ∃ w, (c s(v8, v3), c s(v8, v13), c s(v8, v15)) ∈ pStarsAt w)
    (h9  : ∃ w, (c s(v9, v14), c s(v9, v15), c s(v9, v16)) ∈ pStarsAt w)
    (h10 : ∃ w, (c s(v10, v12), c s(v10, v14), c s(v10, b2v)) ∈ pStarsAt w)
    (h11 : ∃ w, (c s(v11, v12), c s(v11, v13), c s(v11, r2v)) ∈ pStarsAt w)
    (h12 : ∃ w, (c s(v12, v10), c s(v12, v11), c s(v12, v15)) ∈ pStarsAt w)
    (h13 : ∃ w, (c s(v13, v8), c s(v13, v11), c s(v13, v14)) ∈ pStarsAt w)
    (h14 : ∃ w, (c s(v14, v9), c s(v14, v10), c s(v14, v13)) ∈ pStarsAt w)
    (h15 : ∃ w, (c s(v15, v8), c s(v15, v9), c s(v15, v12)) ∈ pStarsAt w)
    (h16 : ∃ w, (c s(v16, v2), c s(v16, v9), c s(v16, zv)) ∈ pStarsAt w) :
    (normPair (c s(v0, r1v)) (c s(v11, r2v)),
     normPair (c s(v1, b1v)) (c s(v10, b2v))) ∈ fPairs (c s(v16, zv)) := by
  have htop : (c s(v0, r1v), c s(v1, b1v)) ∈ wFrom (c s(v2, v16)) (c s(v3, v8)) := by
    apply w_pole_spec h0 h1 h2 h3
    · simpa only [Sym2.eq_swap] using h4
    · simpa only [Sym2.eq_swap] using h5
    · simpa only [Sym2.eq_swap] using h6
    · simpa only [Sym2.eq_swap] using h7
  have h8' : ∃ w, (c s(v8, v13), c s(v8, v15), c s(v8, v3)) ∈ pStarsAt w := by
    rcases h8 with ⟨w, hw⟩; exact ⟨w, pStarsAt_rot hw⟩
  have hbot0 : (c s(v8, v3), c s(v9, v16)) ∈ wFrom (c s(v10, b2v)) (c s(v11, r2v)) := by
    apply w_pole_spec h8' h9 h10 h11
    · simpa only [Sym2.eq_swap] using h12
    · simpa only [Sym2.eq_swap] using h13
    · simpa only [Sym2.eq_swap] using h14
    · simpa only [Sym2.eq_swap] using h15
  have hbot : (c s(v10, b2v), c s(v11, r2v)) ∈ wFrom (c s(v3, v8)) (c s(v9, v16)) := by
    rw [Sym2.eq_swap (a := v3) (b := v8)]
    exact wFrom_symm hbot0
  rcases h16 with ⟨w16, hw16⟩
  have hext : (c s(v2, v16), c s(v9, v16)) ∈ pEdgeExt (c s(v16, zv)) := by
    rw [Sym2.eq_swap (a := v2) (b := v16), Sym2.eq_swap (a := v9) (b := v16)]
    exact (pStarsAt_mem_edgeExt hw16).2.2.2.2.1
  rw [fPairs, List.mem_eraseDups]
  refine List.mem_flatMap.mpr ⟨(c s(v2, v16), c s(v9, v16)), hext, ?_⟩
  refine List.mem_flatMap.mpr ⟨c s(v3, v8), List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨(c s(v0, r1v), c s(v1, b1v)), htop, ?_⟩
  exact List.mem_map.mpr ⟨(c s(v10, b2v), c s(v11, r2v)), hbot, rfl⟩

/-- The 52-vertex graph `counterGraph` admits no Petersen colouring. -/
private lemma counterGraph_not_petersenColorable
    (φ : Sym2 (Fin 52) → Sym2 PetersenVertex) (hφ : IsPetersenColoring counterGraph φ) :
    False := by
  let c : Sym2 (Fin 52) → Fin 15 := fun e => pEdgeIdx (φ e)
  have hs := counterGraph_star_at φ hφ
  have hF0 :
      (normPair (c s(0, 35)) (c s(11, 44)), normPair (c s(1, 17)) (c s(10, 28))) ∈
        fPairs (c s(16, 51)) :=
    f_pole_spec (hs 0) (hs 1) (hs 2) (hs 3) (hs 4) (hs 5) (hs 6) (hs 7)
      (hs 8) (hs 9) (hs 10) (hs 11) (hs 12) (hs 13) (hs 14) (hs 15) (hs 16)
  have h17 : ∃ w, (c s(17, 22), c s(17, 24), c s(17, 1)) ∈ pStarsAt w := by
    rcases hs 17 with ⟨w, hw⟩; exact ⟨w, pStarsAt_rot hw⟩
  have h28 : ∃ w, (c s(28, 29), c s(28, 30), c s(28, 10)) ∈ pStarsAt w := by
    rcases hs 28 with ⟨w, hw⟩; exact ⟨w, pStarsAt_rot hw⟩
  have hF1 :
      (normPair (c s(17, 1)) (c s(28, 10)), normPair (c s(18, 34)) (c s(27, 45))) ∈
        fPairs (c s(33, 51)) :=
    f_pole_spec h17 (hs 18) (hs 19) (hs 20) (hs 21) (hs 22) (hs 23) (hs 24)
      (hs 25) (hs 26) (hs 27) h28 (hs 29) (hs 30) (hs 31) (hs 32) (hs 33)
  have h34 : ∃ w, (c s(34, 39), c s(34, 41), c s(34, 18)) ∈ pStarsAt w := by
    rcases hs 34 with ⟨w, hw⟩; exact ⟨w, pStarsAt_rot hw⟩
  have h35 : ∃ w, (c s(35, 40), c s(35, 41), c s(35, 0)) ∈ pStarsAt w := by
    rcases hs 35 with ⟨w, hw⟩; exact ⟨w, pStarsAt_rot hw⟩
  have h44 : ∃ w, (c s(44, 46), c s(44, 48), c s(44, 11)) ∈ pStarsAt w := by
    rcases hs 44 with ⟨w, hw⟩; exact ⟨w, pStarsAt_rot hw⟩
  have h45 : ∃ w, (c s(45, 46), c s(45, 47), c s(45, 27)) ∈ pStarsAt w := by
    rcases hs 45 with ⟨w, hw⟩; exact ⟨w, pStarsAt_rot hw⟩
  have hF2 :
      (normPair (c s(34, 18)) (c s(45, 27)), normPair (c s(35, 0)) (c s(44, 11))) ∈
        fPairs (c s(50, 51)) :=
    f_pole_spec h34 h35 (hs 36) (hs 37) (hs 38) (hs 39) (hs 40) (hs 41)
      (hs 42) (hs 43) h44 h45 (hs 46) (hs 47) (hs 48) (hs 49) (hs 50)
  rcases hs 51 with ⟨w51, hw51⟩
  have hnc := noCycle3_of_mem_pStarsAt hw51
  simp only [Sym2.eq_swap (a := (51 : Fin 52))] at hnc
  simp only [noCycle3, List.all_eq_true] at hnc
  have h1 := hnc _ hF0 _ hF1
  have heq1 :
      normPair (c s(17, 1)) (c s(28, 10)) = normPair (c s(1, 17)) (c s(10, 28)) := by
    rw [Sym2.eq_swap (a := (17 : Fin 52)), Sym2.eq_swap (a := (28 : Fin 52))]
  rw [heq1] at h1
  simp only [beq_self_eq_true, ↓reduceIte, List.all_eq_true] at h1
  have h2 := h1 _ hF2
  have heq2 :
      normPair (c s(34, 18)) (c s(45, 27)) = normPair (c s(18, 34)) (c s(27, 45)) := by
    rw [Sym2.eq_swap (a := (34 : Fin 52)), Sym2.eq_swap (a := (45 : Fin 52))]
  have heq3 :
      normPair (c s(35, 0)) (c s(44, 11)) = normPair (c s(0, 35)) (c s(11, 44)) := by
    rw [Sym2.eq_swap (a := (35 : Fin 52)), Sym2.eq_swap (a := (44 : Fin 52))]
  rw [heq2, heq3] at h2
  simp at h2

/--
**The Petersen colouring conjecture (Jaeger 1988).**

Every bridgeless cubic graph has a Petersen colouring: an edge colouring by the edges of the
Petersen graph such that the three edges at each vertex are mapped onto the three edges at
some vertex of the Petersen graph. Jaeger showed that this conjecture implies both the
Berge–Fulkerson conjecture and the cycle double cover conjecture.
-/
public theorem petersen_coloring_conjecture_proof :
    ¬ (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) → G.IsBridgeless →
      ∃ φ : Sym2 V → Sym2 PetersenVertex, IsPetersenColoring G φ) := by
  intro h
  obtain ⟨φ, hφ⟩ := h counterGraph counterGraph_degree counterGraph_isBridgeless
  exact counterGraph_not_petersenColorable φ hφ

end PetersenColoringConjecture
