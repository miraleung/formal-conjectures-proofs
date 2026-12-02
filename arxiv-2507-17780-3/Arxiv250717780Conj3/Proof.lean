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

/-!
# TxGraffiti Conjecture 3: independent domination versus saturation (regular)

*Reference:* [arxiv/2507.17780](https://arxiv.org/abs/2507.17780)
**In Reverie Together: Ten Years of Mathematical Discovery with a Machine
Collaborator** by *Randy Davila, Boris Brimkov, Ryan Pepper*

Conjecture 3 (open since 2020) asserts that for every $r$-regular graph $G$
(every vertex has degree $r \ge 1$),
$$i(G) \le \mu^*(G),$$
where $i(G)$ is the independent domination number and $\mu^*(G)$ the saturation
number (minimum size of a maximal matching).

This conjecture is **false**. We exhibit an explicit $50$-vertex cubic
($3$-regular) counterexample `counterexampleGraph` obtained by joining two
copies of a $24$-vertex $(3, 2)$-SAT gadget (`7` literal pairs and `10` clause
vertices) across a single bridge edge, with $\mu^*(G) \le 15$ and $i(G) \ge 16$.
Related $50$-vertex cubic counterexamples (even for the weaker inequality
$\gamma(G) \le \gamma_e(G)$) also appear in
[arXiv:2609.10783](https://arxiv.org/abs/2609.10783) (K. Afrasyab).
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

/-- A finite set of edges `M` is a *matching* of `G` if every element of `M` is
an edge of `G` and any two edges of `M` are equal or share no vertex. -/
def IsEdgeMatching (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ = e₂ ∨ ∀ v : α, ¬ (v ∈ e₁ ∧ v ∈ e₂)

instance (G : SimpleGraph α) [DecidableRel G.Adj] (M : Finset (Sym2 α)) :
    Decidable (G.IsEdgeMatching M) := by
  unfold IsEdgeMatching; infer_instance

/-- A matching `M` of `G` is *maximal* if no further edge of `G` can be added to
`M` while keeping the matching property. -/
def IsMaximalEdgeMatching (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  G.IsEdgeMatching M ∧
    ∀ e ∈ G.edgeSet, e ∉ M → ¬ G.IsEdgeMatching (insert e M)

instance (G : SimpleGraph α) [DecidableRel G.Adj] (M : Finset (Sym2 α)) :
    Decidable (G.IsMaximalEdgeMatching M) := by
  unfold IsMaximalEdgeMatching; infer_instance

/-- The *saturation number* `μ*(G)`: the minimum number of edges in a maximal matching of `G`. -/
noncomputable def saturationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ M : Finset (Sym2 α), G.IsMaximalEdgeMatching M ∧ M.card = n}

end SimpleGraph


open SimpleGraph

namespace Arxiv.«2507.17780»

/-- Incidence relation between the `10` clause vertices and `14` literal vertices
(paired as `(2j, 2j + 1)` for `j : Fin 7`) inside each half of the $50$-vertex
cubic counterexample. Clauses `0` and `1` have size $2$ (and attach to the
bridge endpoint on their side); clauses `2..9` have size $3$; each literal
appears in exactly two clauses. -/
def clauseHasLit (c : Fin 10) (l : Fin 14) : Bool :=
  match c.val with
  | 0 => l.val == 6 || l.val == 11
  | 1 => l.val == 12 || l.val == 7
  | 2 => l.val == 2 || l.val == 10 || l.val == 9
  | 3 => l.val == 5 || l.val == 11 || l.val == 7
  | 4 => l.val == 8 || l.val == 12 || l.val == 6
  | 5 => l.val == 9 || l.val == 3 || l.val == 1
  | 6 => l.val == 8 || l.val == 1 || l.val == 13
  | 7 => l.val == 0 || l.val == 3 || l.val == 4
  | 8 => l.val == 2 || l.val == 4 || l.val == 13
  | _ => l.val == 0 || l.val == 5 || l.val == 10

/-- Same-side adjacency on `Fin 25`: vertex `0` is the bridge endpoint
(adjacent to clauses `0` and `1`, i.e. indices `15` and `16`), vertices `1..14`
are the `7` matched literal pairs, and vertices `15..24` are the `10` clauses. -/
def adjSameSide (i j : Fin 25) : Bool :=
  if h1 : 1 ≤ i.val ∧ i.val < 15 then
    if h2 : 1 ≤ j.val ∧ j.val < 15 then
      (i.val - 1) / 2 == (j.val - 1) / 2 && i.val != j.val
    else if h2' : 15 ≤ j.val then
      clauseHasLit ⟨j.val - 15, by omega⟩ ⟨i.val - 1, by omega⟩
    else false
  else if h1' : 15 ≤ i.val then
    if h2 : 1 ≤ j.val ∧ j.val < 15 then
      clauseHasLit ⟨i.val - 15, by omega⟩ ⟨j.val - 1, by omega⟩
    else if j.val == 0 then
      i.val == 15 || i.val == 16
    else false
  else
    j.val == 15 || j.val == 16

/-- Boolean adjacency of the $50$-vertex cubic counterexample on `Bool × Fin 25`:
two identical $25$-vertex halves joined by the single bridge edge between
`(false, 0)` and `(true, 0)`. -/
def adjBool (u v : Bool × Fin 25) : Bool :=
  if u.1 == v.1 then adjSameSide u.2 v.2
  else u.2.val == 0 && v.2.val == 0

/-- The $50$-vertex $3$-regular counterexample to TxGraffiti Conjecture 3:
two symmetric $24$-vertex $(3, 2)$-SAT gadgets attached to the two endpoints
`(false, 0)` and `(true, 0)` of a single bridge edge. -/
def counterexampleGraph : SimpleGraph (Bool × Fin 25) where
  Adj u v := adjBool u v = true
  symm := ⟨fun u v h => by
    have hSameSymm : ∀ i j : Fin 25, adjSameSide i j = true → adjSameSide j i = true := by
      decide
    unfold adjBool at h ⊢
    by_cases hb : u.1 = v.1
    · simp only [hb, beq_self_eq_true, ↓reduceIte] at h ⊢
      exact hSameSymm u.2 v.2 h
    · have hb1 : (u.1 == v.1) = false := beq_false_of_ne hb
      have hb2 : (v.1 == u.1) = false := beq_false_of_ne (Ne.symm hb)
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
      exact ⟨h.2, h.1⟩⟩
  loopless := ⟨fun u h => by
    have hSameIrrefl : ∀ i : Fin 25, adjSameSide i i = false := by
      decide
    unfold adjBool at h
    simp only [beq_self_eq_true, ↓reduceIte] at h
    rw [hSameIrrefl u.2] at h
    exact Bool.false_ne_true h⟩

instance : DecidableRel counterexampleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (adjBool u v = true))

/- ### Private kernel-checked verification helpers -/

private def litC1 : Fin 14 → ℕ
  | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 7
  | ⟨5, _⟩ => 3 | ⟨6, _⟩ => 0 | ⟨7, _⟩ => 1 | ⟨8, _⟩ => 4 | ⟨9, _⟩ => 2
  | ⟨10, _⟩ => 2 | ⟨11, _⟩ => 0 | ⟨12, _⟩ => 1 | ⟨13, _⟩ => 6

private def litC2 : Fin 14 → ℕ
  | ⟨0, _⟩ => 9 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 8 | ⟨3, _⟩ => 7 | ⟨4, _⟩ => 8
  | ⟨5, _⟩ => 9 | ⟨6, _⟩ => 4 | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 6 | ⟨9, _⟩ => 5
  | ⟨10, _⟩ => 9 | ⟨11, _⟩ => 3 | ⟨12, _⟩ => 4 | ⟨13, _⟩ => 8

private def hitList (s : List Bool) (l : Fin 14) : Bool :=
  s.getD (litC1 l) false || s.getD (litC2 l) false

private def countTrue : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + countTrue bs

private def litCostList (s : List Bool) : ℕ :=
  (List.finRange 7).foldl (fun acc j =>
    acc + if hitList s ⟨2 * j.val, by omega⟩ && hitList s ⟨2 * j.val + 1, by omega⟩
          then 0 else 1) 0

private def clauseUndom (s : List Bool) (lits : List Bool) (c : Fin 10) : Bool :=
  !(s.getD c.val false) &&
    match c.val with
    | 0 => !(lits.getD 6 false) && !(lits.getD 11 false)
    | 1 => !(lits.getD 12 false) && !(lits.getD 7 false)
    | 2 => !(lits.getD 2 false) && !(lits.getD 10 false) && !(lits.getD 9 false)
    | 3 => !(lits.getD 5 false) && !(lits.getD 11 false) && !(lits.getD 7 false)
    | 4 => !(lits.getD 8 false) && !(lits.getD 12 false) && !(lits.getD 6 false)
    | 5 => !(lits.getD 9 false) && !(lits.getD 3 false) && !(lits.getD 1 false)
    | 6 => !(lits.getD 8 false) && !(lits.getD 1 false) && !(lits.getD 13 false)
    | 7 => !(lits.getD 0 false) && !(lits.getD 3 false) && !(lits.getD 4 false)
    | 8 => !(lits.getD 2 false) && !(lits.getD 4 false) && !(lits.getD 13 false)
    | _ => !(lits.getD 0 false) && !(lits.getD 5 false) && !(lits.getD 10 false)

private def hasUndomClause (s : List Bool) (skip01 : Bool) (lits : List Bool) : Bool :=
  (List.finRange 10).any fun c =>
    (!skip01 || 2 ≤ c.val) && clauseUndom s lits c

private def checkVars (s : List Bool) (skip01 : Bool) : (j : ℕ) → (hj : j ≤ 7) → List Bool → Bool
  | 0, _, lits => hasUndomClause s skip01 lits
  | j + 1, hj, lits =>
    let h0 := hitList s ⟨2 * j, by omega⟩
    let h1 := hitList s ⟨2 * j + 1, by omega⟩
    if h0 && h1 then
      checkVars s skip01 j (by omega) (false :: false :: lits)
    else if h0 then
      checkVars s skip01 j (by omega) (false :: true :: lits)
    else if h1 then
      checkVars s skip01 j (by omega) (true :: false :: lits)
    else
      checkVars s skip01 j (by omega) (true :: false :: lits) &&
      checkVars s skip01 j (by omega) (false :: true :: lits)

private def checkFixedS (skip01 : Bool) (limit : ℕ) (s : List Bool) : Bool :=
  decide (limit < countTrue s + litCostList s) || checkVars s skip01 7 (le_refl 7) []

private def forallBools : ℕ → List Bool → (List Bool → Bool) → Bool
  | 0, acc, f => f acc
  | n + 1, acc, f => forallBools n (false :: acc) f && forallBools n (true :: acc) f

private def checkNoIDS (skip01 : Bool) (limit : ℕ) : Bool :=
  if skip01 then
    forallBools 8 [] (fun s8 => checkFixedS true limit (false :: false :: s8))
  else
    forallBools 10 [] (fun s10 => checkFixedS false limit s10)

private def literalPairEdges : Finset (Sym2 (Bool × Fin 25)) :=
  (Finset.univ : Finset (Bool × Fin 7)).image fun ⟨b, j⟩ =>
    s((b, ⟨2 * j.val + 1, by omega⟩), (b, ⟨2 * j.val + 2, by omega⟩))

private def matchingEdges : Finset (Sym2 (Bool × Fin 25)) :=
  insert s((false, (0 : Fin 25)), (true, (0 : Fin 25))) literalPairEdges

private lemma counterexampleGraph_regular :
    ∀ v : Bool × Fin 25, counterexampleGraph.degree v = 3 := by
  have hDegSame : ∀ i : Fin 25,
      (Finset.univ.filter (fun j : Fin 25 => adjSameSide i j = true)).card +
        (if i.val = 0 then 1 else 0) = 3 := by
    decide
  rintro ⟨b, i⟩
  rw [SimpleGraph.degree]
  have htoFin : counterexampleGraph.neighborFinset (b, i) =
      Finset.univ.filter (counterexampleGraph.Adj (b, i)) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [htoFin]
  let emb : Fin 25 ↪ Bool × Fin 25 := ⟨fun j => (b, j), fun _ _ h => (Prod.mk.inj h).2⟩
  have hemb : ∀ j : Fin 25, emb j = (b, j) := fun _ => rfl
  have hfilt : (Finset.univ.filter (counterexampleGraph.Adj (b, i))) =
      ((Finset.univ.filter (fun j : Fin 25 => adjSameSide i j = true)).map emb) ∪
      (if i.val = 0 then {(!b, (0 : Fin 25))} else ∅) := by
    ext ⟨b', j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      hemb, Prod.mk.injEq]
    change adjBool (b, i) (b', j) = true ↔ _
    unfold adjBool
    by_cases hbb : b = b'
    · subst hbb
      simp only [beq_self_eq_true, ↓reduceIte]
      have hne : b ≠ !b := by cases b <;> decide
      split_ifs
      · simp [hne]
      · simp
    · have hbeq : (b == b') = false := beq_false_of_ne hbb
      have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
      subst hb'
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hi, hj⟩
        right
        rw [if_pos hi, Finset.mem_singleton]
        exact Prod.ext rfl (Fin.ext hj)
      · rintro (⟨_, _, h⟩ | h)
        · exact (hbb h.1).elim
        · split_ifs at h with hi
          · rw [Finset.mem_singleton] at h
            exact ⟨hi, congrArg (fun p : Bool × Fin 25 => p.2.val) h⟩
          · exact (Finset.notMem_empty _ h).elim
  have hdisj : Disjoint
      ((Finset.univ.filter (fun j : Fin 25 => adjSameSide i j = true)).map emb)
      (if i.val = 0 then {(!b, (0 : Fin 25))} else ∅) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, hemb] at hx1
    obtain ⟨j, _, rfl⟩ := hx1
    split_ifs at hx2 with hi
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hx2
      cases b <;> simp at hx2
    · exact Finset.notMem_empty _ hx2
  rw [hfilt, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  have hsing : (if i.val = 0 then ({(!b, (0 : Fin 25))} : Finset (Bool × Fin 25)) else ∅).card =
      if i.val = 0 then 1 else 0 := by
    split_ifs <;> simp
  rw [hsing]
  exact hDegSame i

private lemma counterexampleGraph_saturationNumber_le :
    counterexampleGraph.saturationNumber ≤ 15 := by
  have hPairAdj : ∀ j : Fin 7,
      adjSameSide ⟨2 * j.val + 1, by omega⟩ ⟨2 * j.val + 2, by omega⟩ = true := by
    decide
  have hMatchCard : matchingEdges.card ≤ 15 := by
    calc matchingEdges.card
        ≤ literalPairEdges.card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Bool × Fin 7)).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ = 15 := by simp
  have hMatchValid : counterexampleGraph.IsEdgeMatching matchingEdges := by
    refine ⟨?_, ?_⟩
    · intro e he
      unfold matchingEdges literalPairEdges at he
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at he
      rcases he with rfl | ⟨⟨b, j⟩, rfl⟩
      · rw [SimpleGraph.mem_edgeSet]
        change adjBool (false, 0) (true, 0) = true
        rfl
      · rw [SimpleGraph.mem_edgeSet]
        change adjBool (b, ⟨2 * j.val + 1, by omega⟩) (b, ⟨2 * j.val + 2, by omega⟩) = true
        unfold adjBool
        simp only [beq_self_eq_true, ↓reduceIte]
        exact hPairAdj j
    · intro e₁ he₁ e₂ he₂
      by_cases hEq : e₁ = e₂
      · exact Or.inl hEq
      · right
        intro v ⟨hv₁, hv₂⟩
        unfold matchingEdges literalPairEdges at he₁ he₂
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at he₁ he₂
        rcases he₁ with rfl | ⟨⟨b₁, j₁⟩, rfl⟩ <;> rcases he₂ with rfl | ⟨⟨b₂, j₂⟩, rfl⟩
        · exact hEq rfl
        · simp only [Sym2.mem_iff] at hv₁ hv₂
          rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;>
            (have := congrArg (fun p : Bool × Fin 25 => p.2.val) h; dsimp at this; omega)
        · simp only [Sym2.mem_iff] at hv₁ hv₂
          rcases hv₁ with h | h <;> rcases hv₂ with rfl | rfl <;>
            (have := congrArg (fun p : Bool × Fin 25 => p.2.val) h; dsimp at this; omega)
        · simp only [Sym2.mem_iff] at hv₁ hv₂
          have hb : b₁ = b₂ := by
            rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;>
              exact congrArg Prod.fst h
          have hj : j₁ = j₂ := by
            ext
            rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;>
              (have := congrArg (fun p : Bool × Fin 25 => p.2.val) h; dsimp at this; omega)
          subst hb; subst hj
          exact hEq rfl
  have hCovered : ∀ w : Bool × Fin 25, w.2.val < 15 → ∃ e' ∈ matchingEdges, w ∈ e' := by
    rintro ⟨b, k⟩ hk
    dsimp only at hk
    by_cases hk0 : k.val = 0
    · refine ⟨s((false, (0 : Fin 25)), (true, (0 : Fin 25))), ?_, ?_⟩
      · unfold matchingEdges; exact Finset.mem_insert_self _ _
      · have hk' : k = 0 := Fin.ext hk0
        subst hk'
        cases b <;> simp
    · let j : Fin 7 := ⟨(k.val - 1) / 2, by omega⟩
      refine ⟨s((b, ⟨2 * j.val + 1, by omega⟩), (b, ⟨2 * j.val + 2, by omega⟩)), ?_, ?_⟩
      · unfold matchingEdges literalPairEdges
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨(b, j), Finset.mem_univ _, rfl⟩
      · simp only [Sym2.mem_iff, Prod.mk.injEq, true_and, Fin.ext_iff]
        dsimp [j]
        omega
  have hMatchMax : counterexampleGraph.IsMaximalEdgeMatching matchingEdges := by
    refine ⟨hMatchValid, ?_⟩
    intro e he henot hIns
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : adjBool u v = true := by
        rw [SimpleGraph.mem_edgeSet] at he
        exact he
      have hlt : u.2.val < 15 ∨ v.2.val < 15 := by
        by_contra hge
        push Not at hge
        unfold adjBool at hadj
        split_ifs at hadj with hbb
        · unfold adjSameSide at hadj
          have h1 : ¬ (1 ≤ u.2.val ∧ u.2.val < 15) := by omega
          have h2 : ¬ (1 ≤ v.2.val ∧ v.2.val < 15) := by omega
          have hv0 : (v.2.val == 0) = false := by
            rw [beq_eq_false_iff_ne]; omega
          simp only [h1, ↓reduceDIte, hge.1, h2, hv0, Bool.false_eq_true, ↓reduceIte] at hadj
        · simp only [Bool.and_eq_true, beq_iff_eq] at hadj
          omega
      have hex : ∃ w, w ∈ s(u, v) ∧ ∃ e' ∈ matchingEdges, w ∈ e' := by
        rcases hlt with hu | hv
        · exact ⟨u, Sym2.mem_mk_left u v, hCovered u hu⟩
        · exact ⟨v, Sym2.mem_mk_right u v, hCovered v hv⟩
      obtain ⟨w, hw1, e', he', hw2⟩ := hex
      have hne : s(u, v) ≠ e' := fun h => henot (h ▸ he')
      rcases hIns.2 s(u, v) (Finset.mem_insert_self _ _) e'
        (Finset.mem_insert_of_mem he') with h | h
      · exact hne h
      · exact h w ⟨hw1, hw2⟩
  calc counterexampleGraph.saturationNumber
      ≤ matchingEdges.card := Nat.sInf_le ⟨matchingEdges, hMatchMax, rfl⟩
    _ ≤ 15 := hMatchCard

private lemma clauseUndom_spec (s lits : List Bool) (c : Fin 10)
    (hcu : clauseUndom s lits c = true) :
    s.getD c.val false = false ∧
      ∀ l : Fin 14, clauseHasLit c l = true → lits.getD l.val false = false := by
  unfold clauseUndom at hcu
  rw [Bool.and_eq_true, Bool.not_eq_true'] at hcu
  refine ⟨hcu.1, ?_⟩
  have hc := hcu.2
  intro l hcl
  rcases c with ⟨cv, hcv⟩
  interval_cases cv
  · simp only [clauseHasLit, Bool.or_eq_true, beq_iff_eq] at hcl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases hcl with h | h <;> rw [h] <;> first | exact hc.1 | exact hc.2
  · simp only [clauseHasLit, Bool.or_eq_true, beq_iff_eq] at hcl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases hcl with h | h <;> rw [h] <;> first | exact hc.1 | exact hc.2
  all_goals
    simp only [clauseHasLit, Bool.or_eq_true, beq_iff_eq] at hcl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases hcl with (h | h) | h <;> rw [h] <;> first | exact hc.1.1 | exact hc.1.2 | exact hc.2

private lemma forallBools_spec (n : ℕ) (acc : List Bool) (f : List Bool → Bool)
    (hf : forallBools n acc f = true) (bs : List Bool) (hlen : bs.length = n) :
    f (bs.reverse ++ acc) = true := by
  induction n generalizing acc bs with
  | zero =>
    cases bs with
    | nil => simpa [forallBools] using hf
    | cons _ _ => simp at hlen
  | succ n ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs' =>
      simp only [forallBools, Bool.and_eq_true] at hf
      have hlen' : bs'.length = n := by simpa using hlen
      have hrev : (b :: bs').reverse ++ acc = bs'.reverse ++ (b :: acc) := by simp
      rw [hrev]
      cases b
      · exact ih (false :: acc) hf.1 bs' hlen'
      · exact ih (true :: acc) hf.2 bs' hlen'

private lemma checkVars_spec (s : List Bool) (skip01 : Bool) (L : Fin 14 → Bool)
    (hL : ∀ j : Fin 7,
      let h0 := hitList s ⟨2 * j.val, by omega⟩
      let h1 := hitList s ⟨2 * j.val + 1, by omega⟩
      (h0 = true → L ⟨2 * j.val, by omega⟩ = false) ∧
      (h1 = true → L ⟨2 * j.val + 1, by omega⟩ = false) ∧
      (h0 = false → L ⟨2 * j.val, by omega⟩ = true ∨ L ⟨2 * j.val + 1, by omega⟩ = true) ∧
      (h1 = false → L ⟨2 * j.val + 1, by omega⟩ = true ∨ L ⟨2 * j.val, by omega⟩ = true) ∧
      ¬ (L ⟨2 * j.val, by omega⟩ = true ∧ L ⟨2 * j.val + 1, by omega⟩ = true))
    (j : ℕ) (hj : j ≤ 7) (tail : List Bool)
    (htail : ∀ (k : ℕ) (hk : 2 * j + k < 14), tail.getD k false = L ⟨2 * j + k, hk⟩)
    (hlen : tail.length = 14 - 2 * j)
    (hcv : checkVars s skip01 j hj tail = true) :
    hasUndomClause s skip01 (List.ofFn L) = true := by
  induction j generalizing tail with
  | zero =>
    have heq : tail = List.ofFn L := by
      apply List.ext_getElem
      · simpa using hlen
      · intro k hk1 _
        rw [List.getElem_ofFn]
        have h1 := htail k (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1] at h1
        simpa using h1
    simpa [checkVars, heq] using hcv
  | succ j ih =>
    have hj7 : j < 7 := by omega
    obtain ⟨hh0, hh1, hd0, hd1, hind⟩ := hL ⟨j, hj7⟩
    dsimp only at hh0 hh1 hd0 hd1 hind
    have hStep : ∀ (b0 b1 : Bool),
        L ⟨2 * j, by omega⟩ = b0 →
        L ⟨2 * j + 1, by omega⟩ = b1 →
        checkVars s skip01 j (by omega) (b0 :: b1 :: tail) = true →
        hasUndomClause s skip01 (List.ofFn L) = true := by
      intro b0 b1 hb0 hb1 hnext
      apply ih (by omega) (b0 :: b1 :: tail) _ _ hnext
      · intro k hk
        match k with
        | 0 => simpa using hb0.symm
        | 1 => simpa using hb1.symm
        | k' + 2 =>
          have hidx : 2 * (j + 1) + k' = 2 * j + (k' + 2) := by omega
          have h1 := htail k' (by omega)
          simpa [hidx] using h1
      · simp [hlen]; omega
    unfold checkVars at hcv
    dsimp only at hcv
    cases h0eq : hitList s ⟨2 * j, by omega⟩ <;>
      cases h1eq : hitList s ⟨2 * j + 1, by omega⟩ <;>
      simp only [h0eq, h1eq, Bool.and_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, Bool.and_eq_true] at hcv
    · have hcases : (L ⟨2 * j, by omega⟩ = true ∧ L ⟨2 * j + 1, by omega⟩ = false) ∨
          (L ⟨2 * j, by omega⟩ = false ∧ L ⟨2 * j + 1, by omega⟩ = true) := by
        cases hl0 : L ⟨2 * j, by omega⟩ <;> cases hl1 : L ⟨2 * j + 1, by omega⟩
        · rcases hd0 h0eq with h | h <;> simp_all
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact (hind ⟨hl0, hl1⟩).elim
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hStep true false h1 h2 hcv.1
      · exact hStep false true h1 h2 hcv.2
    · have hl1 : L ⟨2 * j + 1, by omega⟩ = false := hh1 h1eq
      have hl0 : L ⟨2 * j, by omega⟩ = true := by
        rcases hd0 h0eq with h | h
        · exact h
        · rw [hl1] at h; exact absurd h Bool.false_ne_true
      exact hStep true false hl0 hl1 hcv
    · have hl0 : L ⟨2 * j, by omega⟩ = false := hh0 h0eq
      have hl1 : L ⟨2 * j + 1, by omega⟩ = true := by
        rcases hd1 h1eq with h | h
        · exact h
        · rw [hl0] at h; exact absurd h Bool.false_ne_true
      exact hStep false true hl0 hl1 hcv
    · exact hStep false false (hh0 h0eq) (hh1 h1eq) hcv

private lemma counterexampleGraph_side_bound (D : Finset (Bool × Fin 25))
    (hIndep : counterexampleGraph.IsIndepSet (D : Set (Bool × Fin 25)))
    (hDom : counterexampleGraph.IsDominating (D : Set (Bool × Fin 25)))
    (b : Bool) :
    (if (b, (0 : Fin 25)) ∈ D then 7 else 8) ≤
      (D.filter (fun p => p.1 = b ∧ 1 ≤ p.2.val)).card := by
  have hCheckA : checkNoIDS false 7 = true := by decide
  have hCheckB : checkNoIDS true 6 = true := by decide
  have hClauseLitIff : ∀ (c : Fin 10) (l : Fin 14),
      clauseHasLit c l = true ↔ c.val = litC1 l ∨ c.val = litC2 l := by
    decide
  have hPairAdj : ∀ j : Fin 7,
      adjSameSide ⟨2 * j.val + 1, by omega⟩ ⟨2 * j.val + 2, by omega⟩ = true := by
    decide
  let S : Fin 10 → Bool := fun c => decide ((b, ⟨c.val + 15, by omega⟩) ∈ D)
  let L : Fin 14 → Bool := fun l => decide ((b, ⟨l.val + 1, by omega⟩) ∈ D)
  let sList : List Bool := List.ofFn S
  have hsGet : ∀ c : Fin 10, sList.getD c.val false = S c := by
    intro c
    dsimp only [sList]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact c.isLt),
      Option.getD_some, List.getElem_ofFn]
  have hHitSpec : ∀ l : Fin 14,
      hitList sList l = true ↔ ∃ c : Fin 10, clauseHasLit c l = true ∧ S c = true := by
    intro l
    have h1lt : litC1 l < 10 := by fin_cases l <;> decide
    have h2lt : litC2 l < 10 := by fin_cases l <;> decide
    unfold hitList
    rw [Bool.or_eq_true, hsGet ⟨litC1 l, h1lt⟩, hsGet ⟨litC2 l, h2lt⟩]
    constructor
    · rintro (h | h)
      · exact ⟨⟨litC1 l, h1lt⟩, (hClauseLitIff _ _).mpr (Or.inl rfl), h⟩
      · exact ⟨⟨litC2 l, h2lt⟩, (hClauseLitIff _ _).mpr (Or.inr rfl), h⟩
    · rintro ⟨c, hcl, hsc⟩
      rcases (hClauseLitIff c l).mp hcl with hc | hc
      · left; convert hsc using 2; exact Fin.ext hc.symm
      · right; convert hsc using 2; exact Fin.ext hc.symm
  have hLProps : ∀ j : Fin 7,
      let h0 := hitList sList ⟨2 * j.val, by omega⟩
      let h1 := hitList sList ⟨2 * j.val + 1, by omega⟩
      (h0 = true → L ⟨2 * j.val, by omega⟩ = false) ∧
      (h1 = true → L ⟨2 * j.val + 1, by omega⟩ = false) ∧
      (h0 = false → L ⟨2 * j.val, by omega⟩ = true ∨ L ⟨2 * j.val + 1, by omega⟩ = true) ∧
      (h1 = false → L ⟨2 * j.val + 1, by omega⟩ = true ∨ L ⟨2 * j.val, by omega⟩ = true) ∧
      ¬ (L ⟨2 * j.val, by omega⟩ = true ∧ L ⟨2 * j.val + 1, by omega⟩ = true) := by
    intro j
    have hLitNotIfHit : ∀ l : Fin 14, hitList sList l = true → L l = false := by
      intro l hhit
      obtain ⟨c, hcl, hsc⟩ := (hHitSpec l).mp hhit
      have hcD : (b, ⟨c.val + 15, by omega⟩) ∈ D := of_decide_eq_true hsc
      rw [Bool.eq_false_iff]
      intro hlT
      have hlD : (b, ⟨l.val + 1, by omega⟩) ∈ D := of_decide_eq_true hlT
      have hadj : counterexampleGraph.Adj (b, ⟨c.val + 15, by omega⟩)
          (b, ⟨l.val + 1, by omega⟩) := by
        change adjBool _ _ = true
        unfold adjBool adjSameSide
        simp only [beq_self_eq_true, ↓reduceIte]
        have h1 : ¬ (1 ≤ c.val + 15 ∧ c.val + 15 < 15) := by omega
        have h2 : 15 ≤ c.val + 15 := by omega
        have h3 : 1 ≤ l.val + 1 ∧ l.val + 1 < 15 := by omega
        rw [dif_neg h1, dif_pos h2, dif_pos h3]
        have hcEq : (⟨c.val + 15 - 15, by omega⟩ : Fin 10) = c := Fin.ext (Nat.add_sub_cancel _ 15)
        have hlEq : (⟨l.val + 1 - 1, by omega⟩ : Fin 14) = l := Fin.ext (Nat.add_sub_cancel _ 1)
        rw [hcEq, hlEq]
        exact hcl
      have hne : (b, (⟨c.val + 15, by omega⟩ : Fin 25)) ≠ (b, ⟨l.val + 1, by omega⟩) := by
        intro h; have := congrArg (fun p : Bool × Fin 25 => p.2.val) h; dsimp at this; omega
      exact hIndep hcD hlD hne hadj
    have hLitDom : ∀ l : Fin 14, hitList sList l = false →
        L l = true ∨
        L ⟨if l.val % 2 = 0 then l.val + 1 else l.val - 1, by split_ifs <;> omega⟩ = true := by
      intro l hnohit
      rcases hDom (b, ⟨l.val + 1, by omega⟩) with hin | ⟨⟨b', k⟩, hkD, hadj⟩
      · exact Or.inl (decide_eq_true hin)
      · have hadj' : adjBool (b, ⟨l.val + 1, by omega⟩) (b', k) = true := hadj
        unfold adjBool at hadj'
        have hbb : b = b' := by
          by_contra hne
          have hbeq : (b == b') = false := beq_false_of_ne hne
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hadj'
          omega
        subst hbb
        simp only [beq_self_eq_true, ↓reduceIte] at hadj'
        unfold adjSameSide at hadj'
        have hlrange : 1 ≤ l.val + 1 ∧ l.val + 1 < 15 := by omega
        rw [dif_pos hlrange] at hadj'
        by_cases hk1 : 1 ≤ k.val ∧ k.val < 15
        · rw [dif_pos hk1] at hadj'
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hadj'
          right
          apply decide_eq_true
          have hkEq :
              (⟨(if l.val % 2 = 0 then l.val + 1 else l.val - 1) + 1,
                by split_ifs <;> omega⟩ : Fin 25) = k :=
            Fin.ext (by dsimp; split_ifs <;> omega)
          rw [hkEq]
          exact hkD
        · by_cases hk2 : 15 ≤ k.val
          · rw [dif_neg hk1, dif_pos hk2] at hadj'
            have hlEq : (⟨l.val + 1 - 1, by omega⟩ : Fin 14) = l := Fin.ext (Nat.add_sub_cancel _ 1)
            rw [hlEq] at hadj'
            have hcl : clauseHasLit ⟨k.val - 15, by omega⟩ l = true := hadj'
            have hsc : S ⟨k.val - 15, by omega⟩ = true := by
              apply decide_eq_true
              have hkEq : (⟨k.val - 15 + 15, by omega⟩ : Fin 25) = k := Fin.ext (by dsimp; omega)
              rw [hkEq]; exact hkD
            have hhit : hitList sList l = true :=
              (hHitSpec l).mpr ⟨⟨k.val - 15, by omega⟩, hcl, hsc⟩
            rw [hnohit] at hhit
            exact absurd hhit Bool.false_ne_true
          · rw [dif_neg hk1, dif_neg hk2] at hadj'
            exact absurd hadj' Bool.false_ne_true
    refine ⟨hLitNotIfHit _, hLitNotIfHit _, ?_, ?_, ?_⟩
    · intro h0
      have hidx : (⟨if (2 * j.val) % 2 = 0 then 2 * j.val + 1 else 2 * j.val - 1,
          by split_ifs <;> omega⟩ : Fin 14) = ⟨2 * j.val + 1, by omega⟩ :=
        Fin.ext (by dsimp; split_ifs <;> omega)
      have h := hLitDom ⟨2 * j.val, by omega⟩ h0
      simpa [hidx] using h
    · intro h1
      have hidx : (⟨if (2 * j.val + 1) % 2 = 0 then (2 * j.val + 1) + 1 else (2 * j.val + 1) - 1,
          by split_ifs <;> omega⟩ : Fin 14) = ⟨2 * j.val, by omega⟩ :=
        Fin.ext (by dsimp; split_ifs <;> omega)
      have h := hLitDom ⟨2 * j.val + 1, by omega⟩ h1
      simpa [hidx] using h
    · rintro ⟨h0T, h1T⟩
      have h0D : (b, ⟨2 * j.val + 1, by omega⟩) ∈ D := of_decide_eq_true h0T
      have h1D : (b, ⟨2 * j.val + 2, by omega⟩) ∈ D := of_decide_eq_true h1T
      have hne : (b, (⟨2 * j.val + 1, by omega⟩ : Fin 25)) ≠ (b, ⟨2 * j.val + 2, by omega⟩) := by
        intro h; have := congrArg (fun p : Bool × Fin 25 => p.2.val) h; dsimp at this; omega
      have hadj : counterexampleGraph.Adj (b, ⟨2 * j.val + 1, by omega⟩)
          (b, ⟨2 * j.val + 2, by omega⟩) := by
        change adjBool _ _ = true
        unfold adjBool
        simp only [beq_self_eq_true, ↓reduceIte]
        exact hPairAdj j
      exact hIndep h0D h1D hne hadj
  have hCountS : countTrue sList = (Finset.univ.filter (fun c : Fin 10 => S c = true)).card := by
    have hfold : ∀ (l : List Bool), countTrue l = (l.map fun x => if x then 1 else 0).sum := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih => simp [countTrue, ih]
    rw [hfold, show sList = List.ofFn S from rfl, List.ofFn_eq_map, List.map_map]
    rw [Finset.card_filter, Fin.sum_univ_def]
    congr 1
  have hLitCard : litCostList sList = (Finset.univ.filter (fun l : Fin 14 => L l = true)).card := by
    have hpairCount : ∀ j : Fin 7,
        (if hitList sList ⟨2 * j.val, by omega⟩ && hitList sList ⟨2 * j.val + 1, by omega⟩
          then 0 else 1) =
        (if L ⟨2 * j.val, by omega⟩ = true then 1 else 0) +
        (if L ⟨2 * j.val + 1, by omega⟩ = true then 1 else 0) := by
      intro j
      obtain ⟨hh0, hh1, hd0, hd1, hind⟩ := hLProps j
      cases h0 : hitList sList ⟨2 * j.val, by omega⟩ <;>
        cases h1 : hitList sList ⟨2 * j.val + 1, by omega⟩
      · cases hl0 : L ⟨2 * j.val, by omega⟩ <;> cases hl1 : L ⟨2 * j.val + 1, by omega⟩
        · rcases hd0 h0 with h | h <;> simp_all
        · simp
        · simp
        · exact (hind ⟨hl0, hl1⟩).elim
      · have hl1 := hh1 h1
        have hl0 : L ⟨2 * j.val, by omega⟩ = true := by
          rcases hd0 h0 with h | h
          · exact h
          · rw [hl1] at h; exact absurd h Bool.false_ne_true
        simp [hl0, hl1]
      · have hl0 := hh0 h0
        have hl1 : L ⟨2 * j.val + 1, by omega⟩ = true := by
          rcases hd1 h1 with h | h
          · exact h
          · rw [hl0] at h; exact absurd h Bool.false_ne_true
        simp [hl0, hl1]
      · simp [hh0 h0, hh1 h1]
    have hfoldSum : ∀ (f : Fin 7 → ℕ) (xs : List (Fin 7)) (acc : ℕ),
        xs.foldl (fun a j => a + f j) acc = acc + (xs.map f).sum := by
      intro f xs
      induction xs with
      | nil => intro acc; simp
      | cons x xs ih => intro acc; simp [ih, Nat.add_assoc]
    unfold litCostList
    rw [hfoldSum, Nat.zero_add]
    have hsumEq :
        ((List.finRange 7).map fun j : Fin 7 =>
          if hitList sList ⟨2 * j.val, by omega⟩ && hitList sList ⟨2 * j.val + 1, by omega⟩
          then 0 else 1).sum =
        ∑ j : Fin 7,
          ((if L ⟨2 * j.val, by omega⟩ = true then 1 else 0) +
           (if L ⟨2 * j.val + 1, by omega⟩ = true then 1 else 0)) := by
      rw [← Fin.sum_univ_def]
      congr 1; funext j; exact hpairCount j
    rw [hsumEq, Finset.card_filter]
    have h14 : ∀ f : Fin 14 → ℕ,
        (∑ l : Fin 14, f l) =
        ∑ j : Fin 7, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
      intro f
      let e : Fin 7 × Bool ≃ Fin 14 :=
        { toFun := fun ⟨j, c⟩ => ⟨2 * j.val + if c then 1 else 0, by cases c <;> dsimp <;> omega⟩
          invFun := fun l => (⟨l.val / 2, by omega⟩, decide (l.val % 2 = 1))
          left_inv := fun ⟨j, c⟩ => by
            cases c
            · apply Prod.ext
              · apply Fin.ext; dsimp; omega
              · dsimp; exact decide_eq_false (by omega)
            · apply Prod.ext
              · apply Fin.ext; dsimp; omega
              · dsimp; exact decide_eq_true (by omega)
          right_inv := fun l => by
            apply Fin.ext; dsimp
            by_cases h : l.val % 2 = 1
            · rw [decide_eq_true h]; dsimp; omega
            · rw [decide_eq_false h]; dsimp; omega }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool, Nat.add_comm]
      rfl
    exact (h14 fun l => if L l = true then 1 else 0).symm
  have hSideCard : (D.filter (fun p => p.1 = b ∧ 1 ≤ p.2.val)).card =
      countTrue sList + litCostList sList := by
    rw [hCountS, hLitCard]
    let fL : Fin 14 ↪ Bool × Fin 25 :=
      ⟨fun l => (b, ⟨l.val + 1, by omega⟩), fun l1 l2 h => by
        ext; have := congrArg (fun p : Bool × Fin 25 => p.2.val) h; dsimp at this; omega⟩
    let fC : Fin 10 ↪ Bool × Fin 25 :=
      ⟨fun c => (b, ⟨c.val + 15, by omega⟩), fun c1 c2 h => by
        ext; have := congrArg (fun p : Bool × Fin 25 => p.2.val) h; dsimp at this; omega⟩
    have hfL : ∀ l : Fin 14, fL l = (b, ⟨l.val + 1, by omega⟩) := fun _ => rfl
    have hfC : ∀ c : Fin 10, fC c = (b, ⟨c.val + 15, by omega⟩) := fun _ => rfl
    have hunion : D.filter (fun p => p.1 = b ∧ 1 ≤ p.2.val) =
        (Finset.univ.filter (fun c : Fin 10 => S c = true)).map fC ∪
        (Finset.univ.filter (fun l : Fin 14 => L l = true)).map fL := by
      ext ⟨b', k⟩
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
        true_and, hfC, hfL, Prod.mk.injEq, S, L, decide_eq_true_eq]
      constructor
      · rintro ⟨hD, rfl, hk⟩
        by_cases hk15 : k.val < 15
        · right
          refine ⟨⟨k.val - 1, by omega⟩, ?_, rfl, Fin.ext (by dsimp; omega)⟩
          have hkEq : (⟨k.val - 1 + 1, by omega⟩ : Fin 25) = k := Fin.ext (by dsimp; omega)
          rw [hkEq]; exact hD
        · left
          refine ⟨⟨k.val - 15, by omega⟩, ?_, rfl, Fin.ext (by dsimp; omega)⟩
          have hkEq : (⟨k.val - 15 + 15, by omega⟩ : Fin 25) = k := Fin.ext (by dsimp; omega)
          rw [hkEq]; exact hD
      · rintro (⟨c, hc, rfl, rfl⟩ | ⟨l, hl, rfl, rfl⟩)
        · exact ⟨hc, rfl, by dsimp; omega⟩
        · exact ⟨hl, rfl, by dsimp; omega⟩
    have hdisj : Disjoint
        ((Finset.univ.filter (fun c : Fin 10 => S c = true)).map fC)
        ((Finset.univ.filter (fun l : Fin 14 => L l = true)).map fL) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map, hfC, hfL] at hx1 hx2
      obtain ⟨c, _, rfl⟩ := hx1
      obtain ⟨l, _, h⟩ := hx2
      have := congrArg (fun p : Bool × Fin 25 => p.2.val) h
      dsimp at this
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  rw [hSideCard]
  have hClauseDomContra : ∀ (c : Fin 10),
      ((b, (0 : Fin 25)) ∈ D → 2 ≤ c.val) →
      clauseUndom sList (List.ofFn L) c = true → False := by
    intro c hcGuard hcu
    obtain ⟨hScF, hLitsF⟩ := clauseUndom_spec sList (List.ofFn L) c hcu
    rcases hDom (b, ⟨c.val + 15, by omega⟩) with hin | ⟨⟨b', k⟩, hkD, hadj⟩
    · have hScT : S c = true := decide_eq_true hin
      rw [hsGet c, hScT] at hScF
      exact Bool.false_ne_true hScF.symm
    · have hadj' : adjBool (b, ⟨c.val + 15, by omega⟩) (b', k) = true := hadj
      unfold adjBool at hadj'
      have hbb : b = b' := by
        by_contra hne
        have hbeq : (b == b') = false := beq_false_of_ne hne
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hadj'
        omega
      subst hbb
      simp only [beq_self_eq_true, ↓reduceIte] at hadj'
      unfold adjSameSide at hadj'
      have h1 : ¬ (1 ≤ c.val + 15 ∧ c.val + 15 < 15) := by omega
      have h2 : 15 ≤ c.val + 15 := by omega
      rw [dif_neg h1, dif_pos h2] at hadj'
      by_cases hk : 1 ≤ k.val ∧ k.val < 15
      · rw [dif_pos hk] at hadj'
        have hcEq : (⟨c.val + 15 - 15, by omega⟩ : Fin 10) = c := Fin.ext (Nat.add_sub_cancel _ 15)
        rw [hcEq] at hadj'
        have hcl : clauseHasLit c ⟨k.val - 1, by omega⟩ = true := hadj'
        have hlF := hLitsF ⟨k.val - 1, by omega⟩ hcl
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)] at hlF
        simp only [List.getElem_ofFn, Option.getD_some] at hlF
        have hlT : L ⟨k.val - 1, by omega⟩ = true := by
          apply decide_eq_true
          have hkEq : (⟨k.val - 1 + 1, by omega⟩ : Fin 25) = k := Fin.ext (by dsimp; omega)
          rw [hkEq]; exact hkD
        rw [hlT] at hlF; exact Bool.false_ne_true hlF.symm
      · rw [dif_neg hk] at hadj'
        by_cases hk0 : (k.val == 0) = true
        · rw [if_pos hk0] at hadj'
          have hk0' : k = 0 := Fin.ext (beq_iff_eq.mp hk0)
          subst hk0'
          simp only [Bool.or_eq_true, beq_iff_eq] at hadj'
          have := hcGuard hkD
          omega
        · rw [if_neg hk0] at hadj'
          exact Bool.false_ne_true hadj'
  by_cases h0in : (b, (0 : Fin 25)) ∈ D
  · simp only [h0in, ↓reduceIte]
    have hS0 : S 0 = false := by
      rw [Bool.eq_false_iff]; intro hT
      have hc0D : (b, (15 : Fin 25)) ∈ D := of_decide_eq_true hT
      exact hIndep h0in hc0D (by cases b <;> decide)
        (by change adjBool (b, 0) (b, 15) = true; cases b <;> decide)
    have hS1 : S 1 = false := by
      rw [Bool.eq_false_iff]; intro hT
      have hc1D : (b, (16 : Fin 25)) ∈ D := of_decide_eq_true hT
      exact hIndep h0in hc1D (by cases b <;> decide)
        (by change adjBool (b, 0) (b, 16) = true; cases b <;> decide)
    let s8 : List Bool := List.ofFn (fun i : Fin 8 => S ⟨i.val + 2, by omega⟩)
    have hsEq : false :: false :: s8 = sList := by
      apply List.ext_getElem
      · simp [s8, sList]
      · intro k hk1 _
        match k with
        | 0 => simpa [sList] using hS0.symm
        | 1 => simpa [sList] using hS1.symm
        | k' + 2 => simp [s8, sList]
    have hFixed : checkFixedS true 6 sList = true := by
      unfold checkNoIDS at hCheckB
      simp only [↓reduceIte] at hCheckB
      have h := forallBools_spec 8 [] _ hCheckB s8.reverse (by simp [s8])
      simpa [hsEq] using h
    unfold checkFixedS at hFixed
    rw [Bool.or_eq_true, decide_eq_true_eq] at hFixed
    rcases hFixed with hgt | hcv
    · omega
    · exfalso
      have hundom := checkVars_spec sList true L hLProps 7 (le_refl 7) []
        (fun _ hk => by omega) rfl hcv
      unfold hasUndomClause at hundom
      rw [List.any_eq_true] at hundom
      obtain ⟨c, _, hcSpec⟩ := hundom
      rw [Bool.and_eq_true] at hcSpec
      have hc2 : 2 ≤ c.val := by simpa using hcSpec.1
      exact hClauseDomContra c (fun _ => hc2) hcSpec.2
  · simp only [h0in, ↓reduceIte]
    have hFixed : checkFixedS false 7 sList = true := by
      unfold checkNoIDS at hCheckA
      simp only [Bool.false_eq_true, ↓reduceIte] at hCheckA
      have h := forallBools_spec 10 [] _ hCheckA sList.reverse (by simp [sList])
      simpa using h
    unfold checkFixedS at hFixed
    rw [Bool.or_eq_true, decide_eq_true_eq] at hFixed
    rcases hFixed with hgt | hcv
    · omega
    · exfalso
      have hundom := checkVars_spec sList false L hLProps 7 (le_refl 7) []
        (fun _ hk => by omega) rfl hcv
      unfold hasUndomClause at hundom
      rw [List.any_eq_true] at hundom
      obtain ⟨c, _, hcSpec⟩ := hundom
      rw [Bool.and_eq_true] at hcSpec
      exact hClauseDomContra c (fun h => absurd h h0in) hcSpec.2

/--
TxGraffiti [Conjecture 3](https://arxiv.org/abs/2507.17780):
for every $r$-regular graph $G$ ($r \ge 1$),
$$i(G) \le \mu^*(G).$$

This conjecture is **false**.

**Counterexample.** The $50$-vertex $3$-regular graph `counterexampleGraph`
joins two identical $24$-vertex $(3, 2)$-SAT gadgets (`7` matched literal pairs
and `10` clauses each) to the endpoints of a single bridge edge. The bridge edge
together with the `14` literal-pair edges forms a maximal matching of size $15$
(the $20$ clause vertices form an independent set), so $\mu^*(G) \le 15$.
Splitting any independent dominating set across the bridge edge reduces the
lower bound $i(G) \ge 16$ to two small checks on a single $24$-vertex gadget:
any independent dominating set of the full gadget has size at least $8$, and any
independent dominating set avoiding the two root-adjacent clauses has size at
least $7$. Hence $i(G) \ge \min(8 + 8, 1 + 7 + 8) = 16 > 15 \ge \mu^*(G)$.
-/
theorem tx_graffiti_conjecture_3_proof :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (r : ℕ) (_hReg : ∀ v, G.degree v = r) (_hr : 1 ≤ r),
      G.indepDominationNumber ≤ G.saturationNumber := by
  intro hConj
  have hNonempty : {n | ∃ D : Finset (Bool × Fin 25),
      counterexampleGraph.IsNIndepDominatingSet n D}.Nonempty := by
    classical
    let indepFinsets : Finset (Finset (Bool × Fin 25)) :=
      (Finset.univ : Finset (Bool × Fin 25)).powerset.filter
        (fun D => counterexampleGraph.IsIndepSet (D : Set (Bool × Fin 25)))
    have hne : indepFinsets.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
      intro x hx; simp at hx
    obtain ⟨D, hDmem, hDmax⟩ := indepFinsets.exists_max_image Finset.card hne
    have hDindep : counterexampleGraph.IsIndepSet (D : Set (Bool × Fin 25)) :=
      (Finset.mem_filter.mp hDmem).2
    have hDdom : counterexampleGraph.IsDominating (D : Set (Bool × Fin 25)) := by
      intro v
      by_cases hv : v ∈ D
      · exact Or.inl hv
      · by_contra hno
        push Not at hno
        have hInsIndep : counterexampleGraph.IsIndepSet ((insert v D : Finset _) : Set _) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact (hxy rfl).elim
          · exact hno.2 y hy
          · exact fun hadj => hno.2 x hx (counterexampleGraph.symm.symm _ _ hadj)
          · exact hDindep hx hy hxy
        have hInsMem : insert v D ∈ indepFinsets :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hInsIndep⟩
        have hle := hDmax (insert v D) hInsMem
        rw [Finset.card_insert_of_notMem hv] at hle
        omega
    exact ⟨D.card, D, ⟨hDindep, hDdom, rfl⟩⟩
  have hIndepDomGe : 16 ≤ counterexampleGraph.indepDominationNumber := by
    apply le_csInf hNonempty
    rintro n ⟨D, hIndep, hDom, rfl⟩
    have hF := counterexampleGraph_side_bound D hIndep hDom false
    have hT := counterexampleGraph_side_bound D hIndep hDom true
    have hNotBoth : ¬ ((false, (0 : Fin 25)) ∈ D ∧ (true, (0 : Fin 25)) ∈ D) := by
      rintro ⟨h0, h1⟩
      exact hIndep h0 h1 (by decide) (by change adjBool (false, 0) (true, 0) = true; rfl)
    let D0 := D.filter (fun p => p.2.val = 0)
    let DF := D.filter (fun p => p.1 = false ∧ 1 ≤ p.2.val)
    let DT := D.filter (fun p => p.1 = true ∧ 1 ≤ p.2.val)
    have hPart : D = D0 ∪ (DF ∪ DT) := by
      ext ⟨b, k⟩
      simp only [D0, DF, DT, Finset.mem_union, Finset.mem_filter]
      cases b <;> by_cases hk : k.val = 0 <;> simp [hk] <;> omega
    have hDisj1 : Disjoint D0 (DF ∪ DT) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [D0, DF, DT, Finset.mem_union, Finset.mem_filter] at hx1 hx2
      rcases hx2 with h | h <;> omega
    have hDisj2 : Disjoint DF DT := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [DF, DT, Finset.mem_filter] at hx1 hx2
      rw [hx1.2.1] at hx2; exact Bool.false_ne_true hx2.2.1
    have hCard : D.card = D0.card + DF.card + DT.card := by
      rw [hPart, Finset.card_union_of_disjoint hDisj1, Finset.card_union_of_disjoint hDisj2,
        Nat.add_assoc]
    have hD0Card : D0.card =
        (if (false, (0 : Fin 25)) ∈ D then 1 else 0) +
        (if (true, (0 : Fin 25)) ∈ D then 1 else 0) := by
      have hD0eq : D0 =
          (if (false, (0 : Fin 25)) ∈ D then {(false, (0 : Fin 25))} else ∅) ∪
          (if (true, (0 : Fin 25)) ∈ D then {(true, (0 : Fin 25))} else ∅) := by
        ext ⟨b, k⟩
        simp only [D0, Finset.mem_filter, Finset.mem_union]
        by_cases hk : k.val = 0
        · have hk0 : k = 0 := Fin.ext hk
          subst hk0
          cases b <;> by_cases h0 : (false, (0 : Fin 25)) ∈ D <;>
            by_cases h1 : (true, (0 : Fin 25)) ∈ D <;>
            simp [h0, h1]
        · have hkne : k ≠ 0 := fun h => hk (by subst h; rfl)
          cases b <;> by_cases h0 : (false, (0 : Fin 25)) ∈ D <;>
            by_cases h1 : (true, (0 : Fin 25)) ∈ D <;>
            simp [hk, hkne, h0, h1]
      have hdisj0 : Disjoint
          (if (false, (0 : Fin 25)) ∈ D then ({(false, (0 : Fin 25))} : Finset (Bool × Fin 25))
            else ∅)
          (if (true, (0 : Fin 25)) ∈ D then ({(true, (0 : Fin 25))} : Finset (Bool × Fin 25))
            else ∅) := by
        split_ifs <;> simp
      rw [hD0eq, Finset.card_union_of_disjoint hdisj0]
      split_ifs <;> simp
    rw [hCard, hD0Card]
    change (if (false, (0 : Fin 25)) ∈ D then 7 else 8) ≤ DF.card at hF
    change (if (true, (0 : Fin 25)) ∈ D then 7 else 8) ≤ DT.card at hT
    by_cases h0 : (false, (0 : Fin 25)) ∈ D <;> by_cases h1 : (true, (0 : Fin 25)) ∈ D
    · exact (hNotBoth ⟨h0, h1⟩).elim
    · simp only [h0, h1, ↓reduceIte] at hF hT ⊢; omega
    · simp only [h0, h1, ↓reduceIte] at hF hT ⊢; omega
    · simp only [h0, h1, ↓reduceIte] at hF hT ⊢; omega
  have hSatLe := counterexampleGraph_saturationNumber_le
  have hLe := hConj (Bool × Fin 25) counterexampleGraph 3 counterexampleGraph_regular (by omega)
  omega

end Arxiv.«2507.17780»
