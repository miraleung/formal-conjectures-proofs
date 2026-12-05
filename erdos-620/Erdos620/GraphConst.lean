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

public import Erdos620.Defs

/-!
# Deterministic Graph Construction for Erdős Problem 620

This module formalizes the deterministic combinatorial backbone of the simplified Morris–Sahasrabudhe–Verstraëte
[MSV26] $s = 3$ upper-bound construction for the Erdős–Rogers function $f(n)$:

1. **Hypergraph 2-section closed pairs** (`closedOffDiag`), monotonicity, union bounds,
   pullback double-counting (`card_closedOffDiag_pullback_le`), and the 2-step intersection-graph
   bound (`card_closedOffDiag_le`).
2. **The $K_4$-free construction** (`msvGraph`), including Observation 2.2
   (`unique_idx_of_Gprime_adj`), deterministic $K_4$-freeness (`msvGraph_cliqueFree_four`),
   and the deterministic deletion-closure witnesses (`deleted_A_edge_witness`,
   `deleted_B_edge_witness`).
-/

@[expose] public section

namespace Erdos620.Upper

/-! ### Part 1: Hypergraph 2-section closed pairs -/

open scoped Classical in
/-- The ordered off-diagonal pairs `(x, y)` in `S` connected by a 1-step or 2-step walk
through the family `sets` (i.e., `∃ α β z, x ∈ sets α ∧ z ∈ sets α ∧ z ∈ sets β ∧ y ∈ sets β`). -/
noncomputable def closedOffDiag {V ι : Type*} [DecidableEq V]
    (sets : ι → Finset V) (S : Finset V) : Finset (V × V) :=
  S.offDiag.filter fun p =>
    ∃ α β : ι, ∃ z : V, p.1 ∈ sets α ∧ z ∈ sets α ∧ z ∈ sets β ∧ p.2 ∈ sets β

/-- Membership characterization for `closedOffDiag`. -/
theorem mem_closedOffDiag {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {S : Finset V} {p : V × V} :
    p ∈ closedOffDiag sets S ↔
      p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧
        ∃ α β : ι, ∃ z : V, p.1 ∈ sets α ∧ z ∈ sets α ∧ z ∈ sets β ∧ p.2 ∈ sets β := by
  classical
  simp [closedOffDiag, Finset.mem_offDiag, and_assoc]

/-- Symmetry of `closedOffDiag`. -/
theorem closedOffDiag_symm {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {S : Finset V} {x y : V}
    (h : (x, y) ∈ closedOffDiag sets S) :
    (y, x) ∈ closedOffDiag sets S := by
  rw [mem_closedOffDiag] at h ⊢
  obtain ⟨hx, hy, hne, α, β, z, h1, h2, h3, h4⟩ := h
  exact ⟨hy, hx, hne.symm, β, α, z, h4, h3, h2, h1⟩

/-- Two distinct vertices of `S` lying in the same set `sets α` form a closed pair. -/
theorem mem_closedOffDiag_of_mem_same {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {S : Finset V} {x y : V} {α : ι}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hxα : x ∈ sets α) (hyα : y ∈ sets α) :
    (x, y) ∈ closedOffDiag sets S :=
  mem_closedOffDiag.mpr ⟨hx, hy, hne, α, α, y, hxα, hyα, hyα, hyα⟩

/-- Two distinct vertices of `S` linked by a 2-step walk `sets α`, `sets β` through `z`
form a closed pair. -/
theorem mem_closedOffDiag_of_two_step {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {S : Finset V} {x y z : V} {α β : ι}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hxα : x ∈ sets α) (hzα : z ∈ sets α) (hzβ : z ∈ sets β) (hyβ : y ∈ sets β) :
    (x, y) ∈ closedOffDiag sets S :=
  mem_closedOffDiag.mpr ⟨hx, hy, hne, α, β, z, hxα, hzα, hzβ, hyβ⟩

/-- `closedOffDiag` is monotone in the vertex subset `S`. -/
theorem closedOffDiag_mono_subset {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) :
    closedOffDiag sets S₁ ⊆ closedOffDiag sets S₂ := by
  intro p hp
  rw [mem_closedOffDiag] at hp ⊢
  exact ⟨hS hp.1, hS hp.2.1, hp.2.2⟩

/-- `closedOffDiag` is monotone under domination of set families. -/
theorem closedOffDiag_mono_sets {V ι₁ ι₂ : Type*} [DecidableEq V]
    {sets₁ : ι₁ → Finset V} {sets₂ : ι₂ → Finset V} {S : Finset V}
    (hdom : ∀ α : ι₁, ∃ β : ι₂, sets₁ α ⊆ sets₂ β) :
    closedOffDiag sets₁ S ⊆ closedOffDiag sets₂ S := by
  intro p hp
  rw [mem_closedOffDiag] at hp ⊢
  obtain ⟨h1, h2, hne, α, β, z, hxα, hzα, hzβ, hyβ⟩ := hp
  obtain ⟨α', hα'⟩ := hdom α
  obtain ⟨β', hβ'⟩ := hdom β
  exact ⟨h1, h2, hne, α', β', z, hα' hxα, hα' hzα, hβ' hzβ, hβ' hyβ⟩

/-- The union of the closed pairs for two separate families is contained in the closed pairs
of their `Sum.elim` combination. -/
theorem closedOffDiag_union_subset_sumElim {V ιA ιB : Type*} [DecidableEq V]
    (setsA : ιA → Finset V) (setsB : ιB → Finset V) (S : Finset V) :
    closedOffDiag setsA S ∪ closedOffDiag setsB S ⊆
      closedOffDiag (Sum.elim setsA setsB) S := by
  refine Finset.union_subset ?_ ?_
  · exact closedOffDiag_mono_sets fun α => ⟨Sum.inl α, Finset.Subset.rfl⟩
  · exact closedOffDiag_mono_sets fun β => ⟨Sum.inr β, Finset.Subset.rfl⟩

/-- Cardinality bound for the union of closed pairs of two families. -/
theorem card_closedOffDiag_union_le {V ιA ιB : Type*} [DecidableEq V]
    (setsA : ιA → Finset V) (setsB : ιB → Finset V) (S : Finset V) :
    (closedOffDiag setsA S ∪ closedOffDiag setsB S).card ≤
      (closedOffDiag setsA S).card + (closedOffDiag setsB S).card :=
  Finset.card_union_le _ _

/-- The pullback of a set family `sets` on `W` along a map `φ : V → W`. -/
def pullSets {V W ι : Type*} [Fintype V] [DecidableEq W]
    (φ : V → W) (sets : ι → Finset W) (i : ι) : Finset V :=
  Finset.univ.filter fun x : V => φ x ∈ sets i

/-- Membership in `pullSets`. -/
theorem mem_pullSets {V W ι : Type*} [Fintype V] [DecidableEq W]
    {φ : V → W} {sets : ι → Finset W} {i : ι} {x : V} :
    x ∈ pullSets φ sets i ↔ φ x ∈ sets i := by
  simp [pullSets]

/-- The intersection graph on an index set `ι`: two distinct indices are adjacent iff
their sets have nonempty intersection. -/
def interGraph {V ι : Type*} [DecidableEq V] (sets : ι → Finset V) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (sets i ∩ sets j).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization for `interGraph`. -/
theorem interGraph_adj {V ι : Type*} [DecidableEq V]
    {sets : ι → Finset V} {i j : ι} :
    (interGraph sets).Adj i j ↔ i ≠ j ∧ (sets i ∩ sets j).Nonempty :=
  Iff.rfl

/-- Pullback double-counting bound for `closedOffDiag`: every closed pair `(x, y)` in `S`
under the pulled-back family either collides in the same fiber `φ x = φ y` or projects to
a closed pair `(φ x, φ y)` in `Fin N`. -/
theorem card_closedOffDiag_pullback_le {n N m : ℕ}
    (φ : Fin n → Fin N) (sets : Fin m → Finset (Fin N)) (S : Finset (Fin n)) :
    (closedOffDiag (pullSets φ sets) S).card ≤
      (∑ u : Fin N, (S.filter (fun x => φ x = u)).card *
        ((S.filter (fun x => φ x = u)).card - 1)) +
      ∑ p ∈ closedOffDiag sets Finset.univ,
        (S.filter (fun x => φ x = p.1)).card * (S.filter (fun x => φ x = p.2)).card := by
  classical
  set E := closedOffDiag (pullSets φ sets) S
  have hsplit : E.card =
      (E.filter fun p => φ p.1 = φ p.2).card +
      (E.filter fun p => ¬ φ p.1 = φ p.2).card :=
    (Finset.card_filter_add_card_filter_not (s := E) (p := fun p => φ p.1 = φ p.2)).symm
  rw [hsplit]
  refine Nat.add_le_add ?_ ?_
  · have hsub : E.filter (fun p => φ p.1 = φ p.2) ⊆
        Finset.univ.biUnion fun u : Fin N => (S.filter (fun x => φ x = u)).offDiag := by
      intro p hp
      rw [Finset.mem_filter, mem_closedOffDiag] at hp
      rw [Finset.mem_biUnion]
      refine ⟨φ p.1, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨hp.1.1, rfl⟩, ⟨hp.1.2.1, hp.2.symm⟩, hp.1.2.2.1⟩
    calc (E.filter fun p => φ p.1 = φ p.2).card
        ≤ (Finset.univ.biUnion fun u : Fin N =>
            (S.filter (fun x => φ x = u)).offDiag).card := Finset.card_le_card hsub
      _ ≤ ∑ u : Fin N, ((S.filter (fun x => φ x = u)).offDiag).card := Finset.card_biUnion_le
      _ = ∑ u : Fin N, (S.filter (fun x => φ x = u)).card *
            ((S.filter (fun x => φ x = u)).card - 1) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.offDiag_card, Nat.mul_sub_one]
  · have hsub : E.filter (fun p => ¬ φ p.1 = φ p.2) ⊆
        (closedOffDiag sets Finset.univ).biUnion fun q =>
          (S.filter (fun x => φ x = q.1)) ×ˢ (S.filter (fun x => φ x = q.2)) := by
      intro p hp
      rw [Finset.mem_filter, mem_closedOffDiag] at hp
      obtain ⟨⟨h1, h2, _, α, β, z, hxα, hzα, hzβ, hyβ⟩, hneφ⟩ := hp
      rw [mem_pullSets] at hxα hzα hzβ hyβ
      rw [Finset.mem_biUnion]
      refine ⟨(φ p.1, φ p.2), ?_, ?_⟩
      · exact mem_closedOffDiag.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, hneφ, α, β, φ z, hxα, hzα, hzβ, hyβ⟩
      · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨h1, rfl⟩, ⟨h2, rfl⟩⟩
    calc (E.filter fun p => ¬ φ p.1 = φ p.2).card
        ≤ ((closedOffDiag sets Finset.univ).biUnion fun q =>
            (S.filter (fun x => φ x = q.1)) ×ˢ (S.filter (fun x => φ x = q.2))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ q ∈ closedOffDiag sets Finset.univ,
            ((S.filter (fun x => φ x = q.1)) ×ˢ (S.filter (fun x => φ x = q.2))).card :=
          Finset.card_biUnion_le
      _ = ∑ q ∈ closedOffDiag sets Finset.univ,
            (S.filter (fun x => φ x = q.1)).card * (S.filter (fun x => φ x = q.2)).card := by
          refine Finset.sum_congr rfl fun q _ => Finset.card_product _ _

/-- Two-step intersection-graph upper bound on `closedOffDiag` (Eq. (646)). -/
theorem card_closedOffDiag_le {N m : ℕ}
    (sets : Fin m → Finset (Fin N)) (T : Finset (Fin N)) :
    let a : Fin m → ℕ := fun i => (sets i ∩ T).card
    let H := interGraph sets
    open scoped Classical in
    (closedOffDiag sets T).card ≤
      (∑ i : Fin m, a i * (a i - 1)) +
      ∑ p ∈ Finset.univ.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2),
        a p.1 * a p.2 := by
  classical
  intro a H
  have hsub : closedOffDiag sets T ⊆
      (Finset.univ.biUnion fun i : Fin m => (sets i ∩ T).offDiag) ∪
      ((Finset.univ.offDiag.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).biUnion
        fun p => (sets p.1 ∩ T) ×ˢ (sets p.2 ∩ T)) := by
    intro q hq
    rw [mem_closedOffDiag] at hq
    obtain ⟨h1, h2, hne, α, β, z, hxα, hzα, hzβ, hyβ⟩ := hq
    rw [Finset.mem_union]
    by_cases hαβ : α = β
    · left
      subst hαβ
      rw [Finset.mem_biUnion]
      refine ⟨α, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_offDiag]
      exact ⟨Finset.mem_inter.mpr ⟨hxα, h1⟩, Finset.mem_inter.mpr ⟨hyβ, h2⟩, hne⟩
    · right
      rw [Finset.mem_biUnion]
      refine ⟨(α, β), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _, hαβ⟩,
          hαβ, ⟨z, Finset.mem_inter.mpr ⟨hzα, hzβ⟩⟩⟩
      · rw [Finset.mem_product]
        exact ⟨Finset.mem_inter.mpr ⟨hxα, h1⟩, Finset.mem_inter.mpr ⟨hyβ, h2⟩⟩
  calc (closedOffDiag sets T).card
      ≤ ((Finset.univ.biUnion fun i : Fin m => (sets i ∩ T).offDiag) ∪
          ((Finset.univ.offDiag.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).biUnion
            fun p => (sets p.1 ∩ T) ×ˢ (sets p.2 ∩ T))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.biUnion fun i : Fin m => (sets i ∩ T).offDiag).card +
        ((Finset.univ.offDiag.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).biUnion
          fun p => (sets p.1 ∩ T) ×ˢ (sets p.2 ∩ T)).card :=
        Finset.card_union_le _ _
    _ ≤ (∑ i : Fin m, ((sets i ∩ T).offDiag).card) +
        ∑ p ∈ Finset.univ.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2),
          ((sets p.1 ∩ T) ×ˢ (sets p.2 ∩ T)).card :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ = (∑ i : Fin m, a i * (a i - 1)) +
        ∑ p ∈ Finset.univ.offDiag.filter (fun p : Fin m × Fin m => H.Adj p.1 p.2),
          a p.1 * a p.2 := by
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.offDiag_card, Nat.mul_sub_one]
        · refine Finset.sum_congr rfl fun p _ => Finset.card_product _ _

/-! ### Part 2: The MSV26 $s = 3$ Graph Construction `msvGraph` -/

/-- Index type for the two families ($A$ on `Sum.inl`, $B$ on `Sum.inr`). -/
abbrev Idx (m : ℕ) := Fin m ⊕ Fin m

/-- The color assigned to vertex `x : Fin n` by block `α : Fin m ⊕ Fin m`. -/
def colorAt {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3))
    (α : Fin m ⊕ Fin m) (x : Fin n) : Option (Fin 3) :=
  match α with
  | Sum.inl i => cA i (φA x)
  | Sum.inr i => cB i (φB x)

/-- The vertex support `vset α` of block `α` in `Fin n`. -/
def vset {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3))
    (α : Fin m ⊕ Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => (colorAt φA φB cA cB α x).isSome

/-- Membership in `vset` in terms of `colorAt`. -/
theorem mem_vset_iff {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x : Fin n} :
    x ∈ vset φA φB cA cB α ↔ (colorAt φA φB cA cB α x).isSome := by
  simp [vset]

/-- Membership in `vset` is equivalent to `colorAt ≠ none`. -/
theorem mem_vset_iff_ne_none {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x : Fin n} :
    x ∈ vset φA φB cA cB α ↔ colorAt φA φB cA cB α x ≠ none := by
  simp [vset, Option.isSome_iff_ne_none]

/-- Membership in an $A$-block `vset (Sum.inl i)`. -/
theorem mem_vset_inl {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {i : Fin m} {x : Fin n} :
    x ∈ vset φA φB cA cB (Sum.inl i) ↔ (cA i (φA x)).isSome :=
  mem_vset_iff

/-- Membership in a $B$-block `vset (Sum.inr i)`. -/
theorem mem_vset_inr {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {i : Fin m} {x : Fin n} :
    x ∈ vset φA φB cA cB (Sum.inr i) ↔ (cB i (φB x)).isSome :=
  mem_vset_iff

/-- Adjacency inside block `α`: `x` and `y` receive distinct `Fin 3` colors from block `α`. -/
def jAdj {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3))
    (α : Fin m ⊕ Fin m) (x y : Fin n) : Prop :=
  ∃ a b : Fin 3,
    colorAt φA φB cA cB α x = some a ∧
    colorAt φA φB cA cB α y = some b ∧
    a ≠ b

/-- Symmetry of `jAdj`. -/
theorem jAdj_symm {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x y : Fin n}
    (h : jAdj φA φB cA cB α x y) :
    jAdj φA φB cA cB α y x := by
  obtain ⟨a, b, ha, hb, hne⟩ := h
  exact ⟨b, a, hb, ha, hne.symm⟩

/-- `jAdj` is irreflexive. -/
theorem jAdj_ne {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x y : Fin n}
    (h : jAdj φA φB cA cB α x y) :
    x ≠ y := by
  rintro rfl
  obtain ⟨a, b, ha, hb, hne⟩ := h
  rw [ha] at hb
  exact hne (Option.some.inj hb)

/-- Left endpoint of `jAdj` lies in `vset`. -/
theorem jAdj_mem_vset_left {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x y : Fin n}
    (h : jAdj φA φB cA cB α x y) :
    x ∈ vset φA φB cA cB α := by
  obtain ⟨a, _, ha, _, _⟩ := h
  simp [vset, ha]

/-- Right endpoint of `jAdj` lies in `vset`. -/
theorem jAdj_mem_vset_right {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {α : Fin m ⊕ Fin m} {x y : Fin n}
    (h : jAdj φA φB cA cB α x y) :
    y ∈ vset φA φB cA cB α :=
  jAdj_mem_vset_left (jAdj_symm h)

/-- The raw union graph `G*` before edge deletions. -/
def Gstar {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) : SimpleGraph (Fin n) where
  Adj x y := ∃ α : Fin m ⊕ Fin m, jAdj φA φB cA cB α x y
  symm := ⟨fun _ _ => fun ⟨α, h⟩ => ⟨α, jAdj_symm h⟩⟩
  loopless := ⟨fun _ => fun ⟨_, h⟩ => jAdj_ne h rfl⟩

/-- Adjacency in `Gstar`. -/
theorem Gstar_adj {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n} :
    (Gstar φA φB cA cB).Adj x y ↔ ∃ α : Fin m ⊕ Fin m, jAdj φA φB cA cB α x y :=
  Iff.rfl

/-- First deletion predicate `D₁`: `(x, y)` lies in at least two distinct blocks `vset α`, `vset β`. -/
def inD1 {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) : Prop :=
  ∃ α β : Fin m ⊕ Fin m, α ≠ β ∧
    x ∈ vset φA φB cA cB α ∧ y ∈ vset φA φB cA cB α ∧
    x ∈ vset φA φB cA cB β ∧ y ∈ vset φA φB cA cB β

/-- Symmetry of `inD1`. -/
theorem inD1_symm {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : inD1 φA φB cA cB x y) :
    inD1 φA φB cA cB y x := by
  obtain ⟨α, β, hne, hxα, hyα, hxβ, hyβ⟩ := h
  exact ⟨α, β, hne, hyα, hxα, hyβ, hxβ⟩

/-- The intermediate graph `G' = G* \ D₁`. -/
def Gprime {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) : SimpleGraph (Fin n) where
  Adj x y := (Gstar φA φB cA cB).Adj x y ∧ ¬ inD1 φA φB cA cB x y
  symm := ⟨fun _ _ h => ⟨(Gstar φA φB cA cB).symm.symm _ _ h.1, fun hd => h.2 (inD1_symm hd)⟩⟩
  loopless := ⟨fun _ h => (Gstar φA φB cA cB).loopless.irrefl _ h.1⟩

/-- Adjacency in `Gprime`. -/
theorem Gprime_adj {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n} :
    (Gprime φA φB cA cB).Adj x y ↔
      (Gstar φA φB cA cB).Adj x y ∧ ¬ inD1 φA φB cA cB x y :=
  Iff.rfl

/-- `Gprime` is a subgraph of `Gstar`. -/
theorem Gprime_le_Gstar {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) :
    Gprime φA φB cA cB ≤ Gstar φA φB cA cB :=
  fun _ _ h => h.1

/-- Observation 2.2: every edge of `G'` lies in a unique block `vset α`, and `jAdj α x y` holds
for that unique `α`. -/
theorem unique_idx_of_Gprime_adj {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    ∃! α : Fin m ⊕ Fin m,
      x ∈ vset φA φB cA cB α ∧ y ∈ vset φA φB cA cB α := by
  obtain ⟨⟨α, hα⟩, hnotD1⟩ := h
  refine ⟨α, ⟨jAdj_mem_vset_left hα, jAdj_mem_vset_right hα⟩, ?_⟩
  intro β ⟨hxβ, hyβ⟩
  by_contra hne
  exact hnotD1 ⟨β, α, hne, hxβ, hyβ, jAdj_mem_vset_left hα, jAdj_mem_vset_right hα⟩

/-- The unique block index `α : Fin m ⊕ Fin m` containing an edge of `G'`. -/
noncomputable def edgeIdx {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) : Fin m ⊕ Fin m :=
  (unique_idx_of_Gprime_adj h).choose

/-- Both endpoints of a `G'`-edge belong to `vset (edgeIdx h)`. -/
theorem edgeIdx_mem_vset {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    x ∈ vset φA φB cA cB (edgeIdx h) ∧ y ∈ vset φA φB cA cB (edgeIdx h) :=
  (unique_idx_of_Gprime_adj h).choose_spec.1

/-- Uniqueness of `edgeIdx`: any block containing both `x` and `y` equals `edgeIdx h`. -/
theorem edgeIdx_eq_of_mem {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) {β : Fin m ⊕ Fin m}
    (hx : x ∈ vset φA φB cA cB β) (hy : y ∈ vset φA φB cA cB β) :
    edgeIdx h = β :=
  ((unique_idx_of_Gprime_adj h).choose_spec.2 β ⟨hx, hy⟩).symm

/-- `edgeIdx` is symmetric in the two endpoints. -/
theorem edgeIdx_symm {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    edgeIdx h = edgeIdx ((Gprime φA φB cA cB).symm.symm _ _ h) := by
  have hm := edgeIdx_mem_vset ((Gprime φA φB cA cB).symm.symm _ _ h)
  exact edgeIdx_eq_of_mem h hm.2 hm.1

/-- The unique block `edgeIdx h` witnesses `jAdj` for the `G'`-edge `(x, y)`. -/
theorem edgeIdx_jAdj {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    jAdj φA φB cA cB (edgeIdx h) x y := by
  obtain ⟨α, hα⟩ := h.1
  have hEq : edgeIdx h = α :=
    edgeIdx_eq_of_mem h (jAdj_mem_vset_left hα) (jAdj_mem_vset_right hα)
  rwa [hEq]

/-- Predicate indicating `(x, y)` is covered by some $A$-block `vset (Sum.inl j)`. -/
def isAEdge {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) : Prop :=
  ∃ j : Fin m, x ∈ vset φA φB cA cB (Sum.inl j) ∧ y ∈ vset φA φB cA cB (Sum.inl j)

/-- Predicate indicating `(x, y)` is covered by some $B$-block `vset (Sum.inr l)`. -/
def isBEdge {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) : Prop :=
  ∃ l : Fin m, x ∈ vset φA φB cA cB (Sum.inr l) ∧ y ∈ vset φA φB cA cB (Sum.inr l)

/-- Symmetry of `isAEdge`. -/
theorem isAEdge_symm {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : isAEdge φA φB cA cB x y) :
    isAEdge φA φB cA cB y x :=
  let ⟨j, hx, hy⟩ := h; ⟨j, hy, hx⟩

/-- Symmetry of `isBEdge`. -/
theorem isBEdge_symm {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : isBEdge φA φB cA cB x y) :
    isBEdge φA φB cA cB y x :=
  let ⟨l, hx, hy⟩ := h; ⟨l, hy, hx⟩

/-- On an edge of `G'`, `isAEdge` holds iff `edgeIdx` is an $A$-block. -/
theorem isAEdge_iff_edgeIdx_isLeft {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    isAEdge φA φB cA cB x y ↔ (edgeIdx h).isLeft := by
  constructor
  · rintro ⟨j, hx, hy⟩
    rw [edgeIdx_eq_of_mem h hx hy]
    rfl
  · intro hl
    cases hα : edgeIdx h with
    | inl j =>
      have hm := edgeIdx_mem_vset h
      rw [hα] at hm
      exact ⟨j, hm⟩
    | inr l =>
      rw [hα] at hl
      simp at hl

/-- On an edge of `G'`, `isBEdge` holds iff `edgeIdx` is a $B$-block. -/
theorem isBEdge_iff_edgeIdx_isRight {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    isBEdge φA φB cA cB x y ↔ (edgeIdx h).isRight := by
  constructor
  · rintro ⟨l, hx, hy⟩
    rw [edgeIdx_eq_of_mem h hx hy]
    rfl
  · intro hr
    cases hα : edgeIdx h with
    | inl j =>
      rw [hα] at hr
      simp at hr
    | inr l =>
      have hm := edgeIdx_mem_vset h
      rw [hα] at hm
      exact ⟨l, hm⟩

/-- On an edge of `G'`, `isBEdge` is the negation of `isAEdge`. -/
theorem isBEdge_iff_not_isAEdge {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : (Gprime φA φB cA cB).Adj x y) :
    isBEdge φA φB cA cB x y ↔ ¬ isAEdge φA φB cA cB x y := by
  rw [isBEdge_iff_edgeIdx_isRight h, isAEdge_iff_edgeIdx_isLeft h]
  cases edgeIdx h <;> simp

/-- A "bad" triangle in `G'`: a 3-clique of `G'` not contained in any single block `vset α`. -/
def BadTri {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (T : Finset (Fin n)) : Prop :=
  (Gprime φA φB cA cB).IsNClique 3 T ∧ ∀ α : Fin m ⊕ Fin m, ¬ (T ⊆ vset φA φB cA cB α)

open scoped Classical in
/-- Deterministic edge selection from a 3-vertex set `T`: picks the unique minority-color edge
if the triangle is mixed (1 $A$-edge + 2 $B$-edges or 2 $A$-edges + 1 $B$-edge), and picks
the edge between the two smallest vertices of `T` if monochromatic. Returns `none` if
`T.card ≠ 3`. -/
noncomputable def chosenEdge {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (T : Finset (Fin n)) : Option (Sym2 (Fin n)) :=
  match T.sort (· ≤ ·) with
  | [a, b, c] =>
    let b1 := decide (isAEdge φA φB cA cB a b)
    let b2 := decide (isAEdge φA φB cA cB a c)
    let b3 := decide (isAEdge φA φB cA cB b c)
    if b2 == b3 then some s(a, b)
    else if b1 == b3 then some s(a, c)
    else some s(b, c)
  | _ => none

/-- Helper: any 3-element `Finset (Fin n)` sorts to `[a, b, c]` with `a < b < c` and
`T = {a, b, c}`. -/
theorem sort_eq_triple_of_card_three {n : ℕ} {T : Finset (Fin n)} (hcard : T.card = 3) :
    ∃ a b c : Fin n,
      T.sort (· ≤ ·) = [a, b, c] ∧ a < b ∧ b < c ∧ T = {a, b, c} := by
  have hlen : (T.sort (· ≤ ·)).length = 3 := by
    rw [Finset.length_sort, hcard]
  have hp : (T.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort T (· ≤ ·)
  have hnd : (T.sort (· ≤ ·)).Nodup := Finset.sort_nodup T (· ≤ ·)
  match hsort : T.sort (· ≤ ·) with
  | [a, b, c] =>
    rw [hsort] at hp hnd
    have hab_le : a ≤ b := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc_le : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have hab_ne : a ≠ b := (List.pairwise_cons.mp hnd).1 b (by simp)
    have hbc_ne : b ≠ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hnd).2).1 c (by simp)
    refine ⟨a, b, c, rfl, lt_of_le_of_ne hab_le hab_ne, lt_of_le_of_ne hbc_le hbc_ne, ?_⟩
    ext x
    rw [← Finset.mem_sort (r := (· ≤ ·)), hsort]
    simp
  | [] => simp [hsort] at hlen
  | [_] => simp [hsort] at hlen
  | [_, _] => simp [hsort] at hlen
  | _ :: _ :: _ :: _ :: _ => simp [hsort] at hlen

/-- Every 3-element `Finset (Fin n)` has a chosen edge between two distinct vertices of `T`. -/
theorem chosenEdge_exists_of_card_three {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) {T : Finset (Fin n)} (hcard : T.card = 3) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ chosenEdge φA φB cA cB T = some s(x, y) := by
  obtain ⟨a, b, c, hsort, hab, hbc, hT⟩ := sort_eq_triple_of_card_three hcard
  have hac : a < c := lt_trans hab hbc
  unfold chosenEdge
  rw [hsort]
  dsimp only
  split_ifs
  · exact ⟨a, by simp [hT], b, by simp [hT], ne_of_lt hab, rfl⟩
  · exact ⟨a, by simp [hT], c, by simp [hT], ne_of_lt hac, rfl⟩
  · exact ⟨b, by simp [hT], c, by simp [hT], ne_of_lt hbc, rfl⟩

/-- Key minority-edge property of `chosenEdge`: if `T.card = 3` and `chosenEdge T = some s(x, y)`,
then `x, y` are distinct vertices of `T`, and the third vertex `z ∈ T` satisfies
`isAEdge x z ↔ isAEdge y z` (the two non-chosen edges of `T` have the same $A/B$ color). -/
theorem chosenEdge_spec {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {T : Finset (Fin n)} {x y : Fin n}
    (hcard : T.card = 3) (hch : chosenEdge φA φB cA cB T = some s(x, y)) :
    x ∈ T ∧ y ∈ T ∧ x ≠ y ∧
      ∃ z ∈ T, z ≠ x ∧ z ≠ y ∧ T = {x, y, z} ∧
        (isAEdge φA φB cA cB x z ↔ isAEdge φA φB cA cB y z) := by
  classical
  obtain ⟨a, b, c, hsort, hab, hbc, hT⟩ := sort_eq_triple_of_card_three hcard
  have hac : a < c := lt_trans hab hbc
  have hab' : a ≠ b := ne_of_lt hab
  have hbc' : b ≠ c := ne_of_lt hbc
  have hac' : a ≠ c := ne_of_lt hac
  unfold chosenEdge at hch
  rw [hsort] at hch
  dsimp only at hch
  split_ifs at hch with h23 h13
  · have hEq : s(a, b) = s(x, y) := Option.some.inj hch
    have hiff : isAEdge φA φB cA cB a c ↔ isAEdge φA φB cA cB b c := by
      have hbeq : decide (isAEdge φA φB cA cB a c) = decide (isAEdge φA φB cA cB b c) :=
        beq_iff_eq.mp h23
      constructor <;> intro h
      · exact of_decide_eq_true (hbeq ▸ decide_eq_true h)
      · exact of_decide_eq_true (hbeq.symm ▸ decide_eq_true h)
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp [hT], by simp [hT], hab', c, by simp [hT], hac'.symm, hbc'.symm, hT, hiff⟩
    · refine ⟨by simp [hT], by simp [hT], hab'.symm, c, by simp [hT], hbc'.symm, hac'.symm, ?_,
        hiff.symm⟩
      rw [hT]; ext u; simp; tauto
  · have hEq : s(a, c) = s(x, y) := Option.some.inj hch
    have hiff : isAEdge φA φB cA cB a b ↔ isAEdge φA φB cA cB c b := by
      have hbeq : decide (isAEdge φA φB cA cB a b) = decide (isAEdge φA φB cA cB b c) :=
        beq_iff_eq.mp h13
      constructor <;> intro h
      · exact isAEdge_symm (of_decide_eq_true (hbeq ▸ decide_eq_true h))
      · exact of_decide_eq_true (hbeq.symm ▸ decide_eq_true (isAEdge_symm h))
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by simp [hT], by simp [hT], hac', b, by simp [hT], hab'.symm, hbc', ?_, hiff⟩
      rw [hT]; ext u; simp; tauto
    · refine ⟨by simp [hT], by simp [hT], hac'.symm, b, by simp [hT], hbc', hab'.symm, ?_,
        hiff.symm⟩
      rw [hT]; ext u; simp; tauto
  · have hEq : s(b, c) = s(x, y) := Option.some.inj hch
    have h12 : decide (isAEdge φA φB cA cB a b) = decide (isAEdge φA φB cA cB a c) := by
      revert h23 h13
      cases decide (isAEdge φA φB cA cB a b) <;>
      cases decide (isAEdge φA φB cA cB a c) <;>
      cases decide (isAEdge φA φB cA cB b c) <;> simp
    have hiff : isAEdge φA φB cA cB b a ↔ isAEdge φA φB cA cB c a := by
      constructor <;> intro h
      · exact isAEdge_symm (of_decide_eq_true (h12 ▸ decide_eq_true (isAEdge_symm h)))
      · exact isAEdge_symm (of_decide_eq_true (h12.symm ▸ decide_eq_true (isAEdge_symm h)))
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by simp [hT], by simp [hT], hbc', a, by simp [hT], hab', hac', ?_, hiff⟩
      rw [hT]; ext u; simp; tauto
    · refine ⟨by simp [hT], by simp [hT], hbc'.symm, a, by simp [hT], hac', hab', ?_, hiff.symm⟩
      rw [hT]; ext u; simp; tauto

/-- Second deletion predicate `D₂`: `s(x, y)` is the chosen edge of some bad triangle `T` in `G'`. -/
def inD2 {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) (x y : Fin n) : Prop :=
  ∃ T : Finset (Fin n), BadTri φA φB cA cB T ∧ chosenEdge φA φB cA cB T = some s(x, y)

/-- Symmetry of `inD2`. -/
theorem inD2_symm {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n}
    (h : inD2 φA φB cA cB x y) :
    inD2 φA φB cA cB y x := by
  obtain ⟨T, hBad, hch⟩ := h
  exact ⟨T, hBad, by simpa [Sym2.eq_swap] using hch⟩

/-- The final $K_4$-free MSV26 graph `G = G' \ D₂`. -/
def msvGraph {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) : SimpleGraph (Fin n) where
  Adj x y := (Gprime φA φB cA cB).Adj x y ∧ ¬ inD2 φA φB cA cB x y
  symm := ⟨fun _ _ h => ⟨(Gprime φA φB cA cB).symm.symm _ _ h.1, fun hd => h.2 (inD2_symm hd)⟩⟩
  loopless := ⟨fun _ h => (Gprime φA φB cA cB).loopless.irrefl _ h.1⟩

/-- Adjacency in `msvGraph`. -/
theorem msvGraph_adj {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {x y : Fin n} :
    (msvGraph φA φB cA cB).Adj x y ↔
      (Gprime φA φB cA cB).Adj x y ∧ ¬ inD2 φA φB cA cB x y :=
  Iff.rfl

/-- `msvGraph` is a subgraph of `Gprime`. -/
theorem msvGraph_le_Gprime {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) :
    msvGraph φA φB cA cB ≤ Gprime φA φB cA cB :=
  fun _ _ h => h.1

/-- `msvGraph` is a subgraph of `Gstar`. -/
theorem msvGraph_le_Gstar {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) :
    msvGraph φA φB cA cB ≤ Gstar φA φB cA cB :=
  le_trans (msvGraph_le_Gprime φA φB cA cB) (Gprime_le_Gstar φA φB cA cB)

/-- Lemma 2.3: the graph `msvGraph` is deterministically $K_4$-free. -/
theorem msvGraph_cliqueFree_four {n N m : ℕ} (φA φB : Fin n → Fin N)
    (cA cB : Fin m → Fin N → Option (Fin 3)) :
    (msvGraph φA φB cA cB).CliqueFree 4 := by
  intro K hK
  obtain ⟨hK_clique, hK_card⟩ := hK
  -- Every 3-subset T ⊆ K is a triangle in G' and not a bad triangle, hence lies in some vset α.
  have hTri : ∀ T : Finset (Fin n), T ⊆ K → T.card = 3 →
      ∃ α : Fin m ⊕ Fin m, T ⊆ vset φA φB cA cB α := by
    intro T hTK hTcard
    by_contra hno
    push Not at hno
    have hTclique : (Gprime φA φB cA cB).IsNClique 3 T := by
      refine ⟨?_, hTcard⟩
      intro x hx y hy hne
      exact (hK_clique (hTK hx) (hTK hy) hne).1
    have hBad : BadTri φA φB cA cB T := ⟨hTclique, hno⟩
    obtain ⟨x, hxT, y, hyT, hne, hch⟩ := chosenEdge_exists_of_card_three φA φB cA cB hTcard
    exact (hK_clique (hTK hxT) (hTK hyT) hne).2 ⟨T, hBad, hch⟩
  -- Extract two distinct vertices v3, v2 ∈ K, and two distinct vertices v0, v1 ∈ K \ {v2, v3}.
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v3, hv3K⟩ := hKne
  set T1 := K.erase v3
  have hT1_sub : T1 ⊆ K := Finset.erase_subset v3 K
  have hT1_card : T1.card = 3 := by
    rw [Finset.card_erase_of_mem hv3K, hK_card]
  obtain ⟨v2, hv2T1⟩ := Finset.card_pos.mp (by omega : 0 < T1.card)
  have hv2K : v2 ∈ K := hT1_sub hv2T1
  have hv23 : v2 ≠ v3 := (Finset.mem_erase.mp hv2T1).1
  set T2 := K.erase v2
  have hT2_sub : T2 ⊆ K := Finset.erase_subset v2 K
  have hT2_card : T2.card = 3 := by
    rw [Finset.card_erase_of_mem hv2K, hK_card]
  set R := T1.erase v2
  have hR_card : R.card = 2 := by
    rw [Finset.card_erase_of_mem hv2T1, hT1_card]
  obtain ⟨v0, hv0R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  obtain ⟨v1, hv1R'⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hv0R, hR_card]; decide : 0 < (R.erase v0).card)
  have hv10 : v1 ≠ v0 := (Finset.mem_erase.mp hv1R').1
  have hv1R : v1 ∈ R := Finset.mem_of_mem_erase hv1R'
  have hv0_T1 : v0 ∈ T1 := Finset.mem_of_mem_erase hv0R
  have hv1_T1 : v1 ∈ T1 := Finset.mem_of_mem_erase hv1R
  have hv0_T2 : v0 ∈ T2 := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv0R).1, hT1_sub hv0_T1⟩
  have hv1_T2 : v1 ∈ T2 := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv1R).1, hT1_sub hv1_T1⟩
  -- T1 and T2 each lie in a single block, and they share the G'-edge (v0, v1), so α1 = α2.
  obtain ⟨α1, hα1⟩ := hTri T1 hT1_sub hT1_card
  obtain ⟨α2, hα2⟩ := hTri T2 hT2_sub hT2_card
  have hadj01 : (Gprime φA φB cA cB).Adj v0 v1 :=
    (hK_clique (hT1_sub hv0_T1) (hT1_sub hv1_T1) hv10.symm).1
  have hα_eq : α1 = α2 := by
    have h1 := edgeIdx_eq_of_mem hadj01 (hα1 hv0_T1) (hα1 hv1_T1)
    have h2 := edgeIdx_eq_of_mem hadj01 (hα2 hv0_T2) (hα2 hv1_T2)
    exact h1.symm.trans h2
  subst hα_eq
  -- Hence all 4 vertices of K lie in vset α1.
  have hK_vset : K ⊆ vset φA φB cA cB α1 := by
    intro x hxK
    by_cases hx3 : x = v3
    · subst hx3
      exact hα2 (Finset.mem_erase.mpr ⟨hv23.symm, hv3K⟩)
    · exact hα1 (Finset.mem_erase.mpr ⟨hx3, hxK⟩)
  -- Define the proper 3-coloring map K → Fin 3 induced by colorAt α1.
  let col : K → Fin 3 := fun x =>
    (colorAt φA φB cA cB α1 x.1).get (mem_vset_iff.mp (hK_vset x.2))
  have hcol_inj : Function.Injective col := by
    intro x y hxy
    by_contra hne
    have hneVal : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hadj : (Gprime φA φB cA cB).Adj x.1 y.1 := (hK_clique x.2 y.2 hneVal).1
    have hj : jAdj φA φB cA cB α1 x.1 y.1 := by
      have hIdx := edgeIdx_eq_of_mem hadj (hK_vset x.2) (hK_vset y.2)
      have hj' := edgeIdx_jAdj hadj
      rwa [hIdx] at hj'
    obtain ⟨a, b, ha, hb, hab⟩ := hj
    have hca : col x = a := by simp [col, ha]
    have hcb : col y = b := by simp [col, hb]
    exact hab (hca.symm.trans (hxy.trans hcb))
  have hle : Fintype.card K ≤ Fintype.card (Fin 3) := Fintype.card_le_of_injective col hcol_inj
  simp [hK_card] at hle

/-- Claim 4.2 (A-side): Deterministic deletion-closure witness for an $A$-edge in block `j`
that is deleted in `msvGraph`. -/
theorem deleted_A_edge_witness {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {j : Fin m} {x y : Fin n}
    (hj : jAdj φA φB cA cB (Sum.inl j) x y)
    (hdel : ¬ (msvGraph φA φB cA cB).Adj x y) :
    (∃ l : Fin m, x ∈ vset φA φB cA cB (Sum.inr l) ∧ y ∈ vset φA φB cA cB (Sum.inr l)) ∨
    (∃ j' : Fin m, j' ≠ j ∧
      x ∈ vset φA φB cA cB (Sum.inl j') ∧ y ∈ vset φA φB cA cB (Sum.inl j')) ∨
    (∃ l1 l2 : Fin m, ∃ z : Fin n,
      x ∈ vset φA φB cA cB (Sum.inr l1) ∧ z ∈ vset φA φB cA cB (Sum.inr l1) ∧
      z ∈ vset φA φB cA cB (Sum.inr l2) ∧ y ∈ vset φA φB cA cB (Sum.inr l2)) ∨
    (∃ j1 j2 : Fin m, j1 ≠ j ∧ j2 ≠ j ∧ j1 ≠ j2 ∧ ∃ z : Fin n,
      x ∈ vset φA φB cA cB (Sum.inl j1) ∧ z ∈ vset φA φB cA cB (Sum.inl j1) ∧
      z ∈ vset φA φB cA cB (Sum.inl j2) ∧ y ∈ vset φA φB cA cB (Sum.inl j2)) := by
  have hx_j : x ∈ vset φA φB cA cB (Sum.inl j) := jAdj_mem_vset_left hj
  have hy_j : y ∈ vset φA φB cA cB (Sum.inl j) := jAdj_mem_vset_right hj
  have hGstar : (Gstar φA φB cA cB).Adj x y := ⟨Sum.inl j, hj⟩
  by_cases hD1 : inD1 φA φB cA cB x y
  · obtain ⟨α, β, hαβ, hxα, hyα, hxβ, hyβ⟩ := hD1
    -- At least one of α, β is distinct from Sum.inl j.
    have hother : ∃ γ : Fin m ⊕ Fin m, γ ≠ Sum.inl j ∧
        x ∈ vset φA φB cA cB γ ∧ y ∈ vset φA φB cA cB γ := by
      by_cases hα : α = Sum.inl j
      · exact ⟨β, fun hβ => hαβ (hα.trans hβ.symm), hxβ, hyβ⟩
      · exact ⟨α, hα, hxα, hyα⟩
    obtain ⟨γ, hγne, hxγ, hyγ⟩ := hother
    cases γ with
    | inr l =>
      exact Or.inl ⟨l, hxγ, hyγ⟩
    | inl j' =>
      exact Or.inr (Or.inl ⟨j', fun h => hγne (congrArg Sum.inl h), hxγ, hyγ⟩)
  · have hGp : (Gprime φA φB cA cB).Adj x y := ⟨hGstar, hD1⟩
    have hD2 : inD2 φA φB cA cB x y := by
      by_contra hnotD2
      exact hdel ⟨hGp, hnotD2⟩
    obtain ⟨T, ⟨⟨hTclique, hTcard⟩, hTnotSub⟩, hch⟩ := hD2
    obtain ⟨hxT, hyT, _, z, hzT, hzx, hzy, hTeq, hcolor⟩ := chosenEdge_spec hTcard hch
    have hxz : (Gprime φA φB cA cB).Adj x z := hTclique hxT hzT hzx.symm
    have hyz : (Gprime φA φB cA cB).Adj y z := hTclique hyT hzT hzy.symm
    by_cases hA : isAEdge φA φB cA cB x z
    · -- Both (x, z) and (y, z) are A-edges.
      have hA_yz : isAEdge φA φB cA cB y z := hcolor.mp hA
      obtain ⟨j1, hxj1, hzj1⟩ := hA
      obtain ⟨j2, hyj2, hzj2⟩ := hA_yz
      have hj1_ne_j : j1 ≠ j := by
        intro hEq
        subst hEq
        apply hTnotSub (Sum.inl j1)
        intro u hu
        rw [hTeq] at hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hx_j
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hy_j
          · rw [Finset.mem_singleton.mp hu]; exact hzj1
      have hj2_ne_j : j2 ≠ j := by
        intro hEq
        subst hEq
        apply hTnotSub (Sum.inl j2)
        intro u hu
        rw [hTeq] at hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hx_j
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hy_j
          · rw [Finset.mem_singleton.mp hu]; exact hzj2
      have hj1_ne_j2 : j1 ≠ j2 := by
        intro hEq
        subst hEq
        apply hTnotSub (Sum.inl j1)
        intro u hu
        rw [hTeq] at hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hxj1
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hyj2
          · rw [Finset.mem_singleton.mp hu]; exact hzj1
      exact Or.inr (Or.inr (Or.inr
        ⟨j1, j2, hj1_ne_j, hj2_ne_j, hj1_ne_j2, z, hxj1, hzj1, hzj2, hyj2⟩))
    · -- Both (x, z) and (y, z) are B-edges.
      have hB_xz : isBEdge φA φB cA cB x z := (isBEdge_iff_not_isAEdge hxz).mpr hA
      have hB_yz : isBEdge φA φB cA cB y z :=
        (isBEdge_iff_not_isAEdge hyz).mpr (fun h => hA (hcolor.mpr h))
      obtain ⟨l1, hxl1, hzl1⟩ := hB_xz
      obtain ⟨l2, hyl2, hzl2⟩ := hB_yz
      exact Or.inr (Or.inr (Or.inl ⟨l1, l2, z, hxl1, hzl1, hzl2, hyl2⟩))

/-- Claim 4.2 (B-side): Symmetric deterministic deletion-closure witness for a $B$-edge in block `l`
that is deleted in `msvGraph`. -/
theorem deleted_B_edge_witness {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {l : Fin m} {x y : Fin n}
    (hl : jAdj φA φB cA cB (Sum.inr l) x y)
    (hdel : ¬ (msvGraph φA φB cA cB).Adj x y) :
    (∃ j : Fin m, x ∈ vset φA φB cA cB (Sum.inl j) ∧ y ∈ vset φA φB cA cB (Sum.inl j)) ∨
    (∃ l' : Fin m, l' ≠ l ∧
      x ∈ vset φA φB cA cB (Sum.inr l') ∧ y ∈ vset φA φB cA cB (Sum.inr l')) ∨
    (∃ j1 j2 : Fin m, ∃ z : Fin n,
      x ∈ vset φA φB cA cB (Sum.inl j1) ∧ z ∈ vset φA φB cA cB (Sum.inl j1) ∧
      z ∈ vset φA φB cA cB (Sum.inl j2) ∧ y ∈ vset φA φB cA cB (Sum.inl j2)) ∨
    (∃ l1 l2 : Fin m, l1 ≠ l ∧ l2 ≠ l ∧ l1 ≠ l2 ∧ ∃ z : Fin n,
      x ∈ vset φA φB cA cB (Sum.inr l1) ∧ z ∈ vset φA φB cA cB (Sum.inr l1) ∧
      z ∈ vset φA φB cA cB (Sum.inr l2) ∧ y ∈ vset φA φB cA cB (Sum.inr l2)) := by
  have hx_l : x ∈ vset φA φB cA cB (Sum.inr l) := jAdj_mem_vset_left hl
  have hy_l : y ∈ vset φA φB cA cB (Sum.inr l) := jAdj_mem_vset_right hl
  have hGstar : (Gstar φA φB cA cB).Adj x y := ⟨Sum.inr l, hl⟩
  by_cases hD1 : inD1 φA φB cA cB x y
  · obtain ⟨α, β, hαβ, hxα, hyα, hxβ, hyβ⟩ := hD1
    have hother : ∃ γ : Fin m ⊕ Fin m, γ ≠ Sum.inr l ∧
        x ∈ vset φA φB cA cB γ ∧ y ∈ vset φA φB cA cB γ := by
      by_cases hα : α = Sum.inr l
      · exact ⟨β, fun hβ => hαβ (hα.trans hβ.symm), hxβ, hyβ⟩
      · exact ⟨α, hα, hxα, hyα⟩
    obtain ⟨γ, hγne, hxγ, hyγ⟩ := hother
    cases γ with
    | inl j =>
      exact Or.inl ⟨j, hxγ, hyγ⟩
    | inr l' =>
      exact Or.inr (Or.inl ⟨l', fun h => hγne (congrArg Sum.inr h), hxγ, hyγ⟩)
  · have hGp : (Gprime φA φB cA cB).Adj x y := ⟨hGstar, hD1⟩
    have hD2 : inD2 φA φB cA cB x y := by
      by_contra hnotD2
      exact hdel ⟨hGp, hnotD2⟩
    obtain ⟨T, ⟨⟨hTclique, hTcard⟩, hTnotSub⟩, hch⟩ := hD2
    obtain ⟨hxT, hyT, _, z, hzT, hzx, hzy, hTeq, hcolor⟩ := chosenEdge_spec hTcard hch
    have hxz : (Gprime φA φB cA cB).Adj x z := hTclique hxT hzT hzx.symm
    have hyz : (Gprime φA φB cA cB).Adj y z := hTclique hyT hzT hzy.symm
    by_cases hA : isAEdge φA φB cA cB x z
    · -- Both (x, z) and (y, z) are A-edges.
      have hA_yz : isAEdge φA φB cA cB y z := hcolor.mp hA
      obtain ⟨j1, hxj1, hzj1⟩ := hA
      obtain ⟨j2, hyj2, hzj2⟩ := hA_yz
      exact Or.inr (Or.inr (Or.inl ⟨j1, j2, z, hxj1, hzj1, hzj2, hyj2⟩))
    · -- Both (x, z) and (y, z) are B-edges.
      have hB_xz : isBEdge φA φB cA cB x z := (isBEdge_iff_not_isAEdge hxz).mpr hA
      have hB_yz : isBEdge φA φB cA cB y z :=
        (isBEdge_iff_not_isAEdge hyz).mpr (fun h => hA (hcolor.mpr h))
      obtain ⟨l1, hxl1, hzl1⟩ := hB_xz
      obtain ⟨l2, hyl2, hzl2⟩ := hB_yz
      have hl1_ne_l : l1 ≠ l := by
        intro hEq
        subst hEq
        apply hTnotSub (Sum.inr l1)
        intro u hu
        rw [hTeq] at hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hx_l
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hy_l
          · rw [Finset.mem_singleton.mp hu]; exact hzl1
      have hl2_ne_l : l2 ≠ l := by
        intro hEq
        subst hEq
        apply hTnotSub (Sum.inr l2)
        intro u hu
        rw [hTeq] at hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hx_l
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hy_l
          · rw [Finset.mem_singleton.mp hu]; exact hzl2
      have hl1_ne_l2 : l1 ≠ l2 := by
        intro hEq
        subst hEq
        apply hTnotSub (Sum.inr l1)
        intro u hu
        rw [hTeq] at hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hxl1
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hyl2
          · rw [Finset.mem_singleton.mp hu]; exact hzl1
      exact Or.inr (Or.inr (Or.inr
        ⟨l1, l2, hl1_ne_l, hl2_ne_l, hl1_ne_l2, z, hxl1, hzl1, hzl2, hyl2⟩))

/-- Direct corollary of `deleted_A_edge_witness` in terms of `closedOffDiag`:
every deleted $A$-edge in block `j` with endpoints in `S` belongs either to the $B$-closed pairs
or to the closed pairs of the $A$-blocks other than `j`. -/
theorem deleted_A_edge_mem_closedOffDiag {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {j : Fin m} {S : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ S) (hy : y ∈ S)
    (hj : jAdj φA φB cA cB (Sum.inl j) x y)
    (hdel : ¬ (msvGraph φA φB cA cB).Adj x y) :
    (x, y) ∈
      closedOffDiag (fun l : Fin m => vset φA φB cA cB (Sum.inr l)) S ∪
      closedOffDiag (fun j' : {j' : Fin m // j' ≠ j} => vset φA φB cA cB (Sum.inl j'.1)) S := by
  have hne : x ≠ y := jAdj_ne hj
  rcases deleted_A_edge_witness hj hdel with
    ⟨l, hxl, hyl⟩ |
    ⟨j', hj'ne, hxj', hyj'⟩ |
    ⟨l1, l2, z, hxl1, hzl1, hzl2, hyl2⟩ |
    ⟨j1, j2, hj1ne, hj2ne, _, z, hxj1, hzj1, hzj2, hyj2⟩
  · exact Finset.mem_union_left _
      (mem_closedOffDiag_of_mem_same hx hy hne hxl hyl)
  · exact Finset.mem_union_right _
      (mem_closedOffDiag_of_mem_same (α := ⟨j', hj'ne⟩) hx hy hne hxj' hyj')
  · exact Finset.mem_union_left _
      (mem_closedOffDiag_of_two_step hx hy hne hxl1 hzl1 hzl2 hyl2)
  · exact Finset.mem_union_right _
      (mem_closedOffDiag_of_two_step (α := ⟨j1, hj1ne⟩) (β := ⟨j2, hj2ne⟩)
        hx hy hne hxj1 hzj1 hzj2 hyj2)

/-- Direct corollary of `deleted_B_edge_witness` in terms of `closedOffDiag`:
every deleted $B$-edge in block `l` with endpoints in `S` belongs either to the $A$-closed pairs
or to the closed pairs of the $B$-blocks other than `l`. -/
theorem deleted_B_edge_mem_closedOffDiag {n N m : ℕ} {φA φB : Fin n → Fin N}
    {cA cB : Fin m → Fin N → Option (Fin 3)} {l : Fin m} {S : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ S) (hy : y ∈ S)
    (hl : jAdj φA φB cA cB (Sum.inr l) x y)
    (hdel : ¬ (msvGraph φA φB cA cB).Adj x y) :
    (x, y) ∈
      closedOffDiag (fun j : Fin m => vset φA φB cA cB (Sum.inl j)) S ∪
      closedOffDiag (fun l' : {l' : Fin m // l' ≠ l} => vset φA φB cA cB (Sum.inr l'.1)) S := by
  have hne : x ≠ y := jAdj_ne hl
  rcases deleted_B_edge_witness hl hdel with
    ⟨j, hxj, hyj⟩ |
    ⟨l', hl'ne, hxl', hyl'⟩ |
    ⟨j1, j2, z, hxj1, hzj1, hzj2, hyj2⟩ |
    ⟨l1, l2, hl1ne, hl2ne, _, z, hxl1, hzl1, hzl2, hyl2⟩
  · exact Finset.mem_union_left _
      (mem_closedOffDiag_of_mem_same hx hy hne hxj hyj)
  · exact Finset.mem_union_right _
      (mem_closedOffDiag_of_mem_same (α := ⟨l', hl'ne⟩) hx hy hne hxl' hyl')
  · exact Finset.mem_union_left _
      (mem_closedOffDiag_of_two_step hx hy hne hxj1 hzj1 hzj2 hyj2)
  · exact Finset.mem_union_right _
      (mem_closedOffDiag_of_two_step (α := ⟨l1, hl1ne⟩) (β := ⟨l2, hl2ne⟩)
        hx hy hne hxl1 hzl1 hzl2 hyl2)

end Erdos620.Upper
