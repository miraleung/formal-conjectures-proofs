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
# Shared Base Definitions and Lemmas for Erdős Problem 60 Disproof (WS45)

Provides core definitions (`C4Free`, `N4`, `N3`, `phi`, `EqNum`, `PolarityGraph`,
`ExtremizerAt`, `AssumedSeq`, `BoundedStructure`) and self-contained proofs of:
- Equivalence of `C4Free G` and `(cycleGraph 4).Free G`,
- Four-cycle count bound on adding a single edge (`N4_addEdge_le`),
- Polarity graph properties (diameter ≤ 2, edge bound for even `q`, Lemma 2.8),
- Polarity splitting construction (Lemma 2.1) for powers of two,
- Rational square-root trace lemma (Lemma 9.1),
- Combinatorial helpers (HMY Lemma 2.14, Caro–Wei independent set bound).
-/


@[expose] public section

namespace Erdos60Ws45

open SimpleGraph Finset

section BasicDefs

lemma card_filter_add_card_filter_not' {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := Finset.card_filter_add_card_filter_not (s := s) (p := p)
  exact h

/-- `G` is `C₄`-free iff any two distinct vertices have at most one common neighbor. -/
def C4Free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1

/-- Number of 4-cycle subgraphs of `G` (matches `Erdos60.erdos_60`). -/
noncomputable def N4 {V : Type*} (G : SimpleGraph V) : ℕ :=
  ({ H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }).ncard

/-- Number of triangles in `G` (unordered 3-element cliques). -/
noncomputable def N3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.powersetCard 3 |>.filter fun t =>
    ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y).card

/-- Secondary minimization objective `Φ(G) = ∑ d(v)² + 2 N₃(G)`. -/
noncomputable def phi {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (∑ v : V, G.degree v ^ 2) + 2 * N3 G

/-- Polarity edge count `E_q = q(q+1)² / 2`. -/
def EqNum (q : ℕ) : ℕ := q * (q + 1) ^ 2 / 2

lemma two_mul_EqNum {q : ℕ} (hq : Even q) : 2 * EqNum q = q * (q + 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := hq
  unfold EqNum
  have : (m + m) * (m + m + 1) ^ 2 = 2 * (m * (m + m + 1) ^ 2) := by ring
  omega

/-- Codegree of two vertices `u, v`. -/
def codeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (G.neighborFinset u ∩ G.neighborFinset v).card

lemma codeg_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    codeg G u v = codeg G v u := by
  unfold codeg
  rw [Finset.inter_comm]

lemma c4Free_iff_codeg_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    C4Free G ↔ ∀ u v : V, u ≠ v → codeg G u v ≤ 1 := Iff.rfl

/-- `C4Free G` is equivalent to `(cycleGraph 4).Free G`. -/
theorem c4Free_iff_cycleGraph_free {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : C4Free G ↔ (cycleGraph 4).Free G := by
  constructor
  · intro hfree ⟨f⟩
    have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
    have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
    have h01 : G.Adj (f 0) (f 1) := f.toHom.map_rel' (by decide)
    have h12 : G.Adj (f 1) (f 2) := f.toHom.map_rel' (by decide)
    have h23 : G.Adj (f 2) (f 3) := f.toHom.map_rel' (by decide)
    have h30 : G.Adj (f 3) (f 0) := f.toHom.map_rel' (by decide)
    have hmem1 : f 1 ∈ G.neighborFinset (f 0) ∩ G.neighborFinset (f 2) := by
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
      exact ⟨h01, h12.symm⟩
    have hmem3 : f 3 ∈ G.neighborFinset (f 0) ∩ G.neighborFinset (f 2) := by
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
      exact ⟨h30.symm, h23⟩
    have hcard : 2 ≤ (G.neighborFinset (f 0) ∩ G.neighborFinset (f 2)).card :=
      Finset.one_lt_card.mpr ⟨f 1, hmem1, f 3, hmem3, h13⟩
    exact absurd (hfree (f 0) (f 2) h02) (by omega)
  · intro hfree u v huv
    by_contra hgt
    push Not at hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
    simp only [mem_inter, mem_neighborFinset] at hx hy
    have hux : u ≠ x := hx.1.ne
    have huy : u ≠ y := hy.1.ne
    have hvx : v ≠ x := hx.2.ne
    have hvy : v ≠ y := hy.2.ne
    let g : Fin 4 → V := ![u, x, v, y]
    have hinj : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
      · exact absurd hij hux
      · exact absurd hij huv
      · exact absurd hij huy
      · exact absurd hij.symm hux
      · exact absurd hij hvx.symm
      · exact absurd hij hxy
      · exact absurd hij.symm huv
      · exact absurd hij hvx
      · exact absurd hij hvy
      · exact absurd hij.symm huy
      · exact absurd hij.symm hxy
      · exact absurd hij.symm hvy
    refine hfree ⟨⟨⟨g, ?_⟩, hinj⟩⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide))
    · exact hx.1
    · exact hy.1
    · exact hx.1.symm
    · exact hx.2.symm
    · exact hx.2
    · exact hy.2
    · exact hy.1.symm
    · exact hy.2.symm

end BasicDefs

section FourCycleCounting

/-- Adjoin a single edge `{v, w}` to `G`. -/
def addEdge {V : Type*} (G : SimpleGraph V) (v w : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(v, w)}

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) :
    DecidableRel (addEdge G v w).Adj := by
  intro a b
  unfold addEdge
  simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  infer_instance

lemma addEdge_adj {V : Type*} (G : SimpleGraph V) (v w a b : V) :
    (addEdge G v w).Adj a b ↔
      G.Adj a b ∨ ((a = v ∧ b = w ∨ a = w ∧ b = v) ∧ a ≠ b) := by
  simp [addEdge, SimpleGraph.fromEdgeSet_adj]

lemma card_edgeFinset_addEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v w : V} (hne : v ≠ w) (hnadj : ¬ G.Adj v w) :
    (addEdge G v w).edgeFinset.card = G.edgeFinset.card + 1 := by
  classical
  have hmem : s(v, w) ∉ G.edgeFinset := by simp [hnadj]
  have heq : (addEdge G v w).edgeFinset = insert s(v, w) G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset, mem_insert, mem_edgeFinset]
      change (addEdge G v w).Adj a b ↔ s(a, b) = s(v, w) ∨ G.Adj a b
      rw [addEdge_adj, Sym2.eq_iff]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · refine Or.inr ⟨h, ?_⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · exact hne.symm
        · exact Or.inl h
  rw [heq, Finset.card_insert_of_notMem hmem]

/-- A 4-cycle subgraph `H'` of `G` has 4 vertices and 4 edges; if `G` is `C₄`-free and we add
one edge `vw`, every 4-cycle subgraph of `addEdge G v w` uses `vw` and corresponds uniquely to
an ordered pair `(x, y)` with `G.Adj v x`, `G.Adj x y`, `G.Adj y w`, `x ≠ w`, `y ≠ v`. -/
theorem N4_addEdge_le_paths3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    {v w : V} (hne : v ≠ w) (hnadj : ¬ G.Adj v w) :
    N4 (addEdge G v w) ≤
      ((G.neighborFinset v ×ˢ G.neighborFinset w).filter fun p => G.Adj p.1 p.2).card := by
  classical
  let G' := addEdge G v w
  let S : Set G'.Subgraph := { H' : G'.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }
  let P : Finset (V × V) :=
    (G.neighborFinset v ×ˢ G.neighborFinset w).filter fun p => G.Adj p.1 p.2
  have hSfin : S.Finite := Set.toFinite S
  suffices ∃ f : S → P, Function.Injective f by
    obtain ⟨f, hf⟩ := this
    have hle : Fintype.card S ≤ Fintype.card P := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe] at hle
    have hS : N4 G' = Fintype.card S := by
      simp [N4, S, Set.ncard_eq_toFinset_card _ hSfin]
    change N4 G' ≤ P.card
    omega
  have hex : ∀ H' : S, ∃ p : P,
      H'.1.verts = {v, w, p.1.1, p.1.2} ∧
      (∀ a b : V, H'.1.Adj a b ↔
        (a = v ∧ b = w) ∨ (a = w ∧ b = v) ∨
        (a = v ∧ b = p.1.1) ∨ (a = p.1.1 ∧ b = v) ∨
        (a = p.1.1 ∧ b = p.1.2) ∨ (a = p.1.2 ∧ b = p.1.1) ∨
        (a = p.1.2 ∧ b = w) ∨ (a = w ∧ b = p.1.2)) := by
    rintro ⟨H', ⟨e⟩⟩
    have hnotG : ∃ a b : V, H'.Adj a b ∧ ¬ G.Adj a b := by
      by_contra hall
      push Not at hall
      have hcopy : (cycleGraph 4) ⊑ G := by
        refine ⟨⟨⟨fun i => (e.symm i).1, ?_⟩,
          fun i j hij => e.symm.injective (Subtype.ext hij)⟩⟩
        intro a b hab
        exact hall _ _ ((H'.coe_adj _ _).mp (e.symm.map_rel_iff.mpr hab))
      exact (c4Free_iff_cycleGraph_free G).mp hfree hcopy
    obtain ⟨a0, b0, habH, habnG⟩ := hnotG
    have habG' : G'.Adj a0 b0 := H'.adj_sub habH
    have hvw_ab : (a0 = v ∧ b0 = w) ∨ (a0 = w ∧ b0 = v) := by
      rcases (addEdge_adj G v w a0 b0).mp habG' with h | ⟨h, _⟩
      · exact absurd h habnG
      · exact h
    have hvH : v ∈ H'.verts := by
      rcases hvw_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact H'.edge_vert habH
      · exact H'.edge_vert habH.symm
    have hwH : w ∈ H'.verts := by
      rcases hvw_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact H'.edge_vert habH.symm
      · exact H'.edge_vert habH
    have hvwH : H'.Adj v w := by
      rcases hvw_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact habH
      · exact habH.symm
    let iv : Fin 4 := e ⟨v, hvH⟩
    let iw : Fin 4 := e ⟨w, hwH⟩
    have hivw : (cycleGraph 4).Adj iv iw := e.map_rel_iff.mpr hvwH
    have hcyc_next : ∀ i j : Fin 4, (cycleGraph 4).Adj i j →
        ∃ k l : Fin 4,
          i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
          (∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l) ∧
          (∀ t1 t2 : Fin 4, (cycleGraph 4).Adj t1 t2 ↔
            (t1 = i ∧ t2 = j) ∨ (t1 = j ∧ t2 = i) ∨
            (t1 = i ∧ t2 = k) ∨ (t1 = k ∧ t2 = i) ∨
            (t1 = k ∧ t2 = l) ∨ (t1 = l ∧ t2 = k) ∨
            (t1 = l ∧ t2 = j) ∨ (t1 = j ∧ t2 = l)) := by
      decide
    obtain ⟨ik, il, hne_ij, hne_ik, hne_il, hne_jk, hne_jl, hne_kl, hcov, hadj4⟩ :=
      hcyc_next iv iw hivw
    let x : V := (e.symm ik).1
    let y : V := (e.symm il).1
    have hev : (e.symm iv).1 = v := by simp [iv]
    have hew : (e.symm iw).1 = w := by simp [iw]
    have hverts : H'.verts = {v, w, x, y} := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hz
        rcases hcov (e ⟨z, hz⟩) with h | h | h | h
        · left; have := congrArg (fun t => (e.symm t).1) h; simpa [hev] using this
        · right; left; have := congrArg (fun t => (e.symm t).1) h; simpa [hew] using this
        · right; right; left; have := congrArg (fun t => (e.symm t).1) h; simpa [x] using this
        · right; right; right; have := congrArg (fun t => (e.symm t).1) h; simpa [y] using this
      · rintro (rfl | rfl | rfl | rfl)
        · exact hvH
        · exact hwH
        · exact (e.symm ik).2
        · exact (e.symm il).2
    have hadj_iff : ∀ a b : V, H'.Adj a b ↔
        (a = v ∧ b = w) ∨ (a = w ∧ b = v) ∨
        (a = v ∧ b = x) ∨ (a = x ∧ b = v) ∨
        (a = x ∧ b = y) ∨ (a = y ∧ b = x) ∨
        (a = y ∧ b = w) ∨ (a = w ∧ b = y) := by
      intro a b
      constructor
      · intro hab
        have ha : a ∈ H'.verts := H'.edge_vert hab
        have hb : b ∈ H'.verts := H'.edge_vert hab.symm
        have h4 : (cycleGraph 4).Adj (e ⟨a, ha⟩) (e ⟨b, hb⟩) := e.map_rel_iff.mpr hab
        have map_eq : ∀ (u : V) (hu : u ∈ H'.verts) (t : Fin 4),
            e ⟨u, hu⟩ = t → u = (e.symm t).1 := fun u hu t ht => by
          have := congrArg (fun s => (e.symm s).1) ht; simpa using this
        rcases (hadj4 _ _).mp h4 with
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by rw [map_eq a ha iv h1, hev], by rw [map_eq b hb iw h2, hew]⟩
        · exact Or.inr (Or.inl
            ⟨by rw [map_eq a ha iw h1, hew], by rw [map_eq b hb iv h2, hev]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by rw [map_eq a ha iv h1, hev], map_eq b hb ik h2⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨map_eq a ha ik h1, by rw [map_eq b hb iv h2, hev]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨map_eq a ha ik h1, map_eq b hb il h2⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨map_eq a ha il h1, map_eq b hb ik h2⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨map_eq a ha il h1, by rw [map_eq b hb iw h2, hew]⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨by rw [map_eq a ha iw h1, hew], map_eq b hb il h2⟩))))))
      · have hmk : ∀ t1 t2 : Fin 4, (cycleGraph 4).Adj t1 t2 →
            H'.Adj (e.symm t1).1 (e.symm t2).1 := fun t1 t2 h =>
          (H'.coe_adj _ _).mp (e.symm.map_rel_iff.mpr h)
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hvwH
        · exact hvwH.symm
        · have h := hmk iv ik ((hadj4 iv ik).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
          rwa [hev] at h
        · have h :=
            hmk ik iv ((hadj4 ik iv).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
          rwa [hev] at h
        · exact hmk ik il ((hadj4 ik il).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
        · exact hmk il ik ((hadj4 il ik).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
        · have h := hmk il iw ((hadj4 il iw).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
          rwa [hew] at h
        · have h := hmk iw il ((hadj4 iw il).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))
          rwa [hew] at h
    have hne_vx : x ≠ v := fun h => hne_ik (e.symm.injective (Subtype.ext (by simp [hev, x, h])))
    have hne_wx : x ≠ w := fun h => hne_jk (e.symm.injective (Subtype.ext (by simp [hew, x, h])))
    have hne_vy : y ≠ v := fun h => hne_il (e.symm.injective (Subtype.ext (by simp [hev, y, h])))
    have hne_wy : y ≠ w := fun h => hne_jl (e.symm.injective (Subtype.ext (by simp [hew, y, h])))
    have hvxG : G.Adj v x := by
      have hH := (hadj_iff v x).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      rcases (addEdge_adj G v w v x).mp (H'.adj_sub hH) with h | ⟨h, _⟩
      · exact h
      · rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h hne_wx
        · exact absurd h hne
    have hxyG : G.Adj x y := by
      have hH := (hadj_iff x y).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      rcases (addEdge_adj G v w x y).mp (H'.adj_sub hH) with h | ⟨h, _⟩
      · exact h
      · rcases h with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hne_vx
        · exact absurd h hne_wx
    have hywG : G.Adj y w := by
      have hH := (hadj_iff y w).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
      rcases (addEdge_adj G v w y w).mp (H'.adj_sub hH) with h | ⟨h, _⟩
      · exact h
      · rcases h with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h hne_vy
        · exact absurd h hne_wy
    refine ⟨⟨(x, y), ?_⟩, hverts, hadj_iff⟩
    simp [P, hvxG, hywG.symm, hxyG]
  choose f hf using hex
  refine ⟨f, ?_⟩
  intro H1 H2 hEq
  apply Subtype.ext
  apply SimpleGraph.Subgraph.ext
  · rw [(hf H1).1, (hf H2).1, hEq]
  · ext a b
    rw [(hf H1).2, (hf H2).2, hEq]

/-- Equation (2.1): if `r` neighbors of `w` have codegree zero with `v`, then
`N₄(G + vw) ≤ d(w) - r`. -/
theorem N4_addEdge_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G)
    {v w : V} (hne : v ≠ w) (hnadj : ¬ G.Adj v w) :
    N4 (addEdge G v w) ≤
      G.degree w - (G.neighborFinset w |>.filter fun y => codeg G v y = 0).card := by
  classical
  have h1 := N4_addEdge_le_paths3 G hfree hne hnadj
  let P := (G.neighborFinset v ×ˢ G.neighborFinset w).filter fun p => G.Adj p.1 p.2
  let Q := (G.neighborFinset w).filter fun y => codeg G v y ≠ 0
  have hcard : P.card ≤ Q.card := by
    have himg : P.image Prod.snd ⊆ Q := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨x, y'⟩, hp, rfl⟩
      simp only [P, mem_filter, mem_product, mem_neighborFinset] at hp
      rw [mem_filter, mem_neighborFinset]
      refine ⟨hp.1.2, ?_⟩
      unfold codeg
      refine Finset.card_ne_zero.mpr ⟨x, ?_⟩
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
      exact ⟨hp.1.1, hp.2.symm⟩
    have hinj : Set.InjOn Prod.snd (P : Set (V × V)) := by
      rintro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq
      simp only at heq
      subst heq
      simp only [P, mem_coe, mem_filter, mem_product, mem_neighborFinset] at hp1 hp2
      have hvy : v ≠ y1 := fun h => hnadj (h ▸ hp1.1.2.symm)
      have hx1 : x1 ∈ G.neighborFinset v ∩ G.neighborFinset y1 := by
        rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
        exact ⟨hp1.1.1, hp1.2.symm⟩
      have hx2 : x2 ∈ G.neighborFinset v ∩ G.neighborFinset y1 := by
        rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
        exact ⟨hp2.1.1, hp2.2.symm⟩
      by_contra hne_p
      have hne_x : x1 ≠ x2 := fun h => hne_p (by rw [h])
      have h2 := Finset.one_lt_card.mpr ⟨x1, hx1, x2, hx2, hne_x⟩
      exact absurd (hfree v y1 hvy) (by omega)
    calc P.card = (P.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Q.card := Finset.card_le_card himg
  have hQ : Q.card =
      G.degree w - (G.neighborFinset w |>.filter fun y => codeg G v y = 0).card := by
    have hpart := card_filter_add_card_filter_not'
      (s := G.neighborFinset w) (p := fun y => codeg G v y = 0)
    rw [card_neighborFinset_eq_degree] at hpart
    have hQeq : Q.card = ((G.neighborFinset w).filter fun y => ¬ codeg G v y = 0).card := rfl
    omega
  have h1' : N4 (addEdge G v w) ≤ P.card := h1
  omega

end FourCycleCounting

section PolarityGraphAPI

/-- A polarity of a projective plane of order `q` on vertex type `V`, together with its
associated polarity graph. -/
structure PolarityGraph (q : ℕ) (V : Type*) [Fintype V] [DecidableEq V] where
  card_V : Fintype.card V = q ^ 2 + q + 1
  line : V → Finset V
  line_card : ∀ u, (line u).card = q + 1
  symm : ∀ u v, v ∈ line u ↔ u ∈ line v
  inter_card : ∀ u v, u ≠ v → (line u ∩ line v).card = 1

namespace PolarityGraph

variable {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (P : PolarityGraph q V)

/-- The polarity graph `G(π)`: distinct `u, v` are adjacent iff `v ∈ π(u)`. -/
def graph : SimpleGraph V where
  Adj u v := u ≠ v ∧ v ∈ P.line u
  symm := ⟨fun u v h => ⟨h.1.symm, (P.symm u v).mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel P.graph.Adj := fun u v => by
  unfold PolarityGraph.graph
  infer_instance

lemma graph_adj_iff (u v : V) : P.graph.Adj u v ↔ u ≠ v ∧ v ∈ P.line u := Iff.rfl

lemma neighborFinset_eq (u : V) : P.graph.neighborFinset u = (P.line u).erase u := by
  ext v
  rw [mem_neighborFinset, mem_erase, graph_adj_iff, ne_comm]

/-- A polarity graph is `C₄`-free. -/
theorem c4free : C4Free P.graph := by
  intro u v huv
  have hsub : P.graph.neighborFinset u ∩ P.graph.neighborFinset v ⊆ P.line u ∩ P.line v := by
    intro w hw
    simp only [mem_inter, neighborFinset_eq, mem_erase] at hw ⊢
    exact ⟨hw.1.2, hw.2.2⟩
  calc (P.graph.neighborFinset u ∩ P.graph.neighborFinset v).card
      ≤ (P.line u ∩ P.line v).card := Finset.card_le_card hsub
    _ = 1 := P.inter_card u v huv

/-- A polarity graph has diameter at most 2: any two distinct vertices are adjacent or share
a common neighbor. -/
theorem diam_le_two {u v : V} (huv : u ≠ v) :
    P.graph.Adj u v ∨ ∃ w : V, P.graph.Adj u w ∧ P.graph.Adj w v := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (P.inter_card u v huv)
  have hw_mem : w ∈ P.line u ∩ P.line v := by rw [hw]; simp
  simp only [mem_inter] at hw_mem
  by_cases hwu : w = u
  · left
    exact ⟨huv, (P.symm v u).mp (hwu ▸ hw_mem.2)⟩
  · by_cases hwv : w = v
    · left
      exact ⟨huv, hwv ▸ hw_mem.1⟩
    · right
      exact ⟨w, ⟨Ne.symm hwu, hw_mem.1⟩, ⟨hwv, (P.symm v w).mp hw_mem.2⟩⟩

lemma abs_indep {u v : V} (hu : u ∈ P.line u) (hv : v ∈ P.line v) : ¬ P.graph.Adj u v := by
  intro hadj
  have h1 : u ∈ P.line u ∩ P.line v := mem_inter.mpr ⟨hu, (P.symm u v).mp hadj.2⟩
  have h2 : v ∈ P.line u ∩ P.line v := mem_inter.mpr ⟨hadj.2, hv⟩
  have hcard : 2 ≤ (P.line u ∩ P.line v).card :=
    Finset.one_lt_card.mpr ⟨u, h1, v, h2, hadj.1⟩
  have := P.inter_card u v hadj.1
  omega

/-- Every non-absolute vertex in an even-order polarity graph has an absolute neighbor. -/
lemma exists_abs_neighbor_of_even (hq : Even q) {v : V} (hv : v ∉ P.line v) :
    ∃ u ∈ P.line v, u ∈ P.line u := by
  by_contra hno
  push Not at hno
  let L : Finset V := P.line v
  let H : SimpleGraph L := P.graph.induce (L : Set V)
  have hdeg1 : ∀ w : L, H.degree w = 1 := by
    intro ⟨w, hw⟩
    have hwne : w ≠ v := fun h => by rw [h] at hw; exact hv hw
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (P.inter_card v w hwne.symm)
    have hzm : z ∈ L ∩ P.line w := by rw [hz]; simp
    simp only [mem_inter] at hzm
    have hzw : z ≠ w := fun h => hno w hw (h ▸ hzm.2)
    rw [← card_neighborFinset_eq_degree]
    have hnf : H.neighborFinset ⟨w, hw⟩ = {⟨z, hzm.1⟩} := by
      ext ⟨w', hw'⟩
      simp only [mem_neighborFinset, mem_singleton, Subtype.mk.injEq, H, SimpleGraph.induce_adj,
        graph_adj_iff]
      constructor
      · rintro ⟨_, hww'⟩
        have hmem : w' ∈ L ∩ P.line w := mem_inter.mpr ⟨hw', hww'⟩
        rw [hz, mem_singleton] at hmem
        exact hmem
      · rintro rfl
        exact ⟨hzw.symm, hzm.2⟩
    rw [hnf, card_singleton]
  have hhs := H.sum_degrees_eq_twice_card_edges
  have hsum : ∑ w : L, H.degree w = q + 1 := by
    simp_rw [hdeg1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
    exact P.line_card v
  rw [hsum] at hhs
  obtain ⟨m, hm⟩ := hq
  omega

/-- For even `q`, a polarity graph of order `q` has at least `q + 1` absolute points and
at most `E_q = q(q+1)²/2` edges. -/
theorem card_edges_le (hq : Even q) : P.graph.edgeFinset.card ≤ EqNum q := by
  let A : Finset V := Finset.univ.filter fun u => u ∈ P.line u
  let B : Finset V := Finset.univ.filter fun u => u ∉ P.line u
  have hpart : A.card + B.card = q ^ 2 + q + 1 := by
    rw [← P.card_V]
    exact card_filter_add_card_filter_not' Finset.univ (fun u => u ∈ P.line u)
  -- Double count edges between A and B
  have hAB_lo : B.card ≤ ∑ v ∈ B, (A.filter fun u => P.graph.Adj v u).card := by
    calc B.card = ∑ _v ∈ B, 1 := by simp
      _ ≤ ∑ v ∈ B, (A.filter fun u => P.graph.Adj v u).card := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hv' : v ∉ P.line v := (mem_filter.mp hv).2
        obtain ⟨u, huv, huu⟩ := P.exists_abs_neighbor_of_even hq hv'
        refine Finset.card_pos.mpr
          ⟨u, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ u, huu⟩, ?_⟩⟩
        exact ⟨fun h => hv' (h ▸ huu), huv⟩
  have hAB_eq : (∑ v ∈ B, (A.filter fun u => P.graph.Adj v u).card) =
      ∑ u ∈ A, (B.filter fun v => P.graph.Adj u v).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [adj_comm]
  have hAB_hi : (∑ u ∈ A, (B.filter fun v => P.graph.Adj u v).card) ≤ A.card * q := by
    calc (∑ u ∈ A, (B.filter fun v => P.graph.Adj u v).card)
        ≤ ∑ u ∈ A, q := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu' : u ∈ P.line u := (mem_filter.mp hu).2
          have hsub : B.filter (fun v => P.graph.Adj u v) ⊆ (P.line u).erase u := by
            intro v hv
            simp only [mem_filter, graph_adj_iff] at hv
            exact mem_erase.mpr ⟨hv.2.1.symm, hv.2.2⟩
          calc (B.filter fun v => P.graph.Adj u v).card
              ≤ ((P.line u).erase u).card := Finset.card_le_card hsub
            _ = q := by rw [card_erase_of_mem hu', P.line_card u]; omega
      _ = A.card * q := by simp
  have hA_ge : q + 1 ≤ A.card := by nlinarith
  have hdeg_sum : 2 * P.graph.edgeFinset.card =
      (q ^ 2 + q + 1) * (q + 1) - A.card := by
    have hhs := P.graph.sum_degrees_eq_twice_card_edges
    have hdeg_each : ∀ v : V, P.graph.degree v =
        if v ∈ P.line v then q else q + 1 := by
      intro v
      rw [← card_neighborFinset_eq_degree, P.neighborFinset_eq v]
      split_ifs with hv
      · rw [card_erase_of_mem hv, P.line_card v]; omega
      · rw [erase_eq_of_notMem hv, P.line_card v]
    have hsum_deg : ∑ v : V, P.graph.degree v = A.card * q + B.card * (q + 1) := by
      simp_rw [hdeg_each]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    rw [← hhs, hsum_deg]
    have hsub : A.card ≤ (q ^ 2 + q + 1) * (q + 1) := by nlinarith
    zify [hsub]
    zify at hpart
    have hB : (B.card : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) + 1 - (A.card : ℤ) := by linarith
    rw [hB]
    ring
  have h2Eq := two_mul_EqNum hq
  have : 2 * P.graph.edgeFinset.card ≤ 2 * EqNum q := by
    rw [hdeg_sum, h2Eq]
    have hle : A.card ≤ (q ^ 2 + q + 1) * (q + 1) := by
      have : A.card ≤ q ^ 2 + q + 1 := by omega
      nlinarith
    zify [hle]
    nlinarith
  omega

/-- HMY Lemma 2.8 (edge-deletion consequence): if `u ≠ v` is a non-edge of `P.graph`, and
`H ≤ P.graph ⊔ {uv}` is `C₄`-free with `H.Adj u v`, then `P.graph` has at least `q - 1` edges
not in `H`. -/
theorem lemma_2_8_missing_edges {u v : V} (huv : u ≠ v) (hnadj : ¬ P.graph.Adj u v)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hfree : C4Free H)
    (hsub : H ≤ addEdge P.graph u v) (huvH : H.Adj u v) :
    q - 1 ≤ (P.graph.edgeFinset \ H.edgeFinset).card := by
  obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp (P.inter_card u v huv)
  have hw0m : w0 ∈ P.line u ∩ P.line v := by rw [hw0]; simp
  simp only [mem_inter] at hw0m
  have hu_nline_v : u ∉ P.line v := fun h => hnadj ⟨huv, (P.symm v u).mp h⟩
  have hv_nline_u : v ∉ P.line u := fun h => hnadj ⟨huv, h⟩
  let S : Finset V := (P.graph.neighborFinset u).erase w0
  have hScard : q - 1 ≤ S.card := by
    have hdu : q ≤ P.graph.degree u := by
      rw [← card_neighborFinset_eq_degree, P.neighborFinset_eq u]
      have := P.line_card u
      have := Finset.card_erase_le (s := P.line u) (a := u)
      by_cases hu : u ∈ P.line u
      · rw [card_erase_of_mem hu, P.line_card u]; omega
      · rw [erase_eq_of_notMem hu, P.line_card u]; omega
    rw [← card_neighborFinset_eq_degree] at hdu
    have hpred := Finset.pred_card_le_card_erase (s := P.graph.neighborFinset u) (a := w0)
    change q - 1 ≤ ((P.graph.neighborFinset u).erase w0).card
    omega
  -- For each x ∈ S, find unique y(x) ∈ P.line x ∩ P.line v,
  -- forming a C₄ u-x-y(x)-v-u in P+uv.
  have hy_ex : ∀ x ∈ S, ∃ y : V, y ∈ P.line x ∩ P.line v ∧
      P.graph.Adj u x ∧ P.graph.Adj x y ∧ P.graph.Adj y v ∧
      y ≠ u ∧ y ≠ v ∧ y ≠ x := by
    intro x hx
    simp only [S, mem_erase, mem_neighborFinset, graph_adj_iff] at hx
    have hxv : x ≠ v := fun h => hv_nline_u (h ▸ hx.2.2)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (P.inter_card x v hxv)
    have hym : y ∈ P.line x ∩ P.line v := by rw [hy]; simp
    simp only [mem_inter] at hym
    have hyu : y ≠ u := fun h => hu_nline_v (h ▸ hym.2)
    have hyv : y ≠ v := by
      intro h; subst h
      have : x ∈ P.line y := (P.symm x y).mp hym.1
      have : x ∈ P.line u ∩ P.line y := mem_inter.mpr ⟨hx.2.2, this⟩
      rw [hw0, mem_singleton] at this
      exact hx.1 this
    have hyx : y ≠ x := by
      intro h; subst h
      have : y ∈ P.line u ∩ P.line v := mem_inter.mpr ⟨hx.2.2, hym.2⟩
      rw [hw0, mem_singleton] at this
      exact hx.1 this
    exact ⟨y, mem_inter.mpr hym, hx.2, ⟨hyx.symm, hym.1⟩,
      ⟨hyv, (P.symm v y).mp hym.2⟩, hyu, hyv, hyx⟩
  choose y hy using hy_ex
  -- For each x ∈ S, one of the three edges {u,x}, {x,y x}, {y x,v} must be missing from H.
  have hmiss : ∀ x (hx : x ∈ S), ∃ e ∈ P.graph.edgeFinset \ H.edgeFinset,
      e = s(u, x) ∨ e = s(x, y x hx) ∨ e = s(y x hx, v) := by
    intro x hx
    obtain ⟨_, hux, hxy, hyv, hyu, hyvne, hyx⟩ := hy x hx
    by_contra hall
    push Not at hall
    have h1 : H.Adj u x := by
      by_contra hn
      exact (hall s(u, x) (mem_sdiff.mpr ⟨mem_edgeFinset.mpr hux, by simp [hn]⟩)).1 rfl
    have h2 : H.Adj x (y x hx) := by
      by_contra hn
      exact (hall s(x, y x hx) (mem_sdiff.mpr ⟨mem_edgeFinset.mpr hxy, by simp [hn]⟩)).2.1 rfl
    have h3 : H.Adj (y x hx) v := by
      by_contra hn
      exact (hall s(y x hx, v) (mem_sdiff.mpr ⟨mem_edgeFinset.mpr hyv, by simp [hn]⟩)).2.2 rfl
    have hxv : x ≠ v := fun h => hv_nline_u (h ▸ (P.graph_adj_iff u x).mp hux |>.2)
    have hmem_u : u ∈ H.neighborFinset x ∩ H.neighborFinset v := by
      simp [h1.symm, huvH.symm]
    have hmem_y : y x hx ∈ H.neighborFinset x ∩ H.neighborFinset v := by
      simp [h2, h3.symm]
    have h2c := Finset.one_lt_card.mpr ⟨u, hmem_u, y x hx, hmem_y, hyu.symm⟩
    exact absurd (hfree x v hxv) (by omega)
  choose e he_mem he_cases using hmiss
  -- Show x ↦ e x is injective on S
  have hinj : ∀ x1 (hx1 : x1 ∈ S) x2 (hx2 : x2 ∈ S), e x1 hx1 = e x2 hx2 → x1 = x2 := by
    intro x1 hx1 x2 hx2 heq
    have hy_inj : y x1 hx1 = y x2 hx2 → x1 = x2 := by
      intro hy_eq
      obtain ⟨hym1, hux1, hxy1, _, hyu1, _, _⟩ := hy x1 hx1
      obtain ⟨hym2, hux2, hxy2, _, _, _, _⟩ := hy x2 hx2
      have h1 : x1 ∈ P.line u ∩ P.line (y x1 hx1) :=
        mem_inter.mpr ⟨hux1.2, (P.symm x1 _).mp hxy1.2⟩
      have h2 : x2 ∈ P.line u ∩ P.line (y x1 hx1) :=
        mem_inter.mpr ⟨hux2.2, hy_eq ▸ (P.symm x2 _).mp hxy2.2⟩
      have hc := P.inter_card u (y x1 hx1) hyu1.symm
      by_contra hne
      have := Finset.one_lt_card.mpr ⟨x1, h1, x2, h2, hne⟩
      omega
    obtain ⟨_, hux1, _, _, hyu1, hyv1, hyx1⟩ := hy x1 hx1
    obtain ⟨_, hux2, _, _, hyu2, hyv2, hyx2⟩ := hy x2 hx2
    have hxv1 : x1 ≠ v := fun h => hv_nline_u (h ▸ hux1.2)
    have hxv2 : x2 ≠ v := fun h => hv_nline_u (h ▸ hux2.2)
    have hxu1 : x1 ≠ u := hux1.1.symm
    have hxu2 : x2 ≠ u := hux2.1.symm
    rcases he_cases x1 hx1 with h1 | h1 | h1 <;> rcases he_cases x2 hx2 with h2 | h2 | h2
    · rw [h1, h2, Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h hxu2.symm
    · rw [h1, h2, Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h.symm hxu2
      · exact absurd h.symm hyu2
    · rw [h1, h2, Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h.symm hyu2
      · exact absurd h huv
    · rw [h1, h2, Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h hxu1
      · exact absurd h hyu1
    · rw [h1, h2, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨hxy, hyx⟩
      · rfl
      · -- x1 = y x2 and y x1 = x2; impossible since y x2 ∈ P.line v implies
        -- x1 ∈ P.line u ∩ P.line v = {w0}
        have hm := (hy x2 hx2).1
        rw [← hxy] at hm
        have : x1 ∈ P.line u ∩ P.line v := mem_inter.mpr ⟨hux1.2, (mem_inter.mp hm).2⟩
        rw [hw0, mem_singleton] at this
        exact absurd this (mem_erase.mp hx1).1
    · rw [h1, h2, Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h hyv1
      · exact absurd h hxv1
    · rw [h1, h2, Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h hyu1
      · exact absurd h.symm huv
    · rw [h1, h2, Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact absurd h.symm hyv2
      · exact absurd h.symm hxv2
    · rw [h1, h2, Sym2.eq_iff] at heq
      rcases heq with ⟨hy_eq, _⟩ | ⟨h, _⟩
      · exact hy_inj hy_eq
      · exact absurd h hyv1
  let img := S.attach.image fun x => e x.1 x.2
  have himg_sub : img ⊆ P.graph.edgeFinset \ H.edgeFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    exact he_mem x.1 x.2
  have himg_card : img.card = S.card := by
    rw [Finset.card_image_of_injective _ (fun x1 x2 h => Subtype.ext (hinj x1.1 x1.2 x2.1 x2.2 h)),
      Finset.card_attach]
  calc q - 1 ≤ S.card := hScard
    _ = img.card := himg_card.symm
    _ ≤ (P.graph.edgeFinset \ H.edgeFinset).card := Finset.card_le_card himg_sub

end PolarityGraph

end PolarityGraphAPI

section PolaritySplitting

/-- Normalized projective plane points `PG(2, F)`: `(1, x, y)`, `(0, 1, y)`, `(0, 0, 1)`. -/
abbrev PGPoint (F : Type*) := (F × F) ⊕ Option F

/-- Coordinate representative of a `PGPoint F` in `F × F × F`. -/
def pgRep {F : Type*} [Zero F] [One F] : PGPoint F → F × F × F
  | Sum.inl (x, y) => (1, x, y)
  | Sum.inr (some y) => (0, 1, y)
  | Sum.inr none => (0, 0, 1)

/-- Standard dot product of two representatives. -/
def pgDot {F : Type*} [Ring F] (p q : PGPoint F) : F :=
  let (a1, a2, a3) := pgRep p
  let (b1, b2, b3) := pgRep q
  a1 * b1 + a2 * b2 + a3 * b3

lemma pgDot_comm {F : Type*} [CommRing F] (p q : PGPoint F) : pgDot p q = pgDot q p := by
  unfold pgDot
  rcases pgRep p with ⟨a1, a2, a3⟩
  rcases pgRep q with ⟨b1, b2, b3⟩
  ring

/-- Orthogonal polarity graph on `PG(2, F)` for a finite field `F`. -/
def orthPolarityGraph (F : Type*) [Field F] : SimpleGraph (PGPoint F) where
  Adj p q := p ≠ q ∧ pgDot p q = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [pgDot_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {F : Type*} [Field F] [DecidableEq F] : DecidableRel (orthPolarityGraph F).Adj := by
  intro p q
  unfold orthPolarityGraph
  infer_instance

lemma pgRep_ne_zero {F : Type*} [Field F] (p : PGPoint F) :
    (pgRep p).1 ≠ 0 ∨ (pgRep p).2.1 ≠ 0 ∨ (pgRep p).2.2 ≠ 0 := by
  rcases p with ⟨x, y⟩ | (_ | y) <;> simp [pgRep]

lemma pgRep_linIndep {F : Type*} [Field F] {p q : PGPoint F} (hpq : p ≠ q)
    {c d : F} (h1 : c * (pgRep p).1 + d * (pgRep q).1 = 0)
    (h2 : c * (pgRep p).2.1 + d * (pgRep q).2.1 = 0)
    (h3 : c * (pgRep p).2.2 + d * (pgRep q).2.2 = 0) : c = 0 ∧ d = 0 := by
  rcases p with ⟨x1, y1⟩ | (_ | y1) <;> rcases q with ⟨x2, y2⟩ | (_ | y2) <;>
    simp only [pgRep, mul_one, mul_zero, zero_add, add_zero] at h1 h2 h3
  · have hcd : c = -d := eq_neg_of_add_eq_zero_left h1
    subst hcd
    by_cases hd : d = 0
    · simp [hd]
    · have hx : x1 = x2 := by
        have : d * (x2 - x1) = 0 := by linear_combination h2
        exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd)).symm
      have hy : y1 = y2 := by
        have : d * (y2 - y1) = 0 := by linear_combination h3
        exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd)).symm
      exact absurd (by rw [hx, hy]) hpq
  · subst h1; simp at h3; exact ⟨rfl, h3⟩
  · subst h1; simp at h2; exact ⟨rfl, h2⟩
  · subst h1; simp at h3; exact ⟨h3, rfl⟩
  · exact absurd rfl hpq
  · subst h2; simp at h3; exact ⟨h3, rfl⟩
  · subst h1; simp at h2; exact ⟨h2, rfl⟩
  · subst h2; simp at h3; exact ⟨rfl, h3⟩
  · have hcd : c = -d := eq_neg_of_add_eq_zero_left h2
    subst hcd
    by_cases hd : d = 0
    · simp [hd]
    · have hy : y1 = y2 := by
        have : d * (y2 - y1) = 0 := by linear_combination h3
        exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd)).symm
      exact absurd (by rw [hy]) hpq

lemma orthPolarityGraph_c4free (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    C4Free (orthPolarityGraph F) := by
  intro p q hpq
  by_contra hgt
  push Not at hgt
  obtain ⟨r1, hr1, r2, hr2, hr12⟩ := Finset.one_lt_card.mp hgt
  rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hr1 hr2
  -- p, q are orthogonal to linearly independent r1, r2, so p and q lie in the 1D kernel
  -- of the 2x3 matrix [pgRep r1; pgRep r2], contradicting p ≠ q.
  -- Compute cross product of pgRep r1 and pgRep r2!
  rcases hr1 with ⟨⟨_, hd1p⟩, ⟨_, hd1q⟩⟩
  rcases hr2 with ⟨⟨_, hd2p⟩, ⟨_, hd2q⟩⟩
  dsimp [pgDot] at hd1p hd1q hd2p hd2q
  let a := pgRep r1
  let b := pgRep r2
  let u := pgRep p
  let v := pgRep q
  -- Cross product c = a × b is nonzero because a, b are linearly independent
  let c1 := a.2.1 * b.2.2 - a.2.2 * b.2.1
  let c2 := a.2.2 * b.1 - a.1 * b.2.2
  let c3 := a.1 * b.2.1 - a.2.1 * b.1
  have hc_ne : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hc1, hc2, hc3⟩
    rcases pgRep_ne_zero r1 with ha1 | ha2 | ha3
    · have h := pgRep_linIndep hr12 (c := -b.1) (d := a.1)
        (by dsimp [a, b]; ring)
        (by dsimp [a, b, c3] at hc3 ⊢; linear_combination hc3)
        (by dsimp [a, b, c2] at hc2 ⊢; linear_combination -hc2)
      exact ha1 h.2
    · have h := pgRep_linIndep hr12 (c := -b.2.1) (d := a.2.1)
        (by dsimp [a, b, c3] at hc3 ⊢; linear_combination -hc3)
        (by dsimp [a, b]; ring)
        (by dsimp [a, b, c1] at hc1 ⊢; linear_combination hc1)
      exact ha2 h.2
    · have h := pgRep_linIndep hr12 (c := -b.2.2) (d := a.2.2)
        (by dsimp [a, b, c2] at hc2 ⊢; linear_combination hc2)
        (by dsimp [a, b, c1] at hc1 ⊢; linear_combination -hc1)
        (by dsimp [a, b]; ring)
      exact ha3 h.2
  -- Show u and v are both multiples of (c1, c2, c3): u_i c_j = u_j c_i and v_i c_j = v_j c_i
  have hu12 : u.1 * c2 = u.2.1 * c1 := by
    dsimp [a, b, u, c1, c2]; linear_combination a.2.2 * hd2p - b.2.2 * hd1p
  have hu13 : u.1 * c3 = u.2.2 * c1 := by
    dsimp [a, b, u, c1, c3]; linear_combination -a.2.1 * hd2p + b.2.1 * hd1p
  have hu23 : u.2.1 * c3 = u.2.2 * c2 := by
    dsimp [a, b, u, c2, c3]; linear_combination a.1 * hd2p - b.1 * hd1p
  have hv12 : v.1 * c2 = v.2.1 * c1 := by
    dsimp [a, b, v, c1, c2]; linear_combination a.2.2 * hd2q - b.2.2 * hd1q
  have hv13 : v.1 * c3 = v.2.2 * c1 := by
    dsimp [a, b, v, c1, c3]; linear_combination -a.2.1 * hd2q + b.2.1 * hd1q
  have hv23 : v.2.1 * c3 = v.2.2 * c2 := by
    dsimp [a, b, v, c2, c3]; linear_combination a.1 * hd2q - b.1 * hd1q
  rcases hc_ne with hc1 | hc2 | hc3
  · have h := pgRep_linIndep hpq (c := v.1) (d := -u.1) (by dsimp [u, v]; ring)
      (by
        apply mul_right_cancel₀ hc1
        dsimp [u, v, c1, c2] at hu12 hv12 ⊢
        linear_combination -v.1 * hu12 + u.1 * hv12)
      (by
        apply mul_right_cancel₀ hc1
        dsimp [u, v, c1, c3] at hu13 hv13 ⊢
        linear_combination -v.1 * hu13 + u.1 * hv13)
    have hu1 : u.1 = 0 := neg_eq_zero.mp h.2
    have hu2 : u.2.1 = 0 := by apply mul_right_cancel₀ hc1; rw [← hu12, hu1]; ring
    have hu3 : u.2.2 = 0 := by apply mul_right_cancel₀ hc1; rw [← hu13, hu1]; ring
    rcases pgRep_ne_zero p with h0 | h0 | h0 <;> exact h0 (by assumption)
  · have h := pgRep_linIndep hpq (c := v.2.1) (d := -u.2.1)
      (by
        apply mul_right_cancel₀ hc2
        dsimp [u, v, c1, c2] at hu12 hv12 ⊢
        linear_combination v.2.1 * hu12 - u.2.1 * hv12)
      (by dsimp [u, v]; ring)
      (by
        apply mul_right_cancel₀ hc2
        dsimp [u, v, c2, c3] at hu23 hv23 ⊢
        linear_combination -v.2.1 * hu23 + u.2.1 * hv23)
    have hu2 : u.2.1 = 0 := neg_eq_zero.mp h.2
    have hu1 : u.1 = 0 := by apply mul_right_cancel₀ hc2; rw [hu12, hu2]; ring
    have hu3 : u.2.2 = 0 := by apply mul_right_cancel₀ hc2; rw [← hu23, hu2]; ring
    rcases pgRep_ne_zero p with h0 | h0 | h0 <;> exact h0 (by assumption)
  · have h := pgRep_linIndep hpq (c := v.2.2) (d := -u.2.2)
      (by
        apply mul_right_cancel₀ hc3
        dsimp [u, v, c1, c3] at hu13 hv13 ⊢
        linear_combination v.2.2 * hu13 - u.2.2 * hv13)
      (by
        apply mul_right_cancel₀ hc3
        dsimp [u, v, c2, c3] at hu23 hv23 ⊢
        linear_combination v.2.2 * hu23 - u.2.2 * hv23)
      (by dsimp [u, v]; ring)
    have hu3 : u.2.2 = 0 := neg_eq_zero.mp h.2
    have hu1 : u.1 = 0 := by apply mul_right_cancel₀ hc3; rw [hu13, hu3]; ring
    have hu2 : u.2.1 = 0 := by apply mul_right_cancel₀ hc3; rw [hu23, hu3]; ring
    rcases pgRep_ne_zero p with h0 | h0 | h0 <;> exact h0 (by assumption)

/-- In characteristic 2, the orthogonal polarity graph on `PG(2, F)` has `q(q+1)²/2` edges,
where `q = |F|`. -/
lemma orthPolarityGraph_card_edges (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] :
    (orthPolarityGraph F).edgeFinset.card = EqNum (Fintype.card F) := by
  set q := Fintype.card F
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hadd_self : ∀ x : F, x + x = 0 := fun x => by
    calc x + x = (2 : F) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hsq : ∀ a b c : F, a * a + b * b + c * c = (a + b + c) * (a + b + c) := fun a b c => by
    symm
    calc (a + b + c) * (a + b + c)
        = a * a + b * b + c * c + ((a * b + a * b) + (a * c + a * c) + (b * c + b * c)) := by
          ring
      _ = a * a + b * b + c * c := by
        rw [hadd_self (a * b), hadd_self (a * c), hadd_self (b * c), add_zero, add_zero, add_zero]
  have hneg : ∀ z : F, -z = z := fun z =>
    (eq_neg_of_add_eq_zero_left (hadd_self z)).symm
  have horth_card :
      ∀ p : PGPoint F, (Finset.univ.filter fun w => pgDot p w = 0).card = q + 1 := by
    intro p
    cases p with
    | inl xy =>
      rcases xy with ⟨x, y⟩
      by_cases hy : y = 0
      · subst hy
        by_cases hx : x = 0
        · subst hx
          have heq : (Finset.univ.filter fun w : PGPoint F => pgDot (Sum.inl (0, 0)) w = 0) =
              Finset.univ.image Sum.inr := by
            ext w; rcases w with ⟨a, b⟩ | (_ | b) <;> simp [pgDot, pgRep]
          rw [heq, Finset.card_image_of_injective _ Sum.inr_injective]
          simp [q]
        · have heq : (Finset.univ.filter fun w : PGPoint F => pgDot (Sum.inl (x, 0)) w = 0) =
              insert (Sum.inr none)
                (Finset.univ.image fun b : F => Sum.inl (-x⁻¹, b)) := by
            ext w
            rcases w with ⟨a, b⟩ | (_ | b)
            · simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image,
                Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, false_or, pgDot, pgRep,
                one_mul, zero_mul, add_zero]
              constructor
              · intro h
                refine ⟨b, ?_, rfl⟩
                have : x * a = -1 := eq_neg_of_add_eq_zero_right h
                calc -x⁻¹ = x⁻¹ * (-1) := by ring
                  _ = x⁻¹ * (x * a) := by rw [this]
                  _ = a := by rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
              · rintro ⟨_, rfl, _⟩
                rw [mul_neg, mul_inv_cancel₀ hx, add_neg_cancel]
            · simp [pgDot, pgRep]
            · simp [pgDot, pgRep, hx]
          rw [heq, Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]
          simp [q]
      · let f : Option F → PGPoint F
          | some a => Sum.inl (a, -(1 + x * a) * y⁻¹)
          | none => Sum.inr (some (-x * y⁻¹))
        have hf_inj : Function.Injective f := by
          rintro (_ | a1) (_ | a2) h
          · rfl
          · simp [f] at h
          · simp [f] at h
          · simp [f] at h; exact congrArg some h.1
        have heq : (Finset.univ.filter fun w : PGPoint F => pgDot (Sum.inl (x, y)) w = 0) =
            Finset.univ.image f := by
          ext w
          rcases w with ⟨a, b⟩ | (_ | b)
          · simp only [mem_filter, mem_univ, true_and, mem_image, pgDot, pgRep, one_mul]
            constructor
            · intro h
              refine ⟨some a, ?_⟩
              simp only [f, Sum.inl.injEq, Prod.mk.injEq, true_and]
              have : y * b = -(1 + x * a) := eq_neg_of_add_eq_zero_right h
              calc -(1 + x * a) * y⁻¹ = (y * b) * y⁻¹ := by rw [this]
                _ = b := by rw [mul_comm y b, mul_assoc, mul_inv_cancel₀ hy, mul_one]
            · rintro ⟨(_ | a'), h⟩
              · simp [f] at h
              · simp only [f, Sum.inl.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                calc 1 + x * a' + y * (-(1 + x * a') * y⁻¹)
                    = 1 + x * a' - (1 + x * a') * (y * y⁻¹) := by ring
                  _ = 0 := by rw [mul_inv_cancel₀ hy]; ring
          · simp only [mem_filter, mem_univ, true_and, mem_image]
            dsimp [pgDot, pgRep]
            simp only [mul_zero, zero_add, mul_one]
            constructor
            · intro h; exact absurd h hy
            · rintro ⟨(_ | a'), h⟩ <;> simp [f] at h
          · simp only [mem_filter, mem_univ, true_and, mem_image]
            dsimp [pgDot, pgRep]
            simp only [mul_zero, zero_add, mul_one]
            constructor
            · intro h
              refine ⟨none, ?_⟩
              simp only [f, Sum.inr.injEq, Option.some.injEq]
              have : y * b = -x := eq_neg_of_add_eq_zero_right h
              calc -x * y⁻¹ = (y * b) * y⁻¹ := by rw [this]
                _ = b := by rw [mul_comm y b, mul_assoc, mul_inv_cancel₀ hy, mul_one]
            · rintro ⟨(_ | a'), h⟩
              · simp only [f, Sum.inr.injEq, Option.some.injEq] at h
                subst h
                calc x + y * (-x * y⁻¹) = x - x * (y * y⁻¹) := by ring
                  _ = 0 := by rw [mul_inv_cancel₀ hy]; ring
              · simp [f] at h
        rw [heq, Finset.card_image_of_injective _ hf_inj]
        simp [q]
    | inr oy =>
      cases oy with
      | none =>
        let f : Option F → PGPoint F
          | some a => Sum.inl (a, 0)
          | none => Sum.inr (some 0)
        have hf_inj : Function.Injective f := by
          rintro (_ | a1) (_ | a2) h
          · rfl
          · simp [f] at h
          · simp [f] at h
          · simp [f] at h; exact congrArg some h
        have heq : (Finset.univ.filter fun w : PGPoint F => pgDot (Sum.inr none) w = 0) =
            Finset.univ.image f := by
          ext w
          rcases w with ⟨a, b⟩ | (_ | b)
          · simp only [mem_filter, mem_univ, true_and, mem_image, pgDot, pgRep, zero_mul,
              zero_add, one_mul]
            constructor
            · rintro rfl; exact ⟨some a, rfl⟩
            · rintro ⟨(_ | a'), h⟩
              · simp [f] at h
              · simp [f] at h; exact h.2.symm
          · simp only [mem_filter, mem_univ, true_and, mem_image, pgDot, pgRep, zero_mul,
              zero_add, one_mul]
            constructor
            · intro h; exact absurd h one_ne_zero
            · rintro ⟨(_ | a'), h⟩ <;> simp [f] at h
          · simp only [mem_filter, mem_univ, true_and, mem_image, pgDot, pgRep, zero_mul,
              zero_add, one_mul]
            constructor
            · rintro rfl; exact ⟨none, rfl⟩
            · rintro ⟨(_ | a'), h⟩
              · simp [f] at h; exact h.symm
              · simp [f] at h
        rw [heq, Finset.card_image_of_injective _ hf_inj]
        simp [q]
      | some y =>
        let f : Option F → PGPoint F
          | some b => Sum.inl (-y * b, b)
          | none => if y = 0 then Sum.inr none else Sum.inr (some (-y⁻¹))
        have hf_inj : Function.Injective f := by
          rintro (_ | b1) (_ | b2) h
          · rfl
          · by_cases hy : y = 0 <;> simp [f, hy] at h
          · by_cases hy : y = 0 <;> simp [f, hy] at h
          · simp only [f, Sum.inl.injEq, Prod.mk.injEq] at h; exact congrArg some h.2
        have heq : (Finset.univ.filter fun w : PGPoint F => pgDot (Sum.inr (some y)) w = 0) =
            Finset.univ.image f := by
          ext w
          rcases w with ⟨a, b⟩ | (_ | b)
          · simp only [mem_filter, mem_univ, true_and, mem_image, pgDot, pgRep, zero_mul,
              zero_add, one_mul]
            constructor
            · intro h
              refine ⟨some b, ?_⟩
              simp only [f, Sum.inl.injEq, Prod.mk.injEq, and_true]
              linear_combination -h
            · rintro ⟨(_ | b'), h⟩
              · simp only [f] at h; split_ifs at h
              · simp only [f, Sum.inl.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩; ring
          · simp only [mem_filter, mem_univ, true_and, mem_image]
            dsimp [pgDot, pgRep]
            simp only [mul_zero, zero_add, mul_one]
            constructor
            · intro hy
              exact ⟨none, by simp [f, hy]⟩
            · rintro ⟨(_ | b'), h⟩
              · simp only [f] at h; split_ifs at h with hy
                · exact hy
                · simp at h
              · simp [f] at h
          · simp only [mem_filter, mem_univ, true_and, mem_image, pgDot, pgRep, zero_mul,
              zero_add, one_mul]
            constructor
            · intro h
              have hy : y ≠ 0 := by intro h0; subst h0; simp at h
              refine ⟨none, ?_⟩
              simp only [f, hy, ↓reduceIte, Sum.inr.injEq, Option.some.injEq]
              have : y * b = -1 := eq_neg_of_add_eq_zero_right h
              calc -y⁻¹ = (y * b) * y⁻¹ := by rw [this]; ring
                _ = b := by rw [mul_comm y b, mul_assoc, mul_inv_cancel₀ hy, mul_one]
            · rintro ⟨(_ | b'), h⟩
              · simp only [f] at h
                split_ifs at h with hy
                · simp at h
                · simp only [Sum.inr.injEq, Option.some.injEq] at h
                  subst h
                  rw [mul_neg, mul_inv_cancel₀ hy, add_neg_cancel]
              · simp [f] at h
        rw [heq, Finset.card_image_of_injective _ hf_inj]
        simp [q]
  have habs_card : (Finset.univ.filter fun p : PGPoint F => pgDot p p = 0).card = q + 1 := by
    let g : Option F → PGPoint F
      | some x => Sum.inl (x, 1 + x)
      | none => Sum.inr (some 1)
    have hg_inj : Function.Injective g := by
      rintro (_ | x1) (_ | x2) h
      · rfl
      · simp [g] at h
      · simp [g] at h
      · simp [g] at h; exact congrArg some h
    have heq : (Finset.univ.filter fun p : PGPoint F => pgDot p p = 0) = Finset.univ.image g := by
      ext p
      rcases p with ⟨x, y⟩ | (_ | y)
      · rw [mem_filter, mem_image]
        simp only [mem_univ, true_and]
        have hdot : pgDot (Sum.inl (x, y)) (Sum.inl (x, y)) = (1 + x + y) * (1 + x + y) := by
          dsimp [pgDot, pgRep]; exact hsq 1 x y
        rw [hdot, mul_self_eq_zero]
        constructor
        · intro h
          refine ⟨some x, ?_⟩
          simp only [g, Sum.inl.injEq, Prod.mk.injEq, true_and]
          have hsub : y = -(1 + x) := eq_neg_of_add_eq_zero_right h
          rw [hsub, hneg]
        · rintro ⟨(_ | x'), h⟩
          · simp [g] at h
          · simp only [g, Sum.inl.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            calc 1 + x' + (1 + x') = (1 + 1) + (x' + x') := by ring
              _ = 0 := by rw [hadd_self, hadd_self, add_zero]
      · rw [mem_filter, mem_image]
        simp only [mem_univ, true_and]
        have hdot : pgDot (Sum.inr (none : Option F)) (Sum.inr none) = 1 := by
          simp [pgDot, pgRep]
        rw [hdot]
        constructor
        · intro h; exact absurd h one_ne_zero
        · rintro ⟨(_ | x'), h⟩ <;> simp [g] at h
      · rw [mem_filter, mem_image]
        simp only [mem_univ, true_and]
        have hdot : pgDot (Sum.inr (some y)) (Sum.inr (some y)) = (0 + 1 + y) * (0 + 1 + y) := by
          dsimp [pgDot, pgRep]; exact hsq 0 1 y
        rw [hdot, mul_self_eq_zero, zero_add]
        constructor
        · intro h
          refine ⟨none, ?_⟩
          simp only [g, Sum.inr.injEq, Option.some.injEq]
          have hsub : y = -1 := eq_neg_of_add_eq_zero_right h
          rw [hsub, hneg]
        · rintro ⟨(_ | x'), h⟩
          · simp only [g, Sum.inr.injEq, Option.some.injEq] at h
            subst h; exact hadd_self 1
          · simp [g] at h
    rw [heq, Finset.card_image_of_injective _ hg_inj]
    simp [q]
  have hcardV : Fintype.card (PGPoint F) = q ^ 2 + q + 1 := by
    simp [PGPoint, q]; ring
  have hdeg : ∀ p : PGPoint F, (orthPolarityGraph F).degree p =
      if pgDot p p = 0 then q else q + 1 := by
    intro p
    rw [← card_neighborFinset_eq_degree]
    have hnf : (orthPolarityGraph F).neighborFinset p =
        (Finset.univ.filter fun w => pgDot p w = 0).erase p := by
      ext w
      rw [mem_neighborFinset, mem_erase, mem_filter]
      simp [orthPolarityGraph, ne_comm]
    rw [hnf]
    split_ifs with hp
    · rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ p, hp⟩), horth_card p]; omega
    · rw [erase_eq_of_notMem (by simp [hp]), horth_card p]
  have hsum : 2 * (orthPolarityGraph F).edgeFinset.card = q * (q + 1) ^ 2 := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp_rw [hdeg]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hcomp : (Finset.univ.filter fun p : PGPoint F => ¬ pgDot p p = 0).card = q ^ 2 := by
      have := card_filter_add_card_filter_not'
        (Finset.univ : Finset (PGPoint F)) (fun p => pgDot p p = 0)
      rw [Finset.card_univ, hcardV, habs_card] at this
      omega
    rw [habs_card, hcomp]
    ring
  have heven_q : Even q := by
    -- The map x ↦ x + 1 is a fixed-point-free involution on F, so |F| is even!
    let H1 : SimpleGraph F :=
      { Adj := fun x y => y = x + 1
        symm := ⟨fun x y h => by subst h; rw [add_assoc, hadd_self 1, add_zero]⟩
        loopless :=
          ⟨fun x h => one_ne_zero (add_left_cancel (a := x) (by simpa using h.symm))⟩ }
    have : DecidableRel H1.Adj := fun x y => inferInstanceAs (Decidable (y = x + 1))
    have hd1 : ∀ x : F, H1.degree x = 1 := fun x => by
      rw [← card_neighborFinset_eq_degree]
      have hnf : H1.neighborFinset x = {x + 1} := by
        ext y; simp [H1]
      rw [hnf, card_singleton]
    have hhs := H1.sum_degrees_eq_twice_card_edges
    simp_rw [hd1] at hhs
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hhs
    exact ⟨H1.edgeFinset.card, by omega⟩
  have h2Eq := two_mul_EqNum heven_q
  omega

/-- Lemma 2.1 (Polarity splitting): for every `k ≥ 1` and `1 ≤ r ≤ 2^k`, there is a graph on
`(2^k)² + 2^k + 2` vertices with `E_{2^k} + r + 1` edges and `r.choose 2` copies of `C₄`. -/
theorem polarity_splitting (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (_hr1 : 1 ≤ r) (hrq : r ≤ 2 ^ k) :
    ∃ (G : SimpleGraph (Fin ((2 ^ k) ^ 2 + 2 ^ k + 2))) (_ : DecidableRel G.Adj),
      G.edgeFinset.card = EqNum (2 ^ k) + r + 1 ∧
      N4 G = r.choose 2 := by
  classical
  let F := GaloisField 2 k
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = 2 ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 k (by omega)]
  have : CharP F 2 := by
    have hchar : CharP (ZMod 2) 2 := ZMod.charP 2
    exact (RingHom.charP_iff_charP (algebraMap (ZMod 2) F) 2).mp hchar
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hadd_self : ∀ x : F, x + x = 0 := fun x => by
    calc x + x = (2 : F) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hneg : ∀ z : F, -z = z := fun z =>
    (eq_neg_of_add_eq_zero_left (hadd_self z)).symm
  obtain ⟨R, _, hRcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F))
    (n := r) (by rw [Finset.card_univ, hq]; exact hrq)
  let u0 : PGPoint F := Sum.inr (some 1)
  let P0 := orthPolarityGraph F
  have hu0_adj : ∀ w : PGPoint F, P0.Adj u0 w ↔ ∃ x : F, w = Sum.inl (x, x) := by
    intro w
    rcases w with ⟨x, y⟩ | (_ | y)
    · simp only [P0, orthPolarityGraph, u0, pgDot, pgRep, ne_eq, reduceCtorEq, not_false_eq_true,
        true_and, zero_mul, one_mul, zero_add, Sum.inl.injEq, Prod.mk.injEq]
      constructor
      · intro h
        refine ⟨x, rfl, ?_⟩
        have hy : y = -x := eq_neg_of_add_eq_zero_right h
        rw [hy, hneg]
      · rintro ⟨_, rfl, rfl⟩; exact hadd_self _
    · simp [P0, orthPolarityGraph, u0, pgDot, pgRep]
    · simp only [P0, orthPolarityGraph, u0, pgDot, pgRep, ne_eq, Sum.inr.injEq,
        Option.some.injEq, zero_mul, one_mul, zero_add, reduceCtorEq, exists_false, iff_false,
        not_and]
      intro hne hsum
      have hy : y = -1 := eq_neg_of_add_eq_zero_right hsum
      exact hne (by rw [hy, hneg])
  have hu0_indep : ∀ x y : F, ¬ P0.Adj (Sum.inl (x, x)) (Sum.inl (y, y)) := by
    intro x y h
    have hd := h.2
    simp only [pgDot, pgRep, mul_one] at hd
    rw [add_assoc, hadd_self (x * y), add_zero] at hd
    exact one_ne_zero hd
  let H : SimpleGraph (Option (PGPoint F)) :=
    { Adj := fun a b => match a, b with
        | some p, some q => P0.Adj p q
        | none, some q => q = u0 ∨ ∃ x ∈ R, q = Sum.inl (x, x)
        | some p, none => p = u0 ∨ ∃ x ∈ R, p = Sum.inl (x, x)
        | none, none => False
      symm := ⟨by
        rintro (_ | p) (_ | q) h
        · exact h
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨by rintro (_ | p) h; exact h; exact P0.loopless.irrefl p h⟩ }
  have hH_edges : H.edgeFinset.card = EqNum (2 ^ k) + r + 1 := by
    have hP0_edges : P0.edgeFinset.card = EqNum (2 ^ k) := by
      rw [← hq]; exact orthPolarityGraph_card_edges F
    let Eold : Finset (Sym2 (Option (PGPoint F))) :=
      P0.edgeFinset.map
        ⟨Sym2.map some, Sym2.map.injective (Option.some_injective (α := PGPoint F))⟩
    let Enew : Finset (Sym2 (Option (PGPoint F))) :=
      insert s(none, some u0) (R.image fun x => s(none, some (Sum.inl (x, x))))
    have hdisj : Disjoint Eold Enew := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_map.mp he1 with ⟨e0, _, rfl⟩
      induction e0 using Sym2.ind with
      | _ p q =>
        simp only [Enew, mem_insert, mem_image, Function.Embedding.coeFn_mk, Sym2.map_mk,
          Sym2.eq_iff, reduceCtorEq, false_and, false_or] at he2
        (rcases he2 with ⟨_, h⟩ | ⟨x, _, ⟨_, h⟩⟩; simp at h)
    have hunion : H.edgeFinset = Eold ∪ Enew := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rcases a with _ | p <;> rcases b with _ | q
        · rw [mem_edgeFinset, mem_union]
          change False ↔ s((none : Option (PGPoint F)), none) ∈ Eold ∨
            s((none : Option (PGPoint F)), none) ∈ Enew
          simp only [Eold, Enew, mem_map, mem_insert, mem_image, Function.Embedding.coeFn_mk,
            Sym2.eq_iff, reduceCtorEq, and_false, or_self, exists_false, false_iff, not_or,
            not_exists, not_and]
          refine ⟨fun e0 _ heq => ?_, by simp⟩
          induction e0 using Sym2.ind with
          | _ p' q' => simp at heq
        · simp only [mem_edgeFinset, mem_union, Eold, Enew, mem_map, mem_insert, mem_image,
            Function.Embedding.coeFn_mk, Sym2.eq_iff, reduceCtorEq, and_false,
            Option.some.injEq, true_and, or_false]
          change (q = u0 ∨ ∃ x ∈ R, q = Sum.inl (x, x)) ↔ _
          constructor
          · rintro (rfl | ⟨x, hx, rfl⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
          · rintro (⟨e0, _, heq⟩ | rfl | ⟨x, hx, rfl⟩)
            · induction e0 using Sym2.ind with
              | _ p' q' => simp at heq
            · exact Or.inl rfl
            · exact Or.inr ⟨x, hx, rfl⟩
        · simp only [mem_edgeFinset, mem_union, Eold, Enew, mem_map, mem_insert, mem_image,
            Function.Embedding.coeFn_mk, Sym2.eq_iff, reduceCtorEq, and_false,
            Option.some.injEq, true_and]
          change (p = u0 ∨ ∃ x ∈ R, p = Sum.inl (x, x)) ↔ _
          constructor
          · rintro (rfl | ⟨x, hx, rfl⟩)
            · exact Or.inr (Or.inl (by simp))
            · exact Or.inr (Or.inr ⟨x, hx, by simp⟩)
          · rintro (⟨e0, _, heq⟩ | h | ⟨x, hx, h⟩)
            · induction e0 using Sym2.ind with
              | _ p' q' => simp at heq
            · simp only [false_or, and_true] at h; exact Or.inl h
            · simp only [false_or] at h; exact Or.inr ⟨x, hx, h.symm⟩
        · simp only [mem_edgeFinset, mem_union, Eold, Enew, mem_map, mem_insert, mem_image,
            Function.Embedding.coeFn_mk, Sym2.eq_iff, reduceCtorEq, false_and, and_false, or_self,
            exists_false, or_false]
          change P0.Adj p q ↔ _
          constructor
          · intro h; exact ⟨s(p, q), P0.mem_edgeSet.mpr h, rfl⟩
          · rintro ⟨e0, he0, heq⟩
            induction e0 using Sym2.ind with
            | _ p' q' =>
              simp only [Sym2.map_mk, Sym2.eq_iff, Option.some.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact P0.mem_edgeSet.mp he0
              · exact (P0.mem_edgeSet.mp he0).symm
    have hEnew : Enew.card = r + 1 := by
      have hnot : s((none : Option (PGPoint F)), some u0) ∉
          R.image (fun x => s((none : Option (PGPoint F)), some (Sum.inl (x, x)))) := by
        simp [u0]
      have hinjR : Function.Injective
          (fun x : F => s((none : Option (PGPoint F)), some (Sum.inl (x, x)))) := by
        intro x1 x2 h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · simpa using h2
        · simp at h1
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinjR, hRcard]
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, hP0_edges, hEnew]
    omega
  have hH_N4 : N4 H = r.choose 2 := by
    let S4 : Set H.Subgraph := { H' : H.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }
    have hS4fin : S4.Finite := Set.toFinite S4
    let P2 : Finset (Finset F) := R.powersetCard 2
    have hP2card : P2.card = r.choose 2 := by rw [Finset.card_powersetCard, hRcard]
    let mkC4 : P2 → H.Subgraph := fun ⟨pair, hpair⟩ =>
      have hsub : pair ⊆ R := (Finset.mem_powersetCard.mp hpair).1
      { verts := {none, some u0} ∪ (pair : Set F).image (fun x => some (Sum.inl (x, x)))
        Adj := fun a b =>
          (a = none ∧ ∃ x ∈ pair, b = some (Sum.inl (x, x))) ∨
          (b = none ∧ ∃ x ∈ pair, a = some (Sum.inl (x, x))) ∨
          (a = some u0 ∧ ∃ x ∈ pair, b = some (Sum.inl (x, x))) ∨
          (b = some u0 ∧ ∃ x ∈ pair, a = some (Sum.inl (x, x)))
        adj_sub := by
          intro a b hab
          rcases hab with ⟨rfl, x, hx, rfl⟩ | ⟨rfl, x, hx, rfl⟩ |
            ⟨rfl, x, hx, rfl⟩ | ⟨rfl, x, hx, rfl⟩
          · exact Or.inr ⟨x, hsub hx, rfl⟩
          · exact Or.inr ⟨x, hsub hx, rfl⟩
          · exact (hu0_adj _).mpr ⟨x, rfl⟩
          · exact ((hu0_adj _).mpr ⟨x, rfl⟩).symm
        edge_vert := by
          intro a b hab
          rcases hab with ⟨rfl, _, _, _⟩ | ⟨_, x, hx, rfl⟩ |
            ⟨rfl, _, _, _⟩ | ⟨_, x, hx, rfl⟩
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨x, hx, rfl⟩
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨x, hx, rfl⟩
        symm := ⟨by
          intro a b hab
          rcases hab with h | h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))⟩ }
    have hmk_mem : ∀ p : P2, mkC4 p ∈ S4 := by
      rintro ⟨pair, hpair⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hpair).2
      let H0 := mkC4 ⟨{x, y}, hpair⟩
      have h0 : (none : Option (PGPoint F)) ∈ H0.verts := Or.inl (Or.inl rfl)
      have h1 : some (Sum.inl (x, x)) ∈ H0.verts := Or.inr ⟨x, by simp, rfl⟩
      have h2 : some u0 ∈ H0.verts := Or.inl (Or.inr rfl)
      have h3 : some (Sum.inl (y, y)) ∈ H0.verts := Or.inr ⟨y, by simp, rfl⟩
      let toFun : Fin 4 → H0.verts := ![⟨none, h0⟩, ⟨some (Sum.inl (x, x)), h1⟩,
        ⟨some u0, h2⟩, ⟨some (Sum.inl (y, y)), h3⟩]
      have hinj : Function.Injective toFun := by
        intro i j hij
        have hv := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;> simp [toFun, u0] at hv ⊢
        · exact absurd hv hxy
        · exact absurd hv.symm hxy
      have hsurj : Function.Surjective toFun := by
        rintro ⟨v, hv⟩
        rcases hv with (rfl | rfl) | ⟨z, hz, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact ⟨1, rfl⟩
          · exact ⟨3, rfl⟩
      let e : Fin 4 ≃ H0.verts := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
      refine ⟨⟨e.symm, ?_⟩⟩
      intro a b
      obtain ⟨i, rfl⟩ := e.surjective a
      obtain ⟨j, rfl⟩ := e.surjective b
      simp only [Equiv.symm_apply_apply]
      change (cycleGraph 4).Adj i j ↔ H0.Adj (toFun i).1 (toFun j).1
      fin_cases i <;> fin_cases j <;> simp [cycleGraph, toFun, H0, mkC4, u0] <;> decide
    have hmk_inj : Function.Injective (fun p : P2 => (⟨mkC4 p, hmk_mem p⟩ : S4)) := by
      rintro ⟨p1, hp1⟩ ⟨p2, hp2⟩ heq
      have hv := congrArg (fun s : S4 => s.1.verts) heq
      apply Subtype.ext
      ext x
      have hmem : ∀ (p : Finset F) (hp : p ∈ P2),
          some (Sum.inl (x, x)) ∈ (mkC4 ⟨p, hp⟩).verts ↔ x ∈ p := fun p hp => by
        simp [mkC4, u0]
      rw [← hmem p1 hp1, ← hmem p2 hp2, hv]
    have hmk_surj : Function.Surjective (fun p : P2 => (⟨mkC4 p, hmk_mem p⟩ : S4)) := by
      rintro ⟨H', ⟨e⟩⟩
      -- Any C₄ in H must contain `none` (else it lives in P0 which is C₄-free).
      have hnone : (none : Option (PGPoint F)) ∈ H'.verts := by
        by_contra hno
        have hcopy : (cycleGraph 4) ⊑ P0 := by
          have hex_p : ∀ i : Fin 4, ∃ p : PGPoint F, (e.symm i).1 = some p := by
            intro i
            cases hval : (e.symm i).1 with
            | none => exact absurd (hval ▸ (e.symm i).2) hno
            | some p => exact ⟨p, rfl⟩
          choose g hg using hex_p
          refine ⟨⟨⟨g, ?_⟩, fun i j hij =>
            e.symm.injective (Subtype.ext (by change g i = g j at hij; rw [hg i, hg j, hij]))⟩⟩
          intro i j hij
          have hadjH : H.Adj (e.symm i).1 (e.symm j).1 :=
            H'.adj_sub ((H'.coe_adj _ _).mp (e.symm.map_rel_iff.mpr hij))
          rw [hg i, hg j] at hadjH
          exact hadjH
        exact (c4Free_iff_cycleGraph_free P0).mp (orthPolarityGraph_c4free F) hcopy
      let i0 : Fin 4 := e ⟨none, hnone⟩
      -- Find the 2 neighbors and opposite vertex of i0 in cycleGraph 4
      have h4cyc : ∀ i : Fin 4, ∃ j1 j2 k : Fin 4,
          j1 ≠ j2 ∧ k ≠ i ∧ k ≠ j1 ∧ k ≠ j2 ∧
          (∀ t : Fin 4, t = i ∨ t = j1 ∨ t = j2 ∨ t = k) ∧
          (∀ a b : Fin 4, (cycleGraph 4).Adj a b ↔
            (a = i ∧ (b = j1 ∨ b = j2)) ∨ (b = i ∧ (a = j1 ∨ a = j2)) ∨
            (a = k ∧ (b = j1 ∨ b = j2)) ∨ (b = k ∧ (a = j1 ∨ a = j2))) := by
        intro i
        fin_cases i
        · exact ⟨1, 3, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
        · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
        · exact ⟨1, 3, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩
        · exact ⟨0, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩
      obtain ⟨j1, j2, ik, hj12, hki, hkj1, hkj2, hcov, hadj4⟩ := h4cyc i0
      have hi0_val : (e.symm i0).1 = none := by simp [i0]
      have hadj_H : ∀ a b : Fin 4, (cycleGraph 4).Adj a b →
          H.Adj (e.symm a).1 (e.symm b).1 := fun a b h =>
        H'.adj_sub ((H'.coe_adj _ _).mp (e.symm.map_rel_iff.mpr h))
      have h10 : H.Adj none (e.symm j1).1 := by
        rw [← hi0_val]
        exact hadj_H i0 j1 ((hadj4 i0 j1).mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
      have h20 : H.Adj none (e.symm j2).1 := by
        rw [← hi0_val]
        exact hadj_H i0 j2 ((hadj4 i0 j2).mpr (Or.inl ⟨rfl, Or.inr rfl⟩))
      have h1k : H.Adj (e.symm ik).1 (e.symm j1).1 :=
        hadj_H ik j1 ((hadj4 ik j1).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))
      have h2k : H.Adj (e.symm ik).1 (e.symm j2).1 :=
        hadj_H ik j2 ((hadj4 ik j2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))
      have hne_j1 : (e.symm j1).1 ≠ none := fun h => h10.ne h.symm
      have hne_j2 : (e.symm j2).1 ≠ none := fun h => h20.ne h.symm
      have hne_ik : (e.symm ik).1 ≠ none := fun h =>
        hki (e.symm.injective (Subtype.ext (h.trans hi0_val.symm)))
      cases hv1 : (e.symm j1).1 with
      | none => exact absurd hv1 hne_j1
      | some p1 =>
      cases hv2 : (e.symm j2).1 with
      | none => exact absurd hv2 hne_j2
      | some p2 =>
      cases hvk : (e.symm ik).1 with
      | none => exact absurd hvk hne_ik
      | some pk =>
      rw [hv1] at h10 h1k
      rw [hv2] at h20 h2k
      rw [hvk] at h1k h2k
      have hp12 : p1 ≠ p2 := fun h => hj12 (e.symm.injective (Subtype.ext (by rw [hv1, hv2, h])))
      have hp1_ne : p1 ≠ u0 := by
        intro hp1; subst hp1
        rcases h20 with rfl | ⟨x, _, rfl⟩
        · exact hp12 rfl
        · obtain ⟨y, rfl⟩ := (hu0_adj pk).mp h1k.symm
          exact hu0_indep y x h2k
      have hp2_ne : p2 ≠ u0 := by
        intro hp2; subst hp2
        rcases h10 with rfl | ⟨x, _, rfl⟩
        · exact hp12 rfl
        · obtain ⟨y, rfl⟩ := (hu0_adj pk).mp h2k.symm
          exact hu0_indep y x h1k
      obtain ⟨x1, hx1R, rfl⟩ := h10.resolve_left hp1_ne
      obtain ⟨x2, hx2R, rfl⟩ := h20.resolve_left hp2_ne
      have hx12 : x1 ≠ x2 := fun h => hp12 (by rw [h])
      have hpk : pk = u0 := by
        by_contra hne_pk
        have hm1 : Sum.inl (x1, x1) ∈ P0.neighborFinset pk ∩ P0.neighborFinset u0 := by
          rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
          exact ⟨h1k, (hu0_adj _).mpr ⟨x1, rfl⟩⟩
        have hm2 : Sum.inl (x2, x2) ∈ P0.neighborFinset pk ∩ P0.neighborFinset u0 := by
          rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
          exact ⟨h2k, (hu0_adj _).mpr ⟨x2, rfl⟩⟩
        have h2c := Finset.one_lt_card.mpr ⟨_, hm1, _, hm2, hp12⟩
        have h1c : (P0.neighborFinset pk ∩ P0.neighborFinset u0).card ≤ 1 :=
          orthPolarityGraph_c4free F pk u0 hne_pk
        omega
      subst hpk
      have hpair_mem : ({x1, x2} : Finset F) ∈ P2 := by
        rw [Finset.mem_powersetCard]
        refine ⟨fun z hz => ?_, Finset.card_pair hx12⟩
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      refine ⟨⟨{x1, x2}, hpair_mem⟩, Subtype.ext ?_⟩
      apply SimpleGraph.Subgraph.ext
      · ext v
        simp only [mkC4, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_image, Finset.mem_coe, mem_insert, mem_singleton]
        constructor
        · rintro ((rfl | rfl) | ⟨z, rfl | rfl, rfl⟩)
          · exact hnone
          · exact hvk ▸ (e.symm ik).2
          · exact hv1 ▸ (e.symm j1).2
          · exact hv2 ▸ (e.symm j2).2
        · intro hvH
          rcases hcov (e ⟨v, hvH⟩) with h | h | h | h
          · left; left; have := congrArg (fun t => (e.symm t).1) h; simpa [hi0_val] using this
          · right; refine ⟨x1, Or.inl rfl, ?_⟩
            have := congrArg (fun t => (e.symm t).1) h; simpa [hv1] using this.symm
          · right; refine ⟨x2, Or.inr rfl, ?_⟩
            have := congrArg (fun t => (e.symm t).1) h; simpa [hv2] using this.symm
          · left; right; have := congrArg (fun t => (e.symm t).1) h; simpa [hvk] using this
      · ext a b
        have hmap : ∀ (u : Option (PGPoint F)) (hu : u ∈ H'.verts) (t : Fin 4),
            e ⟨u, hu⟩ = t → u = (e.symm t).1 := fun u hu t ht => by
          have := congrArg (fun s => (e.symm s).1) ht; simpa using this
        constructor
        · intro hab
          have hmk' : ∀ t1 t2 : Fin 4, (cycleGraph 4).Adj t1 t2 →
              H'.Adj (e.symm t1).1 (e.symm t2).1 := fun t1 t2 h =>
            (H'.coe_adj _ _).mp (e.symm.map_rel_iff.mpr h)
          rcases hab with ⟨rfl, x, hx, rfl⟩ | ⟨rfl, x, hx, rfl⟩ |
            ⟨rfl, x, hx, rfl⟩ | ⟨rfl, x, hx, rfl⟩ <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
          · have h := hmk' i0 j1 ((hadj4 i0 j1).mpr (Or.inl ⟨rfl, Or.inl rfl⟩))
            rwa [hi0_val, hv1] at h
          · have h := hmk' i0 j2 ((hadj4 i0 j2).mpr (Or.inl ⟨rfl, Or.inr rfl⟩))
            rwa [hi0_val, hv2] at h
          · have h := hmk' j1 i0 ((hadj4 j1 i0).mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
            rwa [hi0_val, hv1] at h
          · have h := hmk' j2 i0 ((hadj4 j2 i0).mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
            rwa [hi0_val, hv2] at h
          · have h := hmk' ik j1
              ((hadj4 ik j1).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))
            rwa [hvk, hv1] at h
          · have h := hmk' ik j2
              ((hadj4 ik j2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))
            rwa [hvk, hv2] at h
          · have h := hmk' j1 ik
              ((hadj4 j1 ik).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))))
            rwa [hvk, hv1] at h
          · have h := hmk' j2 ik
              ((hadj4 j2 ik).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))))
            rwa [hvk, hv2] at h
        · intro hab
          have ha := H'.edge_vert hab
          have hb := H'.edge_vert hab.symm
          have h4 := e.map_rel_iff.mpr ((H'.coe_adj ⟨a, ha⟩ ⟨b, hb⟩).mpr hab)
          rcases (hadj4 _ _).mp h4 with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ |
            ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
          · exact Or.inl ⟨by rw [hmap a ha i0 h1, hi0_val],
              x1, by simp, by rw [hmap b hb j1 h2, hv1]⟩
          · exact Or.inl ⟨by rw [hmap a ha i0 h1, hi0_val],
              x2, by simp, by rw [hmap b hb j2 h2, hv2]⟩
          · exact Or.inr (Or.inl ⟨by rw [hmap b hb i0 h1, hi0_val],
              x1, by simp, by rw [hmap a ha j1 h2, hv1]⟩)
          · exact Or.inr (Or.inl ⟨by rw [hmap b hb i0 h1, hi0_val],
              x2, by simp, by rw [hmap a ha j2 h2, hv2]⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨by rw [hmap a ha ik h1, hvk],
              x1, by simp, by rw [hmap b hb j1 h2, hv1]⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨by rw [hmap a ha ik h1, hvk],
              x2, by simp, by rw [hmap b hb j2 h2, hv2]⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by rw [hmap b hb ik h1, hvk],
              x1, by simp, by rw [hmap a ha j1 h2, hv1]⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by rw [hmap b hb ik h1, hvk],
              x2, by simp, by rw [hmap a ha j2 h2, hv2]⟩))
    have hbij : Fintype.card P2 = Fintype.card S4 :=
      Fintype.card_of_bijective ⟨hmk_inj, hmk_surj⟩
    have hS4card : N4 H = Fintype.card S4 := by
      simp [N4, S4, Set.ncard_eq_toFinset_card _ hS4fin]
    rw [hS4card, ← hbij, Fintype.card_coe, hP2card]
  -- Transfer via equiv Option (PGPoint F) ≃ Fin ((2^k)^2 + 2^k + 2)
  have hcard_opt : Fintype.card (Option (PGPoint F)) = (2 ^ k) ^ 2 + 2 ^ k + 2 := by
    simp [PGPoint, hq]; ring
  let eqv : Option (PGPoint F) ≃ Fin ((2 ^ k) ^ 2 + 2 ^ k + 2) :=
    Fintype.equivFinOfCardEq hcard_opt
  let G : SimpleGraph (Fin ((2 ^ k) ^ 2 + 2 ^ k + 2)) := H.map eqv.toEmbedding
  have hG_iso : H ≃g G := SimpleGraph.Iso.map eqv H
  refine ⟨G, inferInstance, ?_, ?_⟩
  · rw [← hG_iso.card_edgeFinset_eq, hH_edges]
  · -- N4 is preserved under graph isomorphism
    rw [← hH_N4]
    let coeMapIso : ∀ {V1 V2 : Type} {G1 : SimpleGraph V1} {G2 : SimpleGraph V2}
        (f : G1 ≃g G2) (H' : G1.Subgraph), H'.coe ≃g (H'.map f.toHom).coe :=
      fun f H' =>
        { toFun := fun ⟨v, hv⟩ => ⟨f v, ⟨v, hv, rfl⟩⟩
          invFun := fun ⟨w, hw⟩ =>
            ⟨f.symm w, by rcases hw with ⟨v, hv, rfl⟩; simpa using hv⟩
          left_inv := fun ⟨v, _⟩ => Subtype.ext (f.symm_apply_apply v)
          right_inv := fun ⟨w, _⟩ => Subtype.ext (f.apply_symm_apply w)
          map_rel_iff' := by
            rintro ⟨u, hu⟩ ⟨v, hv⟩
            simp only [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.map_adj]
            constructor
            · rintro ⟨u', v', h, hu', hv'⟩
              dsimp at hu' hv'
              rw [← f.injective hu', ← f.injective hv']; exact h
            · intro h; exact ⟨u, v, h, rfl, rfl⟩ }
    let mapSub : { H' : H.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) } →
        { H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) } := fun ⟨H', hH'⟩ =>
      ⟨H'.map hG_iso.toHom, hH'.elim fun iso => ⟨(coeMapIso hG_iso H').symm.trans iso⟩⟩
    have hmap_bij : Function.Bijective mapSub := by
      let invSub : { H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) } →
          { H' : H.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) } := fun ⟨H', hH'⟩ =>
        ⟨H'.map hG_iso.symm.toHom,
          hH'.elim fun iso => ⟨(coeMapIso hG_iso.symm H').symm.trans iso⟩⟩
      refine Function.bijective_iff_has_inverse.mpr ⟨invSub, ?_, ?_⟩
      · rintro ⟨H', _⟩
        apply Subtype.ext
        dsimp [mapSub, invSub]
        rw [← SimpleGraph.Subgraph.map_comp]
        have : hG_iso.symm.toHom.comp hG_iso.toHom = SimpleGraph.Hom.id := by
          ext x; simp
        rw [this, SimpleGraph.Subgraph.map_id]
      · rintro ⟨H', _⟩
        apply Subtype.ext
        dsimp [mapSub, invSub]
        rw [← SimpleGraph.Subgraph.map_comp]
        have : hG_iso.toHom.comp hG_iso.symm.toHom = SimpleGraph.Hom.id := by
          ext x; simp
        rw [this, SimpleGraph.Subgraph.map_id]
    have hfin1 : ({ H' : H.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }).Finite :=
      Set.toFinite _
    have hfin2 : ({ H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }).Finite :=
      Set.toFinite _
    simp only [N4, Set.ncard_eq_toFinset_card _ hfin1, Set.ncard_eq_toFinset_card _ hfin2]
    have hc := Fintype.card_of_bijective hmap_bij
    simpa using hc.symm

/-- Corollary of Lemma 2.1 (r = 1):
`ex(q² + q + 2, C₄) ≥ E_q + 2` for `q = 2^k` (`k ≥ 1`). -/
theorem ex_ge_Eq_add_two (k : ℕ) (hk : 1 ≤ k) :
    EqNum (2 ^ k) + 2 ≤ extremalNumber ((2 ^ k) ^ 2 + 2 ^ k + 2) (cycleGraph 4) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  obtain ⟨G, dec, hedge, hN4⟩ := polarity_splitting k hk 1 le_rfl h1
  have hfree : (cycleGraph 4).Free G := by
    intro ⟨f⟩
    have hS : Nonempty ({ H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }) := by
      let H' : G.Subgraph :=
        { verts := Set.range f
          Adj := fun a b => ∃ i j : Fin 4, f i = a ∧ f j = b ∧ (cycleGraph 4).Adj i j
          adj_sub := by rintro _ _ ⟨i, j, rfl, rfl, h⟩; exact f.toHom.map_rel' h
          edge_vert := by rintro _ _ ⟨i, _, rfl, _, _⟩; exact ⟨i, rfl⟩
          symm := ⟨by rintro _ _ ⟨i, j, rfl, rfl, h⟩; exact ⟨j, i, rfl, rfl, h.symm⟩⟩ }
      let e : Fin 4 ≃ H'.verts := Equiv.ofBijective (fun i => ⟨f i, ⟨i, rfl⟩⟩)
        ⟨fun i j h => f.injective (congrArg Subtype.val h),
          by rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩⟩
      refine ⟨⟨H', ⟨⟨e.symm, ?_⟩⟩⟩⟩
      intro a b
      obtain ⟨i, rfl⟩ := e.surjective a
      obtain ⟨j, rfl⟩ := e.surjective b
      simp only [Equiv.symm_apply_apply]
      change (cycleGraph 4).Adj i j ↔ H'.Adj (f i) (f j)
      constructor
      · intro h; exact ⟨i, j, rfl, rfl, h⟩
      · rintro ⟨i', j', hi', hj', h⟩
        rw [← f.injective hi', ← f.injective hj']; exact h
    have hpos : 0 < N4 G := Set.ncard_pos (Set.toFinite _) |>.mpr (Set.nonempty_coe_sort.mp hS)
    rw [hN4] at hpos
    norm_num at hpos
  have hle := @SimpleGraph.card_edgeFinset_le_extremalNumber _ _ G (cycleGraph 4) _ dec hfree
  rw [hedge, Fintype.card_fin] at hle
  exact hle

end PolaritySplitting

section RationalTrace

/-- Lemma 9.1 (Rational square-root trace): if a rational endomorphism `T` of a finite-dimensional
`ℚ`-vector space satisfies `T² = b · I` where `b` is not a rational square, then `tr(T) = 0`. -/
theorem trace_eq_zero_of_sq_eq_smul {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (T : V →ₗ[ℚ] V) (b : ℚ) (hnsq : ∀ r : ℚ, r * r ≠ b)
    (hsq : T ∘ₗ T = b • LinearMap.id) :
    LinearMap.trace ℚ V T = 0 := by
  suffices ∀ n : ℕ, ∀ (W : Type _) [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W],
      Module.finrank ℚ W = n →
      ∀ (S : W →ₗ[ℚ] W), S ∘ₗ S = b • LinearMap.id → LinearMap.trace ℚ W S = 0 by
    exact this (Module.finrank ℚ V) V rfl T hsq
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ hn S hSsq
    by_cases h0 : n = 0
    · subst h0
      have : Subsingleton W := Module.finrank_zero_iff.mp hn
      have : S = 0 := Subsingleton.elim _ _
      rw [this, map_zero]
    · have : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hn]; omega)
      obtain ⟨v, hv⟩ := exists_ne (0 : W)
      have hS2 : ∀ w : W, S (S w) = b • w := fun w => by
        have := LinearMap.congr_fun hSsq w
        simpa using this
      have hlin : LinearIndependent ℚ ![v, S v] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_two] at hg
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        have hg1 : g 1 = 0 := by
          by_contra h1
          have hSv : S v = (-g 0 / g 1) • v := by
            have h1' : g 1 • S v = (-g 0) • v := by
              rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
            have := congrArg (fun w => (g 1)⁻¹ • w) h1'
            simp only [smul_smul, inv_mul_cancel₀ h1, one_smul] at this
            simpa [div_eq_inv_mul] using this
          set r := -g 0 / g 1
          have hSSv : S (S v) = (r * r) • v := by
            rw [hSv, map_smul, hSv, smul_smul]
          rw [hS2 v] at hSSv
          have hsub : (r * r - b) • v = 0 := by
            rw [sub_smul, ← hSSv, sub_self]
          rcases smul_eq_zero.mp hsub with hrb | hv0
          · exact hnsq r (sub_eq_zero.mp hrb)
          · exact hv hv0
        have hg0 : g 0 = 0 := by
          rw [hg1, zero_smul, add_zero] at hg
          exact (smul_eq_zero.mp hg).resolve_right hv
        intro i
        fin_cases i
        · exact hg0
        · exact hg1
      let U : Submodule ℚ W := Submodule.span ℚ (Set.range ![v, S v])
      have hU_inv : ∀ u ∈ U, S u ∈ U := by
        intro u hu
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨i, rfl⟩
          fin_cases i
          · exact Submodule.subset_span ⟨1, rfl⟩
          · change S (S v) ∈ U
            rw [hS2 v]
            exact U.smul_mem b (Submodule.subset_span ⟨0, rfl⟩)
        · simp
        · intro x y _ _ hx hy; rw [map_add]; exact U.add_mem hx hy
        · intro c x _ hx; rw [map_smul]; exact U.smul_mem c hx
      obtain ⟨U', hcompl⟩ := Submodule.exists_isCompl U
      let e := Submodule.prodEquivOfIsCompl U U' hcompl
      have he_apply : ∀ z : U × U', e z = (z.1 : W) + (z.2 : W) := fun _ => rfl
      let bU : Module.Basis (Fin 2) ℚ U := Module.Basis.span hlin
      let bU' : Module.Basis (Fin (Module.finrank ℚ U')) ℚ U' := Module.finBasis ℚ U'
      let bW : Module.Basis (Fin 2 ⊕ Fin (Module.finrank ℚ U')) ℚ W := (bU.prod bU').map e
      have hbW_l0 : bW (Sum.inl 0) = v := by
        simp only [bW, Module.Basis.map_apply, he_apply, Module.Basis.prod_apply_inl_fst,
          Module.Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero, bU]
        rw [Module.Basis.span_apply]
        rfl
      have hbW_l1 : bW (Sum.inl 1) = S v := by
        simp only [bW, Module.Basis.map_apply, he_apply, Module.Basis.prod_apply_inl_fst,
          Module.Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero, bU]
        rw [Module.Basis.span_apply]
        rfl
      have hbW_r : ∀ j, bW (Sum.inr j) = (bU' j : W) := fun j => by
        simp only [bW, Module.Basis.map_apply, he_apply, Module.Basis.prod_apply_inr_fst,
          Module.Basis.prod_apply_inr_snd, Submodule.coe_zero, zero_add]
      let projU' : W →ₗ[ℚ] U' := (LinearMap.snd ℚ U U').comp e.symm.toLinearMap
      have hproj_U : ∀ u : U, projU' (u : W) = 0 := fun u => by
        have h1 : (u : W) = e (u, 0) := by rw [he_apply]; simp
        simp [projU', h1]
      have hproj_U' : ∀ x : U', projU' (x : W) = x := fun x => by
        have h1 : (x : W) = e (0, x) := by rw [he_apply]; simp
        simp [projU', h1]
      let S' : U' →ₗ[ℚ] U' := projU'.comp (S.comp U'.subtype)
      have hS'_sq : S' ∘ₗ S' = b • LinearMap.id := by
        apply LinearMap.ext
        intro x
        have hdecomp : S (x : W) = ((e.symm (S (x : W))).1 : W) + (S' x : W) := by
          have h1 := (e.apply_symm_apply (S (x : W))).symm
          rw [he_apply] at h1
          exact h1
        have hSS := congrArg S hdecomp
        rw [hS2 (x : W), map_add] at hSS
        have hp := congrArg projU' hSS
        rw [map_smul, hproj_U' x, map_add] at hp
        have hu_mem : S ((e.symm (S (x : W))).1 : W) ∈ U :=
          hU_inv _ (e.symm (S (x : W))).1.2
        have hzero : projU' (S ((e.symm (S (x : W))).1 : W)) = 0 :=
          hproj_U ⟨_, hu_mem⟩
        rw [hzero, zero_add] at hp
        change projU' (S (S' x : W)) = b • x
        exact hp.symm
      have hrank_U : Module.finrank ℚ U = 2 := by
        rw [Module.finrank_eq_card_basis bU, Fintype.card_fin]
      have hrank_add : Module.finrank ℚ U + Module.finrank ℚ U' = n := by
        rw [← hn]
        exact Submodule.finrank_add_eq_of_isCompl hcompl
      have htrS' : LinearMap.trace ℚ U' S' = 0 :=
        ih (Module.finrank ℚ U') (by omega) U' rfl S' hS'_sq
      rw [LinearMap.trace_eq_matrix_trace ℚ bW S]
      dsimp [Matrix.trace]
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      have h00 : LinearMap.toMatrix bW bW S (Sum.inl 0) (Sum.inl 0) = 0 := by
        rw [LinearMap.toMatrix_apply, hbW_l0, ← hbW_l1, bW.repr_self]
        simp
      have h11 : LinearMap.toMatrix bW bW S (Sum.inl 1) (Sum.inl 1) = 0 := by
        rw [LinearMap.toMatrix_apply, hbW_l1, hS2 v, ← hbW_l0, map_smul, bW.repr_self]
        simp
      have hrr : ∀ j, LinearMap.toMatrix bW bW S (Sum.inr j) (Sum.inr j) =
          LinearMap.toMatrix bU' bU' S' j j := fun j => by
        rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hbW_r j]
        simp only [bW, Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.prod_repr_inr]
        rfl
      rw [h00, h11, zero_add, zero_add]
      simp_rw [hrr]
      change (LinearMap.toMatrix bU' bU' S').trace = 0
      rw [← LinearMap.trace_eq_matrix_trace ℚ bU' S', htrS']

/-- Matrix-projection corollary of Lemma 9.1: if `P` is a rational idempotent matrix commuting
with `M` and `M² P = b P` where `b` is not a rational square, then `tr(M P) = 0`. -/
theorem matrix_trace_mul_proj_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (M P : Matrix α α ℚ) (b : ℚ) (hnsq : ∀ r : ℚ, r * r ≠ b)
    (hP : P * P = P) (hcomm : M * P = P * M) (hsq : M * M * P = b • P) :
    (M * P).trace = 0 := by
  let T : (α → ℚ) →ₗ[ℚ] (α → ℚ) := Matrix.toLin' M
  let Q : (α → ℚ) →ₗ[ℚ] (α → ℚ) := Matrix.toLin' P
  have hQ_idem : ∀ x, Q (Q x) = Q x := fun x => by
    have := congrArg (fun A => Matrix.toLin' A x) hP
    simpa [Q, Matrix.toLin'_mul] using this
  have hTQ : ∀ x, T (Q x) = Q (T x) := fun x => by
    have := congrArg (fun A => Matrix.toLin' A x) hcomm
    simpa [T, Q, Matrix.toLin'_mul] using this
  have hTTQ : ∀ x, T (T (Q x)) = b • Q x := fun x => by
    have := congrArg (fun A => Matrix.toLin' A x) hsq
    simpa [T, Q, Matrix.toLin'_mul] using this
  let U : Submodule ℚ (α → ℚ) := LinearMap.range Q
  let K : Submodule ℚ (α → ℚ) := LinearMap.ker Q
  have hcompl : IsCompl U K := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro x ⟨y, rfl⟩ hx
      rw [LinearMap.mem_ker] at hx
      rw [← hQ_idem y, hx]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x = Q x + (x - Q x) := by abel
      rw [hx]
      refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub, hQ_idem, sub_self]
  have hU_inv : ∀ u ∈ U, T u ∈ U := by
    rintro _ ⟨x, rfl⟩
    exact ⟨T x, (hTQ x).symm⟩
  let TU : U →ₗ[ℚ] U := T.restrict hU_inv
  have hTU_sq : TU ∘ₗ TU = b • LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_, ⟨x, rfl⟩⟩
    apply Subtype.ext
    change T (T (Q x)) = b • Q x
    exact hTTQ x
  have htrTU : LinearMap.trace ℚ U TU = 0 :=
    trace_eq_zero_of_sq_eq_smul TU b hnsq hTU_sq
  let e := Submodule.prodEquivOfIsCompl U K hcompl
  have he_apply : ∀ z : U × K, e z = (z.1 : α → ℚ) + (z.2 : α → ℚ) := fun _ => rfl
  let bU := Module.finBasis ℚ U
  let bK := Module.finBasis ℚ K
  let bAll := (bU.prod bK).map e
  have htr_eq : (M * P).trace = LinearMap.trace ℚ (α → ℚ) (T ∘ₗ Q) := by
    rw [← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]
  rw [htr_eq, LinearMap.trace_eq_matrix_trace ℚ bAll (T ∘ₗ Q)]
  dsimp [Matrix.trace]
  rw [Fintype.sum_sum_type]
  have hl : ∀ i, LinearMap.toMatrix bAll bAll (T ∘ₗ Q) (Sum.inl i) (Sum.inl i) =
      LinearMap.toMatrix bU bU TU i i := fun i => by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have hbi : bAll (Sum.inl i) = (bU i : α → ℚ) := by
      simp [bAll, he_apply]
    have hQb : Q (bU i : α → ℚ) = (bU i : α → ℚ) := by
      rcases (bU i).2 with ⟨y, hy⟩
      rw [← hy, hQ_idem]
    have hTQb : (T ∘ₗ Q) (bAll (Sum.inl i)) = e (TU (bU i), 0) := by
      rw [hbi, LinearMap.comp_apply, hQb, he_apply]
      simp [TU]
    rw [hTQb]
    simp [bAll, Module.Basis.map_repr, Module.Basis.prod_repr_inl]
  have hr :
      ∀ j, LinearMap.toMatrix bAll bAll (T ∘ₗ Q) (Sum.inr j) (Sum.inr j) = 0 := fun j => by
    rw [LinearMap.toMatrix_apply]
    have hbj : bAll (Sum.inr j) = (bK j : α → ℚ) := by
      simp [bAll, he_apply]
    have hQb : Q (bK j : α → ℚ) = 0 := (bK j).2
    rw [hbj, LinearMap.comp_apply, hQb, map_zero, map_zero]
    simp
  simp_rw [hl, hr]
  rw [Finset.sum_const_zero, add_zero]
  change (LinearMap.toMatrix bU bU TU).trace = 0
  rw [← LinearMap.trace_eq_matrix_trace ℚ bU TU, htrTU]

end RationalTrace

section CombinatorialHelpers

/-- Elementary convexity inequality for binomial coefficients (`x.choose 2`):
for all `x k : ℕ`, `2 * x.choose 2 + k * (k + 1) ≥ 2 * k * x`. -/
lemma two_mul_choose_two_ge (x k : ℕ) :
    2 * k * x ≤ 2 * x.choose 2 + k * (k + 1) := by
  have h2c : 2 * x.choose 2 = x * (x - 1) := by
    rw [Nat.choose_two_right]
    have hev : Even (x * (x - 1)) := Nat.even_mul_pred_self x
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
  rw [h2c]
  cases x with
  | zero => simp
  | succ m =>
    have h1 : (m + 1 - 1) = m := by omega
    rw [h1]
    zify
    nlinarith [sq_nonneg ((m : ℤ) - (k : ℤ))]

/-- Summed convexity bound (HMY Lemma 2.14 / Howe–Huffman–Kohlmeyer–Kruer `hexagon:2611.00751v1` Lemma 2.3):
for any `f : α → ℕ`, `s : Finset α`, and `k : ℕ`,
`2 * k * (∑ x ∈ s, f x) ≤ 2 * (∑ x ∈ s, (f x).choose 2) + s.card * k * (k + 1)`. -/
lemma sum_choose_two_ge {α : Type*} (s : Finset α) (f : α → ℕ) (k : ℕ) :
    2 * k * (∑ x ∈ s, f x) ≤ 2 * (∑ x ∈ s, (f x).choose 2) + s.card * (k * (k + 1)) := by
  have h := Finset.sum_le_sum (s := s) fun x _ => two_mul_choose_two_ge (f x) k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    smul_eq_mul] at h
  exact h

/-- Caro–Wei theorem: every finite simple graph has an independent set `I` with
`∑ v, 1 / (d(v) + 1) ≤ |I|`, and in particular `|V|² ≤ |I| * ∑ v, (d(v) + 1)`. -/
theorem caro_wei_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      (∑ v : V, (1 : ℚ) / (G.degree v + 1)) ≤ (I.card : ℚ) := by
  suffices ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ I : Finset V, I ⊆ S ∧ G.IsIndepSet (I : Set V) ∧
        (∑ v ∈ S, (1 : ℚ) / (((S.filter (G.Adj v)).card : ℚ) + 1)) ≤ (I.card : ℚ) by
    obtain ⟨I, _, hIind, hIbd⟩ := this (Fintype.card V) Finset.univ rfl
    refine ⟨I, hIind, ?_⟩
    refine le_trans (le_of_eq ?_) hIbd
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 2
    congr 1
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard
    by_cases hS : S.Nonempty
    · -- Pick a vertex u ∈ S minimizing internal degree d_S(u)
      let dS : V → ℕ := fun v => (S.filter (G.Adj v)).card
      obtain ⟨u, huS, humin⟩ := S.exists_min_image dS hS
      let T : Finset V := S.filter (fun w => w ≠ u ∧ ¬ G.Adj u w)
      have hTsub : T ⊆ S := Finset.filter_subset _ S
      have hu_nT : u ∉ T := by simp [T]
      have hTlt : T.card < n := by
        rw [← hScard]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, fun h => hu_nT (h ▸ huS)⟩)
      obtain ⟨I', hI'sub, hI'ind, hI'bd⟩ := ih T.card hTlt T rfl
      refine ⟨insert u I', Finset.insert_subset huS (hI'sub.trans hTsub), ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact (Finset.mem_filter.mp (hI'sub hy)).2.2
        · exact fun h => (Finset.mem_filter.mp (hI'sub hx)).2.2 h.symm
        · exact hI'ind hx hy hxy
      · have hu_nI' : u ∉ I' := fun h => hu_nT (hI'sub h)
        rw [Finset.card_insert_of_notMem hu_nI', Nat.cast_add, Nat.cast_one]
        let Ncl : Finset V := insert u (S.filter (G.Adj u))
        have hSpart : S = Ncl ∪ T := by
          ext w
          simp only [Ncl, T, mem_union, mem_insert, mem_filter]
          constructor
          · intro hw
            by_cases hwu : w = u
            · exact Or.inl (Or.inl hwu)
            · by_cases hadj : G.Adj u w
              · exact Or.inl (Or.inr ⟨hw, hadj⟩)
              · exact Or.inr ⟨hw, hwu, hadj⟩
          · rintro ((rfl | ⟨hw, _⟩) | ⟨hw, _, _⟩) <;> assumption
        have hdisj : Disjoint Ncl T := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          simp only [Ncl, mem_insert, mem_filter] at hw1
          simp only [T, mem_filter] at hw2
          rcases hw1 with rfl | ⟨_, hadj⟩
          · exact hw2.2.1 rfl
          · exact hw2.2.2 hadj
        have hNcl_card : Ncl.card = dS u + 1 := by
          rw [Finset.card_insert_of_notMem (by simp)]
        have hNcl_sum : (∑ v ∈ Ncl, (1 : ℚ) / ((dS v : ℚ) + 1)) ≤ 1 := by
          calc (∑ v ∈ Ncl, (1 : ℚ) / ((dS v : ℚ) + 1))
              ≤ ∑ _v ∈ Ncl, (1 : ℚ) / ((dS u : ℚ) + 1) := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvS : v ∈ S := by
                  simp only [Ncl, mem_insert, mem_filter] at hv
                  rcases hv with rfl | ⟨h, _⟩ <;> assumption
                have hle : dS u ≤ dS v := humin v hvS
                have hpos : (0 : ℚ) < (dS u : ℚ) + 1 := by
                  exact_mod_cast Nat.succ_pos (dS u)
                exact one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.add_le_add_right hle 1)
            _ = (Ncl.card : ℚ) * ((1 : ℚ) / ((dS u : ℚ) + 1)) := by simp
            _ = 1 := by
                rw [hNcl_card, Nat.cast_add, Nat.cast_one]
                have hne : ((dS u : ℚ) + 1) ≠ 0 :=
                  ne_of_gt (by exact_mod_cast Nat.succ_pos (dS u))
                field_simp
        have hT_sum : (∑ v ∈ T, (1 : ℚ) / ((dS v : ℚ) + 1)) ≤ (I'.card : ℚ) := by
          calc (∑ v ∈ T, (1 : ℚ) / ((dS v : ℚ) + 1))
              ≤ ∑ v ∈ T, (1 : ℚ) / (((T.filter (G.Adj v)).card : ℚ) + 1) := by
                refine Finset.sum_le_sum fun v _ => ?_
                have hle : (T.filter (G.Adj v)).card ≤ dS v :=
                  Finset.card_le_card (Finset.filter_subset_filter _ hTsub)
                have hpos : (0 : ℚ) < ((T.filter (G.Adj v)).card : ℚ) + 1 := by
                  exact_mod_cast Nat.succ_pos _
                exact one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.add_le_add_right hle 1)
            _ ≤ (I'.card : ℚ) := hI'bd
        have hsum_part : (∑ v ∈ S, (1 : ℚ) / ((dS v : ℚ) + 1)) =
            (∑ v ∈ Ncl, (1 : ℚ) / ((dS v : ℚ) + 1)) +
            (∑ v ∈ T, (1 : ℚ) / ((dS v : ℚ) + 1)) := by
          rw [← Finset.sum_union hdisj, ← hSpart]
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      exact ⟨∅, Finset.Subset.refl _, by simp [SimpleGraph.IsIndepSet], by simp⟩

/-- Cauchy–Schwarz corollary of Caro–Wei: `|V|² ≤ |I| * ∑ v, (d(v) + 1)`. -/
theorem caro_wei {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      ((Fintype.card V : ℚ) ^ 2) ≤
        (I.card : ℚ) * (∑ v : V, ((G.degree v : ℚ) + 1)) := by
  obtain ⟨I, hIind, hIbd⟩ := caro_wei_sum G
  refine ⟨I, hIind, ?_⟩
  have hcs : ((Fintype.card V : ℚ) ^ 2) ≤
      (∑ v : V, (1 : ℚ) / ((G.degree v : ℚ) + 1)) *
        (∑ v : V, ((G.degree v : ℚ) + 1)) := by
    have hdiff : (0 : ℚ) ≤ ∑ u : V, ∑ v : V,
        (((G.degree v : ℚ) + 1) / ((G.degree u : ℚ) + 1) +
          ((G.degree u : ℚ) + 1) / ((G.degree v : ℚ) + 1) - 2) := by
      refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
      have hu : (0 : ℚ) < (G.degree u : ℚ) + 1 := by positivity
      have hv : (0 : ℚ) < (G.degree v : ℚ) + 1 := by positivity
      have hsq :
          (0 : ℚ) ≤ (((G.degree v : ℚ) + 1) - ((G.degree u : ℚ) + 1)) ^ 2 := sq_nonneg _
      have hdiv := div_nonneg hsq (mul_pos hu hv).le
      have heq : (((G.degree v : ℚ) + 1) - ((G.degree u : ℚ) + 1)) ^ 2 /
            (((G.degree u : ℚ) + 1) * ((G.degree v : ℚ) + 1)) =
          ((G.degree v : ℚ) + 1) / ((G.degree u : ℚ) + 1) +
            ((G.degree u : ℚ) + 1) / ((G.degree v : ℚ) + 1) - 2 := by
        field_simp; ring
      linarith
    have hexpand : ∑ u : V, ∑ v : V,
        (((G.degree v : ℚ) + 1) / ((G.degree u : ℚ) + 1) +
          ((G.degree u : ℚ) + 1) / ((G.degree v : ℚ) + 1) - 2) =
        2 * ((∑ v : V, (1 : ℚ) / ((G.degree v : ℚ) + 1)) *
          (∑ v : V, ((G.degree v : ℚ) + 1))) - 2 * ((Fintype.card V : ℚ) ^ 2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have h1 : (∑ u : V, ∑ v : V, ((G.degree v : ℚ) + 1) / ((G.degree u : ℚ) + 1)) =
          (∑ u : V, (1 : ℚ) / ((G.degree u : ℚ) + 1)) *
            (∑ v : V, ((G.degree v : ℚ) + 1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      have h2 : (∑ u : V, ∑ v : V, ((G.degree u : ℚ) + 1) / ((G.degree v : ℚ) + 1)) =
          (∑ v : V, (1 : ℚ) / ((G.degree v : ℚ) + 1)) *
            (∑ u : V, ((G.degree u : ℚ) + 1)) := by
        rw [Finset.sum_comm]
        exact h1
      have hsum_deg1 : (∑ v : V, ((G.degree v : ℚ) + 1)) =
          (Fintype.card V : ℚ) + ∑ v : V, (G.degree v : ℚ) := by
        simp [Finset.sum_add_distrib, add_comm]
      rw [h1, h2, hsum_deg1]
      ring
    linarith
  have hsum_nonneg : (0 : ℚ) ≤ ∑ v : V, ((G.degree v : ℚ) + 1) :=
    Finset.sum_nonneg fun v _ => by positivity
  calc ((Fintype.card V : ℚ) ^ 2)
      ≤ (∑ v : V, (1 : ℚ) / ((G.degree v : ℚ) + 1)) *
          (∑ v : V, ((G.degree v : ℚ) + 1)) := hcs
    _ ≤ (I.card : ℚ) * (∑ v : V, ((G.degree v : ℚ) + 1)) :=
      mul_le_mul_of_nonneg_right hIbd hsum_nonneg

end CombinatorialHelpers

section Ws45Shared

/-- HMY Theorem 3.1 stability statement: for every `c ∈ (0, 1)` and sufficiently large even `q`,
every `C₄`-free graph on `q² + q + 1` vertices with at least `E_q - c q / 2` edges is contained
in a polarity graph of order `q`. -/
def HmyStabilityStmt : Prop :=
  ∀ (c : ℚ), 0 < c → c < 1 →
    ∃ Q0 : ℕ, ∀ (q : ℕ), Q0 ≤ q → Even q →
      ∀ (G : SimpleGraph (Fin (q ^ 2 + q + 1))) [DecidableRel G.Adj],
        C4Free G →
        (EqNum q : ℚ) - c * (q : ℚ) / 2 ≤ (G.edgeFinset.card : ℚ) →
        ∃ (P : PolarityGraph q (Fin (q ^ 2 + q + 1))), G ≤ P.graph

/-- A chosen `C₄`-free extremizer at `q = 4^k` (`n = q² + q + 2`) minimizing
`Φ(G) = ∑ d(v)² + 2 N₃(G)` among all `C₄`-free graphs with `ex(n, C₄)` edges. -/
structure ExtremizerAt (k : ℕ) where
  hk : 1 ≤ k
  G : SimpleGraph (Fin ((4 ^ k) ^ 2 + 4 ^ k + 2))
  dec : DecidableRel G.Adj
  c4free : C4Free G
  isExt : G.edgeFinset.card = extremalNumber ((4 ^ k) ^ 2 + 4 ^ k + 2) (cycleGraph 4)
  phiMin : ∀ (H : SimpleGraph (Fin ((4 ^ k) ^ 2 + 4 ^ k + 2))) [DecidableRel H.Adj],
    C4Free H → H.edgeFinset.card = G.edgeFinset.card → phi G ≤ phi H

attribute [instance] ExtremizerAt.dec

/-- Excess `a = e(G) - E_q` of an extremizer at `q = 4^k`. -/
def ExtremizerAt.a {k : ℕ} (E : ExtremizerAt k) : ℕ :=
  E.G.edgeFinset.card - EqNum (4 ^ k)

lemma ExtremizerAt.eq_Eq_add_a {k : ℕ} (E : ExtremizerAt k) :
    E.G.edgeFinset.card = EqNum (4 ^ k) + E.a := by
  have hpow : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have hge := ex_ge_Eq_add_two (2 * k) (by have := E.hk; omega)
  rw [← hpow, ← E.isExt] at hge
  unfold ExtremizerAt.a
  omega

lemma ExtremizerAt.a_ge_two {k : ℕ} (E : ExtremizerAt k) : 2 ≤ E.a := by
  have hpow : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have hge := ex_ge_Eq_add_two (2 * k) (by have := E.hk; omega)
  rw [← hpow, ← E.isExt] at hge
  unfold ExtremizerAt.a
  omega

/-- An infinite sequence of powers of four `q_i = 4^(k_i)` and chosen extremizers satisfying
equation (2.2): `a ≥ ε √q` (i.e. `a ≥ ε · 2^(k_i)`) and `γ ≥ ε q`. -/
structure AssumedSeq where
  eps : ℚ
  heps_pos : 0 < eps
  heps_lt : eps < 1
  k : ℕ → ℕ
  hk_mono : StrictMono k
  hk_pos : ∀ i, 1 ≤ k i
  ext : ∀ i, ExtremizerAt (k i)
  ha : ∀ i, eps * (2 ^ (k i) : ℚ) ≤ ((ext i).a : ℚ)
  hgamma : ∀ i, ∀ (u v : Fin ((4 ^ k i) ^ 2 + 4 ^ k i + 2)),
    u ≠ v → ¬ (ext i).G.Adj u v →
    eps * (4 ^ k i : ℚ) ≤ (N4 (addEdge (ext i).G u v) : ℚ)

/-- Order `q_i = 4^(k_i)` at index `i` of an `AssumedSeq`. -/
abbrev AssumedSeq.q (S : AssumedSeq) (i : ℕ) : ℕ := 4 ^ (S.k i)

/-- Extremizer graph `G_i` at index `i` of an `AssumedSeq`. -/
abbrev AssumedSeq.G (S : AssumedSeq) (i : ℕ) :
    SimpleGraph (Fin ((S.q i) ^ 2 + S.q i + 2)) := (S.ext i).G

/-- Excess `a_i` at index `i` of an `AssumedSeq`. -/
abbrev AssumedSeq.a (S : AssumedSeq) (i : ℕ) : ℕ := (S.ext i).a

/-- Passing to a strictly monotone subsequence preserves `AssumedSeq`. -/
def AssumedSeq.subseq (S : AssumedSeq) (φ : ℕ → ℕ) (hφ : StrictMono φ) : AssumedSeq where
  eps := S.eps
  heps_pos := S.heps_pos
  heps_lt := S.heps_lt
  k := S.k ∘ φ
  hk_mono := S.hk_mono.comp hφ
  hk_pos := fun i => S.hk_pos (φ i)
  ext := fun i => S.ext (φ i)
  ha := fun i => S.ha (φ i)
  hgamma := fun i => S.hgamma (φ i)

lemma AssumedSeq.k_ge (S : AssumedSeq) (i : ℕ) : i + 1 ≤ S.k i := by
  induction i with
  | zero => exact S.hk_pos 0
  | succ m ih =>
    have hlt := S.hk_mono (Nat.lt_add_one m)
    omega

lemma AssumedSeq.q_even (S : AssumedSeq) (i : ℕ) : Even (S.q i) := by
  have hk := S.hk_pos i
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
  rw [AssumedSeq.q, hm, pow_succ]
  exact ⟨2 * 4 ^ m, by ring⟩

/-- Signed deficiency `f_v = q + 1 - d(v)`. -/
def deficiency {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (v : V) : ℤ :=
  (q + 1 : ℤ) - (G.degree v : ℤ)

/-- Low vertices `S = {v : f_v > 0}`. -/
def lowSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Finset V :=
  Finset.univ.filter fun v => 0 < deficiency G q v

/-- Regular vertices `R = {v : f_v = 0}`. -/
def regSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Finset V :=
  Finset.univ.filter fun v => deficiency G q v = 0

/-- High vertices `H* = {v : f_v < 0}`. -/
def highSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Finset V :=
  Finset.univ.filter fun v => deficiency G q v < 0

/-- Neighbor deficiency sum `c_f(v) = ∑_{w ∈ N(v)} f_w`. -/
def cf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (v : V) : ℤ :=
  ∑ w ∈ G.neighborFinset v, deficiency G q w

/-- Positive neighbor deficiency sum `c_f^+(v) = ∑_{w ∈ N(v)} (f_w)_+`. -/
def cfPos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (v : V) : ℕ :=
  ∑ w ∈ G.neighborFinset v, (deficiency G q w).toNat

/-- Total positive deficiency `F_+ = ∑_v (f_v)_+`. -/
def Fpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : ℕ :=
  ∑ v : V, (deficiency G q v).toNat

/-- Zero-codegree adjacency matrix `Z_0`: `(Z_0)_{vw} = 1` if `v ≠ w` and `c(v, w) = 0`. -/
def Z0Mat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  Matrix.of fun u v => if u ≠ v ∧ codeg G u v = 0 then 1 else 0

/-- Defect-augmented adjacency matrix `B = A + diag(f)`. -/
def BMat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Matrix V V ℚ :=
  G.adjMatrix ℚ + Matrix.diagonal (fun v => (deficiency G q v : ℚ))

/-- Defect residual matrix `Z = qI + J - B²`. -/
def ZMat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Matrix V V ℚ :=
  (q : ℚ) • (1 : Matrix V V ℚ) + Matrix.of (fun _ _ => (1 : ℚ)) - BMat G q * BMat G q

/-- Positive partners `P_v = {w : Z_{vw} > 0}`. -/
def posPartners {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (v : V) : Finset V :=
  Finset.univ.filter fun w => 0 < ZMat G q v w

/-- Number of triangles `t_v` containing vertex `v`. -/
def triCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ u ∈ e, G.Adj v u).card

/-- Number `u_l` of regular neighbors of `l` on a triangular edge to `l`. -/
def triRegDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (l : V) : ℕ :=
  ((G.neighborFinset l ∩ regSet G q).filter fun x =>
    ∃ w : V, G.Adj l w ∧ G.Adj x w).card

/-- Low hubs `U = {v ∈ S : |N(v) ∩ S| ≥ θ q}`. -/
def hubSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (θ : ℚ) : Finset V :=
  (lowSet G q).filter fun v => θ * (q : ℚ) ≤ ((G.neighborFinset v ∩ lowSet G q).card : ℚ)

/-- Light vertices `L` (for bounded-deficiency regime): unit lows outside `U` with `u_l < q / 2`. -/
def lightSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (θ : ℚ) : Finset V :=
  (lowSet G q).filter fun l =>
    ((G.neighborFinset l ∩ lowSet G q).card : ℚ) < θ * (q : ℚ) ∧
    deficiency G q l = 1 ∧ 2 * triRegDeg G q l < q

/-- Regular vertices `J*` on triangular edges to light vertices. -/
def JStar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (θ : ℚ) : Finset V :=
  (regSet G q).filter fun v =>
    ∃ l ∈ lightSet G q θ, G.Adj v l ∧ ∃ w : V, G.Adj v w ∧ G.Adj l w

/-- Lemma 3.1: `B` has row sum `q + 1`, `B` and `Z` commute, `Z` has row sum `1` (when
`|V| = q² + q + 2`), and the explicit entry formulas for `Z` and `z(v)`. -/
lemma BMat_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (v : V) :
    ∑ w : V, BMat G q v w = (q : ℚ) + 1 := by
  simp only [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ w : V, if G.Adj v w then (1 : ℚ) else 0) = (G.degree v : ℚ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← card_neighborFinset_eq_degree]
    congr 2; ext w; simp
  have h2 :
      (∑ w : V, if v = w then (deficiency G q v : ℚ) else 0) = (deficiency G q v : ℚ) := by
    simp
  rw [h1, h2]
  simp only [deficiency, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
  ring

open Matrix in
lemma BMat_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    (BMat G q)ᵀ = BMat G q := by
  ext u v
  simp only [Matrix.transpose_apply, BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
    Matrix.diagonal_apply, adj_comm, eq_comm]
  split_ifs with h1 h2 <;> simp_all

lemma BMat_mul_ZMat_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    BMat G q * ZMat G q = ZMat G q * BMat G q := by
  let J : Matrix V V ℚ := Matrix.of fun _ _ => 1
  have hBJ : BMat G q * J = ((q : ℚ) + 1) • J := by
    ext u v
    simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
    exact BMat_row_sum G q u
  have hJB : J * BMat G q = ((q : ℚ) + 1) • J := by
    ext u v
    simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul, Matrix.smul_apply, smul_eq_mul]
    have hsym : ∀ w, BMat G q w v = BMat G q v w := fun w => by
      have := congrFun (congrFun (BMat_symm G q) v) w
      simpa using this
    simp_rw [hsym]
    rw [mul_one]
    exact BMat_row_sum G q v
  change BMat G q * ((q : ℚ) • 1 + J - BMat G q * BMat G q) =
    ((q : ℚ) • 1 + J - BMat G q * BMat G q) * BMat G q
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hBJ, hJB, Matrix.mul_assoc]

lemma ZMat_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (hcard : Fintype.card V = q ^ 2 + q + 2) (v : V) :
    ∑ w : V, ZMat G q v w = 1 := by
  have hB2 : ∑ w : V, (BMat G q * BMat G q) v w = ((q : ℚ) + 1) ^ 2 := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc (∑ x : V, ∑ w : V, BMat G q v x * BMat G q x w)
        = ∑ x : V, BMat G q v x * (∑ w : V, BMat G q x w) := by
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x : V, BMat G q v x * ((q : ℚ) + 1) := by
          simp_rw [BMat_row_sum]
      _ = (∑ x : V, BMat G q v x) * ((q : ℚ) + 1) := (Finset.sum_mul _ _ _).symm
      _ = ((q : ℚ) + 1) ^ 2 := by rw [BMat_row_sum]; ring
  simp only [ZMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hB2]
  have hI : ∑ w : V, (q : ℚ) * (if v = w then 1 else 0) = (q : ℚ) := by simp
  have hJ : ∑ _w : V, (1 : ℚ) = (q : ℚ) ^ 2 + (q : ℚ) + 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    push_cast; ring
  rw [hI, hJ]
  ring

lemma ZMat_diag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (v : V) :
    ZMat G q v v = (deficiency G q v : ℚ) - (deficiency G q v : ℚ) ^ 2 := by
  have hB2 : (BMat G q * BMat G q) v v =
      (G.degree v : ℚ) + (deficiency G q v : ℚ) ^ 2 := by
    rw [Matrix.mul_apply]
    have hterm : ∀ w : V, BMat G q v w * BMat G q w v =
        (if G.Adj v w then (1 : ℚ) else 0) +
        (if v = w then (deficiency G q v : ℚ) ^ 2 else 0) := by
      intro w
      simp only [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
      by_cases hvw : v = w
      · subst hvw; simp [sq]
      · have hwv : w ≠ v := fun h => hvw h.symm
        simp [hvw, hwv, adj_comm]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ w : V, if G.Adj v w then (1 : ℚ) else 0) = (G.degree v : ℚ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← card_neighborFinset_eq_degree]
      congr 2; ext w; simp
    simp [h1]
  simp only [ZMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.of_apply, smul_eq_mul, mul_one, hB2]
  simp only [deficiency, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
  ring

lemma ZMat_offDiag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) {u v : V} (huv : u ≠ v) :
    ZMat G q u v = 1 - (codeg G u v : ℚ) -
      (if G.Adj u v then (deficiency G q u : ℚ) + (deficiency G q v : ℚ) else 0) := by
  have hB2 : (BMat G q * BMat G q) u v = (codeg G u v : ℚ) +
      (if G.Adj u v then (deficiency G q u : ℚ) + (deficiency G q v : ℚ) else 0) := by
    rw [Matrix.mul_apply]
    have hterm : ∀ w : V, BMat G q u w * BMat G q w v =
        (if G.Adj u w ∧ G.Adj w v then (1 : ℚ) else 0) +
        (if u = w then (deficiency G q u : ℚ) * (if G.Adj u v then 1 else 0) else 0) +
        (if w = v then (if G.Adj u v then 1 else 0) * (deficiency G q v : ℚ) else 0) := by
      intro w
      simp only [BMat, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
      by_cases huw : u = w
      · subst huw; simp [huv]
      · by_cases hwv : w = v
        · subst hwv; simp [huw]
        · simp [huw, hwv]
          split_ifs <;> tauto
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 :
        (∑ w : V, if G.Adj u w ∧ G.Adj w v then (1 : ℚ) else 0) = (codeg G u v : ℚ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      unfold codeg
      congr 1; ext w; simp [adj_comm]
    simp only [h1, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  simp only [ZMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne huv,
    Matrix.of_apply, smul_eq_mul, mul_zero, zero_add, hB2]
  ring

lemma Z0Mat_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : C4Free G) (q : ℕ)
    (hcard : Fintype.card V = q ^ 2 + q + 2) (v : V) :
    ∑ w : V, Z0Mat G v w = 1 + (q : ℚ) * (deficiency G q v : ℚ) + (cf G q v : ℚ) := by
  -- Count pairs (w, x) with x ∈ N(v), x ∈ N(w), w ≠ v:
  -- each w ≠ v has codeg(v, w) ∈ {0, 1}.
  have hsum_codeg : (∑ w ∈ Finset.univ.erase v, codeg G v w) =
      ∑ x ∈ G.neighborFinset v, (G.degree x - 1) := by
    have h1 : ∀ w ∈ Finset.univ.erase v,
        codeg G v w = ∑ x ∈ G.neighborFinset v, if G.Adj x w then 1 else 0 := fun w _ => by
      unfold codeg
      rw [← Finset.card_filter]
      congr 1; ext x; simp [adj_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.card_filter, ← card_neighborFinset_eq_degree]
    have hvx : v ∈ G.neighborFinset x := by
      rw [mem_neighborFinset] at hx ⊢; exact hx.symm
    have heq : (Finset.univ.erase v).filter (G.Adj x) = (G.neighborFinset x).erase v := by
      ext w; simp [and_comm]
    rw [heq, card_erase_of_mem hvx]
  have hz0 : (∑ w : V, Z0Mat G v w) =
      ((Finset.univ.erase v).card : ℚ) -
        (∑ w ∈ Finset.univ.erase v, (codeg G v w : ℚ)) := by
    have hv0 : Z0Mat G v v = 0 := by simp [Z0Mat]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hv0, zero_add]
    have hterm :
        ∀ w ∈ Finset.univ.erase v, Z0Mat G v w = 1 - (codeg G v w : ℚ) := fun w hw => by
      have hvw : v ≠ w := (Finset.mem_erase.mp hw).1.symm
      have hle : codeg G v w ≤ 1 := hfree v w hvw
      simp only [Z0Mat, Matrix.of_apply]
      interval_cases h : codeg G v w <;> simp [hvw]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  rw [hz0]
  have hcast : (∑ w ∈ Finset.univ.erase v, (codeg G v w : ℚ)) =
      ∑ x ∈ G.neighborFinset v, ((G.degree x : ℚ) - 1) := by
    rw [← Nat.cast_sum, hsum_codeg, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hdeg1 : 1 ≤ G.degree x := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, by rw [mem_neighborFinset] at hx ⊢; exact hx.symm⟩
    rw [Nat.cast_sub hdeg1, Nat.cast_one]
  rw [hcast, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
  have hcf_eq : (cf G q v : ℚ) =
      (G.degree v : ℚ) * ((q : ℚ) + 1) - ∑ x ∈ G.neighborFinset v, (G.degree x : ℚ) := by
    unfold cf deficiency
    push_cast
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hsub_sum : ∑ x ∈ G.neighborFinset v, ((G.degree x : ℚ) - 1) =
      (∑ x ∈ G.neighborFinset v, (G.degree x : ℚ)) - (G.degree v : ℚ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul,
      mul_one]
  rw [hsub_sum, hcf_eq]
  simp only [deficiency, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hge1 : 1 ≤ q ^ 2 + q + 2 := by omega
  rw [Nat.cast_sub hge1]
  push_cast
  ring

/-- Complete bounded-deficiency structure proved in Sections 2.3–6 of Howe–Huffman–Kohlmeyer–Kruer (`hexagon:2611.00751v1`), serving as the
exact interface between `Ws45Deficiency` and `Ws45Packing`. -/
structure BoundedStructure (S : AssumedSeq) where
  K0 : ℕ
  hK0_pos : 1 ≤ K0
  θ : ℚ
  hθ_pos : 0 < θ
  hθ_small : θ < 1 / (4 * ((K0 : ℚ) + 1))
  b0 : ℚ
  hb0_pos : 0 < b0
  C : ℕ
  hmax_deg : ∀ i v, (S.G i).degree v ≤ S.q i + 2
  hhigh_card : ∀ i, (highSet (S.G i) (S.q i)).card ≤ C
  hFpos_le : ∀ i, Fpos (S.G i) (S.q i) ≤ 2 * S.q i + C
  hK0 : ∀ i v, deficiency (S.G i) (S.q i) v ≤ (K0 : ℤ)
  hhubs_card : ∀ i, (hubSet (S.G i) (S.q i) θ).card ≤ C
  hnonlight_deg : ∀ i v,
    ((S.G i).neighborFinset v ∩ (lowSet (S.G i) (S.q i) \ lightSet (S.G i) (S.q i) θ)).card ≤ C
  hlight_indep : ∀ i, (S.G i).IsIndepSet (lightSet (S.G i) (S.q i) θ : Set _)
  hlight_low_deg : ∀ i, ∀ l ∈ lightSet (S.G i) (S.q i) θ,
    ((S.G i).neighborFinset l ∩ lowSet (S.G i) (S.q i)).card ≤ C
  hlight_tri : ∀ i, ∀ l ∈ lightSet (S.G i) (S.q i) θ, triCount (S.G i) l ≤ C
  hlight_pos : ∀ i, ∀ l ∈ lightSet (S.G i) (S.q i) θ,
    (posPartners (S.G i) (S.q i) l).card ≤ C
  hlight_zero_low : ∀ i, ∀ l ∈ lightSet (S.G i) (S.q i) θ,
    ((lowSet (S.G i) (S.q i)).filter fun w => w ≠ l ∧ codeg (S.G i) l w = 0).card ≤ C
  hJStar_card : ∀ i, (JStar (S.G i) (S.q i) θ).card ≤ C
  hreg_pos : ∀ i, ∀ v ∈ regSet (S.G i) (S.q i), (posPartners (S.G i) (S.q i) v).card ≤ C
  hprop : ∀ i, ∀ l ∈ lowSet (S.G i) (S.q i),
    (posPartners (S.G i) (S.q i) l ∩
      (regSet (S.G i) (S.q i) ∪ lightSet (S.G i) (S.q i) θ)).card ≤ C

end Ws45Shared

end Erdos60Ws45

