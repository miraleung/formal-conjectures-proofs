/-
Copyright 2026 Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer.
Portions adapted from OpenAI (ten-proofs, CompactnessAndDegeneracy.lean,
git blob 0e973d50014e8c800af597ef699ef29b81e42fc6, Apache-2.0).
Lean v4.35.0-rc2 module split and Formal Conjectures packaging by Mira Leung.
See NOTICE for upstream attribution details.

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

public import Erdos566.Defs
public import Mathlib

/-!
# Erdős Problem 566 — Part1

2-degeneracy, parent systems, sampled-cube reduction, retuned binary pair kernels, and Krawtchouk foundations.
-/

@[expose] public section

open Finset SimpleGraph

namespace Erdos566

theorem binEntropy_eq (p : ℝ) :
    Real.binEntropy p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  ring

noncomputable def neighborsWithin {V : Type*} (G : SimpleGraph V)
    (s : Finset V) (v : V) : Finset V := by
  classical
  exact s.filter (G.Adj v)

def IsDegenerate {V : Type*} (r : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ s : Finset V, s.Nonempty →
    ∃ v ∈ s, (neighborsWithin G s v).card ≤ r

abbrev IsTwoDegenerate {V : Type*} (G : SimpleGraph V) : Prop :=
  IsDegenerate 2 G

theorem isTwoDegenerate_of_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : IsTwoDegenerate G) :
    IsTwoDegenerate H := by
  classical
  intro s hs
  let t : Finset V := s.map e.symm.toEquiv.toEmbedding
  have ht : t.Nonempty := by
    obtain ⟨w, hw⟩ := hs
    refine ⟨e.symm w, ?_⟩
    exact Finset.mem_map.mpr ⟨w, hw, rfl⟩
  obtain ⟨v, hv, hcard⟩ := hG t ht
  refine ⟨e v, ?_, ?_⟩
  · change v ∈ s.map e.symm.toEquiv.toEmbedding at hv
    obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp hv
    have hwv : w = e v := by
      apply e.symm.toEquiv.injective
      simpa using heq
    simpa [← hwv] using hw
  · have hneighbors :
        neighborsWithin H s (e v) =
          (neighborsWithin G t v).map e.toEquiv.toEmbedding := by
      ext w
      simp only [neighborsWithin, Finset.mem_filter, Finset.mem_map_equiv]
      have hmembership : e.symm w ∈ t ↔ w ∈ s := by
        change e.symm w ∈ s.map e.symm.toEquiv.toEmbedding ↔ w ∈ s
        constructor
        · intro hmember
          obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp hmember
          have huw : u = w := e.symm.toEquiv.injective heq
          simpa [huw] using hu
        · intro hmember
          exact Finset.mem_map.mpr ⟨w, hmember, rfl⟩
      have hadjacency :
          G.Adj v (e.symm w) ↔ H.Adj (e v) w := by
        simpa using (e.map_rel_iff (a := v) (b := e.symm w)).symm
      exact (and_congr hmembership hadjacency).symm
    rw [hneighbors, Finset.card_map]
    exact hcard

theorem isBipartite_of_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsBipartite) : H.IsBipartite := by
  obtain ⟨coloring⟩ := hG
  exact ⟨coloring.comp e.symm.toHom⟩

structure ParentSystem (V : Type*) where
  level : V → ℕ
  parents : V → Finset V
  parent_level : ∀ ⦃v u : V⦄, u ∈ parents v → level u + 1 = level v
  parent_card : ∀ v : V, (parents v).card ≤ 2

namespace ParentSystem

def graph {V : Type*} (P : ParentSystem V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun v u => u ∈ P.parents v)

theorem graph_adj_iff {V : Type*} (P : ParentSystem V) (v u : V) :
    (P.graph).Adj v u ↔
      v ≠ u ∧ (u ∈ P.parents v ∨ v ∈ P.parents u) := by
  rfl

theorem graph_isBipartite {V : Type*} (P : ParentSystem V) :
    P.graph.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => (⟨P.level v % 2, by omega⟩ : Fin 2)) ?_⟩
  intro v u hadj
  apply Fin.ne_of_val_ne
  change P.level v % 2 ≠ P.level u % 2
  rcases (P.graph_adj_iff v u).mp hadj with ⟨_, huv | huv⟩
  · have hlevel := P.parent_level huv
    omega
  · have hlevel := P.parent_level huv
    omega

theorem graph_isTwoDegenerate {V : Type*} (P : ParentSystem V) :
    IsTwoDegenerate P.graph := by
  classical
  intro s hs
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image s P.level hs
  refine ⟨v, hv, ?_⟩
  have hsubset : neighborsWithin P.graph s v ⊆ P.parents v := by
    intro u hu
    have hus : u ∈ s ∧ P.graph.Adj v u := by
      simpa [neighborsWithin] using hu
    rcases (P.graph_adj_iff v u).mp hus.2 with ⟨_, hparent | hchild⟩
    · exact hparent
    · have hlevel := P.parent_level hchild
      have hle := hmax u hus.1
      omega
  exact (Finset.card_le_card hsubset).trans (P.parent_card v)

end ParentSystem

def PairLayer (baseSize : ℕ) : ℕ → Type
  | 0 => Fin baseSize
  | i + 1 => {parents : Finset (PairLayer baseSize i) // parents.card = 2}

scoped instance pairLayerFintype (baseSize i : ℕ) :
    Fintype (PairLayer baseSize i) := by
  classical
  induction i with
  | zero =>
      change Fintype (Fin baseSize)
      infer_instance
  | succ i ih =>
      letI := ih
      change Fintype
        {parents : Finset (PairLayer baseSize i) // parents.card = 2}
      infer_instance

theorem pairLayer_card_zero (baseSize : ℕ) :
    Fintype.card (PairLayer baseSize 0) = baseSize := by
  change Fintype.card (Fin baseSize) = baseSize
  simp

theorem pairLayer_card_succ (baseSize i : ℕ) :
    Fintype.card (PairLayer baseSize (i + 1)) =
      (Fintype.card (PairLayer baseSize i)).choose 2 := by
  classical
  let layerPairs : Finset (Finset (PairLayer baseSize i)) :=
    (Finset.univ : Finset (PairLayer baseSize i)).powersetCard 2
  let equivalence : PairLayer baseSize (i + 1) ≃ layerPairs :=
    { toFun := fun p =>
        ⟨p.val, by
          apply Finset.mem_powersetCard.mpr
          exact ⟨Finset.subset_univ _, p.property⟩⟩
      invFun := fun p => ⟨p.val, (Finset.mem_powersetCard.mp p.property).2⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  calc
    Fintype.card (PairLayer baseSize (i + 1)) = Fintype.card layerPairs :=
      Fintype.card_congr equivalence
    _ = layerPairs.card := Fintype.card_coe layerPairs
    _ = (Fintype.card (PairLayer baseSize i)).choose 2 := by
      simp [layerPairs]

theorem le_choose_two_of_four {size : ℕ} (hsize : 4 ≤ size) :
    size ≤ size.choose 2 := by
  have hreal : (4 : ℝ) ≤ (size : ℝ) := by
    exact_mod_cast hsize
  have hchoose :
      (size.choose 2 : ℝ) =
        (size : ℝ) * ((size : ℝ) - 1) / 2 :=
    Nat.cast_choose_two ℝ size
  have hbound : (size : ℝ) ≤ (size.choose 2 : ℝ) := by
    rw [hchoose]
    nlinarith [sq_nonneg ((size : ℝ) - 2)]
  exact_mod_cast hbound

theorem pairLayer_card_ge_base
    (baseSize i : ℕ) (hbase : 4 ≤ baseSize) :
    baseSize ≤ Fintype.card (PairLayer baseSize i) := by
  induction i with
  | zero =>
      rw [pairLayer_card_zero]
  | succ i ih =>
      rw [pairLayer_card_succ]
      exact ih.trans
        (le_choose_two_of_four (hbase.trans ih))

noncomputable def pairLayerFinEquiv (baseSize layer : ℕ) :
    PairLayer baseSize layer ≃
      Fin (Fintype.card (PairLayer baseSize layer)) :=
  Fintype.equivFin (PairLayer baseSize layer)

noncomputable def pairLayerPairEquiv (baseSize layer : ℕ) :
    PairLayer (Fintype.card (PairLayer baseSize layer)) 1 ≃
      PairLayer baseSize (layer + 1) := by
  classical
  change
    {parents : Finset
      (Fin (Fintype.card (PairLayer baseSize layer))) //
        parents.card = 2} ≃
      {parents : Finset (PairLayer baseSize layer) //
        parents.card = 2}
  exact
    (pairLayerFinEquiv baseSize layer).symm.finsetCongr.subtypeEquiv
      (fun parents => by
        simp [Equiv.finsetCongr_apply])

theorem pairLayerPair_nonempty
    {parentCount : ℕ}
    (hparents : 2 ≤ parentCount) :
    Nonempty (PairLayer parentCount 1) := by
  apply Fintype.card_pos_iff.mp
  rw [pairLayer_card_succ parentCount 0,
    pairLayer_card_zero]
  exact Nat.choose_pos hparents

abbrev PairVertex (baseSize depth : ℕ) :=
  Σ i : Fin (depth + 1), PairLayer baseSize i.val

def pairLayerEmbedding (baseSize depth i : ℕ) (hi : i < depth + 1) :
    PairLayer baseSize i ↪ PairVertex baseSize depth where
  toFun v := ⟨⟨i, hi⟩, v⟩
  inj' := by
    intro v w heq
    cases heq
    rfl

noncomputable def pairParents (baseSize depth : ℕ) :
    PairVertex baseSize depth → Finset (PairVertex baseSize depth)
  | ⟨⟨0, _⟩, _⟩ => ∅
  | ⟨⟨i + 1, hi⟩, v⟩ =>
      v.val.map (pairLayerEmbedding baseSize depth i (by omega))

noncomputable def pairParentSystem (baseSize depth : ℕ) :
    ParentSystem (PairVertex baseSize depth) where
  level v := v.1.val
  parents := pairParents baseSize depth
  parent_level := by
    classical
    rintro ⟨⟨i, hi⟩, v⟩ ⟨⟨j, hj⟩, u⟩ hparent
    cases i with
    | zero =>
        simp [pairParents] at hparent
    | succ i =>
        change {parents : Finset (PairLayer baseSize i) // parents.card = 2} at v
        simp only [pairParents, Finset.mem_map] at hparent
        obtain ⟨w, _, hw⟩ := hparent
        have hlevels := congrArg
          (fun z : PairVertex baseSize depth => z.1.val) hw
        change i = j at hlevels
        change j + 1 = i + 1
        omega
  parent_card := by
    classical
    rintro ⟨⟨i, hi⟩, v⟩
    cases i with
    | zero =>
        simp [pairParents]
    | succ i =>
        change {parents : Finset (PairLayer baseSize i) // parents.card = 2} at v
        simp [pairParents, v.property]

theorem pairGraph_parent_child_adj
    (baseSize depth layer : ℕ)
    (hlayer : layer + 1 < depth + 1)
    (child : PairLayer baseSize (layer + 1))
    (parent : PairLayer baseSize layer)
    (hparent : parent ∈ child.val) :
    (pairParentSystem baseSize depth).graph.Adj
      (pairLayerEmbedding baseSize depth (layer + 1) hlayer child)
      (pairLayerEmbedding baseSize depth layer (by omega) parent) := by
  apply (ParentSystem.graph_adj_iff _ _ _).mpr
  constructor
  · intro hequal
    have hlevels := congrArg
      (fun vertex : PairVertex baseSize depth => vertex.1.val)
      hequal
    change layer + 1 = layer at hlevels
    omega
  · left
    change
      pairLayerEmbedding baseSize depth layer (by omega) parent ∈
        pairParents baseSize depth
          (pairLayerEmbedding baseSize depth (layer + 1)
            hlayer child)
    change
      pairLayerEmbedding baseSize depth layer (by omega) parent ∈
        child.val.map
          (pairLayerEmbedding baseSize depth layer (by omega))
    exact Finset.mem_map.mpr ⟨parent, hparent, rfl⟩

theorem pairGraph_isBipartite (baseSize depth : ℕ) :
    (pairParentSystem baseSize depth).graph.IsBipartite :=
  ParentSystem.graph_isBipartite (pairParentSystem baseSize depth)

theorem pairGraph_isTwoDegenerate (baseSize depth : ℕ) :
    IsTwoDegenerate (pairParentSystem baseSize depth).graph :=
  ParentSystem.graph_isTwoDegenerate (pairParentSystem baseSize depth)

def pairBaseVertex (baseSize depth : ℕ) (a : Fin baseSize) :
    PairVertex baseSize depth :=
  pairLayerEmbedding baseSize depth 0 (by omega) a

theorem pairLayer_reaches_base (baseSize depth : ℕ) :
    ∀ (i : ℕ) (hi : i < depth + 1) (v : PairLayer baseSize i),
      ∃ a : Fin baseSize,
        (pairParentSystem baseSize depth).graph.Reachable
          (pairLayerEmbedding baseSize depth i hi v)
          (pairBaseVertex baseSize depth a) := by
  intro i
  induction i with
  | zero =>
      intro hi v
      exact ⟨v, SimpleGraph.Reachable.rfl⟩
  | succ i ih =>
      intro hi v
      change {parents : Finset (PairLayer baseSize i) // parents.card = 2} at v
      have hnonempty : v.val.Nonempty := by
        apply Finset.card_pos.mp
        omega
      obtain ⟨parent, hparent⟩ := hnonempty
      let lower := pairLayerEmbedding baseSize depth i (by omega) parent
      let upper := pairLayerEmbedding baseSize depth (i + 1) hi v
      have hedge :
          (pairParentSystem baseSize depth).graph.Adj upper lower := by
        apply (ParentSystem.graph_adj_iff _ upper lower).mpr
        constructor
        · intro heq
          have hlevels := congrArg
            (fun x : PairVertex baseSize depth => x.1.val) heq
          change i + 1 = i at hlevels
          omega
        · left
          change lower ∈ pairParents baseSize depth upper
          change lower ∈
            v.val.map (pairLayerEmbedding baseSize depth i (by omega))
          exact Finset.mem_map.mpr ⟨parent, hparent, rfl⟩
      obtain ⟨a, ha⟩ := ih (by omega) parent
      refine ⟨a, hedge.reachable.trans ?_⟩
      exact ha

theorem pairBaseVertices_reachable (baseSize depth : ℕ)
    (hdepth : 0 < depth) (a b : Fin baseSize) :
    (pairParentSystem baseSize depth).graph.Reachable
      (pairBaseVertex baseSize depth a)
      (pairBaseVertex baseSize depth b) := by
  classical
  letI pairDecidableEq : DecidableEq (PairLayer baseSize 0) := Classical.decEq _
  by_cases hab : a = b
  · subst b
    exact SimpleGraph.Reachable.rfl
  · let pair : PairLayer baseSize 1 :=
      ⟨{a, b}, Finset.card_pair hab⟩
    let bridge := pairLayerEmbedding baseSize depth 1 (by omega) pair
    have hadj (x : Fin baseSize) (hx : x = a ∨ x = b) :
        (pairParentSystem baseSize depth).graph.Adj
          bridge (pairBaseVertex baseSize depth x) := by
      apply (ParentSystem.graph_adj_iff _ bridge _).mpr
      constructor
      · intro heq
        have hlevels := congrArg
          (fun z : PairVertex baseSize depth => z.1.val) heq
        change 1 = 0 at hlevels
        omega
      · left
        change pairBaseVertex baseSize depth x ∈
          pairParents baseSize depth bridge
        have hxmem : x ∈ ({a, b} : Finset (PairLayer baseSize 0)) := by
          rcases hx with hxa | hxb
          · rw [hxa]
            exact @Finset.mem_insert_self (PairLayer baseSize 0)
              pairDecidableEq a ({b} : Finset (PairLayer baseSize 0))
          · rw [hxb]
            exact @Finset.mem_insert_of_mem (PairLayer baseSize 0)
              pairDecidableEq ({b} : Finset (PairLayer baseSize 0)) b a
              (Finset.mem_singleton_self b)
        change
          pairLayerEmbedding baseSize depth 0 (by omega) x ∈
            ({a, b} : Finset (PairLayer baseSize 0)).map
              (pairLayerEmbedding baseSize depth 0 (by omega))
        exact Finset.mem_map.mpr ⟨x, hxmem, rfl⟩
    exact (hadj a (Or.inl rfl)).symm.reachable.trans
      (hadj b (Or.inr rfl)).reachable

theorem pairGraph_connected (baseSize depth : ℕ)
    (hbase : 0 < baseSize) (hdepth : 0 < depth) :
    (pairParentSystem baseSize depth).graph.Connected := by
  let root : Fin baseSize := ⟨0, hbase⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨pairBaseVertex baseSize depth root, ?_⟩
  rintro ⟨⟨i, hi⟩, v⟩
  obtain ⟨a, ha⟩ := pairLayer_reaches_base baseSize depth i hi v
  exact (pairBaseVertices_reachable baseSize depth hdepth root a).trans ha.symm

noncomputable def pairGraphOverFin (baseSize depth : ℕ) :
    SimpleGraph (Fin (Fintype.card (PairVertex baseSize depth))) :=
  (pairParentSystem baseSize depth).graph.overFin rfl

noncomputable def pairGraphOverFinIso (baseSize depth : ℕ) :
    (pairParentSystem baseSize depth).graph ≃g
      pairGraphOverFin baseSize depth :=
  (pairParentSystem baseSize depth).graph.overFinIso rfl

theorem pairGraphOverFin_connected (baseSize depth : ℕ)
    (hbase : 0 < baseSize) (hdepth : 0 < depth) :
    (pairGraphOverFin baseSize depth).Connected :=
  (pairGraphOverFinIso baseSize depth).connected_iff.mp
    (pairGraph_connected baseSize depth hbase hdepth)

theorem pairGraphOverFin_isBipartite (baseSize depth : ℕ) :
    (pairGraphOverFin baseSize depth).IsBipartite :=
  isBipartite_of_iso (pairGraphOverFinIso baseSize depth)
    (pairGraph_isBipartite baseSize depth)

theorem pairGraphOverFin_isTwoDegenerate (baseSize depth : ℕ) :
    IsTwoDegenerate (pairGraphOverFin baseSize depth) :=
  isTwoDegenerate_of_iso (pairGraphOverFinIso baseSize depth)
    (pairGraph_isTwoDegenerate baseSize depth)

end Erdos566

open Finset SimpleGraph

namespace Erdos566

noncomputable def edgesOn {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e => e.toFinset ⊆ S)

theorem card_edgesOn {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    (edgesOn G S).card = (G.induce (S : Set V)).edgeSet.ncard := by
  classical
  rw [edgesOn, G.card_filter_edgeFinset_toFinset_subset]
  exact SimpleGraph.edgeFinset_card.trans (Set.fintypeCard_eq_ncard _)

open Classical in
theorem edgesOn_insert {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (v : V) :
    edgesOn G (insert v S) = edgesOn G S ∪
      (neighborsWithin G S v).image (fun w => s(v, w)) := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
      simp only [edgesOn, mem_filter, SimpleGraph.mem_edgeFinset,
        Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff, mem_insert, mem_union,
        mem_image, neighborsWithin, mem_filter, Sym2.eq_iff]
      constructor
      · rintro ⟨hxy, (hx | hx), (hy | hy)⟩
        · subst x
          subst y
          exact (G.irrefl hxy).elim
        · subst x
          exact Or.inr ⟨y, ⟨hy, hxy⟩, Or.inl ⟨rfl, rfl⟩⟩
        · subst y
          exact Or.inr ⟨x, ⟨hx, hxy.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨hxy, hx, hy⟩
      · rintro (⟨hxy, hx, hy⟩ | ⟨w, ⟨hw, hvw⟩, heq⟩)
        · exact ⟨hxy, Or.inr hx, Or.inr hy⟩
        · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hvw, Or.inl rfl, Or.inr hw⟩
          · exact ⟨hvw.symm, Or.inr hw, Or.inl rfl⟩

open Classical in
theorem card_edgesOn_insert {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (v : V) (hv : v ∉ S) :
    (edgesOn G (insert v S)).card =
      (edgesOn G S).card + (neighborsWithin G S v).card := by
  classical
  rw [edgesOn_insert, card_union_of_disjoint]
  · congr 1
    apply card_image_of_injective
    intro x y hxy
    rcases Sym2.eq_iff.mp hxy with h | h
    · exact h.2
    · exact h.2.trans h.1
  · apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hf
    have hs := (mem_filter.mp he).2
    exact hv (hs (by simp))

theorem edgesOn_empty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    edgesOn G ∅ = ∅ := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => simp [edgesOn]

theorem edgesOn_singleton {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : edgesOn G {v} = ∅ := by
  classical
  rw [← insert_empty_eq, edgesOn_insert, edgesOn_empty]
  simp [neighborsWithin]

/-- Every finite 2-degenerate graph satisfies the exact local edge bound. -/
theorem local_sparsity_of_two_degenerate {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : IsTwoDegenerate G) :
    ∀ S : Finset V, 2 ≤ S.card →
      (G.induce (S : Set V)).edgeSet.ncard ≤ 2 * S.card - 3 := by
  classical
  suffices hs : ∀ S : Finset V, (edgesOn G S).card ≤ 2 * S.card - 3 by
    intro S hS
    rw [← card_edgesOn]
    exact hs S
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  ·
      by_cases hsmall : S.card ≤ 1
      · have hc : S.card = 0 ∨ S.card = 1 := by omega
        rcases hc with hc | hc
        · have heq := card_eq_zero.mp hc
          simp [heq, edgesOn_empty]
        · obtain ⟨v, rfl⟩ := card_eq_one.mp hc
          simp [edgesOn_singleton]
      · have hS : S.Nonempty := card_pos.mp (by omega)
        obtain ⟨v, hv, hdegree⟩ := hG S hS
        have hsub : S.erase v ⊂ S := erase_ssubset hv
        have hrec := ih (S.erase v) hsub
        have hne : v ∉ S.erase v := notMem_erase v S
        have heq := card_edgesOn_insert G (S.erase v) v hne
        rw [insert_erase hv] at heq
        have hn : (neighborsWithin G (S.erase v) v).card ≤ 2 := by
          apply le_trans _ hdegree
          apply card_le_card
          intro w hw
          simp only [neighborsWithin, mem_filter] at hw ⊢
          exact ⟨mem_of_mem_erase hw.1, hw.2⟩
        by_cases htwo : S.card = 2
        · have herase : (S.erase v).card = 1 := by
            rw [card_erase_of_mem hv, htwo]
          obtain ⟨w, hw⟩ := card_eq_one.mp herase
          rw [hw, edgesOn_singleton] at heq
          have hnb : (neighborsWithin G (S.erase v) v).card ≤ 1 := by
            calc
              _ ≤ (S.erase v).card := card_filter_le _ _
              _ = 1 := herase
          rw [hw] at hnb
          simpa [htwo, heq] using hnb
        · have hcard := card_erase_add_one hv
          omega

theorem pairGraph_local_sparsity (baseSize depth : ℕ) :
    ∀ S : Finset (PairVertex baseSize depth), 2 ≤ S.card →
      ((pairParentSystem baseSize depth).graph.induce (S : Set _)).edgeSet.ncard
        ≤ 2 * S.card - 3 :=
  local_sparsity_of_two_degenerate _ (pairGraph_isTwoDegenerate baseSize depth)

theorem pairGraphOverFin_local_sparsity (baseSize depth : ℕ) :
    ∀ S : Finset (Fin (Fintype.card (PairVertex baseSize depth))), 2 ≤ S.card →
      ((pairGraphOverFin baseSize depth).induce (S : Set _)).edgeSet.ncard
        ≤ 2 * S.card - 3 :=
  local_sparsity_of_two_degenerate _ (pairGraphOverFin_isTwoDegenerate baseSize depth)

end Erdos566

open Finset SimpleGraph

namespace Erdos566

/-- The complete-host, two-colour Ramsey property. -/
def RamseyProperty {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (N : ℕ) : Prop :=
  ∀ C : SimpleGraph (Fin N), G.IsContained C ∨ H.IsContained Cᶜ

/-- The ordinary Ramsey number, measured in host vertices. -/
noncomputable def graphRamsey {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) : ℕ :=
  sInf {N : ℕ | RamseyProperty G H N}

/-- Internal copy of Ramsey size linearity matching `SimpleGraph.IsRamseySizeLinear`. -/
def IsRamseySizeLinear {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c > (0 : ℝ), ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    (∀ v, 0 < H.degree v) → (graphRamsey G H : ℝ) ≤ c * H.edgeSet.ncard

theorem finite_ramsey_cliques {V : Type*} (C : SimpleGraph V) :
    ∀ a b : ℕ, ∀ S : Finset V, (a + b).choose a ≤ S.card →
      (∃ A ⊆ S, C.IsNClique a A) ∨ (∃ B ⊆ S, Cᶜ.IsNClique b B) := by
  classical
  intro a
  induction a with
  | zero =>
      intro b S hS
      exact Or.inl ⟨∅, empty_subset _, by simp⟩
  | succ a iha =>
      intro b
      induction b with
      | zero =>
          intro S hS
          exact Or.inr ⟨∅, empty_subset _, by simp⟩
      | succ b ihb =>
          intro S hS
          have hpos : 0 < S.card :=
            (Nat.choose_pos (by omega : a + 1 ≤ a + 1 + (b + 1))).trans_le hS
          obtain ⟨v, hv⟩ := card_pos.mp hpos
          let R := (S.erase v).filter (C.Adj v)
          let B := (S.erase v).filter (fun w => ¬C.Adj v w)
          have hsplit : R.card + B.card + 1 = S.card := by
            have h := card_filter_add_card_filter_not (s := S.erase v) (C.Adj v)
            have he := card_erase_add_one hv
            exact h ▸ he
          have hchoose : (a + 1 + (b + 1)).choose (a + 1) =
              (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              Nat.choose_succ_succ' (a + b + 1) a
          have hRsub : R ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
          have hBsub : B ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
          by_cases hR : (a + (b + 1)).choose a ≤ R.card
          · rcases iha (b + 1) R hR with ⟨A, hA, hclique⟩ | ⟨A, hA, hclique⟩
            · refine Or.inl ⟨insert v A, insert_subset hv (hA.trans hRsub), ?_⟩
              apply hclique.insert
              intro w hw
              exact (mem_filter.mp (hA hw)).2
            · exact Or.inr ⟨A, hA.trans hRsub, hclique⟩
          · have hB : (a + 1 + b).choose (a + 1) ≤ B.card := by omega
            rcases ihb B hB with ⟨A, hA, hclique⟩ | ⟨A, hA, hclique⟩
            · exact Or.inl ⟨A, hA.trans hBsub, hclique⟩
            · refine Or.inr ⟨insert v A, insert_subset hv (hA.trans hBsub), ?_⟩
              apply hclique.insert
              intro w hw
              have hm := mem_filter.mp (hA hw)
              exact ⟨(ne_of_mem_erase hm.1).symm, hm.2⟩

theorem ramseyProperty_exists (p q : ℕ) (G : SimpleGraph (Fin p))
    (H : SimpleGraph (Fin q)) : ∃ N, RamseyProperty G H N := by
  classical
  refine ⟨(p + q).choose p, ?_⟩
  intro C
  have hc := finite_ramsey_cliques C p q univ (by simp)
  rcases hc with ⟨A, _, hA⟩ | ⟨B, _, hB⟩
  · have htop : (⊤ : SimpleGraph (Fin p)).IsContained C :=
      (C.not_cliqueFree_iff_top_isContained p).mp hA.not_cliqueFree
    exact Or.inl ((SimpleGraph.IsContained.of_le le_top).trans htop)
  · have htop : (⊤ : SimpleGraph (Fin q)).IsContained Cᶜ :=
      (Cᶜ.not_cliqueFree_iff_top_isContained q).mp hB.not_cliqueFree
    exact Or.inr ((SimpleGraph.IsContained.of_le le_top).trans htop)

theorem ramseyProperty_graphRamsey (p q : ℕ) (G : SimpleGraph (Fin p))
    (H : SimpleGraph (Fin q)) : RamseyProperty G H (graphRamsey G H) := by
  exact Nat.sInf_mem (ramseyProperty_exists p q G H)

theorem ramseyProperty_mono {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {n N : ℕ} (hn : n ≤ N) (h : RamseyProperty G H n) : RamseyProperty G H N := by
  intro C
  let f : Fin n ↪ Fin N := Fin.castLEEmb hn
  let D := C.comap f
  have hc := h D
  have hd : D.IsContained C := ⟨⟨⟨f, fun hxy => hxy⟩, f.injective⟩⟩
  have hdc : Dᶜ.IsContained Cᶜ := by
    refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    intro x y hxy
    exact ⟨f.injective.ne hxy.1, hxy.2⟩
  exact hc.elim (fun hg => Or.inl (hg.trans hd)) (fun hh => Or.inr (hh.trans hdc))

theorem host_order_lt_graphRamsey {p q N : ℕ} {G : SimpleGraph (Fin p)}
    {H : SimpleGraph (Fin q)} (C : SimpleGraph (Fin N))
    (hG : G.Free C) (hH : H.Free Cᶜ) : N < graphRamsey G H := by
  by_contra h
  have hr := ramseyProperty_mono (Nat.le_of_not_gt h)
    (ramseyProperty_graphRamsey p q G H) C
  exact hr.elim hG hH

theorem completeGraph_has_no_isolates {n : ℕ} (hn : 2 ≤ n) :
    ∀ v, 0 < (⊤ : SimpleGraph (Fin n)).degree v := by
  intro v
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_top, card_compl]
  simp only [Fintype.card_fin, card_singleton]
  omega

theorem completeGraph_edge_count (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  classical
  calc
    (⊤ : SimpleGraph (Fin n)).edgeSet.ncard =
        (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
      exact (SimpleGraph.edgeFinset_card.trans (Set.fintypeCard_eq_ncard _)).symm
    _ = n.choose 2 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- A graph-avoidance witness with more than `c * e(K_n)` vertices defeats `c`. -/
theorem not_ramseySizeLinear_of_clique_witnesses {p : ℕ}
    (G : SimpleGraph (Fin p))
    (witnesses : ∀ c : ℝ, 0 < c → ∃ n N : ℕ, 2 ≤ n ∧
      c * (n.choose 2 : ℝ) < N ∧ ∃ C : SimpleGraph (Fin N),
      G.Free C ∧ (⊤ : SimpleGraph (Fin n)).Free Cᶜ) :
    ¬IsRamseySizeLinear G := by
  classical
  rintro ⟨c, hc, hbound⟩
  obtain ⟨n, N, hn, hN, C, hG, hK⟩ := witnesses c hc
  have hupper := hbound n (⊤ : SimpleGraph (Fin n))
    (completeGraph_has_no_isolates hn)
  rw [completeGraph_edge_count] at hupper
  have hlower := host_order_lt_graphRamsey C hG hK
  have hlower' : (N : ℝ) < graphRamsey G (⊤ : SimpleGraph (Fin n)) := by
    exact_mod_cast hlower
  linarith

end Erdos566

open Finset

namespace Erdos566

noncomputable section

noncomputable def binaryEntropy (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2
def tau : ℝ := 43 / 100
def beta : ℝ := 4857 / 5000
def entropySlack : ℝ := 1 / 100000
noncomputable def entropyThreshold : ℝ := (1 + binaryEntropy (9 / 25)) / 2
def baseSize : ℕ := 10000000
def layerDepth : ℕ := 20000

theorem log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

theorem reduced_log_bounds {y lo hi : ℝ}
    (ht : |(y - 1) / (y + 1)| < 1)
    (hlo : lo < 2 * ((∑ i ∈ range 12,
        ((y - 1) / (y + 1)) ^ (2 * i + 1) / (2 * i + 1)) -
      |(y - 1) / (y + 1)| ^ 25 / (1 - ((y - 1) / (y + 1)) ^ 2)))
    (hhi : 2 * ((∑ i ∈ range 12,
        ((y - 1) / (y + 1)) ^ (2 * i + 1) / (2 * i + 1)) +
      |(y - 1) / (y + 1)| ^ 25 / (1 - ((y - 1) / (y + 1)) ^ 2)) < hi)
    (hy : y + 1 ≠ 0) : lo < Real.log y ∧ Real.log y < hi := by
  have h := Real.sum_range_sub_log_div_le ht 12
  have hid : (1 + (y - 1) / (y + 1)) / (1 - (y - 1) / (y + 1)) = y := by
    field_simp; ring
  rw [hid] at h
  have hb := abs_le.mp h
  norm_num at hb
  constructor <;> linarith

theorem log_scaled_div (y : ℝ) (k : ℕ) (hy : y ≠ 0) :
    Real.log (y / 2 ^ k) = Real.log y - (k : ℝ) * Real.log 2 := by
  rw [Real.log_div hy (pow_ne_zero _ (by norm_num)), Real.log_pow]

set_option maxHeartbeats 2000000 in
theorem log_two_bounds :
    (6931471804 : ℝ) / 10000000000 < Real.log (2 : ℝ) ∧
    Real.log (2 : ℝ) < (6931471807 : ℝ) / 10000000000 := by
  apply reduced_log_bounds
  all_goals norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 2000000 in
theorem log_scaled_36_bounds :
    (3646431134 : ℝ) / 10000000000 < Real.log (36 / 25 : ℝ) ∧
    Real.log (36 / 25 : ℝ) < (3646431137 : ℝ) / 10000000000 := by
  apply reduced_log_bounds
  all_goals norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 2000000 in
theorem log_scaled_64_bounds :
    (2468600778 : ℝ) / 10000000000 < Real.log (32 / 25 : ℝ) ∧
    Real.log (32 / 25 : ℝ) < (2468600781 : ℝ) / 10000000000 := by
  apply reduced_log_bounds
  all_goals norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 2000000 in
theorem log_scaled_43_bounds :
    (5423242907 : ℝ) / 10000000000 < Real.log (43 / 25 : ℝ) ∧
    Real.log (43 / 25 : ℝ) < (5423242910 : ℝ) / 10000000000 := by
  apply reduced_log_bounds
  all_goals norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 2000000 in
theorem log_scaled_57_bounds :
    (1310282623 : ℝ) / 10000000000 < Real.log (57 / 50 : ℝ) ∧
    Real.log (57 / 50 : ℝ) < (1310282626 : ℝ) / 10000000000 := by
  apply reduced_log_bounds
  all_goals norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 2000000 in
theorem log_scaled_0049_bounds :
    (2266573705 : ℝ) / 10000000000 < Real.log (784 / 625 : ℝ) ∧
    Real.log (784 / 625 : ℝ) < (2266573708 : ℝ) / 10000000000 := by
  apply reduced_log_bounds
  all_goals norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 2000000 in
theorem log_scaled_9951_bounds :
    (6882351360 : ℝ) / 10000000000 < Real.log (9951 / 5000 : ℝ) ∧
    Real.log (9951 / 5000 : ℝ) < (6882351363 : ℝ) / 10000000000 := by
  apply reduced_log_bounds
  all_goals norm_num [Finset.sum_range_succ]

theorem entropy_36_bounds :
    (94268 : ℝ) / 100000 < binaryEntropy (9 / 25) ∧
    binaryEntropy (9 / 25) < (94270 : ℝ) / 100000 := by
  have hq : Real.log (9 / 25 : ℝ) =
      Real.log (36 / 25 : ℝ) - 2 * Real.log 2 := by
    convert log_scaled_div (36 / 25) 2 (by norm_num) using 1 <;> norm_num
  have hc : Real.log (16 / 25 : ℝ) =
      Real.log (32 / 25 : ℝ) - Real.log 2 := by
    convert log_scaled_div (32 / 25) 1 (by norm_num) using 1 <;> norm_num
  have hform : Real.binEntropy (9 / 25) =
      -(9 / 25 : ℝ) * Real.log (9 / 25) - (16 / 25) * Real.log (16 / 25) := by
    rw [binEntropy_eq]
    norm_num
  unfold binaryEntropy
  rw [hform, hq, hc]
  constructor
  · apply (lt_div_iff₀ log_two_pos).mpr
    linarith [log_two_bounds.1, log_two_bounds.2,
      log_scaled_36_bounds.1, log_scaled_36_bounds.2,
      log_scaled_64_bounds.1, log_scaled_64_bounds.2]
  · apply (div_lt_iff₀ log_two_pos).mpr
    linarith [log_two_bounds.1, log_two_bounds.2,
      log_scaled_36_bounds.1, log_scaled_36_bounds.2,
      log_scaled_64_bounds.1, log_scaled_64_bounds.2]

theorem entropy_43_bounds :
    (98581 : ℝ) / 100000 < binaryEntropy (43 / 100) ∧
    binaryEntropy (43 / 100) < (98582 : ℝ) / 100000 := by
  have hq : Real.log (43 / 100 : ℝ) =
      Real.log (43 / 25 : ℝ) - 2 * Real.log 2 := by
    convert log_scaled_div (43 / 25) 2 (by norm_num) using 1 <;> norm_num
  have hc : Real.log (57 / 100 : ℝ) =
      Real.log (57 / 50 : ℝ) - Real.log 2 := by
    convert log_scaled_div (57 / 50) 1 (by norm_num) using 1 <;> norm_num
  have hform : Real.binEntropy (43 / 100) =
      -(43 / 100 : ℝ) * Real.log (43 / 100) -
        (57 / 100) * Real.log (57 / 100) := by
    rw [binEntropy_eq]
    norm_num
  unfold binaryEntropy
  rw [hform, hq, hc]
  constructor
  · apply (lt_div_iff₀ log_two_pos).mpr
    linarith [log_two_bounds.1, log_two_bounds.2,
      log_scaled_43_bounds.1, log_scaled_43_bounds.2,
      log_scaled_57_bounds.1, log_scaled_57_bounds.2]
  · apply (div_lt_iff₀ log_two_pos).mpr
    linarith [log_two_bounds.1, log_two_bounds.2,
      log_scaled_43_bounds.1, log_scaled_43_bounds.2,
      log_scaled_57_bounds.1, log_scaled_57_bounds.2]

theorem entropy_0049_bounds :
    (4464 : ℝ) / 100000 < binaryEntropy (49 / 10000) ∧
    binaryEntropy (49 / 10000) < (4465 : ℝ) / 100000 := by
  have hq : Real.log (49 / 10000 : ℝ) =
      Real.log (784 / 625 : ℝ) - 8 * Real.log 2 := by
    convert log_scaled_div (784 / 625) 8 (by norm_num) using 1 <;> norm_num
  have hc : Real.log (9951 / 10000 : ℝ) =
      Real.log (9951 / 5000 : ℝ) - Real.log 2 := by
    convert log_scaled_div (9951 / 5000) 1 (by norm_num) using 1 <;> norm_num
  have hform : Real.binEntropy (49 / 10000) =
      -(49 / 10000 : ℝ) * Real.log (49 / 10000) -
        (9951 / 10000) * Real.log (9951 / 10000) := by
    rw [binEntropy_eq]
    norm_num
  unfold binaryEntropy
  rw [hform, hq, hc]
  constructor
  · apply (lt_div_iff₀ log_two_pos).mpr
    linarith [log_two_bounds.1, log_two_bounds.2,
      log_scaled_0049_bounds.1, log_scaled_0049_bounds.2,
      log_scaled_9951_bounds.1, log_scaled_9951_bounds.2]
  · apply (div_lt_iff₀ log_two_pos).mpr
    linarith [log_two_bounds.1, log_two_bounds.2,
      log_scaled_0049_bounds.1, log_scaled_0049_bounds.2,
      log_scaled_9951_bounds.1, log_scaled_9951_bounds.2]

theorem entropyThreshold_lt : entropyThreshold < (97135 : ℝ) / 100000 := by
  have h := entropy_36_bounds.2
  unfold entropyThreshold
  linarith

theorem spectral_gap_margin :
    (19 : ℝ) / 1250 < (binaryEntropy tau + binaryEntropy (49 / 10000) - 1) / 2 := by
  have h := entropy_43_bounds.1
  have h' := entropy_0049_bounds.1
  unfold tau
  linarith

theorem fingerprint_exponent_margin :
    1 - binaryEntropy tau < (71 : ℝ) / 5000 := by
  have h := entropy_43_bounds.1
  unfold tau
  linarith

theorem growth_rate_margin :
    1 - beta - 2 * ((57 : ℝ) / 4000) = 1 / 10000 := by
  norm_num [beta]

theorem ramsey_exponent :
    (1 - beta) / ((57 : ℝ) / 4000) = 572 / 285 := by
  norm_num [beta]

theorem residual_sample_exponent :
    (197 : ℝ) / 200 - beta = 17 / 1250 := by
  norm_num [beta]

theorem krawtchouk_edge_margin :
    (49 : ℝ) / 10000 < 1 / 2 - Real.sqrt (tau * (1 - tau)) := by
  have hs := Real.sq_sqrt (show 0 ≤ tau * (1 - tau) by norm_num [tau])
  have hn := Real.sqrt_nonneg (tau * (1 - tau))
  norm_num [tau] at hs hn ⊢
  nlinarith

theorem potential_increment {before after conditional error : ℝ}
    (he : error < entropySlack)
    (hl : beta - entropySlack < conditional)
    (hu : conditional ≤ entropyThreshold + (after - before) / 2 + error) :
    (3 : ℝ) / 50000 < after - before := by
  have ht := entropyThreshold_lt
  norm_num [beta, entropySlack] at he hl
  linarith

theorem potential_steps_impossible (potential : ℕ → ℝ)
    (hrange : ∀ i ≤ layerDepth, 0 ≤ potential i ∧ potential i ≤ 1)
    (hsteps : ∀ i < layerDepth, (3 : ℝ) / 50000 < potential (i + 1) - potential i) :
    False := by
  have htotal : ∀ n : ℕ, n ≤ layerDepth →
      (n : ℝ) * (3 / 50000) ≤ potential n - potential 0 := by
    intro n
    induction n with
    | zero => intro hn; simp
    | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        have hstep := hsteps n (by omega)
        push_cast
        linarith
  have hs := (hrange 0 (Nat.zero_le _)).1
  have hf := (hrange layerDepth le_rfl).2
  have ht := htotal layerDepth le_rfl
  norm_num [layerDepth] at ht hf
  linarith

theorem entropy_layers_impossible
    (potential conditional error : ℕ → ℝ)
    (hrange : ∀ i ≤ layerDepth, 0 ≤ potential i ∧ potential i ≤ 1)
    (he : ∀ i < layerDepth, error i < entropySlack)
    (hl : ∀ i < layerDepth, beta - entropySlack < conditional i)
    (hu : ∀ i < layerDepth, conditional i ≤ entropyThreshold +
      (potential (i + 1) - potential i) / 2 + error i) : False := by
  apply potential_steps_impossible potential hrange
  intro i hi
  exact potential_increment (he i hi) (hl i hi) (hu i hi)

end

end Erdos566

open Finset SimpleGraph

namespace Erdos566

noncomputable def counterexampleOrder : ℕ :=
  Fintype.card (PairVertex baseSize layerDepth)

noncomputable def counterexampleGraph : SimpleGraph (Fin counterexampleOrder) :=
  pairGraphOverFin baseSize layerDepth

/-- The original universal statement, with ordinary complete-host Ramsey numbers. -/
def OriginalStatement : Prop :=
  ∀ (p : ℕ) (G : SimpleGraph (Fin p)),
    (∀ S : Finset (Fin p), 2 ≤ S.card →
      (G.induce (S : Set _)).edgeSet.ncard ≤ 2 * S.card - 3) →
    IsRamseySizeLinear G

theorem counterexampleGraph_satisfies_local_premise :
    ∀ S : Finset (Fin counterexampleOrder), 2 ≤ S.card →
      (counterexampleGraph.induce (S : Set _)).edgeSet.ncard ≤ 2 * S.card - 3 :=
  pairGraphOverFin_local_sparsity baseSize layerDepth

theorem counterexampleGraph_bipartite : counterexampleGraph.IsBipartite :=
  pairGraphOverFin_isBipartite baseSize layerDepth

theorem counterexampleGraph_two_degenerate : IsTwoDegenerate counterexampleGraph :=
  pairGraphOverFin_isTwoDegenerate baseSize layerDepth

abbrev Cube (dimension : ℕ) := Fin dimension → Bool

/-- The cutoff is even. Adjacency includes both odd and even positive distances. -/
def cubeCutoff (dimension : ℕ) : ℕ := 2 * (43 * dimension / 200)

def cubeGraph (dimension : ℕ) : SimpleGraph (Cube dimension) :=
  SimpleGraph.fromRel (fun x y => hammingDist x y ≤ cubeCutoff dimension)

theorem cubeGraph_adj_iff {dimension : ℕ} (x y : Cube dimension) :
    (cubeGraph dimension).Adj x y ↔
      x ≠ y ∧ hammingDist x y ≤ cubeCutoff dimension := by
  simp only [cubeGraph, SimpleGraph.fromRel_adj, hammingDist_comm, or_self]

theorem cubeCutoff_even (dimension : ℕ) : Even (cubeCutoff dimension) := by
  exact even_two_mul _

theorem cubeCutoff_multiple (m : ℕ) : cubeCutoff (40000 * m) = 17200 * m := by
  unfold cubeCutoff
  omega

/--
The sampling conclusion. Dimensions are restricted to multiples of 40000
to make the exponential scales integer powers of two. The theorem
Spectrum.sampled_cube_statement below proves this proposition.
-/
def SampledCubeStatement : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ S : Finset (Cube (40000 * m)),
    2 ^ (1144 * m) ≤ 2 * S.card ∧
    counterexampleGraph.Free ((cubeGraph (40000 * m)).induce (S : Set _)) ∧
    (⊤ : SimpleGraph (Fin (2 ^ (570 * m)))).Free
      (((cubeGraph (40000 * m)).induce (S : Set _))ᶜ)

def FiniteWitnessStatement : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∃ C : SimpleGraph (Fin N),
    2 ^ (1144 * m) ≤ 2 * N ∧ counterexampleGraph.Free C ∧
      (⊤ : SimpleGraph (Fin (2 ^ (570 * m)))).Free Cᶜ

theorem finite_witnesses_of_sampled_cube (h : SampledCubeStatement) :
    FiniteWitnessStatement := by
  classical
  obtain ⟨m₀, hm₀⟩ := h
  refine ⟨m₀, ?_⟩
  intro m hm
  obtain ⟨S, hS, hG, hK⟩ := hm₀ m hm
  let P := (cubeGraph (40000 * m)).induce (S : Set _)
  let C := P.overFin rfl
  let e : P ≃g C := P.overFinIso rfl
  refine ⟨Fintype.card S, C, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_coe] using hS
  · intro hc
    apply hG
    exact hc.trans e.symm.isContained
  · intro hc
    apply hK
    have hcompl : Cᶜ.IsContained Pᶜ := by
      refine ⟨⟨⟨e.symm, ?_⟩, e.symm.injective⟩⟩
      intro x y hxy
      refine ⟨e.symm.injective.ne hxy.1, ?_⟩
      intro hp
      exact hxy.2 (by simpa using e.toHom.map_adj hp)
    exact hc.trans hcompl

theorem not_original_of_finite_witnesses (h : FiniteWitnessStatement) :
    ¬OriginalStatement := by
  classical
  obtain ⟨m₀, hm₀⟩ := h
  have hbad : ¬IsRamseySizeLinear counterexampleGraph := by
    apply not_ramseySizeLinear_of_clique_witnesses
    intro c hc
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * c)
    let m := max k (m₀ + 1)
    have hkm : k ≤ m := le_max_left _ _
    have hmm : m₀ + 1 ≤ m := le_max_right _ _
    have hmpos : 0 < m := by omega
    obtain ⟨N, C, hN, hG, hK⟩ := hm₀ m (by omega)
    have hB : 2 ≤ 2 ^ (570 * m) := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (570 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    refine ⟨2 ^ (570 * m), N, hB, ?_, C, hG, hK⟩
    have hcm : 2 * c < (m : ℝ) := hk.trans_le (by exact_mod_cast hkm)
    have hpow : (m : ℝ) < (2 : ℝ) ^ (4 * m) := by
      have hn : m < 2 ^ m := Nat.lt_two_pow_self
      have hn' : m < 2 ^ (4 * m) := hn.trans_le
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact_mod_cast hn'
    have hscale : (2 : ℝ) ^ (1144 * m) =
        (2 : ℝ) ^ (4 * m) * ((2 : ℝ) ^ (570 * m)) ^ 2 := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hNR : (2 : ℝ) ^ (1144 * m) ≤ 2 * (N : ℝ) := by
      exact_mod_cast hN
    have hBpos : 0 < (2 : ℝ) ^ (570 * m) := by positivity
    have hchoose : ((2 ^ (570 * m)).choose 2 : ℝ) =
        ((2 : ℝ) ^ (570 * m)) * ((2 : ℝ) ^ (570 * m) - 1) / 2 := by
      rw [Nat.cast_choose_two]
      norm_num
    rw [hchoose]
    have hcscale : 2 * c < (2 : ℝ) ^ (4 * m) := hcm.trans hpow
    have hproduct := mul_lt_mul_of_pos_right hcscale (sq_pos_of_pos hBpos)
    rw [hscale] at hNR
    nlinarith [mul_pos hc hBpos]
  intro hOriginal
  exact hbad (hOriginal counterexampleOrder counterexampleGraph
    counterexampleGraph_satisfies_local_premise)

/-- This reduction converts the sampling conclusion into the original negation. -/
theorem not_original_of_sampled_cube (h : SampledCubeStatement) :
    ¬OriginalStatement :=
  not_original_of_finite_witnesses (finite_witnesses_of_sampled_cube h)

end Erdos566

/- Binary entropy and probability lemmas (adapted from Apache-2.0 licensed helpers). -/

open Finset Filter
open scoped Topology

namespace Erdos566.Retuned

noncomputable def logTwo (x : ℝ) : ℝ := Real.log x / Real.log 2

noncomputable def binaryEntropy (x : ℝ) : ℝ :=
  Real.binEntropy x / Real.log 2

theorem log_two_pos : 0 < Real.log (2 : ℝ) :=
  Real.log_pos (by norm_num)

theorem binaryEntropy_nonneg {x : ℝ} (hzero : 0 ≤ x)
    (hone : x ≤ 1) : 0 ≤ binaryEntropy x := by
  exact div_nonneg (Real.binEntropy_nonneg hzero hone) log_two_pos.le

theorem binaryEntropy_le_one (x : ℝ) : binaryEntropy x ≤ 1 := by
  unfold binaryEntropy
  apply (div_le_iff₀ log_two_pos).2
  simpa using (Real.binEntropy_le_log_two (p := x))

@[local simp] theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

@[local simp] theorem binaryEntropy_one_sub (x : ℝ) :
    binaryEntropy (1 - x) = binaryEntropy x := by
  simp [binaryEntropy]

@[local fun_prop] theorem binaryEntropy_continuous : Continuous binaryEntropy := by
  exact Real.binEntropy_continuous.div_const _

theorem binaryEntropy_scale_le (probability scale : ℝ)
    (hprobability_zero : 0 ≤ probability)
    (hprobability_one : probability ≤ 1)
    (hscale_zero : 0 ≤ scale)
    (hscale_one : scale ≤ 1) :
    scale * binaryEntropy probability ≤
      binaryEntropy (scale * probability) := by
  have hconcavity := Real.strictConcave_binEntropy.concaveOn.2
    (show probability ∈ Set.Icc (0 : ℝ) 1 from
      ⟨hprobability_zero, hprobability_one⟩)
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
    hscale_zero (sub_nonneg.mpr hscale_one)
    (show scale + (1 - scale) = 1 by ring)
  have hnatural :
      scale * Real.binEntropy probability ≤
        Real.binEntropy (scale * probability) := by
    simpa [smul_eq_mul] using hconcavity
  unfold binaryEntropy
  calc
    scale * (Real.binEntropy probability / Real.log 2) =
      (scale * Real.binEntropy probability) / Real.log 2 := by ring
    _ ≤ Real.binEntropy (scale * probability) / Real.log 2 :=
      (div_le_div_iff_of_pos_right log_two_pos).mpr hnatural

theorem binaryEntropy_subadditive (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x + y ≤ 1) :
    binaryEntropy (x + y) ≤ binaryEntropy x + binaryEntropy y := by
  by_cases hzero : x + y = 0
  · have hxzero : x = 0 := by linarith
    have hyzero : y = 0 := by linarith
    simp [hxzero, hyzero]
  have hpositive : 0 < x + y :=
    lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hzero)
  have hxscale : 0 ≤ x / (x + y) :=
    div_nonneg hx hpositive.le
  have hyscale : 0 ≤ y / (x + y) :=
    div_nonneg hy hpositive.le
  have hxscale_one : x / (x + y) ≤ 1 := by
    apply (div_le_one hpositive).mpr
    linarith
  have hyscale_one : y / (x + y) ≤ 1 := by
    apply (div_le_one hpositive).mpr
    linarith
  have hxentropy := binaryEntropy_scale_le (x + y) (x / (x + y))
    (add_nonneg hx hy) hsum hxscale hxscale_one
  have hyentropy := binaryEntropy_scale_le (x + y) (y / (x + y))
    (add_nonneg hx hy) hsum hyscale hyscale_one
  have hxidentity : x / (x + y) * (x + y) = x := by
    field_simp [hpositive.ne']
  have hyidentity : y / (x + y) * (x + y) = y := by
    field_simp [hpositive.ne']
  rw [hxidentity] at hxentropy
  rw [hyidentity] at hyentropy
  have hcombined := add_le_add hxentropy hyentropy
  have hleft :
      x / (x + y) * binaryEntropy (x + y) +
          y / (x + y) * binaryEntropy (x + y) =
        binaryEntropy (x + y) := by
    field_simp [hpositive.ne']
  rw [hleft] at hcombined
  exact hcombined

theorem abs_binaryEntropy_sub_le_binaryEntropy_abs_sub
    (x y : ℝ)
    (hxzero : 0 ≤ x) (hxone : x ≤ 1)
    (hyzero : 0 ≤ y) (hyone : y ≤ 1) :
    |binaryEntropy x - binaryEntropy y| ≤
      binaryEntropy |x - y| := by
  have hordered :
      ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → x ≤ y →
        |binaryEntropy x - binaryEntropy y| ≤ binaryEntropy |x - y| := by
    intro a b hazero haone hbzero hbone hab
    have hdifference : 0 ≤ b - a := sub_nonneg.mpr hab
    have hforward :
        binaryEntropy b ≤ binaryEntropy a + binaryEntropy (b - a) := by
      have h := binaryEntropy_subadditive a (b - a)
        hazero hdifference (by linarith)
      have hargument : a + (b - a) = b := by ring
      rwa [hargument] at h
    have hbackward :
        binaryEntropy a ≤ binaryEntropy b + binaryEntropy (b - a) := by
      have h := binaryEntropy_subadditive (1 - b) (b - a)
        (sub_nonneg.mpr hbone) hdifference (by linarith)
      have hargument : 1 - b + (b - a) = 1 - a := by ring
      rw [hargument, binaryEntropy_one_sub, binaryEntropy_one_sub] at h
      exact h
    rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_le]
    have hneg : -(a - b) = b - a := by ring
    rw [hneg]
    constructor <;> linarith
  by_cases hxy : x ≤ y
  · exact hordered x y hxzero hxone hyzero hyone hxy
  · have hyx : y ≤ x := le_of_not_ge hxy
    have h := hordered y x hyzero hyone hxzero hxone hyx
    simpa [abs_sub_comm] using h

theorem binaryEntropy_mono_on_half
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hyhalf : y ≤ (2 : ℝ)⁻¹) :
    binaryEntropy x ≤ binaryEntropy y := by
  have hy : 0 ≤ y := hx.trans hxy
  have hxhalf : x ≤ (2 : ℝ)⁻¹ := hxy.trans hyhalf
  have hnatural := Real.binEntropy_strictMonoOn.monotoneOn
    (show x ∈ Set.Icc (0 : ℝ) ((2 : ℝ)⁻¹) from ⟨hx, hxhalf⟩)
    (show y ∈ Set.Icc (0 : ℝ) ((2 : ℝ)⁻¹) from ⟨hy, hyhalf⟩)
    hxy
  unfold binaryEntropy
  exact (div_le_div_iff_of_pos_right log_two_pos).mpr hnatural

noncomputable def binaryPinskerGap (q : ℝ) : ℝ :=
  Real.log 2 - Real.binEntropy q - (2 * q - 1) ^ 2 / 2

noncomputable def binaryPinskerGapDeriv (q : ℝ) : ℝ :=
  Real.log q - Real.log (1 - q) - 2 * (2 * q - 1)

noncomputable def binaryPinskerGapDerivTwo (q : ℝ) : ℝ :=
  q⁻¹ + (1 - q)⁻¹ - 4

theorem binaryPinskerGap_continuous : Continuous binaryPinskerGap := by
  unfold binaryPinskerGap
  fun_prop

theorem binaryPinskerGap_hasDerivAt {q : ℝ}
    (hqzero : q ≠ 0) (hqone : q ≠ 1) :
    HasDerivAt binaryPinskerGap (binaryPinskerGapDeriv q) q := by
  have hlinear : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 q := by
    simpa using (hasDerivAt_const_mul (x := q) (2 : ℝ)).sub_const 1
  have hderiv :=
    ((Real.hasDerivAt_binEntropy hqzero hqone).const_sub (Real.log 2)).sub
      ((hlinear.pow 2).div_const 2)
  convert hderiv using 1
  all_goals
    first
    | rfl
    | (dsimp [binaryPinskerGap, binaryPinskerGapDeriv]; ring)

theorem binaryPinskerGapDeriv_hasDerivAt {q : ℝ}
    (hqzero : q ≠ 0) (hqone : q ≠ 1) :
    HasDerivAt binaryPinskerGapDeriv (binaryPinskerGapDerivTwo q) q := by
  have hlinear : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 q := by
    simpa using (hasDerivAt_const_mul (x := q) (2 : ℝ)).sub_const 1
  have hcomplement : HasDerivAt (fun x : ℝ => 1 - x) (-1) q := by
    simpa using (hasDerivAt_id q).const_sub 1
  have hcomplement_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hqone.symm
  have hderiv :=
    ((Real.hasDerivAt_log hqzero).sub
      (hcomplement.log hcomplement_ne)).sub (hlinear.const_mul 2)
  convert hderiv using 1
  all_goals
    first
    | rfl
    | (dsimp [binaryPinskerGapDeriv, binaryPinskerGapDerivTwo]; ring)

theorem binaryPinskerGapDerivTwo_nonneg {q : ℝ}
    (hqzero : 0 < q) (hqone : q < 1) :
    0 ≤ binaryPinskerGapDerivTwo q := by
  have hcomplement : 0 < 1 - q := sub_pos.mpr hqone
  have hidentity :
      binaryPinskerGapDerivTwo q =
        (2 * q - 1) ^ 2 / (q * (1 - q)) := by
    unfold binaryPinskerGapDerivTwo
    field_simp [hqzero.ne', hcomplement.ne']
    ring
  rw [hidentity]
  exact div_nonneg (sq_nonneg _) (mul_pos hqzero hcomplement).le

theorem binaryPinskerGap_convex :
    ConvexOn ℝ (Set.Icc 0 1) binaryPinskerGap := by
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := binaryPinskerGapDeriv)
    (f'' := binaryPinskerGapDerivTwo)
    (convex_Icc (0 : ℝ) 1)
    binaryPinskerGap_continuous.continuousOn ?_ ?_ ?_
  · intro q hq
    have hq' : q ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa only [interior_Icc] using hq
    exact (binaryPinskerGap_hasDerivAt hq'.1.ne' hq'.2.ne).hasDerivWithinAt
  · intro q hq
    have hq' : q ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa only [interior_Icc] using hq
    exact
      (binaryPinskerGapDeriv_hasDerivAt hq'.1.ne' hq'.2.ne).hasDerivWithinAt
  · intro q hq
    have hq' : q ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa only [interior_Icc] using hq
    exact binaryPinskerGapDerivTwo_nonneg hq'.1 hq'.2

@[local simp] theorem binaryPinskerGap_half :
    binaryPinskerGap ((2 : ℝ)⁻¹) = 0 := by
  unfold binaryPinskerGap
  rw [Real.binEntropy_two_inv]
  norm_num

@[local simp] theorem binaryPinskerGapDeriv_half :
    binaryPinskerGapDeriv ((2 : ℝ)⁻¹) = 0 := by
  unfold binaryPinskerGapDeriv
  norm_num

theorem binary_pinsker (q : ℝ) (hqzero : 0 ≤ q) (hqone : q ≤ 1) :
    Real.binEntropy q ≤
      Real.log 2 - (2 * q - 1) ^ 2 / 2 := by
  have habove :
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (2 : ℝ)⁻¹ ≤ x →
        0 ≤ binaryPinskerGap x := by
    intro x hxzero hxone hxhalf
    by_cases hxeq : x = (2 : ℝ)⁻¹
    · simp [hxeq]
    · have hxstrict : (2 : ℝ)⁻¹ < x :=
        lt_of_le_of_ne hxhalf (Ne.symm hxeq)
      have hmid :
          HasDerivAt binaryPinskerGap 0 ((2 : ℝ)⁻¹) := by
        convert binaryPinskerGap_hasDerivAt
          (q := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) using 1
        exact binaryPinskerGapDeriv_half.symm
      have hslope := binaryPinskerGap_convex.le_slope_of_hasDerivAt
        (show (2 : ℝ)⁻¹ ∈ Set.Icc 0 1 by constructor <;> norm_num)
        (show x ∈ Set.Icc 0 1 from ⟨hxzero, hxone⟩)
        hxstrict hmid
      rw [slope_def_field, binaryPinskerGap_half, sub_zero] at hslope
      rcases (div_nonneg_iff.mp hslope) with hpositive | hnegative
      · exact hpositive.1
      · exfalso
        have hden : 0 < x - (2 : ℝ)⁻¹ := sub_pos.mpr hxstrict
        linarith [hnegative.2]
  by_cases hhalf : (2 : ℝ)⁻¹ ≤ q
  · have hgap := habove q hqzero hqone hhalf
    unfold binaryPinskerGap at hgap
    linarith
  · have hcomplement : (2 : ℝ)⁻¹ ≤ 1 - q := by
      norm_num at hhalf ⊢
      linarith
    have hgap := habove (1 - q) (sub_nonneg.mpr hqone)
      (by linarith) hcomplement
    unfold binaryPinskerGap at hgap
    rw [Real.binEntropy_one_sub] at hgap
    nlinarith

theorem log_le_tangent {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ Real.log c + x / c - 1 := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hc)
  rw [Real.log_div hx.ne' hc.ne'] at hlog
  linarith

theorem log_four_thirds_lt_one_third :
    Real.log ((4 : ℝ) / 3) < (1 : ℝ) / 3 := by
  have hlog := Real.log_lt_sub_one_of_pos
    (show (0 : ℝ) < 4 / 3 by norm_num)
    (show (4 : ℝ) / 3 ≠ 1 by norm_num)
  norm_num at hlog ⊢
  linarith

theorem sqrt_one_add_le (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  have hroot := Real.sqrt_nonneg (1 + x)
  have hsquare := Real.sq_sqrt (show 0 ≤ 1 + x by linarith)
  nlinarith [sq_nonneg x]

theorem normalized_binary_cauchy (a b x y : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) :
    a * x + b * y ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
  have hrad : 0 ≤ x ^ 2 + y ^ 2 :=
    add_nonneg (sq_nonneg x) (sq_nonneg y)
  have hroot := Real.sqrt_nonneg (x ^ 2 + y ^ 2)
  have hsquare := Real.sq_sqrt hrad
  have hidentity :
      (a * x + b * y) ^ 2 + (a * y - b * x) ^ 2 =
        (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
    ring
  rw [hab, one_mul] at hidentity
  nlinarith [sq_nonneg (a * y - b * x)]

theorem binary_log_sum_bound (probability zeroWeight oneWeight : ℝ)
    (hprobability_zero : 0 ≤ probability)
    (hprobability_one : probability ≤ 1)
    (hzeroWeight : 0 < zeroWeight)
    (honeWeight : 0 < oneWeight) :
    Real.binEntropy probability +
        (1 - probability) * Real.log zeroWeight +
        probability * Real.log oneWeight ≤
      Real.log (zeroWeight + oneWeight) := by
  by_cases hzero : probability = 0
  · subst probability
    simpa using Real.log_le_log hzeroWeight
      (le_add_of_nonneg_right honeWeight.le)
  by_cases hone : probability = 1
  · subst probability
    simpa using Real.log_le_log honeWeight
      (le_add_of_nonneg_left hzeroWeight.le)
  have hprobability_pos : 0 < probability :=
    lt_of_le_of_ne hprobability_zero (Ne.symm hzero)
  have hcomplement_pos : 0 < 1 - probability :=
    sub_pos.mpr (lt_of_le_of_ne hprobability_one hone)
  have hnormalize :
      (1 - probability) * (zeroWeight / (1 - probability)) +
          probability * (oneWeight / probability) =
        zeroWeight + oneWeight := by
    field_simp [hprobability_pos.ne', hcomplement_pos.ne']
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.2
    (show zeroWeight / (1 - probability) ∈ Set.Ioi (0 : ℝ) from
      div_pos hzeroWeight hcomplement_pos)
    (show oneWeight / probability ∈ Set.Ioi (0 : ℝ) from
      div_pos honeWeight hprobability_pos)
    hcomplement_pos.le hprobability_pos.le
    (show (1 - probability) + probability = 1 by ring)
  simp only [smul_eq_mul] at hjensen
  rw [hnormalize] at hjensen
  rw [Real.log_div hzeroWeight.ne' hcomplement_pos.ne',
    Real.log_div honeWeight.ne' hprobability_pos.ne'] at hjensen
  have hentropy :
      Real.binEntropy probability =
        -(1 - probability) * Real.log (1 - probability) -
          probability * Real.log probability := by
    rw [binEntropy_eq]
    ring
  rw [hentropy]
  linarith

def binaryCoinMass (q : ℝ) (outcome : Bool) : ℝ :=
  if outcome then q else 1 - q

theorem binaryCoinMass_nonneg {q : ℝ}
    (hqzero : 0 ≤ q) (hqone : q ≤ 1) (outcome : Bool) :
    0 ≤ binaryCoinMass q outcome := by
  cases outcome <;> simp [binaryCoinMass] <;> linarith

def independentBinaryPairMass (q : ℝ) (left right : Bool) : ℝ :=
  binaryCoinMass q left * binaryCoinMass q right

theorem independentBinaryPairMass_nonneg {q : ℝ}
    (hqzero : 0 ≤ q) (hqone : q ≤ 1) (left right : Bool) :
    0 ≤ independentBinaryPairMass q left right := by
  exact mul_nonneg
    (binaryCoinMass_nonneg hqzero hqone left)
    (binaryCoinMass_nonneg hqzero hqone right)

theorem independentBinaryPairMass_sum (q : ℝ) :
    (∑ left : Bool, ∑ right : Bool,
      independentBinaryPairMass q left right) = 1 := by
  simp [Fintype.univ_bool, independentBinaryPairMass, binaryCoinMass]
  ring

structure BinaryPairKernel where
  parentProbability : ℝ
  parentProbability_nonneg : 0 ≤ parentProbability
  parentProbability_le_one : parentProbability ≤ 1
  childProbability : Bool → Bool → ℝ
  childProbability_nonneg : ∀ left right, 0 ≤ childProbability left right
  childProbability_le_one : ∀ left right, childProbability left right ≤ 1

namespace BinaryPairKernel

noncomputable def childMarginal (kernel : BinaryPairKernel) : ℝ :=
  ∑ left : Bool, ∑ right : Bool,
    independentBinaryPairMass kernel.parentProbability left right *
      kernel.childProbability left right

noncomputable def conditionalEntropy (kernel : BinaryPairKernel) : ℝ :=
  ∑ left : Bool, ∑ right : Bool,
    independentBinaryPairMass kernel.parentProbability left right *
      binaryEntropy (kernel.childProbability left right)

def bitDisagreementProbability (parent : Bool) (childProbability : ℝ) : ℝ :=
  if parent then 1 - childProbability else childProbability

noncomputable def averageDisagreement (kernel : BinaryPairKernel) : ℝ :=
  ∑ left : Bool, ∑ right : Bool,
    independentBinaryPairMass kernel.parentProbability left right *
      ((bitDisagreementProbability left
          (kernel.childProbability left right) +
        bitDisagreementProbability right
          (kernel.childProbability left right)) / 2)

theorem childMarginal_nonneg (kernel : BinaryPairKernel) :
    0 ≤ kernel.childMarginal := by
  unfold childMarginal
  apply Finset.sum_nonneg
  intro left _
  apply Finset.sum_nonneg
  intro right _
  exact mul_nonneg
    (independentBinaryPairMass_nonneg
      kernel.parentProbability_nonneg kernel.parentProbability_le_one
      left right)
    (kernel.childProbability_nonneg left right)

theorem childMarginal_le_one (kernel : BinaryPairKernel) :
    kernel.childMarginal ≤ 1 := by
  unfold childMarginal
  calc
    (∑ left : Bool, ∑ right : Bool,
        independentBinaryPairMass kernel.parentProbability left right *
          kernel.childProbability left right) ≤
      ∑ left : Bool, ∑ right : Bool,
        independentBinaryPairMass kernel.parentProbability left right * 1 := by
          apply Finset.sum_le_sum
          intro left _
          apply Finset.sum_le_sum
          intro right _
          exact mul_le_mul_of_nonneg_left
            (kernel.childProbability_le_one left right)
            (independentBinaryPairMass_nonneg
              kernel.parentProbability_nonneg kernel.parentProbability_le_one
              left right)
    _ = 1 := by
      simpa using independentBinaryPairMass_sum kernel.parentProbability

theorem childMarginal_eq_four_outcomes (kernel : BinaryPairKernel) :
    kernel.childMarginal =
      (1 - kernel.parentProbability) ^ 2 *
          kernel.childProbability false false +
        (1 - kernel.parentProbability) * kernel.parentProbability *
          kernel.childProbability false true +
        kernel.parentProbability * (1 - kernel.parentProbability) *
          kernel.childProbability true false +
        kernel.parentProbability ^ 2 *
          kernel.childProbability true true := by
  simp [childMarginal, Fintype.univ_bool,
    independentBinaryPairMass, binaryCoinMass]
  ring

theorem conditionalEntropy_mul_log_two (kernel : BinaryPairKernel) :
    kernel.conditionalEntropy * Real.log 2 =
      (1 - kernel.parentProbability) ^ 2 *
          Real.binEntropy (kernel.childProbability false false) +
        (1 - kernel.parentProbability) * kernel.parentProbability *
          Real.binEntropy (kernel.childProbability false true) +
        kernel.parentProbability * (1 - kernel.parentProbability) *
          Real.binEntropy (kernel.childProbability true false) +
        kernel.parentProbability ^ 2 *
          Real.binEntropy (kernel.childProbability true true) := by
  simp [conditionalEntropy, Fintype.univ_bool,
    independentBinaryPairMass, binaryCoinMass, binaryEntropy]
  field_simp [log_two_pos.ne']
  ring

theorem bitDisagreementProbability_mem_Icc (parent : Bool)
    (childProbability : ℝ)
    (hzero : 0 ≤ childProbability) (hone : childProbability ≤ 1) :
    0 ≤ bitDisagreementProbability parent childProbability ∧
      bitDisagreementProbability parent childProbability ≤ 1 := by
  cases parent <;> simp [bitDisagreementProbability] <;> constructor <;>
    linarith

theorem averageDisagreement_eq_four_outcomes (kernel : BinaryPairKernel) :
    kernel.averageDisagreement =
      (1 - kernel.parentProbability) ^ 2 *
          kernel.childProbability false false +
        kernel.parentProbability * (1 - kernel.parentProbability) +
        kernel.parentProbability ^ 2 *
          (1 - kernel.childProbability true true) := by
  simp [averageDisagreement, Fintype.univ_bool,
    independentBinaryPairMass, binaryCoinMass,
    bitDisagreementProbability]
  ring

noncomputable def smoothed (kernel : BinaryPairKernel)
    (mixing : ℝ) (hmixing_zero : 0 ≤ mixing)
    (hmixing_one : mixing ≤ 1) : BinaryPairKernel where
  parentProbability := kernel.parentProbability
  parentProbability_nonneg := kernel.parentProbability_nonneg
  parentProbability_le_one := kernel.parentProbability_le_one
  childProbability left right :=
    (1 - mixing) * kernel.childProbability left right + mixing / 2
  childProbability_nonneg := by
    intro left right
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr hmixing_one)
        (kernel.childProbability_nonneg left right))
      (div_nonneg hmixing_zero (by norm_num))
  childProbability_le_one := by
    intro left right
    have hproduct := mul_le_mul_of_nonneg_left
      (kernel.childProbability_le_one left right)
      (sub_nonneg.mpr hmixing_one)
    nlinarith

theorem smoothed_childMarginal (kernel : BinaryPairKernel)
    (mixing : ℝ) (hmixing_zero : 0 ≤ mixing)
    (hmixing_one : mixing ≤ 1) :
    (smoothed kernel mixing hmixing_zero hmixing_one).childMarginal =
      (1 - mixing) * kernel.childMarginal + mixing / 2 := by
  rw [childMarginal_eq_four_outcomes,
    childMarginal_eq_four_outcomes kernel]
  simp [smoothed]
  ring

theorem smoothed_averageDisagreement (kernel : BinaryPairKernel)
    (mixing : ℝ) (hmixing_zero : 0 ≤ mixing)
    (hmixing_one : mixing ≤ 1) :
    (smoothed kernel mixing hmixing_zero hmixing_one).averageDisagreement =
      (1 - mixing) * kernel.averageDisagreement + mixing / 2 := by
  rw [averageDisagreement_eq_four_outcomes,
    averageDisagreement_eq_four_outcomes kernel]
  simp [smoothed]
  ring

noncomputable def smoothedConditionalEntropy
    (kernel : BinaryPairKernel) (mixing : ℝ) : ℝ :=
  ∑ left : Bool, ∑ right : Bool,
    independentBinaryPairMass kernel.parentProbability left right *
      binaryEntropy
        ((1 - mixing) * kernel.childProbability left right + mixing / 2)

theorem smoothedConditionalEntropy_continuous (kernel : BinaryPairKernel) :
    Continuous (smoothedConditionalEntropy kernel) := by
  unfold smoothedConditionalEntropy
  fun_prop

theorem smoothed_conditionalEntropy (kernel : BinaryPairKernel)
    (mixing : ℝ) (hmixing_zero : 0 ≤ mixing)
    (hmixing_one : mixing ≤ 1) :
    (smoothed kernel mixing hmixing_zero hmixing_one).conditionalEntropy =
      smoothedConditionalEntropy kernel mixing := by
  rfl

end BinaryPairKernel
end Erdos566.Retuned

/- Retuned binary entropy estimate with weight 9/16 and tangent bound. -/

namespace Erdos566.Retuned

noncomputable section

def weight : ℝ := 9 / 16
def bias : ℝ := 7 / 25
def tangentSame : ℝ := 25 * Real.sqrt 2 / 32
def tangentMixed : ℝ := 3 * Real.sqrt 2 / 4

def entropyConstant : ℝ :=
  (Real.log 2 / 2 + Real.log (25 / 16) / 2 + Real.log (9 / 16) / 4) /
    Real.log 2

def entropySlope : ℝ := -Real.log (9 / 16) / Real.log 2

def logPotential (q a b : ℝ) : ℝ :=
  Real.binEntropy q / 2 +
    (1 - q) ^ 2 * Real.log (a + weight * b) +
    q ^ 2 * Real.log (weight * a + b) +
    2 * q * (1 - q) * Real.log ((3 / 4) * (a + b))

theorem sqrt_two_pos : 0 < Real.sqrt (2 : ℝ) := by positivity

theorem sqrt_two_sq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := by
  exact Real.sq_sqrt (by norm_num)

theorem tangentSame_pos : 0 < tangentSame := by
  unfold tangentSame
  positivity

theorem tangentMixed_pos : 0 < tangentMixed := by
  unfold tangentMixed
  positivity

theorem log_tangentSame :
    Real.log tangentSame = Real.log (25 / 16) - Real.log 2 / 2 := by
  have htwo : (Real.sqrt (2 : ℝ)) ≠ 0 := sqrt_two_pos.ne'
  have hid : tangentSame = (25 / 16) / Real.sqrt 2 := by
    unfold tangentSame
    field_simp
    nlinarith [sqrt_two_sq]
  rw [hid, Real.log_div (by norm_num) htwo, Real.log_sqrt (by norm_num)]

theorem log_tangentMixed :
    Real.log tangentMixed = Real.log (9 / 16) / 2 + Real.log 2 / 2 := by
  have hthree : Real.log (9 / 16 : ℝ) = 2 * Real.log (3 / 4 : ℝ) := by
    have hid : (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 := by norm_num
    rw [hid, Real.log_pow]
    norm_num
  unfold tangentMixed
  rw [Real.log_div (mul_ne_zero (by norm_num) sqrt_two_pos.ne') (by norm_num),
    Real.log_mul (by norm_num) sqrt_two_pos.ne', Real.log_sqrt (by norm_num)]
  have hratio := Real.log_div (show (3 : ℝ) ≠ 0 by norm_num)
    (show (4 : ℝ) ≠ 0 by norm_num)
  rw [hratio] at hthree
  linarith

theorem log_tangent_ratio :
    Real.log tangentSame - Real.log tangentMixed = Real.log (25 / 24 : ℝ) := by
  rw [← Real.log_div tangentSame_pos.ne' tangentMixed_pos.ne']
  congr 1
  unfold tangentSame tangentMixed
  field_simp
  ring

theorem tangent_constant (q : ℝ) :
    ((1 - q) ^ 2 + q ^ 2) * Real.log tangentSame +
        2 * q * (1 - q) * Real.log tangentMixed =
      Real.log (25 / 16) / 2 + Real.log (9 / 16) / 4 +
        (2 * q - 1) ^ 2 * Real.log (25 / 24) / 2 := by
  have hratio := log_tangent_ratio
  rw [log_tangentSame, log_tangentMixed] at hratio ⊢
  linear_combination ((2 * q - 1) ^ 2 / 2) * hratio

theorem tangent_linear (q a b : ℝ) :
    (1 - q) ^ 2 * ((a + weight * b) / tangentSame - 1) +
        q ^ 2 * ((weight * a + b) / tangentSame - 1) +
        2 * q * (1 - q) * (((3 / 4) * (a + b)) / tangentMixed - 1) =
      a * ((1 - bias * (2 * q - 1)) / Real.sqrt 2) +
        b * ((1 + bias * (2 * q - 1)) / Real.sqrt 2) - 1 := by
  unfold weight bias tangentSame tangentMixed
  field_simp
  nlinarith [sqrt_two_sq]

theorem tangent_linear_bound (q a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    a * ((1 - bias * (2 * q - 1)) / Real.sqrt 2) +
        b * ((1 + bias * (2 * q - 1)) / Real.sqrt 2) - 1 ≤
      bias ^ 2 * (2 * q - 1) ^ 2 / 2 := by
  have hid :
      ((1 - bias * (2 * q - 1)) / Real.sqrt 2) ^ 2 +
        ((1 + bias * (2 * q - 1)) / Real.sqrt 2) ^ 2 =
      1 + bias ^ 2 * (2 * q - 1) ^ 2 := by
    field_simp
    nlinarith [sqrt_two_sq]
  have hcauchy := normalized_binary_cauchy a b
    ((1 - bias * (2 * q - 1)) / Real.sqrt 2)
    ((1 + bias * (2 * q - 1)) / Real.sqrt 2) hab
  rw [hid] at hcauchy
  have hsqrt := sqrt_one_add_le (bias ^ 2 * (2 * q - 1) ^ 2) (by positivity)
  linarith

theorem logPotential_le (q a b : ℝ)
    (hqzero : 0 ≤ q) (hqone : q ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1) :
    logPotential q a b ≤ entropyConstant * Real.log 2 := by
  have hfirst := log_le_tangent
    (x := a + weight * b) (c := tangentSame) (by unfold weight; positivity)
    tangentSame_pos
  have hsecond := log_le_tangent
    (x := weight * a + b) (c := tangentSame) (by unfold weight; positivity)
    tangentSame_pos
  have hthird := log_le_tangent
    (x := (3 / 4) * (a + b)) (c := tangentMixed) (by positivity)
    tangentMixed_pos
  have hnonneg : 0 ≤ 2 * q * (1 - q) := by positivity
  have hsum := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hfirst (sq_nonneg (1 - q)))
      (mul_le_mul_of_nonneg_left hsecond (sq_nonneg q)))
    (mul_le_mul_of_nonneg_left hthird hnonneg)
  have hcollected :
      (1 - q) ^ 2 * (Real.log tangentSame + (a + weight * b) / tangentSame - 1) +
        q ^ 2 * (Real.log tangentSame + (weight * a + b) / tangentSame - 1) +
        2 * q * (1 - q) *
          (Real.log tangentMixed + ((3 / 4) * (a + b)) / tangentMixed - 1) =
      (((1 - q) ^ 2 + q ^ 2) * Real.log tangentSame +
        2 * q * (1 - q) * Real.log tangentMixed) +
      ((1 - q) ^ 2 * ((a + weight * b) / tangentSame - 1) +
        q ^ 2 * ((weight * a + b) / tangentSame - 1) +
        2 * q * (1 - q) * (((3 / 4) * (a + b)) / tangentMixed - 1)) := by ring
  rw [hcollected, tangent_constant, tangent_linear] at hsum
  have hlinear := tangent_linear_bound q a b hab
  have hpinsker := binary_pinsker q hqzero hqone
  have hlog : Real.log (25 / 24 : ℝ) ≤ (1 : ℝ) / 24 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 25 / 24 by norm_num)
    linarith
  have hlogmul := mul_le_mul_of_nonneg_left hlog (sq_nonneg (2 * q - 1))
  have hconstant : entropyConstant * Real.log 2 =
      Real.log 2 / 2 + Real.log (25 / 16) / 2 + Real.log (9 / 16) / 4 := by
    unfold entropyConstant
    field_simp [log_two_pos.ne']
  rw [hconstant]
  unfold logPotential
  unfold bias at hlinear hsum
  have hcurvature :
      (2 * q - 1) ^ 2 * Real.log (25 / 24) / 2 +
        (7 / 25 : ℝ) ^ 2 * (2 * q - 1) ^ 2 / 2 - (2 * q - 1) ^ 2 / 4 ≤ 0 := by
    nlinarith only [hlogmul, sq_nonneg (2 * q - 1)]
  nlinarith only [hsum, hlinear, hpinsker, hcurvature]

theorem entropySlope_pos : 0 < entropySlope := by
  unfold entropySlope
  apply div_pos
  · exact neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  · exact log_two_pos

theorem entropyConstant_add_radius :
    entropyConstant + entropySlope * Erdos566.tau = Erdos566.entropyThreshold := by
  have hcomplement : Real.log (25 / 16 : ℝ) = -Real.log (16 / 25) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  have hratio : Real.log (9 / 16 : ℝ) = Real.log (9 / 25) - Real.log (16 / 25) := by
    rw [← Real.log_div (by norm_num : (9 / 25 : ℝ) ≠ 0)
      (by norm_num : (16 / 25 : ℝ) ≠ 0)]
    congr 1
    norm_num
  have hreciprocal : Real.log (25 / 9 : ℝ) = -Real.log (9 / 25) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  unfold entropyConstant entropySlope Erdos566.tau
    Erdos566.entropyThreshold Erdos566.binaryEntropy
  rw [binEntropy_eq, show (1 - (9 / 25 : ℝ)) = 16 / 25 by norm_num]
  rw [hcomplement, hratio]
  field_simp [log_two_pos.ne']
  ring

namespace BinaryPairKernel

theorem conditionalEntropy_logsum_reduction (kernel : BinaryPairKernel)
    (hmarginal_zero : 0 < kernel.childMarginal)
    (hmarginal_one : kernel.childMarginal < 1) :
    kernel.conditionalEntropy * Real.log 2 -
        Real.binEntropy kernel.childMarginal / 2 -
        (-Real.log (9 / 16)) * kernel.averageDisagreement ≤
      logPotential kernel.parentProbability
          (Real.sqrt (1 - kernel.childMarginal))
          (Real.sqrt kernel.childMarginal) -
        Real.binEntropy kernel.parentProbability / 2 := by
  let q : ℝ := kernel.parentProbability
  let v : ℝ := kernel.childMarginal
  let a : ℝ := Real.sqrt (1 - v)
  let b : ℝ := Real.sqrt v
  let z₀₀ : ℝ := kernel.childProbability false false
  let z₀₁ : ℝ := kernel.childProbability false true
  let z₁₀ : ℝ := kernel.childProbability true false
  let z₁₁ : ℝ := kernel.childProbability true true
  have hqzero : 0 ≤ q := kernel.parentProbability_nonneg
  have hqone : q ≤ 1 := kernel.parentProbability_le_one
  have hvzero : 0 < v := hmarginal_zero
  have hvone : v < 1 := hmarginal_one
  have ha : 0 < a := by
    dsimp [a]
    exact Real.sqrt_pos.mpr (sub_pos.mpr hvone)
  have hb : 0 < b := by
    dsimp [b]
    exact Real.sqrt_pos.mpr hvzero
  have hweight : 0 < weight := by norm_num [weight]
  have hrootweight : (0 : ℝ) < 3 / 4 := by norm_num
  have h₀₀ := binary_log_sum_bound z₀₀ a ((weight * b))
    (kernel.childProbability_nonneg false false)
    (kernel.childProbability_le_one false false)
    ha (mul_pos hweight hb)
  have h₀₁ := binary_log_sum_bound z₀₁
    (((3 / 4) * a)) (((3 / 4) * b))
    (kernel.childProbability_nonneg false true)
    (kernel.childProbability_le_one false true)
    (mul_pos hrootweight ha) (mul_pos hrootweight hb)
  have h₁₀ := binary_log_sum_bound z₁₀
    (((3 / 4) * a)) (((3 / 4) * b))
    (kernel.childProbability_nonneg true false)
    (kernel.childProbability_le_one true false)
    (mul_pos hrootweight ha) (mul_pos hrootweight hb)
  have h₁₁ := binary_log_sum_bound z₁₁ ((weight * a)) b
    (kernel.childProbability_nonneg true true)
    (kernel.childProbability_le_one true true)
    (mul_pos hweight ha) hb
  have hcomplement : 0 ≤ 1 - q := sub_nonneg.mpr hqone
  have hscaled₀₀ := mul_le_mul_of_nonneg_left h₀₀
    (sq_nonneg (1 - q))
  have hscaled₀₁ := mul_le_mul_of_nonneg_left h₀₁
    (mul_nonneg hcomplement hqzero)
  have hscaled₁₀ := mul_le_mul_of_nonneg_left h₁₀
    (mul_nonneg hqzero hcomplement)
  have hscaled₁₁ := mul_le_mul_of_nonneg_left h₁₁ (sq_nonneg q)
  have hcombined := add_le_add
    (add_le_add (add_le_add hscaled₀₀ hscaled₀₁) hscaled₁₀)
    hscaled₁₁
  have hmarginal :
      v =
        (1 - q) ^ 2 * z₀₀ +
          (1 - q) * q * z₀₁ +
          q * (1 - q) * z₁₀ +
          q ^ 2 * z₁₁ := by
    simpa [q, v, z₀₀, z₀₁, z₁₀, z₁₁] using
      childMarginal_eq_four_outcomes kernel
  have hentropy :
      kernel.conditionalEntropy * Real.log 2 =
        (1 - q) ^ 2 * Real.binEntropy z₀₀ +
          (1 - q) * q * Real.binEntropy z₀₁ +
          q * (1 - q) * Real.binEntropy z₁₀ +
          q ^ 2 * Real.binEntropy z₁₁ := by
    simpa [q, z₀₀, z₀₁, z₁₀, z₁₁] using
      conditionalEntropy_mul_log_two kernel
  have hdisagreement :
      kernel.averageDisagreement =
        (1 - q) ^ 2 * z₀₀ +
          q * (1 - q) + q ^ 2 * (1 - z₁₁) := by
    simpa [q, z₀₀, z₁₁] using
      averageDisagreement_eq_four_outcomes kernel
  have hloga : Real.log a = Real.log (1 - v) / 2 := by
    dsimp [a]
    exact Real.log_sqrt (sub_pos.mpr hvone).le
  have hlogb : Real.log b = Real.log v / 2 := by
    dsimp [b]
    exact Real.log_sqrt hvzero.le
  have hlogrootweight : Real.log (3 / 4 : ℝ) = Real.log (9 / 16) / 2 := by
    have hid : (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 := by norm_num
    rw [hid, Real.log_pow]
    ring
  have hchildentropy :
      Real.binEntropy v =
        -v * Real.log v - (1 - v) * Real.log (1 - v) := by
    rw [binEntropy_eq]
  have hleft :
      (((1 - q) ^ 2 *
          (Real.binEntropy z₀₀ +
            (1 - z₀₀) * Real.log a + z₀₀ * Real.log ((weight * b))) +
        ((1 - q) * q) *
          (Real.binEntropy z₀₁ +
            (1 - z₀₁) * Real.log (((3 / 4) * a)) +
              z₀₁ * Real.log (((3 / 4) * b)))) +
        (q * (1 - q)) *
          (Real.binEntropy z₁₀ +
            (1 - z₁₀) * Real.log (((3 / 4) * a)) +
              z₁₀ * Real.log (((3 / 4) * b)))) +
        q ^ 2 *
          (Real.binEntropy z₁₁ +
            (1 - z₁₁) * Real.log ((weight * a)) + z₁₁ * Real.log b) =
        kernel.conditionalEntropy * Real.log 2 -
          Real.binEntropy v / 2 -
          (-Real.log (9 / 16)) * kernel.averageDisagreement := by
    rw [hentropy, hdisagreement, hchildentropy,
      Real.log_mul hweight.ne' hb.ne',
      Real.log_mul hrootweight.ne' ha.ne',
      Real.log_mul hrootweight.ne' hb.ne',
      Real.log_mul hweight.ne' ha.ne', hloga, hlogb,
      hlogrootweight]
    unfold weight
    linear_combination
      ((Real.log (1 - v) - Real.log v) / 2) * hmarginal
  have hright :
      (((1 - q) ^ 2 * Real.log (a + (weight * b)) +
        ((1 - q) * q) *
          Real.log (((3 / 4) * a) + ((3 / 4) * b))) +
        (q * (1 - q)) *
          Real.log (((3 / 4) * a) + ((3 / 4) * b))) +
        q ^ 2 * Real.log ((weight * a) + b) =
        logPotential q a b - Real.binEntropy q / 2 := by
    have hmixed : ((3 / 4) * a) + ((3 / 4) * b) = (3 / 4) * (a + b) := by ring
    rw [hmixed]
    unfold logPotential
    ring
  rw [hleft, hright] at hcombined
  simpa [q, v, a, b] using hcombined

theorem conditionalEntropy_bound_of_marginal_interior
    (kernel : BinaryPairKernel)
    (hmarginal_zero : 0 < kernel.childMarginal)
    (hmarginal_one : kernel.childMarginal < 1) :
    kernel.conditionalEntropy ≤
      entropyConstant + entropySlope * kernel.averageDisagreement +
        (binaryEntropy kernel.childMarginal -
          binaryEntropy kernel.parentProbability) / 2 := by
  have hzeroAmplitude :
      0 < Real.sqrt (1 - kernel.childMarginal) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hmarginal_one)
  have honeAmplitude : 0 < Real.sqrt kernel.childMarginal :=
    Real.sqrt_pos.mpr hmarginal_zero
  have hamplitudes :
      Real.sqrt (1 - kernel.childMarginal) ^ 2 +
          Real.sqrt kernel.childMarginal ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_pos.mpr hmarginal_one).le,
      Real.sq_sqrt hmarginal_zero.le]
    ring
  have hpotential := logPotential_le
    kernel.parentProbability
    (Real.sqrt (1 - kernel.childMarginal))
    (Real.sqrt kernel.childMarginal)
    kernel.parentProbability_nonneg kernel.parentProbability_le_one
    hzeroAmplitude honeAmplitude hamplitudes
  have hreduction := conditionalEntropy_logsum_reduction kernel
    hmarginal_zero hmarginal_one
  have hright :
      (entropyConstant + entropySlope * kernel.averageDisagreement +
        (binaryEntropy kernel.childMarginal -
          binaryEntropy kernel.parentProbability) / 2) * Real.log 2 =
        entropyConstant * Real.log 2 +
          (-Real.log (9 / 16)) * kernel.averageDisagreement +
          (Real.binEntropy kernel.childMarginal -
            Real.binEntropy kernel.parentProbability) / 2 := by
    unfold binaryEntropy entropySlope
    field_simp [log_two_pos.ne']
  have hscaled :
      kernel.conditionalEntropy * Real.log 2 ≤
        (entropyConstant + entropySlope * kernel.averageDisagreement +
          (binaryEntropy kernel.childMarginal -
            binaryEntropy kernel.parentProbability) / 2) * Real.log 2 := by
    rw [hright]
    linarith
  exact (mul_le_mul_iff_of_pos_right log_two_pos).mp hscaled

theorem conditionalEntropy_bound (kernel : BinaryPairKernel) :
    kernel.conditionalEntropy ≤
      entropyConstant + entropySlope * kernel.averageDisagreement +
        (binaryEntropy kernel.childMarginal -
          binaryEntropy kernel.parentProbability) / 2 := by
  let mixing : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hmixing_pos (n : ℕ) : 0 < mixing n := by
    dsimp [mixing]
    positivity
  have hmixing_le_one (n : ℕ) : mixing n ≤ 1 := by
    dsimp [mixing]
    apply (div_le_one (by positivity)).mpr
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  let approximation : ℕ → BinaryPairKernel := fun n =>
    smoothed kernel (mixing n) (hmixing_pos n).le (hmixing_le_one n)
  have hmixing_tendsto :
      Filter.Tendsto mixing Filter.atTop (nhds 0) := by
    simpa [mixing] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hmarginal_zero (n : ℕ) : 0 < (approximation n).childMarginal := by
    have hformula := smoothed_childMarginal kernel
      (mixing n) (hmixing_pos n).le (hmixing_le_one n)
    change 0 < (smoothed kernel (mixing n)
      (hmixing_pos n).le (hmixing_le_one n)).childMarginal
    rw [hformula]
    have hnonnegative := mul_nonneg
      (sub_nonneg.mpr (hmixing_le_one n))
      (childMarginal_nonneg kernel)
    have hpositive := div_pos (hmixing_pos n) (by norm_num : (0 : ℝ) < 2)
    linarith
  have hmarginal_one (n : ℕ) : (approximation n).childMarginal < 1 := by
    have hformula := smoothed_childMarginal kernel
      (mixing n) (hmixing_pos n).le (hmixing_le_one n)
    change (smoothed kernel (mixing n)
      (hmixing_pos n).le (hmixing_le_one n)).childMarginal < 1
    rw [hformula]
    have hproduct := mul_le_mul_of_nonneg_left
      (childMarginal_le_one kernel)
      (sub_nonneg.mpr (hmixing_le_one n))
    have hpositive := hmixing_pos n
    nlinarith
  have hconditional_tendsto :
      Filter.Tendsto (fun n => (approximation n).conditionalEntropy)
        Filter.atTop (nhds kernel.conditionalEntropy) := by
    have hcontinuous :=
      (smoothedConditionalEntropy_continuous kernel).continuousAt.tendsto.comp
        hmixing_tendsto
    have hzero :
        smoothedConditionalEntropy kernel 0 = kernel.conditionalEntropy := by
      simp [smoothedConditionalEntropy, conditionalEntropy]
    rw [hzero] at hcontinuous
    refine hcontinuous.congr' ?_
    filter_upwards [] with n
    exact (smoothed_conditionalEntropy kernel
      (mixing n) (hmixing_pos n).le (hmixing_le_one n)).symm
  have hmarginal_tendsto :
      Filter.Tendsto (fun n => (approximation n).childMarginal)
        Filter.atTop (nhds kernel.childMarginal) := by
    have hlinear :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hmixing_tendsto).mul
        (tendsto_const_nhds (x := kernel.childMarginal))
    have hpath := hlinear.add (hmixing_tendsto.div_const 2)
    have hpath' :
        Filter.Tendsto
          (fun n => (1 - mixing n) * kernel.childMarginal + mixing n / 2)
          Filter.atTop (nhds kernel.childMarginal) := by
      simpa using hpath
    convert hpath' using 1
    funext n
    exact smoothed_childMarginal kernel
      (mixing n) (hmixing_pos n).le (hmixing_le_one n)
  have hdisagreement_tendsto :
      Filter.Tendsto (fun n => (approximation n).averageDisagreement)
        Filter.atTop (nhds kernel.averageDisagreement) := by
    have hlinear :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hmixing_tendsto).mul
        (tendsto_const_nhds (x := kernel.averageDisagreement))
    have hpath := hlinear.add (hmixing_tendsto.div_const 2)
    have hpath' :
        Filter.Tendsto
          (fun n => (1 - mixing n) * kernel.averageDisagreement + mixing n / 2)
          Filter.atTop (nhds kernel.averageDisagreement) := by
      simpa using hpath
    convert hpath' using 1
    funext n
    exact smoothed_averageDisagreement kernel
      (mixing n) (hmixing_pos n).le (hmixing_le_one n)
  have hchildentropy_tendsto :=
    binaryEntropy_continuous.continuousAt.tendsto.comp hmarginal_tendsto
  have hparent (n : ℕ) :
      (approximation n).parentProbability = kernel.parentProbability := by
    rfl
  have hright_tendsto :
      Filter.Tendsto
        (fun n =>
          entropyConstant + entropySlope * (approximation n).averageDisagreement +
            (binaryEntropy (approximation n).childMarginal -
              binaryEntropy (approximation n).parentProbability) / 2)
        Filter.atTop
        (nhds
          (entropyConstant + entropySlope * kernel.averageDisagreement +
            (binaryEntropy kernel.childMarginal -
              binaryEntropy kernel.parentProbability) / 2)) := by
    simp_rw [hparent]
    have hdisagreement_term :=
      (tendsto_const_nhds (x := entropySlope)).mul hdisagreement_tendsto
    have hentropy_term :=
      (hchildentropy_tendsto.sub
        (tendsto_const_nhds (x :=
          binaryEntropy kernel.parentProbability))).div_const 2
    have hsum :=
      (tendsto_const_nhds (x := entropyConstant)).add
        (hdisagreement_term.add hentropy_term)
    simpa [add_assoc] using hsum
  refine le_of_tendsto_of_tendsto'
    hconditional_tendsto hright_tendsto ?_
  intro n
  exact conditionalEntropy_bound_of_marginal_interior
    (approximation n) (hmarginal_zero n) (hmarginal_one n)

end BinaryPairKernel

end

end Erdos566.Retuned

/- Without-replacement comparison using the retuned entropy constant and slope. -/

open Finset Filter
open scoped Topology

namespace Erdos566.Retuned

def empiricalBinaryOutcomeCount
    (parentCount oneCount : ℕ) (outcome : Bool) : ℝ :=
  if outcome then (oneCount : ℝ)
  else (parentCount : ℝ) - (oneCount : ℝ)

noncomputable def withoutReplacementBinaryPairMass
    (parentCount oneCount : ℕ) (left right : Bool) : ℝ :=
  empiricalBinaryOutcomeCount parentCount oneCount left *
      (empiricalBinaryOutcomeCount parentCount oneCount right -
        if left = right then 1 else 0) /
    ((parentCount : ℝ) * ((parentCount : ℝ) - 1))

theorem withoutReplacementBinaryPairMass_nonneg
    (parentCount oneCount : ℕ)
    (hparents : 2 ≤ parentCount) (hones : oneCount ≤ parentCount)
    (left right : Bool) :
    0 ≤ withoutReplacementBinaryPairMass parentCount oneCount left right := by
  have hparent_real : (0 : ℝ) < (parentCount : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hparents
  have hparent_minus : 0 < (parentCount : ℝ) - 1 := by
    have htwo : (2 : ℝ) ≤ (parentCount : ℝ) := by
      exact_mod_cast hparents
    linarith
  have hdenominator :
      0 ≤ (parentCount : ℝ) * ((parentCount : ℝ) - 1) :=
    (mul_pos hparent_real hparent_minus).le
  have hone_nonneg : (0 : ℝ) ≤ (oneCount : ℝ) := by positivity
  have hcount : (oneCount : ℝ) ≤ (parentCount : ℝ) := by
    exact_mod_cast hones
  have hzero_nonneg : 0 ≤ (parentCount : ℝ) - (oneCount : ℝ) := by
    linarith
  have hone_diagonal :
      0 ≤ (oneCount : ℝ) * ((oneCount : ℝ) - 1) := by
    by_cases hzero : oneCount = 0
    · simp [hzero]
    · have hone : 1 ≤ oneCount := Nat.one_le_iff_ne_zero.mpr hzero
      have hone_real : (1 : ℝ) ≤ (oneCount : ℝ) := by
        exact_mod_cast hone
      positivity
  have hzero_diagonal :
      0 ≤ ((parentCount : ℝ) - (oneCount : ℝ)) *
        ((parentCount : ℝ) - (oneCount : ℝ) - 1) := by
    by_cases hfull : oneCount = parentCount
    · simp [hfull]
    · have hstrict : oneCount < parentCount :=
        lt_of_le_of_ne hones hfull
      have hsucc : oneCount + 1 ≤ parentCount := by omega
      have hsucc_real :
          (oneCount : ℝ) + 1 ≤ (parentCount : ℝ) := by
        exact_mod_cast hsucc
      have hfactor :
          0 ≤ (parentCount : ℝ) - (oneCount : ℝ) - 1 := by
        linarith
      exact mul_nonneg hzero_nonneg hfactor
  cases left <;> cases right
  · simpa [withoutReplacementBinaryPairMass,
      empiricalBinaryOutcomeCount] using
        div_nonneg hzero_diagonal hdenominator
  · simpa [withoutReplacementBinaryPairMass,
      empiricalBinaryOutcomeCount] using
        div_nonneg (mul_nonneg hzero_nonneg hone_nonneg) hdenominator
  · simpa [withoutReplacementBinaryPairMass,
      empiricalBinaryOutcomeCount] using
        div_nonneg (mul_nonneg hone_nonneg hzero_nonneg) hdenominator
  · simpa [withoutReplacementBinaryPairMass,
      empiricalBinaryOutcomeCount] using
        div_nonneg hone_diagonal hdenominator

theorem withoutReplacementBinaryPairMass_sum
    (parentCount oneCount : ℕ) (hparents : 2 ≤ parentCount) :
    (∑ left : Bool, ∑ right : Bool,
      withoutReplacementBinaryPairMass parentCount oneCount left right) = 1 := by
  have hparent_real : (0 : ℝ) < (parentCount : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hparents
  have hparent_minus : 0 < (parentCount : ℝ) - 1 := by
    have htwo : (2 : ℝ) ≤ (parentCount : ℝ) := by
      exact_mod_cast hparents
    linarith
  simp [Fintype.univ_bool,
    withoutReplacementBinaryPairMass, empiricalBinaryOutcomeCount]
  field_simp [hparent_real.ne', hparent_minus.ne']
  ring

noncomputable def withoutReplacementBinaryPairExpectation
    (parentCount oneCount : ℕ) (f : Bool → Bool → ℝ) : ℝ :=
  ∑ left : Bool, ∑ right : Bool,
    withoutReplacementBinaryPairMass parentCount oneCount left right *
      f left right

theorem withoutReplacementBinaryPairExpectation_sub
    (parentCount oneCount : ℕ) (hparents : 2 ≤ parentCount)
    (f : Bool → Bool → ℝ) :
    withoutReplacementBinaryPairExpectation parentCount oneCount f -
        (∑ left : Bool, ∑ right : Bool,
          independentBinaryPairMass
            ((oneCount : ℝ) / (parentCount : ℝ)) left right *
              f left right) =
      (((oneCount : ℝ) / (parentCount : ℝ)) *
        (1 - (oneCount : ℝ) / (parentCount : ℝ)) /
          ((parentCount : ℝ) - 1)) *
        (f false true + f true false - f false false - f true true) := by
  have hparent_real : (0 : ℝ) < (parentCount : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hparents
  have hparent_minus : 0 < (parentCount : ℝ) - 1 := by
    have htwo : (2 : ℝ) ≤ (parentCount : ℝ) := by
      exact_mod_cast hparents
    linarith
  simp [withoutReplacementBinaryPairExpectation, Fintype.univ_bool,
    withoutReplacementBinaryPairMass, empiricalBinaryOutcomeCount,
    independentBinaryPairMass, binaryCoinMass]
  field_simp [hparent_real.ne', hparent_minus.ne']
  ring

theorem withoutReplacementBinaryPairExpectation_error
    (parentCount oneCount : ℕ)
    (hparents : 2 ≤ parentCount) (hones : oneCount ≤ parentCount)
    (f : Bool → Bool → ℝ)
    (hf : ∀ left right, 0 ≤ f left right ∧ f left right ≤ 1) :
    |withoutReplacementBinaryPairExpectation parentCount oneCount f -
        (∑ left : Bool, ∑ right : Bool,
          independentBinaryPairMass
            ((oneCount : ℝ) / (parentCount : ℝ)) left right *
              f left right)| ≤ 1 / (parentCount : ℝ) := by
  let q : ℝ := (oneCount : ℝ) / (parentCount : ℝ)
  have hparent_real : (0 : ℝ) < (parentCount : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hparents
  have hparent_minus : 0 < (parentCount : ℝ) - 1 := by
    have htwo : (2 : ℝ) ≤ (parentCount : ℝ) := by
      exact_mod_cast hparents
    linarith
  have hqzero : 0 ≤ q := by
    dsimp [q]
    positivity
  have hqone : q ≤ 1 := by
    dsimp [q]
    apply (div_le_one hparent_real).mpr
    exact_mod_cast hones
  have hvariance : q * (1 - q) ≤ (1 : ℝ) / 4 := by
    nlinarith [sq_nonneg (q - 1 / 2)]
  have hscaledvariance :=
    mul_le_mul_of_nonneg_right hvariance hparent_real.le
  have hdelta_nonneg : 0 ≤ q * (1 - q) / ((parentCount : ℝ) - 1) := by
    exact div_nonneg
      (mul_nonneg hqzero (sub_nonneg.mpr hqone))
      hparent_minus.le
  have hdelta_bound :
      2 * (q * (1 - q) / ((parentCount : ℝ) - 1)) ≤
        1 / (parentCount : ℝ) := by
    have htwo : (2 : ℝ) ≤ (parentCount : ℝ) := by
      exact_mod_cast hparents
    rw [show 2 * (q * (1 - q) / ((parentCount : ℝ) - 1)) =
      (2 * (q * (1 - q))) / ((parentCount : ℝ) - 1) by ring]
    apply (div_le_div_iff₀ hparent_minus hparent_real).mpr
    nlinarith
  have hbracket :
      |f false true + f true false - f false false - f true true| ≤
        (2 : ℝ) := by
    rw [abs_le]
    have h₀₀ := hf false false
    have h₀₁ := hf false true
    have h₁₀ := hf true false
    have h₁₁ := hf true true
    constructor <;> linarith
  rw [withoutReplacementBinaryPairExpectation_sub
    parentCount oneCount hparents f, abs_mul]
  change
    |q * (1 - q) / ((parentCount : ℝ) - 1)| *
        |f false true + f true false - f false false - f true true| ≤
      1 / (parentCount : ℝ)
  rw [abs_of_nonneg hdelta_nonneg]
  calc
    (q * (1 - q) / ((parentCount : ℝ) - 1)) *
        |f false true + f true false - f false false - f true true| ≤
      (q * (1 - q) / ((parentCount : ℝ) - 1)) * 2 :=
        mul_le_mul_of_nonneg_left hbracket hdelta_nonneg
    _ ≤ 1 / (parentCount : ℝ) := by
      nlinarith

theorem withoutReplacementBinaryPairExpectation_nonneg
    (parentCount oneCount : ℕ)
    (hparents : 2 ≤ parentCount) (hones : oneCount ≤ parentCount)
    (f : Bool → Bool → ℝ)
    (hf : ∀ left right, 0 ≤ f left right) :
    0 ≤ withoutReplacementBinaryPairExpectation parentCount oneCount f := by
  unfold withoutReplacementBinaryPairExpectation
  apply Finset.sum_nonneg
  intro left _
  apply Finset.sum_nonneg
  intro right _
  exact mul_nonneg
    (withoutReplacementBinaryPairMass_nonneg
      parentCount oneCount hparents hones left right)
    (hf left right)

theorem withoutReplacementBinaryPairExpectation_le_one
    (parentCount oneCount : ℕ)
    (hparents : 2 ≤ parentCount) (hones : oneCount ≤ parentCount)
    (f : Bool → Bool → ℝ)
    (hf : ∀ left right, f left right ≤ 1) :
    withoutReplacementBinaryPairExpectation parentCount oneCount f ≤ 1 := by
  unfold withoutReplacementBinaryPairExpectation
  calc
    (∑ left : Bool, ∑ right : Bool,
        withoutReplacementBinaryPairMass parentCount oneCount left right *
          f left right) ≤
      ∑ left : Bool, ∑ right : Bool,
        withoutReplacementBinaryPairMass parentCount oneCount left right * 1 := by
          apply Finset.sum_le_sum
          intro left _
          apply Finset.sum_le_sum
          intro right _
          exact mul_le_mul_of_nonneg_left (hf left right)
            (withoutReplacementBinaryPairMass_nonneg
              parentCount oneCount hparents hones left right)
    _ = 1 := by
      simpa using
        withoutReplacementBinaryPairMass_sum parentCount oneCount hparents

noncomputable def empiricalChildMarginal
    (parentCount oneCount : ℕ) (kernel : BinaryPairKernel) : ℝ :=
  withoutReplacementBinaryPairExpectation parentCount oneCount
    kernel.childProbability

noncomputable def empiricalConditionalEntropy
    (parentCount oneCount : ℕ) (kernel : BinaryPairKernel) : ℝ :=
  withoutReplacementBinaryPairExpectation parentCount oneCount
    (fun left right => binaryEntropy (kernel.childProbability left right))

noncomputable def empiricalAverageDisagreement
    (parentCount oneCount : ℕ) (kernel : BinaryPairKernel) : ℝ :=
  withoutReplacementBinaryPairExpectation parentCount oneCount
    (fun left right =>
      (BinaryPairKernel.bitDisagreementProbability left
          (kernel.childProbability left right) +
        BinaryPairKernel.bitDisagreementProbability right
          (kernel.childProbability left right)) / 2)

theorem empiricalChildMarginal_mem_Icc
    (parentCount oneCount : ℕ)
    (hparents : 2 ≤ parentCount) (hones : oneCount ≤ parentCount)
    (kernel : BinaryPairKernel) :
    0 ≤ empiricalChildMarginal parentCount oneCount kernel ∧
      empiricalChildMarginal parentCount oneCount kernel ≤ 1 := by
  constructor
  · exact withoutReplacementBinaryPairExpectation_nonneg
      parentCount oneCount hparents hones kernel.childProbability
      kernel.childProbability_nonneg
  · exact withoutReplacementBinaryPairExpectation_le_one
      parentCount oneCount hparents hones kernel.childProbability
      kernel.childProbability_le_one

theorem empiricalChildMarginal_error
    (parentCount oneCount : ℕ)
    (hparents : 2 ≤ parentCount) (hones : oneCount ≤ parentCount)
    (kernel : BinaryPairKernel)
    (hparameter :
      kernel.parentProbability =
        (oneCount : ℝ) / (parentCount : ℝ)) :
    |empiricalChildMarginal parentCount oneCount kernel -
      kernel.childMarginal| ≤ 1 / (parentCount : ℝ) := by
  have herror := withoutReplacementBinaryPairExpectation_error
    parentCount oneCount hparents hones
    kernel.childProbability
    (fun left right =>
      ⟨kernel.childProbability_nonneg left right,
        kernel.childProbability_le_one left right⟩)
  rw [← hparameter] at herror
  simpa [empiricalChildMarginal, BinaryPairKernel.childMarginal] using herror

theorem empiricalConditionalEntropy_error
    (parentCount oneCount : ℕ)
    (hparents : 2 ≤ parentCount) (hones : oneCount ≤ parentCount)
    (kernel : BinaryPairKernel)
    (hparameter :
      kernel.parentProbability =
        (oneCount : ℝ) / (parentCount : ℝ)) :
    |empiricalConditionalEntropy parentCount oneCount kernel -
      kernel.conditionalEntropy| ≤ 1 / (parentCount : ℝ) := by
  have herror := withoutReplacementBinaryPairExpectation_error
    parentCount oneCount hparents hones
    (fun left right => binaryEntropy (kernel.childProbability left right))
    (fun left right =>
      ⟨binaryEntropy_nonneg
        (kernel.childProbability_nonneg left right)
        (kernel.childProbability_le_one left right),
        binaryEntropy_le_one (kernel.childProbability left right)⟩)
  rw [← hparameter] at herror
  simpa [empiricalConditionalEntropy,
    BinaryPairKernel.conditionalEntropy] using herror

theorem empiricalAverageDisagreement_error
    (parentCount oneCount : ℕ)
    (hparents : 2 ≤ parentCount) (hones : oneCount ≤ parentCount)
    (kernel : BinaryPairKernel)
    (hparameter :
      kernel.parentProbability =
        (oneCount : ℝ) / (parentCount : ℝ)) :
    |empiricalAverageDisagreement parentCount oneCount kernel -
      kernel.averageDisagreement| ≤ 1 / (parentCount : ℝ) := by
  let observable : Bool → Bool → ℝ := fun left right =>
    (BinaryPairKernel.bitDisagreementProbability left
        (kernel.childProbability left right) +
      BinaryPairKernel.bitDisagreementProbability right
        (kernel.childProbability left right)) / 2
  have hobservable (left right : Bool) :
      0 ≤ observable left right ∧ observable left right ≤ 1 := by
    have hleft := BinaryPairKernel.bitDisagreementProbability_mem_Icc left
      (kernel.childProbability left right)
      (kernel.childProbability_nonneg left right)
      (kernel.childProbability_le_one left right)
    have hright := BinaryPairKernel.bitDisagreementProbability_mem_Icc right
      (kernel.childProbability left right)
      (kernel.childProbability_nonneg left right)
      (kernel.childProbability_le_one left right)
    dsimp [observable]
    constructor <;> linarith
  have herror := withoutReplacementBinaryPairExpectation_error
    parentCount oneCount hparents hones observable hobservable
  rw [← hparameter] at herror
  simpa [empiricalAverageDisagreement,
    BinaryPairKernel.averageDisagreement, observable] using herror

noncomputable def empiricalEntropyError (layerSize : ℕ) : ℝ :=
  (1 + entropySlope) / (layerSize : ℝ) +
    binaryEntropy (1 / (layerSize : ℝ)) / 2

theorem empiricalChildMarginal_entropy_error
    (parentCount oneCount : ℕ)
    (hparents : 4 ≤ parentCount) (hones : oneCount ≤ parentCount)
    (kernel : BinaryPairKernel)
    (hparameter :
      kernel.parentProbability =
        (oneCount : ℝ) / (parentCount : ℝ)) :
    |binaryEntropy (empiricalChildMarginal parentCount oneCount kernel) -
      binaryEntropy kernel.childMarginal| ≤
        binaryEntropy (1 / (parentCount : ℝ)) := by
  have hparents_two : 2 ≤ parentCount := by omega
  have hempirical := empiricalChildMarginal_mem_Icc
    parentCount oneCount hparents_two hones kernel
  have hchild :
      0 ≤ kernel.childMarginal ∧ kernel.childMarginal ≤ 1 :=
    ⟨BinaryPairKernel.childMarginal_nonneg kernel,
      BinaryPairKernel.childMarginal_le_one kernel⟩
  have hcoupling := empiricalChildMarginal_error
    parentCount oneCount hparents_two hones kernel hparameter
  have hmodulus := abs_binaryEntropy_sub_le_binaryEntropy_abs_sub
    (empiricalChildMarginal parentCount oneCount kernel)
    kernel.childMarginal hempirical.1 hempirical.2 hchild.1 hchild.2
  have hparents_real : (4 : ℝ) ≤ (parentCount : ℝ) := by
    exact_mod_cast hparents
  have hparents_pos : (0 : ℝ) < (parentCount : ℝ) := by
    linarith
  have hhalf : 1 / (parentCount : ℝ) ≤ (2 : ℝ)⁻¹ := by
    apply (div_le_iff₀ hparents_pos).mpr
    norm_num
    linarith
  have hmonotone := binaryEntropy_mono_on_half
    |empiricalChildMarginal parentCount oneCount kernel -
      kernel.childMarginal|
    (1 / (parentCount : ℝ))
    (abs_nonneg _) hcoupling hhalf
  exact hmodulus.trans hmonotone

theorem empiricalConditionalEntropy_bound
    (parentCount oneCount : ℕ)
    (hparents : 4 ≤ parentCount) (hones : oneCount ≤ parentCount)
    (kernel : BinaryPairKernel)
    (hparameter :
      kernel.parentProbability =
        (oneCount : ℝ) / (parentCount : ℝ)) :
    empiricalConditionalEntropy parentCount oneCount kernel ≤
      entropyConstant + entropySlope *
          empiricalAverageDisagreement parentCount oneCount kernel +
        (binaryEntropy
            (empiricalChildMarginal parentCount oneCount kernel) -
          binaryEntropy kernel.parentProbability) / 2 +
        empiricalEntropyError parentCount := by
  have hparents_two : 2 ≤ parentCount := by omega
  have hconditional := empiricalConditionalEntropy_error
    parentCount oneCount hparents_two hones kernel hparameter
  have hdisagreement := empiricalAverageDisagreement_error
    parentCount oneCount hparents_two hones kernel hparameter
  have hmarginal := empiricalChildMarginal_entropy_error
    parentCount oneCount hparents hones kernel hparameter
  have hindependent := BinaryPairKernel.conditionalEntropy_bound kernel
  have hconditional_upper :
      empiricalConditionalEntropy parentCount oneCount kernel ≤
        kernel.conditionalEntropy + 1 / (parentCount : ℝ) := by
    have h := (abs_le.mp hconditional).2
    linarith
  have hdisagreement_upper :
      kernel.averageDisagreement ≤
        empiricalAverageDisagreement parentCount oneCount kernel +
          1 / (parentCount : ℝ) := by
    have h := (abs_le.mp hdisagreement).1
    linarith
  have hdisagreement_scaled := mul_le_mul_of_nonneg_left
    hdisagreement_upper entropySlope_pos.le
  have hmarginal_upper :
      binaryEntropy kernel.childMarginal ≤
        binaryEntropy
            (empiricalChildMarginal parentCount oneCount kernel) +
          binaryEntropy (1 / (parentCount : ℝ)) := by
    have h := (abs_le.mp hmarginal).1
    linarith
  have herror :
      1 / (parentCount : ℝ) +
          entropySlope * (1 / (parentCount : ℝ)) +
          binaryEntropy (1 / (parentCount : ℝ)) / 2 =
        empiricalEntropyError parentCount := by
    unfold empiricalEntropyError
    ring
  calc
    empiricalConditionalEntropy parentCount oneCount kernel ≤
        kernel.conditionalEntropy + 1 / (parentCount : ℝ) :=
      hconditional_upper
    _ ≤ entropyConstant + entropySlope *
          empiricalAverageDisagreement parentCount oneCount kernel +
        (binaryEntropy
            (empiricalChildMarginal parentCount oneCount kernel) -
          binaryEntropy kernel.parentProbability) / 2 +
        (1 / (parentCount : ℝ) +
          entropySlope * (1 / (parentCount : ℝ)) +
          binaryEntropy (1 / (parentCount : ℝ)) / 2) := by
      nlinarith
    _ = entropyConstant + entropySlope *
          empiricalAverageDisagreement parentCount oneCount kernel +
        (binaryEntropy
            (empiricalChildMarginal parentCount oneCount kernel) -
          binaryEntropy kernel.parentProbability) / 2 +
        empiricalEntropyError parentCount := by
      rw [herror]

theorem empiricalEntropyError_tendsto_zero :
    Filter.Tendsto empiricalEntropyError Filter.atTop (nhds 0) := by
  have hinv :
      Filter.Tendsto (fun L : ℕ => 1 / (L : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hfirst :
      Filter.Tendsto
        (fun L : ℕ => (1 + entropySlope) / (L : ℝ))
        Filter.atTop (nhds 0) := by
    have hconst :
        Filter.Tendsto (fun _ : ℕ => 1 + entropySlope)
          Filter.atTop (nhds (1 + entropySlope)) :=
      tendsto_const_nhds
    simpa [div_eq_mul_inv] using hconst.mul hinv
  have hentropy :
      Filter.Tendsto
        (fun L : ℕ => binaryEntropy (1 / (L : ℝ)))
        Filter.atTop (nhds 0) := by
    have hcontinuous := binaryEntropy_continuous.continuousAt.tendsto.comp hinv
    rw [binaryEntropy_zero] at hcontinuous
    refine hcontinuous.congr' ?_
    filter_upwards [] with L
    rfl
  change Filter.Tendsto
    (fun L : ℕ => (1 + entropySlope) / (L : ℝ) +
      binaryEntropy (1 / (L : ℝ)) / 2)
    Filter.atTop (nhds 0)
  simpa using hfirst.add (hentropy.div_const 2)

theorem empiricalConditionalEntropy_at_radius
    (parentCount oneCount : ℕ)
    (hparents : 4 ≤ parentCount) (hones : oneCount ≤ parentCount)
    (kernel : BinaryPairKernel)
    (hparameter : kernel.parentProbability = (oneCount : ℝ) / parentCount)
    (hradius : empiricalAverageDisagreement parentCount oneCount kernel ≤ Erdos566.tau) :
    empiricalConditionalEntropy parentCount oneCount kernel ≤
      Erdos566.entropyThreshold +
        (binaryEntropy (empiricalChildMarginal parentCount oneCount kernel) -
          binaryEntropy kernel.parentProbability) / 2 + empiricalEntropyError parentCount := by
  have hbound := empiricalConditionalEntropy_bound parentCount oneCount
    hparents hones kernel hparameter
  have hscaled := mul_le_mul_of_nonneg_left hradius entropySlope_pos.le
  have hconstant := entropyConstant_add_radius
  linarith

theorem eventually_empiricalEntropyError_lt_slack :
    ∀ᶠ L : ℕ in atTop, empiricalEntropyError L < Erdos566.entropySlack := by
  have hneighborhood : ∀ᶠ x : ℝ in nhds 0, x < Erdos566.entropySlack :=
    eventually_lt_nhds (show (0 : ℝ) < Erdos566.entropySlack by
      norm_num [Erdos566.entropySlack])
  exact empiricalEntropyError_tendsto_zero.eventually hneighborhood

theorem binEntropy_upper {x : ℝ} (_hx : 0 < x) (hxone : x < 1) :
    Real.binEntropy x ≤ -x * Real.log x + x := by
  have hc : 0 < 1 - x := sub_pos.mpr hxone
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hc)
  rw [Real.log_inv] at hlog
  have hscaled := mul_le_mul_of_nonneg_left hlog hc.le
  have hid : (1 - x) * ((1 - x)⁻¹ - 1) = x := by
    field_simp
    ring
  rw [hid] at hscaled
  rw [binEntropy_eq]
  nlinarith only [hscaled]

theorem entropySlope_lt_one : entropySlope < 1 := by
  have hpositive : 0 < Real.log (9 / 8 : ℝ) := Real.log_pos (by norm_num)
  have hidentity : Real.log (9 / 8 : ℝ) = Real.log 2 + Real.log (9 / 16) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (by norm_num : (9 / 16 : ℝ) ≠ 0)]
    congr 1
    norm_num
  rw [hidentity] at hpositive
  unfold entropySlope
  apply (div_lt_one log_two_pos).mpr
  linarith

theorem base_entropy_small :
    binaryEntropy (1 / (Erdos566.baseSize : ℝ)) < 26 / (Erdos566.baseSize : ℝ) := by
  have hbound := binEntropy_upper
    (x := 1 / (Erdos566.baseSize : ℝ))
    (by norm_num [Erdos566.baseSize]) (by norm_num [Erdos566.baseSize])
  have hlog := Real.log_lt_log (show (0 : ℝ) < Erdos566.baseSize by
    norm_num [Erdos566.baseSize])
    (show (Erdos566.baseSize : ℝ) < (2 : ℝ) ^ 24 by norm_num [Erdos566.baseSize])
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have htwo := Erdos566.log_two_bounds.1
  have hlogrecip : Real.log (1 / (Erdos566.baseSize : ℝ)) =
      -Real.log (Erdos566.baseSize : ℝ) := by simp
  rw [hlogrecip] at hbound
  unfold binaryEntropy
  apply (div_lt_iff₀ log_two_pos).mpr
  norm_num [Erdos566.baseSize] at hbound hlog ⊢
  linarith

theorem base_empiricalEntropyError_lt_slack :
    empiricalEntropyError Erdos566.baseSize < Erdos566.entropySlack := by
  have hslope := entropySlope_lt_one
  have hentropy := base_entropy_small
  unfold empiricalEntropyError
  norm_num [Erdos566.baseSize, Erdos566.entropySlack] at hentropy ⊢
  linarith

theorem empiricalEntropyError_lt_slack (L : ℕ) (hL : Erdos566.baseSize ≤ L) :
    empiricalEntropyError L < Erdos566.entropySlack := by
  have hreal : (Erdos566.baseSize : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hbasepos : (0 : ℝ) < Erdos566.baseSize := by norm_num [Erdos566.baseSize]
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le hbasepos hreal
  have hreciprocal : 1 / (L : ℝ) ≤ 1 / (Erdos566.baseSize : ℝ) :=
    one_div_le_one_div_of_le hbasepos hreal
  have hentropy := binaryEntropy_mono_on_half
    (1 / (L : ℝ)) (1 / (Erdos566.baseSize : ℝ))
    (by positivity) hreciprocal (by norm_num [Erdos566.baseSize])
  have hscaled := mul_le_mul_of_nonneg_left hreciprocal
    (show 0 ≤ 1 + entropySlope by linarith [entropySlope_pos])
  have hbase := base_empiricalEntropyError_lt_slack
  unfold empiricalEntropyError at hbase ⊢
  have hid (x : ℝ) : (1 + entropySlope) / x = (1 + entropySlope) * (1 / x) := by ring
  rw [hid] at hbase ⊢
  linarith

end Erdos566.Retuned

namespace Erdos566.Krawtchouk

noncomputable section

/-- The monic three-term recurrence. Its index `j` gives the coefficient
between degrees `j + 1` and `j + 2`. -/
def recurrence (coefficient : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | j + 2 => x * recurrence coefficient x (j + 1) -
      coefficient j * recurrence coefficient x j

theorem recurrence_positive_above_cap (coefficient : ℕ → ℝ)
    (x c : ℝ) (k : ℕ) (hc : 0 < c) (hx : 2 * c ≤ x)
    (hcoefficient : ∀ j, j + 2 ≤ k → coefficient j ≤ c ^ 2) :
    ∀ m ≤ k, 0 < recurrence coefficient x m := by
  have growth : ∀ m, m + 1 ≤ k →
      0 < recurrence coefficient x m ∧
        c * recurrence coefficient x m ≤ recurrence coefficient x (m + 1) := by
    intro m
    induction m with
    | zero =>
        intro hm
        simp only [recurrence]
        constructor
        · norm_num
        · linarith
    | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hcurrent : 0 < recurrence coefficient x (m + 1) := by
          exact lt_of_lt_of_le (mul_pos hc hprev.1) hprev.2
        refine ⟨hcurrent, ?_⟩
        change c * recurrence coefficient x (m + 1) ≤
          x * recurrence coefficient x (m + 1) -
            coefficient m * recurrence coefficient x m
        have hfirst := mul_nonneg (sub_nonneg.mpr hx) hcurrent.le
        have hsecond := mul_nonneg hc.le (sub_nonneg.mpr hprev.2)
        have hthird := mul_nonneg
          (sub_nonneg.mpr (hcoefficient m (by omega))) hprev.1.le
        nlinarith only [hfirst, hsecond, hthird]
  intro m hm
  cases m with
  | zero => norm_num [recurrence]
  | succ m =>
      have h := growth m hm
      exact lt_of_lt_of_le (mul_pos hc h.1) h.2

/-- This normalization gives `k!` times the usual degree-`k` Krawtchouk
polynomial at `v`, with the variable `x = n - 2*v`. -/
def monic (n : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  recurrence (fun j => ((j : ℝ) + 1) * ((n : ℝ) - j)) x k

theorem coefficient_le_cap (n k j : ℕ)
    (hk : 2 * k ≤ n + 1) (hj : j + 1 ≤ k) :
    ((j : ℝ) + 1) * ((n : ℝ) - j) ≤
      (k : ℝ) * ((n : ℝ) - k + 1) := by
  have hkR : 2 * (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
  have hjR : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
  have hfirst : 0 ≤ (k : ℝ) - j - 1 := by linarith
  have hsecond : 0 ≤ (n : ℝ) - k - j := by linarith
  nlinarith only [mul_nonneg hfirst hsecond]

theorem monic_positive (n k : ℕ) (x : ℝ)
    (hkpos : 0 < k) (hk : 2 * k ≤ n + 1)
    (hx : 2 * Real.sqrt ((k : ℝ) * ((n : ℝ) - k + 1)) ≤ x) :
    0 < monic n x k := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hkpos
  have hnR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k ≤ n by omega)
  have hcap : 0 < (k : ℝ) * ((n : ℝ) - k + 1) := by positivity
  apply recurrence_positive_above_cap
    (fun j => ((j : ℝ) + 1) * ((n : ℝ) - j)) x
    (Real.sqrt ((k : ℝ) * ((n : ℝ) - k + 1))) k
    (Real.sqrt_pos.mpr hcap) hx ?_ k le_rfl
  intro j hj
  rw [Real.sq_sqrt hcap.le]
  exact coefficient_le_cap n k j hk (by omega)

theorem recurrence_neg (coefficient : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    recurrence coefficient (-x) k = (-1 : ℝ) ^ k * recurrence coefficient x k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [recurrence]
  | one => norm_num [recurrence]
  | more k ih0 ih1 =>
      simp only [recurrence, ih0, ih1]
      rw [show k + 2 = (k + 1) + 1 by omega]
      simp only [pow_succ]
      ring

theorem monic_neg (n k : ℕ) (x : ℝ) :
    monic n (-x) k = (-1 : ℝ) ^ k * monic n x k :=
  recurrence_neg _ x k

theorem negative_implies_inside (n k : ℕ) (x : ℝ)
    (hkpos : 0 < k) (hk : 2 * k ≤ n + 1) (heven : Even k)
    (hnegative : monic n x k < 0) :
    |x| < 2 * Real.sqrt ((k : ℝ) * ((n : ℝ) - k + 1)) := by
  apply lt_of_not_ge
  intro houtside
  rcases le_abs.mp houtside with hright | hleft
  · exact (not_lt_of_ge (monic_positive n k x hkpos hk hright).le) hnegative
  · have hpositive := monic_positive n k (-x) hkpos hk (by linarith)
    rw [monic_neg, heven.neg_one_pow, one_mul] at hpositive
    linarith

end

end Erdos566.Krawtchouk
