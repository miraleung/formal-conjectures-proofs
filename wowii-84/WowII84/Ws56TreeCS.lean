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

public import WowII84.Defs
public import WowII84.Ws56Blowup

/-!
# Elementary Tree Camby–Schaudt Theorem and Radius–Induced-Tree Extremal Dichotomy

This file establishes three core results for WOWII Conjecture 84:
1. `tree_camby_schaudt`: if `D` is a minimum connected dominating set of a connected graph `G` with
   `2 ≤ D.card` and `G[D]` is not a tree, then `tree(G[D]) + 2 ≤ tree(G)`.
2. `two_mul_radius_sub_one_le_largestInducedTreeSize`: for every finite connected graph `G`,
   `2 * rad(G) - 1 ≤ tree(G)`.
3. `extremal_dichotomy`: if `G` is finite connected with `rad(G) = s ≥ 2` and
   `tree(G) = 2 * s - 1`, then every minimum connected dominating set `D` either induces a path
   `P_{2s - 2}` or satisfies `3 ≤ s`, `rad(G[D]) = s - 1`, and `tree(G[D]) = 2 * (s - 1) - 1`.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture84

open SimpleGraph

/-! ### 1. Induced tree cardinality, sub-induced trees, and tree metric helpers -/

section TreeHelpers

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Every nonempty finite graph attains its `largestInducedTreeSize` on some induced subtree. -/
lemma exists_largestInducedTreeSize (G : SimpleGraph α) [Nonempty α] :
    ∃ T : Finset α, T.card = largestInducedTreeSize G ∧ (G.induce (T : Set α)).IsTree := by
  classical
  let S : Set ℕ := { n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree }
  have hne : S.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty α›
    exact ⟨1, {x}, by simp, isTree_induce_singleton G x⟩
  have hbdd : BddAbove S := by
    refine ⟨Fintype.card α, ?_⟩
    rintro n ⟨s, rfl, -⟩
    exact Finset.card_le_univ s
  exact Nat.sSup_mem hne hbdd

omit [DecidableEq α] in
/-- The largest induced tree size of a graph is at most the number of vertices. -/
lemma largestInducedTreeSize_le_card (G : SimpleGraph α) [Nonempty α] :
    largestInducedTreeSize G ≤ Fintype.card α := by
  obtain ⟨T, hTcard, -⟩ := exists_largestInducedTreeSize G
  rw [← hTcard]
  exact Finset.card_le_univ T

omit [Fintype α] [DecidableEq α] in
/-- Inducing on a subset `T' ⊆ S` inside `G.induce S` is isomorphic to inducing directly on
the image of `T'` in `G`. -/
lemma isTree_induce_subtype_iff {G : SimpleGraph α} {S : Finset α}
    (T' : Finset ↥(S : Set α)) :
    ((G.induce (S : Set α)).induce (T' : Set ↥(S : Set α))).IsTree ↔
      (G.induce ((T'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset α) : Set α)).IsTree := by
  let T : Finset α := T'.map ⟨Subtype.val, Subtype.val_injective⟩
  let e : ↥(T' : Set ↥(S : Set α)) ≃ ↥(T : Set α) :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y =>
        let hy := Finset.mem_map.mp y.2
        ⟨hy.choose, hy.choose_spec.1⟩
      left_inv := fun x => by
        dsimp only
        apply Subtype.ext
        apply Subtype.ext
        exact (Finset.mem_map.mp
          (show x.1.1 ∈ T from Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)).choose_spec.2
      right_inv := fun y => by
        apply Subtype.ext
        exact (Finset.mem_map.mp y.2).choose_spec.2 }
  let iso : (G.induce (S : Set α)).induce (T' : Set ↥(S : Set α)) ≃g G.induce (T : Set α) :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  exact iso.isTree_iff

omit [Fintype α] [DecidableEq α] in
/-- Any induced tree `T ⊆ S` has size at most `largestInducedTreeSize (G.induce S)`. -/
lemma card_le_largestInducedTreeSize_induce {G : SimpleGraph α} {S T : Finset α}
    (hTS : T ⊆ S) (hT : (G.induce (T : Set α)).IsTree) :
    T.card ≤ largestInducedTreeSize (G.induce (S : Set α)) := by
  let fEmb : ↥T ↪ ↥(S : Set α) :=
    ⟨fun x => ⟨x.1, hTS x.2⟩,
      fun a b h => Subtype.ext (congrArg (fun z : ↥(S : Set α) => z.1) h)⟩
  let T' : Finset ↥(S : Set α) := T.attach.map fEmb
  have hmap : T'.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
    ext x
    simp only [T', fEmb, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk,
      true_and, Subtype.exists]
    constructor
    · rintro ⟨a, _, ⟨b, hbT, hba⟩, rfl⟩
      have hEq : b = a := congrArg (fun z : ↥(S : Set α) => z.1) hba
      exact hEq ▸ hbT
    · intro hxT
      exact ⟨x, hTS hxT, ⟨x, hxT, rfl⟩, rfl⟩
  have hT'tree : ((G.induce (S : Set α)).induce (T' : Set ↥(S : Set α))).IsTree := by
    rw [isTree_induce_subtype_iff, hmap]
    exact hT
  have hcard : T'.card = T.card := by
    simp [T']
  simpa [hcard] using card_le_largestInducedTreeSize hT'tree

omit [Fintype α] [DecidableEq α] in
/-- For any nonempty `S : Finset α`, there exists `T ⊆ S` with
`T.card = largestInducedTreeSize (G.induce S)` and `(G.induce T).IsTree`. -/
lemma exists_largestInducedTreeSize_induce {G : SimpleGraph α} {S : Finset α}
    (hSne : S.Nonempty) :
    ∃ T : Finset α, T ⊆ S ∧ T.card = largestInducedTreeSize (G.induce (S : Set α)) ∧
      (G.induce (T : Set α)).IsTree := by
  have : Nonempty ↥(S : Set α) := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
  obtain ⟨T', hT'card, hT'tree⟩ := exists_largestInducedTreeSize (G.induce (S : Set α))
  let T : Finset α := T'.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  · rw [Finset.card_map, hT'card]
  · exact (isTree_induce_subtype_iff T').mp hT'tree

/-- Every connected graph on at least `2` vertices has `2 ≤ largestInducedTreeSize G`. -/
lemma two_le_largestInducedTreeSize_of_connected {G : SimpleGraph α} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card α) : 2 ≤ largestInducedTreeSize G := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ huw _ =>
      have h1 : G.dist u w = 1 := dist_eq_one_of_adj huw
      have hle := dist_add_one_le_largestInducedTreeSize hG u w
      omega

omit [Fintype α] [DecidableEq α] in
/-- If `S` is nonempty and `G.induce S` is not a tree, then
`largestInducedTreeSize (G.induce S) < S.card`. -/
lemma largestInducedTreeSize_induce_lt_card {G : SimpleGraph α} {S : Finset α}
    (hSne : S.Nonempty) (hnot : ¬ (G.induce (S : Set α)).IsTree) :
    largestInducedTreeSize (G.induce (S : Set α)) < S.card := by
  obtain ⟨T, hTS, hTcard, hTtree⟩ := exists_largestInducedTreeSize_induce hSne
  have hle : T.card ≤ S.card := Finset.card_le_card hTS
  have hne : T.card ≠ S.card := by
    intro heq
    have hTS_eq : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
    exact hnot (hTS_eq ▸ hTtree)
  omega

omit [Fintype α] [DecidableEq α] in
/-- Deleting a degree-`1` vertex from an induced tree leaves an induced tree. -/
lemma isTree_induce_erase_of_degree_eq_one {G : SimpleGraph α} [DecidableEq α] [DecidableRel G.Adj]
    {T : Finset α} (hT : (G.induce (T : Set α)).IsTree)
    {v : α} (hv : v ∈ T) (hdeg : (G.induce (T : Set α)).degree ⟨v, hv⟩ = 1) :
    (G.induce ((T.erase v : Finset α) : Set α)).IsTree := by
  refine ⟨(connected_induce_erase_iff hv).mpr
    (hT.connected.induce_compl_singleton_of_degree_eq_one hdeg), ?_⟩
  intro x c hc
  let f : G.induce ((T.erase v : Finset α) : Set α) ↪g G.induce (T : Set α) :=
    { toFun := fun z => ⟨z.1, (Finset.mem_erase.mp z.2).2⟩
      inj' := fun a b h => Subtype.ext (congrArg (fun z : ↥(T : Set α) => z.1) h)
      map_rel_iff' := Iff.rfl }
  exact hT.isAcyclic (c.map f.toHom) ((Walk.isCycle_map_iff_of_injective f.injective).2 hc)

omit [Fintype α] [DecidableEq α] in
/-- In a tree `H`, every path `p : H.Walk u v` has length equal to `H.dist u v`. -/
lemma tree_dist_eq_path_length {H : SimpleGraph α} (hH : H.IsTree) {u v : α}
    {p : H.Walk u v} (hp : p.IsPath) : p.length = H.dist u v := by
  obtain ⟨q, hq, hqlen⟩ := hH.connected.exists_path_of_dist u v
  have hpq : p = q := Subtype.mk.inj ((hH.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩)
  rw [hpq, hqlen]

omit [Fintype α] [DecidableEq α] in
/-- In a tree `H`, if `x` lies on the unique path from `u` to `v`, then
`H.dist u x + H.dist x v = H.dist u v`. -/
lemma tree_dist_add_dist_eq_of_mem_support {H : SimpleGraph α} (hH : H.IsTree)
    {u v x : α} {p : H.Walk u v} (hp : p.IsPath) (hx : x ∈ p.support) :
    H.dist u x + H.dist x v = H.dist u v := by
  classical
  have h1 : (p.takeUntil x hx).length = H.dist u x :=
    tree_dist_eq_path_length hH (hp.takeUntil hx)
  have h2 : (p.dropUntil x hx).length = H.dist x v :=
    tree_dist_eq_path_length hH (hp.dropUntil hx)
  have h3 : p.length = H.dist u v := tree_dist_eq_path_length hH hp
  have hspec := congrArg Walk.length (p.take_spec hx)
  rw [Walk.length_append] at hspec
  omega

omit [Fintype α] [DecidableEq α] in
/-- Appending two paths whose supports intersect only at their shared endpoint yields a path. -/
lemma isPath_append_of_support_inter {H : SimpleGraph α} {u v w : α}
    {p : H.Walk u v} {q : H.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ z ∈ p.support, z ∈ q.support → z = v) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hxp y hxq hxy
  subst hxy
  have hxq_mem : x ∈ q.support := List.mem_of_mem_tail hxq
  have hxv : x = v := hinter x hxp hxq_mem
  subst hxv
  have hv_head : q.support = x :: q.support.tail := by
    cases q <;> simp
  have hnodup := hq.support_nodup
  rw [hv_head, List.nodup_cons] at hnodup
  exact hnodup.1 hxq

omit [Fintype α] [DecidableEq α] in
/-- Deleting an edge `r - u` from a tree `H` partitions the vertices by strict proximity to
`r` vs `u`: the unique edge crossing the cut is `r - u`, and any path across the cut passes
through `r` and `u`. -/
lemma tree_edge_cut_properties {H : SimpleGraph α} (hH : H.IsTree) {r u : α}
    (hru : H.Adj r u) :
    (∀ z : α, H.dist z u = H.dist z r + 1 ∨ H.dist z r = H.dist z u + 1) ∧
    (∀ a b : α, H.dist a r < H.dist a u → H.dist b u < H.dist b r → H.Adj a b →
      a = r ∧ b = u) ∧
    (∀ a b : α, H.dist a r < H.dist a u → H.dist b u < H.dist b r →
      H.dist b a = H.dist b r + H.dist r a) := by
  have htrich : ∀ z : α, H.dist z u = H.dist z r + 1 ∨ H.dist z r = H.dist z u + 1 := fun z =>
    (hH.dist_eq_dist_add_one_of_adj z hru).symm
  have hcut : ∀ a b : α, H.dist a r < H.dist a u → H.dist b u < H.dist b r → H.Adj a b →
      a = r ∧ b = u := by
    intro a b ha hb hab
    have hau : H.dist u a = H.dist r a + 1 := by
      rcases htrich a with h | h
      · rw [H.dist_comm (u := u) (v := a), H.dist_comm (u := r) (v := a)]; exact h
      · omega
    have hbr : H.dist r b = H.dist u b + 1 := by
      rcases htrich b with h | h
      · omega
      · rw [H.dist_comm (u := r) (v := b), H.dist_comm (u := u) (v := b)]; exact h
    have hrab := hH.dist_eq_dist_add_one_of_adj r hab
    have huab := hH.dist_eq_dist_add_one_of_adj u hab
    have hrb_eq : H.dist r b = H.dist r a + 1 := by omega
    have hua_eq : H.dist u a = H.dist u b + 1 := by omega
    obtain ⟨q, hq, hqlen⟩ := hH.connected.exists_path_of_dist u b
    have hr_not_q : r ∉ q.support := by
      intro hrq
      have hsum := tree_dist_add_dist_eq_of_mem_support hH hq hrq
      have hdur : H.dist u r = 1 := dist_eq_one_of_adj hru.symm
      omega
    let pb : H.Walk r b := Walk.cons hru q
    have hpb : pb.IsPath := (Walk.cons_isPath_iff hru q).mpr ⟨hq, hr_not_q⟩
    have ha_in_pb : a ∈ pb.support := by
      by_contra ha_not
      have hpa := hpb.concat ha_not hab.symm
      have hlen := tree_dist_eq_path_length hH hpa
      simp only [pb, Walk.length_concat, Walk.length_cons] at hlen
      omega
    have ha_eq_r : a = r := by
      simp only [pb, Walk.support_cons, List.mem_cons] at ha_in_pb
      rcases ha_in_pb with rfl | haq
      · rfl
      · have hsum := tree_dist_add_dist_eq_of_mem_support hH hq haq
        omega
    have hdrb : H.dist r b = 1 := dist_eq_one_of_adj (ha_eq_r ▸ hab)
    have hdub : H.dist u b = 0 := by omega
    have hbu : b = u := ((hH.connected u b).dist_eq_zero_iff.mp hdub).symm
    exact ⟨ha_eq_r, hbu⟩
  have hdist_cross : ∀ a b : α, H.dist a r < H.dist a u → H.dist b u < H.dist b r →
      H.dist b a = H.dist b r + H.dist r a := by
    intro a b ha hb
    obtain ⟨pa, hpa, hpalen⟩ := hH.connected.exists_path_of_dist r a
    obtain ⟨pb, hpb, hpblen⟩ := hH.connected.exists_path_of_dist b u
    have hu_not_pa : u ∉ pa.support := by
      intro hupa
      have hsum := tree_dist_add_dist_eq_of_mem_support hH hpa hupa
      have hdru : H.dist r u = 1 := dist_eq_one_of_adj hru
      rw [H.dist_comm (u := a) (v := r), H.dist_comm (u := a) (v := u)] at ha
      omega
    have hr_not_pb : r ∉ pb.support := by
      intro hrpb
      have hsum := tree_dist_add_dist_eq_of_mem_support hH hpb hrpb
      have hdru : H.dist r u = 1 := dist_eq_one_of_adj hru
      omega
    -- Every vertex on `pa` stays on the `r`-side (since `u ∉ pa.support`).
    have hpa_side : ∀ z ∈ pa.support, H.dist z r < H.dist z u := by
      suffices hwalk : ∀ {x y : α} (w : H.Walk x y), H.dist x r < H.dist x u →
          u ∉ w.support → ∀ z ∈ w.support, H.dist z r < H.dist z u by
        exact hwalk pa (by rw [H.dist_self, dist_eq_one_of_adj hru]; omega) hu_not_pa
      intro x y w
      induction w with
      | nil =>
          intro hx _ z hz
          simp only [Walk.support_nil, List.mem_singleton] at hz
          exact hz ▸ hx
      | @cons x y' z' hxy' w' ih =>
          intro hx huw z hz
          have hy'_ne_u : y' ≠ u := fun h =>
            huw (Walk.support_cons hxy' w' ▸ List.mem_cons_of_mem x (h ▸ w'.start_mem_support))
          have hy'_side : H.dist y' r < H.dist y' u := by
            rcases htrich y' with h | h
            · omega
            · exfalso
              exact hy'_ne_u (hcut x y' hx (by omega) hxy').2
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hzw'
          · exact hx
          · exact ih hy'_side (fun h => huw (Walk.support_cons hxy' w' ▸ List.mem_cons_of_mem x h)) z hzw'
    -- Every vertex on `pb` stays on the `u`-side (since `r ∉ pb.support`).
    have hpb_side : ∀ z ∈ pb.support, H.dist z u < H.dist z r := by
      suffices hwalk : ∀ {x y : α} (w : H.Walk x y), H.dist x u < H.dist x r →
          r ∉ w.support → ∀ z ∈ w.support, H.dist z u < H.dist z r by
        exact hwalk pb hb hr_not_pb
      intro x y w
      induction w with
      | nil =>
          intro hx _ z hz
          simp only [Walk.support_nil, List.mem_singleton] at hz
          exact hz ▸ hx
      | @cons x y' z' hxy' w' ih =>
          intro hx hrw z hz
          have hy'_ne_r : y' ≠ r := fun h =>
            hrw (Walk.support_cons hxy' w' ▸ List.mem_cons_of_mem x (h ▸ w'.start_mem_support))
          have hy'_side : H.dist y' u < H.dist y' r := by
            rcases htrich y' with h | h
            · exfalso
              exact hy'_ne_r (hcut y' x (by omega) hx hxy'.symm).1
            · omega
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hzw'
          · exact hx
          · exact ih hy'_side (fun h => hrw (Walk.support_cons hxy' w' ▸ List.mem_cons_of_mem x h)) z hzw'
    let p_full : H.Walk b a := pb.append (Walk.cons hru.symm pa)
    have hcons_path : (Walk.cons hru.symm pa).IsPath :=
      (Walk.cons_isPath_iff hru.symm pa).mpr ⟨hpa, hu_not_pa⟩
    have hfull_path : p_full.IsPath := by
      apply isPath_append_of_support_inter hpb hcons_path
      intro z hzpb hzcons
      simp only [Walk.support_cons, List.mem_cons] at hzcons
      rcases hzcons with rfl | hzpa
      · rfl
      · have h1 := hpa_side z hzpa
        have h2 := hpb_side z hzpb
        omega
    have hlen_full : p_full.length = H.dist b a := tree_dist_eq_path_length hH hfull_path
    have hbr_eq : H.dist b r = H.dist b u + 1 := by
      rcases htrich b with h | h
      · omega
      · exact h
    simp only [p_full, Walk.length_append, Walk.length_cons] at hlen_full
    omega
  exact ⟨htrich, hcut, hdist_cross⟩

end TreeHelpers

/-! ### 2. Elementary Tree Camby–Schaudt Theorem -/

section TreeCambySchaudt

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- If `T ⊆ X` is a maximum-size induced tree inside a connected induced subgraph `G.induce X`
with `2 ≤ T.card`, then every leaf `v` of `G.induce T` is a non-cut-vertex of `G.induce X`. -/
lemma leaf_of_max_induced_tree_not_cut {G : SimpleGraph α} [DecidableRel G.Adj]
    {X T : Finset α}
    (hXconn : (G.induce (X : Set α)).Connected) (hTX : T ⊆ X)
    (hTtree : (G.induce (T : Set α)).IsTree)
    (hTmax : ∀ T' : Finset α, T' ⊆ X → (G.induce (T' : Set α)).IsTree → T'.card ≤ T.card)
    {v : α} (hvT : v ∈ T) (hvdeg : (G.induce (T : Set α)).degree ⟨v, hvT⟩ = 1) :
    (G.induce ((X.erase v : Finset α) : Set α)).Connected := by
  classical
  by_contra hdisc
  set X' : Finset α := X.erase v
  set T' : Finset α := T.erase v
  set H' : SimpleGraph ↥(X' : Set α) := G.induce (X' : Set α)
  obtain ⟨⟨a, haT⟩, hva, -⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hvdeg
  have hav : a ≠ v := fun h => hva.ne (Subtype.ext h.symm)
  have haT' : a ∈ T' := Finset.mem_erase.mpr ⟨hav, haT⟩
  have hT'sub : T' ⊆ X' := Finset.erase_subset_erase v hTX
  have haX' : a ∈ X' := hT'sub haT'
  have hT'conn : (G.induce (T' : Set α)).Connected :=
    (connected_induce_erase_iff hvT).mpr (hTtree.connected.induce_compl_singleton_of_degree_eq_one hvdeg)
  set C₁ : Finset α := X'.filter (fun w => ∃ hw : w ∈ X', H'.Reachable ⟨a, haX'⟩ ⟨w, hw⟩)
  set C₂ : Finset α := X' \ C₁
  have hT'C₁ : T' ⊆ C₁ := by
    intro w hwT'
    have hwX' : w ∈ X' := hT'sub hwT'
    refine Finset.mem_filter.mpr ⟨hwX', hwX', ?_⟩
    obtain ⟨p⟩ := hT'conn ⟨a, haT'⟩ ⟨w, hwT'⟩
    let f : G.induce (T' : Set α) ↪g H' :=
      { toFun := fun z => ⟨z.1, hT'sub z.2⟩
        inj' := fun x y h => Subtype.ext (congrArg (fun z : ↥(X' : Set α) => z.1) h)
        map_rel_iff' := Iff.rfl }
    exact ⟨p.map f.toHom⟩
  have hC₂_ne : C₂.Nonempty := by
    have : Nonempty ↥(X' : Set α) := ⟨⟨a, haX'⟩⟩
    have hnot_pre : ¬ H'.Preconnected := fun hpre => hdisc ⟨hpre⟩
    unfold SimpleGraph.Preconnected at hnot_pre
    push Not at hnot_pre
    obtain ⟨x, y, hxy⟩ := hnot_pre
    by_cases hax : H'.Reachable ⟨a, haX'⟩ x
    · have hay : ¬ H'.Reachable ⟨a, haX'⟩ y := fun h => hxy (hax.symm.trans h)
      refine ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, ?_⟩⟩
      intro hyC₁
      exact hay (Finset.mem_filter.mp hyC₁).2.choose_spec
    · refine ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, ?_⟩⟩
      intro hxC₁
      exact hax (Finset.mem_filter.mp hxC₁).2.choose_spec
  have hno_edge : ∀ x ∈ C₁, ∀ y ∈ C₂, ¬ G.Adj x y := by
    intro x hxC₁ y hyC₂ hxy
    obtain ⟨hxX', _, hax⟩ := Finset.mem_filter.mp hxC₁
    obtain ⟨hyX', hynotC₁⟩ := Finset.mem_sdiff.mp hyC₂
    apply hynotC₁
    refine Finset.mem_filter.mpr ⟨hyX', hyX', hax.trans ?_⟩
    exact SimpleGraph.Adj.reachable (show H'.Adj ⟨x, hxX'⟩ ⟨y, hyX'⟩ from hxy)
  obtain ⟨x₀, hx₀C₂⟩ := hC₂_ne
  have hx₀X : x₀ ∈ X := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx₀C₂).1).2
  have hvnotC₂ : v ∉ C₂ := fun hvC₂ => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hvC₂).1).1 rfl
  obtain ⟨p⟩ := hXconn ⟨x₀, hx₀X⟩ ⟨v, hTX hvT⟩
  obtain ⟨d, -, hd_in, hd_out⟩ := p.exists_boundary_dart
    ({z : ↥(X : Set α) | z.1 ∈ C₂}) hx₀C₂ hvnotC₂
  have hd1C₂ : d.fst.1 ∈ C₂ := hd_in
  have hd2notC₂ : d.snd.1 ∉ C₂ := hd_out
  have hd2v : d.snd.1 = v := by
    by_contra hne
    have hd2X' : d.snd.1 ∈ X' := Finset.mem_erase.mpr ⟨hne, d.snd.2⟩
    have hd2C₁ : d.snd.1 ∈ C₁ := by
      by_contra hd2notC₁
      exact hd2notC₂ (Finset.mem_sdiff.mpr ⟨hd2X', hd2notC₁⟩)
    exact hno_edge d.snd.1 hd2C₁ d.fst.1 hd1C₂ d.adj.symm
  set u' : α := d.fst.1
  have hu'X : u' ∈ X := d.fst.2
  have hu'notT : u' ∉ T := by
    intro hu'T
    have hu'ne : u' ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hd1C₂).1).1
    have hu'C₁ : u' ∈ C₁ := hT'C₁ (Finset.mem_erase.mpr ⟨hu'ne, hu'T⟩)
    exact (Finset.mem_sdiff.mp hd1C₂).2 hu'C₁
  have hu'v : G.Adj u' v := hd2v ▸ d.adj
  have huniq : ∀ ⦃b : α⦄, b ∈ T → G.Adj u' b → b = v := by
    intro b hbT hu'b
    by_contra hbv
    have hbC₁ : b ∈ C₁ := hT'C₁ (Finset.mem_erase.mpr ⟨hbv, hbT⟩)
    exact hno_edge b hbC₁ u' hd1C₂ hu'b.symm
  have hTins : (G.induce ((insert u' T : Finset α) : Set α)).IsTree :=
    hTtree.induce_insert_of_unique_adj hu'notT hvT hu'v huniq
  have hsub : insert u' T ⊆ X := Finset.insert_subset hu'X hTX
  have hle := hTmax (insert u' T) hsub hTins
  rw [Finset.card_insert_of_notMem hu'notT] at hle
  omega

omit [Fintype α] in
/-- In a tree `G.induce T` partitioned across a single bridge edge `r₀ - u₀` into disjoint `A`
and `B`, a vertex `v₁ ∈ B` maximizing tree distance from `r₀` is a leaf of `G.induce T`, and
equals `u₀` only if `B = {u₀}`. -/
lemma exists_leaf_in_part {G : SimpleGraph α} [DecidableRel G.Adj]
    {T A B : Finset α} (hT : (G.induce (T : Set α)).IsTree)
    (hAB_union : A ∪ B = T) (hAB_disj : Disjoint A B)
    {r₀ u₀ : α} (hr₀ : r₀ ∈ A) (hu₀ : u₀ ∈ B) (hru : G.Adj r₀ u₀)
    (hcut : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = r₀ ∧ b = u₀) :
    ∃ v₁ ∈ B, ∃ hv₁T : v₁ ∈ T,
      (G.induce (T : Set α)).degree ⟨v₁, hv₁T⟩ = 1 ∧ (v₁ = u₀ → B = {u₀}) := by
  classical
  set H : SimpleGraph ↥(T : Set α) := G.induce (T : Set α)
  have hAT : A ⊆ T := by rw [← hAB_union]; exact Finset.subset_union_left
  have hBT : B ⊆ T := by rw [← hAB_union]; exact Finset.subset_union_right
  have hr₀T : r₀ ∈ T := hAT hr₀
  have hu₀T : u₀ ∈ T := hBT hu₀
  let distR : α → ℕ := fun z => if hz : z ∈ T then H.dist ⟨r₀, hr₀T⟩ ⟨z, hz⟩ else 0
  obtain ⟨v₁, hv₁B, hv₁max⟩ := Finset.exists_max_image B distR ⟨u₀, hu₀⟩
  have hv₁T : v₁ ∈ T := hBT hv₁B
  have hv₁_ne_r₀ : v₁ ≠ r₀ := fun h => Finset.disjoint_left.mp hAB_disj hr₀ (h ▸ hv₁B)
  obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist ⟨r₀, hr₀T⟩ ⟨v₁, hv₁T⟩
  have hp_not_nil : ¬ p.Nil := Walk.not_nil_of_ne (fun h => hv₁_ne_r₀ (congrArg Subtype.val h).symm)
  have hdeg : H.degree ⟨v₁, hv₁T⟩ = 1 := by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨p.penultimate, (p.adj_penultimate hp_not_nil).symm, ?_⟩
    intro z hz
    have hzAB : z.1 ∈ A ∪ B := hAB_union.symm ▸ z.2
    rcases Finset.mem_union.mp hzAB with hzA | hzB
    · obtain ⟨hzr, hv₁u⟩ := hcut z.1 hzA v₁ hv₁B hz.symm
      have hz_eq : z = ⟨r₀, hr₀T⟩ := Subtype.ext hzr
      have hlen1 : p.length = 1 := by
        rw [hplen]
        exact dist_eq_one_of_adj (hz_eq ▸ hz.symm)
      cases p with
      | nil => exact (hp_not_nil Walk.Nil.nil).elim
      | @cons _ w _ hrw q =>
          cases q with
          | nil =>
              simp only [Walk.penultimate, Walk.length_cons, Walk.length_nil]
              exact hz_eq
          | cons _ _ => simp at hlen1
    · have hmax_z : H.dist ⟨r₀, hr₀T⟩ z ≤ H.dist ⟨r₀, hr₀T⟩ ⟨v₁, hv₁T⟩ := by
        have hle := hv₁max z.1 hzB
        have hzT : z.1 ∈ T := Finset.mem_coe.mp z.2
        simp only [distR, hzT, hv₁T, dite_true] at hle
        exact hle
      have hdiff := hT.dist_eq_dist_add_one_of_adj ⟨r₀, hr₀T⟩ hz
      have hdist_lt : H.dist ⟨r₀, hr₀T⟩ z + 1 = H.dist ⟨r₀, hr₀T⟩ ⟨v₁, hv₁T⟩ := by omega
      have hz_supp : z ∈ p.support := by
        by_contra hz_not
        have hp' := hp.concat hz_not hz
        have hlen' := tree_dist_eq_path_length hT hp'
        rw [Walk.length_concat, hplen] at hlen'
        omega
      exact hT.isAcyclic.eq_penultimate_of_adj_end hp hz hz_supp
  refine ⟨v₁, hv₁B, hv₁T, hdeg, ?_⟩
  intro hv₁u
  ext b
  simp only [Finset.mem_singleton]
  constructor
  · intro hbB
    by_contra hbu
    have hbT : b ∈ T := hBT hbB
    have hbr : b ≠ r₀ := fun h => Finset.disjoint_left.mp hAB_disj hr₀ (h ▸ hbB)
    have hle := hv₁max b hbB
    have hv₁_eq : distR v₁ = H.dist ⟨r₀, hr₀T⟩ ⟨u₀, hu₀T⟩ := by
      simp only [distR, hv₁u, hu₀T, dite_true]
    have hb_eq : distR b = H.dist ⟨r₀, hr₀T⟩ ⟨b, hbT⟩ := by
      simp only [distR, hbT, dite_true]
    rw [hv₁_eq, hb_eq] at hle
    have h1 : H.dist ⟨r₀, hr₀T⟩ ⟨u₀, hu₀T⟩ = 1 := dist_eq_one_of_adj hru
    have hpos : 1 ≤ H.dist ⟨r₀, hr₀T⟩ ⟨b, hbT⟩ := by
      have hne0 : H.dist ⟨r₀, hr₀T⟩ ⟨b, hbT⟩ ≠ 0 := fun h0 =>
        hbr (congrArg Subtype.val ((hT.connected ⟨r₀, hr₀T⟩ ⟨b, hbT⟩).dist_eq_zero_iff.mp h0)).symm
      omega
    have hdb1 : H.dist ⟨r₀, hr₀T⟩ ⟨b, hbT⟩ = 1 := by omega
    have hadj_rb : G.Adj r₀ b := H.dist_eq_one_iff_adj.mp hdb1
    exact hbu (hcut r₀ hr₀ b hbB hadj_rb).2
  · rintro rfl
    exact hu₀

/-- **Elementary Tree Camby–Schaudt Theorem**: if `D` is a minimum connected dominating set of
size at least `2` in a finite connected graph `G`, and `G.induce D` is not a tree, then
`largestInducedTreeSize (G.induce D) + 2 ≤ largestInducedTreeSize G`. -/
theorem tree_camby_schaudt {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (hG : G.Connected) {D : Finset α} (hD : IsMinCDS G D)
    (hD2 : 2 ≤ D.card) (hnot : ¬ (G.induce (D : Set α)).IsTree) :
    largestInducedTreeSize (G.induce (D : Set α)) + 2 ≤ largestInducedTreeSize G := by
  classical
  have _ := hG
  set t : ℕ := largestInducedTreeSize (G.induce (D : Set α))
  by_contra hlt
  have hbig : largestInducedTreeSize G ≤ t + 1 := by omega
  have ht2 : 2 ≤ t := by
    have hcardD : 2 ≤ Fintype.card ↥(D : Set α) := by simpa using hD2
    exact two_le_largestInducedTreeSize_of_connected hD.1.2.1 hcardD
  have ht_lt : t < D.card := largestInducedTreeSize_induce_lt_card hD.1.1 hnot
  -- Observation A: every minimum CDS `X` has `tree(G[X]) ≤ t`.
  have hminCDS_tree_le : ∀ X : Finset α, IsMinCDS G X →
      largestInducedTreeSize (G.induce (X : Set α)) ≤ t := by
    intro X hX
    have hXcard : X.card = D.card := le_antisymm (hX.2 D hD.1) (hD.2 X hX.1)
    have hX2 : 2 ≤ X.card := hXcard ▸ hD2
    obtain ⟨T', hT'X, hT'card, hT'tree⟩ := exists_largestInducedTreeSize_induce (G := G) hX.1.1
    have hT'2 : 2 ≤ T'.card := by
      rw [hT'card]
      exact two_le_largestInducedTreeSize_of_connected hX.1.2.1 (by simpa using hX2)
    have : Nontrivial ↥(T' : Set α) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by
        have hcardT' : Fintype.card ↥(T' : Set α) = T'.card := by simp
        omega)
    obtain ⟨⟨v, hvT'⟩, hvdeg⟩ := hT'tree.exists_vert_degree_one_of_nontrivial
    have hT'max : ∀ S : Finset α, S ⊆ X → (G.induce (S : Set α)).IsTree → S.card ≤ T'.card := by
      intro S hSX hStree
      rw [hT'card]
      exact card_le_largestInducedTreeSize_induce hSX hStree
    have hconn_erase : (G.induce ((X.erase v : Finset α) : Set α)).Connected :=
      leaf_of_max_induced_tree_not_cut hX.1.2.1 hT'X hT'tree hT'max hvT' hvdeg
    obtain ⟨y, hyX, hy_adj⟩ := hX.exists_private_neighbor hX2 (hT'X hvT') hconn_erase
    have hyT' : y ∉ T' := fun h => hyX (hT'X h)
    have hT'ins : (G.induce ((insert y T' : Finset α) : Set α)).IsTree :=
      hT'tree.induce_insert_of_unique_adj hyT' hvT' ((hy_adj v (hT'X hvT')).mpr rfl)
        (fun b hb h => (hy_adj b (hT'X hb)).mp h)
    have hle := card_le_largestInducedTreeSize hT'ins
    rw [Finset.card_insert_of_notMem hyT', hT'card] at hle
    omega
  -- Observation B: tree-swap step along two distinct leaves `v₁, v₂` of a `t`-tree `T ⊆ X`.
  have htree_swap : ∀ (X T : Finset α) (v₁ v₂ : α),
      IsMinCDS G X → T ⊆ X → T.card = t → (G.induce (T : Set α)).IsTree →
      (hv₁T : v₁ ∈ T) → (hv₂T : v₂ ∈ T) → v₁ ≠ v₂ →
      (G.induce (T : Set α)).degree ⟨v₁, hv₁T⟩ = 1 →
      (G.induce (T : Set α)).degree ⟨v₂, hv₂T⟩ = 1 →
      ∃ y₂ ∉ X,
        (∀ d ∈ X, G.Adj y₂ d ↔ d = v₂) ∧
        IsMinCDS G (insert y₂ (X.erase v₁)) ∧
        (G.induce ((insert y₂ (T.erase v₁) : Finset α) : Set α)).IsTree ∧
        (insert y₂ (T.erase v₁)).card = t := by
    intro X T v₁ v₂ hX hTX hTcard hTtree hv₁T hv₂T hvne hdeg₁ hdeg₂
    have hXcard : X.card = D.card := le_antisymm (hX.2 D hD.1) (hD.2 X hX.1)
    have hX2 : 2 ≤ X.card := hXcard ▸ hD2
    have hTmax : ∀ S : Finset α, S ⊆ X → (G.induce (S : Set α)).IsTree → S.card ≤ T.card := by
      intro S hSX hStree
      have h1 := card_le_largestInducedTreeSize_induce hSX hStree
      have h2 := hminCDS_tree_le X hX
      omega
    have hconn₁ : (G.induce ((X.erase v₁ : Finset α) : Set α)).Connected :=
      leaf_of_max_induced_tree_not_cut hX.1.2.1 hTX hTtree hTmax hv₁T hdeg₁
    have hconn₂ : (G.induce ((X.erase v₂ : Finset α) : Set α)).Connected :=
      leaf_of_max_induced_tree_not_cut hX.1.2.1 hTX hTtree hTmax hv₂T hdeg₂
    obtain ⟨y₂, hy₂X, hy₂_adj⟩ := hX.exists_private_neighbor hX2 (hTX hv₂T) hconn₂
    have hy₂T : y₂ ∉ T := fun h => hy₂X (hTX h)
    have hy₂_not_X' : y₂ ∉ X.erase v₁ := fun h => hy₂X (Finset.mem_erase.mp h).2
    have hy₂_not_T' : y₂ ∉ T.erase v₁ := fun h => hy₂T (Finset.mem_erase.mp h).2
    have hv₂T' : v₂ ∈ T.erase v₁ := Finset.mem_erase.mpr ⟨hvne.symm, hv₂T⟩
    have hv₂X' : v₂ ∈ X.erase v₁ := Finset.mem_erase.mpr ⟨hvne.symm, hTX hv₂T⟩
    have hT'_tree : (G.induce ((T.erase v₁ : Finset α) : Set α)).IsTree :=
      isTree_induce_erase_of_degree_eq_one hTtree hv₁T hdeg₁
    have hT''_tree : (G.induce ((insert y₂ (T.erase v₁) : Finset α) : Set α)).IsTree :=
      hT'_tree.induce_insert_of_unique_adj hy₂_not_T' hv₂T'
        ((hy₂_adj v₂ (hTX hv₂T)).mpr rfl)
        (fun b hb h => (hy₂_adj b (hTX (Finset.mem_erase.mp hb).2)).mp h)
    have hT''_card : (insert y₂ (T.erase v₁)).card = t := by
      rw [Finset.card_insert_of_notMem hy₂_not_T', Finset.card_erase_of_mem hv₁T, hTcard]
      omega
    have hX'_card : (insert y₂ (X.erase v₁)).card = X.card := by
      rw [Finset.card_insert_of_notMem hy₂_not_X', Finset.card_erase_of_mem (hTX hv₁T)]
      omega
    have hX'_cds : IsCDS G (insert y₂ (X.erase v₁)) := by
      refine ⟨⟨y₂, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
      · have hy₂conn : (G.induce ({y₂} : Set α)).Preconnected := .of_subsingleton
        have hconn := SimpleGraph.connected_induce_union (v := y₂) (w := v₂)
          (s := ({y₂} : Set α)) (t := ((X.erase v₁ : Finset α) : Set α))
          hy₂conn hconn₁.preconnected (by simp) (Finset.mem_coe.mpr hv₂X')
          ((hy₂_adj v₂ (hTX hv₂T)).mpr rfl)
        rw [Finset.coe_insert]
        simpa only [Set.singleton_union] using hconn
      · intro z
        by_cases hz : z ∈ insert y₂ (X.erase v₁)
        · exact Or.inl hz
        · by_cases hzv₁ : z = v₁
          · subst hzv₁
            obtain ⟨⟨a₁, ha₁T⟩, hv₁a₁, -⟩ :=
              SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg₁
            have ha₁_ne : a₁ ≠ z := fun h => hv₁a₁.ne (Subtype.ext h.symm)
            exact Or.inr ⟨a₁, Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨ha₁_ne, hTX ha₁T⟩), hv₁a₁⟩
          · have hzX : z ∉ X := fun h => hz (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzv₁, h⟩))
            by_cases hex : ∃ d ∈ X.erase v₁, G.Adj z d
            · obtain ⟨d, hd, hzd⟩ := hex
              exact Or.inr ⟨d, Finset.mem_insert_of_mem hd, hzd⟩
            · push Not at hex
              have hzv₁_adj : G.Adj z v₁ := by
                rcases hX.1.2.2 z with h | ⟨d, hdX, hzd⟩
                · exact (hzX h).elim
                · by_cases hdv₁ : d = v₁
                  · exact hdv₁ ▸ hzd
                  · exact (hex d (Finset.mem_erase.mpr ⟨hdv₁, hdX⟩) hzd).elim
              have hzy₂_ne : z ≠ y₂ := fun h => hz (h ▸ Finset.mem_insert_self _ _)
              have hzy₂_adj : G.Adj z y₂ := by
                by_contra hnadj
                have h2 := IsTree.induce_insert_two_of_unique_adj hTtree
                  (fun h => hzX (hTX h)) hy₂T hzy₂_ne hnadj
                  hv₁T hzv₁_adj
                  (fun b hb hzb => by
                    by_contra hbv₁
                    exact hex b (Finset.mem_erase.mpr ⟨hbv₁, hTX hb⟩) hzb)
                  hv₂T ((hy₂_adj v₂ (hTX hv₂T)).mpr rfl)
                  (fun b hb hy₂b => (hy₂_adj b (hTX hb)).mp hy₂b)
                have hle := card_le_largestInducedTreeSize h2.1
                rw [h2.2, hTcard] at hle
                omega
              exact Or.inr ⟨y₂, Finset.mem_insert_self _ _, hzy₂_adj⟩
    refine ⟨y₂, hy₂X, hy₂_adj, ⟨hX'_cds, fun D' hD' => hX'_card.symm ▸ hX.2 D' hD'⟩,
      hT''_tree, hT''_card⟩
  -- Observation C: initialize `(w, r₀, u₀, A₀, B₀)` inside `D` and shrink `B` inductively.
  obtain ⟨T₀, hT₀D, hT₀card, hT₀tree⟩ := exists_largestInducedTreeSize_induce (G := G) hD.1.1
  have hT₀card_t : T₀.card = t := hT₀card
  have hT₀ne : T₀.Nonempty := Finset.card_pos.mp (by omega)
  have hDsdiff_ne : (D \ T₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hT₀D]
    omega
  obtain ⟨w₀, hw₀sdiff⟩ := hDsdiff_ne
  obtain ⟨t₀, ht₀T₀⟩ := hT₀ne
  obtain ⟨p₀⟩ := hD.1.2.1 ⟨t₀, hT₀D ht₀T₀⟩ ⟨w₀, (Finset.mem_sdiff.mp hw₀sdiff).1⟩
  obtain ⟨d₀, -, hd₀_in, hd₀_out⟩ := p₀.exists_boundary_dart
    ({z : ↥(D : Set α) | z.1 ∈ T₀}) ht₀T₀ (Finset.mem_sdiff.mp hw₀sdiff).2
  set x₀ : α := d₀.fst.1
  set w : α := d₀.snd.1
  have hx₀T₀ : x₀ ∈ T₀ := hd₀_in
  have hwD : w ∈ D := d₀.snd.2
  have hwnotT₀ : w ∉ T₀ := hd₀_out
  have hwx₀ : G.Adj w x₀ := d₀.adj.symm
  set S₀ : Finset α := T₀.filter (G.Adj w)
  have hx₀S₀ : x₀ ∈ S₀ := Finset.mem_filter.mpr ⟨hx₀T₀, hwx₀⟩
  have hS₀2 : 2 ≤ S₀.card := by
    by_contra hlt1
    have hS₀1 : S₀.card = 1 := by
      have hpos : 0 < S₀.card := Finset.card_pos.mpr ⟨x₀, hx₀S₀⟩
      omega
    have hS₀eq : S₀ = {x₀} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hx₀S₀, fun y hy => ?_⟩
      by_contra hyx
      have h2 : 2 ≤ S₀.card := by
        have hsub : ({x₀, y} : Finset α) ⊆ S₀ := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hx₀S₀
          · exact (Finset.mem_singleton.mp hz') ▸ hy
        calc 2 = ({x₀, y} : Finset α).card := (Finset.card_pair (Ne.symm hyx)).symm
          _ ≤ S₀.card := Finset.card_le_card hsub
      omega
    have hT₀ins : (G.induce ((insert w T₀ : Finset α) : Set α)).IsTree :=
      hT₀tree.induce_insert_of_unique_adj hwnotT₀ hx₀T₀ hwx₀ (fun b hb hwb => by
        have hbS₀ : b ∈ S₀ := Finset.mem_filter.mpr ⟨hb, hwb⟩
        rw [hS₀eq] at hbS₀
        exact Finset.mem_singleton.mp hbS₀)
    have hle := card_le_largestInducedTreeSize_induce (Finset.insert_subset hwD hT₀D) hT₀ins
    rw [Finset.card_insert_of_notMem hwnotT₀, hT₀card] at hle
    omega
  set H₀ : SimpleGraph ↥(T₀ : Set α) := G.induce (T₀ : Set α)
  let distX₀ : α → ℕ := fun z => if hz : z ∈ T₀ then H₀.dist ⟨x₀, hx₀T₀⟩ ⟨z, hz⟩ else 0
  obtain ⟨r₀, hr₀S₀, hr₀max⟩ := Finset.exists_max_image S₀ distX₀ ⟨x₀, hx₀S₀⟩
  have hr₀T₀ : r₀ ∈ T₀ := (Finset.mem_filter.mp hr₀S₀).1
  have hwr₀ : G.Adj w r₀ := (Finset.mem_filter.mp hr₀S₀).2
  have hr₀_ne_x₀ : r₀ ≠ x₀ := by
    obtain ⟨y, hyS₀, hyx₀⟩ : ∃ y ∈ S₀, y ≠ x₀ := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S₀.card)
      by_cases hax : a = x₀
      · exact ⟨b, hb, fun h => hab (hax.trans h.symm)⟩
      · exact ⟨a, ha, hax⟩
    have hyT₀ : y ∈ T₀ := (Finset.mem_filter.mp hyS₀).1
    have hle := hr₀max y hyS₀
    simp only [distX₀, hyT₀, hr₀T₀, dite_true] at hle
    intro hEq
    have h0 : H₀.dist ⟨x₀, hx₀T₀⟩ ⟨r₀, hr₀T₀⟩ = 0 := by
      have : (⟨r₀, hr₀T₀⟩ : ↥(T₀ : Set α)) = ⟨x₀, hx₀T₀⟩ := Subtype.ext hEq
      rw [this, H₀.dist_self]
    have hy0 : H₀.dist ⟨x₀, hx₀T₀⟩ ⟨y, hyT₀⟩ = 0 := by omega
    exact hyx₀ (congrArg Subtype.val ((hT₀tree.connected ⟨x₀, hx₀T₀⟩ ⟨y, hyT₀⟩).dist_eq_zero_iff.mp hy0)).symm
  obtain ⟨prx, hprx, hprx_len⟩ := hT₀tree.connected.exists_path_of_dist ⟨r₀, hr₀T₀⟩ ⟨x₀, hx₀T₀⟩
  have hprx_nnil : ¬ prx.Nil := Walk.not_nil_of_ne (fun h => hr₀_ne_x₀ (congrArg Subtype.val h))
  set u₀ : α := prx.snd.1
  have hu₀T₀ : u₀ ∈ T₀ := prx.snd.2
  have hru₀ : G.Adj r₀ u₀ := prx.adj_snd hprx_nnil
  have hru₀_H : H₀.Adj ⟨r₀, hr₀T₀⟩ ⟨u₀, hu₀T₀⟩ := hru₀
  have hx₀_dist_drop : H₀.dist ⟨x₀, hx₀T₀⟩ ⟨u₀, hu₀T₀⟩ < H₀.dist ⟨x₀, hx₀T₀⟩ ⟨r₀, hr₀T₀⟩ := by
    have htail_len : prx.tail.length = H₀.dist ⟨u₀, hu₀T₀⟩ ⟨x₀, hx₀T₀⟩ :=
      tree_dist_eq_path_length hT₀tree hprx.tail
    have hlen_tail := prx.length_tail_add_one hprx_nnil
    rw [H₀.dist_comm (u := ⟨x₀, hx₀T₀⟩) (v := ⟨u₀, hu₀T₀⟩),
      H₀.dist_comm (u := ⟨x₀, hx₀T₀⟩) (v := ⟨r₀, hr₀T₀⟩)]
    omega
  obtain ⟨htrich₀, hcut₀, hcross₀⟩ := tree_edge_cut_properties hT₀tree hru₀_H
  set A₀ : Finset α := T₀.filter (fun z => ∃ hz : z ∈ T₀,
    H₀.dist ⟨z, hz⟩ ⟨r₀, hr₀T₀⟩ < H₀.dist ⟨z, hz⟩ ⟨u₀, hu₀T₀⟩)
  set B₀ : Finset α := T₀.filter (fun z => ∃ hz : z ∈ T₀,
    H₀.dist ⟨z, hz⟩ ⟨u₀, hu₀T₀⟩ < H₀.dist ⟨z, hz⟩ ⟨r₀, hr₀T₀⟩)
  have hAB₀_union : A₀ ∪ B₀ = T₀ := by
    ext z
    simp only [A₀, B₀, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      rcases htrich₀ ⟨z, hz⟩ with h | h
      · exact Or.inl ⟨hz, hz, by omega⟩
      · exact Or.inr ⟨hz, hz, by omega⟩
  have hAB₀_disj : Disjoint A₀ B₀ := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hzA
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hzB
    omega
  have hr₀A₀ : r₀ ∈ A₀ := by
    refine Finset.mem_filter.mpr ⟨hr₀T₀, hr₀T₀, ?_⟩
    rw [H₀.dist_self, dist_eq_one_of_adj hru₀_H]
    omega
  have hu₀B₀ : u₀ ∈ B₀ := by
    refine Finset.mem_filter.mpr ⟨hu₀T₀, hu₀T₀, ?_⟩
    rw [H₀.dist_self, dist_eq_one_of_adj hru₀_H.symm]
    omega
  have hcut₀' : ∀ a ∈ A₀, ∀ b ∈ B₀, G.Adj a b → a = r₀ ∧ b = u₀ := by
    intro a ha b hb hab
    obtain ⟨haT, _, ha_lt⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbT, _, hb_lt⟩ := Finset.mem_filter.mp hb
    obtain ⟨har, hbu⟩ := hcut₀ ⟨a, haT⟩ ⟨b, hbT⟩ ha_lt hb_lt hab
    exact ⟨congrArg Subtype.val har, congrArg Subtype.val hbu⟩
  have hA₀_filter : A₀.filter (G.Adj w) = {r₀} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hzA, hwz⟩
      obtain ⟨hzT, _, hz_lt⟩ := Finset.mem_filter.mp hzA
      have hcross := hcross₀ ⟨z, hzT⟩ ⟨x₀, hx₀T₀⟩ hz_lt hx₀_dist_drop
      have hmax := hr₀max z (Finset.mem_filter.mpr ⟨hzT, hwz⟩)
      simp only [distX₀, hzT, hr₀T₀, dite_true] at hmax
      have h0 : H₀.dist ⟨r₀, hr₀T₀⟩ ⟨z, hzT⟩ = 0 := by omega
      exact (congrArg Subtype.val
        ((hT₀tree.connected ⟨r₀, hr₀T₀⟩ ⟨z, hzT⟩).dist_eq_zero_iff.mp h0)).symm
    · intro hzr
      rw [hzr]
      exact ⟨hr₀A₀, hwr₀⟩
  -- Strong induction on `B.card` deriving `False`.
  suffices hloop : ∀ k : ℕ, ∀ (X T A B : Finset α),
      B.card = k →
      IsMinCDS G X → w ∈ X → w ∉ T → T ⊆ X → T.card = t →
      (G.induce (T : Set α)).IsTree →
      A ∪ B = T → Disjoint A B →
      r₀ ∈ A → u₀ ∈ B →
      (∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = r₀ ∧ b = u₀) →
      A.filter (G.Adj w) = {r₀} →
      False from
    hloop B₀.card D T₀ A₀ B₀ rfl hD hwD hwnotT₀ hT₀D hT₀card hT₀tree
      hAB₀_union hAB₀_disj hr₀A₀ hu₀B₀ hcut₀' hA₀_filter
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro X T A B hBcard hX hwX hwnotT hTX hTcard hTtree
        hAB_union hAB_disj hr₀A hu₀B hcut hA_filter
      have hr₀T : r₀ ∈ T := hAB_union ▸ Finset.mem_union_left B hr₀A
      obtain ⟨v₁, hv₁B, hv₁T, hdeg₁, hv₁_sole⟩ :=
        exists_leaf_in_part hTtree hAB_union hAB_disj hr₀A hu₀B hru₀ hcut
      obtain ⟨v₂, hv₂A, hv₂T, hdeg₂, -⟩ :=
        exists_leaf_in_part hTtree (by rw [Finset.union_comm, hAB_union]) hAB_disj.symm
          hu₀B hr₀A hru₀.symm (fun b hb a ha hba => (hcut a ha b hb hba.symm).symm)
      have hv₁₂ : v₁ ≠ v₂ := fun h => Finset.disjoint_left.mp hAB_disj hv₂A (h ▸ hv₁B)
      obtain ⟨y₂, hy₂X, hy₂_adj, hX', hT'tree, hT'card⟩ :=
        htree_swap X T v₁ v₂ hX hTX hTcard hTtree hv₁T hv₂T hv₁₂ hdeg₁ hdeg₂
      set X' : Finset α := insert y₂ (X.erase v₁)
      set T' : Finset α := insert y₂ (T.erase v₁)
      set A' : Finset α := insert y₂ A
      set B' : Finset α := B.erase v₁
      have hw_ne_v₁ : w ≠ v₁ := fun h => hwnotT (h ▸ hv₁T)
      have hw_ne_y₂ : w ≠ y₂ := fun h => hy₂X (h ▸ hwX)
      have hwX' : w ∈ X' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hw_ne_v₁, hwX⟩)
      have hwnotT' : w ∉ T' := by
        simp only [T', Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨hw_ne_y₂, fun h => hwnotT h.2⟩
      have hT'X' : T' ⊆ X' :=
        Finset.insert_subset_insert y₂ (Finset.erase_subset_erase v₁ hTX)
      have hnw_y₂ : ¬ G.Adj w y₂ := by
        intro hwy₂
        have hwv₂ : w = v₂ := (hy₂_adj w hwX).mp hwy₂.symm
        exact hwnotT (hwv₂ ▸ hv₂T)
      have hA'_filter : A'.filter (G.Adj w) = {r₀} := by
        ext z
        simp only [A', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hzA, hwz⟩
          · exact (hnw_y₂ hwz).elim
          · have hz := Finset.mem_filter.mpr ⟨hzA, hwz⟩
            rw [hA_filter] at hz
            exact Finset.mem_singleton.mp hz
        · intro hzr
          rw [hzr]
          have hr₀f : r₀ ∈ A.filter (G.Adj w) := by rw [hA_filter]; exact Finset.mem_singleton_self _
          exact ⟨Or.inr hr₀A, (Finset.mem_filter.mp hr₀f).2⟩
      have hv₁_not_A : v₁ ∉ A := fun h => Finset.disjoint_left.mp hAB_disj h hv₁B
      have hAB'_union : A' ∪ B' = T' := by
        ext z
        simp only [A', B', T', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        rw [← hAB_union]
        simp only [Finset.mem_union]
        constructor
        · rintro ((rfl | hzA) | ⟨hzv₁, hzB⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨fun h => hv₁_not_A (h ▸ hzA), Or.inl hzA⟩
          · exact Or.inr ⟨hzv₁, Or.inr hzB⟩
        · rintro (rfl | ⟨hzv₁, hzA | hzB⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr hzA)
          · exact Or.inr ⟨hzv₁, hzB⟩
      by_cases hv₁u₀ : v₁ = u₀
      · have hB_eq : B = {u₀} := hv₁_sole hv₁u₀
        have hB'_empty : B' = ∅ := by simp [B', hB_eq, hv₁u₀]
        have hT'_eq_A' : T' = A' := by rw [← hAB'_union, hB'_empty, Finset.union_empty]
        have hr₀T' : r₀ ∈ T' := hT'_eq_A' ▸ Finset.mem_insert_of_mem hr₀A
        have hT'ins : (G.induce ((insert w T' : Finset α) : Set α)).IsTree :=
          hT'tree.induce_insert_of_unique_adj hwnotT' hr₀T' hwr₀ (fun b hb hwb => by
            have hbA' : b ∈ A'.filter (G.Adj w) := Finset.mem_filter.mpr ⟨hT'_eq_A' ▸ hb, hwb⟩
            rw [hA'_filter] at hbA'
            exact Finset.mem_singleton.mp hbA')
        have hle := card_le_largestInducedTreeSize_induce (Finset.insert_subset hwX' hT'X') hT'ins
        have hbound := hminCDS_tree_le X' hX'
        rw [Finset.card_insert_of_notMem hwnotT', hT'card] at hle
        omega
      · have hB'lt : B'.card < k := by
          rw [← hBcard]
          exact Finset.card_erase_lt_of_mem hv₁B
        have hAB'_disj : Disjoint A' B' := by
          rw [Finset.disjoint_left]
          intro z hzA' hzB'
          have hzB : z ∈ B := (Finset.mem_erase.mp hzB').2
          rcases Finset.mem_insert.mp hzA' with rfl | hzA
          · exact hy₂X (hTX (hAB_union ▸ Finset.mem_union_right A hzB))
          · exact Finset.disjoint_left.mp hAB_disj hzA hzB
        have hcut' : ∀ a ∈ A', ∀ b ∈ B', G.Adj a b → a = r₀ ∧ b = u₀ := by
          intro a ha b hb hab
          have hbB : b ∈ B := (Finset.mem_erase.mp hb).2
          rcases Finset.mem_insert.mp ha with rfl | haA
          · have hbX : b ∈ X := hTX (hAB_union ▸ Finset.mem_union_right A hbB)
            have hbv₂ : b = v₂ := (hy₂_adj b hbX).mp hab
            exact (Finset.disjoint_left.mp hAB_disj hv₂A (hbv₂ ▸ hbB)).elim
          · exact hcut a haA b hbB hab
        exact ih B'.card hB'lt X' T' A' B' rfl hX' hwX' hwnotT' hT'X' hT'card hT'tree
          hAB'_union hAB'_disj (Finset.mem_insert_of_mem hr₀A)
          (Finset.mem_erase.mpr ⟨Ne.symm hv₁u₀, hu₀B⟩) hcut' hA'_filter

end TreeCambySchaudt

/-! ### 3. Radius–induced-tree bound and extremal dichotomy -/

section RadiusBoundAndDichotomy

/-- For any finite connected graph `H`, `H.diam + 1 ≤ Fintype.card β`. -/
lemma diam_add_one_le_card {β : Type*} [Fintype β] [DecidableEq β]
    {H : SimpleGraph β} (hH : H.Connected) :
    H.diam + 1 ≤ Fintype.card β := by
  have : Nonempty β := hH.nonempty
  exact (diam_add_one_le_largestInducedTreeSize hH).trans (largestInducedTreeSize_le_card H)

/-- For any finite tree `H`, `2 * H.radius.toNat ≤ H.diam + 1`. -/
lemma two_mul_radius_le_diam_add_one_of_isTree {β : Type*} [Fintype β] [DecidableEq β]
    {H : SimpleGraph β} (hH : H.IsTree) :
    2 * H.radius.toNat ≤ H.diam + 1 := by
  classical
  have : Nonempty β := hH.connected.nonempty
  have hediam : H.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hH.connected
  obtain ⟨u, v, huv⟩ := H.exists_dist_eq_diam
  obtain ⟨p, hp, hplen⟩ := hH.connected.exists_path_of_dist u v
  have hplen_diam : p.length = H.diam := hplen.trans huv
  set k : ℕ := H.diam / 2
  have hk_le : k ≤ p.length := by omega
  set m : β := p.getVert k
  have hm_supp : m ∈ p.support := p.getVert_mem_support k
  have hdist_um : H.dist u m = k := by
    have h1 := tree_dist_eq_path_length hH (Walk.isPath_of_isSubwalk (p.isSubwalk_take k) hp)
    rw [Walk.take_length, Nat.min_eq_left hk_le] at h1
    exact h1.symm
  have hdist_mv : H.dist m v = H.diam - k := by
    have h1 := tree_dist_eq_path_length hH (Walk.isPath_of_isSubwalk (p.isSubwalk_drop k) hp)
    rw [Walk.drop_length, hplen_diam] at h1
    exact h1.symm
  -- Show `2 * H.dist m w ≤ H.diam + 1` for every vertex `w`.
  have hmw_bound : ∀ w : β, 2 * H.dist m w ≤ H.diam + 1 := by
    intro w
    obtain ⟨q, hq, hqlen⟩ := hH.connected.exists_path_of_dist m w
    let I : Finset ℕ := (Finset.range (q.length + 1)).filter (fun i => q.getVert i ∈ p.support)
    have h0I : 0 ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simpa using hm_supp⟩
    obtain ⟨i, hiI, himax⟩ := Finset.exists_max_image I id ⟨0, h0I⟩
    have hi_le : i ≤ q.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hiI).1)
    have hz_p : q.getVert i ∈ p.support := (Finset.mem_filter.mp hiI).2
    set z : β := q.getVert i
    have hz_q : z ∈ q.support := q.getVert_mem_support i
    set q₂ : H.Walk z w := q.drop i
    have hq₂_path : q₂.IsPath := Walk.isPath_of_isSubwalk (q.isSubwalk_drop i) hq
    have hq₂_len : q₂.length = H.dist z w := tree_dist_eq_path_length hH hq₂_path
    have hq₂_inter : ∀ x ∈ p.support, x ∈ q₂.support → x = z := by
      intro x hxp hxq₂
      obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hxq₂
      have hj_le : j ≤ q₂.length := by
        have := q₂.length_support
        omega
      have hx_eq : q₂.getVert j = x := by
        rw [← q₂.support_getElem_eq_getVert hj, hxj]
      have hq_ij : q.getVert (i + j) = x := by
        have hdrop_get : q₂.getVert j = q.getVert (i + j) := q.drop_getVert i j
        rw [← hdrop_get, hx_eq]
      have hij_le : i + j ≤ q.length := by
        have hq₂l : q₂.length = q.length - i := q.drop_length i
        omega
      have hijI : i + j ∈ I := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hij_le), hq_ij.symm ▸ hxp⟩
      have hij_le_i : i + j ≤ i := himax (i + j) hijI
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hx_eq.symm
    -- `p.takeUntil z` ++ `q₂` is a path `u → w`, and `(p.dropUntil z).reverse` ++ `q₂` is a path `v → w`.
    have hpu_path : ((p.takeUntil z hz_p).append q₂).IsPath := by
      apply isPath_append_of_support_inter (hp.takeUntil hz_p) hq₂_path
      intro x hx1 hx2
      exact hq₂_inter x (Walk.support_takeUntil_subset_support p hz_p hx1) hx2
    have hpv_path : ((p.dropUntil z hz_p).reverse.append q₂).IsPath := by
      apply isPath_append_of_support_inter (hp.dropUntil hz_p).reverse hq₂_path
      intro x hx1 hx2
      rw [Walk.support_reverse, List.mem_reverse] at hx1
      exact hq₂_inter x (Walk.support_dropUntil_subset_support p hz_p hx1) hx2
    have hduw : H.dist u w = H.dist u z + H.dist z w := by
      have h1 := tree_dist_eq_path_length hH hpu_path
      have h2 := tree_dist_eq_path_length hH (hp.takeUntil hz_p)
      rw [Walk.length_append] at h1
      omega
    have hdvw : H.dist v w = H.dist z v + H.dist z w := by
      have h1 := tree_dist_eq_path_length hH hpv_path
      have h2 := tree_dist_eq_path_length hH (hp.dropUntil hz_p)
      rw [Walk.length_append, Walk.length_reverse] at h1
      omega
    have hduv_split : H.dist u z + H.dist z v = H.diam := by
      rw [← huv]
      exact tree_dist_add_dist_eq_of_mem_support hH hp hz_p
    have hdmw_split : H.dist m z + H.dist z w = H.dist m w :=
      tree_dist_add_dist_eq_of_mem_support hH hq hz_q
    have hduw_le : H.dist u w ≤ H.diam := H.dist_le_diam hediam
    have hdvw_le : H.dist v w ≤ H.diam := H.dist_le_diam hediam
    -- Locate `z` on `p.take k` or `p.drop k`.
    have hz_sides : z ∈ (p.take k).support ∨ z ∈ (p.drop k).support := by
      obtain ⟨j, hj, hzj⟩ := List.mem_iff_getElem.mp hz_p
      have hz_get : p.getVert j = z := by
        rw [← p.support_getElem_eq_getVert hj, hzj]
      by_cases hjk : j ≤ k
      · left
        have htg : (p.take k).getVert j = z := by
          rw [p.take_getVert k j, Nat.min_eq_right hjk, hz_get]
        exact htg ▸ (p.take k).getVert_mem_support j
      · right
        have hdg : (p.drop k).getVert (j - k) = z := by
          rw [p.drop_getVert k (j - k), Nat.add_sub_of_le (by omega), hz_get]
        exact hdg ▸ (p.drop k).getVert_mem_support (j - k)
    rcases hz_sides with hz_left | hz_right
    · have hleft : H.dist u z + H.dist z m = H.dist u m :=
        tree_dist_add_dist_eq_of_mem_support hH
          (Walk.isPath_of_isSubwalk (p.isSubwalk_take k) hp) hz_left
      rw [H.dist_comm (u := z) (v := m)] at hleft
      omega
    · have hright : H.dist m z + H.dist z v = H.dist m v :=
        tree_dist_add_dist_eq_of_mem_support hH
          (Walk.isPath_of_isSubwalk (p.isSubwalk_drop k) hp) hz_right
      omega
  obtain ⟨w₀, hw₀⟩ := exists_dist_eq_eccent hH.connected m
  have hrad_le : H.radius ≤ (H.dist m w₀ : ℕ∞) := by
    rw [hw₀]
    exact H.radius_le_eccent
  rw [radius_eq_coe_toNat hH.connected] at hrad_le
  have hrad_nat : H.radius.toNat ≤ H.dist m w₀ := by exact_mod_cast hrad_le
  have hw₀_bound := hmw_bound w₀
  omega

/-- Every finite connected graph `G` with `2 ≤ G.radius.toNat` has every CDS of size at least `2`. -/
lemma two_le_card_of_isCDS_of_two_le_radius {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hG : G.Connected) (hr : 2 ≤ G.radius.toNat)
    {D : Finset α} (hD : IsCDS G D) : 2 ≤ D.card := by
  by_contra hlt
  have hD1 : D.card = 1 := by
    have hpos := Finset.card_pos.mpr hD.1
    omega
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hD1
  have hrad_D : (G.induce (({d} : Finset α) : Set α)).radius.toNat = 0 := by
    have hecc0 : (G.induce (({d} : Finset α) : Set α)).eccent
        ⟨d, Finset.mem_singleton_self d⟩ = 0 := by
      rw [← le_zero_iff, SimpleGraph.eccent_le_iff]
      intro v
      have hv : v = ⟨d, Finset.mem_singleton_self d⟩ := Subtype.ext (Finset.mem_singleton.mp v.2)
      rw [hv, SimpleGraph.edist_self]
    have hle : (G.induce (({d} : Finset α) : Set α)).radius ≤ 0 := by
      rw [← hecc0]
      exact SimpleGraph.radius_le_eccent
    rw [le_zero_iff.mp hle]
    rfl
  have hle := hD.radius_le_induce_radius_add_one hG
  omega

/-- **Universal radius–induced-tree lower bound**: every finite connected graph `G` satisfies
`2 * G.radius.toNat - 1 ≤ largestInducedTreeSize G`. -/
theorem two_mul_radius_sub_one_le_largestInducedTreeSize {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hG : G.Connected) :
    2 * G.radius.toNat - 1 ≤ largestInducedTreeSize G := by
  suffices h : ∀ n : ℕ, ∀ {β : Type _} [Fintype β] [DecidableEq β] {H : SimpleGraph β},
      H.Connected → largestInducedTreeSize H = n → 2 * H.radius.toNat - 1 ≤ n from
    h (largestInducedTreeSize G) hG rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro β _ _ H hH htree
      classical
      by_cases hr1 : H.radius.toNat ≤ 1
      · have : Nonempty β := hH.nonempty
        have h1 := one_le_largestInducedTreeSize H
        omega
      · have hr2 : 2 ≤ H.radius.toNat := by omega
        obtain ⟨D, hD⟩ := exists_minCDS hH
        have hD2 : 2 ≤ D.card := two_le_card_of_isCDS_of_two_le_radius hH hr2 hD.1
        by_cases hDT : (H.induce (D : Set β)).IsTree
        · have : Nontrivial ↥(D : Set β) :=
            Fintype.one_lt_card_iff_nontrivial.mp (by
              have hcardD : Fintype.card ↥(D : Set β) = D.card := by simp
              omega)
          obtain ⟨⟨v, hvD⟩, hvdeg⟩ := hDT.exists_vert_degree_one_of_nontrivial
          have hconn_erase : (H.induce ((D.erase v : Finset β) : Set β)).Connected :=
            (connected_induce_erase_iff hvD).mpr
              (hDT.connected.induce_compl_singleton_of_degree_eq_one hvdeg)
          obtain ⟨y, hyD, hy_adj⟩ := hD.exists_private_neighbor hD2 hvD hconn_erase
          have hTins : (H.induce ((insert y D : Finset β) : Set β)).IsTree :=
            hDT.induce_insert_of_unique_adj hyD hvD ((hy_adj v hvD).mpr rfl)
              (fun b hb h => (hy_adj b hb).mp h)
          have hcard_ins := card_le_largestInducedTreeSize hTins
          rw [Finset.card_insert_of_notMem hyD, htree] at hcard_ins
          have hrad_le := hD.1.radius_le_induce_radius_add_one hH
          have htree_rad := two_mul_radius_le_diam_add_one_of_isTree hDT
          have hdiam_le : (H.induce (D : Set β)).diam + 1 ≤ D.card := by
            simpa using diam_add_one_le_card hDT.connected
          omega
        · have hcs := tree_camby_schaudt hH hD hD2 hDT
          set m : ℕ := largestInducedTreeSize (H.induce (D : Set β))
          have hm_lt : m < n := by omega
          have hm_ih := ih m hm_lt hD.1.2.1 rfl
          have hrad_le := hD.1.radius_le_induce_radius_add_one hH
          omega

/-- **Extremal Dichotomy**: if `G` is a finite connected graph with `G.radius.toNat = s ≥ 2` and
`largestInducedTreeSize G = 2 * s - 1`, then every minimum connected dominating set `D` either
induces a chordless path `P_{2s - 2}` on `2 * s - 2` vertices, or satisfies `3 ≤ s`,
`(G.induce D).radius.toNat = s - 1`, and `largestInducedTreeSize (G.induce D) = 2 * (s - 1) - 1`. -/
theorem extremal_dichotomy {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {s : ℕ} (hs : 2 ≤ s) (hG : G.Connected) (hrad : G.radius.toNat = s)
    (htree : largestInducedTreeSize G = 2 * s - 1)
    {D : Finset α} (hD : IsMinCDS G D) :
    (∃ q : Fin (2 * s - 2) → α, Function.Injective q ∧ Finset.univ.image q = D ∧
        ∀ i j : Fin (2 * s - 2), G.Adj (q i) (q j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨
    (3 ≤ s ∧ (G.induce (D : Set α)).radius.toNat = s - 1 ∧
        largestInducedTreeSize (G.induce (D : Set α)) = 2 * (s - 1) - 1) := by
  classical
  have hD2 : 2 ≤ D.card := two_le_card_of_isCDS_of_two_le_radius hG (by omega) hD.1
  by_cases hDT : (G.induce (D : Set α)).IsTree
  · left
    have : Nontrivial ↥(D : Set α) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by
        have hcardD : Fintype.card ↥(D : Set α) = D.card := by simp
        omega)
    obtain ⟨⟨v, hvD⟩, hvdeg⟩ := hDT.exists_vert_degree_one_of_nontrivial
    have hconn_erase : (G.induce ((D.erase v : Finset α) : Set α)).Connected :=
      (connected_induce_erase_iff hvD).mpr
        (hDT.connected.induce_compl_singleton_of_degree_eq_one hvdeg)
    obtain ⟨y, hyD, hy_adj⟩ := hD.exists_private_neighbor hD2 hvD hconn_erase
    have hTins : (G.induce ((insert y D : Finset α) : Set α)).IsTree :=
      hDT.induce_insert_of_unique_adj hyD hvD ((hy_adj v hvD).mpr rfl)
        (fun b hb h => (hy_adj b hb).mp h)
    have hcard_ins := card_le_largestInducedTreeSize hTins
    rw [Finset.card_insert_of_notMem hyD, htree] at hcard_ins
    have hrad_le := hD.1.radius_le_induce_radius_add_one hG
    have htree_rad := two_mul_radius_le_diam_add_one_of_isTree hDT
    have hdiam_le : (G.induce (D : Set α)).diam + 1 ≤ D.card := by
      simpa using diam_add_one_le_card hDT.connected
    have hDcard : D.card = 2 * s - 2 := by omega
    have hdiam_eq : (G.induce (D : Set α)).diam = 2 * s - 3 := by omega
    set H : SimpleGraph ↥(D : Set α) := G.induce (D : Set α)
    have : Nonempty ↥(D : Set α) := hDT.connected.nonempty
    obtain ⟨u, w, huw⟩ := H.exists_dist_eq_diam
    obtain ⟨p, hp, hplen⟩ := hDT.connected.exists_path_of_dist u w
    have hplen_eq : p.length = 2 * s - 3 := by omega
    let q : Fin (2 * s - 2) → α := fun i => (p.getVert i.val).1
    have hq_inj : Function.Injective q := by
      intro i j hij
      have hget : p.getVert i.val = p.getVert j.val := Subtype.ext hij
      have hi : i.val < p.support.length := by rw [Walk.length_support]; omega
      have hj : j.val < p.support.length := by rw [Walk.length_support]; omega
      have hsupp_eq : p.support[i.val] = p.support[j.val] := by
        rw [p.support_getElem_eq_getVert hi, p.support_getElem_eq_getVert hj, hget]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hp.support_nodup).mp hsupp_eq)
    have hq_img : Finset.univ.image q = D := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
        exact (p.getVert i.val).2
      · rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin, hDcard]
    have hdist_getVert : ∀ i : Fin (2 * s - 2), H.dist u (p.getVert i.val) = i.val := by
      intro i
      have htake := tree_dist_eq_path_length hDT (Walk.isPath_of_isSubwalk (p.isSubwalk_take i.val) hp)
      rw [Walk.take_length, Nat.min_eq_left (by omega : i.val ≤ p.length)] at htake
      exact htake.symm
    refine ⟨q, hq_inj, hq_img, fun i j => ?_⟩
    constructor
    · intro hadj
      have hHadj : H.Adj (p.getVert i.val) (p.getVert j.val) := hadj
      have hdiff := hDT.dist_eq_dist_add_one_of_adj u hHadj
      rw [hdist_getVert i, hdist_getVert j] at hdiff
      omega
    · rintro (hij | hji)
      · have hstep : H.Adj (p.getVert i.val) (p.getVert j.val) :=
          hij ▸ p.adj_getVert_succ (i := i.val) (by omega)
        exact hstep
      · have hstep : H.Adj (p.getVert j.val) (p.getVert i.val) :=
          hji ▸ p.adj_getVert_succ (i := j.val) (by omega)
        exact hstep.symm
  · right
    have hcs := tree_camby_schaudt hG hD hD2 hDT
    have hlb := two_mul_radius_sub_one_le_largestInducedTreeSize hD.1.2.1
    have hrad_le := hD.1.radius_le_induce_radius_add_one hG
    have htree2 : 2 ≤ largestInducedTreeSize (G.induce (D : Set α)) :=
      two_le_largestInducedTreeSize_of_connected hD.1.2.1 (by simpa using hD2)
    omega

end RadiusBoundAndDichotomy

end WrittenOnTheWallII.GraphConjecture84
