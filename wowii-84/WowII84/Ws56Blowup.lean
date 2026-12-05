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
public import WowII84.Ws56Base

/-!
# Shared clique-blowup API, base graphs, and parent-tree witnesses for Conjecture 84

This file provides the shared vocabulary for the extremal classification of graphs with
`tree(G) = 2 * rad(G) - 1`:
1. `isTree_image_of_parent` and `card_le_largestInducedTreeSize_of_parent`: general witness
   builders for induced trees of arbitrary size `k` given a topological parent ordering.
2. `IsCliqueBlowup`: pure clique blowups of a base graph `H`, together with distance preservation,
   non-cut-vertex inheritance from 2-connected bases, and the `δ(G) ≥ 2` corollary.
3. Concrete base graphs: `cycleGraph m` on `ZMod m`, `crownGraph m` on `Bool × Fin m`
   (`Q_3` for `m = 4`, `K_{5,5} - M` for `m = 5`), and `cocktailGraph k` on `Fin k × Bool`.
4. `HasAntipodalC6`: the unified structural interface shared by `C_6`, `Q_3`, and `K_{5,5} - M`,
   used for the uniform `s = 4` Branch B elimination.
5. `IsExtremalGraph s G`: the complete classification predicate for `tree(G) = 2 * s - 1`
   when `rad(G) = s ≥ 2`, plus `IsExtremalGraph.minDegree_ge_two`.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture84

open SimpleGraph

/-! ### 1. Parent-ordered induced tree witnesses -/

section ParentTree

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- Given `k ≥ 1`, an injection `f : Fin k → α`, and a parent map `p : Fin k → Fin k` with
`(p i).val < i.val` for all `i > 0` such that `f i` is adjacent to `f (p i)` and to no earlier
`f j` (`j < i`, `j ≠ p i`), the image `Finset.univ.image f` has cardinality `k` and induces a
tree in `G`. -/
lemma isTree_image_of_parent {G : SimpleGraph α} {k : ℕ} (hk : 1 ≤ k)
    (f : Fin k → α) (p : Fin k → Fin k)
    (hf : Function.Injective f)
    (hp : ∀ i : Fin k, 0 < i.val → (p i).val < i.val)
    (hadj_p : ∀ i : Fin k, 0 < i.val → G.Adj (f i) (f (p i)))
    (hadj_le : ∀ i j : Fin k, j.val < i.val → G.Adj (f i) (f j) → j = p i) :
    (Finset.univ.image f).card = k ∧
      (G.induce ((Finset.univ.image f : Finset α) : Set α)).IsTree := by
  suffices hpref : ∀ m (hm : m ≤ k), 1 ≤ m →
      let S : Finset α := (Finset.univ : Finset (Fin m)).image (fun i => f ⟨i.val, by omega⟩)
      S.card = m ∧ (G.induce (S : Set α)).IsTree by
    have hfull := hpref k le_rfl hk
    have hSeq : (Finset.univ : Finset (Fin k)).image (fun i => f ⟨i.val, by omega⟩) =
        Finset.univ.image f := by
      ext z
      simp
    simpa [hSeq] using hfull
  intro m
  induction m with
  | zero => intro _ h1; omega
  | succ m ih =>
      intro hm _
      by_cases hm0 : m = 0
      · subst hm0
        have hS : (Finset.univ : Finset (Fin 1)).image (fun i => f ⟨i.val, by omega⟩) =
            {f ⟨0, by omega⟩} := by
          ext z
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨i, rfl⟩
            have hi0 : i.val = 0 := by omega
            congr 1
            exact Fin.ext hi0
          · rintro rfl
            exact ⟨⟨0, by omega⟩, rfl⟩
        refine ⟨by rw [hS]; simp, ?_⟩
        rw [hS]
        exact isTree_induce_singleton G _
      · have hm1 : 1 ≤ m := by omega
        obtain ⟨hcard_prev, hT_prev⟩ := ih (by omega) hm1
        set Sprev : Finset α :=
          (Finset.univ : Finset (Fin m)).image (fun i => f ⟨i.val, by omega⟩)
        set Scurr : Finset α :=
          (Finset.univ : Finset (Fin (m + 1))).image (fun i => f ⟨i.val, by omega⟩)
        set idx : Fin k := ⟨m, by omega⟩
        set z : α := f idx
        have hScurr : Scurr = insert z Sprev := by
          ext w
          simp only [Scurr, Sprev, z, idx, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨i, rfl⟩
            by_cases him : i.val = m
            · left
              congr 1
              exact Fin.ext him
            · right
              exact ⟨⟨i.val, by omega⟩, rfl⟩
          · rintro (rfl | ⟨i, rfl⟩)
            · exact ⟨⟨m, by omega⟩, rfl⟩
            · exact ⟨⟨i.val, by omega⟩, rfl⟩
        have hz_not : z ∉ Sprev := by
          simp only [Sprev, z, idx, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro i hi
          have hval := congrArg Fin.val (hf hi)
          exact Nat.ne_of_lt i.isLt hval
        have hp_lt : (p idx).val < m := hp idx (by dsimp [idx]; omega)
        have ha_mem : f (p idx) ∈ Sprev := by
          simp only [Sprev, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨(p idx).val, hp_lt⟩, by congr 1⟩
        have hza : G.Adj z (f (p idx)) := hadj_p idx (by dsimp [idx]; omega)
        have huniq : ∀ ⦃b : α⦄, b ∈ Sprev → G.Adj z b → b = f (p idx) := by
          intro b hb hzb
          simp only [Sprev, Finset.mem_image, Finset.mem_univ, true_and] at hb
          obtain ⟨i, rfl⟩ := hb
          have heq : (⟨i.val, by omega⟩ : Fin k) = p idx :=
            hadj_le idx ⟨i.val, by omega⟩ i.isLt hzb
          exact congrArg f heq
        rw [hScurr]
        refine ⟨?_, hT_prev.induce_insert_of_unique_adj hz_not ha_mem hza huniq⟩
        rw [Finset.card_insert_of_notMem hz_not, hcard_prev]

/-- Parent-ordered induced tree witness directly implies `k ≤ largestInducedTreeSize G`. -/
lemma card_le_largestInducedTreeSize_of_parent {G : SimpleGraph α} {k : ℕ} (hk : 1 ≤ k)
    (f : Fin k → α) (p : Fin k → Fin k)
    (hf : Function.Injective f)
    (hp : ∀ i : Fin k, 0 < i.val → (p i).val < i.val)
    (hadj_p : ∀ i : Fin k, 0 < i.val → G.Adj (f i) (f (p i)))
    (hadj_le : ∀ i j : Fin k, j.val < i.val → G.Adj (f i) (f j) → j = p i) :
    k ≤ largestInducedTreeSize G := by
  obtain ⟨hcard, hT⟩ := isTree_image_of_parent hk f p hf hp hadj_p hadj_le
  simpa [hcard] using card_le_largestInducedTreeSize hT

end ParentTree

/-! ### 2. Pure clique blowups -/

section CliqueBlowup

/-- `G` is a pure clique blowup of `H` if there is a surjection `f : α → β` whose fibers
(bags) are nonempty cliques, with complete bipartite adjacency between bags adjacent in `H`
and no edges between bags non-adjacent in `H`. -/
def IsCliqueBlowup {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∃ f : α → β, Function.Surjective f ∧
    ∀ u v : α, G.Adj u v ↔ u ≠ v ∧ (f u = f v ∨ H.Adj (f u) (f v))

/-- A pure clique blowup of a graph with minimum degree at least `2` has `2 ≤ G.minDegree`. -/
lemma IsCliqueBlowup.minDegree_ge_two {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {H : SimpleGraph β}
    (hblow : IsCliqueBlowup G H)
    (hHdeg : ∀ b : β, ∃ b₁ b₂ : β, b₁ ≠ b₂ ∧ H.Adj b b₁ ∧ H.Adj b b₂) :
    2 ≤ G.minDegree := by
  obtain ⟨f, hsurj, hadj⟩ := hblow
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  rw [hu]
  obtain ⟨b₁, b₂, hbne, h1, h2⟩ := hHdeg (f u)
  obtain ⟨v₁, hv₁⟩ := hsurj b₁
  obtain ⟨v₂, hv₂⟩ := hsurj b₂
  have hv₁u : u ≠ v₁ := by
    intro h
    exact H.ne_of_adj h1 (hv₁.symm.trans (congrArg f h.symm)).symm
  have hv₂u : u ≠ v₂ := by
    intro h
    exact H.ne_of_adj h2 (hv₂.symm.trans (congrArg f h.symm)).symm
  have hv₁₂ : v₁ ≠ v₂ := fun h => hbne (hv₁.symm.trans ((congrArg f h).trans hv₂))
  have hadj1 : G.Adj u v₁ := (hadj u v₁).mpr ⟨hv₁u, Or.inr (hv₁.symm ▸ h1)⟩
  have hadj2 : G.Adj u v₂ := (hadj u v₂).mpr ⟨hv₂u, Or.inr (hv₂.symm ▸ h2)⟩
  have hsub : ({v₁, v₂} : Finset α) ⊆ G.neighborFinset u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (G.mem_neighborFinset u _).mpr hadj1
    · exact (G.mem_neighborFinset u _).mpr hadj2
  have hcard : ({v₁, v₂} : Finset α).card = 2 := Finset.card_pair hv₁₂
  calc 2 = ({v₁, v₂} : Finset α).card := hcard.symm
    _ ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
    _ = G.degree u := rfl

/-- Projecting a walk in a clique blowup `G` of `H` gives a walk of at most the same length in `H`. -/
lemma cliqueBlowup_edist_le {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {f : α → β} (hadj : ∀ u v : α, G.Adj u v ↔ u ≠ v ∧ (f u = f v ∨ H.Adj (f u) (f v)))
    (u v : α) :
    H.edist (f u) (f v) ≤ G.edist u v := by
  rw [SimpleGraph.edist_eq_sInf]
  apply le_sInf
  rintro _ ⟨p, rfl⟩
  induction p with
  | nil => exact sInf_le ⟨Walk.nil, rfl⟩
  | @cons a b c hab p ih =>
      rcases ((hadj a b).mp hab).2 with hfeq | hfadj
      · rw [hfeq]
        exact ih.trans (by simp)
      · calc H.edist (f a) (f c)
            ≤ H.edist (f a) (f b) + H.edist (f b) (f c) := H.edist_triangle
          _ ≤ 1 + (p.length : ℕ∞) := add_le_add (edist_le_one_of_adj hfadj) ih
          _ = ((Walk.cons hab p).length : ℕ∞) := by simp [add_comm]

/-- Lifting a walk in `H` between distinct base vertices gives a walk of the same length in `G`. -/
lemma cliqueBlowup_edist_le_base {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {f : α → β} (hsurj : Function.Surjective f)
    (hadj : ∀ u v : α, G.Adj u v ↔ u ≠ v ∧ (f u = f v ∨ H.Adj (f u) (f v)))
    {u v : α} (hfu : f u ≠ f v) :
    G.edist u v ≤ H.edist (f u) (f v) := by
  rw [SimpleGraph.edist_eq_sInf]
  apply le_sInf
  rintro _ ⟨p, rfl⟩
  suffices h : ∀ {a b : β} (q : H.Walk a b), a ≠ b →
      ∀ x y : α, f x = a → f y = b → G.edist x y ≤ (q.length : ℕ∞) by
    exact h p hfu u v rfl rfl
  intro a b q
  induction q with
  | nil => intro hne; exact (hne rfl).elim
  | @cons a b c hab q ih =>
      intro hac x y hfx hfy
      by_cases hbc : b = c
      · subst hbc
        have hxy : x ≠ y := fun h => hac (hfx.symm.trans ((congrArg f h).trans hfy))
        have hadjxy : G.Adj x y := (hadj x y).mpr ⟨hxy, Or.inr (by rw [hfx, hfy]; exact hab)⟩
        exact (edist_le_one_of_adj hadjxy).trans (by simp)
      · obtain ⟨z, hfz⟩ := hsurj b
        have hxz : x ≠ z := fun h => H.ne_of_adj hab (hfx.symm.trans ((congrArg f h).trans hfz))
        have hadjxz : G.Adj x z := (hadj x z).mpr ⟨hxz, Or.inr (by rw [hfx, hfz]; exact hab)⟩
        calc G.edist x y
            ≤ G.edist x z + G.edist z y := G.edist_triangle
          _ ≤ 1 + (q.length : ℕ∞) := add_le_add (edist_le_one_of_adj hadjxz) (ih hbc z y hfz hfy)
          _ = ((Walk.cons hab q).length : ℕ∞) := by simp [add_comm]

/-- In a clique blowup `G` of `H`, vertices in distinct bags have the exact same extended
distance as their bags in `H`. -/
lemma cliqueBlowup_edist_eq {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {f : α → β} (hsurj : Function.Surjective f)
    (hadj : ∀ u v : α, G.Adj u v ↔ u ≠ v ∧ (f u = f v ∨ H.Adj (f u) (f v)))
    {u v : α} (hfu : f u ≠ f v) :
    G.edist u v = H.edist (f u) (f v) :=
  le_antisymm (cliqueBlowup_edist_le_base hsurj hadj hfu) (cliqueBlowup_edist_le hadj u v)

/-- In a clique blowup `G` of `H`, vertices in distinct bags have the exact same distance
as their bags in `H`. -/
lemma cliqueBlowup_dist_eq {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {f : α → β} (hsurj : Function.Surjective f)
    (hadj : ∀ u v : α, G.Adj u v ↔ u ≠ v ∧ (f u = f v ∨ H.Adj (f u) (f v)))
    {u v : α} (hfu : f u ≠ f v) :
    G.dist u v = H.dist (f u) (f v) := by
  simp only [SimpleGraph.dist, cliqueBlowup_edist_eq hsurj hadj hfu]

/-- Every vertex in a clique blowup of a connected, 2-connected base graph `H` is a
non-cut-vertex of `G`. -/
lemma cliqueBlowup_not_cut {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {f : α → β} (hsurj : Function.Surjective f)
    (hadj : ∀ u v : α, G.Adj u v ↔ u ≠ v ∧ (f u = f v ∨ H.Adj (f u) (f v)))
    (hHconn : H.Connected)
    (hH2 : ∀ b : β, (H.induce ({b}ᶜ : Set β)).Connected)
    (x : α) :
    (G.induce ({x}ᶜ : Set α)).Connected := by
  have hlift_avoid : ∀ {a b : ↥({f x}ᶜ : Set β)} (q : (H.induce ({f x}ᶜ : Set β)).Walk a b)
      (u v : α) (hu : u ≠ x) (hv : v ≠ x) (hfu : f u = a.1) (hfv : f v = b.1),
      (G.induce ({x}ᶜ : Set α)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro a b q
    induction q with
    | nil =>
        intro u v hu hv hfu hfv
        by_cases huv : u = v
        · subst huv; exact Reachable.refl _
        · have hadjuv : (G.induce ({x}ᶜ : Set α)).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
            (hadj u v).mpr ⟨huv, Or.inl (hfu.trans hfv.symm)⟩
          exact hadjuv.reachable
    | @cons a b c hab q ih =>
        intro u v hu hv hfu hfv
        obtain ⟨z, hfz⟩ := hsurj b.1
        have hzx : z ≠ x := fun h => b.2 (Set.mem_singleton_iff.mpr (hfz.symm.trans (congrArg f h)))
        have huz : u ≠ z := fun h => H.ne_of_adj hab (hfu.symm.trans ((congrArg f h).trans hfz))
        have hadjuz : (G.induce ({x}ᶜ : Set α)).Adj ⟨u, hu⟩ ⟨z, hzx⟩ :=
          (hadj u z).mpr ⟨huz, Or.inr (by rw [hfu, hfz]; exact hab)⟩
        exact hadjuz.reachable.trans (ih z v hzx hv hfz hfv)
  have hHne : Nonempty ↥({f x}ᶜ : Set β) := (hH2 (f x)).nonempty
  obtain ⟨⟨b₀, hb₀⟩⟩ := hHne
  obtain ⟨u₀, hu₀⟩ := hsurj b₀
  have hu₀x : u₀ ≠ x := fun h => hb₀ (Set.mem_singleton_iff.mpr (hu₀.symm.trans (congrArg f h)))
  have : Nonempty ↥({x}ᶜ : Set α) := ⟨⟨u₀, hu₀x⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  suffices hreach : ∀ (w : α) (hw : w ≠ x),
      (G.induce ({x}ᶜ : Set α)).Reachable ⟨w, hw⟩ ⟨u₀, hu₀x⟩ by
    exact (hreach u hu).trans (hreach v hv).symm
  intro w hw
  by_cases hfw : f w = f x
  · have hnb : ∃ b₁ : β, H.Adj (f x) b₁ := by
      obtain ⟨p⟩ := hHconn.preconnected (f x) b₀
      cases p with
      | nil => exact (hb₀ rfl).elim
      | cons hadj_first _ => exact ⟨_, hadj_first⟩
    obtain ⟨b₁, hb₁⟩ := hnb
    have hb₁_ne : b₁ ≠ f x := H.ne_of_adj hb₁.symm
    obtain ⟨z, hfz⟩ := hsurj b₁
    have hzx : z ≠ x := fun h => hb₁_ne (hfz.symm.trans (congrArg f h))
    have hwz : w ≠ z := fun h => hb₁_ne (hfz.symm.trans ((congrArg f h.symm).trans hfw))
    have hadjwz : (G.induce ({x}ᶜ : Set α)).Adj ⟨w, hw⟩ ⟨z, hzx⟩ :=
      (hadj w z).mpr ⟨hwz, Or.inr (by rw [hfw, hfz]; exact hb₁)⟩
    obtain ⟨q⟩ := (hH2 (f x)).preconnected ⟨b₁, hb₁_ne⟩ ⟨b₀, hb₀⟩
    exact hadjwz.reachable.trans (hlift_avoid q z u₀ hzx hu₀x hfz hu₀)
  · obtain ⟨q⟩ := (hH2 (f x)).preconnected ⟨f w, hfw⟩ ⟨b₀, hb₀⟩
    exact hlift_avoid q w u₀ hw hu₀x rfl hu₀

end CliqueBlowup

/-! ### 3. Concrete base graphs: cycles, crowns, and cocktail party graphs -/

section BaseGraphs

/-- The cycle graph `C_m` on `ZMod m` (`m ≥ 3`). -/
def cycleGraph (m : ℕ) : SimpleGraph (ZMod m) where
  Adj i j := i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma cycleGraph_adj_add_one {m : ℕ} (hm : 3 ≤ m) (i : ZMod m) :
    (cycleGraph m).Adj i (i + 1) := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨?_, Or.inl rfl⟩
  intro h
  have h10 : (1 : ZMod m) = 0 := by
    have := congrArg (fun x => x - i) h
    simpa using this.symm
  have hv := congrArg ZMod.val h10
  have h1val : (1 : ZMod m).val = 1 := by
    have : Fact (1 < m) := ⟨by omega⟩
    exact ZMod.val_one m
  rw [h1val, ZMod.val_zero] at hv
  omega

lemma cycleGraph_adj_sub_one {m : ℕ} (hm : 3 ≤ m) (i : ZMod m) :
    (cycleGraph m).Adj i (i - 1) := by
  have h := (cycleGraph_adj_add_one hm (i - 1)).symm
  simpa using h

lemma cycleGraph_two_neighbors {m : ℕ} (hm : 3 ≤ m) (i : ZMod m) :
    ∃ j₁ j₂ : ZMod m, j₁ ≠ j₂ ∧ (cycleGraph m).Adj i j₁ ∧ (cycleGraph m).Adj i j₂ := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨i + 1, i - 1, ?_, cycleGraph_adj_add_one hm i, cycleGraph_adj_sub_one hm i⟩
  intro h
  have h20 : ((2 : ℕ) : ZMod m) = 0 := by
    have : (1 : ZMod m) + 1 = 0 := by
      calc (1 : ZMod m) + 1 = (i + 1) - (i - 1) := by ring
        _ = (i - 1) - (i - 1) := by rw [h]
        _ = 0 := sub_self _
    simpa [Nat.cast_ofNat, one_add_one_eq_two] using this
  have hv := congrArg ZMod.val h20
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

lemma cycleGraph_connected {m : ℕ} (hm : 3 ≤ m) : (cycleGraph m).Connected := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨fun i j => ?_⟩
  suffices h : ∀ k : ℕ, (cycleGraph m).Reachable i (i + (k : ZMod m)) by
    have hji : i + ((j - i).val : ZMod m) = j := by
      rw [ZMod.natCast_zmod_val]
      ring
    simpa [hji] using h (j - i).val
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : (cycleGraph m).Adj (i + (k : ZMod m)) (i + ((k + 1 : ℕ) : ZMod m)) := by
        simpa [Nat.cast_add, add_assoc] using cycleGraph_adj_add_one hm (i + (k : ZMod m))
      exact ih.trans hstep.reachable

lemma cycleGraph_two_connected {m : ℕ} (hm : 3 ≤ m) (x : ZMod m) :
    ((cycleGraph m).induce ({x}ᶜ : Set (ZMod m))).Connected := by
  have : NeZero m := ⟨by omega⟩
  have hx1_ne : x + 1 ≠ x := (cycleGraph_adj_add_one hm x).1.symm
  have : Nonempty ↥({x}ᶜ : Set (ZMod m)) := ⟨⟨x + 1, hx1_ne⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  have hne_of_lt : ∀ k : ℕ, 1 ≤ k → k < m → x + (k : ZMod m) ≠ x := by
    intro k hk1 hkm heq
    have hk0 : (k : ZMod m) = 0 := by
      have := congrArg (fun y => y - x) heq
      simpa using this
    have hv0 := congrArg ZMod.val hk0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hkm] at hv0
    omega
  suffices h : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkm : k < m) →
      ((cycleGraph m).induce ({x}ᶜ : Set (ZMod m))).Reachable ⟨x + 1, hx1_ne⟩
        ⟨x + (k : ZMod m), hne_of_lt k hk1 hkm⟩ by
    have hreach : ∀ (w : ZMod m) (hw : w ≠ x),
        ((cycleGraph m).induce ({x}ᶜ : Set (ZMod m))).Reachable ⟨x + 1, hx1_ne⟩ ⟨w, hw⟩ := by
      intro w hw
      have hpos : 1 ≤ (w - x).val := by
        by_contra h0
        have hv0 : (w - x).val = 0 := by omega
        have hw0 : w - x = 0 := (ZMod.val_eq_zero _).mp hv0
        exact hw (sub_eq_zero.mp hw0)
      have hlt : (w - x).val < m := ZMod.val_lt _
      have hweq : x + ((w - x).val : ZMod m) = w := by
        rw [ZMod.natCast_zmod_val]; ring
      have hr := h (w - x).val hpos hlt
      have hsub : (⟨x + ((w - x).val : ZMod m), hne_of_lt (w - x).val hpos hlt⟩ :
          ↥({x}ᶜ : Set (ZMod m))) = ⟨w, hw⟩ := Subtype.ext hweq
      rwa [hsub] at hr
    exact (hreach u hu).symm.trans (hreach v hv)
  intro k hk1 hkm
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have hsub : (⟨x + ((0 + 1 : ℕ) : ZMod m), hne_of_lt 1 hk1 hkm⟩ :
            ↥({x}ᶜ : Set (ZMod m))) = ⟨x + 1, hx1_ne⟩ := by
          apply Subtype.ext; simp
        rw [hsub]
      · have ih' := ih (by omega) (by omega)
        have hstep : ((cycleGraph m).induce ({x}ᶜ : Set (ZMod m))).Adj
            ⟨x + (k : ZMod m), hne_of_lt k (by omega) (by omega)⟩
            ⟨x + ((k + 1 : ℕ) : ZMod m), hne_of_lt (k + 1) hk1 hkm⟩ := by
          simpa [Nat.cast_add, add_assoc] using cycleGraph_adj_add_one hm (x + (k : ZMod m))
        exact ih'.trans hstep.reachable

lemma cycleGraph_edist_le_val {m : ℕ} (hm : 3 ≤ m) (i j : ZMod m) :
    (cycleGraph m).edist i j ≤ ((j - i).val : ℕ∞) := by
  have : NeZero m := ⟨by omega⟩
  suffices h : ∀ k : ℕ, (cycleGraph m).edist i (i + (k : ZMod m)) ≤ (k : ℕ∞) by
    have hji : i + ((j - i).val : ZMod m) = j := by rw [ZMod.natCast_zmod_val]; ring
    simpa [hji] using h (j - i).val
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : (cycleGraph m).Adj (i + (k : ZMod m)) (i + ((k + 1 : ℕ) : ZMod m)) := by
        simpa [Nat.cast_add, add_assoc] using cycleGraph_adj_add_one hm (i + (k : ZMod m))
      calc (cycleGraph m).edist i (i + ((k + 1 : ℕ) : ZMod m))
          ≤ (cycleGraph m).edist i (i + (k : ZMod m)) +
              (cycleGraph m).edist (i + (k : ZMod m)) (i + ((k + 1 : ℕ) : ZMod m)) :=
            (cycleGraph m).edist_triangle
        _ ≤ (k : ℕ∞) + 1 := add_le_add ih (edist_le_one_of_adj hstep)
        _ = ((k + 1 : ℕ) : ℕ∞) := by simp

lemma cycleGraph_dist_eq {m : ℕ} (hm : 3 ≤ m) (i j : ZMod m) :
    (cycleGraph m).dist i j = min (j - i).val (i - j).val := by
  have : NeZero m := ⟨by omega⟩
  have h1val : (1 : ZMod m).val = 1 := by
    have : Fact (1 < m) := ⟨by omega⟩
    exact ZMod.val_one m
  have hconn := cycleGraph_connected hm
  apply le_antisymm
  · rw [le_min_iff]
    constructor
    · have h1 := cycleGraph_edist_le_val hm i j
      rw [← (hconn.preconnected i j).coe_dist_eq_edist] at h1
      exact_mod_cast h1
    · have h2 := cycleGraph_edist_le_val hm j i
      rw [SimpleGraph.edist_comm, ← (hconn.preconnected i j).coe_dist_eq_edist] at h2
      exact_mod_cast h2
  · obtain ⟨p, hp, hplen⟩ := hconn.exists_path_of_dist i j
    rw [← hplen]
    clear hp hplen
    induction p with
    | nil => simp
    | @cons a b c hab p ih =>
        have hcomp : ∀ d : ZMod m, d ≠ 0 → d.val + (-d).val = m := by
          intro d hd
          have : NeZero d := ⟨hd⟩
          have hneg : (-d).val = m - d.val := ZMod.val_neg_of_ne_zero d
          have hlt : d.val < m := ZMod.val_lt d
          omega
        have hshift : ∀ d : ZMod m,
            min (d + 1).val (-(d + 1)).val ≤ min d.val (-d).val + 1 := by
          intro d
          by_cases hd0 : d = 0
          · subst hd0
            simp only [zero_add, h1val, neg_zero, ZMod.val_zero]
            exact le_trans (min_le_left _ _) (by omega)
          · by_cases hd1 : d + 1 = 0
            · rw [hd1]
              simp
            · have h1 := hcomp d hd0
              have h2 := hcomp (d + 1) hd1
              have hlt : d.val < m := ZMod.val_lt d
              have hval : (d + 1).val = d.val + 1 := by
                rw [ZMod.val_add, h1val]
                apply Nat.mod_eq_of_lt
                by_contra hge
                have heq : d.val + 1 = m := by omega
                apply hd1
                rw [← ZMod.val_eq_zero, ZMod.val_add, h1val, heq, Nat.mod_self]
              omega
        have hstep : min (c - a).val (a - c).val ≤ min (c - b).val (b - c).val + 1 := by
          rcases hab.2 with hba | hab'
          · rw [hba]
            have h1 : c - a = (c - (a + 1)) + 1 := by ring
            have h2 : a - c = -((c - (a + 1)) + 1) := by ring
            have h3 : (a + 1) - c = -(c - (a + 1)) := by ring
            rw [h1, h2, h3]
            exact hshift (c - (a + 1))
          · rw [hab']
            have h1 : (b + 1) - c = (b - c) + 1 := by ring
            have h2 : c - (b + 1) = -((b - c) + 1) := by ring
            have h3 : c - b = -(b - c) := by ring
            rw [h1, h2, h3, min_comm (-((b - c) + 1)).val, min_comm (-(b - c)).val]
            exact hshift (b - c)
        calc min (c - a).val (a - c).val
            ≤ min (c - b).val (b - c).val + 1 := hstep
          _ ≤ p.length + 1 := Nat.add_le_add_right ih 1

lemma cycleGraph_even_antipode {s : ℕ} (hs : 3 ≤ s) (i : ZMod (2 * s)) :
    (cycleGraph (2 * s)).dist i (i + (s : ZMod (2 * s))) = s ∧
      ∀ j : ZMod (2 * s), j ≠ i + (s : ZMod (2 * s)) → (cycleGraph (2 * s)).dist i j ≤ s - 1 := by
  have : NeZero (2 * s) := ⟨by omega⟩
  constructor
  · rw [cycleGraph_dist_eq (by omega)]
    have h1 : (i + (s : ZMod (2 * s)) - i).val = s := by
      have : i + (s : ZMod (2 * s)) - i = (s : ZMod (2 * s)) := by ring
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have h2 : (i - (i + (s : ZMod (2 * s)))).val = s := by
      have : i - (i + (s : ZMod (2 * s))) = -((s : ZMod (2 * s))) := by ring
      rw [this]
      have hsne : (s : ZMod (2 * s)) ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      have : NeZero (s : ZMod (2 * s)) := ⟨hsne⟩
      rw [ZMod.val_neg_of_ne_zero (s : ZMod (2 * s)), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h1, h2, min_self]
  · intro j hj
    rw [cycleGraph_dist_eq (by omega)]
    by_cases hji0 : j - i = 0
    · rw [hji0, ZMod.val_zero]; omega
    · have hne_s : (j - i).val ≠ s := by
        intro hval
        apply hj
        have : j - i = (s : ZMod (2 * s)) := by
          rw [← ZMod.natCast_zmod_val (j - i), hval]
        calc j = i + (j - i) := by ring
          _ = i + (s : ZMod (2 * s)) := by rw [this]
      have hcomp : (j - i).val + (i - j).val = 2 * s := by
        have hneg : i - j = -(j - i) := by ring
        have : NeZero (j - i) := ⟨hji0⟩
        rw [hneg, ZMod.val_neg_of_ne_zero (j - i)]
        have hlt : (j - i).val < 2 * s := ZMod.val_lt _
        omega
      omega

/-- The crown graph `K_{m,m} - M` on `Bool × Fin m` (`m = 4` is `Q_3`, `m = 5` is `K_{5,5} - M`). -/
def crownGraph (m : ℕ) : SimpleGraph (Bool × Fin m) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma crownGraph_two_neighbors {m : ℕ} (hm : 3 ≤ m) (x : Bool × Fin m) :
    ∃ y₁ y₂ : Bool × Fin m, y₁ ≠ y₂ ∧ (crownGraph m).Adj x y₁ ∧ (crownGraph m).Adj x y₂ := by
  have hcard : 2 ≤ (Finset.univ.erase x.2 : Finset (Fin m)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase x.2).card)
  refine ⟨(!x.1, j₁), (!x.1, j₂), ?_, ?_, ?_⟩
  · intro h; exact hne (congrArg Prod.snd h)
  · exact ⟨by simp, (Finset.mem_erase.mp hj₁).1.symm⟩
  · exact ⟨by simp, (Finset.mem_erase.mp hj₂).1.symm⟩

lemma crownGraph_dist_cases {m : ℕ} (hm : 3 ≤ m) (x y : Bool × Fin m) :
    (y = (!x.1, x.2) → (crownGraph m).edist x y = 3) ∧
      (y ≠ (!x.1, x.2) → (crownGraph m).edist x y ≤ 2) := by
  constructor
  · intro hy
    apply le_antisymm
    · subst hy
      have hcard : 2 ≤ (Finset.univ.erase x.2 : Finset (Fin m)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j, hj, k, hk, hjk⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase x.2).card)
      have hjx : x.2 ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hkx : k ≠ x.2 := (Finset.mem_erase.mp hk).1
      have h1 : (crownGraph m).Adj x (!x.1, j) := ⟨by simp, hjx⟩
      have h2 : (crownGraph m).Adj (!x.1, j) (x.1, k) := ⟨by simp, hjk⟩
      have h3 : (crownGraph m).Adj (x.1, k) (!x.1, x.2) := ⟨by simp, hkx⟩
      calc (crownGraph m).edist x (!x.1, x.2)
          ≤ ((Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).length : ℕ∞) :=
            (crownGraph m).edist_le _
        _ = 3 := by simp
    · rw [SimpleGraph.edist_eq_sInf]
      apply le_sInf
      rintro _ ⟨p, rfl⟩
      have hpar : ∀ {a b : Bool × Fin m} (q : (crownGraph m).Walk a b),
          (a.1 ≠ b.1 ↔ Odd q.length) := by
        intro a b q
        induction q with
        | nil => simp
        | @cons a b c hab q ih =>
            have hab1 : a.1 ≠ b.1 := hab.1
            cases ha : a.1 <;> cases hb : b.1 <;> cases hc : c.1 <;>
              simp_all [Nat.odd_iff] <;> omega
      have hodd : Odd p.length := (hpar p).mp (by rw [hy]; simp)
      rcases hodd with ⟨r, hr⟩
      cases r with
      | zero =>
          have hp1 : p.length = 1 := by omega
          cases p with
          | nil => simp at hp1
          | cons hab q =>
              cases q with
              | nil => exact (hab.2 (congrArg Prod.snd hy).symm).elim
              | cons _ _ => simp at hp1
      | succ r =>
          have h3 : 3 ≤ p.length := by omega
          simpa using (Nat.cast_le (α := ℕ∞)).mpr h3
  · intro hne
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hside : x.1 = y.1
      · have hidx : x.2 ≠ y.2 := fun h => hxy (Prod.ext hside h)
        have hcard : 1 ≤ ((Finset.univ.erase x.2).erase y.2 : Finset (Fin m)).card := by
          have h1 : (Finset.univ.erase x.2 : Finset (Fin m)).card = m - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          have hmem : y.2 ∈ Finset.univ.erase x.2 :=
            Finset.mem_erase.mpr ⟨hidx.symm, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hmem, h1]
          omega
        obtain ⟨k, hk⟩ :=
          Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase x.2).erase y.2).card)
        have hky : k ≠ y.2 := (Finset.mem_erase.mp hk).1
        have hkx : k ≠ x.2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have h1 : (crownGraph m).Adj x (!x.1, k) := ⟨by simp, hkx.symm⟩
        have h2 : (crownGraph m).Adj (!x.1, k) y := ⟨by rw [← hside]; simp, hky⟩
        calc (crownGraph m).edist x y
            ≤ ((Walk.cons h1 (Walk.cons h2 Walk.nil)).length : ℕ∞) := (crownGraph m).edist_le _
          _ = 2 := by simp
      · have hidx : x.2 ≠ y.2 := by
          intro h
          apply hne
          apply Prod.ext
          · cases hx : x.1 <;> cases hy : y.1 <;> simp_all
          · exact h.symm
        have h1 : (crownGraph m).Adj x y := ⟨hside, hidx⟩
        exact (edist_le_one_of_adj h1).trans (by norm_num)

lemma crownGraph_connected {m : ℕ} (hm : 3 ≤ m) : (crownGraph m).Connected := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun x y => ?_⟩
  have hfin : (crownGraph m).edist x y ≠ ⊤ := by
    by_cases h : y = (!x.1, x.2)
    · rw [(crownGraph_dist_cases hm x y).1 h]; simp
    · exact ne_top_of_le_ne_top (by simp) ((crownGraph_dist_cases hm x y).2 h)
  exact SimpleGraph.edist_ne_top_iff_reachable.mp hfin

lemma crownGraph_two_connected {m : ℕ} (hm : 4 ≤ m) (x : Bool × Fin m) :
    ((crownGraph m).induce ({x}ᶜ : Set (Bool × Fin m))).Connected := by
  have hcard_x : 1 ≤ (Finset.univ.erase x.2 : Finset (Fin m)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase x.2).card)
  have hj₀x : j₀ ≠ x.2 := (Finset.mem_erase.mp hj₀).1
  have : Nonempty ↥({x}ᶜ : Set (Bool × Fin m)) :=
    ⟨⟨(x.1, j₀), fun h => hj₀x (congrArg Prod.snd h)⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl _
  · by_cases hside : u.1 = v.1
    · set S : Finset (Fin m) := Finset.univ \ {u.2, v.2, x.2}
      have hScard : 1 ≤ S.card := by
        have h3 : ({u.2, v.2, x.2} : Finset (Fin m)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_le_two) 1)
        have hle := Finset.le_card_sdiff {u.2, v.2, x.2} (Finset.univ : Finset (Fin m))
        rw [Finset.card_univ, Fintype.card_fin] at hle
        have hSdef : S = Finset.univ \ {u.2, v.2, x.2} := rfl
        rw [hSdef]
        omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hk_not : k ∉ ({u.2, v.2, x.2} : Finset (Fin m)) := (Finset.mem_sdiff.mp hk).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
      obtain ⟨hku, hkv, hkx⟩ := hk_not
      have hne_x : (!u.1, k) ≠ x := fun h => hkx (congrArg Prod.snd h)
      have h1 : ((crownGraph m).induce ({x}ᶜ : Set (Bool × Fin m))).Adj
          ⟨u, hu⟩ ⟨(!u.1, k), hne_x⟩ :=
        ⟨by simp, Ne.symm hku⟩
      have h2 : ((crownGraph m).induce ({x}ᶜ : Set (Bool × Fin m))).Adj
          ⟨(!u.1, k), hne_x⟩ ⟨v, hv⟩ :=
        ⟨by simp [hside], hkv⟩
      exact h1.reachable.trans h2.reachable
    · by_cases hidx : u.2 ≠ v.2
      · exact (show ((crownGraph m).induce ({x}ᶜ : Set (Bool × Fin m))).Adj ⟨u, hu⟩ ⟨v, hv⟩ from
          ⟨hside, hidx⟩).reachable
      · push Not at hidx
        set S : Finset (Fin m) := Finset.univ \ {u.2, x.2}
        have hScard : 2 ≤ S.card := by
          have h2 : ({u.2, x.2} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
          have hle := Finset.le_card_sdiff {u.2, x.2} (Finset.univ : Finset (Fin m))
          rw [Finset.card_univ, Fintype.card_fin] at hle
          have hSdef : S = Finset.univ \ {u.2, x.2} := rfl
          rw [hSdef]
          omega
        obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        have hj_not := (Finset.mem_sdiff.mp hj).2
        have hk_not := (Finset.mem_sdiff.mp hk).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not hk_not
        have hjx : (!u.1, j) ≠ x := fun h => hj_not.2 (congrArg Prod.snd h)
        have hkx : (u.1, k) ≠ x := fun h => hk_not.2 (congrArg Prod.snd h)
        have h1 : ((crownGraph m).induce ({x}ᶜ : Set (Bool × Fin m))).Adj
            ⟨u, hu⟩ ⟨(!u.1, j), hjx⟩ :=
          ⟨by simp, Ne.symm hj_not.1⟩
        have h2 : ((crownGraph m).induce ({x}ᶜ : Set (Bool × Fin m))).Adj
            ⟨(!u.1, j), hjx⟩ ⟨(u.1, k), hkx⟩ :=
          ⟨by simp, hjk⟩
        have h3 : ((crownGraph m).induce ({x}ᶜ : Set (Bool × Fin m))).Adj
            ⟨(u.1, k), hkx⟩ ⟨v, hv⟩ :=
          ⟨hside, show k ≠ v.2 from hidx ▸ hk_not.1⟩
        exact h1.reachable.trans (h2.reachable.trans h3.reachable)

/-- The cocktail party graph `K_{2,…,2}` on `Fin k × Bool` (`k ≥ 2`). -/
def cocktailGraph (k : ℕ) : SimpleGraph (Fin k × Bool) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

lemma cocktailGraph_two_neighbors {k : ℕ} (hk : 2 ≤ k) (x : Fin k × Bool) :
    ∃ y₁ y₂ : Fin k × Bool, y₁ ≠ y₂ ∧ (cocktailGraph k).Adj x y₁ ∧ (cocktailGraph k).Adj x y₂ := by
  have hcard : 1 ≤ (Finset.univ.erase x.1 : Finset (Fin k)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase x.1).card)
  have hjx : x.1 ≠ j := (Finset.mem_erase.mp hj).1.symm
  exact ⟨(j, false), (j, true), by simp, hjx, hjx⟩

end BaseGraphs

/-! ### 4. Unified `HasAntipodalC6` interface for `C_6`, `Q_3`, and `K_{5,5} - M` -/

section AntipodalC6

/-- A base graph `H` satisfies `HasAntipodalC6` if it is connected, 2-connected, every vertex
has a unique antipode at distance `3` (all other vertices at distance `≤ 2`), and `H` contains
an induced 6-cycle `c : ZMod 6 → β` whose opposite vertices `c i` and `c (i + 3)` are antipodes. -/
def HasAntipodalC6 {β : Type*} (H : SimpleGraph β) : Prop :=
  H.Connected ∧
  (∀ b : β, (H.induce ({b}ᶜ : Set β)).Connected) ∧
  ∃ (antipode : β → β) (cycle : ZMod 6 → β),
    (∀ b : β, H.dist b (antipode b) = 3) ∧
    (∀ b b' : β, b' ≠ antipode b → H.dist b b' ≤ 2) ∧
    Function.Injective cycle ∧
    (∀ i j : ZMod 6, H.Adj (cycle i) (cycle j) ↔ (cycleGraph 6).Adj i j) ∧
    (∀ i : ZMod 6, antipode (cycle i) = cycle (i + 3))

lemma cycleGraph_six_hasAntipodalC6 : HasAntipodalC6 (cycleGraph 6) :=
  ⟨cycleGraph_connected (by omega),
   cycleGraph_two_connected (by omega),
   fun i => i + 3, id,
   fun i => (cycleGraph_even_antipode (s := 3) (by omega) i).1,
   fun i j hj => (cycleGraph_even_antipode (s := 3) (by omega) i).2 j hj,
   Function.injective_id,
   fun _ _ => Iff.rfl,
   fun _ => rfl⟩

lemma crownGraph_hasAntipodalC6 {m : ℕ} (hm : 4 ≤ m) : HasAntipodalC6 (crownGraph m) := by
  let g : ZMod 6 → Bool × Fin 3 := fun i =>
    match i.val with
    | 0 => (false, 0)
    | 1 => (true, 1)
    | 2 => (false, 2)
    | 3 => (true, 0)
    | 4 => (false, 1)
    | _ => (true, 2)
  have hg_inj : Function.Injective g := by decide
  have hg_adj : ∀ i j : ZMod 6,
      ((g i).1 ≠ (g j).1 ∧ (g i).2 ≠ (g j).2) ↔ (cycleGraph 6).Adj i j := by
    intro i j
    change ((g i).1 ≠ (g j).1 ∧ (g i).2 ≠ (g j).2) ↔ i ≠ j ∧ (j = i + 1 ∨ i = j + 1)
    revert i j
    decide
  have hg_anti : ∀ i : ZMod 6, (!(g i).1, (g i).2) = g (i + 3) := by decide
  let emb : Bool × Fin 3 → Bool × Fin m := fun p => (p.1, Fin.castLE (by omega) p.2)
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    obtain ⟨h1, h2⟩ := Prod.mk.inj hab
    exact Prod.ext h1 (Fin.castLE_injective (by omega) h2)
  refine ⟨crownGraph_connected (by omega), crownGraph_two_connected hm,
    fun x => (!x.1, x.2), fun i => emb (g i), ?_, ?_, hemb_inj.comp hg_inj, ?_, ?_⟩
  · intro x
    have h := (crownGraph_dist_cases (by omega) x (!x.1, x.2)).1 rfl
    simp [SimpleGraph.dist, h]
  · intro x y hy
    have h := (crownGraph_dist_cases (by omega) x y).2 hy
    have hconn := crownGraph_connected (m := m) (by omega)
    rw [← (hconn.preconnected x y).coe_dist_eq_edist] at h
    exact_mod_cast h
  · intro i j
    rw [← hg_adj i j]
    exact and_congr_right fun _ => (Fin.castLE_injective (by omega)).ne_iff
  · intro i
    show emb (!(g i).1, (g i).2) = emb (g (i + 3))
    rw [hg_anti i]

end AntipodalC6

/-! ### 5. Complete extremal classification predicate and `δ(G) ≥ 2` corollary -/

section ExtremalPredicate

/-- The complete classification of finite connected graphs `G` with `rad(G) = s ≥ 2` and
`largestInducedTreeSize G = 2 * s - 1`:
- `s = 2`: pure clique blowup of a cocktail party graph `K_{2,…,2}` (`k ≥ 2`);
- `s = 3`: pure clique blowup of `C_6`, `Q_3` (`crownGraph 4`), or `K_{5,5} - M` (`crownGraph 5`);
- `s ≥ 4`: pure clique blowup of `C_{2s}`. -/
def IsExtremalGraph {α : Type*} (s : ℕ) (G : SimpleGraph α) : Prop :=
  match s with
  | 2 => ∃ k : ℕ, 2 ≤ k ∧ IsCliqueBlowup G (cocktailGraph k)
  | 3 => IsCliqueBlowup G (cycleGraph 6) ∨
         IsCliqueBlowup G (crownGraph 4) ∨
         IsCliqueBlowup G (crownGraph 5)
  | s => 4 ≤ s ∧ IsCliqueBlowup G (cycleGraph (2 * s))

/-- Every extremal graph (`s ≥ 2`) has minimum degree at least `2`. -/
lemma IsExtremalGraph.minDegree_ge_two {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} [DecidableRel G.Adj] {s : ℕ} (hs : 2 ≤ s)
    (hext : IsExtremalGraph s G) :
    2 ≤ G.minDegree := by
  match s with
  | 0 => omega
  | 1 => omega
  | 2 =>
      obtain ⟨k, hk, hblow⟩ := hext
      exact hblow.minDegree_ge_two (cocktailGraph_two_neighbors hk)
  | 3 =>
      rcases hext with hblow | hblow | hblow
      · exact hblow.minDegree_ge_two (cycleGraph_two_neighbors (by omega))
      · exact hblow.minDegree_ge_two (crownGraph_two_neighbors (by omega))
      · exact hblow.minDegree_ge_two (crownGraph_two_neighbors (by omega))
  | n + 4 =>
      obtain ⟨_, hblow⟩ := hext
      exact hblow.minDegree_ge_two (cycleGraph_two_neighbors (by omega))

end ExtremalPredicate

end WrittenOnTheWallII.GraphConjecture84
