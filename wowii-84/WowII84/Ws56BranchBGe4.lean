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
# Branch B elimination for `s ≥ 4` in Written on the Wall II - Conjecture 84

This file proves `extremal_branchB_ge4_impossible`: if `G` is a finite connected graph with
`rad(G) = s ≥ 4` and `largestInducedTreeSize G = 2 * s - 1`, and `D` is a minimum connected
dominating set of `G`, then `G.induce D` cannot satisfy `IsExtremalGraph (s - 1)`.

The proof splits into two unified geometric constructions:
1. `branchB_s4_impossible_of_hasAntipodalC6` (`s = 4`): uniformly eliminates clique blowups of
   `C_6`, `Q_3` (`crownGraph 4`), and `K_{5,5} - M` (`crownGraph 5`) via `HasAntipodalC6`,
   producing an induced 8-vertex tree.
2. `branchB_ge5_impossible` (`s ≥ 5`): eliminates clique blowups of `C_{2(s-1)}` by producing an
   induced `2 * s`-vertex tree from an induced `P_{2s-3}` in `D` plus three pairwise non-adjacent
   pendants outside `D`.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture84

open SimpleGraph

/-! ### 1. Shared metric and clique-blowup witness helpers -/

section Helpers

variable {α β : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- Triangle inequality for `Nat`-valued distance in a connected graph. -/
lemma branchB_dist_triangle_of_connected {G : SimpleGraph α} (hG : G.Connected) (a b c : α) :
    G.dist a c ≤ G.dist a b + G.dist b c := by
  have h := G.edist_triangle (u := a) (v := b) (w := c)
  rw [← (hG.preconnected a c).coe_dist_eq_edist,
      ← (hG.preconnected a b).coe_dist_eq_edist,
      ← (hG.preconnected b c).coe_dist_eq_edist] at h
  exact_mod_cast h

omit [Fintype α] [DecidableEq α] in
/-- Distance in `G` is at most distance in a connected induced subgraph. -/
lemma dist_le_induce_dist {G : SimpleGraph α} {S : Set α}
    (hG : G.Connected) (hS : (G.induce S).Connected) (u v : S) :
    G.dist u.1 v.1 ≤ (G.induce S).dist u v := by
  have h := edist_le_induce_edist (G := G) u v
  rw [← (hG.preconnected u.1 v.1).coe_dist_eq_edist,
      ← (hS.preconnected u v).coe_dist_eq_edist] at h
  exact_mod_cast h

omit [Fintype α] [DecidableEq α] in
/-- If `G.dist a x + 1 < G.dist a y`, then `x` and `y` are distinct and non-adjacent. -/
lemma ne_and_not_adj_of_dist_add_one_lt {G : SimpleGraph α} (hG : G.Connected)
    {a x y : α} (h : G.dist a x + 1 < G.dist a y) :
    x ≠ y ∧ ¬ G.Adj x y := by
  refine ⟨?_, ?_⟩
  · rintro rfl; omega
  · intro hxy
    have htri := branchB_dist_triangle_of_connected hG a x y
    rw [dist_eq_one_of_adj hxy] at htri
    omega

omit [Fintype α] in
/-- In a minimum CDS whose induced subgraph is a clique blowup of a connected, 2-connected base
graph `H`, every vertex of `D` has a private neighbor outside `D`. -/
lemma cliqueBlowup_exists_private_neighbor {G : SimpleGraph α} {H : SimpleGraph β}
    {D : Finset α} (hD : IsMinCDS G D)
    {f : ↥(D : Set α) → β} (hsurj : Function.Surjective f)
    (hfadj : ∀ u v : ↥(D : Set α), (G.induce (D : Set α)).Adj u v ↔
      u ≠ v ∧ (f u = f v ∨ H.Adj (f u) (f v)))
    (hHconn : H.Connected)
    (hH2 : ∀ b : β, (H.induce ({b}ᶜ : Set β)).Connected)
    (v : ↥(D : Set α)) :
    ∃ y ∉ D, ∀ d ∈ D, G.Adj y d ↔ d = v.1 := by
  obtain ⟨⟨b', hb'⟩⟩ := (hH2 (f v)).nonempty
  obtain ⟨u, hfu⟩ := hsurj b'
  have huv : u.1 ≠ v.1 := fun h =>
    hb' (Set.mem_singleton_iff.mpr (hfu.symm.trans (congrArg f (Subtype.ext h))))
  have hcard : 2 ≤ D.card := by
    have hsub : ({u.1, v.1} : Finset α) ⊆ D := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact u.2
      · exact v.2
    calc 2 = ({u.1, v.1} : Finset α).card := (Finset.card_pair huv).symm
      _ ≤ D.card := Finset.card_le_card hsub
  have hconn : (G.induce ((D.erase v.1 : Finset α) : Set α)).Connected :=
    (connected_induce_erase_iff v.2).mpr (cliqueBlowup_not_cut hsurj hfadj hHconn hH2 v)
  exact hD.exists_private_neighbor hcard v.2 hconn

/-- In a minimum CDS whose induced subgraph is a clique blowup of `H`, if every bag other than `a`
lies at `H`-distance `≤ s - 2` from `f v` (and all bags lie at `H`-distance `≤ s - 1`), then any
vertex at `G`-distance `≥ s` from `v` lies outside `D`, has at least one neighbor in bag `a`,
and has all its `D`-neighbors in bag `a`. -/
lemma cliqueBlowup_exists_antipodal_witness {G : SimpleGraph α} {H : SimpleGraph β}
    {s : ℕ} (hs : 3 ≤ s) (hG : G.Connected) (hrad : G.radius.toNat = s)
    {D : Finset α} (hD : IsMinCDS G D)
    {f : ↥(D : Set α) → β} (hsurj : Function.Surjective f)
    (hfadj : ∀ u v : ↥(D : Set α), (G.induce (D : Set α)).Adj u v ↔
      u ≠ v ∧ (f u = f v ∨ H.Adj (f u) (f v)))
    (v : ↥(D : Set α)) (a : β)
    (hdist_le : ∀ b : β, H.dist (f v) b ≤ s - 1)
    (hdist_ne : ∀ b : β, b ≠ a → H.dist (f v) b ≤ s - 2) :
    ∃ z ∉ D, s ≤ G.dist v.1 z ∧
      (∃ w : ↥(D : Set α), f w = a ∧ G.Adj z w.1) ∧
      ∀ w : ↥(D : Set α), G.Adj z w.1 → f w = a := by
  obtain ⟨z, hz_dist⟩ := exists_dist_ge_radius hG v.1
  rw [hrad] at hz_dist
  have hD_dist_le : ∀ w : ↥(D : Set α), (G.induce (D : Set α)).dist v w ≤ s - 1 := by
    intro w
    by_cases hfw : f v = f w
    · by_cases hvw : v = w
      · subst hvw; simp
      · have hadj : (G.induce (D : Set α)).Adj v w := (hfadj v w).mpr ⟨hvw, Or.inl hfw⟩
        rw [dist_eq_one_of_adj hadj]
        omega
    · rw [cliqueBlowup_dist_eq hsurj hfadj hfw]
      exact hdist_le (f w)
  have hD_dist_ne : ∀ w : ↥(D : Set α), f w ≠ a → (G.induce (D : Set α)).dist v w ≤ s - 2 := by
    intro w hne
    by_cases hfw : f v = f w
    · by_cases hvw : v = w
      · subst hvw; simp
      · have hadj : (G.induce (D : Set α)).Adj v w := (hfadj v w).mpr ⟨hvw, Or.inl hfw⟩
        rw [dist_eq_one_of_adj hadj]
        omega
    · rw [cliqueBlowup_dist_eq hsurj hfadj hfw]
      exact hdist_ne (f w) hne
  have hz_notD : z ∉ D := by
    intro hzD
    have hle : G.dist v.1 z ≤ s - 1 :=
      (dist_le_induce_dist hG hD.1.2.1 v ⟨z, hzD⟩).trans (hD_dist_le ⟨z, hzD⟩)
    omega
  have hz_bag : ∀ w : ↥(D : Set α), G.Adj z w.1 → f w = a := by
    intro w hzw
    by_contra hne
    have h1 := (dist_le_induce_dist hG hD.1.2.1 v w).trans (hD_dist_ne w hne)
    have htri := branchB_dist_triangle_of_connected hG v.1 w.1 z
    rw [dist_eq_one_of_adj hzw.symm] at htri
    omega
  have hz_exists : ∃ w : ↥(D : Set α), f w = a ∧ G.Adj z w.1 := by
    rcases hD.1.2.2 z with hzD | ⟨d, hdD, hzd⟩
    · exact (hz_notD hzD).elim
    · exact ⟨⟨d, hdD⟩, hz_bag ⟨d, hdD⟩ hzd, hzd⟩
  exact ⟨z, hz_notD, hz_dist, hz_exists, hz_bag⟩

end Helpers

/-! ### 2. Unified `s = 4` elimination via `HasAntipodalC6` -/

section BranchBS4

/-- Unified Branch B elimination for `s = 4`: if `G.induce D` is a clique blowup of any base graph
satisfying `HasAntipodalC6` (covering `C_6`, `Q_3`, and `K_{5,5} - M`), then `G` contains an
induced 8-vertex tree, contradicting `largestInducedTreeSize G = 7`. -/
lemma branchB_s4_impossible_of_hasAntipodalC6 {α β : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : G.Connected) (hrad : G.radius.toNat = 4)
    (htree : largestInducedTreeSize G = 7)
    {D : Finset α} (hD : IsMinCDS G D)
    (hblow : IsCliqueBlowup (G.induce (D : Set α)) H)
    (hH : HasAntipodalC6 H) :
    False := by
  obtain ⟨f, hsurj, hfadj⟩ := hblow
  obtain ⟨hHconn, hH2, antipode, c, hdist3, hdist2, hc_inj, hc_adj, hc_anti⟩ := hH
  have hdist_le : ∀ x y : β, H.dist x y ≤ 3 := by
    intro x y
    by_cases h : y = antipode x
    · rw [h, hdist3]
    · exact (hdist2 x y h).trans (by omega)
  obtain ⟨b₀, hb₀⟩ := hsurj (c 0)
  obtain ⟨b₄, hb₄⟩ := hsurj (c 4)
  obtain ⟨b₅, hb₅⟩ := hsurj (c 5)
  obtain ⟨y₀, hy₀_notD, hy₀_adj⟩ :=
    cliqueBlowup_exists_private_neighbor hD hsurj hfadj hHconn hH2 b₀
  obtain ⟨y₄, hy₄_notD, hy₄_adj⟩ :=
    cliqueBlowup_exists_private_neighbor hD hsurj hfadj hHconn hH2 b₄
  obtain ⟨z₀, hz₀_notD, hz₀_dist, ⟨b₃, hb₃, hz₀b₃⟩, hz₀_bag⟩ :=
    cliqueBlowup_exists_antipodal_witness (by omega) hG hrad hD hsurj hfadj b₀ (c 3)
      (fun b => hdist_le (f b₀) b)
      (fun b hb => hdist2 (f b₀) b (by rw [hb₀, hc_anti]; exact hb))
  obtain ⟨z₄, hz₄_notD, hz₄_dist, ⟨b₁, hb₁, hz₄b₁⟩, hz₄_bag⟩ :=
    cliqueBlowup_exists_antipodal_witness (by omega) hG hrad hD hsurj hfadj b₄ (c 1)
      (fun b => hdist_le (f b₄) b)
      (fun b hb => hdist2 (f b₄) b (by
        rw [hb₄, hc_anti]
        have h43 : (4 : ZMod 6) + 3 = 1 := by decide
        rw [h43]
        exact hb))
  obtain ⟨z₅, hz₅_notD, hz₅_dist, ⟨b₂, hb₂, hz₅b₂⟩, hz₅_bag⟩ :=
    cliqueBlowup_exists_antipodal_witness (by omega) hG hrad hD hsurj hfadj b₅ (c 2)
      (fun b => hdist_le (f b₅) b)
      (fun b hb => hdist2 (f b₅) b (by
        rw [hb₅, hc_anti]
        have h53 : (5 : ZMod 6) + 3 = 2 := by decide
        rw [h53]
        exact hb))
  let b : ZMod 6 → ↥(D : Set α)
    | ⟨0, _⟩ => b₀
    | ⟨1, _⟩ => b₁
    | ⟨2, _⟩ => b₂
    | ⟨3, _⟩ => b₃
    | ⟨4, _⟩ => b₄
    | ⟨5, _⟩ => b₅
  have hb_bag : ∀ i : ZMod 6, f (b i) = c i := by
    intro i
    fin_cases i <;> assumption
  have hb_inj : Function.Injective (fun i : ZMod 6 => (b i).1) := by
    intro i j h
    have hf_eq : f (b i) = f (b j) := congrArg f (Subtype.ext h)
    rw [hb_bag i, hb_bag j] at hf_eq
    exact hc_inj hf_eq
  have hb_adj : ∀ i j : ZMod 6,
      G.Adj (b i).1 (b j).1 ↔ i ≠ j ∧ (j = i + 1 ∨ i = j + 1) := by
    intro i j
    change (G.induce (D : Set α)).Adj (b i) (b j) ↔ (cycleGraph 6).Adj i j
    rw [hfadj, hb_bag i, hb_bag j, hc_adj i j]
    constructor
    · rintro ⟨hne, hfeq | hadj⟩
      · exact (hne (congrArg b (hc_inj hfeq))).elim
      · exact hadj
    · intro hadj
      exact ⟨fun h => hadj.1 (hb_inj (congrArg Subtype.val h)), Or.inr hadj⟩
  have hy₀_b₀ : G.Adj y₀ b₀.1 := (hy₀_adj b₀.1 b₀.2).mpr rfl
  have hy₄_b₄ : G.Adj y₄ b₄.1 := (hy₄_adj b₄.1 b₄.2).mpr rfl
  have hz₀_b : ∀ i : ZMod 6, G.Adj z₀ (b i).1 → i = 3 := fun i h =>
    hc_inj ((hb_bag i).symm.trans (hz₀_bag (b i) h))
  have hz₄_b : ∀ i : ZMod 6, G.Adj z₄ (b i).1 → i = 1 := fun i h =>
    hc_inj ((hb_bag i).symm.trans (hz₄_bag (b i) h))
  have hz₅_b : ∀ i : ZMod 6, G.Adj z₅ (b i).1 → i = 2 := fun i h =>
    hc_inj ((hb_bag i).symm.trans (hz₅_bag (b i) h))
  -- Any 5 consecutive vertices `b k₀, b (k₀ + 1), ..., b (k₀ + 4)` form an induced 5-vertex tree.
  have hP5_adj : ∀ i j : Fin 5, j.val < i.val →
      (((i.val : ZMod 6) ≠ (j.val : ZMod 6) ∧
        ((j.val : ZMod 6) = (i.val : ZMod 6) + 1 ∨ (i.val : ZMod 6) = (j.val : ZMod 6) + 1)) ↔
        i.val = j.val + 1) := by
    decide
  have hP5 : ∀ k₀ : ZMod 6,
      let S : Finset α :=
        Finset.univ.image (fun i : Fin 5 => (b (k₀ + (i.val : ZMod 6))).1)
      S.card = 5 ∧ (G.induce (S : Set α)).IsTree := by
    intro k₀
    let g : Fin 5 → α := fun i => (b (k₀ + (i.val : ZMod 6))).1
    let p : Fin 5 → Fin 5 := fun i => ⟨i.val - 1, by omega⟩
    have hginj : Function.Injective g := by
      intro i j hij
      have hk : k₀ + (i.val : ZMod 6) = k₀ + (j.val : ZMod 6) := hb_inj hij
      have hmod : (i.val : ZMod 6) = (j.val : ZMod 6) := add_left_cancel hk
      have hv := congrArg ZMod.val hmod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hv
      exact Fin.ext hv
    have hgadj : ∀ i j : Fin 5, j.val < i.val → (G.Adj (g i) (g j) ↔ i.val = j.val + 1) := by
      intro i j hlt
      dsimp [g]
      rw [hb_adj]
      have hshift :
          (k₀ + (i.val : ZMod 6) ≠ k₀ + (j.val : ZMod 6) ∧
            (k₀ + (j.val : ZMod 6) = k₀ + (i.val : ZMod 6) + 1 ∨
             k₀ + (i.val : ZMod 6) = k₀ + (j.val : ZMod 6) + 1)) ↔
          ((i.val : ZMod 6) ≠ (j.val : ZMod 6) ∧
            ((j.val : ZMod 6) = (i.val : ZMod 6) + 1 ∨
             (i.val : ZMod 6) = (j.val : ZMod 6) + 1)) := by
        constructor
        · rintro ⟨hne, h1 | h2⟩
          · refine ⟨fun h => hne (by rw [h]), Or.inl ?_⟩
            linear_combination h1
          · refine ⟨fun h => hne (by rw [h]), Or.inr ?_⟩
            linear_combination h2
        · rintro ⟨hne, h1 | h2⟩
          · refine ⟨fun h => hne (add_left_cancel h), Or.inl ?_⟩
            linear_combination h1
          · refine ⟨fun h => hne (add_left_cancel h), Or.inr ?_⟩
            linear_combination h2
      rw [hshift]
      exact hP5_adj i j hlt
    exact isTree_image_of_parent (by omega) g p hginj
      (fun i hi => by dsimp [p]; omega)
      (fun i hi => (hgadj i (p i) (by dsimp [p]; omega)).mpr (by dsimp [p]; omega))
      (fun i j hlt hadj => Fin.ext (by
        have hstep := (hgadj i j hlt).mp hadj
        dsimp [p]; omega))
  by_cases hy₀y₄ : G.Adj y₀ y₄
  · -- Case 2: `G.Adj y₀ y₄`; extend `P_5 = {b 3, b 4, b 5, b 0, b 1}` by `{z₄, z₀, y₀}`.
    have hy₀_z₀ : y₀ ≠ z₀ ∧ ¬ G.Adj y₀ z₀ := by
      apply ne_and_not_adj_of_dist_add_one_lt hG (a := b₀.1)
      rw [dist_eq_one_of_adj hy₀_b₀.symm]
      omega
    have hy₀_z₄ : y₀ ≠ z₄ ∧ ¬ G.Adj y₀ z₄ := by
      apply ne_and_not_adj_of_dist_add_one_lt hG (a := b₄.1)
      have htri := branchB_dist_triangle_of_connected hG b₄.1 y₄ y₀
      rw [dist_eq_one_of_adj hy₄_b₄.symm, dist_eq_one_of_adj hy₀y₄.symm] at htri
      omega
    have hz₀_z₄ : z₀ ≠ z₄ ∧ ¬ G.Adj z₀ z₄ := by
      apply ne_and_not_adj_of_dist_add_one_lt hG (a := b₄.1)
      have hb₄b₃ : G.Adj b₄.1 b₃.1 := (hb_adj 4 3).mpr (by decide)
      have htri := branchB_dist_triangle_of_connected hG b₄.1 b₃.1 z₀
      rw [dist_eq_one_of_adj hb₄b₃, dist_eq_one_of_adj hz₀b₃.symm] at htri
      omega
    set S : Finset α :=
      Finset.univ.image (fun i : Fin 5 => (b ((3 : ZMod 6) + (i.val : ZMod 6))).1)
    obtain ⟨hScard, hST⟩ := hP5 3
    have hS_sub : ∀ {v : α}, v ∈ S → v ∈ D := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
      exact (b _).2
    have hmem_b1 : b₁.1 ∈ S := Finset.mem_image.mpr ⟨⟨4, by omega⟩, Finset.mem_univ _, by
      dsimp only
      have : (3 : ZMod 6) + ((4 : ℕ) : ZMod 6) = 1 := by decide
      rw [this]⟩
    have hmem_b3 : b₃.1 ∈ S := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by
      dsimp only
      have : (3 : ZMod 6) + ((0 : ℕ) : ZMod 6) = 3 := by decide
      rw [this]⟩
    have hmem_b0 : b₀.1 ∈ S := Finset.mem_image.mpr ⟨⟨3, by omega⟩, Finset.mem_univ _, by
      dsimp only
      have : (3 : ZMod 6) + ((3 : ℕ) : ZMod 6) = 0 := by decide
      rw [this]⟩
    obtain ⟨hT8, hcard8⟩ := IsTree.induce_insert_three_indep_of_unique_adj hST
      (fun h => hz₄_notD (hS_sub h))
      (fun h => hz₀_notD (hS_sub h))
      (fun h => hy₀_notD (hS_sub h))
      hz₀_z₄.1.symm hy₀_z₄.1.symm hy₀_z₀.1.symm
      (fun h => hz₀_z₄.2 h.symm) (fun h => hy₀_z₄.2 h.symm) (fun h => hy₀_z₀.2 h.symm)
      hmem_b1 hz₄b₁ (fun v hv hadj => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
        have hk := hz₄_b _ hadj
        rw [hk])
      hmem_b3 hz₀b₃ (fun v hv hadj => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
        have hk := hz₀_b _ hadj
        rw [hk])
      hmem_b0 hy₀_b₀ (fun v hv hadj => (hy₀_adj v (hS_sub hv)).mp hadj)
    have h8 := card_le_largestInducedTreeSize hT8
    omega
  · -- Case 1: `¬ G.Adj y₀ y₄`; extend `P_5 = {b 2, b 3, b 4, b 5, b 0}` by `{y₀, y₄, z₅}`.
    have hy₀_ne_y₄ : y₀ ≠ y₄ := by
      intro h
      have h04 : (0 : ZMod 6) = 4 := hb_inj ((hy₄_adj b₀.1 b₀.2).mp (h ▸ hy₀_b₀))
      exact absurd h04 (by decide)
    have hy₀_z₅ : y₀ ≠ z₅ ∧ ¬ G.Adj y₀ z₅ := by
      apply ne_and_not_adj_of_dist_add_one_lt hG (a := b₅.1)
      have hb₅b₀ : G.Adj b₅.1 b₀.1 := (hb_adj 5 0).mpr (by decide)
      have htri := branchB_dist_triangle_of_connected hG b₅.1 b₀.1 y₀
      rw [dist_eq_one_of_adj hb₅b₀, dist_eq_one_of_adj hy₀_b₀.symm] at htri
      omega
    have hy₄_z₅ : y₄ ≠ z₅ ∧ ¬ G.Adj y₄ z₅ := by
      apply ne_and_not_adj_of_dist_add_one_lt hG (a := b₅.1)
      have hb₅b₄ : G.Adj b₅.1 b₄.1 := (hb_adj 5 4).mpr (by decide)
      have htri := branchB_dist_triangle_of_connected hG b₅.1 b₄.1 y₄
      rw [dist_eq_one_of_adj hb₅b₄, dist_eq_one_of_adj hy₄_b₄.symm] at htri
      omega
    set S : Finset α :=
      Finset.univ.image (fun i : Fin 5 => (b ((2 : ZMod 6) + (i.val : ZMod 6))).1)
    obtain ⟨hScard, hST⟩ := hP5 2
    have hS_sub : ∀ {v : α}, v ∈ S → v ∈ D := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
      exact (b _).2
    have hmem_b0 : b₀.1 ∈ S := Finset.mem_image.mpr ⟨⟨4, by omega⟩, Finset.mem_univ _, by
      dsimp only
      have : (2 : ZMod 6) + ((4 : ℕ) : ZMod 6) = 0 := by decide
      rw [this]⟩
    have hmem_b4 : b₄.1 ∈ S := Finset.mem_image.mpr ⟨⟨2, by omega⟩, Finset.mem_univ _, by
      dsimp only
      have : (2 : ZMod 6) + ((2 : ℕ) : ZMod 6) = 4 := by decide
      rw [this]⟩
    have hmem_b2 : b₂.1 ∈ S := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by
      dsimp only
      have : (2 : ZMod 6) + ((0 : ℕ) : ZMod 6) = 2 := by decide
      rw [this]⟩
    obtain ⟨hT8, hcard8⟩ := IsTree.induce_insert_three_indep_of_unique_adj hST
      (fun h => hy₀_notD (hS_sub h))
      (fun h => hy₄_notD (hS_sub h))
      (fun h => hz₅_notD (hS_sub h))
      hy₀_ne_y₄ hy₀_z₅.1 hy₄_z₅.1
      hy₀y₄ hy₀_z₅.2 hy₄_z₅.2
      hmem_b0 hy₀_b₀ (fun v hv hadj => (hy₀_adj v (hS_sub hv)).mp hadj)
      hmem_b4 hy₄_b₄ (fun v hv hadj => (hy₄_adj v (hS_sub hv)).mp hadj)
      hmem_b2 hz₅b₂ (fun v hv hadj => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
        have hk := hz₅_b _ hadj
        rw [hk])
    have h8 := card_le_largestInducedTreeSize hT8
    omega

end BranchBS4

/-! ### 3. General `s ≥ 5` elimination for blowups of `C_{2(s-1)}` -/

section BranchBGe5

/-- Branch B elimination for `s ≥ 5`: if `G.induce D` is a clique blowup of `C_{2(s-1)}`, then
`G` contains an induced `2 * s`-vertex tree, contradicting `largestInducedTreeSize G = 2 * s - 1`. -/
lemma branchB_ge5_impossible {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {s : ℕ} (hs : 5 ≤ s)
    (hG : G.Connected) (hrad : G.radius.toNat = s)
    (htree : largestInducedTreeSize G = 2 * s - 1)
    {D : Finset α} (hD : IsMinCDS G D)
    (hblow : IsCliqueBlowup (G.induce (D : Set α)) (cycleGraph (2 * (s - 1)))) :
    False := by
  set m : ℕ := s - 1 with hm_def
  have hm4 : 4 ≤ m := by omega
  have hs_eq : s = m + 1 := by omega
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨f, hsurj, hfadj⟩ := hblow
  have hCconn : (cycleGraph (2 * m)).Connected := cycleGraph_connected (by omega)
  have hC2 : ∀ i : ZMod (2 * m),
      ((cycleGraph (2 * m)).induce ({i}ᶜ : Set (ZMod (2 * m)))).Connected :=
    cycleGraph_two_connected (by omega)
  have hCdist_le : ∀ i j : ZMod (2 * m), (cycleGraph (2 * m)).dist i j ≤ s - 1 := by
    intro i j
    by_cases hj : j = i + (m : ZMod (2 * m))
    · rw [hj, (cycleGraph_even_antipode (by omega) i).1]
    · exact ((cycleGraph_even_antipode (by omega) i).2 j hj).trans (by omega)
  obtain ⟨b₀, hb₀⟩ := hsurj (0 : ZMod (2 * m))
  obtain ⟨b_end, hb_end⟩ := hsurj (-2 : ZMod (2 * m))
  obtain ⟨y₀, hy₀_notD, hy₀_adj⟩ :=
    cliqueBlowup_exists_private_neighbor hD hsurj hfadj hCconn hC2 b₀
  obtain ⟨z₀, hz₀_notD, hz₀_dist, ⟨b_m, hb_m, hz₀bm⟩, hz₀_bag⟩ :=
    cliqueBlowup_exists_antipodal_witness (by omega) hG hrad hD hsurj hfadj b₀ (m : ZMod (2 * m))
      (fun j => hCdist_le (f b₀) j)
      (fun j hj => by
        have hanti := (cycleGraph_even_antipode (by omega) (f b₀)).2 j (by
          rw [hb₀, zero_add]; exact hj)
        omega)
  obtain ⟨z₂, hz₂_notD, hz₂_dist, ⟨b_m2, hb_m2, hz₂bm2⟩, hz₂_bag⟩ :=
    cliqueBlowup_exists_antipodal_witness (by omega) hG hrad hD hsurj hfadj b_end
      ((m : ZMod (2 * m)) - 2)
      (fun j => hCdist_le (f b_end) j)
      (fun j hj => by
        have hanti := (cycleGraph_even_antipode (by omega) (f b_end)).2 j (by
          rw [hb_end]
          have : (-2 : ZMod (2 * m)) + (m : ZMod (2 * m)) = (m : ZMod (2 * m)) - 2 := by ring
          rw [this]
          exact hj)
        omega)
  -- Helper for evaluating small `ZMod (2 * m)` casts.
  have hcast_eq : ∀ a b : ℕ, a < 2 * m → b < 2 * m →
      (a : ZMod (2 * m)) = (b : ZMod (2 * m)) → a = b := by
    intro a b ha hb h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
    exact hv
  have hm_ne_0 : (m : ZMod (2 * m)) ≠ 0 := by
    intro h
    have := hcast_eq m 0 (by omega) (by omega) (by simpa using h)
    omega
  have hm2_cast : ((m - 2 : ℕ) : ZMod (2 * m)) = (m : ZMod (2 * m)) - 2 := by
    have hnat : (m - 2) + 2 = m := by omega
    have hsum : ((m - 2 : ℕ) : ZMod (2 * m)) + 2 = (m : ZMod (2 * m)) := by
      have := congrArg (fun n : ℕ => (n : ZMod (2 * m))) hnat
      simpa [Nat.cast_add] using this
    exact eq_sub_of_add_eq hsum
  have hm2_ne_0 : (m : ZMod (2 * m)) - 2 ≠ 0 := by
    rw [← hm2_cast]
    intro h
    have := hcast_eq (m - 2) 0 (by omega) (by omega) (by simpa using h)
    omega
  have hm2_ne_m : (m : ZMod (2 * m)) - 2 ≠ (m : ZMod (2 * m)) := by
    rw [← hm2_cast]
    intro h
    have := hcast_eq (m - 2) m (by omega) (by omega) h
    omega
  -- Choose one representative vertex in `D` per bag of `C_{2m}`, pinning bags `0`, `m`, `m - 2`.
  let b : ZMod (2 * m) → ↥(D : Set α) := fun i =>
    if i = 0 then b₀
    else if i = (m : ZMod (2 * m)) then b_m
    else if i = (m : ZMod (2 * m)) - 2 then b_m2
    else Classical.choose (hsurj i)
  have hb_bag : ∀ i : ZMod (2 * m), f (b i) = i := by
    intro i
    dsimp [b]
    split_ifs with h0 h1 h2
    · rw [h0, hb₀]
    · rw [h1, hb_m]
    · rw [h2, hb_m2]
    · exact Classical.choose_spec (hsurj i)
  have hb_0 : b 0 = b₀ := by simp [b]
  have hb_m_eq : b (m : ZMod (2 * m)) = b_m := by simp [b, hm_ne_0]
  have hb_m2_eq : b ((m : ZMod (2 * m)) - 2) = b_m2 := by simp [b, hm2_ne_0, hm2_ne_m]
  have hb_inj : Function.Injective (fun i : ZMod (2 * m) => (b i).1) := by
    intro i j h
    have hf_eq : f (b i) = f (b j) := congrArg f (Subtype.ext h)
    rwa [hb_bag i, hb_bag j] at hf_eq
  have hb_adj : ∀ i j : ZMod (2 * m), G.Adj (b i).1 (b j).1 ↔ (cycleGraph (2 * m)).Adj i j := by
    intro i j
    change (G.induce (D : Set α)).Adj (b i) (b j) ↔ (cycleGraph (2 * m)).Adj i j
    rw [hfadj, hb_bag i, hb_bag j]
    constructor
    · rintro ⟨hne, hfeq | hadj⟩
      · exact (hne (by rw [hfeq])).elim
      · exact hadj
    · intro hadj
      exact ⟨fun h => hadj.1 (hb_inj (congrArg Subtype.val h)), Or.inr hadj⟩
  -- Pairwise distinctness and non-adjacency of `{z₀, y₀, z₂}`.
  have hy₀_b₀ : G.Adj y₀ b₀.1 := (hy₀_adj b₀.1 b₀.2).mpr rfl
  have hy₀_z₀ : y₀ ≠ z₀ ∧ ¬ G.Adj y₀ z₀ := by
    apply ne_and_not_adj_of_dist_add_one_lt hG (a := b₀.1)
    rw [dist_eq_one_of_adj hy₀_b₀.symm]
    omega
  have hneg2_ne_0 : (-2 : ZMod (2 * m)) ≠ 0 := by
    intro h
    have h20 : ((2 : ℕ) : ZMod (2 * m)) = 0 := by
      have := congrArg Neg.neg h
      simpa using this
    have := hcast_eq 2 0 (by omega) (by omega) (by simpa using h20)
    omega
  have hneg2_ne_m : (-2 : ZMod (2 * m)) ≠ (m : ZMod (2 * m)) := by
    intro h
    have hsum : ((m + 2 : ℕ) : ZMod (2 * m)) = 0 := by
      have : (m : ZMod (2 * m)) + 2 = 0 := by
        calc (m : ZMod (2 * m)) + 2 = (-2 : ZMod (2 * m)) + 2 := by rw [← h]
          _ = 0 := by ring
      simpa [Nat.cast_add] using this
    have := hcast_eq (m + 2) 0 (by omega) (by omega) (by simpa using hsum)
    omega
  have hdist_end_0 : G.dist b_end.1 b₀.1 ≤ 2 := by
    have h1 := dist_le_induce_dist hG hD.1.2.1 b_end b₀
    have hfu : f b_end ≠ f b₀ := by rw [hb_end, hb₀]; exact hneg2_ne_0
    rw [cliqueBlowup_dist_eq hsurj hfadj hfu, hb_end, hb₀, cycleGraph_dist_eq (by omega)] at h1
    have hval : ((0 : ZMod (2 * m)) - (-2 : ZMod (2 * m))).val = 2 := by
      have h2 : (0 : ZMod (2 * m)) - (-2 : ZMod (2 * m)) = ((2 : ℕ) : ZMod (2 * m)) := by
        norm_num
      rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact h1.trans ((min_le_left _ _).trans (by omega))
  have hy₀_z₂ : y₀ ≠ z₂ ∧ ¬ G.Adj y₀ z₂ := by
    apply ne_and_not_adj_of_dist_add_one_lt hG (a := b_end.1)
    have htri := branchB_dist_triangle_of_connected hG b_end.1 b₀.1 y₀
    rw [dist_eq_one_of_adj hy₀_b₀.symm] at htri
    omega
  have hdist_end_m : G.dist b_end.1 b_m.1 ≤ m - 2 := by
    have h1 := dist_le_induce_dist hG hD.1.2.1 b_end b_m
    have hfu : f b_end ≠ f b_m := by rw [hb_end, hb_m]; exact hneg2_ne_m
    rw [cliqueBlowup_dist_eq hsurj hfadj hfu, hb_end, hb_m, cycleGraph_dist_eq (by omega)] at h1
    have hsub_eq : (-2 : ZMod (2 * m)) - (m : ZMod (2 * m)) = ((m - 2 : ℕ) : ZMod (2 * m)) := by
      have hnat : (m - 2) + m + 2 = 2 * m := by omega
      have hadd : ((m - 2 : ℕ) : ZMod (2 * m)) + (m : ZMod (2 * m)) + 2 = 0 := by
        have := congrArg (fun n : ℕ => (n : ZMod (2 * m))) hnat
        rw [ZMod.natCast_self] at this
        simpa [Nat.cast_add] using this
      linear_combination -hadd
    have hval : ((-2 : ZMod (2 * m)) - (m : ZMod (2 * m))).val = m - 2 := by
      rw [hsub_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact h1.trans ((min_le_right _ _).trans (by omega))
  have hz₀_z₂ : z₀ ≠ z₂ ∧ ¬ G.Adj z₀ z₂ := by
    apply ne_and_not_adj_of_dist_add_one_lt hG (a := b_end.1)
    have htri := branchB_dist_triangle_of_connected hG b_end.1 b_m.1 z₀
    rw [dist_eq_one_of_adj hz₀bm.symm] at htri
    omega
  -- Induced path `idx 0, ..., idx (2*m - 2)` in `C_{2m}` (avoiding bag `m - 1`).
  let idx : ℕ → ZMod (2 * m) := fun k => ((m + k : ℕ) : ZMod (2 * m))
  have hidx_inj : ∀ j k : ℕ, j < 2 * m - 1 → k < 2 * m - 1 → idx j = idx k → j = k := by
    intro j k hj hk heq
    have hjk : (j : ZMod (2 * m)) = (k : ZMod (2 * m)) := by
      dsimp [idx] at heq
      push_cast at heq
      exact add_left_cancel heq
    exact hcast_eq j k (by omega) (by omega) hjk
  have hidx_adj_lt : ∀ j k : ℕ, j < k → k < 2 * m - 1 →
      ((cycleGraph (2 * m)).Adj (idx k) (idx j) ↔ k = j + 1) := by
    intro j k hjk hk
    constructor
    · rintro ⟨_, h1 | h2⟩
      · have hkj : (j : ZMod (2 * m)) = ((k + 1 : ℕ) : ZMod (2 * m)) := by
          dsimp [idx] at h1
          push_cast at h1 ⊢
          linear_combination h1
        have := hcast_eq j (k + 1) (by omega) (by omega) hkj
        omega
      · have hkj : (k : ZMod (2 * m)) = ((j + 1 : ℕ) : ZMod (2 * m)) := by
          dsimp [idx] at h2
          push_cast at h2 ⊢
          linear_combination h2
        exact hcast_eq k (j + 1) (by omega) (by omega) hkj
    · intro hkj
      refine ⟨fun h => by have := hidx_inj k j (by omega) (by omega) h; omega, Or.inr ?_⟩
      dsimp [idx]
      rw [hkj]
      push_cast
      ring
  have hidx_0 : idx 0 = (m : ZMod (2 * m)) := by simp [idx]
  have hidx_m : idx m = 0 := by
    dsimp [idx]
    have h2m : m + m = 2 * m := by omega
    rw [h2m, ZMod.natCast_self]
  have hidx_end : idx (2 * m - 2) = (m : ZMod (2 * m)) - 2 := by
    dsimp [idx]
    have hsum : m + (2 * m - 2) = 2 * m + (m - 2) := by omega
    rw [hsum, Nat.cast_add, ZMod.natCast_self, zero_add, hm2_cast]
  -- Assemble the `2 * s`-vertex induced tree (`P_{2m-1}` plus pendants `z₀`, `y₀`, `z₂`).
  let f₂s : Fin (2 * s) → α := fun i =>
    if i.val < 2 * m - 1 then (b (idx i.val)).1
    else if i.val = 2 * m - 1 then z₀
    else if i.val = 2 * m then y₀
    else z₂
  let p₂s : Fin (2 * s) → Fin (2 * s) := fun i =>
    if i.val = 0 then ⟨0, by omega⟩
    else if i.val < 2 * m - 1 then ⟨i.val - 1, by omega⟩
    else if i.val = 2 * m - 1 then ⟨0, by omega⟩
    else if i.val = 2 * m then ⟨m, by omega⟩
    else ⟨2 * m - 2, by omega⟩
  have hf₂s_lt : ∀ (i : Fin (2 * s)), i.val < 2 * m - 1 → f₂s i = (b (idx i.val)).1 := fun i h =>
    ite_eq_left h
  have hf₂s_z₀ : ∀ (i : Fin (2 * s)), i.val = 2 * m - 1 → f₂s i = z₀ := fun i h => by
    dsimp [f₂s]; rw [ite_eq_right (by omega), ite_eq_left h]
  have hf₂s_y₀ : ∀ (i : Fin (2 * s)), i.val = 2 * m → f₂s i = y₀ := fun i h => by
    dsimp [f₂s]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
  have hf₂s_z₂ : ∀ (i : Fin (2 * s)), i.val = 2 * m + 1 → f₂s i = z₂ := fun i h => by
    dsimp [f₂s]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hf₂s_inj : Function.Injective f₂s := by
    intro i j hij
    ext
    dsimp [f₂s] at hij
    split_ifs at hij with hi1 hj1 hj2 hj3 hi2 hj4 hj5 hj6 hi3 hj7 hj8 hj9
    · exact hidx_inj i.val j.val hi1 hj1 (hb_inj hij)
    · exact (hz₀_notD (hij ▸ (b _).2)).elim
    · exact (hy₀_notD (hij ▸ (b _).2)).elim
    · exact (hz₂_notD (hij ▸ (b _).2)).elim
    · exact (hz₀_notD (hij.symm ▸ (b _).2)).elim
    · omega
    · exact (hy₀_z₀.1 hij.symm).elim
    · exact (hz₀_z₂.1 hij).elim
    · exact (hy₀_notD (hij.symm ▸ (b _).2)).elim
    · exact (hy₀_z₀.1 hij).elim
    · omega
    · exact (hy₀_z₂.1 hij).elim
    · exact (hz₂_notD (hij.symm ▸ (b _).2)).elim
    · exact (hz₀_z₂.1 hij.symm).elim
    · exact (hy₀_z₂.1 hij.symm).elim
    · have := i.isLt; have := j.isLt; omega
  have h2s : 2 * s ≤ largestInducedTreeSize G := by
    apply card_le_largestInducedTreeSize_of_parent (by omega) f₂s p₂s hf₂s_inj
    · intro i hi
      dsimp [p₂s]
      split_ifs <;> dsimp <;> omega
    · intro i hi
      by_cases h1 : i.val < 2 * m - 1
      · have hp_eq : p₂s i = ⟨i.val - 1, by omega⟩ := by
          dsimp [p₂s]; rw [ite_eq_right (by omega), ite_eq_left h1]
        rw [hp_eq, hf₂s_lt i h1, hf₂s_lt ⟨i.val - 1, by omega⟩ (by dsimp; omega)]
        rw [hb_adj]
        exact (hidx_adj_lt (i.val - 1) i.val (by omega) h1).mpr (by omega)
      · by_cases h2 : i.val = 2 * m - 1
        · have hp_eq : p₂s i = ⟨0, by omega⟩ := by
            dsimp [p₂s]; rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_left h2]
          rw [hp_eq, hf₂s_z₀ i h2, hf₂s_lt ⟨0, by omega⟩ (by dsimp; omega)]
          dsimp only
          rw [hidx_0, hb_m_eq]
          exact hz₀bm
        · by_cases h3 : i.val = 2 * m
          · have hp_eq : p₂s i = ⟨m, by omega⟩ := by
              dsimp [p₂s]; rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            rw [hp_eq, hf₂s_y₀ i h3, hf₂s_lt ⟨m, by omega⟩ (by dsimp; omega)]
            dsimp only
            rw [hidx_m, hb_0]
            exact hy₀_b₀
          · have h4 : i.val = 2 * m + 1 := by have := i.isLt; omega
            have hp_eq : p₂s i = ⟨2 * m - 2, by omega⟩ := by
              dsimp [p₂s]; rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
            rw [hp_eq, hf₂s_z₂ i h4, hf₂s_lt ⟨2 * m - 2, by omega⟩ (by dsimp; omega)]
            dsimp only
            rw [hidx_end, hb_m2_eq]
            exact hz₂bm2
    · intro i j hlt hadj
      by_cases h1 : i.val < 2 * m - 1
      · have hj1 : j.val < 2 * m - 1 := by omega
        have hp_eq : p₂s i = ⟨i.val - 1, by omega⟩ := by
          dsimp [p₂s]; rw [ite_eq_right (by omega), ite_eq_left h1]
        rw [hf₂s_lt i h1, hf₂s_lt j hj1, hb_adj] at hadj
        have hstep := (hidx_adj_lt j.val i.val hlt h1).mp hadj
        rw [hp_eq]
        exact Fin.ext (by dsimp; omega)
      · by_cases h2 : i.val = 2 * m - 1
        · have hj1 : j.val < 2 * m - 1 := by omega
          have hp_eq : p₂s i = ⟨0, by omega⟩ := by
            dsimp [p₂s]; rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_left h2]
          rw [hf₂s_z₀ i h2, hf₂s_lt j hj1] at hadj
          have hbag : idx j.val = (m : ZMod (2 * m)) :=
            (hb_bag (idx j.val)).symm.trans (hz₀_bag _ hadj)
          rw [← hidx_0] at hbag
          rw [hp_eq]
          exact Fin.ext (hidx_inj j.val 0 hj1 (by omega) hbag)
        · by_cases h3 : i.val = 2 * m
          · have hp_eq : p₂s i = ⟨m, by omega⟩ := by
              dsimp [p₂s]; rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            by_cases hj1 : j.val < 2 * m - 1
            · rw [hf₂s_y₀ i h3, hf₂s_lt j hj1] at hadj
              have hEq : (b (idx j.val)).1 = b₀.1 := (hy₀_adj _ (b _).2).mp hadj
              rw [← hb_0] at hEq
              have hidx_eq : idx j.val = 0 := hb_inj hEq
              rw [← hidx_m] at hidx_eq
              rw [hp_eq]
              exact Fin.ext (hidx_inj j.val m hj1 (by omega) hidx_eq)
            · have hj2 : j.val = 2 * m - 1 := by omega
              rw [hf₂s_y₀ i h3, hf₂s_z₀ j hj2] at hadj
              exact (hy₀_z₀.2 hadj).elim
          · have h4 : i.val = 2 * m + 1 := by have := i.isLt; omega
            have hp_eq : p₂s i = ⟨2 * m - 2, by omega⟩ := by
              dsimp [p₂s]; rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
            by_cases hj1 : j.val < 2 * m - 1
            · rw [hf₂s_z₂ i h4, hf₂s_lt j hj1] at hadj
              have hbag : idx j.val = (m : ZMod (2 * m)) - 2 :=
                (hb_bag (idx j.val)).symm.trans (hz₂_bag _ hadj)
              rw [← hidx_end] at hbag
              rw [hp_eq]
              exact Fin.ext (hidx_inj j.val (2 * m - 2) hj1 (by omega) hbag)
            · by_cases hj2 : j.val = 2 * m - 1
              · rw [hf₂s_z₂ i h4, hf₂s_z₀ j hj2] at hadj
                exact (hz₀_z₂.2 hadj.symm).elim
              · have hj3 : j.val = 2 * m := by omega
                rw [hf₂s_z₂ i h4, hf₂s_y₀ j hj3] at hadj
                exact (hy₀_z₂.2 hadj.symm).elim
  omega

end BranchBGe5

/-! ### 4. Main Branch B elimination theorem for `s ≥ 4` -/

/-- Branch B is impossible for all `s ≥ 4`: no minimum connected dominating set `D` of a finite
connected graph `G` with `rad(G) = s ≥ 4` and `largestInducedTreeSize G = 2 * s - 1` can induce
an extremal graph of radius `s - 1`. -/
theorem extremal_branchB_ge4_impossible {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {s : ℕ} (hs : 4 ≤ s)
    (hG : G.Connected) (hrad : G.radius.toNat = s)
    (htree : largestInducedTreeSize G = 2 * s - 1)
    {D : Finset α} (hD : IsMinCDS G D)
    (hD_ext : IsExtremalGraph (s - 1) (G.induce (D : Set α))) :
    False := by
  by_cases hs4 : s = 4
  · subst hs4
    rcases hD_ext with hblow | hblow | hblow
    · exact branchB_s4_impossible_of_hasAntipodalC6 hG hrad htree hD hblow
        cycleGraph_six_hasAntipodalC6
    · exact branchB_s4_impossible_of_hasAntipodalC6 hG hrad htree hD hblow
        (crownGraph_hasAntipodalC6 (by omega))
    · exact branchB_s4_impossible_of_hasAntipodalC6 hG hrad htree hD hblow
        (crownGraph_hasAntipodalC6 (by omega))
  · have hs5 : 5 ≤ s := by omega
    obtain ⟨n, rfl⟩ : ∃ n, s = n + 5 := ⟨s - 5, by omega⟩
    obtain ⟨_, hblow⟩ := hD_ext
    exact branchB_ge5_impossible hs5 hG hrad htree hD hblow

end WrittenOnTheWallII.GraphConjecture84
