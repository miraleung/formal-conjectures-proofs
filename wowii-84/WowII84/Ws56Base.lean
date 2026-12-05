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

/-!
# Foundational lemmas for Written on the Wall II - Conjecture 84

This file provides foundational results for WOWII Conjecture 84 (`tree(G) ≥ 2 rad(G) / δ(G)`):
1. Metric bounds on `largestInducedTreeSize`, plus the `δ(G) ≥ 2` and `rad(G) ≤ 2` base cases.
2. Induced paths (`HasInducedPath`), `P_k`-freeness, and multi-vertex induced tree extensions.
3. Connected dominating sets (`IsCDS`, `IsMinCDS`), radius bounds, leaf membership,
   non-cut-vertices, and private neighbors.
4. Seinsche's join characterization of finite connected `P_4`-free graphs and the base case
   `theoremZ_two` (`s = 2`) of `SatisfiesTheoremZ`.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture84

open SimpleGraph

/-! ### 1. Metric and induced tree basics -/

section MetricAndTrees

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- Adjacent vertices have extended distance at most `1`. -/
lemma edist_le_one_of_adj {G : SimpleGraph α} {u v : α} (h : G.Adj u v) :
    G.edist u v ≤ 1 := by
  simpa using G.edist_le (Walk.cons h Walk.nil)

omit [Fintype α] [DecidableEq α] in
/-- Adjacent vertices have distance `1`. -/
lemma dist_eq_one_of_adj {G : SimpleGraph α} {u v : α} (h : G.Adj u v) :
    G.dist u v = 1 :=
  G.dist_eq_one_iff_adj.mpr h

/-- Any shortest path between `u` and `v` in a connected graph induces a tree of size
`G.dist u v + 1`, so `G.dist u v + 1 ≤ largestInducedTreeSize G`. -/
lemma dist_add_one_le_largestInducedTreeSize {G : SimpleGraph α} (h : G.Connected) (u v : α) :
    G.dist u v + 1 ≤ largestInducedTreeSize G := by
  obtain ⟨p, hp_path, hp_len⟩ := h.exists_path_of_dist u v
  have hT : (G.induce (p.support.toFinset : Set α)).IsTree :=
    Walk.induce_support_isTree_of_length_eq_dist p hp_len
  have hcard : p.support.toFinset.card = G.dist u v + 1 := by
    rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_len]
  simpa [hcard] using card_le_largestInducedTreeSize hT

omit [DecidableEq α] in
/-- In a finite connected graph, every vertex attains its eccentricity at some vertex. -/
lemma exists_dist_eq_eccent {G : SimpleGraph α} (h : G.Connected) (u : α) :
    ∃ v : α, (G.dist u v : ℕ∞) = G.eccent u := by
  have : Nonempty α := h.nonempty
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ (fun w => G.dist u w) Finset.univ_nonempty
  refine ⟨v, le_antisymm ?_ ?_⟩
  · rw [(h.preconnected u v).coe_dist_eq_edist]
    exact G.edist_le_eccent
  · rw [SimpleGraph.eccent_le_iff]
    intro w
    rw [← (h.preconnected u w).coe_dist_eq_edist]
    exact_mod_cast hv w (Finset.mem_univ w)

omit [DecidableEq α] in
/-- In a finite connected graph, the eccentricity of every vertex is finite (`≠ ⊤`). -/
lemma eccent_eq_coe_toNat {G : SimpleGraph α} (h : G.Connected) (u : α) :
    G.eccent u = ((G.eccent u).toNat : ℕ∞) := by
  obtain ⟨v, hv⟩ := exists_dist_eq_eccent h u
  rw [← hv]
  simp

omit [DecidableEq α] in
/-- In a finite connected graph, the radius is finite (`≠ ⊤`) and equals `(G.radius.toNat : ℕ∞)`. -/
lemma radius_eq_coe_toNat {G : SimpleGraph α} (h : G.Connected) :
    G.radius = (G.radius.toNat : ℕ∞) := by
  have : Nonempty α := h.nonempty
  obtain ⟨u, hu⟩ := G.exists_eccent_eq_radius
  rw [← hu]
  exact eccent_eq_coe_toNat h u

omit [DecidableEq α] in
/-- In a finite connected graph, every vertex `u` has some vertex `v` at distance at least
`G.radius.toNat`. -/
lemma exists_dist_ge_radius {G : SimpleGraph α} (h : G.Connected) (u : α) :
    ∃ v : α, G.radius.toNat ≤ G.dist u v := by
  obtain ⟨v, hv⟩ := exists_dist_eq_eccent h u
  refine ⟨v, ?_⟩
  have hle : G.radius ≤ (G.dist u v : ℕ∞) := by
    rw [hv]
    exact G.radius_le_eccent
  rw [radius_eq_coe_toNat h] at hle
  exact_mod_cast hle

/-- In a finite connected graph, `G.radius.toNat + 1 ≤ largestInducedTreeSize G`. -/
lemma radius_add_one_le_largestInducedTreeSize {G : SimpleGraph α} (h : G.Connected) :
    G.radius.toNat + 1 ≤ largestInducedTreeSize G := by
  obtain ⟨u⟩ := h.nonempty
  obtain ⟨v, hv⟩ := exists_dist_ge_radius h u
  have hle := dist_add_one_le_largestInducedTreeSize h u v
  omega

/-- In a finite connected graph, `G.diam + 1 ≤ largestInducedTreeSize G`. -/
lemma diam_add_one_le_largestInducedTreeSize {G : SimpleGraph α} (h : G.Connected) :
    G.diam + 1 ≤ largestInducedTreeSize G := by
  have : Nonempty α := h.nonempty
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (α × α))
    (fun q => G.dist q.1 q.2) Finset.univ_nonempty
  have hediam : G.ediam ≤ (G.dist p.1 p.2 : ℕ∞) := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    rw [← (h.preconnected u v).coe_dist_eq_edist]
    exact_mod_cast hp (u, v) (Finset.mem_univ _)
  have hdiam : G.diam ≤ G.dist p.1 p.2 := by
    unfold SimpleGraph.diam
    have hto := ENat.toNat_le_toNat hediam (by simp)
    simpa using hto
  have hle := dist_add_one_le_largestInducedTreeSize h p.1 p.2
  omega

/-- WOWII Conjecture 84 holds whenever `2 ≤ G.minDegree`. -/
lemma conjecture84_of_two_le_minDegree (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hδ : 2 ≤ G.minDegree) :
    2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  have hδpos : (0 : ℝ) < (G.minDegree : ℝ) := by exact_mod_cast (by omega : 0 < G.minDegree)
  have hδ2 : (2 : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast hδ
  have hrad : (G.radius.toNat : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
    have hle := radius_add_one_le_largestInducedTreeSize h
    exact_mod_cast (by omega : G.radius.toNat ≤ largestInducedTreeSize G)
  rw [div_le_iff₀ hδpos]
  calc 2 * (G.radius.toNat : ℝ)
      ≤ (G.minDegree : ℝ) * (G.radius.toNat : ℝ) :=
        mul_le_mul_of_nonneg_right hδ2 (Nat.cast_nonneg _)
    _ = (G.radius.toNat : ℝ) * (G.minDegree : ℝ) := mul_comm _ _
    _ ≤ (largestInducedTreeSize G : ℝ) * (G.minDegree : ℝ) :=
        mul_le_mul_of_nonneg_right hrad (le_of_lt hδpos)

omit [DecidableEq α] in
/-- If `x` is a leaf with unique neighbor `u` in a connected graph, then for every `v ≠ x`,
`G.dist u v + 1 ≤ G.dist x v`. -/
lemma dist_neighbor_add_one_le_dist_of_degree_eq_one {G : SimpleGraph α} [DecidableRel G.Adj]
    (h : G.Connected) {x u v : α} (hx : G.degree x = 1) (hxu : G.Adj x u) (hvx : v ≠ x) :
    G.dist u v + 1 ≤ G.dist x v := by
  obtain ⟨p, -, hp_len⟩ := h.exists_path_of_dist x v
  cases p with
  | nil => exact (hvx rfl).elim
  | @cons _ w _ hxw q =>
      obtain ⟨u', -, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx
      have hwu : w = u := (huniq w hxw).trans (huniq u hxu).symm
      subst hwu
      have hduv : G.dist w v ≤ q.length := G.dist_le q
      simp only [Walk.length_cons] at hp_len
      omega

/-- WOWII Conjecture 84 (integral form) holds when `G.minDegree = 1` and `G.radius.toNat ≤ 2`. -/
lemma conjecture84_of_radius_le_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hδ : G.minDegree = 1) (hr : G.radius.toNat ≤ 2) :
    2 * G.radius.toNat ≤ largestInducedTreeSize G := by
  have : Nonempty α := h.nonempty
  obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
  have hx1 : G.degree x = 1 := hx.symm.trans hδ
  obtain ⟨u, hxu, -⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx1
  have hr_cases : G.radius.toNat = 0 ∨ G.radius.toNat = 1 ∨ G.radius.toNat = 2 := by omega
  rcases hr_cases with hr0 | hr1 | hr2
  · rw [hr0]; omega
  · rw [hr1]
    have hdu : G.dist x u = 1 := dist_eq_one_of_adj hxu
    have hle := dist_add_one_le_largestInducedTreeSize h x u
    omega
  · rw [hr2]
    obtain ⟨v, hv⟩ := exists_dist_ge_radius h u
    rw [hr2] at hv
    have hvx : v ≠ x := by
      intro hEq
      have hux : G.dist u x = 1 := dist_eq_one_of_adj hxu.symm
      rw [hEq, hux] at hv
      omega
    have hdxv : G.dist u v + 1 ≤ G.dist x v :=
      dist_neighbor_add_one_le_dist_of_degree_eq_one h hx1 hxu hvx
    have hle := dist_add_one_le_largestInducedTreeSize h x v
    omega

end MetricAndTrees

/-! ### 2. Induced paths and multi-vertex tree insertions -/

section InducedPathsAndInsertions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `G` contains an induced path on `k` vertices. -/
def HasInducedPath (G : SimpleGraph α) (k : ℕ) : Prop :=
  ∃ f : Fin k → α, Function.Injective f ∧
    ∀ i j : Fin k, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

omit [Fintype α] [DecidableEq α] in
/-- A singleton vertex set induces a tree. -/
lemma isTree_induce_singleton (G : SimpleGraph α) (x : α) :
    (G.induce (({x} : Finset α) : Set α)).IsTree := by
  have hset : (({x} : Finset α) : Set α) = {x} := by simp
  rw [hset]
  let : Nonempty ↥({x} : Set α) := ⟨⟨x, by simp⟩⟩
  let : Subsingleton ↥({x} : Set α) := ⟨fun a b => by
    apply Subtype.ext
    have ha : (a : α) = x := Set.mem_singleton_iff.mp a.property
    have hb : (b : α) = x := Set.mem_singleton_iff.mp b.property
    exact ha.trans hb.symm⟩
  exact IsTree.of_subsingleton

/-- An induced path on `k` vertices witnesses `k ≤ largestInducedTreeSize G`. -/
lemma HasInducedPath.le_largestInducedTreeSize {G : SimpleGraph α} {k : ℕ}
    (hp : HasInducedPath G k) : k ≤ largestInducedTreeSize G := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
      obtain ⟨f, hfinj, hfadj⟩ := hp
      suffices hpref : ∀ m (hm : m ≤ k + 1), 1 ≤ m →
          let S : Finset α := (Finset.univ : Finset (Fin m)).image (fun i => f ⟨i.val, by omega⟩)
          S.card = m ∧ (G.induce (S : Set α)).IsTree by
        obtain ⟨hcard, hT⟩ := hpref (k + 1) le_rfl (by omega)
        simpa [hcard] using card_le_largestInducedTreeSize hT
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
                have hi0 : i.val = 0 := by have := i.isLt; omega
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
            set z : α := f ⟨m, by omega⟩
            have hScurr : Scurr = insert z Sprev := by
              ext w
              simp only [Scurr, Sprev, z, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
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
              simp only [Sprev, z, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
              intro i hi
              have hval := congrArg Fin.val (hfinj hi)
              exact Nat.ne_of_lt i.isLt hval
            have ha_mem : f ⟨m - 1, by omega⟩ ∈ Sprev := by
              simp only [Sprev, Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨⟨m - 1, by omega⟩, rfl⟩
            have hza : G.Adj z (f ⟨m - 1, by omega⟩) := by
              rw [hfadj]
              right
              dsimp
              omega
            have huniq : ∀ ⦃b : α⦄, b ∈ Sprev → G.Adj z b → b = f ⟨m - 1, by omega⟩ := by
              intro b hb hzb
              simp only [Sprev, Finset.mem_image, Finset.mem_univ, true_and] at hb
              obtain ⟨i, rfl⟩ := hb
              rw [hfadj] at hzb
              dsimp at hzb
              have hi : i.val = m - 1 := by omega
              congr 1
              exact Fin.ext hi
            rw [hScurr]
            refine ⟨?_, hT_prev.induce_insert_of_unique_adj hz_not ha_mem hza huniq⟩
            rw [Finset.card_insert_of_notMem hz_not, hcard_prev]

omit [Fintype α] in
/-- Inserting two non-adjacent vertices `y₁, y₂ ∉ s`, each having a unique neighbor in `s`,
preserves `IsTree` and increases the cardinality by `2`. -/
lemma IsTree.induce_insert_two_of_unique_adj {G : SimpleGraph α} {s : Finset α}
    {y₁ y₂ a₁ a₂ : α}
    (hT : (G.induce (s : Set α)).IsTree)
    (hy₁ : y₁ ∉ s) (hy₂ : y₂ ∉ s) (hne : y₁ ≠ y₂) (hnadj : ¬ G.Adj y₁ y₂)
    (ha₁ : a₁ ∈ s) (hadj₁ : G.Adj y₁ a₁) (huniq₁ : ∀ ⦃b : α⦄, b ∈ s → G.Adj y₁ b → b = a₁)
    (ha₂ : a₂ ∈ s) (hadj₂ : G.Adj y₂ a₂) (huniq₂ : ∀ ⦃b : α⦄, b ∈ s → G.Adj y₂ b → b = a₂) :
    (G.induce ((insert y₂ (insert y₁ s) : Finset α) : Set α)).IsTree ∧
      (insert y₂ (insert y₁ s)).card = s.card + 2 := by
  have hT₁ : (G.induce ((insert y₁ s : Finset α) : Set α)).IsTree :=
    hT.induce_insert_of_unique_adj hy₁ ha₁ hadj₁ huniq₁
  have hy₂' : y₂ ∉ insert y₁ s := by
    simp [hy₂, hne.symm]
  have huniq₂' : ∀ ⦃b : α⦄, b ∈ insert y₁ s → G.Adj y₂ b → b = a₂ := by
    intro b hb hby₂
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact (hnadj hby₂.symm).elim
    · exact huniq₂ hbs hby₂
  have hT₂ : (G.induce ((insert y₂ (insert y₁ s) : Finset α) : Set α)).IsTree :=
    hT₁.induce_insert_of_unique_adj hy₂' (Finset.mem_insert_of_mem ha₂) hadj₂ huniq₂'
  refine ⟨hT₂, ?_⟩
  rw [Finset.card_insert_of_notMem hy₂', Finset.card_insert_of_notMem hy₁]

omit [Fintype α] in
/-- Chained 3-vertex tree extension: inserting `x`, then `y₁`, then `y₂`, where each newly
inserted vertex has a unique neighbor in the current induced tree, preserves `IsTree` and
increases the cardinality by `3`. -/
lemma IsTree.induce_insert_three_of_unique_adj {G : SimpleGraph α} {s : Finset α}
    {x y₁ y₂ a b₁ b₂ : α}
    (hT : (G.induce (s : Set α)).IsTree)
    (hx : x ∉ s) (ha : a ∈ s) (hxa : G.Adj x a)
    (huniq_x : ∀ ⦃v : α⦄, v ∈ s → G.Adj x v → v = a)
    (hy₁ : y₁ ∉ insert x s) (hb₁ : b₁ ∈ insert x s) (hy₁b₁ : G.Adj y₁ b₁)
    (huniq_y₁ : ∀ ⦃v : α⦄, v ∈ insert x s → G.Adj y₁ v → v = b₁)
    (hy₂ : y₂ ∉ insert y₁ (insert x s)) (hb₂ : b₂ ∈ insert y₁ (insert x s))
    (hy₂b₂ : G.Adj y₂ b₂)
    (huniq_y₂ : ∀ ⦃v : α⦄, v ∈ insert y₁ (insert x s) → G.Adj y₂ v → v = b₂) :
    (G.induce ((insert y₂ (insert y₁ (insert x s)) : Finset α) : Set α)).IsTree ∧
      (insert y₂ (insert y₁ (insert x s))).card = s.card + 3 := by
  have hT₁ := hT.induce_insert_of_unique_adj hx ha hxa huniq_x
  have hT₂ := hT₁.induce_insert_of_unique_adj hy₁ hb₁ hy₁b₁ huniq_y₁
  have hT₃ := hT₂.induce_insert_of_unique_adj hy₂ hb₂ hy₂b₂ huniq_y₂
  refine ⟨hT₃, ?_⟩
  rw [Finset.card_insert_of_notMem hy₂, Finset.card_insert_of_notMem hy₁,
    Finset.card_insert_of_notMem hx]

omit [Fintype α] in
/-- Independent 3-vertex tree extension: inserting three pairwise distinct, pairwise
non-adjacent vertices `x, y₁, y₂ ∉ s`, each having a unique neighbor in `s`, preserves `IsTree`
and increases the cardinality by `3`. -/
lemma IsTree.induce_insert_three_indep_of_unique_adj {G : SimpleGraph α} {s : Finset α}
    {x y₁ y₂ a a₁ a₂ : α}
    (hT : (G.induce (s : Set α)).IsTree)
    (hx : x ∉ s) (hy₁ : y₁ ∉ s) (hy₂ : y₂ ∉ s)
    (hxy₁ : x ≠ y₁) (hxy₂ : x ≠ y₂) (hy₁y₂ : y₁ ≠ y₂)
    (hnxy₁ : ¬ G.Adj x y₁) (hnxy₂ : ¬ G.Adj x y₂) (hny₁y₂ : ¬ G.Adj y₁ y₂)
    (ha : a ∈ s) (hxa : G.Adj x a) (huniq_x : ∀ ⦃v : α⦄, v ∈ s → G.Adj x v → v = a)
    (ha₁ : a₁ ∈ s) (hy₁a₁ : G.Adj y₁ a₁) (huniq_y₁ : ∀ ⦃v : α⦄, v ∈ s → G.Adj y₁ v → v = a₁)
    (ha₂ : a₂ ∈ s) (hy₂a₂ : G.Adj y₂ a₂) (huniq_y₂ : ∀ ⦃v : α⦄, v ∈ s → G.Adj y₂ v → v = a₂) :
    (G.induce ((insert y₂ (insert y₁ (insert x s)) : Finset α) : Set α)).IsTree ∧
      (insert y₂ (insert y₁ (insert x s))).card = s.card + 3 := by
  apply IsTree.induce_insert_three_of_unique_adj hT hx ha hxa huniq_x
  · simp [hy₁, hxy₁.symm]
  · exact Finset.mem_insert_of_mem ha₁
  · exact hy₁a₁
  · intro v hv hvy₁
    rcases Finset.mem_insert.mp hv with rfl | hvs
    · exact (hnxy₁ hvy₁.symm).elim
    · exact huniq_y₁ hvs hvy₁
  · simp [hy₂, hxy₂.symm, hy₁y₂.symm]
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha₂)
  · exact hy₂a₂
  · intro v hv hvy₂
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact (hny₁y₂ hvy₂.symm).elim
    · rcases Finset.mem_insert.mp hv' with rfl | hvs
      · exact (hnxy₂ hvy₂.symm).elim
      · exact huniq_y₂ hvs hvy₂

omit [Fintype α] [DecidableEq α] in
/-- The degree of a vertex `ℓ ∈ T` in `G.induce (T : Set α)` equals `(T.filter (G.Adj ℓ)).card`. -/
lemma induce_degree_eq_card_filter {G : SimpleGraph α} [DecidableRel G.Adj]
    {T : Finset α} {ℓ : α} (hℓ : ℓ ∈ T) :
    (G.induce (T : Set α)).degree ⟨ℓ, hℓ⟩ = (T.filter (G.Adj ℓ)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (v : ↥(T : Set α)) _ => v.1) ?_ ?_ ?_
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp v.2, hv⟩
  · intro v₁ _ v₂ _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwT, hℓw⟩ := Finset.mem_filter.mp hw
    exact ⟨⟨w, Finset.mem_coe.mpr hwT⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hℓw, rfl⟩

end InducedPathsAndInsertions

/-! ### 3. Connected dominating sets (CDS), minimum CDS, and non-cut-vertices -/

section ConnectedDominatingSets

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A finite vertex set `D` is a connected dominating set (CDS) of `G` if it is nonempty,
induces a connected subgraph, and dominates every vertex of `G`. -/
def IsCDS (G : SimpleGraph α) (D : Finset α) : Prop :=
  D.Nonempty ∧ (G.induce (D : Set α)).Connected ∧ ∀ v, v ∈ D ∨ ∃ d ∈ D, G.Adj v d

/-- A connected dominating set `D` of minimum cardinality. -/
def IsMinCDS (G : SimpleGraph α) (D : Finset α) : Prop :=
  IsCDS G D ∧ ∀ D', IsCDS G D' → D.card ≤ D'.card

omit [DecidableEq α] in
/-- Every finite connected graph has a minimum connected dominating set. -/
lemma exists_minCDS {G : SimpleGraph α} (h : G.Connected) : ∃ D, IsMinCDS G D := by
  classical
  have : Nonempty α := h.nonempty
  have huniv : IsCDS G Finset.univ := by
    refine ⟨Finset.univ_nonempty, ?_, fun v => Or.inl (Finset.mem_univ v)⟩
    have hcoe : ((Finset.univ : Finset α) : Set α) = Set.univ := by simp
    rw [hcoe]
    exact (SimpleGraph.induceUnivIso G).connected_iff.mpr h
  let S : Finset (Finset α) := Finset.univ.filter (fun D => IsCDS G D)
  have hSne : S.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv⟩⟩
  obtain ⟨D, hDmem, hDmin⟩ := Finset.exists_min_image S Finset.card hSne
  refine ⟨D, (Finset.mem_filter.mp hDmem).2, ?_⟩
  intro D' hD'
  exact hDmin D' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD'⟩)

omit [Fintype α] [DecidableEq α] in
/-- Extended distance in `G` is at most extended distance in any induced subgraph `G.induce S`. -/
lemma edist_le_induce_edist {G : SimpleGraph α} {S : Set α} (u v : S) :
    G.edist u.1 v.1 ≤ (G.induce S).edist u v := by
  rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
  apply le_sInf
  rintro _ ⟨p, rfl⟩
  let q : G.Walk u.1 v.1 := p.map (SimpleGraph.Embedding.induce S).toHom
  have hlen : q.length = p.length := p.length_map _
  dsimp only
  rw [← hlen]
  exact sInf_le ⟨q, rfl⟩

omit [Fintype α] [DecidableEq α] in
/-- For any CDS `D` and vertex `c ∈ D`, the eccentricity of `c` in `G` is at most its
eccentricity in `G.induce D` plus `1`. -/
lemma IsCDS.eccent_le_induce_eccent_add_one {G : SimpleGraph α} {D : Finset α}
    (hD : IsCDS G D) {c : α} (hc : c ∈ D) :
    G.eccent c ≤ (G.induce (D : Set α)).eccent ⟨c, hc⟩ + 1 := by
  rw [SimpleGraph.eccent_le_iff]
  intro v
  rcases hD.2.2 v with hv | ⟨d, hd, hvd⟩
  · calc G.edist c v
        ≤ (G.induce (D : Set α)).edist ⟨c, hc⟩ ⟨v, hv⟩ := edist_le_induce_edist ⟨c, hc⟩ ⟨v, hv⟩
      _ ≤ (G.induce (D : Set α)).eccent ⟨c, hc⟩ := SimpleGraph.edist_le_eccent
      _ ≤ (G.induce (D : Set α)).eccent ⟨c, hc⟩ + 1 := le_self_add
  · calc G.edist c v
        ≤ G.edist c d + G.edist d v := G.edist_triangle
      _ ≤ (G.induce (D : Set α)).edist ⟨c, hc⟩ ⟨d, hd⟩ + 1 := by
          gcongr
          · exact edist_le_induce_edist ⟨c, hc⟩ ⟨d, hd⟩
          · exact edist_le_one_of_adj hvd.symm
      _ ≤ (G.induce (D : Set α)).eccent ⟨c, hc⟩ + 1 := by
          gcongr
          exact SimpleGraph.edist_le_eccent

omit [DecidableEq α] in
/-- For any CDS `D` of a connected graph `G`, `G.radius.toNat ≤ (G.induce D).radius.toNat + 1`. -/
lemma IsCDS.radius_le_induce_radius_add_one {G : SimpleGraph α} {D : Finset α}
    (hG : G.Connected) (hD : IsCDS G D) :
    G.radius.toNat ≤ (G.induce (D : Set α)).radius.toNat + 1 := by
  have : Nonempty ↥(D : Set α) := hD.2.1.nonempty
  obtain ⟨⟨c, hc⟩, hc_rad⟩ := (G.induce (D : Set α)).exists_eccent_eq_radius
  have hle : G.radius ≤ (G.induce (D : Set α)).radius + 1 := by
    calc G.radius
        ≤ G.eccent c := G.radius_le_eccent
      _ ≤ (G.induce (D : Set α)).eccent ⟨c, hc⟩ + 1 := hD.eccent_le_induce_eccent_add_one hc
      _ = (G.induce (D : Set α)).radius + 1 := by rw [hc_rad]
  rw [radius_eq_coe_toNat hG, radius_eq_coe_toNat hD.2.1] at hle
  exact_mod_cast hle

omit [DecidableEq α] in
/-- A connected graph with `G.radius.toNat ≥ 2` has at least `3` vertices. -/
lemma three_le_card_of_two_le_radius {G : SimpleGraph α} (hG : G.Connected)
    (hr : 2 ≤ G.radius.toNat) : 3 ≤ Fintype.card α := by
  by_contra hlt
  have hcard : Fintype.card α ≤ 2 := by omega
  obtain ⟨u⟩ := hG.nonempty
  obtain ⟨v, hv⟩ := exists_dist_ge_radius hG u
  obtain ⟨p, hp_path, hp_len⟩ := hG.exists_path_of_dist u v
  have hp_lt : p.length < Fintype.card α := hp_path.length_lt
  omega

/-- Every leaf `x` (degree `1`) of a graph on at least `3` vertices is excluded from any
minimum connected dominating set `D`. -/
lemma IsMinCDS.leaf_not_mem {G : SimpleGraph α} [DecidableRel G.Adj] {D : Finset α}
    (hD : IsMinCDS G D) (hcard : 3 ≤ Fintype.card α)
    {x u : α} (hx : G.degree x = 1) (hxu : G.Adj x u) : x ∉ D := by
  intro hxD
  obtain ⟨u', -, huniq_x⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx
  have huniq : ∀ w, G.Adj x w → w = u := fun w hxw => (huniq_x w hxw).trans (huniq_x u hxu).symm
  -- First show `D` contains some vertex distinct from `x`.
  have hD_other : ∃ w ∈ D, w ≠ x := by
    by_contra hnone
    push Not at hnone
    have hcard_compl : 2 ≤ (Finset.univ.erase x).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      omega
    obtain ⟨v₁, hv₁, v₂, hv₂, hv₁₂⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase x).card)
    have hv₁x : v₁ ≠ x := (Finset.mem_erase.mp hv₁).1
    have hv₂x : v₂ ≠ x := (Finset.mem_erase.mp hv₂).1
    have hv₁_adj : G.Adj x v₁ := by
      rcases hD.1.2.2 v₁ with hmem | ⟨d, hd, hvd⟩
      · exact (hv₁x (hnone v₁ hmem)).elim
      · rw [hnone d hd] at hvd; exact hvd.symm
    have hv₂_adj : G.Adj x v₂ := by
      rcases hD.1.2.2 v₂ with hmem | ⟨d, hd, hvd⟩
      · exact (hv₂x (hnone v₂ hmem)).elim
      · rw [hnone d hd] at hvd; exact hvd.symm
    exact hv₁₂ ((huniq v₁ hv₁_adj).trans (huniq v₂ hv₂_adj).symm)
  -- Since `G.induce D` is connected and `x` has unique neighbor `u`, `u ∈ D`.
  have huD : u ∈ D := by
    obtain ⟨w, hwD, hwx⟩ := hD_other
    obtain ⟨p⟩ := hD.1.2.1 ⟨x, hxD⟩ ⟨w, hwD⟩
    cases p with
    | nil => exact (hwx rfl).elim
    | @cons _ z _ hxz _ =>
        have hzu : z.1 = u := huniq z.1 hxz
        exact hzu ▸ z.2
  -- Show `D' := D.erase x` is still a CDS, contradicting minimality of `D`.
  let D' : Finset α := D.erase x
  have huD' : u ∈ D' := Finset.mem_erase.mpr ⟨hxu.ne', huD⟩
  have hD'_cds : IsCDS G D' := by
    refine ⟨⟨u, huD'⟩, ?_, ?_⟩
    · have : Nonempty ↥(D' : Set α) := ⟨⟨u, huD'⟩⟩
      refine ⟨fun a b => ?_⟩
      have haD : a.1 ∈ D := (Finset.mem_erase.mp a.2).2
      have hbD : b.1 ∈ D := (Finset.mem_erase.mp b.2).2
      have hax : a.1 ≠ x := (Finset.mem_erase.mp a.2).1
      have hbx : b.1 ≠ x := (Finset.mem_erase.mp b.2).1
      obtain ⟨p, hp⟩ := (hD.1.2.1 ⟨a.1, haD⟩ ⟨b.1, hbD⟩).exists_isPath
      have hsubx : ((G.induce (D : Set α)).neighborSet ⟨x, hxD⟩).Subsingleton := by
        intro y₁ hy₁ y₂ hy₂
        apply Subtype.ext
        exact (huniq y₁.1 hy₁).trans (huniq y₂.1 hy₂).symm
      have hxnot : (⟨x, hxD⟩ : ↥(D : Set α)) ∉ p.support :=
        hp.isTrail.not_mem_support_of_subsingleton_neighborSet
          (fun h => hax (congrArg Subtype.val h).symm)
          (fun h => hbx (congrArg Subtype.val h).symm)
          hsubx
      let q : G.Walk a.1 b.1 := p.map (SimpleGraph.Embedding.induce (D : Set α)).toHom
      have hq_mem : ∀ z ∈ q.support, z ∈ (D' : Set α) := by
        intro z hz
        change z ∈ (p.map (SimpleGraph.Embedding.induce (D : Set α)).toHom).support at hz
        rw [Walk.support_map] at hz
        obtain ⟨z', hz'p, rfl⟩ := List.mem_map.mp hz
        refine Finset.mem_erase.mpr ⟨?_, z'.2⟩
        intro hzx
        have hEq : z' = ⟨x, hxD⟩ := Subtype.ext hzx
        exact hxnot (hEq ▸ hz'p)
      exact ⟨q.induce (D' : Set α) hq_mem⟩
    · intro v
      by_cases hvx : v = x
      · subst hvx
        exact Or.inr ⟨u, huD', hxu⟩
      · rcases hD.1.2.2 v with hvD | ⟨d, hdD, hvd⟩
        · exact Or.inl (Finset.mem_erase.mpr ⟨hvx, hvD⟩)
        · by_cases hdx : d = x
          · subst hdx
            have hvu : v = u := huniq v hvd.symm
            subst hvu
            exact Or.inl huD'
          · exact Or.inr ⟨d, Finset.mem_erase.mpr ⟨hdx, hdD⟩, hvd⟩
  have hle := hD.2 D' hD'_cds
  have hlt : D'.card < D.card := Finset.card_erase_lt_of_mem hxD
  omega

/-- The unique neighbor `u` of any leaf `x` in a graph on at least `3` vertices belongs to
every minimum connected dominating set `D`. -/
lemma IsMinCDS.leaf_neighbor_mem {G : SimpleGraph α} [DecidableRel G.Adj] {D : Finset α}
    (hD : IsMinCDS G D) (hcard : 3 ≤ Fintype.card α)
    {x u : α} (hx : G.degree x = 1) (hxu : G.Adj x u) : u ∈ D := by
  have hxnot : x ∉ D := hD.leaf_not_mem hcard hx hxu
  rcases hD.1.2.2 x with hxD | ⟨d, hdD, hxd⟩
  · exact (hxnot hxD).elim
  · obtain ⟨u', -, huniq_x⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx
    have hdu : d = u := (huniq_x d hxd).trans (huniq_x u hxu).symm
    exact hdu ▸ hdD

omit [Fintype α] [DecidableEq α] in
/-- Any vertex outside a connected dominating set `D` is a non-cut-vertex of `G`. -/
lemma IsCDS.not_cut_of_not_mem {G : SimpleGraph α} {D : Finset α}
    (hD : IsCDS G D) {y : α} (hy : y ∉ D) :
    (G.induce ({y}ᶜ : Set α)).Connected := by
  obtain ⟨d₀, hd₀⟩ := hD.1
  have hsub : ∀ {d : α}, d ∈ D → d ∈ ({y}ᶜ : Set α) := fun hd hEq => hy (hEq ▸ hd)
  have : Nonempty ↥({y}ᶜ : Set α) := ⟨⟨d₀, hsub hd₀⟩⟩
  have hreach_D : ∀ a b : α, (ha : a ∈ D) → (hb : b ∈ D) →
      (G.induce ({y}ᶜ : Set α)).Reachable ⟨a, hsub ha⟩ ⟨b, hsub hb⟩ := by
    intro a b ha hb
    obtain ⟨p⟩ := hD.2.1 ⟨a, ha⟩ ⟨b, hb⟩
    let q : G.Walk a b := p.map (SimpleGraph.Embedding.induce (D : Set α)).toHom
    have hq_mem : ∀ z ∈ q.support, z ∈ ({y}ᶜ : Set α) := by
      intro z hz
      change z ∈ (p.map (SimpleGraph.Embedding.induce (D : Set α)).toHom).support at hz
      rw [Walk.support_map] at hz
      obtain ⟨z', -, rfl⟩ := List.mem_map.mp hz
      exact hsub z'.2
    exact ⟨q.induce ({y}ᶜ : Set α) hq_mem⟩
  have htoD : ∀ v : ↥({y}ᶜ : Set α),
      ∃ d : α, ∃ hd : d ∈ D, (G.induce ({y}ᶜ : Set α)).Reachable v ⟨d, hsub hd⟩ := by
    intro v
    rcases hD.2.2 v.1 with hvD | ⟨d, hdD, hvd⟩
    · exact ⟨v.1, hvD, Reachable.refl _⟩
    · exact ⟨d, hdD, Adj.reachable hvd⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨da, hda, hpa⟩ := htoD a
  obtain ⟨db, hdb, hpb⟩ := htoD b
  exact (hpa.trans (hreach_D da db hda hdb)).trans hpb.symm

omit [Fintype α] in
/-- Deleting `ℓ` from `D` directly in `G` produces a graph isomorphic to deleting `⟨ℓ, hℓ⟩`
from `G.induce D`, so their connectedness is equivalent. -/
lemma connected_induce_erase_iff {G : SimpleGraph α} {D : Finset α} {ℓ : α} (hℓ : ℓ ∈ D) :
    (G.induce ((D.erase ℓ : Finset α) : Set α)).Connected ↔
      ((G.induce (D : Set α)).induce ({⟨ℓ, hℓ⟩}ᶜ : Set ↥(D : Set α))).Connected := by
  let e : ↥((D.erase ℓ : Finset α) : Set α) ≃ ↥({⟨ℓ, hℓ⟩}ᶜ : Set ↥(D : Set α)) :=
    { toFun := fun v => ⟨⟨v.1, (Finset.mem_erase.mp v.2).2⟩,
        fun h => (Finset.mem_erase.mp v.2).1 (congrArg Subtype.val h)⟩
      invFun := fun v => ⟨v.1.1, Finset.mem_erase.mpr
        ⟨fun h => v.2 (Subtype.ext h), v.1.2⟩⟩
      left_inv := fun v => by ext; rfl
      right_inv := fun v => by ext; rfl }
  let iso : G.induce ((D.erase ℓ : Finset α) : Set α) ≃g
      (G.induce (D : Set α)).induce ({⟨ℓ, hℓ⟩}ᶜ : Set ↥(D : Set α)) :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  exact iso.connected_iff

omit [Fintype α] in
/-- If `D` is a minimum CDS of size at least `2` and `ℓ ∈ D` is a non-cut-vertex of `G.induce D`,
then `ℓ` has a private neighbor `y ∉ D` whose unique neighbor in `D` is `ℓ`. -/
lemma IsMinCDS.exists_private_neighbor {G : SimpleGraph α} {D : Finset α}
    (hD : IsMinCDS G D) (hcard : 2 ≤ D.card) {ℓ : α} (hℓ : ℓ ∈ D)
    (hconn : (G.induce ((D.erase ℓ : Finset α) : Set α)).Connected) :
    ∃ y ∉ D, ∀ d ∈ D, G.Adj y d ↔ d = ℓ := by
  let D' : Finset α := D.erase ℓ
  have hD'_ne : D'.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hℓ]
    omega
  have hnot_cds : ¬ IsCDS G D' := by
    intro hcds
    have hle := hD.2 D' hcds
    have hlt : D'.card < D.card := Finset.card_erase_lt_of_mem hℓ
    omega
  have hnot_dom : ¬ ∀ v, v ∈ D' ∨ ∃ d ∈ D', G.Adj v d := fun hdom =>
    hnot_cds ⟨hD'_ne, hconn, hdom⟩
  push Not at hnot_dom
  obtain ⟨y, hynotD', hy_nadj⟩ := hnot_dom
  have hy_ne_ℓ : y ≠ ℓ := by
    intro hEq
    subst hEq
    obtain ⟨w, hwD'⟩ := hD'_ne
    obtain ⟨hw_ne, hwD⟩ := Finset.mem_erase.mp hwD'
    obtain ⟨p⟩ := hD.1.2.1 ⟨y, hℓ⟩ ⟨w, hwD⟩
    cases p with
    | nil => exact hw_ne rfl
    | @cons _ z _ hyz _ =>
        have hz_ne : z.1 ≠ y := fun h => hyz.ne' (Subtype.ext h)
        have hzD' : z.1 ∈ D' := Finset.mem_erase.mpr ⟨hz_ne, z.2⟩
        exact hy_nadj z.1 hzD' hyz
  have hy_notD : y ∉ D := fun hyD => hynotD' (Finset.mem_erase.mpr ⟨hy_ne_ℓ, hyD⟩)
  have hfwd : ∀ d ∈ D, G.Adj y d → d = ℓ := by
    intro d hdD hyd
    by_contra hd_ne
    exact hy_nadj d (Finset.mem_erase.mpr ⟨hd_ne, hdD⟩) hyd
  have hyℓ : G.Adj y ℓ := by
    rcases hD.1.2.2 y with hyD | ⟨d, hdD, hyd⟩
    · exact (hy_notD hyD).elim
    · exact hfwd d hdD hyd ▸ hyd
  refine ⟨y, hy_notD, fun d hdD => ⟨hfwd d hdD, fun hEq => hEq ▸ hyℓ⟩⟩

end ConnectedDominatingSets

/-! ### 4. Seinsche's join theorem for `P_4`-free graphs and `theoremZ_two` -/

section CographAndTheoremZTwo

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- `P_4` is self-complementary: `Gᶜ` has an induced `P_4` iff `G` has an induced `P_4`. -/
lemma hasInducedPath_four_compl_iff {G : SimpleGraph α} :
    HasInducedPath Gᶜ 4 ↔ HasInducedPath G 4 := by
  let perm : Fin 4 → Fin 4 := ![2, 0, 3, 1]
  have hperm_inj : Function.Injective perm := by decide
  have hstep : ∀ {H : SimpleGraph α}, HasInducedPath H 4 → HasInducedPath Hᶜ 4 := by
    intro H ⟨f, hfinj, hfadj⟩
    refine ⟨f ∘ perm, hfinj.comp hperm_inj, fun i j => ?_⟩
    simp only [Function.comp_apply, SimpleGraph.compl_adj, ne_eq, hfinj.eq_iff, hfadj]
    fin_cases i <;> fin_cases j <;> decide
  exact ⟨fun h => compl_compl G ▸ hstep h, hstep⟩

omit [Fintype α] [DecidableEq α] in
/-- Complement commutes with inducing a subgraph on a set `T`. -/
lemma compl_induce_eq_induce_compl (G : SimpleGraph α) (T : Set α) :
    (G.induce T)ᶜ = Gᶜ.induce T := by
  ext u v
  simp [SimpleGraph.compl_adj, Subtype.ext_iff]

omit [Fintype α] in
/-- Helper for Seinsche's theorem: if `G.induce S` and `(G.induce S)ᶜ` are both connected,
`v ∈ S`, `(S.erase v).Nonempty`, and deleting `v` disconnects `G.induce S`, then `G` contains
an induced `P_4`. -/
lemma hasInducedPath_four_of_connected_compl_erase_disconnected
    {G : SimpleGraph α} {S : Finset α} {v : α}
    (hv : v ∈ S) (hS'ne : (S.erase v).Nonempty)
    (hconn : (G.induce (S : Set α)).Connected)
    (hconn_c : ((G.induce (S : Set α))ᶜ).Connected)
    (hdisc : ¬ (G.induce ((S.erase v : Finset α) : Set α)).Connected) :
    HasInducedPath G 4 := by
  classical
  set S' : Finset α := S.erase v
  set H' : SimpleGraph ↥(S' : Set α) := G.induce (S' : Set α)
  -- Step 1: `v` has a non-neighbor `x ∈ S'` because `(G.induce S)ᶜ` is connected.
  have hx_exists : ∃ x ∈ S', ¬ G.Adj v x := by
    obtain ⟨w, hwS'⟩ := hS'ne
    have hwS : w ∈ S := (Finset.mem_erase.mp hwS').2
    have hwv : w ≠ v := (Finset.mem_erase.mp hwS').1
    obtain ⟨p⟩ := hconn_c ⟨v, hv⟩ ⟨w, hwS⟩
    cases p with
    | nil => exact (hwv rfl).elim
    | @cons _ z _ hvz _ =>
        have hzv : z.1 ≠ v := fun h => hvz.ne (Subtype.ext h.symm)
        have hnadj : ¬ G.Adj v z.1 := hvz.2
        exact ⟨z.1, Finset.mem_erase.mpr ⟨hzv, z.2⟩, hnadj⟩
  obtain ⟨x, hxS', hnvx⟩ := hx_exists
  -- Step 2: Partition `S'` into the `H'`-component `C₁` of `x` and `C₂ := S' \ C₁`.
  set C₁ : Finset α := S'.filter (fun w => ∃ hw : w ∈ S', H'.Reachable ⟨x, hxS'⟩ ⟨w, hw⟩)
  set C₂ : Finset α := S' \ C₁
  have hC₁_sub : C₁ ⊆ S' := Finset.filter_subset _ _
  have hC₂_sub : C₂ ⊆ S' := Finset.sdiff_subset
  have hxC₁ : x ∈ C₁ := Finset.mem_filter.mpr ⟨hxS', hxS', Reachable.refl _⟩
  have hC₂_ne : C₂.Nonempty := by
    have : Nonempty ↥(S' : Set α) := ⟨⟨x, hxS'⟩⟩
    have hnot_pre : ¬ H'.Preconnected := fun hpre => hdisc ⟨hpre⟩
    unfold SimpleGraph.Preconnected at hnot_pre
    push Not at hnot_pre
    obtain ⟨a, b, hab⟩ := hnot_pre
    by_cases hxa : H'.Reachable ⟨x, hxS'⟩ a
    · have hxb : ¬ H'.Reachable ⟨x, hxS'⟩ b := fun h => hab (hxa.symm.trans h)
      refine ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, ?_⟩⟩
      intro hbC₁
      obtain ⟨-, hw, hreach⟩ := Finset.mem_filter.mp hbC₁
      exact hxb hreach
    · refine ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ?_⟩⟩
      intro haC₁
      obtain ⟨-, hw, hreach⟩ := Finset.mem_filter.mp haC₁
      exact hxa hreach
  have hno_edge : ∀ a ∈ C₁, ∀ c ∈ C₂, ¬ G.Adj a c := by
    intro a haC₁ c hcC₂ hac
    obtain ⟨haS', _, hxa⟩ := Finset.mem_filter.mp haC₁
    obtain ⟨hcS', hcnotC₁⟩ := Finset.mem_sdiff.mp hcC₂
    apply hcnotC₁
    refine Finset.mem_filter.mpr ⟨hcS', hcS', hxa.trans ?_⟩
    exact SimpleGraph.Adj.reachable (show H'.Adj ⟨a, haS'⟩ ⟨c, hcS'⟩ from hac)
  -- Step 3: Any nonempty union of components of `H'` must contain a neighbor of `v`.
  have hv_adj_of_isolated : ∀ A : Finset α, A.Nonempty → A ⊆ S' →
      (∀ a ∈ A, ∀ b ∈ S' \ A, ¬ G.Adj a b) → ∃ a ∈ A, G.Adj v a := by
    intro A ⟨a₀, ha₀⟩ hAsub hiso
    have ha₀S : a₀ ∈ S := (Finset.mem_erase.mp (hAsub ha₀)).2
    have hvnotA : v ∉ A := fun hvA => (Finset.mem_erase.mp (hAsub hvA)).1 rfl
    obtain ⟨p⟩ := hconn ⟨a₀, ha₀S⟩ ⟨v, hv⟩
    obtain ⟨d, -, hd_in, hd_out⟩ := p.exists_boundary_dart
      ({z : ↥(S : Set α) | z.1 ∈ A}) ha₀ hvnotA
    have hd1A : d.fst.1 ∈ A := hd_in
    have hd2notA : d.snd.1 ∉ A := hd_out
    have hd2v : d.snd.1 = v := by
      by_contra hne
      have hd2S' : d.snd.1 ∈ S' := Finset.mem_erase.mpr ⟨hne, d.snd.2⟩
      exact hiso d.fst.1 hd1A d.snd.1 (Finset.mem_sdiff.mpr ⟨hd2S', hd2notA⟩) d.adj
    exact ⟨d.fst.1, hd1A, hd2v ▸ d.adj.symm⟩
  obtain ⟨y, hyC₁, hvy⟩ := hv_adj_of_isolated C₁ ⟨x, hxC₁⟩ hC₁_sub hno_edge
  obtain ⟨c, hcC₂, hvc⟩ := hv_adj_of_isolated C₂ hC₂_ne hC₂_sub (fun a ha b hb hab => by
    have hbC₁ : b ∈ C₁ := by
      have hbS' : b ∈ S' := (Finset.mem_sdiff.mp hb).1
      have hbnotC₂ : b ∉ C₂ := (Finset.mem_sdiff.mp hb).2
      by_contra hbnotC₁
      exact hbnotC₂ (Finset.mem_sdiff.mpr ⟨hbS', hbnotC₁⟩)
    exact hno_edge b hbC₁ a ha hab.symm)
  -- Step 4: Walk in `H'` from `y ∈ C₁` to `x ∈ C₁` to find an edge `a - b` in `C₁`
  -- with `G.Adj v a` and `¬ G.Adj v b`.
  obtain ⟨hyS', _, hxy⟩ := Finset.mem_filter.mp hyC₁
  obtain ⟨q⟩ := hxy.symm
  have hwalk_edge : ∀ {u₁ u₂ : ↥(S' : Set α)} (r : H'.Walk u₁ u₂),
      G.Adj v u₁.1 → ¬ G.Adj v u₂.1 →
      ∃ a' b' : ↥(S' : Set α), H'.Reachable u₁ a' ∧ H'.Adj a' b' ∧
        G.Adj v a'.1 ∧ ¬ G.Adj v b'.1 := by
    intro u₁ u₂ r
    induction r with
    | nil => intro h1 h2; exact (h2 h1).elim
    | @cons u₁ w u₂ huw r' ih =>
        intro h1 h2
        by_cases hwv : G.Adj v w.1
        · obtain ⟨a', b', hra, hab, hva', hnvb'⟩ := ih hwv h2
          exact ⟨a', b', huw.reachable.trans hra, hab, hva', hnvb'⟩
        · exact ⟨u₁, w, Reachable.refl _, huw, h1, hwv⟩
  obtain ⟨a', b', hya', ha'b', hva, hnvb⟩ := hwalk_edge q hvy hnvx
  set a : α := a'.1
  set b : α := b'.1
  have haC₁ : a ∈ C₁ := Finset.mem_filter.mpr ⟨a'.2, a'.2, hxy.trans hya'⟩
  have hbC₁ : b ∈ C₁ := Finset.mem_filter.mpr ⟨b'.2, b'.2, (hxy.trans hya').trans ha'b'.reachable⟩
  have hab : G.Adj a b := ha'b'
  have hnb_c : ¬ G.Adj b c := hno_edge b hbC₁ c hcC₂
  have hna_c : ¬ G.Adj a c := hno_edge a haC₁ c hcC₂
  have hnbv : ¬ G.Adj b v := fun h => hnvb h.symm
  have hnc_b : ¬ G.Adj c b := fun h => hnb_c h.symm
  have hnc_a : ¬ G.Adj c a := fun h => hna_c h.symm
  -- Step 5: `![b, a, v, c]` is an induced `P_4` in `G`.
  have hba_ne : b ≠ a := hab.ne'
  have hbv_ne : b ≠ v := (Finset.mem_erase.mp (hC₁_sub hbC₁)).1
  have hbc_ne : b ≠ c := fun h => (Finset.mem_sdiff.mp hcC₂).2 (h ▸ hbC₁)
  have hav_ne : a ≠ v := hva.ne'
  have hac_ne : a ≠ c := fun h => (Finset.mem_sdiff.mp hcC₂).2 (h ▸ haC₁)
  have hvc_ne : v ≠ c := hvc.ne
  let f : Fin 4 → α := ![b, a, v, c]
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [f, hba_ne, hba_ne.symm, hbv_ne, hbv_ne.symm, hbc_ne, hbc_ne.symm,
        hav_ne, hav_ne.symm, hac_ne, hac_ne.symm, hvc_ne, hvc_ne.symm] at hij ⊢
  refine ⟨f, hfinj, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [f, hab, hab.symm, hva, hva.symm, hvc, hvc.symm,
      hnvb, hnbv, hnb_c, hnc_b, hna_c, hnc_a]

omit [Fintype α] in
/-- **Seinsche's theorem (induced form)**: for every `P_4`-free graph `G` and every vertex subset
`S` of size at least `2`, either `G.induce S` or `(G.induce S)ᶜ` is disconnected. -/
lemma seinsche_induce {G : SimpleGraph α} (hp4 : ¬ HasInducedPath G 4) :
    ∀ n, 2 ≤ n → ∀ S : Finset α, S.card = n →
      ¬ (G.induce (S : Set α)).Connected ∨ ¬ ((G.induce (S : Set α))ᶜ).Connected := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn2 S hScard
      by_cases hn2eq : n = 2
      · subst hn2eq
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hScard
        by_contra hboth
        push Not at hboth
        obtain ⟨hconn, hconn_c⟩ := hboth
        have hxS : x ∈ ({x, y} : Finset α) := by simp
        have hyS : y ∈ ({x, y} : Finset α) := by simp
        have hxy_adj : G.Adj x y := by
          obtain ⟨p⟩ := hconn ⟨x, hxS⟩ ⟨y, hyS⟩
          cases p with
          | nil => exact (hxy rfl).elim
          | @cons _ z _ hxz _ =>
              rcases Finset.mem_insert.mp z.2 with hzx | hzy
              · exact (hxz.ne (Subtype.ext hzx.symm)).elim
              · have hz_eq : z.1 = y := Finset.mem_singleton.mp hzy
                exact hz_eq ▸ hxz
        have hxy_nadj : ¬ G.Adj x y := by
          obtain ⟨p⟩ := hconn_c ⟨x, hxS⟩ ⟨y, hyS⟩
          cases p with
          | nil => exact (hxy rfl).elim
          | @cons _ z _ hxz _ =>
              rcases Finset.mem_insert.mp z.2 with hzx | hzy
              · exact (hxz.ne (Subtype.ext hzx.symm)).elim
              · have hz_eq : z.1 = y := Finset.mem_singleton.mp hzy
                exact hz_eq ▸ hxz.2
        exact hxy_nadj hxy_adj
      · obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        set S' : Finset α := S.erase v
        have hS'card : S'.card = n - 1 := by
          rw [Finset.card_erase_of_mem hvS, hScard]
        have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
        by_contra hboth
        push Not at hboth
        obtain ⟨hconn, hconn_c⟩ := hboth
        rcases ih (n - 1) (by omega) (by omega) S' hS'card with hdisc | hdisc_c
        · exact hp4 (hasInducedPath_four_of_connected_compl_erase_disconnected
            hvS hS'ne hconn hconn_c hdisc)
        · have hconn_gc : (Gᶜ.induce (S : Set α)).Connected := by
            rwa [← compl_induce_eq_induce_compl]
          have hconn_gc_c : ((Gᶜ.induce (S : Set α))ᶜ).Connected := by
            rwa [← compl_induce_eq_induce_compl, compl_compl]
          have hdisc_gc : ¬ (Gᶜ.induce (S' : Set α)).Connected := by
            rwa [← compl_induce_eq_induce_compl]
          have hp4_c : HasInducedPath Gᶜ 4 :=
            hasInducedPath_four_of_connected_compl_erase_disconnected
              hvS hS'ne hconn_gc hconn_gc_c hdisc_gc
          exact hp4 (hasInducedPath_four_compl_iff.mp hp4_c)

/-- **Seinsche's cograph join theorem**: every finite connected `P_4`-free graph on at least `2`
vertices is the join of two nonempty disjoint vertex subsets `A, B`. -/
theorem cograph_join_of_connected {G : SimpleGraph α}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card α) (hp4 : ¬ HasInducedPath G 4) :
    ∃ A B : Finset α, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
  classical
  have hcoe : ((Finset.univ : Finset α) : Set α) = Set.univ := by simp
  have hconn_univ : (G.induce ((Finset.univ : Finset α) : Set α)).Connected := by
    rw [hcoe]
    exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hconn
  have hdisc_c_univ : ¬ ((G.induce ((Finset.univ : Finset α) : Set α))ᶜ).Connected := by
    rcases seinsche_induce hp4 (Fintype.card α) hcard Finset.univ Finset.card_univ with h | h
    · exact (h hconn_univ).elim
    · exact h
  have hdisc_c : ¬ Gᶜ.Connected := by
    intro hc
    apply hdisc_c_univ
    rw [compl_induce_eq_induce_compl, hcoe]
    exact (SimpleGraph.induceUnivIso Gᶜ).connected_iff.mpr hc
  have : Nonempty α := hconn.nonempty
  have hnot_pre : ¬ Gᶜ.Preconnected := fun hpre => hdisc_c ⟨hpre⟩
  unfold SimpleGraph.Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨x, y, hxy⟩ := hnot_pre
  let A : Finset α := Finset.univ.filter (fun z => Gᶜ.Reachable x z)
  let B : Finset α := Finset.univ \ A
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, Reachable.refl x⟩⟩
  · exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyA => hxy (Finset.mem_filter.mp hyA).2⟩⟩
  · exact Finset.disjoint_sdiff
  · exact Finset.union_sdiff_of_subset (Finset.subset_univ A)
  · intro a ha b hb
    have hxa : Gᶜ.Reachable x a := (Finset.mem_filter.mp ha).2
    have hxb : ¬ Gᶜ.Reachable x b := fun h => (Finset.mem_sdiff.mp hb).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
    have hab_ne : a ≠ b := fun h => hxb (h ▸ hxa)
    by_contra hnadj
    exact hxb (hxa.trans (SimpleGraph.Adj.reachable ⟨hab_ne, hnadj⟩))

/-- The inductive invariant `Theorem Z(s)` at vertex `u`: there is a center `c` of eccentricity
`s` with `dist c u ≤ s - 1` such that for every antipodal vertex `w` (`dist c w = s`), there is
an induced tree `T` containing `u` and `w` of size at least `2 * s - 1`, lying inside the ball
of radius `s - 1` around `c` except for `w`, and containing a leaf `ℓ ∉ {u, w}` of `T` at
distance at most `s - 2` from `c` that is a non-cut-vertex of `G`. -/
def SatisfiesTheoremZ (G : SimpleGraph α) [DecidableRel G.Adj] (s : ℕ) (u : α) : Prop :=
  ∃ c : α, G.eccent c = (s : ℕ∞) ∧ G.dist c u ≤ s - 1 ∧
    ∀ w : α, G.dist c w = s →
      ∃ T : Finset α, u ∈ T ∧ w ∈ T ∧ 2 * s - 1 ≤ T.card ∧
        (G.induce (T : Set α)).IsTree ∧
        (∀ v ∈ T, v ≠ w → G.dist c v ≤ s - 1) ∧
        ∃ ℓ : α, ∃ _hℓ : ℓ ∈ T, ℓ ≠ u ∧ ℓ ≠ w ∧ G.dist c ℓ ≤ s - 2 ∧
          (T.filter (G.Adj ℓ)).card = 1 ∧
          (G.induce ({ℓ}ᶜ : Set α)).Connected

/-- Base case `s = 2` of `Theorem Z(s)`: every finite connected `P_4`-free graph of radius `2`
satisfies `SatisfiesTheoremZ G 2 u` for every vertex `u`. -/
theorem theoremZ_two {G : SimpleGraph α} [DecidableRel G.Adj]
    (hconn : G.Connected) (hrad : G.radius.toNat = 2)
    (hp4 : ¬ HasInducedPath G 4) (u : α) :
    SatisfiesTheoremZ G 2 u := by
  have hcard3 : 3 ≤ Fintype.card α := three_le_card_of_two_le_radius hconn (by omega)
  obtain ⟨A, B, hAne, hBne, hdisj, hunion, hjoin⟩ :=
    cograph_join_of_connected hconn (by omega) hp4
  -- Helper proving the claim assuming `u ∈ P` for any join partition `(P, Q)`.
  have hmain : ∀ P Q : Finset α, P.Nonempty → Q.Nonempty → Disjoint P Q →
      P ∪ Q = Finset.univ → (∀ a ∈ P, ∀ b ∈ Q, G.Adj a b) → u ∈ P →
      SatisfiesTheoremZ G 2 u := by
    intro P Q hPne hQne _hPQ_disj hPQ_union hPQ_join huP
    -- Every vertex in `Q` has eccentricity `2`.
    have hecc_Q : ∀ q ∈ Q, G.eccent q = (2 : ℕ∞) := by
      intro q hqQ
      apply le_antisymm
      · rw [SimpleGraph.eccent_le_iff]
        intro v
        have hvPQ : v ∈ P ∪ Q := by rw [hPQ_union]; exact Finset.mem_univ v
        rcases Finset.mem_union.mp hvPQ with hvP | hvQ
        · exact (edist_le_one_of_adj (hPQ_join v hvP q hqQ).symm).trans (by norm_num)
        · obtain ⟨p, hpP⟩ := hPne
          calc G.edist q v
              ≤ G.edist q p + G.edist p v := G.edist_triangle
            _ ≤ 1 + 1 := by
                gcongr
                · exact edist_le_one_of_adj (hPQ_join p hpP q hqQ).symm
                · exact edist_le_one_of_adj (hPQ_join p hpP v hvQ)
            _ = 2 := by norm_num
      · have hle : G.radius ≤ G.eccent q := G.radius_le_eccent
        rw [radius_eq_coe_toNat hconn, hrad] at hle
        exact hle
    -- `2 ≤ Q.card`: otherwise the unique vertex of `Q` would have eccentricity `≤ 1`.
    have hQcard2 : 2 ≤ Q.card := by
      by_contra hlt
      have hQ1 : Q.card = 1 := by
        have hpos := Finset.card_pos.mpr hQne
        omega
      obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hQ1
      have hecc1 : G.eccent q ≤ 1 := by
        rw [SimpleGraph.eccent_le_iff]
        intro v
        by_cases hvq : v = q
        · subst hvq; simp
        · have hvP : v ∈ P := by
            have hvPQ : v ∈ P ∪ {q} := by rw [hPQ_union]; exact Finset.mem_univ v
            rcases Finset.mem_union.mp hvPQ with hvP | hvQ
            · exact hvP
            · exact (hvq (Finset.mem_singleton.mp hvQ)).elim
          exact edist_le_one_of_adj (hPQ_join v hvP q (Finset.mem_singleton_self q)).symm
      have hecc2 := hecc_Q q (Finset.mem_singleton_self q)
      rw [hecc2] at hecc1
      exact absurd hecc1 (by decide)
    -- Choose any `c ∈ Q`.
    obtain ⟨c, hcQ⟩ := hQne
    have hcu : G.Adj c u := (hPQ_join u huP c hcQ).symm
    have hdcu : G.dist c u ≤ 2 - 1 := by
      rw [dist_eq_one_of_adj hcu]
    -- `c` is a non-cut-vertex of `G` because `Q.erase c` and `P` are both nonempty and joined.
    have hc_not_cut : (G.induce ({c}ᶜ : Set α)).Connected := by
      have hQ'_ne : (Q.erase c).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hcQ]
        omega
      obtain ⟨q', hq'⟩ := hQ'_ne
      have hq'c : q' ≠ c := (Finset.mem_erase.mp hq').1
      have hq'Q : q' ∈ Q := (Finset.mem_erase.mp hq').2
      have huc : u ≠ c := hcu.ne'
      have : Nonempty ↥({c}ᶜ : Set α) := ⟨⟨u, huc⟩⟩
      refine ⟨fun x y => ?_⟩
      have hto_u : ∀ z : ↥({c}ᶜ : Set α),
          (G.induce ({c}ᶜ : Set α)).Reachable z ⟨u, huc⟩ := by
        intro z
        have hzPQ : z.1 ∈ P ∪ Q := by rw [hPQ_union]; exact Finset.mem_univ z.1
        rcases Finset.mem_union.mp hzPQ with hzP | hzQ
        · have hzq' : (G.induce ({c}ᶜ : Set α)).Adj z ⟨q', hq'c⟩ := hPQ_join z.1 hzP q' hq'Q
          have hq'u : (G.induce ({c}ᶜ : Set α)).Adj ⟨q', hq'c⟩ ⟨u, huc⟩ :=
            (hPQ_join u huP q' hq'Q).symm
          exact hzq'.reachable.trans hq'u.reachable
        · exact SimpleGraph.Adj.reachable (show (G.induce ({c}ᶜ : Set α)).Adj z ⟨u, huc⟩ from
            (hPQ_join u huP z.1 hzQ).symm)
      exact (hto_u x).trans (hto_u y).symm
    -- Now construct `T = {c, u, w}` for every `w` at distance `2` from `c`.
    refine ⟨c, hecc_Q c hcQ, hdcu, ?_⟩
    intro w hdw
    have hwc : w ≠ c := by
      intro hEq; subst hEq; simp at hdw
    have hncw : ¬ G.Adj c w := by
      intro hadj
      have := dist_eq_one_of_adj hadj
      omega
    have hwQ : w ∈ Q := by
      have hwPQ : w ∈ P ∪ Q := by rw [hPQ_union]; exact Finset.mem_univ w
      rcases Finset.mem_union.mp hwPQ with hwP | hwQ
      · exact (hncw (hPQ_join w hwP c hcQ).symm).elim
      · exact hwQ
    have huw : G.Adj u w := hPQ_join u huP w hwQ
    have hcu_ne : c ≠ u := hcu.ne
    have huw_ne : u ≠ w := huw.ne
    let T : Finset α := insert w (insert c ({u} : Finset α))
    have hT_tree_card : (G.induce (T : Set α)).IsTree ∧ T.card = ({u} : Finset α).card + 2 := by
      apply IsTree.induce_insert_two_of_unique_adj (isTree_induce_singleton G u)
      · simp [hcu_ne]
      · simp [huw_ne.symm]
      · exact hwc.symm
      · exact hncw
      · exact Finset.mem_singleton_self u
      · exact hcu
      · intro b hb _
        exact Finset.mem_singleton.mp hb
      · exact Finset.mem_singleton_self u
      · exact huw.symm
      · intro b hb _
        exact Finset.mem_singleton.mp hb
    have hT_filter : T.filter (G.Adj c) = {u} := by
      ext z
      simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hcz⟩
        · exact (hncw hcz).elim
        · exact (G.irrefl hcz).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), hcu⟩
    refine ⟨T, by simp [T], by simp [T], ?_, hT_tree_card.1, ?_,
      c, by simp [T], hcu_ne, hwc.symm, by simp, ?_, hc_not_cut⟩
    · rw [hT_tree_card.2]
      simp
    · intro v hvT hvw
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with rfl | rfl | rfl
      · exact (hvw rfl).elim
      · simp
      · exact hdcu
    · rw [hT_filter]
      simp
  have huAB : u ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ u
  rcases Finset.mem_union.mp huAB with huA | huB
  · exact hmain A B hAne hBne hdisj hunion hjoin huA
  · exact hmain B A hBne hAne hdisj.symm (by rw [Finset.union_comm, hunion])
      (fun b hb a ha => (hjoin a ha b hb).symm) huB

end CographAndTheoremZTwo

end WrittenOnTheWallII.GraphConjecture84
