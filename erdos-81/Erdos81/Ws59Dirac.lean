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

public import Erdos81.Defs

/-!
# Dirac's theorem and perfect elimination orderings for chordal graphs

This file proves Dirac's 1961 characterization of simplicial vertices in finite chordal graphs,
perfect elimination orderings ending in a prescribed clique, and the resulting degree bound.
-/

@[expose] public section

namespace Ws59Dirac

open SimpleGraph

/-- Pulling back a chordal graph along an injective map yields a chordal graph. -/
theorem isChordal_comap {V W : Type*} {G : SimpleGraph V} (hG : G.IsChordal) (f : W ↪ V) :
    (G.comap f).IsChordal := by
  intro k hk ⟨e⟩
  refine hG k hk ⟨⟨e.toEmbedding.trans f, ?_⟩⟩
  intro a b
  simpa [SimpleGraph.comap_adj] using e.map_adj_iff (v := a) (w := b)

/-- Every induced subgraph of a chordal graph is chordal. -/
theorem isChordal_induce {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal) (S : Set V) :
    (G.induce S).IsChordal :=
  isChordal_comap hG (Function.Embedding.subtype (· ∈ S))

/-- A chordal graph contains no induced 4-cycle. -/
theorem isChordal_no_C4 {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal) {u v x y : V}
    (huv : u ≠ v) (hxy : x ≠ y) (hnuv : ¬ G.Adj u v) (hnxy : ¬ G.Adj x y)
    (hux : G.Adj u x) (huy : G.Adj u y) (hvx : G.Adj v x) (hvy : G.Adj v y) : False := by
  let g : Fin 4 → V
    | 0 => u
    | 1 => x
    | 2 => v
    | 3 => y
  have hginj : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [g] at hab ⊢
    · exact absurd hab hux.ne
    · exact absurd hab huv
    · exact absurd hab huy.ne
    · exact absurd hab.symm hux.ne
    · exact absurd hab.symm hvx.ne
    · exact absurd hab hxy
    · exact absurd hab.symm huv
    · exact absurd hab hvx.ne
    · exact absurd hab hvy.ne
    · exact absurd hab.symm huy.ne
    · exact absurd hab.symm hxy
    · exact absurd hab.symm hvy.ne
  refine hG 4 le_rfl ⟨⟨⟨g, hginj⟩, ?_⟩⟩
  intro a b
  change G.Adj (g a) (g b) ↔ (cycleGraph 4).Adj a b
  fin_cases a <;> fin_cases b <;> dsimp only [g]
  all_goals rw [SimpleGraph.cycleGraph_adj (n := 2)]
  all_goals first
    | exact iff_of_false (G.loopless.irrefl _) (by decide)
    | exact iff_of_true hux (by decide)
    | exact iff_of_true hux.symm (by decide)
    | exact iff_of_true huy (by decide)
    | exact iff_of_true huy.symm (by decide)
    | exact iff_of_true hvx (by decide)
    | exact iff_of_true hvx.symm (by decide)
    | exact iff_of_true hvy (by decide)
    | exact iff_of_true hvy.symm (by decide)
    | exact iff_of_false hnuv (by decide)
    | exact iff_of_false (fun h => hnuv h.symm) (by decide)
    | exact iff_of_false hnxy (by decide)
    | exact iff_of_false (fun h => hnxy h.symm) (by decide)

/-- A vertex is simplicial if its open neighborhood is a clique. -/
def IsSimplicial {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  G.IsClique (G.neighborSet v)

section WalkHelpers

private def walkTake {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ), G.Walk u (p.getVert i)
  | _, _, .nil, 0 => .nil
  | _, _, .cons _ _, 0 => .nil
  | _, _, .nil, _ + 1 => .nil
  | _, _, .cons h q, i + 1 => .cons h (walkTake q i)

private lemma walkTake_length {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {i : ℕ}, i ≤ p.length → (walkTake p i).length = i
  | _, _, .nil, 0, _ => rfl
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .nil, _ + 1, hi => by simp at hi
  | _, _, .cons _ q, i + 1, hi =>
    congrArg Nat.succ (walkTake_length q (Nat.le_of_succ_le_succ hi))

private lemma walkTake_support_subset {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) {w : V}, w ∈ (walkTake p i).support → w ∈ p.support
  | _, _, .nil, 0, _, hw => hw
  | _, _, .cons _ _, 0, w, hw => by
    simp only [walkTake, Walk.support, List.mem_singleton] at hw
    subst hw
    exact Walk.start_mem_support _
  | _, _, .nil, _ + 1, _, hw => hw
  | _, _, .cons h q, i + 1, w, hw => by
    simp only [walkTake, Walk.support, List.mem_cons] at hw ⊢
    rcases hw with rfl | hw
    · exact Or.inl rfl
    · exact Or.inr (walkTake_support_subset q i hw)

private def walkDrop {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ), G.Walk (p.getVert i) v
  | _, _, .nil, 0 => .nil
  | _, _, .cons h q, 0 => .cons h q
  | _, _, .nil, _ + 1 => .nil
  | _, _, .cons _ q, i + 1 => walkDrop q i

private lemma walkDrop_length {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {i : ℕ}, i ≤ p.length → (walkDrop p i).length = p.length - i
  | _, _, .nil, 0, _ => rfl
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .nil, _ + 1, hi => by simp at hi
  | _, _, .cons _ q, i + 1, hi =>
    (walkDrop_length q (Nat.le_of_succ_le_succ hi)).trans (Nat.succ_sub_succ q.length i).symm

private lemma walkDrop_support_subset {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) {w : V}, w ∈ (walkDrop p i).support → w ∈ p.support
  | _, _, .nil, 0, _, hw => hw
  | _, _, .cons _ _, 0, _, hw => hw
  | _, _, .nil, _ + 1, _, hw => hw
  | _, _, .cons _ q, i + 1, w, hw => by
    simp only [Walk.support_cons, List.mem_cons]
    exact Or.inr (walkDrop_support_subset q i hw)

private lemma walk_adj_getVert_succ {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {i : ℕ}, i < p.length → G.Adj (p.getVert i) (p.getVert (i + 1))
  | _, _, .nil, _, hi => by simp at hi
  | _, _, .cons h q, 0, _ => by
    simp only [Walk.getVert_zero, Walk.getVert_cons_succ]
    exact h
  | _, _, .cons _ q, i + 1, hi => walk_adj_getVert_succ q (Nat.lt_of_succ_lt_succ hi)

private lemma cycleGraph_adj_iff_lt {m : ℕ} {i j : Fin (m + 4)} (hij : i.1 < j.1) :
    (cycleGraph (m + 4)).Adj i j ↔ j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = m + 3) := by
  rw [cycleGraph_adj (n := m + 2)]
  have hone : (1 : Fin (m + 4)).1 = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro (h | h)
    · right
      have hv := congrArg Fin.val h
      simp only [Fin.sub_def, hone] at hv
      have hmod : (m + 4 - j.1 + i.1) % (m + 4) = m + 4 - j.1 + i.1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hv
      omega
    · left
      have hv := congrArg Fin.val h
      simp only [Fin.sub_def, hone] at hv
      have hmod : (m + 4 - i.1 + j.1) % (m + 4) = j.1 - i.1 := by
        have h1 : m + 4 - i.1 + j.1 = (m + 4) + (j.1 - i.1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv
      omega
  · rintro (h | ⟨hi, hj⟩)
    · right
      apply Fin.ext
      simp only [Fin.sub_def, hone]
      have h1 : m + 4 - i.1 + j.1 = (m + 4) + 1 := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · left
      apply Fin.ext
      simp only [Fin.sub_def, hone]
      have h1 : m + 4 - j.1 + i.1 = 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]

end WalkHelpers

section DiracHelpers

private def IsSep {V : Type*} (G : SimpleGraph V) (a b : V) (S : Finset V) : Prop :=
  a ∉ S ∧ b ∉ S ∧ ∀ p : G.Walk a b, ∃ w ∈ p.support, w ∈ S

private lemma exists_sep {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b) : ∃ S : Finset V, IsSep G a b S := by
  refine ⟨(Finset.univ.erase a).erase b, by simp, by simp, ?_⟩
  intro p
  cases p with
  | nil => exact absurd rfl hab
  | cons h1 q =>
    rename_i w
    cases q with
    | nil => exact absurd h1 hnadj
    | cons h2 r =>
      refine ⟨w, by simp, ?_⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => hnadj (h ▸ h1), h1.ne.symm⟩

private lemma exists_min_chordless_bridge {V : Type*} {G : SimpleGraph V}
    {A : Finset V} {x y : V}
    (hex : ∃ (u₁ u₂ : V) (p : G.Walk u₁ u₂),
      G.Adj x u₁ ∧ G.Adj u₂ y ∧ ∀ w ∈ p.support, w ∈ A) :
    ∃ (u₁ u₂ : V) (p : G.Walk u₁ u₂),
      G.Adj x u₁ ∧ G.Adj u₂ y ∧ (∀ w ∈ p.support, w ∈ A) ∧
      (∀ i j, i < j → j ≤ p.length → p.getVert i ≠ p.getVert j) ∧
      (∀ i j, i + 2 ≤ j → j ≤ p.length → ¬ G.Adj (p.getVert i) (p.getVert j)) ∧
      (∀ i, 0 < i → i ≤ p.length → ¬ G.Adj x (p.getVert i)) ∧
      (∀ i, i < p.length → ¬ G.Adj (p.getVert i) y) := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ (u₁ u₂ : V) (p : G.Walk u₁ u₂),
      G.Adj x u₁ ∧ G.Adj u₂ y ∧ (∀ w ∈ p.support, w ∈ A) ∧ p.length = n
  have hP : ∃ n, P n := by
    obtain ⟨u₁, u₂, p, hx, hy, hA⟩ := hex
    exact ⟨p.length, u₁, u₂, p, hx, hy, hA, rfl⟩
  let L := Nat.find hP
  obtain ⟨u₁, u₂, p, hx, hy, hA, hlen⟩ := Nat.find_spec hP
  have hmin : ∀ m < L, ¬ P m := fun m hm => Nat.find_min hP hm
  refine ⟨u₁, u₂, p, hx, hy, hA, ?_, ?_, ?_, ?_⟩
  · intro i j hij hj heq
    let q : G.Walk u₁ u₂ := (walkTake p i).append ((walkDrop p j).copy heq.symm rfl)
    have hqA : ∀ w ∈ q.support, w ∈ A := by
      intro w hw
      rw [Walk.mem_support_append_iff] at hw
      rcases hw with h1 | h2
      · exact hA w (walkTake_support_subset p i h1)
      · rw [Walk.support_copy] at h2
        exact hA w (walkDrop_support_subset p j h2)
    have hqlen : q.length < L := by
      simp only [q, Walk.length_append, Walk.length_copy]
      rw [walkTake_length p (by omega), walkDrop_length p hj]
      omega
    exact hmin q.length hqlen ⟨u₁, u₂, q, hx, hy, hqA, rfl⟩
  · intro i j hij hj hadj
    let q : G.Walk u₁ u₂ := (walkTake p i).append (.cons hadj (walkDrop p j))
    have hqA : ∀ w ∈ q.support, w ∈ A := by
      intro w hw
      rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hw
      rcases hw with h1 | rfl | h2
      · exact hA w (walkTake_support_subset p i h1)
      · exact hA _ (Walk.getVert_mem_support p i)
      · exact hA w (walkDrop_support_subset p j h2)
    have hqlen : q.length < L := by
      simp only [q, Walk.length_append, Walk.length_cons]
      rw [walkTake_length p (by omega), walkDrop_length p hj]
      omega
    exact hmin q.length hqlen ⟨u₁, u₂, q, hx, hy, hqA, rfl⟩
  · intro i hi hiL hadj
    let q : G.Walk (p.getVert i) u₂ := walkDrop p i
    have hqA : ∀ w ∈ q.support, w ∈ A := fun w hw => hA w (walkDrop_support_subset p i hw)
    have hqlen : q.length < L := by
      rw [walkDrop_length p hiL]
      omega
    exact hmin q.length hqlen ⟨p.getVert i, u₂, q, hadj, hy, hqA, rfl⟩
  · intro i hi hadj
    let q : G.Walk u₁ (p.getVert i) := walkTake p i
    have hqA : ∀ w ∈ q.support, w ∈ A := fun w hw => hA w (walkTake_support_subset p i hw)
    have hqlen : q.length < L := by
      rw [walkTake_length p (by omega)]
      omega
    exact hmin q.length hqlen ⟨u₁, p.getVert i, q, hx, hadj, hqA, rfl⟩

private lemma chordal_no_two_bridges {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal)
    {A B : Finset V} {x y : V}
    (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hxA : x ∉ A) (hyA : y ∉ A) (hxB : x ∉ B) (hyB : y ∉ B)
    (hAB : Disjoint A B) (hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hexA : ∃ (u₁ u₂ : V) (p : G.Walk u₁ u₂),
      G.Adj x u₁ ∧ G.Adj u₂ y ∧ ∀ w ∈ p.support, w ∈ A)
    (hexB : ∃ (v₁ v₂ : V) (q : G.Walk v₁ v₂),
      G.Adj y v₁ ∧ G.Adj v₂ x ∧ ∀ w ∈ q.support, w ∈ B) : False := by
  obtain ⟨u₁, u₂, p, hxu₁, hu₂y, hpA, hp_inj, hp_nochord, hp_nox, hp_noy⟩ :=
    exists_min_chordless_bridge hexA
  obtain ⟨v₁, v₂, q, hyv₁, hv₂x, hqB, hq_inj, hq_nochord, hq_noy, hq_nox⟩ :=
    exists_min_chordless_bridge hexB
  set L₁ := p.length
  set L₂ := q.length
  set k := L₁ + L₂ + 4
  let f : Fin k → V := fun i =>
    if i.1 = 0 then x
    else if i.1 ≤ L₁ + 1 then p.getVert (i.1 - 1)
    else if i.1 = L₁ + 2 then y
    else q.getVert (i.1 - (L₁ + 3))
  have hf0 : ∀ i : Fin k, i.1 = 0 → f i = x := fun i hi => by
    dsimp only [f]; rw [ite_eq_left hi]
  have hfA : ∀ i : Fin k, 1 ≤ i.1 → i.1 ≤ L₁ + 1 → f i = p.getVert (i.1 - 1) := fun i h1 h2 => by
    dsimp only [f]; rw [ite_eq_right (by omega), ite_eq_left h2]
  have hf2 : ∀ i : Fin k, i.1 = L₁ + 2 → f i = y := fun i hi => by
    dsimp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi]
  have hfB : ∀ i : Fin k, L₁ + 3 ≤ i.1 → f i = q.getVert (i.1 - (L₁ + 3)) := fun i h1 => by
    dsimp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hf_memA : ∀ i : Fin k, 1 ≤ i.1 → i.1 ≤ L₁ + 1 → f i ∈ A := fun i h1 h2 => by
    rw [hfA i h1 h2]; exact hpA _ (Walk.getVert_mem_support p _)
  have hf_memB : ∀ i : Fin k, L₁ + 3 ≤ i.1 → f i ∈ B := fun i h1 => by
    rw [hfB i h1]; exact hqB _ (Walk.getVert_mem_support q _)
  have hfinj : Function.Injective f := by
    have hlt : ∀ i j : Fin k, i.1 < j.1 → f i ≠ f j := by
      intro i j hij
      by_cases hi0 : i.1 = 0
      · rw [hf0 i hi0]
        by_cases hj1 : j.1 ≤ L₁ + 1
        · exact fun h => hxA (h ▸ hf_memA j (by omega) hj1)
        · by_cases hj2 : j.1 = L₁ + 2
          · rw [hf2 j hj2]; exact hxy
          · exact fun h => hxB (h ▸ hf_memB j (by omega))
      · by_cases hi1 : i.1 ≤ L₁ + 1
        · by_cases hj1 : j.1 ≤ L₁ + 1
          · rw [hfA i (by omega) hi1, hfA j (by omega) hj1]
            exact hp_inj (i.1 - 1) (j.1 - 1) (by omega) (by omega)
          · by_cases hj2 : j.1 = L₁ + 2
            · rw [hf2 j hj2]
              exact fun h => hyA (h ▸ hf_memA i (by omega) hi1)
            · exact fun h => Finset.disjoint_left.mp hAB (hf_memA i (by omega) hi1)
                (h ▸ hf_memB j (by omega))
        · by_cases hi2 : i.1 = L₁ + 2
          · rw [hf2 i hi2]
            exact fun h => hyB (h ▸ hf_memB j (by omega))
          · rw [hfB i (by omega), hfB j (by omega)]
            exact hq_inj (i.1 - (L₁ + 3)) (j.1 - (L₁ + 3)) (by omega) (by omega)
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact absurd hij (hlt i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (hlt j i h)
  have hadj_lt : ∀ i j : Fin k, i.1 < j.1 →
      (G.Adj (f i) (f j) ↔ j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 = L₁ + L₂ + 3)) := by
    intro i j hij
    by_cases hi0 : i.1 = 0
    · rw [hf0 i hi0]
      by_cases hj1 : j.1 ≤ L₁ + 1
      · rw [hfA j (by omega) hj1]
        constructor
        · intro hadj
          by_cases hj' : j.1 = 1
          · left; omega
          · exact absurd hadj (hp_nox (j.1 - 1) (by omega) (by omega))
        · rintro (h | ⟨_, h⟩)
          · have : j.1 - 1 = 0 := by omega
            rw [this, Walk.getVert_zero]
            exact hxu₁
          · omega
      · by_cases hj2 : j.1 = L₁ + 2
        · rw [hf2 j hj2]
          constructor
          · intro hadj; exact absurd hadj hnxy
          · rintro (h | ⟨_, h⟩) <;> omega
        · rw [hfB j (by omega)]
          constructor
          · intro hadj
            by_cases hj' : j.1 = L₁ + L₂ + 3
            · right; exact ⟨hi0, hj'⟩
            · exact absurd hadj.symm (hq_nox (j.1 - (L₁ + 3)) (by omega))
          · rintro (h | ⟨_, h⟩)
            · omega
            · have : j.1 - (L₁ + 3) = q.length := by omega
              rw [this, Walk.getVert_length]
              exact hv₂x.symm
    · by_cases hi1 : i.1 ≤ L₁ + 1
      · by_cases hj1 : j.1 ≤ L₁ + 1
        · rw [hfA i (by omega) hi1, hfA j (by omega) hj1]
          constructor
          · intro hadj
            by_cases hstep : j.1 = i.1 + 1
            · left; exact hstep
            · exact absurd hadj (hp_nochord (i.1 - 1) (j.1 - 1) (by omega) (by omega))
          · rintro (h | ⟨h, _⟩)
            · have : j.1 - 1 = (i.1 - 1) + 1 := by omega
              rw [this]
              exact walk_adj_getVert_succ p (by omega)
            · exact absurd h hi0
        · by_cases hj2 : j.1 = L₁ + 2
          · rw [hfA i (by omega) hi1, hf2 j hj2]
            constructor
            · intro hadj
              by_cases hi' : i.1 = L₁ + 1
              · left; omega
              · exact absurd hadj (hp_noy (i.1 - 1) (by omega))
            · rintro (h | ⟨h, _⟩)
              · have : i.1 - 1 = p.length := by omega
                rw [this, Walk.getVert_length]
                exact hu₂y
              · exact absurd h hi0
          · constructor
            · intro hadj
              exact absurd hadj (hnoAB _ (hf_memA i (by omega) hi1) _ (hf_memB j (by omega)))
            · rintro (h | ⟨h, _⟩) <;> omega
      · by_cases hi2 : i.1 = L₁ + 2
        · rw [hf2 i hi2, hfB j (by omega)]
          constructor
          · intro hadj
            by_cases hj' : j.1 = L₁ + 3
            · left; omega
            · exact absurd hadj (hq_noy (j.1 - (L₁ + 3)) (by omega) (by omega))
          · rintro (h | ⟨h, _⟩)
            · have : j.1 - (L₁ + 3) = 0 := by omega
              rw [this, Walk.getVert_zero]
              exact hyv₁
            · exact absurd h hi0
        · rw [hfB i (by omega), hfB j (by omega)]
          constructor
          · intro hadj
            by_cases hstep : j.1 = i.1 + 1
            · left; exact hstep
            · exact absurd hadj
                (hq_nochord (i.1 - (L₁ + 3)) (j.1 - (L₁ + 3)) (by omega) (by omega))
          · rintro (h | ⟨h, _⟩)
            · have : j.1 - (L₁ + 3) = (i.1 - (L₁ + 3)) + 1 := by omega
              rw [this]
              exact walk_adj_getVert_succ q (by omega)
            · exact absurd h hi0
  refine hG k (by omega) ⟨⟨⟨f, hfinj⟩, ?_⟩⟩
  intro i j
  change G.Adj (f i) (f j) ↔ (cycleGraph k).Adj i j
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · rw [hadj_lt i j h, cycleGraph_adj_iff_lt h]
  · have : i = j := Fin.ext h
    subst this
    simp
  · rw [G.adj_comm, (cycleGraph k).adj_comm, hadj_lt j i h, cycleGraph_adj_iff_lt h]

private lemma min_sep_isClique {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsChordal) {a b : V} {S : Finset V}
    (hS : IsSep G a b S) (hmin : ∀ x ∈ S, ¬ IsSep G a b (S.erase x)) :
    G.IsClique (S : Set V) := by
  classical
  let Ca : Finset V := Finset.univ.filter fun u =>
    ∃ p : G.Walk a u, ∀ w ∈ p.support, w ∉ S
  let Cb : Finset V := Finset.univ.filter fun u =>
    ∃ p : G.Walk b u, ∀ w ∈ p.support, w ∉ S
  have hCa_disj_S : Disjoint Ca S := by
    rw [Finset.disjoint_left]
    intro u hu huS
    simp only [Ca, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨p, hp⟩ := hu
    exact hp u p.end_mem_support huS
  have hCb_disj_S : Disjoint Cb S := by
    rw [Finset.disjoint_left]
    intro u hu huS
    simp only [Cb, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨p, hp⟩ := hu
    exact hp u p.end_mem_support huS
  have hCa_disj_Cb : Disjoint Ca Cb := by
    rw [Finset.disjoint_left]
    intro u hua hub
    simp only [Ca, Cb, Finset.mem_filter, Finset.mem_univ, true_and] at hua hub
    obtain ⟨pa, hpa⟩ := hua
    obtain ⟨pb, hpb⟩ := hub
    obtain ⟨w, hw, hwS⟩ := hS.2.2 (pa.append pb.reverse)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
    rcases hw with h1 | h2
    · exact hpa w h1 hwS
    · exact hpb w h2 hwS
  have hno_Ca_Cb : ∀ u ∈ Ca, ∀ v ∈ Cb, ¬ G.Adj u v := by
    intro u hu v hv huv
    simp only [Ca, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨pa, hpa⟩ := hu
    have hvS : v ∉ S := Finset.disjoint_left.mp hCb_disj_S hv
    have hvCa : v ∈ Ca := by
      simp only [Ca, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨pa.concat huv, ?_⟩
      intro w hw
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with h1 | rfl
      · exact hpa w h1
      · exact hvS
    exact Finset.disjoint_left.mp hCa_disj_Cb hvCa hv
  have hS_adj : ∀ x ∈ S, (∃ u ∈ Ca, G.Adj x u) ∧ (∃ v ∈ Cb, G.Adj x v) := by
    intro x hxS
    have hns := hmin x hxS
    simp only [IsSep, Finset.mem_erase, not_and, not_forall, not_exists] at hns
    have ha_not : a ≠ x → a ∉ S := fun _ => hS.1
    have hb_not : b ≠ x → b ∉ S := fun _ => hS.2.1
    obtain ⟨p0, hp0⟩ := hns ha_not hb_not
    let q := p0.toPath
    have hq_avoids : ∀ w ∈ q.1.support, w ∉ S.erase x := fun w hw => by
      have hw0 := Walk.support_toPath_subset_support p0 hw
      intro hmem
      have hm := Finset.mem_erase.mp hmem
      exact hp0 w hw0 hm.1 hm.2
    obtain ⟨w0, hw0q, hw0S⟩ := hS.2.2 q.1
    have hwx : w0 = x := by
      by_contra hne
      exact hq_avoids w0 hw0q (Finset.mem_erase.mpr ⟨hne, hw0S⟩)
    have hxq : x ∈ q.1.support := hwx ▸ hw0q
    constructor
    · let r := (q.1.takeUntil x hxq).reverse
      have hr_nodup : r.support.Nodup := by
        rw [Walk.support_reverse, List.nodup_reverse]
        exact (q.2.takeUntil hxq).support_nodup
      have hxa : x ≠ a := fun h => hS.1 (h ▸ hxS)
      cases hr : r with
      | nil => exact absurd rfl hxa
      | cons hadj tail =>
        rename_i u
        rw [hr, Walk.support_cons, List.nodup_cons] at hr_nodup
        have htail_avoids : ∀ w ∈ tail.support, w ∉ S := by
          intro w hw hwS
          have hne : w ≠ x := fun h => hr_nodup.1 (h ▸ hw)
          have hwr : w ∈ r.support := by rw [hr]; simp [hw]
          rw [Walk.support_reverse, List.mem_reverse] at hwr
          exact hq_avoids w (Walk.support_takeUntil_subset_support q.1 hxq hwr)
            (Finset.mem_erase.mpr ⟨hne, hwS⟩)
        refine ⟨u, ?_, hadj⟩
        simp only [Ca, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨tail.reverse, fun w hw => ?_⟩
        rw [Walk.support_reverse, List.mem_reverse] at hw
        exact htail_avoids w hw
    · let r := q.1.dropUntil x hxq
      have hr_nodup : r.support.Nodup := (q.2.dropUntil hxq).support_nodup
      have hxb : x ≠ b := fun h => hS.2.1 (h ▸ hxS)
      cases hr : r with
      | nil => exact absurd rfl hxb
      | cons hadj tail =>
        rename_i v
        rw [hr, Walk.support_cons, List.nodup_cons] at hr_nodup
        have htail_avoids : ∀ w ∈ tail.support, w ∉ S := by
          intro w hw hwS
          have hne : w ≠ x := fun h => hr_nodup.1 (h ▸ hw)
          have hwr : w ∈ r.support := by rw [hr]; simp [hw]
          exact hq_avoids w (Walk.support_dropUntil_subset_support q.1 hxq hwr)
            (Finset.mem_erase.mpr ⟨hne, hwS⟩)
        refine ⟨v, ?_, hadj⟩
        simp only [Cb, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨tail.reverse, fun w hw => ?_⟩
        rw [Walk.support_reverse, List.mem_reverse] at hw
        exact htail_avoids w hw
  have hCa_walk : ∀ u₁ ∈ Ca, ∀ u₂ ∈ Ca, ∃ p : G.Walk u₁ u₂, ∀ w ∈ p.support, w ∈ Ca := by
    intro u₁ hu₁ u₂ hu₂
    simp only [Ca, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    obtain ⟨p₁, hp₁⟩ := hu₁
    obtain ⟨p₂, hp₂⟩ := hu₂
    refine ⟨p₁.reverse.append p₂, fun w hw => ?_⟩
    simp only [Ca, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
    rcases hw with h1 | h2
    · exact ⟨p₁.takeUntil w h1, fun z hz => hp₁ z (Walk.support_takeUntil_subset_support p₁ h1 hz)⟩
    · exact ⟨p₂.takeUntil w h2, fun z hz => hp₂ z (Walk.support_takeUntil_subset_support p₂ h2 hz)⟩
  have hCb_walk : ∀ v₁ ∈ Cb, ∀ v₂ ∈ Cb, ∃ q : G.Walk v₁ v₂, ∀ w ∈ q.support, w ∈ Cb := by
    intro v₁ hv₁ v₂ hv₂
    simp only [Cb, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    obtain ⟨q₁, hq₁⟩ := hv₁
    obtain ⟨q₂, hq₂⟩ := hv₂
    refine ⟨q₁.reverse.append q₂, fun w hw => ?_⟩
    simp only [Cb, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
    rcases hw with h1 | h2
    · exact ⟨q₁.takeUntil w h1, fun z hz => hq₁ z (Walk.support_takeUntil_subset_support q₁ h1 hz)⟩
    · exact ⟨q₂.takeUntil w h2, fun z hz => hq₂ z (Walk.support_takeUntil_subset_support q₂ h2 hz)⟩
  intro x hx y hy hxy
  by_contra hnxy
  obtain ⟨⟨u₁, hu₁, hxu₁⟩, ⟨v₂, hv₂, hxv₂⟩⟩ := hS_adj x hx
  obtain ⟨⟨u₂, hu₂, hyu₂⟩, ⟨v₁, hv₁, hyv₁⟩⟩ := hS_adj y hy
  obtain ⟨p, hp⟩ := hCa_walk u₁ hu₁ u₂ hu₂
  obtain ⟨q, hq⟩ := hCb_walk v₁ hv₁ v₂ hv₂
  exact chordal_no_two_bridges hG hxy hnxy
    (Finset.disjoint_right.mp hCa_disj_S hx)
    (Finset.disjoint_right.mp hCa_disj_S hy)
    (Finset.disjoint_right.mp hCb_disj_S hx)
    (Finset.disjoint_right.mp hCb_disj_S hy)
    hCa_disj_Cb hno_Ca_Cb
    ⟨u₁, u₂, p, hxu₁, hyu₂.symm, hp⟩
    ⟨v₁, v₂, q, hyv₁, hxv₂.symm, hq⟩

private lemma exists_two_nonadj_simplicial_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      Fintype.card V = n → G.IsChordal → ¬ G.IsClique (Set.univ : Set V) →
      ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ IsSimplicial G u ∧ IsSimplicial G v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G hcard hG hnc
    classical
    have hex_nonadj : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra h
      push Not at h
      exact hnc fun a _ b _ hab => h a b hab
    obtain ⟨a, b, hab, hnab⟩ := hex_nonadj
    let seps : Finset (Finset V) := Finset.univ.filter (IsSep G a b)
    have hseps_ne : seps.Nonempty := by
      obtain ⟨S₀, hS₀⟩ := exists_sep hab hnab
      exact ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀⟩⟩
    obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image seps Finset.card hseps_ne
    have hS : IsSep G a b S := (Finset.mem_filter.mp hS_mem).2
    have hS_incl_min : ∀ x ∈ S, ¬ IsSep G a b (S.erase x) := by
      intro x hxS hsep
      have hmem : S.erase x ∈ seps := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsep⟩
      have hle := hS_min (S.erase x) hmem
      have hlt : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem hxS
      omega
    have hS_clique : G.IsClique (S : Set V) := min_sep_isClique hG hS hS_incl_min
    let Ca : Finset V := Finset.univ.filter fun u =>
      ∃ p : G.Walk a u, ∀ w ∈ p.support, w ∉ S
    let Cb : Finset V := Finset.univ.filter fun u =>
      ∃ p : G.Walk b u, ∀ w ∈ p.support, w ∉ S
    have haCa : a ∈ Ca := by
      simp only [Ca, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨.nil, fun w hw => by simp only [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hS.1⟩
    have hbCb : b ∈ Cb := by
      simp only [Cb, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨.nil, fun w hw => by simp only [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hS.2.1⟩
    have hCa_disj_Cb : Disjoint Ca Cb := by
      rw [Finset.disjoint_left]
      intro u hua hub
      simp only [Ca, Cb, Finset.mem_filter, Finset.mem_univ, true_and] at hua hub
      obtain ⟨pa, hpa⟩ := hua
      obtain ⟨pb, hpb⟩ := hub
      obtain ⟨w, hw, hwS⟩ := hS.2.2 (pa.append pb.reverse)
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
      rcases hw with h1 | h2
      · exact hpa w h1 hwS
      · exact hpb w h2 hwS
    have hCa_nb : ∀ u ∈ Ca, ∀ w, G.Adj u w → w ∈ Ca ∪ S := by
      intro u hu w huw
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ hwS
      · apply Finset.mem_union_left
        simp only [Ca, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        obtain ⟨p, hp⟩ := hu
        refine ⟨p.concat huw, fun z hz => ?_⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with h1 | rfl
        · exact hp z h1
        · exact hwS
    have hCb_nb : ∀ u ∈ Cb, ∀ w, G.Adj u w → w ∈ Cb ∪ S := by
      intro u hu w huw
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ hwS
      · apply Finset.mem_union_left
        simp only [Cb, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        obtain ⟨p, hp⟩ := hu
        refine ⟨p.concat huw, fun z hz => ?_⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with h1 | rfl
        · exact hp z h1
        · exact hwS
    have find_simp : ∀ (C : Finset V), C.Nonempty → (∀ u ∈ C, ∀ w, G.Adj u w → w ∈ C ∪ S) →
        (∃ z : V, z ∉ C ∪ S) → ∃ u ∈ C, IsSimplicial G u := by
      intro C hCne hCnb ⟨z, hz⟩
      let A : Set V := ((C ∪ S : Finset V) : Set V)
      let GA : SimpleGraph A := G.induce A
      have hcardA : Fintype.card A < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          fun hsurj => by
            obtain ⟨⟨w, hw⟩, rfl⟩ := hsurj z
            exact hz hw
      have lift_simp : ∀ u ∈ C, (huA : u ∈ A) → IsSimplicial GA ⟨u, huA⟩ → IsSimplicial G u := by
        intro u huC huA hsimp w₁ hw₁ w₂ hw₂ hwne
        have hw₁A : w₁ ∈ A := hCnb u huC w₁ hw₁
        have hw₂A : w₂ ∈ A := hCnb u huC w₂ hw₂
        have hneA : (⟨w₁, hw₁A⟩ : A) ≠ ⟨w₂, hw₂A⟩ := fun h => hwne (congrArg Subtype.val h)
        exact hsimp hw₁ hw₂ hneA
      by_cases hA_clq : GA.IsClique (Set.univ : Set A)
      · obtain ⟨u, huC⟩ := hCne
        have huA : u ∈ A := Finset.mem_union_left S huC
        refine ⟨u, huC, lift_simp u huC huA ?_⟩
        intro w₁ _ w₂ _ hne
        exact hA_clq (Set.mem_univ w₁) (Set.mem_univ w₂) hne
      · obtain ⟨u₁, u₂, hne, hnadj, hs₁, hs₂⟩ :=
          ih (Fintype.card A) hcardA rfl (isChordal_induce hG A) hA_clq
        by_cases hu₁S : u₁.1 ∈ S
        · by_cases hu₂S : u₂.1 ∈ S
          · exact absurd (hS_clique hu₁S hu₂S (Subtype.coe_ne_coe.mpr hne)) hnadj
          · have hu₂C : u₂.1 ∈ C := by
              have hmem : u₂.1 ∈ C ∪ S := u₂.2
              exact (Finset.mem_union.mp hmem).resolve_right hu₂S
            exact ⟨u₂.1, hu₂C, lift_simp u₂.1 hu₂C u₂.2 hs₂⟩
        · have hu₁C : u₁.1 ∈ C := by
            have hmem : u₁.1 ∈ C ∪ S := u₁.2
            exact (Finset.mem_union.mp hmem).resolve_right hu₁S
          exact ⟨u₁.1, hu₁C, lift_simp u₁.1 hu₁C u₁.2 hs₁⟩
    obtain ⟨u, huCa, hsu⟩ := find_simp Ca ⟨a, haCa⟩ hCa_nb
      ⟨b, by simp [Finset.disjoint_right.mp hCa_disj_Cb hbCb, hS.2.1]⟩
    obtain ⟨v, hvCb, hsv⟩ := find_simp Cb ⟨b, hbCb⟩ hCb_nb
      ⟨a, by simp [Finset.disjoint_left.mp hCa_disj_Cb haCa, hS.1]⟩
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hCa_disj_Cb huCa (h ▸ hvCb)
    have hnuv : ¬ G.Adj u v := fun hadj => by
      have hvCaS := hCa_nb u huCa v hadj
      rcases Finset.mem_union.mp hvCaS with hvCa | hvS
      · exact Finset.disjoint_left.mp hCa_disj_Cb hvCa hvCb
      · simp only [Cb, Finset.mem_filter, Finset.mem_univ, true_and] at hvCb
        obtain ⟨pb, hpb⟩ := hvCb
        exact hpb v pb.end_mem_support hvS
    exact ⟨u, v, huv, hnuv, hsu, hsv⟩

end DiracHelpers

/-- Dirac's theorem (1961): every finite non-complete chordal graph has two non-adjacent
simplicial vertices. -/
theorem exists_two_nonadj_simplicial {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsChordal) (hnc : ¬ G.IsClique (Set.univ : Set V)) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ IsSimplicial G u ∧ IsSimplicial G v :=
  exists_two_nonadj_simplicial_aux (Fintype.card V) rfl hG hnc

/-- Every chordal graph on `Fin n` has a perfect elimination ordering ending in any prescribed
clique `C`. -/
theorem exists_peo_ending_in_clique {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsChordal)
    (C : Finset (Fin n)) (hC : G.IsClique (C : Set (Fin n))) :
    ∃ π : Fin n ≃ Fin n,
      (∀ i : Fin n, π i ∈ C ↔ n - C.card ≤ i.1) ∧
      ∀ i : Fin n, G.IsClique {u : Fin n | ∃ j : Fin n, i < j ∧ u = π j ∧ G.Adj (π i) (π j)} := by
  induction n with
  | zero =>
    refine ⟨Equiv.refl (Fin 0), fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    by_cases hCuniv : C = Finset.univ
    · subst hCuniv
      refine ⟨Equiv.refl (Fin (n + 1)), ?_, ?_⟩
      · intro i
        simp
      · intro i u hu v hv huv
        exact hC (Finset.mem_univ u) (Finset.mem_univ v) huv
    · have hCcard_lt : C.card < n + 1 := by
        have hlt : C.card < (Finset.univ : Finset (Fin (n + 1))).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hCuniv)
        simpa using hlt
      have hex_v0 : ∃ v₀ : Fin (n + 1), v₀ ∉ C ∧ IsSimplicial G v₀ := by
        by_cases hclq : G.IsClique (Set.univ : Set (Fin (n + 1)))
        · obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin (n + 1), v₀ ∉ C := by
            by_contra h
            push Not at h
            exact hCuniv (Finset.eq_univ_iff_forall.mpr h)
          exact ⟨v₀, hv₀, fun a _ b _ hab => hclq (Set.mem_univ a) (Set.mem_univ b) hab⟩
        · obtain ⟨u, v, huv, hnuv, hsu, hsv⟩ := exists_two_nonadj_simplicial hG hclq
          by_cases huC : u ∈ C
          · have hvC : v ∉ C := fun hvC => hnuv (hC huC hvC huv)
            exact ⟨v, hvC, hsv⟩
          · exact ⟨u, huC, hsu⟩
      obtain ⟨v₀, hv₀C, hv₀simp⟩ := hex_v0
      let e : Fin n ↪ Fin (n + 1) := Fin.succAboveEmb v₀
      let G' : SimpleGraph (Fin n) := G.comap e
      let C' : Finset (Fin n) := Finset.univ.filter fun x => e x ∈ C
      have hC'_img : C'.image e = C := by
        ext y
        simp only [Finset.mem_image, C', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro hyC
          have hyv₀ : y ≠ v₀ := fun h => hv₀C (h ▸ hyC)
          obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hyv₀
          exact ⟨x, by simpa [e, hx] using hyC, hx⟩
      have hC'_card : C'.card = C.card := by
        rw [← hC'_img, Finset.card_image_of_injective _ e.injective]
      have hC'_clq : G'.IsClique (C' : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, C', Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact hC hx hy (e.injective.ne hxy)
      obtain ⟨π', hπ'C, hπ'clq⟩ := ih (isChordal_comap hG e) C' hC'_clq
      let f : Fin (n + 1) → Fin (n + 1) := Fin.cases v₀ (fun i => e (π' i))
      have hfinj : Function.Injective f := by
        intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => rfl
          | succ j' =>
            simp only [f, Fin.cases_zero, Fin.cases_succ, e, Fin.succAboveEmb_apply] at hij
            exact absurd hij.symm (Fin.succAbove_ne v₀ (π' j'))
        | succ i' =>
          induction j using Fin.cases with
          | zero =>
            simp only [f, Fin.cases_zero, Fin.cases_succ, e, Fin.succAboveEmb_apply] at hij
            exact absurd hij (Fin.succAbove_ne v₀ (π' i'))
          | succ j' =>
            simp only [f, Fin.cases_succ] at hij
            exact congrArg Fin.succ (π'.injective (e.injective hij))
      let π : Fin (n + 1) ≃ Fin (n + 1) :=
        Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      refine ⟨π, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · have hπ0 : π 0 = v₀ := rfl
          rw [hπ0]
          simp only [hv₀C, false_iff, Fin.val_zero]
          omega
        · have hπs : π i'.succ = e (π' i') := rfl
          rw [hπs]
          have hmem : e (π' i') ∈ C ↔ π' i' ∈ C' := by
            simp [C']
          rw [hmem, hπ'C i', hC'_card, Fin.val_succ]
          omega
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · intro u hu v hv huv
          obtain ⟨j₁, -, rfl, hadj₁⟩ := hu
          obtain ⟨j₂, -, rfl, hadj₂⟩ := hv
          exact hv₀simp hadj₁ hadj₂ huv
        · intro u hu v hv huv
          obtain ⟨j₁, hj₁, rfl, hadj₁⟩ := hu
          obtain ⟨j₂, hj₂, rfl, hadj₂⟩ := hv
          obtain ⟨j₁', rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt hj₁)
          obtain ⟨j₂', rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt hj₂)
          have hj₁' : i' < j₁' := Fin.succ_lt_succ_iff.mp hj₁
          have hj₂' : i' < j₂' := Fin.succ_lt_succ_iff.mp hj₂
          have hπi : π i'.succ = e (π' i') := rfl
          have hπj₁ : π j₁'.succ = e (π' j₁') := rfl
          have hπj₂ : π j₂'.succ = e (π' j₂') := rfl
          rw [hπi, hπj₁] at hadj₁
          rw [hπi, hπj₂] at hadj₂
          rw [hπj₁, hπj₂] at huv ⊢
          have hne' : π' j₁' ≠ π' j₂' := fun h => huv (congrArg e h)
          exact hπ'clq i' ⟨j₁', hj₁', rfl, hadj₁⟩ ⟨j₂', hj₂', rfl, hadj₂⟩ hne'

/-- Every nonempty finite chordal graph has a simplicial vertex. -/
theorem exists_simplicial_of_nonempty {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsChordal) : ∃ v : V, IsSimplicial G v := by
  by_cases hclq : G.IsClique (Set.univ : Set V)
  · exact ⟨Classical.arbitrary V, fun a _ b _ hab => hclq (Set.mem_univ a) (Set.mem_univ b) hab⟩
  · obtain ⟨u, _, _, _, hsu, _⟩ := exists_two_nonadj_simplicial hG hclq
    exact ⟨u, hsu⟩

/-- Every nonempty finite chordal graph has a vertex whose closed neighborhood size is at most
any upper bound on its clique number. -/
theorem exists_vertex_deg_lt_cliqueNum {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsChordal) (ω : ℕ)
    (hω : ∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ ω) :
    ∃ v : V, G.degree v + 1 ≤ ω := by
  obtain ⟨v, hv⟩ := exists_simplicial_of_nonempty hG
  refine ⟨v, ?_⟩
  let S : Finset V := insert v (G.neighborFinset v)
  have hSclq : G.IsClique (S : Set V) := by
    intro a ha b hb hab
    simp only [S, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
      SimpleGraph.mem_neighborFinset] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hb
    · rcases hb with rfl | hb
      · exact ha.symm
      · exact hv ha hb hab
  have hv_not_mem : v ∉ G.neighborFinset v := by
    simp [SimpleGraph.mem_neighborFinset]
  have hcard : S.card = G.degree v + 1 := by
    rw [Finset.card_insert_of_notMem hv_not_mem, SimpleGraph.card_neighborFinset_eq_degree]
  rw [← hcard]
  exact hω S hSclq

end Ws59Dirac
