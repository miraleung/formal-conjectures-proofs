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
# Crown Supergraph Lemma and `s = 3` Cocktail-Party Branch for Conjecture 84

This file proves two structural results for finite connected graphs `G` with `rad(G) = 3` and
`largestInducedTreeSize G = 5`:
1. `crown_supergraph_blowup`: every induced dominating `crownGraph m` (`m ∈ {4, 5}`) forces `G`
   to be a pure clique blowup of `crownGraph 4` (`Q_3`) or `crownGraph 5` (`K_{5,5} - M`).
2. `extremal_s3_branchB`: if a minimum connected dominating set `D` induces an `s = 2` extremal
   graph (a clique blowup of a cocktail party graph `K_{2,…,2}`), then `G` contains an induced
   dominating `crownGraph 4`, and hence `IsExtremalGraph 3 G`.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture84

open SimpleGraph

/-! ### 1. General helpers: short distances, `Fin m` selection, and 6-tree contradictions -/

section Helpers

lemma dist_le_two_of_adj {α : Type*} {G : SimpleGraph α} {u v : α} (h : G.Adj u v) :
    G.dist u v ≤ 2 := by
  have h1 : G.dist u v = 1 := dist_eq_one_of_adj h
  omega

lemma dist_le_two_of_adj_adj {α : Type*} {G : SimpleGraph α} {u v w : α}
    (h1 : G.Adj u v) (h2 : G.Adj v w) :
    G.dist u w ≤ 2 := by
  simpa using G.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))

/-- Explicit 6-element vector indexed by `Fin 6` that reduces directly on `⟨k, _⟩` constructors. -/
def vec6 {α : Type*} (v0 v1 v2 v3 v4 v5 : α) : Fin 6 → α
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4
  | ⟨5, _⟩ => v5

lemma false_of_parent_six {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (htree : largestInducedTreeSize G = 5)
    (f : Fin 6 → α) (p : Fin 6 → Fin 6)
    (hp : ∀ i : Fin 6, 0 < i.val → (p i).val < i.val)
    (hadj_p : ∀ i : Fin 6, 0 < i.val → G.Adj (f i) (f (p i)))
    (hnon : ∀ i j : Fin 6, j.val < i.val → j ≠ p i → f j ≠ f i ∧ ¬ G.Adj (f i) (f j)) :
    False := by
  have hfinj : Function.Injective f := by
    have hlt : ∀ i j : Fin 6, i.val < j.val → f i ≠ f j := fun i j hij => by
      by_cases hpi : i = p j
      · rw [hpi]
        exact (G.ne_of_adj (hadj_p j (by omega))).symm
      · exact (hnon j i hij hpi).1
    intro i j hij
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (hlt i j h hij).elim
    · exact Fin.ext h
    · exact (hlt j i h hij.symm).elim
  have hle : 6 ≤ largestInducedTreeSize G :=
    card_le_largestInducedTreeSize_of_parent (by omega) f p hfinj hp hadj_p fun i j hji hadj => by
      by_contra hne
      exact (hnon i j hji hne).2 hadj
  omega

lemma exists_ne_two {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    ∃ k : Fin m, k ≠ i ∧ k ≠ j := by
  set S : Finset (Fin m) := Finset.univ \ {i, j}
  have hcard : 1 ≤ S.card := by
    have h2 : ({i, j} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
    have hle := Finset.le_card_sdiff ({i, j} : Finset (Fin m)) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hle
    have hS : S = Finset.univ \ {i, j} := rfl
    rw [hS]
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hk_not : k ∉ ({i, j} : Finset (Fin m)) := (Finset.mem_sdiff.mp hk).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
  exact ⟨k, hk_not.1, hk_not.2⟩

lemma exists_ne_three {m : ℕ} (hm : 4 ≤ m) (i j r : Fin m) :
    ∃ k : Fin m, k ≠ i ∧ k ≠ j ∧ k ≠ r := by
  set S : Finset (Fin m) := Finset.univ \ {i, j, r}
  have hcard : 1 ≤ S.card := by
    have h3 : ({i, j, r} : Finset (Fin m)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    have hle := Finset.le_card_sdiff ({i, j, r} : Finset (Fin m)) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hle
    have hS : S = Finset.univ \ {i, j, r} := rfl
    rw [hS]
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hk_not : k ∉ ({i, j, r} : Finset (Fin m)) := (Finset.mem_sdiff.mp hk).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
  exact ⟨k, hk_not.1, hk_not.2.1, hk_not.2.2⟩

lemma exists_pair_ne {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    ∃ j k : Fin m, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  have hcard : 2 ≤ (Finset.univ.erase i : Finset (Fin m)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj, k, hk, hjk⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase i).card)
  exact ⟨j, k, (Finset.mem_erase.mp hj).1, (Finset.mem_erase.mp hk).1, hjk⟩

lemma exists_three_ne {m : ℕ} (hm : 4 ≤ m) (r : Fin m) :
    ∃ u v t : Fin m, u ≠ r ∧ v ≠ r ∧ t ≠ r ∧ u ≠ v ∧ u ≠ t ∧ v ≠ t := by
  obtain ⟨u, v, hur, hvr, huv⟩ := exists_pair_ne (by omega : 3 ≤ m) r
  obtain ⟨t, htu, htv, htr⟩ := exists_ne_three hm u v r
  exact ⟨u, v, t, hur, hvr, htr, huv, htu.symm, htv.symm⟩

end Helpers

/-! ### 2. Crown Supergraph Lemma (`m ∈ {4, 5}`) -/

section CrownSupergraph

/-- Swapping sides in a crown embedding preserves injectivity, adjacency, and range. -/
def swapCrown {α : Type*} {m : ℕ} (c : Bool × Fin m → α) : Bool × Fin m → α :=
  fun x => c (!x.1, x.2)

lemma swapCrown_injective {α : Type*} {m : ℕ} {c : Bool × Fin m → α}
    (hc : Function.Injective c) : Function.Injective (swapCrown c) := by
  intro x y h
  have hxy := hc h
  obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
  refine Prod.ext ?_ h2
  cases hx : x.1 <;> cases hy : y.1 <;> simp_all

lemma swapCrown_adj {α : Type*} {m : ℕ} {G : SimpleGraph α} {c : Bool × Fin m → α}
    (hc_adj : ∀ x y, G.Adj (c x) (c y) ↔ (crownGraph m).Adj x y) (x y : Bool × Fin m) :
    G.Adj (swapCrown c x) (swapCrown c y) ↔ (crownGraph m).Adj x y := by
  rw [swapCrown, swapCrown, hc_adj]
  cases hx : x.1 <;> cases hy : y.1 <;> simp [crownGraph, hx, hy]

lemma swapCrown_range {α : Type*} {m : ℕ} (c : Bool × Fin m → α) :
    Set.range (swapCrown c) = Set.range c := by
  ext v
  simp only [Set.mem_range, swapCrown]
  constructor
  · rintro ⟨⟨b, i⟩, rfl⟩; exact ⟨(!b, i), rfl⟩
  · rintro ⟨⟨b, i⟩, rfl⟩; exact ⟨(!b, i), by simp⟩

/-- Reusable 6-tree witness `vec6 w (a i) (b j) (b k) (a j) (b i)` (`p = vec6 0 0 1 1 3 4`). -/
lemma crown_tree_A {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (htree : largestInducedTreeSize G = 5)
    {m : ℕ} (c : Bool × Fin m → α) (hc_inj : Function.Injective c)
    (hc_adj : ∀ x y, G.Adj (c x) (c y) ↔ (crownGraph m).Adj x y)
    {w : α} (hw : w ∉ Set.range c)
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hwai : G.Adj w (c (false, i)))
    (hwaj : ¬ G.Adj w (c (false, j)))
    (hwbi : ¬ G.Adj w (c (true, i)))
    (hwbj : ¬ G.Adj w (c (true, j)))
    (hwbk : ¬ G.Adj w (c (true, k))) :
    False := by
  let f : Fin 6 → α := vec6 w (c (false, i)) (c (true, j)) (c (true, k)) (c (false, j)) (c (true, i))
  let p : Fin 6 → Fin 6 := vec6 0 0 1 1 3 4
  have hwn : ∀ x, w ≠ c x := fun x h => hw ⟨x, h.symm⟩
  refine false_of_parent_six htree f p (by decide) ?_ ?_
  · intro r hr
    fin_cases r
    · simp at hr
    · exact hwai.symm
    · exact (hc_adj _ _).mpr ⟨by simp, hij.symm⟩
    · exact (hc_adj _ _).mpr ⟨by simp, hik.symm⟩
    · exact (hc_adj _ _).mpr ⟨by simp, hjk⟩
    · exact (hc_adj _ _).mpr ⟨by simp, hij⟩
  · intro r s hsr hne
    fin_cases r <;> fin_cases s <;>
      first
      | (exfalso; revert hsr; decide)
      | (exfalso; dsimp only [p, vec6] at hne; revert hne; decide)
      | (dsimp only [f, vec6]; constructor)
    all_goals first
      | exact hwn _
      | exact hc_inj.ne (by
          intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
          first | exact hij h2 | exact hij h2.symm
                | exact hik h2 | exact hik h2.symm | exact hjk h2 | exact hjk h2.symm
                | (cases h1))
      | exact fun h => hwbj h.symm
      | exact fun h => hwbk h.symm
      | exact fun h => hwaj h.symm
      | exact fun h => hwbi h.symm
      | (rw [hc_adj]; simp [crownGraph])

/-- Step 3.1 (one side): for `w ∉ range c` with `q ≤ p` and `1 ≤ p + q ≤ m` (`m ∈ {4, 5}`),
either `w` is a true twin of some `(true, r)` or `m = 4` and `w` sees all of `A` and none of `B`. -/
lemma crown_mask_le_side {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (htree : largestInducedTreeSize G = 5)
    {m : ℕ} (hm : m = 4 ∨ m = 5)
    (c : Bool × Fin m → α) (hc_inj : Function.Injective c)
    (hc_adj : ∀ x y, G.Adj (c x) (c y) ↔ (crownGraph m).Adj x y)
    {w : α} (hw : w ∉ Set.range c)
    [DecidableRel G.Adj]
    (hq_le_p : (Finset.univ.filter (fun i : Fin m => G.Adj w (c (true, i)))).card ≤
      (Finset.univ.filter (fun i : Fin m => G.Adj w (c (false, i)))).card)
    (hpos : 1 ≤ (Finset.univ.filter (fun i : Fin m => G.Adj w (c (false, i)))).card +
      (Finset.univ.filter (fun i : Fin m => G.Adj w (c (true, i)))).card)
    (hle : (Finset.univ.filter (fun i : Fin m => G.Adj w (c (false, i)))).card +
      (Finset.univ.filter (fun i : Fin m => G.Adj w (c (true, i)))).card ≤ m) :
    (∃ r : Fin m, ∀ y : Bool × Fin m,
        G.Adj w (c y) ↔ y = (true, r) ∨ (crownGraph m).Adj (true, r) y) ∨
      (m = 4 ∧ (∀ i : Fin m, G.Adj w (c (false, i))) ∧
        (∀ i : Fin m, ¬ G.Adj w (c (true, i)))) := by
  have hm4 : 4 ≤ m := by omega
  set SA : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => G.Adj w (c (false, i)))
  set SB : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => G.Adj w (c (true, i)))
  change SB.card ≤ SA.card at hq_le_p
  change 1 ≤ SA.card + SB.card at hpos
  change SA.card + SB.card ≤ m at hle
  have hq_cases : SB.card = 0 ∨ SB.card = 1 ∨ SB.card = 2 := by omega
  have hwn : ∀ x, w ≠ c x := fun x h => hw ⟨x, h.symm⟩
  rcases hq_cases with hq0 | hq1 | hq2
  · -- Subcase q = 0
    have hSB_empty : ∀ i : Fin m, ¬ G.Adj w (c (true, i)) := by
      intro i hi
      have hmem : i ∈ SB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [Finset.card_eq_zero.mp hq0] at hmem
      exact Finset.notMem_empty i hmem
    by_cases hp_full : SA.card = m
    · have hSA_all : ∀ i : Fin m, G.Adj w (c (false, i)) := by
        have hEq : SA = Finset.univ := Finset.eq_univ_of_card SA (by simpa using hp_full)
        intro i
        have hmem : i ∈ SA := by rw [hEq]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hmem).2
      rcases hm with rfl | rfl
      · exact Or.inr ⟨rfl, hSA_all, hSB_empty⟩
      · exfalso
        let f : Fin 6 → α :=
          vec6 w (c (false, 0)) (c (false, 1)) (c (false, 2)) (c (false, 3)) (c (false, 4))
        let p : Fin 6 → Fin 6 := vec6 0 0 0 0 0 0
        refine false_of_parent_six htree f p (by decide) ?_ ?_
        · intro r hr
          fin_cases r
          · simp at hr
          · exact (hSA_all 0).symm
          · exact (hSA_all 1).symm
          · exact (hSA_all 2).symm
          · exact (hSA_all 3).symm
          · exact (hSA_all 4).symm
        · intro r s hsr hne
          fin_cases r <;> fin_cases s <;>
            first
            | (exfalso; revert hsr; decide)
            | (exfalso; dsimp only [p, vec6] at hne; revert hne; decide)
            | (dsimp only [f, vec6]; constructor)
          all_goals first
            | exact hc_inj.ne (by decide)
            | (rw [hc_adj]; simp [crownGraph])
    · exfalso
      have hp_pos : 0 < SA.card := by omega
      have hp_lt : SA.card < m := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hp_pos
      have hcomp_pos : 0 < (Finset.univ \ SA).card := by
        have hle' := Finset.le_card_sdiff SA (Finset.univ : Finset (Fin m))
        rw [Finset.card_univ, Fintype.card_fin] at hle'
        omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hcomp_pos
      have hj_not : j ∉ SA := (Finset.mem_sdiff.mp hj).2
      have hij : i ≠ j := fun h => hj_not (h ▸ hi)
      obtain ⟨k, hki, hkj⟩ := exists_ne_two (by omega : 3 ≤ m) i j
      exact crown_tree_A htree c hc_inj hc_adj hw hij hki.symm hkj.symm
        (Finset.mem_filter.mp hi).2
        (fun h => hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        (hSB_empty i) (hSB_empty j) (hSB_empty k)
  · -- Subcase q = 1
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hq1
    have hSB_iff : ∀ i : Fin m, G.Adj w (c (true, i)) ↔ i = r := by
      intro i
      constructor
      · intro hi
        have hmem : i ∈ SB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [hr_eq] at hmem
        exact Finset.mem_singleton.mp hmem
      · intro hi
        have hmem : i ∈ SB := by rw [hr_eq, hi]; exact Finset.mem_singleton_self r
        exact (Finset.mem_filter.mp hmem).2
    by_cases hSA_twin : SA = Finset.univ.erase r
    · left
      refine ⟨r, fun y => ?_⟩
      rcases y with ⟨side, j⟩
      cases side
      · have hmem : j ∈ SA ↔ j ≠ r := by rw [hSA_twin]; simp
        have hadj : G.Adj w (c (false, j)) ↔ j ≠ r := by simpa [SA] using hmem
        rw [hadj]
        simp [crownGraph, ne_comm]
      · simp only [crownGraph, ne_eq, not_true_eq_false, false_and, or_false, Prod.mk.injEq,
          true_and]
        exact hSB_iff j
    · exfalso
      by_cases hSA_r : SA = {r}
      · have hSA_iff : ∀ i : Fin m, G.Adj w (c (false, i)) ↔ i = r := by
          intro i
          constructor
          · intro hi
            have hmem : i ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
            rw [hSA_r] at hmem
            exact Finset.mem_singleton.mp hmem
          · intro hi
            have hmem : i ∈ SA := by rw [hSA_r, hi]; exact Finset.mem_singleton_self r
            exact (Finset.mem_filter.mp hmem).2
        obtain ⟨u, v, t, hur, hvr, htr, huv, hut, hvt⟩ := exists_three_ne hm4 r
        let f : Fin 6 → α :=
          vec6 w (c (true, r)) (c (false, u)) (c (false, v)) (c (false, t)) (c (false, r))
        let p : Fin 6 → Fin 6 := vec6 0 0 1 1 1 0
        refine false_of_parent_six htree f p (by decide) ?_ ?_
        · intro a ha
          fin_cases a
          · simp at ha
          · exact ((hSB_iff r).mpr rfl).symm
          · exact (hc_adj _ _).mpr ⟨by simp, hur⟩
          · exact (hc_adj _ _).mpr ⟨by simp, hvr⟩
          · exact (hc_adj _ _).mpr ⟨by simp, htr⟩
          · exact ((hSA_iff r).mpr rfl).symm
        · intro a b hba hne
          fin_cases a <;> fin_cases b <;>
            first
            | (exfalso; revert hba; decide)
            | (exfalso; dsimp only [p, vec6] at hne; revert hne; decide)
            | (dsimp only [f, vec6]; constructor)
          all_goals first
            | exact hwn _
            | exact hc_inj.ne (by
                intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
                first | exact hur h2 | exact hur h2.symm
                      | exact hvr h2 | exact hvr h2.symm | exact htr h2 | exact htr h2.symm
                      | exact huv h2 | exact huv h2.symm | exact hut h2 | exact hut h2.symm
                      | exact hvt h2 | exact hvt h2.symm | (cases h1))
            | exact fun h => hur ((hSA_iff u).mp h.symm)
            | exact fun h => hvr ((hSA_iff v).mp h.symm)
            | exact fun h => htr ((hSA_iff t).mp h.symm)
            | (rw [hc_adj]; simp [crownGraph])
      · have hi_ex : ∃ i ∈ SA, i ≠ r := by
          by_contra hall
          push Not at hall
          apply hSA_r
          have hsub : SA ⊆ {r} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
          exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; omega)
        have hj_ex : ∃ j : Fin m, j ∉ SA ∧ j ≠ r := by
          by_contra hall
          push Not at hall
          apply hSA_twin
          have hsub : Finset.univ.erase r ⊆ SA := by
            intro x hx
            by_contra hnot
            exact (Finset.mem_erase.mp hx).1 (hall x hnot)
          have hcard_er : (Finset.univ.erase r : Finset (Fin m)).card = m - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        obtain ⟨i, hiSA, hir⟩ := hi_ex
        obtain ⟨j, hjSA, hjr⟩ := hj_ex
        have hij : i ≠ j := fun h => hjSA (h ▸ hiSA)
        obtain ⟨k, hki, hkj, hkr⟩ := exists_ne_three hm4 i j r
        exact crown_tree_A htree c hc_inj hc_adj hw hij hki.symm hkj.symm
          (Finset.mem_filter.mp hiSA).2
          (fun h => hjSA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          (fun h => hir ((hSB_iff i).mp h))
          (fun h => hjr ((hSB_iff j).mp h))
          (fun h => hkr ((hSB_iff k).mp h))
  · -- Subcase q = 2 (`2 ≤ p ≤ m - 2`)
    exfalso
    by_cases hsub : SA ⊆ SB
    · have hEq : SA = SB := Finset.eq_of_subset_of_card_le hsub (by omega)
      obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < SA.card)
      have hcomp_card : 2 ≤ (Finset.univ \ SA).card := by
        have hle' := Finset.le_card_sdiff SA (Finset.univ : Finset (Fin m))
        rw [Finset.card_univ, Fintype.card_fin] at hle'
        omega
      obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ SA).card)
      have hj₁_not : j₁ ∉ SA := (Finset.mem_sdiff.mp hj₁).2
      have hj₂_not : j₂ ∉ SA := (Finset.mem_sdiff.mp hj₂).2
      have hi₁j₁ : i₁ ≠ j₁ := fun h => hj₁_not (h ▸ hi₁)
      have hi₁j₂ : i₁ ≠ j₂ := fun h => hj₂_not (h ▸ hi₁)
      have hwai₁ : G.Adj w (c (false, i₁)) := (Finset.mem_filter.mp hi₁).2
      have hwaj₁ : ¬ G.Adj w (c (false, j₁)) :=
        fun h => hj₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hwaj₂ : ¬ G.Adj w (c (false, j₂)) :=
        fun h => hj₂_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hwbj₁ : ¬ G.Adj w (c (true, j₁)) :=
        fun h => hj₁_not (hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hwbj₂ : ¬ G.Adj w (c (true, j₂)) :=
        fun h => hj₂_not (hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      let f : Fin 6 → α :=
        vec6 w (c (false, i₁)) (c (true, j₁)) (c (true, j₂)) (c (false, j₂)) (c (false, j₁))
      let p : Fin 6 → Fin 6 := vec6 0 0 1 1 2 3
      refine false_of_parent_six htree f p (by decide) ?_ ?_
      · intro a ha
        fin_cases a
        · simp at ha
        · exact hwai₁.symm
        · exact (hc_adj _ _).mpr ⟨by simp, hi₁j₁.symm⟩
        · exact (hc_adj _ _).mpr ⟨by simp, hi₁j₂.symm⟩
        · exact (hc_adj _ _).mpr ⟨by simp, hj₁₂.symm⟩
        · exact (hc_adj _ _).mpr ⟨by simp, hj₁₂⟩
      · intro a b hba hne
        fin_cases a <;> fin_cases b <;>
          first
          | (exfalso; revert hba; decide)
          | (exfalso; dsimp only [p, vec6] at hne; revert hne; decide)
          | (dsimp only [f, vec6]; constructor)
        all_goals first
          | exact hwn _
          | exact hc_inj.ne (by
              intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
              first | exact hi₁j₁ h2 | exact hi₁j₁ h2.symm
                    | exact hi₁j₂ h2 | exact hi₁j₂ h2.symm | exact hj₁₂ h2 | exact hj₁₂ h2.symm
                    | (cases h1))
          | exact fun h => hwbj₁ h.symm
          | exact fun h => hwbj₂ h.symm
          | exact fun h => hwaj₂ h.symm
          | exact fun h => hwaj₁ h.symm
          | (rw [hc_adj]; simp [crownGraph])
    · obtain ⟨i₁, hi₁SA, hi₁SB⟩ := Finset.not_subset.mp hsub
      have hSA_er : 0 < (SA.erase i₁).card := by
        rw [Finset.card_erase_of_mem hi₁SA]
        omega
      obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp hSA_er
      have hi₂i₁ : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂).1
      have hi₂SA : i₂ ∈ SA := (Finset.mem_erase.mp hi₂).2
      have hcomp_card : 2 ≤ (Finset.univ \ SA).card := by
        have hle' := Finset.le_card_sdiff SA (Finset.univ : Finset (Fin m))
        rw [Finset.card_univ, Fintype.card_fin] at hle'
        omega
      obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ SA).card)
      have hj₁_not : j₁ ∉ SA := (Finset.mem_sdiff.mp hj₁).2
      have hj₂_not : j₂ ∉ SA := (Finset.mem_sdiff.mp hj₂).2
      have hi₁j₁ : i₁ ≠ j₁ := fun h => hj₁_not (h ▸ hi₁SA)
      have hi₁j₂ : i₁ ≠ j₂ := fun h => hj₂_not (h ▸ hi₁SA)
      have hi₂j₁ : i₂ ≠ j₁ := fun h => hj₁_not (h ▸ hi₂SA)
      have hi₂j₂ : i₂ ≠ j₂ := fun h => hj₂_not (h ▸ hi₂SA)
      have hwai₁ : G.Adj w (c (false, i₁)) := (Finset.mem_filter.mp hi₁SA).2
      have hwai₂ : G.Adj w (c (false, i₂)) := (Finset.mem_filter.mp hi₂SA).2
      have hwbi₁ : ¬ G.Adj w (c (true, i₁)) :=
        fun h => hi₁SB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hwaj₁ : ¬ G.Adj w (c (false, j₁)) :=
        fun h => hj₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hwaj₂ : ¬ G.Adj w (c (false, j₂)) :=
        fun h => hj₂_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      let f : Fin 6 → α :=
        vec6 (c (false, i₁)) w (c (false, i₂)) (c (true, i₁)) (c (false, j₁)) (c (false, j₂))
      let p : Fin 6 → Fin 6 := vec6 0 0 1 2 3 3
      refine false_of_parent_six htree f p (by decide) ?_ ?_
      · intro a ha
        fin_cases a
        · simp at ha
        · exact hwai₁
        · exact hwai₂.symm
        · exact (hc_adj _ _).mpr ⟨by simp, hi₂i₁.symm⟩
        · exact (hc_adj _ _).mpr ⟨by simp, hi₁j₁.symm⟩
        · exact (hc_adj _ _).mpr ⟨by simp, hi₁j₂.symm⟩
      · intro a b hba hne
        fin_cases a <;> fin_cases b <;>
          first
          | (exfalso; revert hba; decide)
          | (exfalso; dsimp only [p, vec6] at hne; revert hne; decide)
          | (dsimp only [f, vec6]; constructor)
        all_goals first
          | exact hwn _
          | exact hc_inj.ne (by
              intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
              first | exact hi₂i₁ h2 | exact hi₂i₁ h2.symm
                    | exact hi₁j₁ h2 | exact hi₁j₁ h2.symm | exact hi₁j₂ h2 | exact hi₁j₂ h2.symm
                    | exact hi₂j₁ h2 | exact hi₂j₁ h2.symm | exact hi₂j₂ h2 | exact hi₂j₂ h2.symm
                    | exact hj₁₂ h2 | exact hj₁₂ h2.symm | (cases h1))
          | exact fun h => hwbi₁ h.symm
          | exact fun h => hwaj₁ h.symm
          | exact fun h => hwaj₂ h.symm
          | (rw [hc_adj]; simp [crownGraph])

/-- Helper: splitting the crown neighborhood count of `w` into side `false` and side `true`. -/
lemma crown_filter_card_eq_add {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
    {m : ℕ} (c : Bool × Fin m → α) (w : α) :
    (Finset.univ.filter (fun x : Bool × Fin m => G.Adj w (c x))).card =
      (Finset.univ.filter (fun i : Fin m => G.Adj w (c (false, i)))).card +
      (Finset.univ.filter (fun i : Fin m => G.Adj w (c (true, i)))).card := by
  let S := Finset.univ.filter (fun x : Bool × Fin m => G.Adj w (c x))
  let SA := Finset.univ.filter (fun i : Fin m => G.Adj w (c (false, i)))
  let SB := Finset.univ.filter (fun i : Fin m => G.Adj w (c (true, i)))
  have hdisj : Disjoint (SA.image (fun i => (false, i))) (SB.image (fun i => (true, i))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx2
    simp at hj
  have hunion : S = SA.image (fun i => (false, i)) ∪ SB.image (fun i => (true, i)) := by
    ext ⟨b, i⟩
    cases b <;> simp [S, SA, SB]
  rw [show (Finset.univ.filter (fun x : Bool × Fin m => G.Adj w (c x))) = S from rfl,
    hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]

/-- Step 3.1 (full): for `w ∉ range c` with `1 ≤ |N(w) ∩ range c| ≤ m`, `w` is either a true twin
of some `x` in `crownGraph m` or (`m = 4` only) sees one full side and misses the other. -/
lemma crown_mask_le {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (htree : largestInducedTreeSize G = 5)
    {m : ℕ} (hm : m = 4 ∨ m = 5)
    (c : Bool × Fin m → α) (hc_inj : Function.Injective c)
    (hc_adj : ∀ x y, G.Adj (c x) (c y) ↔ (crownGraph m).Adj x y)
    {w : α} (hw : w ∉ Set.range c)
    [DecidableRel G.Adj]
    (hpos : 1 ≤ (Finset.univ.filter (fun x : Bool × Fin m => G.Adj w (c x))).card)
    (hle : (Finset.univ.filter (fun x : Bool × Fin m => G.Adj w (c x))).card ≤ m) :
    (∃ x : Bool × Fin m, ∀ y : Bool × Fin m,
        G.Adj w (c y) ↔ y = x ∨ (crownGraph m).Adj x y) ∨
      (m = 4 ∧
        (((∀ i : Fin m, G.Adj w (c (false, i))) ∧ (∀ i : Fin m, ¬ G.Adj w (c (true, i)))) ∨
         ((∀ i : Fin m, ¬ G.Adj w (c (false, i))) ∧ (∀ i : Fin m, G.Adj w (c (true, i)))))) := by
  have hsplit := crown_filter_card_eq_add G c w
  by_cases hqp : (Finset.univ.filter (fun i : Fin m => G.Adj w (c (true, i)))).card ≤
      (Finset.univ.filter (fun i : Fin m => G.Adj w (c (false, i)))).card
  · rcases crown_mask_le_side htree hm c hc_inj hc_adj hw hqp (by omega) (by omega) with
      ⟨r, hr⟩ | ⟨hm4, hA, hB⟩
    · exact Or.inl ⟨(true, r), hr⟩
    · exact Or.inr ⟨hm4, Or.inl ⟨hA, hB⟩⟩
  · have hw' : w ∉ Set.range (swapCrown c) := by rwa [swapCrown_range]
    have hres := crown_mask_le_side htree hm (swapCrown c) (swapCrown_injective hc_inj)
      (swapCrown_adj hc_adj) hw' (by simpa [swapCrown] using (by omega :
        (Finset.univ.filter (fun i : Fin m => G.Adj w (c (false, i)))).card ≤
        (Finset.univ.filter (fun i : Fin m => G.Adj w (c (true, i)))).card))
      (by simpa [swapCrown] using (by omega :
        1 ≤ (Finset.univ.filter (fun i : Fin m => G.Adj w (c (true, i)))).card +
        (Finset.univ.filter (fun i : Fin m => G.Adj w (c (false, i)))).card))
      (by simpa [swapCrown] using (by omega :
        (Finset.univ.filter (fun i : Fin m => G.Adj w (c (true, i)))).card +
        (Finset.univ.filter (fun i : Fin m => G.Adj w (c (false, i)))).card ≤ m))
    rcases hres with ⟨r, hr⟩ | ⟨hm4, hA, hB⟩
    · left
      refine ⟨(false, r), fun y => ?_⟩
      have hy := hr (!y.1, y.2)
      simp only [swapCrown, Bool.not_not] at hy
      rw [hy]
      rcases y with ⟨b, j⟩
      cases b <;> simp [crownGraph]
    · exact Or.inr ⟨hm4, Or.inr ⟨by simpa [swapCrown] using hB, by simpa [swapCrown] using hA⟩⟩

/-- Every allowed mask from `crown_mask_le` has cardinality exactly `m`. -/
lemma crown_mask_card_eq_m {α : Type*} {G : SimpleGraph α} [DecidableRel G.Adj]
    {m : ℕ} (c : Bool × Fin m → α) (w : α)
    (hmask : (∃ x : Bool × Fin m, ∀ y : Bool × Fin m,
        G.Adj w (c y) ↔ y = x ∨ (crownGraph m).Adj x y) ∨
      (m = 4 ∧
        (((∀ i : Fin m, G.Adj w (c (false, i))) ∧ (∀ i : Fin m, ¬ G.Adj w (c (true, i)))) ∨
         ((∀ i : Fin m, ¬ G.Adj w (c (false, i))) ∧ (∀ i : Fin m, G.Adj w (c (true, i))))))) :
    (Finset.univ.filter (fun x : Bool × Fin m => G.Adj w (c x))).card = m := by
  rw [crown_filter_card_eq_add G]
  rcases hmask with ⟨⟨side, r⟩, hr⟩ | ⟨_, ⟨hA, hB⟩ | ⟨hA, hB⟩⟩
  · have hm1 : 1 ≤ m := by have := r.isLt; omega
    cases side
    · have h1 : Finset.univ.filter (fun i : Fin m => G.Adj w (c (false, i))) = {r} := by
        ext i; simp [hr (false, i), crownGraph]
      have h2 : Finset.univ.filter (fun i : Fin m => G.Adj w (c (true, i))) = Finset.univ.erase r := by
        ext i; simp [hr (true, i), crownGraph, ne_comm]
      rw [h1, h2, Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    · have h1 : Finset.univ.filter (fun i : Fin m => G.Adj w (c (false, i))) = Finset.univ.erase r := by
        ext i; simp [hr (false, i), crownGraph, ne_comm]
      have h2 : Finset.univ.filter (fun i : Fin m => G.Adj w (c (true, i))) = {r} := by
        ext i; simp [hr (true, i), crownGraph]
      rw [h1, h2, Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
  · have h1 : Finset.univ.filter (fun i : Fin m => G.Adj w (c (false, i))) = Finset.univ := by
      ext i; simp [hA i]
    have h2 : Finset.univ.filter (fun i : Fin m => G.Adj w (c (true, i))) = ∅ := by
      ext i; simp [hB i]
    rw [h1, h2]; simp
  · have h1 : Finset.univ.filter (fun i : Fin m => G.Adj w (c (false, i))) = ∅ := by
      ext i; simp [hA i]
    have h2 : Finset.univ.filter (fun i : Fin m => G.Adj w (c (true, i))) = Finset.univ := by
      ext i; simp [hB i]
    rw [h1, h2]; simp

/-- Step 3.2: no vertex outside `range c` has more than `m` neighbors in `range c`. -/
lemma crown_mask_card_le_m {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (hG : G.Connected) (hrad : G.radius.toNat = 3)
    (htree : largestInducedTreeSize G = 5)
    {m : ℕ} (hm : m = 4 ∨ m = 5)
    (c : Bool × Fin m → α) (hc_inj : Function.Injective c)
    (hc_adj : ∀ x y, G.Adj (c x) (c y) ↔ (crownGraph m).Adj x y)
    (hc_dom : ∀ v : α, v ∈ Set.range c ∨ ∃ x, G.Adj v (c x))
    [DecidableRel G.Adj]
    {w : α} (_hw : w ∉ Set.range c) :
    (Finset.univ.filter (fun x : Bool × Fin m => G.Adj w (c x))).card ≤ m := by
  by_contra hgt
  set Sw := Finset.univ.filter (fun x : Bool × Fin m => G.Adj w (c x))
  have hge : m + 1 ≤ Sw.card := by omega
  have hdist_c : ∀ x : Bool × Fin m, G.dist w (c x) ≤ 2 := by
    intro x
    by_cases hwx : G.Adj w (c x)
    · exact dist_le_two_of_adj hwx
    · let Tx : Finset (Bool × Fin m) :=
        insert x ((Finset.univ.erase x.2).image (fun j => (!x.1, j)))
      have hxnot : x ∉ (Finset.univ.erase x.2).image (fun j => (!x.1, j)) := by
        intro hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        have h1 : (!x.1) = x.1 := congrArg Prod.fst hj
        cases h : x.1 <;> simp [h] at h1
      have hTx_card : Tx.card = m := by
        rw [Finset.card_insert_of_notMem hxnot,
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have hex : ∃ y ∈ Tx, G.Adj w (c y) := by
        by_contra hnone
        push Not at hnone
        have hsub : Sw ⊆ Finset.univ \ Tx := by
          intro y hy
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hyT => hnone y hyT ?_⟩
          exact (Finset.mem_filter.mp hy).2
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hTx_card] at hle
        omega
      obtain ⟨y, hyT, hwy⟩ := hex
      rcases Finset.mem_insert.mp hyT with rfl | hyim
      · exact (hwx hwy).elim
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyim
        have hjx : j ≠ x.2 := (Finset.mem_erase.mp hj).1
        have hyx : G.Adj (c (!x.1, j)) (c x) := (hc_adj _ _).mpr ⟨by simp, hjx⟩
        exact dist_le_two_of_adj_adj hwy hyx
  obtain ⟨z, hz⟩ := exists_dist_ge_radius hG w
  rw [hrad] at hz
  have hz_not : z ∉ Set.range c := by
    rintro ⟨x, rfl⟩
    have := hdist_c x
    omega
  set Sz := Finset.univ.filter (fun x : Bool × Fin m => G.Adj z (c x))
  have hdisj : Disjoint Sw Sz := by
    rw [Finset.disjoint_left]
    intro x hxw hxz
    have h1 : G.Adj w (c x) := (Finset.mem_filter.mp hxw).2
    have h2 : G.Adj (c x) z := (Finset.mem_filter.mp hxz).2.symm
    have hle := dist_le_two_of_adj_adj h1 h2
    omega
  have hsum : Sw.card + Sz.card ≤ 2 * m := by
    have hle := Finset.card_le_univ (Sw ∪ Sz)
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin] at hle
    exact hle
  have hSz_pos : 1 ≤ Sz.card := by
    rcases hc_dom z with hzmem | ⟨x, hzx⟩
    · exact (hz_not hzmem).elim
    · exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx⟩⟩
  have hSz_le : Sz.card ≤ m := by omega
  have hmask := crown_mask_le htree hm c hc_inj hc_adj hz_not hSz_pos hSz_le
  have hSz_eq := crown_mask_card_eq_m c z hmask
  change Sz.card = m at hSz_eq
  omega

/-- Helper for Step 3.4: two distinct vertices outside `range c` that are true twins of the same
vertex `x` in `crownGraph m` (`3 ≤ m`) must be adjacent. -/
lemma crown_blowup_same_bag {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (htree : largestInducedTreeSize G = 5)
    {m : ℕ} (hm : 3 ≤ m)
    (c : Bool × Fin m → α) (hc_inj : Function.Injective c)
    (hc_adj : ∀ x y, G.Adj (c x) (c y) ↔ (crownGraph m).Adj x y)
    {u v : α} (huv : u ≠ v) (hu : u ∉ Set.range c) (hv : v ∉ Set.range c)
    {x : Bool × Fin m}
    (hu_twin : ∀ y : Bool × Fin m, G.Adj u (c y) ↔ y = x ∨ (crownGraph m).Adj x y)
    (hv_twin : ∀ y : Bool × Fin m, G.Adj v (c y) ↔ y = x ∨ (crownGraph m).Adj x y) :
    G.Adj u v := by
  by_contra hnadj
  obtain ⟨j, k, hji, hki, hjk⟩ := exists_pair_ne hm x.2
  have hun : ∀ y, u ≠ c y := fun y h => hu ⟨y, h.symm⟩
  have hvn : ∀ y, v ≠ c y := fun y h => hv ⟨y, h.symm⟩
  have hnv : ∀ y, c y ≠ v := fun y h => hv ⟨y, h⟩
  let g : Fin 6 → α := vec6 u (c (!x.1, j)) v (c (x.1, k)) (c (!x.1, x.2)) (c (x.1, j))
  let p : Fin 6 → Fin 6 := vec6 0 0 1 1 3 4
  refine false_of_parent_six htree g p (by decide) ?_ ?_
  · intro r hr
    fin_cases r
    · simp at hr
    · exact ((hu_twin (!x.1, j)).mpr (Or.inr ⟨by simp, hji.symm⟩)).symm
    · exact (hv_twin (!x.1, j)).mpr (Or.inr ⟨by simp, hji.symm⟩)
    · exact (hc_adj _ _).mpr ⟨by simp, hjk.symm⟩
    · exact (hc_adj _ _).mpr ⟨by simp, hki.symm⟩
    · exact (hc_adj _ _).mpr ⟨by simp, hji⟩
  · intro r s hsr hne
    fin_cases r <;> fin_cases s <;>
      first
      | (exfalso; revert hsr; decide)
      | (exfalso; dsimp only [p, vec6] at hne; revert hne; decide)
      | (dsimp only [g, vec6]; constructor)
    all_goals first
      | exact huv
      | exact hun _
      | exact hvn _
      | exact hnv _
      | exact hc_inj.ne (by
          intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
          first | exact hji h2 | exact hji h2.symm | exact hki h2 | exact hki h2.symm
                | exact hjk h2 | exact hjk h2.symm
                | (cases hx1 : x.1 <;> simp [hx1] at h1))
      | exact fun h => hnadj h.symm
      | (rw [hc_adj]; simp [crownGraph])
      | (intro h
         rcases (hu_twin _).mp h.symm with h1 | h2
         · have hs := congrArg Prod.snd h1
           have hb := congrArg Prod.fst h1
           first
           | exact hki hs
           | exact hji hs
           | (cases hx1 : x.1 <;> simp [hx1] at hb)
         · simp [crownGraph] at h2)
      | (intro h
         rcases (hv_twin _).mp h.symm with h1 | h2
         · have hs := congrArg Prod.snd h1
           have hb := congrArg Prod.fst h1
           first
           | exact hki hs
           | exact hji hs
           | (cases hx1 : x.1 <;> simp [hx1] at hb)
         · simp [crownGraph] at h2)

/-- Helper for Step 3.4: two vertices outside `range c` that are true twins of adjacent vertices
`x` and `y` in `crownGraph m` (`3 ≤ m`) must be adjacent. -/
lemma crown_blowup_adj_bag {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (htree : largestInducedTreeSize G = 5)
    {m : ℕ} (hm : 3 ≤ m)
    (c : Bool × Fin m → α) (hc_inj : Function.Injective c)
    (hc_adj : ∀ x y, G.Adj (c x) (c y) ↔ (crownGraph m).Adj x y)
    {u v : α} (huv : u ≠ v) (hu : u ∉ Set.range c) (hv : v ∉ Set.range c)
    {x y : Bool × Fin m} (hbag : (crownGraph m).Adj x y)
    (hu_twin : ∀ z : Bool × Fin m, G.Adj u (c z) ↔ z = x ∨ (crownGraph m).Adj x z)
    (hv_twin : ∀ z : Bool × Fin m, G.Adj v (c z) ↔ z = y ∨ (crownGraph m).Adj y z) :
    G.Adj u v := by
  by_contra hnadj
  have hside : y.1 = !x.1 := by
    cases hx1 : x.1 <;> cases hy1 : y.1 <;> simp_all [crownGraph]
  have hij : x.2 ≠ y.2 := hbag.2
  have hy_eq : y = (!x.1, y.2) := Prod.ext hside rfl
  obtain ⟨k, hki, hkj⟩ := exists_ne_two hm x.2 y.2
  have hun : ∀ z, u ≠ c z := fun z h => hu ⟨z, h.symm⟩
  have hvn : ∀ z, v ≠ c z := fun z h => hv ⟨z, h.symm⟩
  have hnv : ∀ z, c z ≠ v := fun z h => hv ⟨z, h⟩
  let g : Fin 6 → α := vec6 u (c (!x.1, k)) (c (x.1, y.2)) (c (!x.1, x.2)) (c (x.1, k)) v
  let p : Fin 6 → Fin 6 := vec6 0 0 1 2 3 4
  refine false_of_parent_six htree g p (by decide) ?_ ?_
  · intro r hr
    fin_cases r
    · simp at hr
    · exact ((hu_twin (!x.1, k)).mpr (Or.inr ⟨by simp, hki.symm⟩)).symm
    · exact (hc_adj _ _).mpr ⟨by simp, hkj.symm⟩
    · exact (hc_adj _ _).mpr ⟨by simp, hij⟩
    · exact (hc_adj _ _).mpr ⟨by simp, hki⟩
    · exact (hv_twin (x.1, k)).mpr (Or.inr (by rw [hy_eq]; exact ⟨by simp, hkj.symm⟩))
  · intro r s hsr hne
    fin_cases r <;> fin_cases s <;>
      first
      | (exfalso; revert hsr; decide)
      | (exfalso; dsimp only [p, vec6] at hne; revert hne; decide)
      | (dsimp only [g, vec6]; constructor)
    all_goals first
      | exact huv
      | exact hun _
      | exact hvn _
      | exact hnv _
      | exact hc_inj.ne (by
          intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
          first | exact hij h2 | exact hij h2.symm | exact hki h2 | exact hki h2.symm
                | exact hkj h2 | exact hkj h2.symm
                | (cases hx1 : x.1 <;> simp [hx1] at h1))
      | exact fun h => hnadj h.symm
      | (rw [hc_adj]; simp [crownGraph])
      | (intro h
         rcases (hu_twin _).mp h.symm with h1 | h2
         · have hs := congrArg Prod.snd h1
           have hb := congrArg Prod.fst h1
           first
           | exact hij.symm hs
           | exact hki hs
           | (cases hx1 : x.1 <;> simp [hx1] at hb)
         · simp [crownGraph] at h2)
      | (intro h
         have h' := (hv_twin _).mp h
         rw [hy_eq] at h'
         rcases h' with h1 | h2
         · have hs := congrArg Prod.snd h1
           have hb := congrArg Prod.fst h1
           first
           | exact hkj hs
           | exact hij hs
           | (cases hx1 : x.1 <;> simp [hx1] at hb)
         · simp [crownGraph] at h2)

/-- Step 3.4: if every vertex outside `range c` is a true twin of some vertex in `crownGraph m`
(`3 ≤ m`), then `G` is a pure clique blowup of `crownGraph m`. -/
lemma crown_blowup_of_all_true_twins {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (hG : G.Connected) (hrad : G.radius.toNat = 3)
    (htree : largestInducedTreeSize G = 5)
    {m : ℕ} (hm : 3 ≤ m)
    (c : Bool × Fin m → α) (hc_inj : Function.Injective c)
    (hc_adj : ∀ x y, G.Adj (c x) (c y) ↔ (crownGraph m).Adj x y)
    (htwin : ∀ w : α, w ∉ Set.range c →
      ∃ x : Bool × Fin m, ∀ y : Bool × Fin m,
        G.Adj w (c y) ↔ y = x ∨ (crownGraph m).Adj x y) :
    IsCliqueBlowup G (crownGraph m) := by
  classical
  let f : α → Bool × Fin m := fun v =>
    if h : v ∈ Set.range c then h.choose else (htwin v h).choose
  have hfc : ∀ x : Bool × Fin m, f (c x) = x := by
    intro x
    have hmem : c x ∈ Set.range c := ⟨x, rfl⟩
    simp only [f, dite_eq_left hmem]
    exact hc_inj hmem.choose_spec
  have hfsurj : Function.Surjective f := fun x => ⟨c x, hfc x⟩
  have hf_crown : ∀ (u : α) (y : Bool × Fin m), u ≠ c y →
      (G.Adj u (c y) ↔ y = f u ∨ (crownGraph m).Adj (f u) y) := by
    intro u y huy
    by_cases hu : u ∈ Set.range c
    · obtain ⟨x, rfl⟩ := hu
      rw [hfc x, hc_adj]
      have hxy : y ≠ x := fun h => huy (by rw [h])
      simp [hxy]
    · simp only [f, dite_eq_right hu]
      exact (htwin u hu).choose_spec y
  -- 1. Same bag ⇒ adjacent
  have hsame : ∀ u v : α, u ≠ v → f u = f v → G.Adj u v := by
    intro u v huv hfuv
    by_cases hu : u ∈ Set.range c
    · obtain ⟨x, rfl⟩ := hu
      rw [hfc x] at hfuv
      exact ((hf_crown v x huv.symm).mpr (Or.inl hfuv)).symm
    · by_cases hv : v ∈ Set.range c
      · obtain ⟨x, rfl⟩ := hv
        rw [hfc x] at hfuv
        exact (hf_crown u x huv).mpr (Or.inl hfuv.symm)
      · exact crown_blowup_same_bag htree hm c hc_inj hc_adj huv hu hv
          (fun y => hf_crown u y (fun h => hu ⟨y, h.symm⟩))
          (fun y => by rw [hfuv]; exact hf_crown v y (fun h => hv ⟨y, h.symm⟩))
  -- 2. Adjacent bags ⇒ adjacent
  have hadj_bag : ∀ u v : α, (crownGraph m).Adj (f u) (f v) → G.Adj u v := by
    intro u v hbag
    have huv : u ≠ v := fun h => (crownGraph m).ne_of_adj hbag (congrArg f h)
    by_cases hu : u ∈ Set.range c
    · obtain ⟨x, rfl⟩ := hu
      rw [hfc x] at hbag
      exact ((hf_crown v x huv.symm).mpr (Or.inr hbag.symm)).symm
    · by_cases hv : v ∈ Set.range c
      · obtain ⟨y, rfl⟩ := hv
        rw [hfc y] at hbag
        exact (hf_crown u y huv).mpr (Or.inr hbag)
      · exact crown_blowup_adj_bag htree hm c hc_inj hc_adj huv hu hv hbag
          (fun z => hf_crown u z (fun h => hu ⟨z, h.symm⟩))
          (fun z => hf_crown v z (fun h => hv ⟨z, h.symm⟩))
  -- 3. Non-adjacent distinct bags ⇒ non-adjacent
  have hnadj_bag : ∀ u v : α, f u ≠ f v → ¬ (crownGraph m).Adj (f u) (f v) → ¬ G.Adj u v := by
    intro u v hne hnbag hadjuv
    obtain ⟨z, hz⟩ := exists_dist_ge_radius hG u
    rw [hrad] at hz
    have hfz : f z = (!(f u).1, (f u).2) := by
      by_contra hne_anti
      have hdist2 : G.dist u z ≤ 2 := by
        by_cases hfzu : f z = f u
        · by_cases huz : u = z
          · subst huz; simp
          · exact dist_le_two_of_adj (hsame u z huz hfzu.symm)
        · by_cases hbag_uz : (crownGraph m).Adj (f u) (f z)
          · exact dist_le_two_of_adj (hadj_bag u z hbag_uz)
          · have hside_uz : (f u).1 = (f z).1 := by
              by_contra hne_s
              apply hbag_uz
              refine ⟨hne_s, fun heq => hne_anti ?_⟩
              apply Prod.ext
              · cases h1 : (f u).1 <;> cases h2 : (f z).1 <;> simp_all
              · exact heq.symm
            obtain ⟨t, htu, htz⟩ := exists_ne_two hm (f u).2 (f z).2
            have h1 : G.Adj u (c (!(f u).1, t)) :=
              hadj_bag u (c (!(f u).1, t)) (by rw [hfc]; exact ⟨by simp, htu.symm⟩)
            have h2 : G.Adj (c (!(f u).1, t)) z :=
              hadj_bag (c (!(f u).1, t)) z (by rw [hfc]; exact ⟨by simp [hside_uz], htz⟩)
            exact dist_le_two_of_adj_adj h1 h2
      omega
    have hdist2 : G.dist u z ≤ 2 := by
      by_cases hfvz : f v = f z
      · by_cases hvz : v = z
        · subst hvz; exact dist_le_two_of_adj hadjuv
        · exact dist_le_two_of_adj_adj hadjuv (hsame v z hvz hfvz)
      · have hside_uv : (f u).1 = (f v).1 := by
          by_contra hne_s
          apply hnbag
          refine ⟨hne_s, fun heq => hfvz ?_⟩
          rw [hfz]
          apply Prod.ext
          · cases h1 : (f u).1 <;> cases h2 : (f v).1 <;> simp_all
          · exact heq.symm
        have hidx_uv : (f v).2 ≠ (f u).2 := fun heq =>
          hne (Prod.ext hside_uv heq.symm)
        have hbvz : (crownGraph m).Adj (f v) (f z) := by
          rw [hfz]
          exact ⟨by simp [← hside_uv], hidx_uv⟩
        exact dist_le_two_of_adj_adj hadjuv (hadj_bag v z hbvz)
    omega
  refine ⟨f, hfsurj, fun u v => ?_⟩
  constructor
  · intro hadj
    refine ⟨G.ne_of_adj hadj, ?_⟩
    by_contra hnor
    push Not at hnor
    exact hnadj_bag u v hnor.1 hnor.2 hadj
  · rintro ⟨huv, hsame_f | hbag_f⟩
    · exact hsame u v huv hsame_f
    · exact hadj_bag u v hbag_f

/-- Step 3.3: upgrading an induced dominating `crownGraph 4` with a full-side neighbor `w_A`
to an induced dominating `crownGraph 5` and hence a clique blowup of `crownGraph 5`. -/
lemma crown_upgrade_four_to_five {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (hG : G.Connected) (hrad : G.radius.toNat = 3)
    (htree : largestInducedTreeSize G = 5)
    (c : Bool × Fin 4 → α) (hc_inj : Function.Injective c)
    (hc_adj : ∀ x y, G.Adj (c x) (c y) ↔ (crownGraph 4).Adj x y)
    (hc_dom : ∀ v : α, v ∈ Set.range c ∨ ∃ x, G.Adj v (c x))
    {wA : α} (hwA : wA ∉ Set.range c)
    (hA_all : ∀ i : Fin 4, G.Adj wA (c (false, i)))
    (hB_none : ∀ i : Fin 4, ¬ G.Adj wA (c (true, i))) :
    IsCliqueBlowup G (crownGraph 5) := by
  classical
  have hdist_c : ∀ x : Bool × Fin 4, G.dist wA (c x) ≤ 2 := by
    rintro ⟨side, i⟩
    cases side
    · exact dist_le_two_of_adj (hA_all i)
    · obtain ⟨j, _, hj, _, _⟩ := exists_pair_ne (by omega : 3 ≤ 4) i
      exact dist_le_two_of_adj_adj (hA_all j) ((hc_adj _ _).mpr ⟨by simp, hj⟩)
  obtain ⟨wB, hwB_dist⟩ := exists_dist_ge_radius hG wA
  rw [hrad] at hwB_dist
  have hwB_not : wB ∉ Set.range c := by
    rintro ⟨x, rfl⟩
    have := hdist_c x
    omega
  have hwAB_ne : wA ≠ wB := by
    rintro rfl; simp at hwB_dist
  have hwAB_nadj : ¬ G.Adj wA wB := fun h => by
    have := dist_le_two_of_adj h; omega
  have hwB_A_none : ∀ i : Fin 4, ¬ G.Adj wB (c (false, i)) := fun i h => by
    have := dist_le_two_of_adj_adj (hA_all i) h.symm; omega
  have hwB_B_all : ∀ i : Fin 4, G.Adj wB (c (true, i)) := by
    have hpos : 1 ≤ (Finset.univ.filter (fun x : Bool × Fin 4 => G.Adj wB (c x))).card := by
      rcases hc_dom wB with hmem | ⟨x, hx⟩
      · exact (hwB_not hmem).elim
      · exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    have hle := crown_mask_card_le_m hG hrad htree (Or.inl rfl) c hc_inj hc_adj hc_dom hwB_not
    rcases crown_mask_le htree (Or.inl rfl) c hc_inj hc_adj hwB_not hpos hle with
      ⟨⟨side, r⟩, hr⟩ | ⟨_, ⟨hA, _⟩ | ⟨_, hB⟩⟩
    · cases side
      · exact (hwB_A_none r ((hr (false, r)).mpr (Or.inl rfl))).elim
      · obtain ⟨j, _, hj, _, _⟩ := exists_pair_ne (by omega : 3 ≤ 4) r
        exact (hwB_A_none j ((hr (false, j)).mpr (Or.inr ⟨by simp, hj.symm⟩))).elim
    · exact (hwB_A_none 0 (hA 0)).elim
    · exact hB
  let c5 : Bool × Fin 5 → α := fun x =>
    if h : x.2.val < 4 then c (x.1, ⟨x.2.val, h⟩)
    else if x.1 then wA else wB
  have hc5_inj : Function.Injective c5 := by
    intro x y hxy
    by_cases hx : x.2.val < 4 <;> by_cases hy : y.2.val < 4
    · simp only [c5, dite_eq_left hx, dite_eq_left hy] at hxy
      have hEq := hc_inj hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      exact Prod.ext h1 (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h2))
    · exfalso
      simp only [c5, dite_eq_left hx, dite_eq_right hy] at hxy
      cases hy1 : y.1
      · simp only [hy1, Bool.false_eq_true, ↓reduceIte] at hxy
        exact hwB_not ⟨(x.1, ⟨x.2.val, hx⟩), hxy⟩
      · simp only [hy1, ↓reduceIte] at hxy
        exact hwA ⟨(x.1, ⟨x.2.val, hx⟩), hxy⟩
    · exfalso
      simp only [c5, dite_eq_right hx, dite_eq_left hy] at hxy
      cases hx1 : x.1
      · simp only [hx1, Bool.false_eq_true, ↓reduceIte] at hxy
        exact hwB_not ⟨(y.1, ⟨y.2.val, hy⟩), hxy.symm⟩
      · simp only [hx1, ↓reduceIte] at hxy
        exact hwA ⟨(y.1, ⟨y.2.val, hy⟩), hxy.symm⟩
    · simp only [c5, dite_eq_right hx, dite_eq_right hy] at hxy
      have hx4 : x.2.val = 4 := by omega
      have hy4 : y.2.val = 4 := by omega
      have h1 : x.1 = y.1 := by
        cases hx1 : x.1 <;> cases hy1 : y.1
        · rfl
        · simp only [hx1, hy1, Bool.false_eq_true, ↓reduceIte] at hxy
          exact (hwAB_ne hxy.symm).elim
        · simp only [hx1, hy1, Bool.false_eq_true, ↓reduceIte] at hxy
          exact (hwAB_ne hxy).elim
        · rfl
      exact Prod.ext h1 (Fin.ext (hx4.trans hy4.symm))
  have hc5_adj : ∀ x y : Bool × Fin 5, G.Adj (c5 x) (c5 y) ↔ (crownGraph 5).Adj x y := by
    intro x y
    by_cases hx : x.2.val < 4 <;> by_cases hy : y.2.val < 4
    · simp only [c5, dite_eq_left hx, dite_eq_left hy, hc_adj, crownGraph]
      simp [Fin.ext_iff]
    · simp only [c5, dite_eq_left hx, dite_eq_right hy, crownGraph]
      have hne_idx : x.2 ≠ y.2 := fun h => hy (h ▸ hx)
      cases hx1 : x.1 <;> cases hy1 : y.1
      · simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
        exact fun h => hwB_A_none ⟨x.2.val, hx⟩ h.symm
      · simp [hne_idx, (hA_all ⟨x.2.val, hx⟩).symm]
      · simp [hne_idx, (hwB_B_all ⟨x.2.val, hx⟩).symm]
      · simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
        exact fun h => hB_none ⟨x.2.val, hx⟩ h.symm
    · simp only [c5, dite_eq_right hx, dite_eq_left hy, crownGraph]
      have hne_idx : x.2 ≠ y.2 := fun h => hx (h.symm ▸ hy)
      cases hx1 : x.1 <;> cases hy1 : y.1
      · simp [hne_idx, hwB_A_none]
      · simp [hne_idx, hwB_B_all]
      · simp [hne_idx, hA_all]
      · simp [hne_idx, hB_none]
    · simp only [c5, dite_eq_right hx, dite_eq_right hy, crownGraph]
      have heq_idx : x.2 = y.2 := Fin.ext (by omega)
      cases hx1 : x.1 <;> cases hy1 : y.1
      · simp [heq_idx]
      · simp only [Bool.false_eq_true, ↓reduceIte, heq_idx, ne_eq, not_true_eq_false, and_false,
          iff_false]
        exact fun h => hwAB_nadj h.symm
      · simp [heq_idx, hwAB_nadj]
      · simp [heq_idx]
  have hc5_dom : ∀ v : α, v ∈ Set.range c5 ∨ ∃ x : Bool × Fin 5, G.Adj v (c5 x) := by
    intro v
    have hsub : ∀ x : Bool × Fin 4, c x = c5 (x.1, ⟨x.2.val, by omega⟩) := by
      intro x; simp [c5, x.2.isLt]
    rcases hc_dom v with ⟨x, rfl⟩ | ⟨x, hx⟩
    · exact Or.inl ⟨(x.1, ⟨x.2.val, by omega⟩), (hsub x).symm⟩
    · exact Or.inr ⟨(x.1, ⟨x.2.val, by omega⟩), by rwa [← hsub x]⟩
  refine crown_blowup_of_all_true_twins hG hrad htree (by omega : 3 ≤ 5) c5 hc5_inj hc5_adj ?_
  intro w hw
  have hpos : 1 ≤ (Finset.univ.filter (fun x : Bool × Fin 5 => G.Adj w (c5 x))).card := by
    rcases hc5_dom w with hmem | ⟨x, hx⟩
    · exact (hw hmem).elim
    · exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hle := crown_mask_card_le_m hG hrad htree (Or.inr rfl) c5 hc5_inj hc5_adj hc5_dom hw
  rcases crown_mask_le htree (Or.inr rfl) c5 hc5_inj hc5_adj hw hpos hle with h | ⟨h54, _⟩
  · exact h
  · omega

/-- **Crown Supergraph Lemma (`m ∈ {4, 5}`)**: if `G` is a finite connected graph with
`rad(G) = 3` and `largestInducedTreeSize G = 5` containing an induced dominating `crownGraph m`
(`m = 4` or `m = 5`), then `G` is a pure clique blowup of `crownGraph 4` or `crownGraph 5`. -/
theorem crown_supergraph_blowup {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (hG : G.Connected) (hrad : G.radius.toNat = 3)
    (htree : largestInducedTreeSize G = 5)
    {m : ℕ} (hm : m = 4 ∨ m = 5)
    (c : Bool × Fin m → α) (hc_inj : Function.Injective c)
    (hc_adj : ∀ x y, G.Adj (c x) (c y) ↔ (crownGraph m).Adj x y)
    (hc_dom : ∀ v : α, v ∈ Set.range c ∨ ∃ x, G.Adj v (c x)) :
    IsCliqueBlowup G (crownGraph 4) ∨ IsCliqueBlowup G (crownGraph 5) := by
  classical
  by_cases hall : ∀ w : α, w ∉ Set.range c →
      ∃ x : Bool × Fin m, ∀ y : Bool × Fin m,
        G.Adj w (c y) ↔ y = x ∨ (crownGraph m).Adj x y
  · rcases hm with rfl | rfl
    · exact Or.inl (crown_blowup_of_all_true_twins hG hrad htree (by omega) c hc_inj hc_adj hall)
    · exact Or.inr (crown_blowup_of_all_true_twins hG hrad htree (by omega) c hc_inj hc_adj hall)
  · obtain ⟨w, hw_h⟩ := Classical.not_forall.mp hall
    obtain ⟨hw_not, hw_not_twin⟩ := Classical.not_imp.mp hw_h
    have hpos : 1 ≤ (Finset.univ.filter (fun x : Bool × Fin m => G.Adj w (c x))).card := by
      rcases hc_dom w with hmem | ⟨x, hx⟩
      · exact (hw_not hmem).elim
      · exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    have hle := crown_mask_card_le_m hG hrad htree hm c hc_inj hc_adj hc_dom hw_not
    rcases crown_mask_le htree hm c hc_inj hc_adj hw_not hpos hle with htwin_w | ⟨hm4, hside⟩
    · exact (hw_not_twin htwin_w).elim
    · subst hm4
      rcases hside with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact Or.inr (crown_upgrade_four_to_five hG hrad htree c hc_inj hc_adj hc_dom hw_not hA hB)
      · have hw_not' : w ∉ Set.range (swapCrown c) := by rwa [swapCrown_range]
        have hc_dom' : ∀ v : α, v ∈ Set.range (swapCrown c) ∨ ∃ x, G.Adj v (swapCrown c x) := by
          intro v
          rw [swapCrown_range]
          rcases hc_dom v with h | ⟨⟨b, i⟩, hx⟩
          · exact Or.inl h
          · exact Or.inr ⟨(!b, i), by simpa [swapCrown] using hx⟩
        exact Or.inr (crown_upgrade_four_to_five hG hrad htree (swapCrown c)
          (swapCrown_injective hc_inj) (swapCrown_adj hc_adj) hc_dom' hw_not'
          (by simpa [swapCrown] using hB) (by simpa [swapCrown] using hA))

end CrownSupergraph

/-! ### 3. `s = 3` Branch B: Cocktail-Party Blowup CDS Forces `IsExtremalGraph 3 G` -/

section BranchB

/-- Induced 6-vertex path `P_6` (`p = vec6 0 0 1 2 3 4`) contradicts `largestInducedTreeSize G = 5`. -/
lemma false_of_p6 {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (htree : largestInducedTreeSize G = 5)
    {v0 v1 v2 v3 v4 v5 : α}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5)
    (ne02 : v0 ≠ v2) (ne03 : v0 ≠ v3) (ne04 : v0 ≠ v4) (ne05 : v0 ≠ v5)
    (ne13 : v1 ≠ v3) (ne14 : v1 ≠ v4) (ne15 : v1 ≠ v5)
    (ne24 : v2 ≠ v4) (ne25 : v2 ≠ v5) (ne35 : v3 ≠ v5)
    (n02 : ¬ G.Adj v0 v2) (n03 : ¬ G.Adj v0 v3) (n04 : ¬ G.Adj v0 v4) (n05 : ¬ G.Adj v0 v5)
    (n13 : ¬ G.Adj v1 v3) (n14 : ¬ G.Adj v1 v4) (n15 : ¬ G.Adj v1 v5)
    (n24 : ¬ G.Adj v2 v4) (n25 : ¬ G.Adj v2 v5) (n35 : ¬ G.Adj v3 v5) :
    False := by
  let f : Fin 6 → α := vec6 v0 v1 v2 v3 v4 v5
  let p : Fin 6 → Fin 6 := vec6 0 0 1 2 3 4
  refine false_of_parent_six htree f p (by decide) ?_ ?_
  · intro r hr
    fin_cases r
    · simp at hr
    · exact h01.symm
    · exact h12.symm
    · exact h23.symm
    · exact h34.symm
    · exact h45.symm
  · intro r s hsr hne
    fin_cases r <;> fin_cases s <;>
      first
      | (exfalso; revert hsr; decide)
      | (exfalso; dsimp only [p, vec6] at hne; revert hne; decide)
      | (dsimp only [f, vec6]; constructor)
    all_goals first
      | exact ne02 | exact ne03 | exact ne04 | exact ne05
      | exact ne13 | exact ne14 | exact ne15 | exact ne24 | exact ne25 | exact ne35
      | exact fun h => n02 h.symm | exact fun h => n03 h.symm
      | exact fun h => n04 h.symm | exact fun h => n05 h.symm
      | exact fun h => n13 h.symm | exact fun h => n14 h.symm | exact fun h => n15 h.symm
      | exact fun h => n24 h.symm | exact fun h => n25 h.symm | exact fun h => n35 h.symm

/-- Induced 6-tree with parent vector `vec6 0 0 1 2 2 4` contradicts `largestInducedTreeSize G = 5`. -/
lemma false_of_tree_001224 {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (htree : largestInducedTreeSize G = 5)
    {v0 v1 v2 v3 v4 v5 : α}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h24 : G.Adj v2 v4) (h45 : G.Adj v4 v5)
    (ne02 : v0 ≠ v2) (ne03 : v0 ≠ v3) (ne04 : v0 ≠ v4) (ne05 : v0 ≠ v5)
    (ne13 : v1 ≠ v3) (ne14 : v1 ≠ v4) (ne15 : v1 ≠ v5)
    (ne25 : v2 ≠ v5) (ne34 : v3 ≠ v4) (ne35 : v3 ≠ v5)
    (n02 : ¬ G.Adj v0 v2) (n03 : ¬ G.Adj v0 v3) (n04 : ¬ G.Adj v0 v4) (n05 : ¬ G.Adj v0 v5)
    (n13 : ¬ G.Adj v1 v3) (n14 : ¬ G.Adj v1 v4) (n15 : ¬ G.Adj v1 v5)
    (n25 : ¬ G.Adj v2 v5) (n34 : ¬ G.Adj v3 v4) (n35 : ¬ G.Adj v3 v5) :
    False := by
  let f : Fin 6 → α := vec6 v0 v1 v2 v3 v4 v5
  let p : Fin 6 → Fin 6 := vec6 0 0 1 2 2 4
  refine false_of_parent_six htree f p (by decide) ?_ ?_
  · intro r hr
    fin_cases r
    · simp at hr
    · exact h01.symm
    · exact h12.symm
    · exact h23.symm
    · exact h24.symm
    · exact h45.symm
  · intro r s hsr hne
    fin_cases r <;> fin_cases s <;>
      first
      | (exfalso; revert hsr; decide)
      | (exfalso; dsimp only [p, vec6] at hne; revert hne; decide)
      | (dsimp only [f, vec6]; constructor)
    all_goals first
      | exact ne02 | exact ne03 | exact ne04 | exact ne05
      | exact ne13 | exact ne14 | exact ne15 | exact ne25 | exact ne34 | exact ne35
      | exact fun h => n02 h.symm | exact fun h => n03 h.symm
      | exact fun h => n04 h.symm | exact fun h => n05 h.symm
      | exact fun h => n13 h.symm | exact fun h => n14 h.symm | exact fun h => n15 h.symm
      | exact fun h => n25 h.symm | exact fun h => n34 h.symm | exact fun h => n35 h.symm

/-- Induced 6-tree with parent vector `vec6 0 0 1 1 3 4` contradicts `largestInducedTreeSize G = 5`. -/
lemma false_of_tree_001134 {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (htree : largestInducedTreeSize G = 5)
    {v0 v1 v2 v3 v4 v5 : α}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h13 : G.Adj v1 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5)
    (ne02 : v0 ≠ v2) (ne03 : v0 ≠ v3) (ne04 : v0 ≠ v4) (ne05 : v0 ≠ v5)
    (ne14 : v1 ≠ v4) (ne15 : v1 ≠ v5)
    (ne23 : v2 ≠ v3) (ne24 : v2 ≠ v4) (ne25 : v2 ≠ v5) (ne35 : v3 ≠ v5)
    (n02 : ¬ G.Adj v0 v2) (n03 : ¬ G.Adj v0 v3) (n04 : ¬ G.Adj v0 v4) (n05 : ¬ G.Adj v0 v5)
    (n14 : ¬ G.Adj v1 v4) (n15 : ¬ G.Adj v1 v5)
    (n23 : ¬ G.Adj v2 v3) (n24 : ¬ G.Adj v2 v4) (n25 : ¬ G.Adj v2 v5) (n35 : ¬ G.Adj v3 v5) :
    False := by
  let f : Fin 6 → α := vec6 v0 v1 v2 v3 v4 v5
  let p : Fin 6 → Fin 6 := vec6 0 0 1 1 3 4
  refine false_of_parent_six htree f p (by decide) ?_ ?_
  · intro r hr
    fin_cases r
    · simp at hr
    · exact h01.symm
    · exact h12.symm
    · exact h13.symm
    · exact h34.symm
    · exact h45.symm
  · intro r s hsr hne
    fin_cases r <;> fin_cases s <;>
      first
      | (exfalso; revert hsr; decide)
      | (exfalso; dsimp only [p, vec6] at hne; revert hne; decide)
      | (dsimp only [f, vec6]; constructor)
    all_goals first
      | exact ne02 | exact ne03 | exact ne04 | exact ne05
      | exact ne14 | exact ne15 | exact ne23 | exact ne24 | exact ne25 | exact ne35
      | exact fun h => n02 h.symm | exact fun h => n03 h.symm
      | exact fun h => n04 h.symm | exact fun h => n05 h.symm
      | exact fun h => n14 h.symm | exact fun h => n15 h.symm
      | exact fun h => n23 h.symm | exact fun h => n24 h.symm
      | exact fun h => n25 h.symm | exact fun h => n35 h.symm

/-- Induced 6-tree with parent vector `vec6 0 0 1 1 3 3` contradicts `largestInducedTreeSize G = 5`. -/
lemma false_of_tree_001133 {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (htree : largestInducedTreeSize G = 5)
    {v0 v1 v2 v3 v4 v5 : α}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h13 : G.Adj v1 v3)
    (h34 : G.Adj v3 v4) (h35 : G.Adj v3 v5)
    (ne02 : v0 ≠ v2) (ne03 : v0 ≠ v3) (ne04 : v0 ≠ v4) (ne05 : v0 ≠ v5)
    (ne14 : v1 ≠ v4) (ne15 : v1 ≠ v5)
    (ne23 : v2 ≠ v3) (ne24 : v2 ≠ v4) (ne25 : v2 ≠ v5) (ne45 : v4 ≠ v5)
    (n02 : ¬ G.Adj v0 v2) (n03 : ¬ G.Adj v0 v3) (n04 : ¬ G.Adj v0 v4) (n05 : ¬ G.Adj v0 v5)
    (n14 : ¬ G.Adj v1 v4) (n15 : ¬ G.Adj v1 v5)
    (n23 : ¬ G.Adj v2 v3) (n24 : ¬ G.Adj v2 v4) (n25 : ¬ G.Adj v2 v5) (n45 : ¬ G.Adj v4 v5) :
    False := by
  let f : Fin 6 → α := vec6 v0 v1 v2 v3 v4 v5
  let p : Fin 6 → Fin 6 := vec6 0 0 1 1 3 3
  refine false_of_parent_six htree f p (by decide) ?_ ?_
  · intro r hr
    fin_cases r
    · simp at hr
    · exact h01.symm
    · exact h12.symm
    · exact h13.symm
    · exact h34.symm
    · exact h35.symm
  · intro r s hsr hne
    fin_cases r <;> fin_cases s <;>
      first
      | (exfalso; revert hsr; decide)
      | (exfalso; dsimp only [p, vec6] at hne; revert hne; decide)
      | (dsimp only [f, vec6]; constructor)
    all_goals first
      | exact ne02 | exact ne03 | exact ne04 | exact ne05
      | exact ne14 | exact ne15 | exact ne23 | exact ne24 | exact ne25 | exact ne45
      | exact fun h => n02 h.symm | exact fun h => n03 h.symm
      | exact fun h => n04 h.symm | exact fun h => n05 h.symm
      | exact fun h => n14 h.symm | exact fun h => n15 h.symm
      | exact fun h => n23 h.symm | exact fun h => n24 h.symm
      | exact fun h => n25 h.symm | exact fun h => n45 h.symm

/-- Induced `P_6` elimination for domination of `Q_3`: given an induced `P_5` `x0-x1-x2-x3-x4`,
a vertex `u` touching `x0` and missing `x2, x3, x4`, and a vertex `y` touching `u` and missing
`x1, x2, x3, x4`, we obtain an induced `P_6` (either `u-x0-x1-x2-x3-x4` or `y-u-x1-x2-x3-x4`),
contradicting `largestInducedTreeSize G = 5`. -/
lemma false_of_p5_ext {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (htree : largestInducedTreeSize G = 5)
    {y u x0 x1 x2 x3 x4 : α}
    (hy1 : y ≠ x1) (hy2 : y ≠ x2) (hy3 : y ≠ x3) (hy4 : y ≠ x4)
    (hu1 : u ≠ x1) (hu2 : u ≠ x2) (hu3 : u ≠ x3) (hu4 : u ≠ x4)
    (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4)
    (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h24 : x2 ≠ x4)
    (h_yu : G.Adj y u)
    (hn_y1 : ¬ G.Adj y x1) (hn_y2 : ¬ G.Adj y x2) (hn_y3 : ¬ G.Adj y x3) (hn_y4 : ¬ G.Adj y x4)
    (h_u0 : G.Adj u x0)
    (hn_u2 : ¬ G.Adj u x2) (hn_u3 : ¬ G.Adj u x3) (hn_u4 : ¬ G.Adj u x4)
    (h_01 : G.Adj x0 x1) (h_12 : G.Adj x1 x2) (h_23 : G.Adj x2 x3) (h_34 : G.Adj x3 x4)
    (hn_02 : ¬ G.Adj x0 x2) (hn_03 : ¬ G.Adj x0 x3) (hn_04 : ¬ G.Adj x0 x4)
    (hn_13 : ¬ G.Adj x1 x3) (hn_14 : ¬ G.Adj x1 x4) (hn_24 : ¬ G.Adj x2 x4) :
    False := by
  by_cases h_u1 : G.Adj u x1
  · exact false_of_p6 htree h_yu h_u1 h_12 h_23 h_34
      hy1 hy2 hy3 hy4 hu2 hu3 hu4 h13 h14 h24
      hn_y1 hn_y2 hn_y3 hn_y4 hn_u2 hn_u3 hn_u4 hn_13 hn_14 hn_24
  · exact false_of_p6 htree h_u0 h_01 h_12 h_23 h_34
      hu1 hu2 hu3 hu4 h02 h03 h04 h13 h14 h24
      h_u1 hn_u2 hn_u3 hn_u4 hn_02 hn_03 hn_04 hn_13 hn_14 hn_24

/-- Explicit 8-vertex `crownGraph 4` (`Q_3`) embedding for Branch B (`k = 2`). -/
def branchB_crown4 {α : Type*} (a b w z : Fin 2 → α) : Bool × Fin 4 → α
  | (false, ⟨0, _⟩) => a 0
  | (false, ⟨1, _⟩) => b 0
  | (false, ⟨2, _⟩) => w 1
  | (false, ⟨3, _⟩) => z 1
  | (true, ⟨0, _⟩) => z 0
  | (true, ⟨1, _⟩) => w 0
  | (true, ⟨2, _⟩) => b 1
  | (true, ⟨3, _⟩) => a 1

lemma branchB_crown4_inj {α : Type*} {a b w z : Fin 2 → α}
    (ha_ne : ∀ {i j : Fin 2}, i ≠ j → a i ≠ a j)
    (hb_ne : ∀ {i j : Fin 2}, i ≠ j → b i ≠ b j)
    (hw_ne : ∀ {i j : Fin 2}, i ≠ j → w i ≠ w j)
    (hz_ne : ∀ {i j : Fin 2}, i ≠ j → z i ≠ z j)
    (hab_ne : ∀ i j : Fin 2, a i ≠ b j)
    (hwa_ne : ∀ i j : Fin 2, w i ≠ a j)
    (hwb_ne : ∀ i j : Fin 2, w i ≠ b j)
    (hza_ne : ∀ i j : Fin 2, z i ≠ a j)
    (hzb_ne : ∀ i j : Fin 2, z i ≠ b j)
    (hwz_all_ne : ∀ i j : Fin 2, w i ≠ z j) :
    Function.Injective (branchB_crown4 a b w z) := by
  have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  intro x y hxy
  rcases x with ⟨bx, ix⟩; rcases y with ⟨by_, iy⟩
  cases bx <;> cases by_ <;> fin_cases ix <;> fin_cases iy <;>
    first
    | rfl
    | (exfalso; dsimp only [branchB_crown4] at hxy;
       first
       | exact ha_ne h01 hxy | exact ha_ne h10 hxy
       | exact hb_ne h01 hxy | exact hb_ne h10 hxy
       | exact hw_ne h01 hxy | exact hw_ne h10 hxy
       | exact hz_ne h01 hxy | exact hz_ne h10 hxy
       | exact hab_ne _ _ hxy | exact (hab_ne _ _).symm hxy
       | exact hwa_ne _ _ hxy | exact (hwa_ne _ _).symm hxy
       | exact hwb_ne _ _ hxy | exact (hwb_ne _ _).symm hxy
       | exact hza_ne _ _ hxy | exact (hza_ne _ _).symm hxy
       | exact hzb_ne _ _ hxy | exact (hzb_ne _ _).symm hxy
       | exact hwz_all_ne _ _ hxy | exact (hwz_all_ne _ _).symm hxy)

lemma branchB_crown4_adj {α : Type*} {G : SimpleGraph α} {a b w z : Fin 2 → α}
    (hwa : ∀ i : Fin 2, G.Adj (w i) (a i))
    (hzb : ∀ i : Fin 2, G.Adj (z i) (b i))
    (haa_adj : ∀ {i j : Fin 2}, i ≠ j → G.Adj (a i) (a j))
    (hbb_adj : ∀ {i j : Fin 2}, i ≠ j → G.Adj (b i) (b j))
    (hab_adj : ∀ {i j : Fin 2}, i ≠ j → G.Adj (a i) (b j))
    (hww_adj : ∀ {i j : Fin 2}, i ≠ j → G.Adj (w i) (w j))
    (hzz_adj : ∀ {i j : Fin 2}, i ≠ j → G.Adj (z i) (z j))
    (hwz_adj : ∀ {i j : Fin 2}, i ≠ j → G.Adj (w i) (z j))
    (hab_nadj : ∀ i : Fin 2, ¬ G.Adj (a i) (b i))
    (hwz_nadj : ∀ i : Fin 2, ¬ G.Adj (w i) (z i))
    (hwa_nadj : ∀ {i j : Fin 2}, i ≠ j → ¬ G.Adj (w i) (a j))
    (hzb_nadj : ∀ {i j : Fin 2}, i ≠ j → ¬ G.Adj (z i) (b j))
    (hwb_nadj : ∀ i j : Fin 2, ¬ G.Adj (w i) (b j))
    (hza_nadj : ∀ i j : Fin 2, ¬ G.Adj (z i) (a j)) :
    ∀ x y : Bool × Fin 4,
      G.Adj (branchB_crown4 a b w z x) (branchB_crown4 a b w z y) ↔ (crownGraph 4).Adj x y := by
  have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  have hcross : ∀ ix iy : Fin 4,
      G.Adj (branchB_crown4 a b w z (false, ix)) (branchB_crown4 a b w z (true, iy)) ↔
        (crownGraph 4).Adj (false, ix) (true, iy) := by
    intro ix iy
    fin_cases ix <;> fin_cases iy <;>
      dsimp only [branchB_crown4, crownGraph]
    · exact iff_of_false (fun h => hza_nadj 0 0 h.symm) (by decide)
    · exact iff_of_true (hwa 0).symm (by decide)
    · exact iff_of_true (hab_adj h01) (by decide)
    · exact iff_of_true (haa_adj h01) (by decide)
    · exact iff_of_true (hzb 0).symm (by decide)
    · exact iff_of_false (fun h => hwb_nadj 0 0 h.symm) (by decide)
    · exact iff_of_true (hbb_adj h01) (by decide)
    · exact iff_of_true (hab_adj h10).symm (by decide)
    · exact iff_of_true (hwz_adj h10) (by decide)
    · exact iff_of_true (hww_adj h10) (by decide)
    · exact iff_of_false (hwb_nadj 1 1) (by decide)
    · exact iff_of_true (hwa 1) (by decide)
    · exact iff_of_true (hzz_adj h10) (by decide)
    · exact iff_of_true (hwz_adj h01).symm (by decide)
    · exact iff_of_true (hzb 1) (by decide)
    · exact iff_of_false (hza_nadj 1 1) (by decide)
  rintro ⟨bx, ix⟩ ⟨by_, iy⟩
  cases bx <;> cases by_
  · fin_cases ix <;> fin_cases iy <;>
      dsimp only [branchB_crown4, crownGraph] <;>
      refine iff_of_false ?_ (by decide)
    · exact G.loopless.irrefl _
    · exact hab_nadj 0
    · exact fun h => hwa_nadj h10 h.symm
    · exact fun h => hza_nadj 1 0 h.symm
    · exact fun h => hab_nadj 0 h.symm
    · exact G.loopless.irrefl _
    · exact fun h => hwb_nadj 1 0 h.symm
    · exact fun h => hzb_nadj h10 h.symm
    · exact hwa_nadj h10
    · exact hwb_nadj 1 0
    · exact G.loopless.irrefl _
    · exact hwz_nadj 1
    · exact hza_nadj 1 0
    · exact hzb_nadj h10
    · exact fun h => hwz_nadj 1 h.symm
    · exact G.loopless.irrefl _
  · exact hcross ix iy
  · rw [G.adj_comm, (crownGraph 4).adj_comm]
    exact hcross iy ix
  · fin_cases ix <;> fin_cases iy <;>
      dsimp only [branchB_crown4, crownGraph] <;>
      refine iff_of_false ?_ (by decide)
    · exact G.loopless.irrefl _
    · exact fun h => hwz_nadj 0 h.symm
    · exact hzb_nadj h01
    · exact hza_nadj 0 1
    · exact hwz_nadj 0
    · exact G.loopless.irrefl _
    · exact hwb_nadj 0 1
    · exact hwa_nadj h01
    · exact fun h => hzb_nadj h01 h.symm
    · exact fun h => hwb_nadj 0 1 h.symm
    · exact G.loopless.irrefl _
    · exact fun h => hab_nadj 1 h.symm
    · exact fun h => hza_nadj 0 1 h.symm
    · exact fun h => hwa_nadj h01 h.symm
    · exact hab_nadj 1
    · exact G.loopless.irrefl _

/-- **Branch B for `s = 3`**: if `G` is a finite connected graph with `rad(G) = 3` and
`largestInducedTreeSize G = 5`, and `D` is a minimum connected dominating set inducing an
`s = 2` extremal graph (a clique blowup of `cocktailGraph k`, `k ≥ 2`), then `k = 2`, `G`
contains an induced dominating `crownGraph 4`, and therefore `IsExtremalGraph 3 G`. -/
theorem extremal_s3_branchB {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (hG : G.Connected) (hrad : G.radius.toNat = 3)
    (htree : largestInducedTreeSize G = 5)
    {D : Finset α} (hD : IsMinCDS G D)
    (hD_ext : IsExtremalGraph 2 (G.induce (D : Set α))) :
    IsExtremalGraph 3 G := by
  classical
  obtain ⟨k, hk, f, hfsurj, hfadj⟩ := hD_ext
  have hD_adj : ∀ u v : ↥(D : Set α),
      G.Adj u.1 v.1 ↔ u ≠ v ∧ (f u = f v ∨ (f u).1 ≠ (f v).1) := hfadj
  -- Any vertex `y` at distance ≥ 3 from `d ∈ D` lies outside `D` and sees only `D`-vertices
  -- in the antipodal bag `((f d).1, !(f d).2)`.
  have hanti_dom : ∀ (d : ↥(D : Set α)) (y : α), 3 ≤ G.dist d.1 y →
      y ∉ D ∧
      (∀ d' : ↥(D : Set α), G.Adj y d'.1 → f d' = ((f d).1, !(f d).2)) ∧
      (∃ d' : ↥(D : Set α), f d' = ((f d).1, !(f d).2) ∧ G.Adj y d'.1) := by
    intro d y hdist
    have hy_notD : y ∉ D := by
      intro hyD
      let d' : ↥(D : Set α) := ⟨y, hyD⟩
      have hle2 : G.dist d.1 y ≤ 2 := by
        by_cases hEq : d = d'
        · have : d.1 = y := congrArg Subtype.val hEq
          rw [this]; simp
        · by_cases hbag : f d = f d' ∨ (f d).1 ≠ (f d').1
          · exact dist_le_two_of_adj ((hD_adj d d').mpr ⟨hEq, hbag⟩)
          · push Not at hbag
            have hcard : 1 ≤ (Finset.univ.erase (f d).1 : Finset (Fin k)).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              omega
            obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase (f d).1).card)
            have hjd : j ≠ (f d).1 := (Finset.mem_erase.mp hj).1
            obtain ⟨e, hfe⟩ := hfsurj (j, false)
            have hde : d ≠ e := fun h => hjd (by
              have h1 := congrArg (fun x => (f x).1) h
              rw [hfe] at h1
              exact h1.symm)
            have hed' : e ≠ d' := fun h => hjd (by
              have h1 := congrArg (fun x => (f x).1) h
              rw [hfe, ← hbag.2] at h1
              exact h1)
            have h1 : G.Adj d.1 e.1 := (hD_adj d e).mpr ⟨hde, Or.inr (by rw [hfe]; exact hjd.symm)⟩
            have h2 : G.Adj e.1 y :=
              (hD_adj e d').mpr ⟨hed', Or.inr (by rw [hfe, ← hbag.2]; exact hjd)⟩
            exact dist_le_two_of_adj_adj h1 h2
      omega
    have honly : ∀ d' : ↥(D : Set α), G.Adj y d'.1 → f d' = ((f d).1, !(f d).2) := by
      intro d' hyd'
      by_contra hne_bag
      have hle2 : G.dist d.1 y ≤ 2 := by
        by_cases hEq : d = d'
        · rw [hEq]; exact dist_le_two_of_adj hyd'.symm
        · have hbag : f d = f d' ∨ (f d).1 ≠ (f d').1 := by
            by_contra hnor
            push Not at hnor
            apply hne_bag
            refine Prod.ext hnor.2.symm ?_
            cases h1 : (f d).2 <;> cases h2 : (f d').2
            · exact (hnor.1 (Prod.ext hnor.2 (by rw [h1, h2]))).elim
            · simp
            · simp
            · exact (hnor.1 (Prod.ext hnor.2 (by rw [h1, h2]))).elim
          exact dist_le_two_of_adj_adj ((hD_adj d d').mpr ⟨hEq, hbag⟩) hyd'.symm
      omega
    have hex : ∃ d' : ↥(D : Set α), f d' = ((f d).1, !(f d).2) ∧ G.Adj y d'.1 := by
      rcases hD.1.2.2 y with hyD | ⟨v, hvD, hyv⟩
      · exact (hy_notD hyD).elim
      · exact ⟨⟨v, hvD⟩, honly ⟨v, hvD⟩ hyv, hyv⟩
    exact ⟨hy_notD, honly, hex⟩
  -- For each part `i : Fin k`, pick `a i, b i ∈ D` and `w i, z i ∉ D`.
  have hpart : ∀ i : Fin k, ∃ (a b : ↥(D : Set α)) (w z : α),
      f a = (i, false) ∧ f b = (i, true) ∧
      w ∉ D ∧ z ∉ D ∧
      G.Adj w a.1 ∧ G.Adj z b.1 ∧
      (∀ d : ↥(D : Set α), G.Adj w d.1 → f d = (i, false)) ∧
      (∀ d : ↥(D : Set α), G.Adj z d.1 → f d = (i, true)) ∧
      w ≠ z ∧ ¬ G.Adj w z := by
    intro i
    obtain ⟨a0, ha0⟩ := hfsurj (i, false)
    obtain ⟨z, hz_dist⟩ := exists_dist_ge_radius hG a0.1
    rw [hrad] at hz_dist
    obtain ⟨hz_notD, hz_only, b, hb_bag, hzb⟩ := hanti_dom a0 z hz_dist
    rw [ha0] at hz_only hb_bag
    simp only [Bool.not_false] at hz_only hb_bag
    obtain ⟨w, hw_dist⟩ := exists_dist_ge_radius hG b.1
    rw [hrad] at hw_dist
    obtain ⟨hw_notD, hw_only, a, ha_bag, hwa⟩ := hanti_dom b w hw_dist
    rw [hb_bag] at hw_only ha_bag
    simp only [Bool.not_true] at hw_only ha_bag
    have hwz_ne : w ≠ z := by
      rintro rfl
      have := dist_le_two_of_adj hzb.symm
      omega
    have hwz_nadj : ¬ G.Adj w z := fun h => by
      have := dist_le_two_of_adj_adj hzb.symm h.symm
      omega
    exact ⟨a, b, w, z, ha_bag, hb_bag, hw_notD, hz_notD, hwa, hzb, hw_only, hz_only,
      hwz_ne, hwz_nadj⟩
  choose a b w z ha_bag hb_bag hw_notD hz_notD hwa hzb hw_only hz_only hwz_ne hwz_nadj using hpart
  -- Basic distinctness and adjacency properties among `a i, b i, w i, z i`.
  have ha_ne : ∀ {i j : Fin k}, i ≠ j → (a i).1 ≠ (a j).1 := by
    intro i j hij h
    exact hij (congrArg Prod.fst ((ha_bag i).symm.trans ((congrArg f (Subtype.ext h)).trans (ha_bag j))))
  have hb_ne : ∀ {i j : Fin k}, i ≠ j → (b i).1 ≠ (b j).1 := by
    intro i j hij h
    exact hij (congrArg Prod.fst ((hb_bag i).symm.trans ((congrArg f (Subtype.ext h)).trans (hb_bag j))))
  have hab_ne : ∀ i j : Fin k, (a i).1 ≠ (b j).1 := by
    intro i j h
    have := (ha_bag i).symm.trans ((congrArg f (Subtype.ext h)).trans (hb_bag j))
    simp at this
  have hwa_ne : ∀ i j : Fin k, w i ≠ (a j).1 := fun i j h => hw_notD i (h ▸ (a j).2)
  have hwb_ne : ∀ i j : Fin k, w i ≠ (b j).1 := fun i j h => hw_notD i (h ▸ (b j).2)
  have hza_ne : ∀ i j : Fin k, z i ≠ (a j).1 := fun i j h => hz_notD i (h ▸ (a j).2)
  have hzb_ne : ∀ i j : Fin k, z i ≠ (b j).1 := fun i j h => hz_notD i (h ▸ (b j).2)
  have hw_ne : ∀ {i j : Fin k}, i ≠ j → w i ≠ w j := by
    intro i j hij h
    have h1 := hw_only j (a i) (h ▸ hwa i)
    rw [ha_bag i] at h1
    exact hij (congrArg Prod.fst h1)
  have hz_ne : ∀ {i j : Fin k}, i ≠ j → z i ≠ z j := by
    intro i j hij h
    have h1 := hz_only j (b i) (h ▸ hzb i)
    rw [hb_bag i] at h1
    exact hij (congrArg Prod.fst h1)
  have hwz_all_ne : ∀ i j : Fin k, w i ≠ z j := by
    intro i j h
    have h1 := hz_only j (a i) (h ▸ hwa i)
    rw [ha_bag i] at h1
    simp at h1
  have haa_adj : ∀ {i j : Fin k}, i ≠ j → G.Adj (a i).1 (a j).1 := by
    intro i j hij
    exact (hD_adj (a i) (a j)).mpr ⟨fun h => ha_ne hij (congrArg Subtype.val h),
      Or.inr (by rw [ha_bag, ha_bag]; exact hij)⟩
  have hbb_adj : ∀ {i j : Fin k}, i ≠ j → G.Adj (b i).1 (b j).1 := by
    intro i j hij
    exact (hD_adj (b i) (b j)).mpr ⟨fun h => hb_ne hij (congrArg Subtype.val h),
      Or.inr (by rw [hb_bag, hb_bag]; exact hij)⟩
  have hab_adj : ∀ {i j : Fin k}, i ≠ j → G.Adj (a i).1 (b j).1 := by
    intro i j hij
    exact (hD_adj (a i) (b j)).mpr ⟨fun h => hab_ne i j (congrArg Subtype.val h),
      Or.inr (by rw [ha_bag, hb_bag]; exact hij)⟩
  have hab_nadj : ∀ i : Fin k, ¬ G.Adj (a i).1 (b i).1 := by
    intro i h
    have h' := ((hD_adj (a i) (b i)).mp h).2
    rw [ha_bag i, hb_bag i] at h'
    simp at h'
  have hwa_nadj : ∀ {i j : Fin k}, i ≠ j → ¬ G.Adj (w i) (a j).1 := by
    intro i j hij h
    have h1 := hw_only i (a j) h
    rw [ha_bag j] at h1
    exact hij (congrArg Prod.fst h1).symm
  have hwb_nadj : ∀ i j : Fin k, ¬ G.Adj (w i) (b j).1 := by
    intro i j h
    have h1 := hw_only i (b j) h
    rw [hb_bag j] at h1
    simp at h1
  have hza_nadj : ∀ i j : Fin k, ¬ G.Adj (z i) (a j).1 := by
    intro i j h
    have h1 := hz_only i (a j) h
    rw [ha_bag j] at h1
    simp at h1
  have hzb_nadj : ∀ {i j : Fin k}, i ≠ j → ¬ G.Adj (z i) (b j).1 := by
    intro i j hij h
    have h1 := hz_only i (b j) h
    rw [hb_bag j] at h1
    exact hij (congrArg Prod.fst h1).symm
  -- Step 1: `¬ (w i ~ w j) → w j ~ z i`, and symmetrically `¬ (z i ~ z j) → z j ~ w i`.
  have hww_imp : ∀ {i j : Fin k}, i ≠ j → ¬ G.Adj (w i) (w j) → G.Adj (w j) (z i) := by
    intro i j hij hnww
    by_contra hnwz
    exact false_of_tree_001224 htree
      (hwa i) (haa_adj hij) (hwa j).symm (hab_adj hij.symm) (hzb i).symm
      (hwa_ne i j) (hw_ne hij) (hwb_ne i i) (hwz_all_ne i i)
      (hwa_ne j i).symm (hab_ne i i) (hza_ne i i).symm
      (hza_ne i j).symm (hwb_ne j i) (hwz_all_ne j i)
      (hwa_nadj hij) hnww (hwb_nadj i i) (hwz_nadj i)
      (fun h => hwa_nadj hij.symm h.symm) (hab_nadj i) (fun h => hza_nadj i i h.symm)
      (fun h => hza_nadj i j h.symm) (hwb_nadj j i) hnwz
  have hzz_imp : ∀ {i j : Fin k}, i ≠ j → ¬ G.Adj (z i) (z j) → G.Adj (z j) (w i) := by
    intro i j hij hnzz
    by_contra hnzw
    exact false_of_tree_001224 htree
      (hzb i) (hbb_adj hij) (hzb j).symm (hab_adj hij).symm (hwa i).symm
      (hzb_ne i j) (hz_ne hij) (hza_ne i i) (hwz_all_ne i i).symm
      (hzb_ne j i).symm (hab_ne i i).symm (hwb_ne i i).symm
      (hwb_ne i j).symm (hza_ne j i) (hwz_all_ne i j).symm
      (hzb_nadj hij) hnzz (hza_nadj i i) (fun h => hwz_nadj i h.symm)
      (fun h => hzb_nadj hij.symm h.symm) (fun h => hab_nadj i h.symm) (fun h => hwb_nadj i i h.symm)
      (fun h => hwb_nadj i j h.symm) (hza_nadj j i) hnzw
  -- Step 2: `w i ~ z j` for all `i ≠ j`.
  have hwz_adj : ∀ {i j : Fin k}, i ≠ j → G.Adj (w i) (z j) := by
    intro i j hij
    by_contra hnwz
    have hww : G.Adj (w i) (w j) := by
      by_contra h
      exact hnwz (hww_imp hij.symm (fun h' => h h'.symm))
    have hzz : G.Adj (z i) (z j) := by
      by_contra h
      exact hnwz (hzz_imp hij h).symm
    by_cases hwjzi : G.Adj (w j) (z i)
    · exact false_of_tree_001134 htree
        hww (hwa j) hwjzi hzz (hzb j)
        (hwa_ne i j) (hwz_all_ne i i) (hwz_all_ne i j) (hwb_ne i j)
        (hwz_all_ne j j) (hwb_ne j j)
        (hza_ne i j).symm (hza_ne j j).symm (hab_ne j j) (hzb_ne i j)
        (hwa_nadj hij) (hwz_nadj i) hnwz (hwb_nadj i j)
        (hwz_nadj j) (hwb_nadj j j)
        (fun h => hza_nadj i j h.symm) (fun h => hza_nadj j j h.symm) (hab_nadj j) (hzb_nadj hij)
    · exact false_of_p6 htree
        hww (hwa j) (hab_adj hij.symm) (hzb i).symm hzz
        (hwa_ne i j) (hwb_ne i i) (hwz_all_ne i i) (hwz_all_ne i j)
        (hwb_ne j i) (hwz_all_ne j i) (hwz_all_ne j j)
        (hza_ne i j).symm (hza_ne j j).symm (hzb_ne j i).symm
        (hwa_nadj hij) (hwb_nadj i i) (hwz_nadj i) hnwz
        (hwb_nadj j i) hwjzi (hwz_nadj j)
        (fun h => hza_nadj i j h.symm) (fun h => hza_nadj j j h.symm) (fun h => hzb_nadj hij.symm h.symm)
  -- Step 3: `w i ~ w j` and `z i ~ z j` for all `i ≠ j`.
  have hww_adj : ∀ {i j : Fin k}, i ≠ j → G.Adj (w i) (w j) := by
    intro i j hij
    by_contra hnww
    exact false_of_p6 htree
      (hwa j) (hab_adj hij.symm) (hbb_adj hij) (hzb j).symm (hwz_adj hij).symm
      (hwb_ne j i) (hwb_ne j j) (hwz_all_ne j j) (hw_ne hij).symm
      (hab_ne j j) (hza_ne j j).symm (hwa_ne i j).symm
      (hzb_ne j i).symm (hwb_ne i i).symm (hwb_ne i j).symm
      (hwb_nadj j i) (hwb_nadj j j) (hwz_nadj j) (fun h => hnww h.symm)
      (hab_nadj j) (fun h => hza_nadj j j h.symm) (fun h => hwa_nadj hij h.symm)
      (fun h => hzb_nadj hij.symm h.symm) (fun h => hwb_nadj i i h.symm) (fun h => hwb_nadj i j h.symm)
  have hzz_adj : ∀ {i j : Fin k}, i ≠ j → G.Adj (z i) (z j) := by
    intro i j hij
    by_contra hnzz
    exact false_of_p6 htree
      (hzb j) (hab_adj hij).symm (haa_adj hij) (hwa j).symm (hwz_adj hij.symm)
      (hza_ne j i) (hza_ne j j) (hwz_all_ne j j).symm (hz_ne hij).symm
      (hab_ne j j).symm (hwb_ne j j).symm (hzb_ne i j).symm
      (hwa_ne j i).symm (hza_ne i i).symm (hza_ne i j).symm
      (hza_nadj j i) (hza_nadj j j) (fun h => hwz_nadj j h.symm) (fun h => hnzz h.symm)
      (fun h => hab_nadj j h.symm) (fun h => hwb_nadj j j h.symm) (fun h => hzb_nadj hij h.symm)
      (fun h => hwa_nadj hij.symm h.symm) (fun h => hza_nadj i i h.symm) (fun h => hza_nadj i j h.symm)
  -- Step 4: `k = 2`.
  have hk2 : k = 2 := by
    by_contra hne2
    have hk3 : 3 ≤ k := by omega
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    let i2 : Fin k := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    exact false_of_tree_001133 htree
      (haa_adj h01) (hab_adj h01.symm) (hwa i1).symm (hww_adj h12) (hwz_adj h12)
      (hab_ne i0 i0) (hwa_ne i1 i0).symm (hwa_ne i2 i0).symm (hza_ne i2 i0).symm
      (hwa_ne i2 i1).symm (hza_ne i2 i1).symm
      (hwb_ne i1 i0).symm (hwb_ne i2 i0).symm (hzb_ne i2 i0).symm (hwz_all_ne i2 i2)
      (hab_nadj i0) (fun h => hwa_nadj h01.symm h.symm) (fun h => hwa_nadj h02.symm h.symm)
      (fun h => hza_nadj i2 i0 h.symm)
      (fun h => hwa_nadj h12.symm h.symm) (fun h => hza_nadj i2 i1 h.symm)
      (fun h => hwb_nadj i1 i0 h.symm) (fun h => hwb_nadj i2 i0 h.symm)
      (fun h => hzb_nadj h02.symm h.symm) (hwz_nadj i2)
  -- Step 5: Construct the induced dominating `crownGraph 4` (`Q_3`).
  subst hk2
  have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  let c : Bool × Fin 4 → α := branchB_crown4 (fun i => (a i).1) (fun i => (b i).1) w z
  have hc_inj : Function.Injective c :=
    branchB_crown4_inj ha_ne hb_ne hw_ne hz_ne hab_ne hwa_ne hwb_ne hza_ne hzb_ne hwz_all_ne
  have hc_adj : ∀ x y : Bool × Fin 4, G.Adj (c x) (c y) ↔ (crownGraph 4).Adj x y :=
    branchB_crown4_adj hwa hzb haa_adj hbb_adj hab_adj hww_adj hzz_adj hwz_adj
      hab_nadj hwz_nadj hwa_nadj hzb_nadj hwb_nadj hza_nadj
  -- Step 6: `Set.range c` dominates `G`.
  have hc_dom : ∀ y : α, y ∈ Set.range c ∨ ∃ x : Bool × Fin 4, G.Adj y (c x) := by
    intro y
    by_contra hnot
    push Not at hnot
    obtain ⟨hy_notQ, hy_nadjQ⟩ := hnot
    have hy_notD : y ∉ D := by
      intro hyD
      let dy : ↥(D : Set α) := ⟨y, hyD⟩
      by_cases h0 : (f dy).1 = 0
      · have hne : dy ≠ a 1 := fun h => by
          have := congrArg (fun t => (f t).1) h
          rw [ha_bag 1] at this
          simp [h0] at this
        have hadj : G.Adj y (a 1).1 :=
          (hD_adj dy (a 1)).mpr ⟨hne, Or.inr (by rw [ha_bag 1]; simp [h0])⟩
        exact hy_nadjQ (true, 3) hadj
      · have h1 : (f dy).1 = 1 := by omega
        have hne : dy ≠ a 0 := fun h => by
          have := congrArg (fun t => (f t).1) h
          rw [ha_bag 0] at this
          simp [h1] at this
        have hadj : G.Adj y (a 0).1 :=
          (hD_adj dy (a 0)).mpr ⟨hne, Or.inr (by rw [ha_bag 0]; simp [h1])⟩
        exact hy_nadjQ (false, 0) hadj
    obtain ⟨u, huD, hyu⟩ : ∃ u ∈ D, G.Adj y u := by
      rcases hD.1.2.2 y with h | h
      · exact (hy_notD h).elim
      · exact h
    let du : ↥(D : Set α) := ⟨u, huD⟩
    have hu_notQ : u ∉ Set.range c := by
      rintro ⟨x, rfl⟩
      exact hy_nadjQ x hyu
    have hy_ne : ∀ x : Bool × Fin 4, y ≠ c x := fun x h => hy_notQ ⟨x, h.symm⟩
    have hu_ne : ∀ x : Bool × Fin 4, u ≠ c x := fun x h => hu_notQ ⟨x, h.symm⟩
    have hdu_a0 : du ≠ a 0 := fun h => hu_ne (false, 0) (congrArg Subtype.val h)
    have hdu_b0 : du ≠ b 0 := fun h => hu_ne (false, 1) (congrArg Subtype.val h)
    have hdu_a1 : du ≠ a 1 := fun h => hu_ne (true, 3) (congrArg Subtype.val h)
    have hdu_b1 : du ≠ b 1 := fun h => hu_ne (true, 2) (congrArg Subtype.val h)
    rcases hfu : f du with ⟨iu, bu⟩
    fin_cases iu <;> cases bu
    · -- `f du = (0, false)`: `P_5 = (a 0, w 0, z 1, z 0, b 0)`
      have hu_a0 : G.Adj u (a 0).1 :=
        (hD_adj du (a 0)).mpr ⟨hdu_a0, Or.inl (by rw [hfu, ha_bag 0]; rfl)⟩
      have hu_nb0 : ¬ G.Adj u (b 0).1 := fun h => by
        have h' := ((hD_adj du (b 0)).mp h).2; rw [hfu, hb_bag 0] at h'; simp at h'
      have hu_nz1 : ¬ G.Adj u (z 1) := fun h => by
        have h' := hz_only 1 du h.symm; rw [hfu] at h'; simp at h'
      have hu_nz0 : ¬ G.Adj u (z 0) := fun h => by
        have h' := hz_only 0 du h.symm; rw [hfu] at h'; simp at h'
      exact false_of_p5_ext htree
        (hy_ne (true, 1)) (hy_ne (false, 3)) (hy_ne (true, 0)) (hy_ne (false, 1))
        (hu_ne (true, 1)) (hu_ne (false, 3)) (hu_ne (true, 0)) (hu_ne (false, 1))
        (hza_ne 1 0).symm (hza_ne 0 0).symm (hab_ne 0 0)
        (hwz_all_ne 0 0) (hwb_ne 0 0) (hzb_ne 1 0)
        hyu (hy_nadjQ (true, 1)) (hy_nadjQ (false, 3)) (hy_nadjQ (true, 0)) (hy_nadjQ (false, 1))
        hu_a0 hu_nz1 hu_nz0 hu_nb0
        (hwa 0).symm (hwz_adj h01) (hzz_adj h10) (hzb 0)
        (fun h => hza_nadj 1 0 h.symm) (fun h => hza_nadj 0 0 h.symm) (hab_nadj 0)
        (hwz_nadj 0) (hwb_nadj 0 0) (hzb_nadj h10)
    · -- `f du = (0, true)`: `P_5 = (b 0, z 0, w 1, w 0, a 0)`
      have hu_b0 : G.Adj u (b 0).1 :=
        (hD_adj du (b 0)).mpr ⟨hdu_b0, Or.inl (by rw [hfu, hb_bag 0]; rfl)⟩
      have hu_na0 : ¬ G.Adj u (a 0).1 := fun h => by
        have h' := ((hD_adj du (a 0)).mp h).2; rw [hfu, ha_bag 0] at h'; simp at h'
      have hu_nw1 : ¬ G.Adj u (w 1) := fun h => by
        have h' := hw_only 1 du h.symm; rw [hfu] at h'; simp at h'
      have hu_nw0 : ¬ G.Adj u (w 0) := fun h => by
        have h' := hw_only 0 du h.symm; rw [hfu] at h'; simp at h'
      exact false_of_p5_ext htree
        (hy_ne (true, 0)) (hy_ne (false, 2)) (hy_ne (true, 1)) (hy_ne (false, 0))
        (hu_ne (true, 0)) (hu_ne (false, 2)) (hu_ne (true, 1)) (hu_ne (false, 0))
        (hwb_ne 1 0).symm (hwb_ne 0 0).symm (hab_ne 0 0).symm
        (hwz_all_ne 0 0).symm (hza_ne 0 0) (hwa_ne 1 0)
        hyu (hy_nadjQ (true, 0)) (hy_nadjQ (false, 2)) (hy_nadjQ (true, 1)) (hy_nadjQ (false, 0))
        hu_b0 hu_nw1 hu_nw0 hu_na0
        (hzb 0).symm (hwz_adj h10).symm (hww_adj h10) (hwa 0)
        (fun h => hwb_nadj 1 0 h.symm) (fun h => hwb_nadj 0 0 h.symm) (fun h => hab_nadj 0 h.symm)
        (fun h => hwz_nadj 0 h.symm) (hza_nadj 0 0) (hwa_nadj h10)
    · -- `f du = (1, false)`: `P_5 = (a 1, w 1, z 0, z 1, b 1)`
      have hu_a1 : G.Adj u (a 1).1 :=
        (hD_adj du (a 1)).mpr ⟨hdu_a1, Or.inl (by rw [hfu, ha_bag 1]; rfl)⟩
      have hu_nb1 : ¬ G.Adj u (b 1).1 := fun h => by
        have h' := ((hD_adj du (b 1)).mp h).2; rw [hfu, hb_bag 1] at h'; simp at h'
      have hu_nz0 : ¬ G.Adj u (z 0) := fun h => by
        have h' := hz_only 0 du h.symm; rw [hfu] at h'; simp at h'
      have hu_nz1 : ¬ G.Adj u (z 1) := fun h => by
        have h' := hz_only 1 du h.symm; rw [hfu] at h'; simp at h'
      exact false_of_p5_ext htree
        (hy_ne (false, 2)) (hy_ne (true, 0)) (hy_ne (false, 3)) (hy_ne (true, 2))
        (hu_ne (false, 2)) (hu_ne (true, 0)) (hu_ne (false, 3)) (hu_ne (true, 2))
        (hza_ne 0 1).symm (hza_ne 1 1).symm (hab_ne 1 1)
        (hwz_all_ne 1 1) (hwb_ne 1 1) (hzb_ne 0 1)
        hyu (hy_nadjQ (false, 2)) (hy_nadjQ (true, 0)) (hy_nadjQ (false, 3)) (hy_nadjQ (true, 2))
        hu_a1 hu_nz0 hu_nz1 hu_nb1
        (hwa 1).symm (hwz_adj h10) (hzz_adj h01) (hzb 1)
        (fun h => hza_nadj 0 1 h.symm) (fun h => hza_nadj 1 1 h.symm) (hab_nadj 1)
        (hwz_nadj 1) (hwb_nadj 1 1) (hzb_nadj h01)
    · -- `f du = (1, true)`: `P_5 = (b 1, z 1, w 0, w 1, a 1)`
      have hu_b1 : G.Adj u (b 1).1 :=
        (hD_adj du (b 1)).mpr ⟨hdu_b1, Or.inl (by rw [hfu, hb_bag 1]; rfl)⟩
      have hu_na1 : ¬ G.Adj u (a 1).1 := fun h => by
        have h' := ((hD_adj du (a 1)).mp h).2; rw [hfu, ha_bag 1] at h'; simp at h'
      have hu_nw0 : ¬ G.Adj u (w 0) := fun h => by
        have h' := hw_only 0 du h.symm; rw [hfu] at h'; simp at h'
      have hu_nw1 : ¬ G.Adj u (w 1) := fun h => by
        have h' := hw_only 1 du h.symm; rw [hfu] at h'; simp at h'
      exact false_of_p5_ext htree
        (hy_ne (false, 3)) (hy_ne (true, 1)) (hy_ne (false, 2)) (hy_ne (true, 3))
        (hu_ne (false, 3)) (hu_ne (true, 1)) (hu_ne (false, 2)) (hu_ne (true, 3))
        (hwb_ne 0 1).symm (hwb_ne 1 1).symm (hab_ne 1 1).symm
        (hwz_all_ne 1 1).symm (hza_ne 1 1) (hwa_ne 0 1)
        hyu (hy_nadjQ (false, 3)) (hy_nadjQ (true, 1)) (hy_nadjQ (false, 2)) (hy_nadjQ (true, 3))
        hu_b1 hu_nw0 hu_nw1 hu_na1
        (hzb 1).symm (hwz_adj h01).symm (hww_adj h01) (hwa 1)
        (fun h => hwb_nadj 0 1 h.symm) (fun h => hwb_nadj 1 1 h.symm) (fun h => hab_nadj 1 h.symm)
        (fun h => hwz_nadj 1 h.symm) (hza_nadj 1 1) (hwa_nadj h01)
  -- Step 7: Apply `crown_supergraph_blowup`.
  exact Or.inr (crown_supergraph_blowup hG hrad htree (Or.inl rfl) c hc_inj hc_adj hc_dom)

end BranchB

end WrittenOnTheWallII.GraphConjecture84
