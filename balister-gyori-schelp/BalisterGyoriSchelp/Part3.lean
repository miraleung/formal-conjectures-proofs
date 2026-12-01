/-
Copyright 2026 The Formal Conjectures Authors and Mira Leung.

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

public import BalisterGyoriSchelp.Defs
public import Mathlib

/-!
# Balister–Győri–Schelp Conjecture — Part3

Spanning trees, tree sums, forests, and 2-adic valuations.
-/

@[expose] public section

namespace Arxiv.«2607.08630»

namespace Part3


section Trees

variable {α : Type*} [DecidableEq α]

/-- An unordered binary tree on a finite set `A` (whose size is a power of two),
represented by its `Finset (Finset α)` of nodes. -/
inductive IsTree : Finset α → Finset (Finset α) → Prop where
  | leaf (a : α) : IsTree {a} {{a}}
  | node (A A' A'' : Finset α) (T' T'' : Finset (Finset α)) :
      2 ≤ A.card →
      Disjoint A' A'' →
      A' ∪ A'' = A →
      A'.card = A''.card →
      IsTree A' T' →
      IsTree A'' T'' →
      IsTree A (insert A (T' ∪ T''))

lemma isTree_root_mem {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) : A ∈ T := by
  cases hT with
  | leaf a => simp
  | node => exact Finset.mem_insert_self _ _

lemma isTree_subset {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    ∀ C ∈ T, C ⊆ A := by
  induction hT with
  | leaf a =>
    intro C hC
    simp only [Finset.mem_singleton] at hC
    subst hC
    exact Finset.Subset.rfl
  | node A A' A'' T' T'' _ _ hU _ _ _ ih' ih'' =>
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_union] at hC
    rcases hC with rfl | hC | hC
    · exact Finset.Subset.rfl
    · exact (ih' C hC).trans (hU ▸ Finset.subset_union_left)
    · exact (ih'' C hC).trans (hU ▸ Finset.subset_union_right)

lemma isTree_nonempty {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    ∀ C ∈ T, C.Nonempty := by
  induction hT with
  | leaf a =>
    intro C hC
    simp only [Finset.mem_singleton] at hC
    subst hC
    exact Finset.singleton_nonempty a
  | node A A' A'' T' T'' hA _ hU _ hT' _ ih' ih'' =>
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_union] at hC
    rcases hC with rfl | hC | hC
    · exact Finset.card_pos.mp (by omega)
    · exact ih' C hC
    · exact ih'' C hC

lemma isTree_card_pow_two {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    ∃ d : ℕ, A.card = 2 ^ d := by
  induction hT with
  | leaf a => exact ⟨0, by simp⟩
  | node A A' A'' T' T'' _ hDisj hU hEq _ _ ih' _ =>
    rcases ih' with ⟨d, hd⟩
    refine ⟨d + 1, ?_⟩
    have hcard := Finset.card_union_of_disjoint hDisj
    rw [hU] at hcard
    omega

lemma isTree_node_card_pow_two {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    ∀ C ∈ T, ∃ r : ℕ, C.card = 2 ^ r := by
  induction hT with
  | leaf a =>
    intro C hC
    simp only [Finset.mem_singleton] at hC
    subst hC
    exact ⟨0, by simp⟩
  | node A A' A'' T' T'' hA hDisj hU hEq hT' hT'' ih' ih'' =>
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_union] at hC
    rcases hC with rfl | hC | hC
    · exact isTree_card_pow_two (IsTree.node _ A' A'' T' T'' hA hDisj hU hEq hT' hT'')
    · exact ih' C hC
    · exact ih'' C hC

lemma isTree_children_eq {A A' A'' : Finset α} {T' T'' : Finset (Finset α)}
    (hA : 2 ≤ A.card) (hDisj : Disjoint A' A'') (hU : A' ∪ A'' = A) (hEq : A'.card = A''.card)
    (hT' : IsTree A' T') (hT'' : IsTree A'' T'') :
    (insert A (T' ∪ T'')).filter (fun C => C.card = A.card / 2) = {A', A''} := by
  have hcard : A.card = A'.card + A''.card := by
    rw [← hU, Finset.card_union_of_disjoint hDisj]
  have hhalf : A.card / 2 = A'.card := by omega
  ext C
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | hC | hC, hCcard⟩
    · omega
    · left
      exact Finset.eq_of_subset_of_card_le (isTree_subset hT' C hC) (by omega)
    · right
      exact Finset.eq_of_subset_of_card_le (isTree_subset hT'' C hC) (by omega)
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl (isTree_root_mem hT')), hhalf.symm⟩
    · exact ⟨Or.inr (Or.inr (isTree_root_mem hT'')), by omega⟩

lemma isTree_subtree_filter {A A' A'' : Finset α} {T' T'' : Finset (Finset α)}
    (hA : 2 ≤ A.card) (hDisj : Disjoint A' A'') (hU : A' ∪ A'' = A) (hEq : A'.card = A''.card)
    (hT' : IsTree A' T') (hT'' : IsTree A'' T'') :
    (insert A (T' ∪ T'')).filter (fun C => C ⊆ A') = T' ∧
    (insert A (T' ∪ T'')).filter (fun C => C ⊆ A'') = T'' := by
  have hcard : A.card = A'.card + A''.card := by
    rw [← hU, Finset.card_union_of_disjoint hDisj]
  have hA'_pos : 0 < A'.card := by omega
  have hA''_pos : 0 < A''.card := by omega
  constructor
  · ext C
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hC | hC, hSub⟩
      · have := Finset.card_le_card hSub; omega
      · exact hC
      · exfalso
        have hCne := isTree_nonempty hT'' C hC
        have hCsub := (isTree_subset hT'' C hC)
        obtain ⟨x, hx⟩ := hCne
        exact Finset.disjoint_left.mp hDisj (hSub hx) (hCsub hx)
    · intro hC
      exact ⟨Or.inr (Or.inl hC), isTree_subset hT' C hC⟩
  · ext C
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hC | hC, hSub⟩
      · have := Finset.card_le_card hSub; omega
      · exfalso
        have hCne := isTree_nonempty hT' C hC
        have hCsub := (isTree_subset hT' C hC)
        obtain ⟨x, hx⟩ := hCne
        exact Finset.disjoint_left.mp hDisj (hCsub hx) (hSub hx)
      · exact hC
    · intro hC
      exact ⟨Or.inr (Or.inr hC), isTree_subset hT'' C hC⟩

/-- **Chain property**: for every `i ∈ A` and `r` with `2 ^ r ≤ A.card`,
there is a unique node `C ∈ T` of size `2 ^ r` containing `i`. -/
theorem isTree_chain_property {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T)
    {i : α} (hi : i ∈ A) {r : ℕ} (hr : 2 ^ r ≤ A.card) :
    ∃! C, C ∈ T ∧ i ∈ C ∧ C.card = 2 ^ r := by
  induction hT with
  | leaf a =>
    simp only [Finset.mem_singleton] at hi
    subst hi
    have hr0 : r = 0 := by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · rfl
      · have : 2 ≤ 2 ^ r := Nat.le_self_pow hrpos.ne' 2
        simp at hr
        omega
    subst hr0
    refine ⟨{i}, ⟨by simp, by simp, by simp⟩, ?_⟩
    rintro C ⟨hC, -⟩
    simp only [Finset.mem_singleton] at hC
    exact hC
  | node A A' A'' T' T'' hA hDisj hU hEq hT' hT'' ih' ih'' =>
    have hcard : A.card = A'.card + A''.card := by
      rw [← hU, Finset.card_union_of_disjoint hDisj]
    rcases eq_or_lt_of_le hr with hEqCard | hLtCard
    · refine ⟨A, ⟨Finset.mem_insert_self _ _, hi, hEqCard.symm⟩, ?_⟩
      rintro C ⟨hC, _, hCcard⟩
      simp only [Finset.mem_insert, Finset.mem_union] at hC
      rcases hC with rfl | hC | hC
      · rfl
      · have := Finset.card_le_card (isTree_subset hT' C hC); omega
      · have := Finset.card_le_card (isTree_subset hT'' C hC); omega
    · have hr' : 2 ^ r ≤ A'.card := by
        obtain ⟨d, hd⟩ := isTree_card_pow_two hT'
        rw [hd] at hcard hEq ⊢
        have hA2 : A.card = 2 ^ (d + 1) := by rw [pow_succ']; omega
        rw [hA2] at hLtCard
        have : r < d + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hLtCard
        exact Nat.pow_le_pow_right (by omega) (by omega)
      rw [← hU, Finset.mem_union] at hi
      rcases hi with hi' | hi''
      · obtain ⟨C, ⟨hCT', hiC, hCcard⟩, huniq⟩ := ih' hi' hr'
        refine ⟨C,
          ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hCT'), hiC, hCcard⟩, ?_⟩
        rintro D ⟨hDT, hiD, hDcard⟩
        simp only [Finset.mem_insert, Finset.mem_union] at hDT
        rcases hDT with rfl | hD' | hD''
        · omega
        · exact huniq D ⟨hD', hiD, hDcard⟩
        · exfalso
          exact Finset.disjoint_left.mp hDisj hi' (isTree_subset hT'' D hD'' hiD)
      · have hr'' : 2 ^ r ≤ A''.card := hEq ▸ hr'
        obtain ⟨C, ⟨hCT'', hiC, hCcard⟩, huniq⟩ := ih'' hi'' hr''
        refine ⟨C,
          ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hCT''), hiC, hCcard⟩, ?_⟩
        rintro D ⟨hDT, hiD, hDcard⟩
        simp only [Finset.mem_insert, Finset.mem_union] at hDT
        rcases hDT with rfl | hD' | hD''
        · omega
        · exfalso
          exact Finset.disjoint_left.mp hDisj (isTree_subset hT' D hD' hiD) hi''
        · exact huniq D ⟨hD'', hiD, hDcard⟩

/-- Every node `C ∈ T` of size at least 2 is itself the root of a subtree `{D ∈ T | D ⊆ C}`
and has a unique pair of children `{C', C''} ⊆ T` of size `C.card / 2`. -/
lemma isTree_subtree {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    ∀ C ∈ T, IsTree C (T.filter (fun D => D ⊆ C)) := by
  induction hT with
  | leaf a =>
    intro C hC
    simp only [Finset.mem_singleton] at hC
    subst hC
    have hf : ({{a}} : Finset (Finset α)).filter (fun D => D ⊆ {a}) = {{a}} := by
      ext D; simp; tauto
    rw [hf]
    exact IsTree.leaf a
  | node A A' A'' T' T'' hA hDisj hU hEq hT' hT'' ih' ih'' =>
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_union] at hC
    rcases hC with rfl | hC | hC
    · have hf : (insert C (T' ∪ T'')).filter (fun D => D ⊆ C) = insert C (T' ∪ T'') := by
        refine Finset.filter_true_of_mem ?_
        exact isTree_subset (IsTree.node C A' A'' T' T'' hA hDisj hU hEq hT' hT'')
      rw [hf]
      exact IsTree.node C A' A'' T' T'' hA hDisj hU hEq hT' hT''
    · have hsub : C ⊆ A' := isTree_subset hT' C hC
      have h1 := (isTree_subtree_filter hA hDisj hU hEq hT' hT'').1
      have hf : (insert A (T' ∪ T'')).filter (fun D => D ⊆ C) =
          T'.filter (fun D => D ⊆ C) := by
        ext D
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hD, hDC⟩
          have hDA' : D ⊆ A' := hDC.trans hsub
          have hDT' : D ∈ T' := by
            rw [← h1]
            exact Finset.mem_filter.mpr ⟨hD, hDA'⟩
          exact ⟨hDT', hDC⟩
        · rintro ⟨hDT', hDC⟩
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hDT'), hDC⟩
      rw [hf]
      exact ih' C hC
    · have hsub : C ⊆ A'' := isTree_subset hT'' C hC
      have h2 := (isTree_subtree_filter hA hDisj hU hEq hT' hT'').2
      have hf : (insert A (T' ∪ T'')).filter (fun D => D ⊆ C) =
          T''.filter (fun D => D ⊆ C) := by
        ext D
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hD, hDC⟩
          have hDA'' : D ⊆ A'' := hDC.trans hsub
          have hDT'' : D ∈ T'' := by
            rw [← h2]
            exact Finset.mem_filter.mpr ⟨hD, hDA''⟩
          exact ⟨hDT'', hDC⟩
        · rintro ⟨hDT'', hDC⟩
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hDT''), hDC⟩
      rw [hf]
      exact ih'' C hC

/-- Unique children property for any node `C ∈ T` with `2 ≤ C.card`. -/
theorem isTree_unique_children {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T)
    {C : Finset α} (hC : C ∈ T) (hC2 : 2 ≤ C.card) :
    ∃ C' C'' : Finset α,
      Disjoint C' C'' ∧ C' ∪ C'' = C ∧ C'.card = C''.card ∧
      T.filter (fun D => D ∈ T ∧ D.card = C.card / 2 ∧ D ⊆ C) = {C', C''} := by
  have hSub := isTree_subtree hT C hC
  generalize hF : T.filter (fun D => D ⊆ C) = F at hSub
  cases hSub with
  | leaf a => simp at hC2
  | node _ C' C'' T' T'' hC2' hDisj hU hEq hT' hT'' =>
    refine ⟨C', C'', hDisj, hU, hEq, ?_⟩
    have hch := isTree_children_eq hC2' hDisj hU hEq hT' hT''
    have hcardC : C.card = C'.card + C''.card := by
      rw [← hU, Finset.card_union_of_disjoint hDisj]
    ext D
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hDT, -, hDcard, hDC⟩
      have hDmem : D ∈ insert C (T' ∪ T'') := by
        rw [← hF]
        exact Finset.mem_filter.mpr ⟨hDT, hDC⟩
      have hDfilt : D ∈ (insert C (T' ∪ T'')).filter (fun E => E.card = C.card / 2) :=
        Finset.mem_filter.mpr ⟨hDmem, hDcard⟩
      rw [hch] at hDfilt
      simpa using hDfilt
    · intro hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl
      · have hmem : D ∈ insert C (T' ∪ T'') :=
          Finset.mem_insert_of_mem (Finset.mem_union_left _ (isTree_root_mem hT'))
        rw [← hF] at hmem
        have ⟨hDT, hDC⟩ := Finset.mem_filter.mp hmem
        exact ⟨hDT, hDT, by omega, hDC⟩
      · have hmem : D ∈ insert C (T' ∪ T'') :=
          Finset.mem_insert_of_mem (Finset.mem_union_right _ (isTree_root_mem hT''))
        rw [← hF] at hmem
        have ⟨hDT, hDC⟩ := Finset.mem_filter.mp hmem
        exact ⟨hDT, hDT, by omega, hDC⟩

/-- The tree induced by an ordering `w` of a set of size `2 ^ d`. -/
def inducedTree : List α → Finset (Finset α)
  | [] => ∅
  | [a] => {{a}}
  | a :: b :: t =>
    let w := a :: b :: t
    let half := w.length / 2
    insert w.toFinset (inducedTree (w.take half) ∪ inducedTree (w.drop half))
termination_by w => w.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

lemma inducedTree_singleton (a : α) : inducedTree [a] = {{a}} := by
  simp [inducedTree]

lemma inducedTree_split {w : List α} (hw : 2 ≤ w.length) :
    inducedTree w =
      insert w.toFinset
        (inducedTree (w.take (w.length / 2)) ∪ inducedTree (w.drop (w.length / 2))) := by
  match w with
  | [] => simp at hw
  | [_] => simp at hw
  | a :: b :: t =>
    simp [inducedTree]

/-- The `Finset` of all orderings (`Nodup` lists with `toFinset = A`) of `A`. -/
noncomputable def orderings (A : Finset α) : Finset (List α) :=
  A.toList.permutations.toFinset

lemma mem_orderings_iff {A : Finset α} {w : List α} :
    w ∈ orderings A ↔ w.Nodup ∧ w.toFinset = A := by
  simp only [orderings, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.mpr A.nodup_toList, ?_⟩
    ext x
    simp [h.mem_iff]
  · rintro ⟨hnodup, hfin⟩
    refine (List.perm_ext_iff_of_nodup hnodup A.nodup_toList).mpr ?_
    intro x
    rw [← List.mem_toFinset, hfin, Finset.mem_toList]

lemma inducedTree_isTree_of_pow_two {w : List α} {d : ℕ}
    (hw_nodup : w.Nodup) (hw_len : w.length = 2 ^ d) :
    IsTree w.toFinset (inducedTree w) := by
  induction d generalizing w with
  | zero =>
    rw [pow_zero] at hw_len
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hw_len
    simp [inducedTree_singleton, IsTree.leaf]
  | succ d ih =>
    have hw2 : 2 ≤ w.length := by
      rw [hw_len, pow_succ]
      exact Nat.le_mul_of_pos_left 2 (Nat.pos_of_ne_zero (by positivity))
    rw [inducedTree_split hw2]
    set half := w.length / 2
    have hhalf : half = 2 ^ d := by
      rw [show half = w.length / 2 from rfl, hw_len, pow_succ, Nat.mul_div_left _ (by omega)]
    set w₁ := w.take half
    set w₂ := w.drop half
    have hw_app : w₁ ++ w₂ = w := List.take_append_drop half w
    have hnodup12 : (w₁ ++ w₂).Nodup := hw_app ▸ hw_nodup
    have hnodup1 : w₁.Nodup := hnodup12.of_append_left
    have hnodup2 : w₂.Nodup := hnodup12.of_append_right
    have hdisj_list : List.Disjoint w₁ w₂ := List.disjoint_of_nodup_append hnodup12
    have hdisj : Disjoint w₁.toFinset w₂.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hdisj_list (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
    have hU : w₁.toFinset ∪ w₂.toFinset = w.toFinset := by
      rw [← List.toFinset_append, hw_app]
    have hlen1 : w₁.length = 2 ^ d := by
      rw [List.length_take, hhalf, hw_len]
      exact min_eq_left (Nat.pow_le_pow_right (by omega) (by omega))
    have hlen2 : w₂.length = 2 ^ d := by
      rw [List.length_drop, hw_len, hhalf, pow_succ]
      omega
    have hcard_eq : w₁.toFinset.card = w₂.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup1, List.toFinset_card_of_nodup hnodup2, hlen1, hlen2]
    have hcardA : 2 ≤ w.toFinset.card := by
      rw [List.toFinset_card_of_nodup hw_nodup]
      exact hw2
    exact IsTree.node w.toFinset w₁.toFinset w₂.toFinset (inducedTree w₁) (inducedTree w₂)
      hcardA hdisj hU hcard_eq (ih hnodup1 hlen1) (ih hnodup2 hlen2)

/-- The `Finset` of orderings of `A` that induce `T`. -/
noncomputable def treeOrderings (A : Finset α) (T : Finset (Finset α)) : Finset (List α) :=
  (orderings A).filter (fun w => inducedTree w = T)

lemma mem_treeOrderings_iff {A : Finset α} {T : Finset (Finset α)} {w : List α} :
    w ∈ treeOrderings A T ↔ w.Nodup ∧ w.toFinset = A ∧ inducedTree w = T := by
  simp [treeOrderings, mem_orderings_iff, and_assoc]

lemma treeOrderings_node_eq {A A' A'' : Finset α} {T' T'' : Finset (Finset α)}
    (hA : 2 ≤ A.card) (hDisj : Disjoint A' A'') (hU : A' ∪ A'' = A) (hEq : A'.card = A''.card)
    (hT' : IsTree A' T') (hT'' : IsTree A'' T'') :
    treeOrderings A (insert A (T' ∪ T'')) =
      (treeOrderings A' T' ×ˢ treeOrderings A'' T'').image (fun p => p.1 ++ p.2) ∪
      (treeOrderings A'' T'' ×ˢ treeOrderings A' T').image (fun p => p.1 ++ p.2) := by
  have hcard : A.card = A'.card + A''.card := by
    rw [← hU, Finset.card_union_of_disjoint hDisj]
  have hhalf : A.card / 2 = A'.card := by omega
  have hch := isTree_children_eq hA hDisj hU hEq hT' hT''
  have hsub := isTree_subtree_filter hA hDisj hU hEq hT' hT''
  ext w
  simp only [mem_treeOrderings_iff, Finset.mem_union, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨hw_nodup, hw_fin, hw_tree⟩
    have hw_len : w.length = A.card := by
      rw [← hw_fin, List.toFinset_card_of_nodup hw_nodup]
    have hw2 : 2 ≤ w.length := hw_len ▸ hA
    set w₁ := w.take (w.length / 2)
    set w₂ := w.drop (w.length / 2)
    have hw_app : w₁ ++ w₂ = w := List.take_append_drop _ w
    have hnodup12 : (w₁ ++ w₂).Nodup := hw_app ▸ hw_nodup
    have hnodup1 : w₁.Nodup := hnodup12.of_append_left
    have hnodup2 : w₂.Nodup := hnodup12.of_append_right
    have hlen1 : w₁.length = A'.card := by
      rw [List.length_take, hw_len, hhalf]
      exact min_eq_left (by omega)
    have hlen2 : w₂.length = A''.card := by
      rw [List.length_drop, hw_len]
      omega
    obtain ⟨d', hd'⟩ := isTree_card_pow_two hT'
    have hT1 : IsTree w₁.toFinset (inducedTree w₁) :=
      inducedTree_isTree_of_pow_two hnodup1 (hlen1.trans hd')
    have hT2 : IsTree w₂.toFinset (inducedTree w₂) :=
      inducedTree_isTree_of_pow_two hnodup2 (hlen2.trans (hEq.symm.trans hd'))
    have htree_eq : insert A (inducedTree w₁ ∪ inducedTree w₂) = insert A (T' ∪ T'') := by
      rw [← hw_fin, ← inducedTree_split hw2, hw_fin, hw_tree]
    have hmem1 : w₁.toFinset ∈ insert A (T' ∪ T'') := by
      rw [← htree_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (isTree_root_mem hT1))
    have hmem2 : w₂.toFinset ∈ insert A (T' ∪ T'') := by
      rw [← htree_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (isTree_root_mem hT2))
    have hcard1 : w₁.toFinset.card = A.card / 2 := by
      rw [List.toFinset_card_of_nodup hnodup1, hlen1, hhalf]
    have hcard2 : w₂.toFinset.card = A.card / 2 := by
      rw [List.toFinset_card_of_nodup hnodup2, hlen2]; omega
    have h1_cases : w₁.toFinset = A' ∨ w₁.toFinset = A'' := by
      have hfilt : w₁.toFinset ∈
          (insert A (T' ∪ T'')).filter (fun C => C.card = A.card / 2) :=
        Finset.mem_filter.mpr ⟨hmem1, hcard1⟩
      rw [hch] at hfilt
      simpa using hfilt
    have hdisj12 : Disjoint w₁.toFinset w₂.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact List.disjoint_of_nodup_append hnodup12 (List.mem_toFinset.mp hx1)
        (List.mem_toFinset.mp hx2)
    have hU12 : w₁.toFinset ∪ w₂.toFinset = A := by
      rw [← List.toFinset_append, hw_app, hw_fin]
    have hA'_ne : A' ≠ A'' := by
      intro heq
      rw [heq] at hDisj
      have hbot : A'' = ∅ := disjoint_self.mp hDisj
      rw [hbot] at hEq
      simp only [Finset.card_empty] at hEq
      omega
    rcases h1_cases with hw1_eq | hw1_eq
    · have hw2_eq : w₂.toFinset = A'' := by
        have h2_cases : w₂.toFinset = A' ∨ w₂.toFinset = A'' := by
          have hfilt : w₂.toFinset ∈
              (insert A (T' ∪ T'')).filter (fun C => C.card = A.card / 2) :=
            Finset.mem_filter.mpr ⟨hmem2, hcard2⟩
          rw [hch] at hfilt
          simpa using hfilt
        rcases h2_cases with h2 | h2
        · exfalso
          rw [hw1_eq, h2] at hdisj12
          have hbot : A' = ∅ := disjoint_self.mp hdisj12
          rw [hbot] at hEq
          simp only [Finset.card_empty] at hEq
          omega
        · exact h2
      have htree1 : inducedTree w₁ = T' := by
        rw [← hsub.1]
        ext C
        simp only [Finset.mem_filter]
        constructor
        · intro hC
          have hCA' : C ⊆ A' := hw1_eq ▸ isTree_subset hT1 C hC
          have hCmem : C ∈ insert A (T' ∪ T'') := by
            rw [← htree_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hC)
          exact ⟨hCmem, hCA'⟩
        · rintro ⟨hCmem, hCA'⟩
          rw [← htree_eq] at hCmem
          simp only [Finset.mem_insert, Finset.mem_union] at hCmem
          rcases hCmem with rfl | hC1 | hC2
          · have := Finset.card_le_card hCA'; omega
          · exact hC1
          · exfalso
            obtain ⟨x, hx⟩ := isTree_nonempty hT2 C hC2
            have hx2 := isTree_subset hT2 C hC2 hx
            rw [hw2_eq] at hx2
            exact Finset.disjoint_left.mp hDisj (hCA' hx) hx2
      have htree2 : inducedTree w₂ = T'' := by
        rw [← hsub.2]
        ext C
        simp only [Finset.mem_filter]
        constructor
        · intro hC
          have hCA'' : C ⊆ A'' := hw2_eq ▸ isTree_subset hT2 C hC
          have hCmem : C ∈ insert A (T' ∪ T'') := by
            rw [← htree_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hC)
          exact ⟨hCmem, hCA''⟩
        · rintro ⟨hCmem, hCA''⟩
          rw [← htree_eq] at hCmem
          simp only [Finset.mem_insert, Finset.mem_union] at hCmem
          rcases hCmem with rfl | hC1 | hC2
          · have := Finset.card_le_card hCA''; omega
          · exfalso
            obtain ⟨x, hx⟩ := isTree_nonempty hT1 C hC1
            have hx1 := isTree_subset hT1 C hC1 hx
            rw [hw1_eq] at hx1
            exact Finset.disjoint_left.mp hDisj hx1 (hCA'' hx)
          · exact hC2
      left
      exact ⟨(w₁, w₂),
        ⟨⟨hnodup1, hw1_eq, htree1⟩, ⟨hnodup2, hw2_eq, htree2⟩⟩, hw_app⟩
    · have hw2_eq : w₂.toFinset = A' := by
        have h2_cases : w₂.toFinset = A' ∨ w₂.toFinset = A'' := by
          have hfilt : w₂.toFinset ∈
              (insert A (T' ∪ T'')).filter (fun C => C.card = A.card / 2) :=
            Finset.mem_filter.mpr ⟨hmem2, hcard2⟩
          rw [hch] at hfilt
          simpa using hfilt
        rcases h2_cases with h2 | h2
        · exact h2
        · exfalso
          rw [hw1_eq, h2] at hdisj12
          have hbot : A'' = ∅ := disjoint_self.mp hdisj12
          rw [hbot] at hEq
          simp only [Finset.card_empty] at hEq
          omega
      have htree1 : inducedTree w₁ = T'' := by
        rw [← hsub.2]
        ext C
        simp only [Finset.mem_filter]
        constructor
        · intro hC
          have hCA'' : C ⊆ A'' := hw1_eq ▸ isTree_subset hT1 C hC
          have hCmem : C ∈ insert A (T' ∪ T'') := by
            rw [← htree_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hC)
          exact ⟨hCmem, hCA''⟩
        · rintro ⟨hCmem, hCA''⟩
          rw [← htree_eq] at hCmem
          simp only [Finset.mem_insert, Finset.mem_union] at hCmem
          rcases hCmem with rfl | hC1 | hC2
          · have := Finset.card_le_card hCA''; omega
          · exact hC1
          · exfalso
            obtain ⟨x, hx⟩ := isTree_nonempty hT2 C hC2
            have hx2 := isTree_subset hT2 C hC2 hx
            rw [hw2_eq] at hx2
            exact Finset.disjoint_left.mp hDisj hx2 (hCA'' hx)
      have htree2 : inducedTree w₂ = T' := by
        rw [← hsub.1]
        ext C
        simp only [Finset.mem_filter]
        constructor
        · intro hC
          have hCA' : C ⊆ A' := hw2_eq ▸ isTree_subset hT2 C hC
          have hCmem : C ∈ insert A (T' ∪ T'') := by
            rw [← htree_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hC)
          exact ⟨hCmem, hCA'⟩
        · rintro ⟨hCmem, hCA'⟩
          rw [← htree_eq] at hCmem
          simp only [Finset.mem_insert, Finset.mem_union] at hCmem
          rcases hCmem with rfl | hC1 | hC2
          · have := Finset.card_le_card hCA'; omega
          · exfalso
            obtain ⟨x, hx⟩ := isTree_nonempty hT1 C hC1
            have hx1 := isTree_subset hT1 C hC1 hx
            rw [hw1_eq] at hx1
            exact Finset.disjoint_left.mp hDisj (hCA' hx) hx1
          · exact hC2
      right
      exact ⟨(w₁, w₂),
        ⟨⟨hnodup1, hw1_eq, htree1⟩, ⟨hnodup2, hw2_eq, htree2⟩⟩, hw_app⟩
  · rintro (⟨⟨w₁, w₂⟩, ⟨⟨hn1, hf1, ht1⟩, ⟨hn2, hf2, ht2⟩⟩, rfl⟩ |
            ⟨⟨w₁, w₂⟩, ⟨⟨hn1, hf1, ht1⟩, ⟨hn2, hf2, ht2⟩⟩, rfl⟩)
    · have hlen1 : w₁.length = A'.card := by rw [← hf1, List.toFinset_card_of_nodup hn1]
      have hlen2 : w₂.length = A''.card := by rw [← hf2, List.toFinset_card_of_nodup hn2]
      have hw_nodup : (w₁ ++ w₂).Nodup := by
        refine List.nodup_append.mpr ⟨hn1, hn2, ?_⟩
        intro x hx1 y hx2 heq
        subst heq
        rw [← List.mem_toFinset, hf1] at hx1
        rw [← List.mem_toFinset, hf2] at hx2
        exact Finset.disjoint_left.mp hDisj hx1 hx2
      have hw_fin : (w₁ ++ w₂).toFinset = A := by
        rw [List.toFinset_append, hf1, hf2, hU]
      have hw_len : (w₁ ++ w₂).length = A.card := by
        rw [List.length_append, hlen1, hlen2, hcard]
      have hw2 : 2 ≤ (w₁ ++ w₂).length := hw_len ▸ hA
      have hhalf_eq : (w₁ ++ w₂).length / 2 = w₁.length := by rw [hw_len, hlen1, hhalf]
      refine ⟨hw_nodup, hw_fin, ?_⟩
      rw [inducedTree_split hw2, hw_fin, hhalf_eq, List.take_left, List.drop_left, ht1, ht2]
    · have hlen1 : w₁.length = A''.card := by rw [← hf1, List.toFinset_card_of_nodup hn1]
      have hlen2 : w₂.length = A'.card := by rw [← hf2, List.toFinset_card_of_nodup hn2]
      have hw_nodup : (w₁ ++ w₂).Nodup := by
        refine List.nodup_append.mpr ⟨hn1, hn2, ?_⟩
        intro x hx1 y hx2 heq
        subst heq
        rw [← List.mem_toFinset, hf1] at hx1
        rw [← List.mem_toFinset, hf2] at hx2
        exact Finset.disjoint_left.mp hDisj hx2 hx1
      have hw_fin : (w₁ ++ w₂).toFinset = A := by
        rw [List.toFinset_append, hf1, hf2, Finset.union_comm, hU]
      have hw_len : (w₁ ++ w₂).length = A.card := by
        rw [List.length_append, hlen1, hlen2]; omega
      have hw2 : 2 ≤ (w₁ ++ w₂).length := hw_len ▸ hA
      have hhalf_eq : (w₁ ++ w₂).length / 2 = w₁.length := by rw [hw_len, hlen1]; omega
      refine ⟨hw_nodup, hw_fin, ?_⟩
      rw [inducedTree_split hw2, hw_fin, hhalf_eq, List.take_left, List.drop_left,
        ht1, ht2, Finset.union_comm]

lemma treeOrderings_node_disjoint {A A' A'' : Finset α} {T' T'' : Finset (Finset α)}
    (hA : 2 ≤ A.card) (hDisj : Disjoint A' A'') (hU : A' ∪ A'' = A) (hEq : A'.card = A''.card) :
    Disjoint
      ((treeOrderings A' T' ×ˢ treeOrderings A'' T'').image (fun p => p.1 ++ p.2))
      ((treeOrderings A'' T'' ×ˢ treeOrderings A' T').image (fun p => p.1 ++ p.2)) := by
  have hcard : A.card = A'.card + A''.card := by
    rw [← hU, Finset.card_union_of_disjoint hDisj]
  rw [Finset.disjoint_left]
  rintro w hw1 hw2
  simp only [Finset.mem_image, Finset.mem_product, mem_treeOrderings_iff] at hw1 hw2
  obtain ⟨⟨u₁, u₂⟩, ⟨⟨hn1, hf1, _⟩, ⟨hn2, hf2, _⟩⟩, rfl⟩ := hw1
  obtain ⟨⟨v₁, v₂⟩, ⟨⟨hm1, hg1, _⟩, ⟨hm2, hg2, _⟩⟩, happ⟩ := hw2
  dsimp only at happ
  have hlen_u1 : u₁.length = A'.card := by rw [← hf1, List.toFinset_card_of_nodup hn1]
  have hlen_v1 : v₁.length = A''.card := by rw [← hg1, List.toFinset_card_of_nodup hm1]
  have hlen_eq : u₁.length = v₁.length := by rw [hlen_u1, hlen_v1, hEq]
  have hu1v1 : u₁ = v₁ := by
    have htake := congrArg (List.take u₁.length) happ
    rw [List.take_left] at htake
    conv_lhs at htake => rw [hlen_eq, List.take_left]
    exact htake.symm
  rw [hu1v1, hg1] at hf1
  rw [hf1] at hDisj
  have hbot : A' = ∅ := disjoint_self.mp hDisj
  rw [hbot] at hEq
  simp only [Finset.card_empty] at hEq
  omega

lemma treeOrderings_append_injOn {A B : Finset α} {TA TB : Finset (Finset α)} :
    Set.InjOn (fun p : List α × List α => p.1 ++ p.2)
      (treeOrderings A TA ×ˢ treeOrderings B TB : Finset (List α × List α)) := by
  rintro ⟨u₁, u₂⟩ hu ⟨v₁, v₂⟩ hv happ
  dsimp only at happ
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_treeOrderings_iff] at hu hv
  have hlen1 : u₁.length = A.card := by rw [← hu.1.2.1, List.toFinset_card_of_nodup hu.1.1]
  have hlen2 : v₁.length = A.card := by rw [← hv.1.2.1, List.toFinset_card_of_nodup hv.1.1]
  have hu1v1 : u₁ = v₁ := by
    have htake := congrArg (List.take u₁.length) happ
    rw [List.take_left] at htake
    conv_rhs at htake => rw [hlen1, ← hlen2, List.take_left]
    exact htake
  subst hu1v1
  have hu2v2 : u₂ = v₂ := (List.append_right_inj u₁).mp happ
  subst hu2v2
  rfl

/-- **Lemma (`lem:count`)**: Every tree on `A` is induced by exactly `2 ^ (A.card - 1)`
orderings of `A`. -/
theorem treeOrderings_card {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    (treeOrderings A T).card = 2 ^ (A.card - 1) := by
  induction hT with
  | leaf a =>
    have hEq : treeOrderings {a} {{a}} = {[a]} := by
      ext w
      simp only [mem_treeOrderings_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hw_nodup, hw_fin, _⟩
        have hlen : w.length = 1 := by
          rw [← List.toFinset_card_of_nodup hw_nodup, hw_fin, Finset.card_singleton]
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
        simpa using hw_fin
      · rintro rfl
        exact ⟨by simp, by simp, inducedTree_singleton a⟩
    rw [hEq, Finset.card_singleton, Finset.card_singleton, Nat.sub_self, pow_zero]
  | node A A' A'' T' T'' hA hDisj hU hEq hT' hT'' ih' ih'' =>
    have hcard : A.card = A'.card + A''.card := by
      rw [← hU, Finset.card_union_of_disjoint hDisj]
    have hA'_pos : 1 ≤ A'.card := by omega
    have hA''_pos : 1 ≤ A''.card := by omega
    rw [treeOrderings_node_eq hA hDisj hU hEq hT' hT'',
      Finset.card_union_of_disjoint (treeOrderings_node_disjoint hA hDisj hU hEq),
      Finset.card_image_of_injOn treeOrderings_append_injOn,
      Finset.card_image_of_injOn treeOrderings_append_injOn,
      Finset.card_product, Finset.card_product, ih', ih'']
    calc
      2 ^ (A'.card - 1) * 2 ^ (A''.card - 1) + 2 ^ (A''.card - 1) * 2 ^ (A'.card - 1)
        = 2 * (2 ^ (A'.card - 1) * 2 ^ (A''.card - 1)) := by ring
      _ = 2 * 2 ^ ((A'.card - 1) + (A''.card - 1)) := by rw [← pow_add]
      _ = 2 ^ ((A'.card - 1) + (A''.card - 1) + 1) := by rw [pow_succ']
      _ = 2 ^ (A.card - 1) := by congr 1; omega

end Trees

section TreeSum

variable {α G K : Type*} [DecidableEq α] [Ring G] [AddCommGroup K]

/-- Abstract signed-translation system capturing the algebraic properties of
`B_i = J_0^{-1} J_i` and their classes `b_i ∈ V × V^*` from Lemma `lem:calculus`. -/
structure SignedTransSystem (α G K : Type*) [Ring G] [AddCommGroup K] where
  b : α → K
  form : K → K → ZMod 2
  form_symm : ∀ x y, form x y = form y x
  B : α → G
  isSignedTrans : K → G → Prop
  isSignedTrans_B : ∀ i, isSignedTrans (b i) (B i)
  isSignedTrans_one : isSignedTrans 0 1
  isSignedTrans_mul : ∀ {κ₁ κ₂ X Y},
    isSignedTrans κ₁ X → isSignedTrans κ₂ Y → isSignedTrans (κ₁ + κ₂) (X * Y)
  comm_law : ∀ {κ₁ κ₂ X Y},
    isSignedTrans κ₁ X → isSignedTrans κ₂ Y →
    Y * X = if form κ₁ κ₂ = 0 then X * Y else -(X * Y)

/-- The class `b_A = ∑ i ∈ A, b_i` of a label set `A`. -/
def classSum (sys : SignedTransSystem α G K) (A : Finset α) : K :=
  ∑ i ∈ A, sys.b i

/-- The product `B_w = B_{i_1} ⋯ B_{i_k}` for a list `w` of labels. -/
def wordProd (sys : SignedTransSystem α G K) (w : List α) : G :=
  (w.map sys.B).prod

omit [DecidableEq α] in
lemma wordProd_nil (sys : SignedTransSystem α G K) : wordProd sys [] = 1 := by
  simp [wordProd]

omit [DecidableEq α] in
lemma wordProd_singleton (sys : SignedTransSystem α G K) (a : α) :
    wordProd sys [a] = sys.B a := by
  simp [wordProd]

omit [DecidableEq α] in
lemma wordProd_append (sys : SignedTransSystem α G K) (w₁ w₂ : List α) :
    wordProd sys (w₁ ++ w₂) = wordProd sys w₁ * wordProd sys w₂ := by
  simp [wordProd]

lemma isSignedTrans_wordProd (sys : SignedTransSystem α G K) {w : List α}
    (hw : w.Nodup) : sys.isSignedTrans (classSum sys w.toFinset) (wordProd sys w) := by
  induction w with
  | nil =>
    simp [classSum, wordProd_nil, sys.isSignedTrans_one]
  | cons a t ih =>
    rw [List.nodup_cons] at hw
    have ha : a ∉ t.toFinset := by simpa using hw.1
    have hsum : classSum sys (a :: t).toFinset = sys.b a + classSum sys t.toFinset := by
      simp [classSum, Finset.sum_insert ha]
    rw [hsum, wordProd, List.map_cons, List.prod_cons]
    exact sys.isSignedTrans_mul (sys.isSignedTrans_B a) (ih hw.2)

/-- A tree `T` on `A` is **good** if every node `C ∈ T` of size `≥ 2` with children
`C', C'' ∈ T` satisfies `form (b_{C'}) (b_{C''}) = 0`. -/
def IsGoodTree (sys : SignedTransSystem α G K) (T : Finset (Finset α)) : Prop :=
  ∀ C ∈ T, 2 ≤ C.card →
    ∀ C' ∈ T, ∀ C'' ∈ T, Disjoint C' C'' → C' ∪ C'' = C → C'.card = C''.card →
      sys.form (classSum sys C') (classSum sys C'') = 0

noncomputable scoped instance (sys : SignedTransSystem α G K) :
    DecidablePred (IsGoodTree sys) :=
  Classical.decPred _

lemma isGoodTree_leaf (sys : SignedTransSystem α G K) (a : α) :
    IsGoodTree sys ({{a}} : Finset (Finset α)) := by
  intro C hC hC2
  simp only [Finset.mem_singleton] at hC
  subst hC
  simp at hC2

lemma isGoodTree_node_iff (sys : SignedTransSystem α G K)
    {A A' A'' : Finset α} {T' T'' : Finset (Finset α)}
    (hA : 2 ≤ A.card) (hDisj : Disjoint A' A'') (hU : A' ∪ A'' = A) (hEq : A'.card = A''.card)
    (hT' : IsTree A' T') (hT'' : IsTree A'' T'') :
    IsGoodTree sys (insert A (T' ∪ T'')) ↔
      sys.form (classSum sys A') (classSum sys A'') = 0 ∧
      IsGoodTree sys T' ∧ IsGoodTree sys T'' := by
  have hch := isTree_children_eq hA hDisj hU hEq hT' hT''
  have hsub := isTree_subtree_filter hA hDisj hU hEq hT' hT''
  have hcard : A.card = A'.card + A''.card := by
    rw [← hU, Finset.card_union_of_disjoint hDisj]
  constructor
  · intro hG
    refine ⟨?_, ?_, ?_⟩
    · exact hG A (Finset.mem_insert_self _ _) hA
        A' (Finset.mem_insert_of_mem (Finset.mem_union_left _ (isTree_root_mem hT')))
        A'' (Finset.mem_insert_of_mem (Finset.mem_union_right _ (isTree_root_mem hT'')))
        hDisj hU hEq
    · intro C hC hC2 C' hC' C'' hC'' hD hUC hEC
      exact hG C (Finset.mem_insert_of_mem (Finset.mem_union_left _ hC)) hC2
        C' (Finset.mem_insert_of_mem (Finset.mem_union_left _ hC'))
        C'' (Finset.mem_insert_of_mem (Finset.mem_union_left _ hC''))
        hD hUC hEC
    · intro C hC hC2 C' hC' C'' hC'' hD hUC hEC
      exact hG C (Finset.mem_insert_of_mem (Finset.mem_union_right _ hC)) hC2
        C' (Finset.mem_insert_of_mem (Finset.mem_union_right _ hC'))
        C'' (Finset.mem_insert_of_mem (Finset.mem_union_right _ hC''))
        hD hUC hEC
  · rintro ⟨hform, hG', hG''⟩ C hC hC2 C' hC' C'' hC'' hD hUC hEC
    have hCcard : C.card = C'.card + C''.card := by
      rw [← hUC, Finset.card_union_of_disjoint hD]
    simp only [Finset.mem_insert, Finset.mem_union] at hC
    rcases hC with rfl | hC | hC
    · have hC'_mem : C' ∈ (insert C (T' ∪ T'')).filter (fun D => D.card = C.card / 2) :=
        Finset.mem_filter.mpr ⟨hC', by omega⟩
      have hC''_mem : C'' ∈ (insert C (T' ∪ T'')).filter (fun D => D.card = C.card / 2) :=
        Finset.mem_filter.mpr ⟨hC'', by omega⟩
      rw [hch] at hC'_mem hC''_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC'_mem hC''_mem
      rcases hC'_mem with rfl | rfl <;> rcases hC''_mem with rfl | rfl
      · have hbot := disjoint_self.mp hD
        have hne := isTree_nonempty hT' _ (isTree_root_mem hT')
        rw [hbot] at hne; exact absurd hne (by simp)
      · exact hform
      · rw [sys.form_symm]; exact hform
      · have hbot := disjoint_self.mp hD
        have hne := isTree_nonempty hT'' _ (isTree_root_mem hT'')
        rw [hbot] at hne; exact absurd hne (by simp)
    · have hCsub : C ⊆ A' := isTree_subset hT' C hC
      have hC'T' : C' ∈ T' := by
        rw [← hsub.1]
        exact Finset.mem_filter.mpr ⟨hC', (hUC ▸ Finset.subset_union_left).trans hCsub⟩
      have hC''T' : C'' ∈ T' := by
        rw [← hsub.1]
        exact Finset.mem_filter.mpr ⟨hC'', (hUC ▸ Finset.subset_union_right).trans hCsub⟩
      exact hG' C hC hC2 C' hC'T' C'' hC''T' hD hUC hEC
    · have hCsub : C ⊆ A'' := isTree_subset hT'' C hC
      have hC'T'' : C' ∈ T'' := by
        rw [← hsub.2]
        exact Finset.mem_filter.mpr ⟨hC', (hUC ▸ Finset.subset_union_left).trans hCsub⟩
      have hC''T'' : C'' ∈ T'' := by
        rw [← hsub.2]
        exact Finset.mem_filter.mpr ⟨hC'', (hUC ▸ Finset.subset_union_right).trans hCsub⟩
      exact hG'' C hC hC2 C' hC'T'' C'' hC''T'' hD hUC hEC

/-- The canonical product `B_T` for a tree `T` on `A` (well-defined and equal to `B_w`
for every `w` inducing `T` whenever `T` is good). -/
noncomputable def treeProd (sys : SignedTransSystem α G K)
    (A : Finset α) (T : Finset (Finset α)) : G :=
  if h : (treeOrderings A T).Nonempty then wordProd sys h.choose else 0

lemma treeSum_node_eq (sys : SignedTransSystem α G K)
    {A A' A'' : Finset α} {T' T'' : Finset (Finset α)}
    (hA : 2 ≤ A.card) (hDisj : Disjoint A' A'') (hU : A' ∪ A'' = A) (hEq : A'.card = A''.card)
    (hT' : IsTree A' T') (hT'' : IsTree A'' T'') :
    ∑ w ∈ treeOrderings A (insert A (T' ∪ T'')), wordProd sys w =
      (∑ w₁ ∈ treeOrderings A' T', wordProd sys w₁) *
        (∑ w₂ ∈ treeOrderings A'' T'', wordProd sys w₂) +
      (∑ w₂ ∈ treeOrderings A'' T'', wordProd sys w₂) *
        (∑ w₁ ∈ treeOrderings A' T', wordProd sys w₁) := by
  rw [treeOrderings_node_eq hA hDisj hU hEq hT' hT'',
    Finset.sum_union (treeOrderings_node_disjoint hA hDisj hU hEq),
    Finset.sum_image (fun x hx y hy h => treeOrderings_append_injOn hx hy h),
    Finset.sum_image (fun x hx y hy h => treeOrderings_append_injOn hx hy h),
    Finset.sum_product, Finset.sum_product]
  simp_rw [wordProd_append, ← Finset.mul_sum, ← Finset.sum_mul]

/-- **Lemma (`lem:treesum`)**: If `T` is a good tree on `A`, then `B_w = treeProd sys A T`
for all `w` inducing `T`, `treeProd sys A T` is a signed translation of class `b_A`,
and `∑ w ∈ treeOrderings A T, B_w = 2 ^ (A.card - 1) • treeProd sys A T`.
If `T` is not good, then `∑ w ∈ treeOrderings A T, B_w = 0`. -/
theorem treeSum_of_isGood (sys : SignedTransSystem α G K)
    {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) (hG : IsGoodTree sys T) :
    sys.isSignedTrans (classSum sys A) (treeProd sys A T) ∧
    (∀ w ∈ treeOrderings A T, wordProd sys w = treeProd sys A T) ∧
    ∑ w ∈ treeOrderings A T, wordProd sys w =
      (2 ^ (A.card - 1) : ℕ) • treeProd sys A T := by
  have h_const : ∀ w ∈ treeOrderings A T,
      sys.isSignedTrans (classSum sys A) (wordProd sys w) ∧
      ∀ w' ∈ treeOrderings A T, wordProd sys w = wordProd sys w' := by
    induction hT with
    | leaf a =>
      intro w hw
      rw [mem_treeOrderings_iff] at hw
      have hwa : w = [a] := by
        have hlen : w.length = 1 := by
          rw [← List.toFinset_card_of_nodup hw.1, hw.2.1, Finset.card_singleton]
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
        simpa using hw.2.1
      subst hwa
      refine ⟨?_, ?_⟩
      · simpa [classSum, wordProd_singleton] using sys.isSignedTrans_B a
      · intro w' hw'
        rw [mem_treeOrderings_iff] at hw'
        have hw'a : w' = [a] := by
          have hlen : w'.length = 1 := by
            rw [← List.toFinset_card_of_nodup hw'.1, hw'.2.1, Finset.card_singleton]
          obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
          simpa using hw'.2.1
        rw [hw'a]
    | node A A' A'' T' T'' hA hDisj hU hEq hT' hT'' ih' ih'' =>
      rw [isGoodTree_node_iff sys hA hDisj hU hEq hT' hT''] at hG
      rcases hG with ⟨hform, hG', hG''⟩
      have hne' : (treeOrderings A' T').Nonempty := by
        rw [← Finset.card_pos, treeOrderings_card hT']
        positivity
      have hne'' : (treeOrderings A'' T'').Nonempty := by
        rw [← Finset.card_pos, treeOrderings_card hT'']
        positivity
      obtain ⟨w₀', hw₀'⟩ := hne'
      obtain ⟨w₀'', hw₀''⟩ := hne''
      have ih0' := ih' hG' w₀' hw₀'
      have ih0'' := ih'' hG'' w₀'' hw₀''
      have hcomm : wordProd sys w₀'' * wordProd sys w₀' =
          wordProd sys w₀' * wordProd sys w₀'' := by
        rw [sys.comm_law ih0'.1 ih0''.1, if_pos hform]
      intro w hw
      have hsumA : classSum sys A = classSum sys A' + classSum sys A'' := by
        simp only [classSum, ← hU, Finset.sum_union hDisj]
      have hw_cases := (treeOrderings_node_eq hA hDisj hU hEq hT' hT'') ▸ hw
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product] at hw_cases
      have hw_eq0 : wordProd sys w = wordProd sys w₀' * wordProd sys w₀'' := by
        rcases hw_cases with
            ⟨⟨u₁, u₂⟩, ⟨hu1, hu2⟩, rfl⟩
            | ⟨⟨u₁, u₂⟩, ⟨hu1, hu2⟩, rfl⟩
        · rw [wordProd_append, ← ih0'.2 u₁ hu1, ← ih0''.2 u₂ hu2]
        · rw [wordProd_append, ← ih0''.2 u₁ hu1, ← ih0'.2 u₂ hu2, hcomm]
      refine ⟨?_, ?_⟩
      · rw [hw_eq0, hsumA]
        exact sys.isSignedTrans_mul ih0'.1 ih0''.1
      · intro w' hw'
        have hw'_cases := (treeOrderings_node_eq hA hDisj hU hEq hT' hT'') ▸ hw'
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product] at hw'_cases
        have hw'_eq0 : wordProd sys w' = wordProd sys w₀' * wordProd sys w₀'' := by
          rcases hw'_cases with
              ⟨⟨v₁, v₂⟩, ⟨hv1, hv2⟩, rfl⟩
              | ⟨⟨v₁, v₂⟩, ⟨hv1, hv2⟩, rfl⟩
          · rw [wordProd_append, ← ih0'.2 v₁ hv1, ← ih0''.2 v₂ hv2]
          · rw [wordProd_append, ← ih0''.2 v₁ hv1, ← ih0'.2 v₂ hv2, hcomm]
        rw [hw_eq0, hw'_eq0]
  have hne : (treeOrderings A T).Nonempty := by
    rw [← Finset.card_pos, treeOrderings_card hT]
    positivity
  have hchoose : treeProd sys A T = wordProd sys hne.choose := by
    rw [treeProd, dif_pos hne]
  have h0 := h_const hne.choose hne.choose_spec
  refine ⟨hchoose ▸ h0.1, ?_, ?_⟩
  · intro w hw
    rw [hchoose]
    exact (h0.2 w hw).symm
  · have hsum : ∑ w ∈ treeOrderings A T, wordProd sys w =
        ∑ _w ∈ treeOrderings A T, treeProd sys A T := by
      refine Finset.sum_congr rfl ?_
      intro w hw
      rw [hchoose]
      exact (h0.2 w hw).symm
    rw [hsum, Finset.sum_const, treeOrderings_card hT]

theorem treeSum_of_not_isGood (sys : SignedTransSystem α G K)
    {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) (hNG : ¬ IsGoodTree sys T) :
    ∑ w ∈ treeOrderings A T, wordProd sys w = 0 := by
  induction hT with
  | leaf a =>
    exact absurd (isGoodTree_leaf sys a) hNG
  | node A A' A'' T' T'' hA hDisj hU hEq hT' hT'' ih' ih'' =>
    rw [treeSum_node_eq sys hA hDisj hU hEq hT' hT'']
    rw [isGoodTree_node_iff sys hA hDisj hU hEq hT' hT''] at hNG
    by_cases hG' : IsGoodTree sys T'
    · by_cases hG'' : IsGoodTree sys T''
      · have hform : sys.form (classSum sys A') (classSum sys A'') ≠ 0 := by
          intro h0
          exact hNG ⟨h0, hG', hG''⟩
        obtain ⟨hST', -, hsum'⟩ := treeSum_of_isGood sys hT' hG'
        obtain ⟨hST'', -, hsum''⟩ := treeSum_of_isGood sys hT'' hG''
        rw [hsum', hsum'']
        have hcomm : treeProd sys A'' T'' * treeProd sys A' T' =
            -(treeProd sys A' T' * treeProd sys A'' T'') := by
          rw [sys.comm_law hST' hST'', if_neg hform]
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
          mul_comm (2 ^ (A''.card - 1)) (2 ^ (A'.card - 1)), ← smul_add, hcomm,
          add_neg_cancel, smul_zero]
      · rw [ih'' hG'', mul_zero, zero_mul, add_zero]
    · rw [ih' hG', zero_mul, mul_zero, add_zero]

end TreeSum

section Forests

variable {α G K : Type*} [DecidableEq α] [Ring G] [AddCommGroup K]

/-- The binary digit sum `s_2(n)` (number of `1`s in the binary expansion of `n`). -/
def binaryDigitSum : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let m := n + 1
    (if m % 2 = 1 then 1 else 0) + binaryDigitSum (m / 2)

lemma binaryDigitSum_zero : binaryDigitSum 0 = 0 := by
  simp [binaryDigitSum]

lemma binaryDigitSum_pos_rec {n : ℕ} (hn : 0 < n) :
    binaryDigitSum n = (if n % 2 = 1 then 1 else 0) + binaryDigitSum (n / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [binaryDigitSum]

/-- The canonical list of powers of 2 summing to `n`, of length `binaryDigitSum n`. -/
def binSizes : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let m := n + 1
    let rest := (binSizes (m / 2)).map (2 * ·)
    if m % 2 = 1 then rest ++ [1] else rest

lemma sum_map_two_mul (l : List ℕ) : (l.map (2 * ·)).sum = 2 * l.sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

lemma binSizes_sum (n : ℕ) : (binSizes n).sum = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [binSizes]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      have ih' := ih ((k + 1) / 2) hlt
      simp only [binSizes]
      split_ifs with h
      · rw [List.sum_append, sum_map_two_mul, ih', List.sum_singleton]
        omega
      · rw [sum_map_two_mul, ih']
        omega

lemma binSizes_length (n : ℕ) : (binSizes n).length = binaryDigitSum n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [binSizes, binaryDigitSum]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      have ih' := ih ((k + 1) / 2) hlt
      rw [binaryDigitSum_pos_rec (by omega)]
      simp only [binSizes]
      split_ifs with h
      · simp only [List.length_append, List.length_map, List.length_singleton, ih']
        omega
      · simp only [List.length_map, ih']
        omega

lemma binSizes_pow_two (n : ℕ) : ∀ sz ∈ binSizes n, ∃ d : ℕ, sz = 2 ^ d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [binSizes]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      have ih' := ih ((k + 1) / 2) hlt
      intro sz hsz
      simp only [binSizes] at hsz
      split_ifs at hsz
      · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hsz
        rcases hsz with ⟨y, hy, rfl⟩ | rfl
        · obtain ⟨d, rfl⟩ := ih' y hy
          exact ⟨d + 1, by rw [pow_succ']⟩
        · exact ⟨0, by simp⟩
      · simp only [List.mem_map] at hsz
        obtain ⟨y, hy, rfl⟩ := hsz
        obtain ⟨d, rfl⟩ := ih' y hy
        exact ⟨d + 1, by rw [pow_succ']⟩

lemma binSizes_pow_two_self (d : ℕ) : binSizes (2 ^ d) = [2 ^ d] := by
  induction d with
  | zero =>
    rw [pow_zero]
    have h := binSizes.eq_2 0
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, ite_true] at h
    simpa [binSizes.eq_1] using h
  | succ d ih =>
    have hpos : 0 < 2 ^ (d + 1) := by positivity
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hmod : 2 ^ (d + 1) % 2 = 0 := by rw [pow_succ']; omega
    have hdiv : 2 ^ (d + 1) / 2 = 2 ^ d := by rw [pow_succ']; omega
    have hpow : 2 * 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ']
    have hrec := binSizes.eq_2 m
    rw [← Nat.succ_eq_add_one, ← hm] at hrec
    rw [hrec, hmod, hdiv, ih]
    simp [hpow]

/-- All binary trees on `A`. -/
noncomputable def allTrees (A : Finset α) : Finset (Finset (Finset α)) :=
  (orderings A).image inducedTree

lemma mem_allTrees_iff {A : Finset α} (hpow : ∃ d : ℕ, A.card = 2 ^ d)
    {T : Finset (Finset α)} : T ∈ allTrees A ↔ IsTree A T := by
  constructor
  · intro hT
    simp only [allTrees, Finset.mem_image, mem_orderings_iff] at hT
    obtain ⟨w, ⟨hnodup, hfin⟩, rfl⟩ := hT
    obtain ⟨d, hd⟩ := hpow
    have hlen : w.length = 2 ^ d := by rw [← List.toFinset_card_of_nodup hnodup, hfin, hd]
    simpa [hfin] using inducedTree_isTree_of_pow_two hnodup hlen
  · intro hT
    have hne : (treeOrderings A T).Nonempty := by
      rw [← Finset.card_pos, treeOrderings_card hT]
      positivity
    obtain ⟨w, hw⟩ := hne
    rw [mem_treeOrderings_iff] at hw
    simp only [allTrees, Finset.mem_image, mem_orderings_iff]
    exact ⟨w, ⟨hw.1, hw.2.1⟩, hw.2.2⟩

/-- A forest on `S` with block sizes `szs` is a list of pairs `(A_q, T_q)` partitioning `S`
where each `T_q` is a tree on `A_q` of size `sz_q`. -/
inductive IsForest :
    Finset α → List ℕ → List (Finset α × Finset (Finset α)) → Prop where
  | nil : IsForest ∅ [] []
  | cons (S A R : Finset α) (sz : ℕ) (szs : List ℕ)
      (T : Finset (Finset α)) (Φ : List (Finset α × Finset (Finset α))) :
      Disjoint A R → A ∪ R = S → A.card = sz → IsTree A T → IsForest R szs Φ →
      IsForest S (sz :: szs) ((A, T) :: Φ)

/-- The `Finset` of all forests on `S` with block sizes `szs`. -/
noncomputable def allForests (S : Finset α) :
    List ℕ → Finset (List (Finset α × Finset (Finset α)))
  | [] => if S = ∅ then {[]} else ∅
  | sz :: szs =>
    (S.powersetCard sz).biUnion fun A =>
      (allTrees A).biUnion fun T =>
        (allForests (S \ A) szs).image (fun Φ => (A, T) :: Φ)

lemma mem_allForests_iff {S : Finset α} {szs : List ℕ}
    (hpow : ∀ sz ∈ szs, ∃ d : ℕ, sz = 2 ^ d)
    {Φ : List (Finset α × Finset (Finset α))} :
    Φ ∈ allForests S szs ↔ IsForest S szs Φ := by
  induction szs generalizing S Φ with
  | nil =>
    simp only [allForests]
    split_ifs with hS
    · subst hS
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; exact IsForest.nil
      · intro hF; cases hF; rfl
    · simp only [Finset.notMem_empty, false_iff]
      intro hF; cases hF; exact hS rfl
  | cons sz szs ih =>
    simp only [allForests, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image]
    have hpow_sz : ∃ d : ℕ, sz = 2 ^ d := hpow sz (List.mem_cons_self)
    have hpow_szs : ∀ s ∈ szs, ∃ d : ℕ, s = 2 ^ d :=
      fun s hs => hpow s (List.mem_cons_of_mem sz hs)
    constructor
    · rintro ⟨A, ⟨hAS, hAcard⟩, T, hT, Φ', hΦ', rfl⟩
      rw [mem_allTrees_iff (hAcard ▸ hpow_sz)] at hT
      rw [ih hpow_szs] at hΦ'
      exact IsForest.cons S A (S \ A) sz szs T Φ'
        disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hAS) hAcard hT hΦ'
    · intro hF
      cases hF with
      | cons _ A R _ _ T Φ' hDisj hU hAcard hT hΦ' =>
        have hAS : A ⊆ S := hU ▸ Finset.subset_union_left
        have hR : R = S \ A := by
          rw [← hU, Finset.union_sdiff_cancel_left hDisj]
        refine ⟨A, ⟨hAS, hAcard⟩, T, ?_, Φ', ?_, rfl⟩
        · exact (mem_allTrees_iff (hAcard ▸ hpow_sz)).mpr hT
        · rw [ih hpow_szs, ← hR]; exact hΦ'

/-- A forest is **good** if every tree in it is good. -/
def IsGoodForest (sys : SignedTransSystem α G K)
    (Φ : List (Finset α × Finset (Finset α))) : Prop :=
  ∀ p ∈ Φ, IsGoodTree sys p.2

noncomputable scoped instance (sys : SignedTransSystem α G K) :
    DecidablePred (IsGoodForest sys) :=
  Classical.decPred _

/-- The product `B_Φ = B_{T_1} ⋯ B_{T_r}` of a forest `Φ`. -/
noncomputable def forestProd (sys : SignedTransSystem α G K)
    (Φ : List (Finset α × Finset (Finset α))) : G :=
  (Φ.map (fun p => treeProd sys p.1 p.2)).prod

lemma forestProd_nil (sys : SignedTransSystem α G K) : forestProd sys [] = 1 := by
  simp [forestProd]

lemma forestProd_cons (sys : SignedTransSystem α G K)
    (A : Finset α) (T : Finset (Finset α))
    (Φ : List (Finset α × Finset (Finset α))) :
    forestProd sys ((A, T) :: Φ) = treeProd sys A T * forestProd sys Φ := by
  simp [forestProd]

lemma isGoodForest_cons_iff (sys : SignedTransSystem α G K)
    (A : Finset α) (T : Finset (Finset α))
    (Φ : List (Finset α × Finset (Finset α))) :
    IsGoodForest sys ((A, T) :: Φ) ↔ IsGoodTree sys T ∧ IsGoodForest sys Φ := by
  simp [IsGoodForest]

lemma isSignedTrans_forestProd (sys : SignedTransSystem α G K)
    {S : Finset α} {szs : List ℕ} {Φ : List (Finset α × Finset (Finset α))}
    (hF : IsForest S szs Φ) (hGF : IsGoodForest sys Φ) :
    sys.isSignedTrans (classSum sys S) (forestProd sys Φ) := by
  induction hF with
  | nil =>
    simpa [classSum, forestProd_nil] using sys.isSignedTrans_one
  | cons S A R sz szs T Φ' hDisj hU _ hT _ ih =>
    rw [isGoodForest_cons_iff] at hGF
    have hST : sys.isSignedTrans (classSum sys A) (treeProd sys A T) :=
      (treeSum_of_isGood sys hT hGF.1).1
    have hsum : classSum sys S = classSum sys A + classSum sys R := by
      simp only [classSum, ← hU, Finset.sum_union hDisj]
    rw [hsum, forestProd_cons]
    exact sys.isSignedTrans_mul hST (ih hGF.2)

lemma orderings_split_eq (S : Finset α) {sz : ℕ} (hsz : sz ≤ S.card) :
    orderings S = (S.powersetCard sz).biUnion fun A =>
      (orderings A ×ˢ orderings (S \ A)).image (fun p => p.1 ++ p.2) := by
  ext w
  simp only [mem_orderings_iff, Finset.mem_biUnion, Finset.mem_powersetCard,
    Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨hw_nodup, hw_fin⟩
    have hw_len : w.length = S.card := by rw [← hw_fin, List.toFinset_card_of_nodup hw_nodup]
    set u := w.take sz
    set v := w.drop sz
    have hw_app : u ++ v = w := List.take_append_drop sz w
    have hnodup_uv : (u ++ v).Nodup := hw_app ▸ hw_nodup
    have hnodup_u : u.Nodup := hnodup_uv.of_append_left
    have hnodup_v : v.Nodup := hnodup_uv.of_append_right
    have hdisj_uv : Disjoint u.toFinset v.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact List.disjoint_of_nodup_append hnodup_uv
        (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
    have hU_uv : u.toFinset ∪ v.toFinset = S := by
      rw [← List.toFinset_append, hw_app, hw_fin]
    have hsub_u : u.toFinset ⊆ S := hU_uv ▸ Finset.subset_union_left
    have hcard_u : u.toFinset.card = sz := by
      rw [List.toFinset_card_of_nodup hnodup_u, List.length_take, hw_len]
      exact min_eq_left hsz
    have hv_fin : v.toFinset = S \ u.toFinset := by
      rw [← hU_uv, Finset.union_sdiff_cancel_left hdisj_uv]
    exact ⟨u.toFinset, ⟨hsub_u, hcard_u⟩, (u, v),
      ⟨⟨hnodup_u, rfl⟩, ⟨hnodup_v, hv_fin⟩⟩, hw_app⟩
  · rintro ⟨A, ⟨hAS, _⟩, ⟨u, v⟩,
      ⟨⟨hu_nodup, hu_fin⟩, ⟨hv_nodup, hv_fin⟩⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · refine List.nodup_append.mpr ⟨hu_nodup, hv_nodup, ?_⟩
      intro x hx1 y hx2 heq
      subst heq
      rw [← List.mem_toFinset, hu_fin] at hx1
      rw [← List.mem_toFinset, hv_fin] at hx2
      exact (Finset.mem_sdiff.mp hx2).2 hx1
    · rw [List.toFinset_append, hu_fin, hv_fin, Finset.union_sdiff_of_subset hAS]

lemma orderings_split_sum (sys : SignedTransSystem α G K) (S : Finset α) {sz : ℕ}
    (hsz : sz ≤ S.card) :
    ∑ w ∈ orderings S, wordProd sys w =
      ∑ A ∈ S.powersetCard sz,
        (∑ u ∈ orderings A, wordProd sys u) *
        (∑ v ∈ orderings (S \ A), wordProd sys v) := by
  rw [orderings_split_eq S hsz, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro A hA
    have hAcard : A.card = sz := (Finset.mem_powersetCard.mp hA).2
    rw [Finset.sum_image, Finset.sum_product]
    · simp_rw [wordProd_append, ← Finset.mul_sum, ← Finset.sum_mul]
    · rintro ⟨u₁, u₂⟩ hu ⟨v₁, v₂⟩ hv happ
      dsimp only at happ
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_orderings_iff] at hu hv
      have hlen1 : u₁.length = sz := by
        rw [← hAcard, ← hu.1.2, List.toFinset_card_of_nodup hu.1.1]
      have hlen2 : v₁.length = sz := by
        rw [← hAcard, ← hv.1.2, List.toFinset_card_of_nodup hv.1.1]
      have hu1v1 : u₁ = v₁ := by
        have htake := congrArg (List.take sz) happ
        rw [← hlen1, List.take_left] at htake
        conv_rhs at htake => rw [hlen1, ← hlen2, List.take_left]
        exact htake
      subst hu1v1
      have hu2v2 : u₂ = v₂ := (List.append_right_inj u₁).mp happ
      subst hu2v2
      rfl
  · intro A₁ hA1 A₂ hA2 hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro w hw1 hw2
    simp only [Finset.mem_image, Finset.mem_product, mem_orderings_iff] at hw1 hw2
    obtain ⟨⟨u₁, u₂⟩, ⟨⟨hu1, hu1_fin⟩, _⟩, rfl⟩ := hw1
    obtain ⟨⟨v₁, v₂⟩, ⟨⟨hv1, hv1_fin⟩, _⟩, happ⟩ := hw2
    dsimp only at happ
    have hcard1 : A₁.card = sz := (Finset.mem_powersetCard.mp hA1).2
    have hcard2 : A₂.card = sz := (Finset.mem_powersetCard.mp hA2).2
    have hlen1 : u₁.length = sz := by
      rw [← hcard1, ← hu1_fin, List.toFinset_card_of_nodup hu1]
    have hlen2 : v₁.length = sz := by
      rw [← hcard2, ← hv1_fin, List.toFinset_card_of_nodup hv1]
    have hu1v1 : u₁ = v₁ := by
      have htake := congrArg (List.take sz) happ
      rw [← hlen1, List.take_left] at htake
      conv_lhs at htake => rw [hlen1, ← hlen2, List.take_left]
      exact htake.symm
    apply hne
    rw [← hu1_fin, ← hv1_fin, hu1v1]

lemma orderings_sum_by_trees (sys : SignedTransSystem α G K) {A : Finset α}
    (hpow : ∃ d : ℕ, A.card = 2 ^ d) :
    ∑ u ∈ orderings A, wordProd sys u =
      (2 ^ (A.card - 1) : ℕ) •
        ∑ T ∈ (allTrees A).filter (IsGoodTree sys), treeProd sys A T := by
  have hfib : ∑ u ∈ orderings A, wordProd sys u =
      ∑ T ∈ allTrees A, ∑ u ∈ (orderings A).filter (fun u => inducedTree u = T),
        wordProd sys u := by
    refine (Finset.sum_fiberwise_of_maps_to (g := inducedTree) ?_ _).symm
    intro u hu
    exact Finset.mem_image_of_mem inducedTree hu
  rw [hfib]
  have htrees : ∀ T ∈ allTrees A,
      ∑ u ∈ (orderings A).filter (fun u => inducedTree u = T), wordProd sys u =
        if IsGoodTree sys T then (2 ^ (A.card - 1) : ℕ) • treeProd sys A T else 0 := by
    intro T hT
    rw [mem_allTrees_iff hpow] at hT
    change ∑ u ∈ treeOrderings A T, wordProd sys u = _
    split_ifs with hG
    · exact (treeSum_of_isGood sys hT hG).2.2
    · exact treeSum_of_not_isGood sys hT hG
  have hcongr : (∑ T ∈ allTrees A,
      ∑ u ∈ (orderings A).filter (fun u => inducedTree u = T), wordProd sys u) =
      ∑ T ∈ allTrees A,
        if IsGoodTree sys T then (2 ^ (A.card - 1) : ℕ) • treeProd sys A T else 0 :=
    Finset.sum_congr rfl htrees
  rw [hcongr, ← Finset.sum_filter, Finset.smul_sum]

lemma allForests_cons_sum (sys : SignedTransSystem α G K) (S : Finset α)
    (sz : ℕ) (szs : List ℕ) :
    ∑ Φ ∈ (allForests S (sz :: szs)).filter (IsGoodForest sys), forestProd sys Φ =
      ∑ A ∈ S.powersetCard sz,
        (∑ T ∈ (allTrees A).filter (IsGoodTree sys), treeProd sys A T) *
        (∑ Φ' ∈ (allForests (S \ A) szs).filter (IsGoodForest sys), forestProd sys Φ') := by
  simp only [allForests]
  rw [Finset.filter_biUnion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro A _
    rw [Finset.filter_biUnion, Finset.sum_biUnion]
    · simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro T _
      by_cases hGT : IsGoodTree sys T
      · rw [if_pos hGT]
        have hfilt : ((allForests (S \ A) szs).image (fun Φ => (A, T) :: Φ)).filter
            (IsGoodForest sys) =
            ((allForests (S \ A) szs).filter (IsGoodForest sys)).image
              (fun Φ => (A, T) :: Φ) := by
          ext Φ
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨Φ', hΦ', rfl⟩, hGF⟩
            rw [isGoodForest_cons_iff] at hGF
            exact ⟨Φ', ⟨hΦ', hGF.2⟩, rfl⟩
          · rintro ⟨Φ', ⟨hΦ', hGF'⟩, rfl⟩
            exact ⟨⟨Φ', hΦ', rfl⟩,
              (isGoodForest_cons_iff sys A T Φ').mpr ⟨hGT, hGF'⟩⟩
        rw [hfilt, Finset.sum_image]
        · refine Finset.sum_congr rfl ?_
          intro Φ _
          rw [forestProd_cons]
        · intro x _ y _ hxy
          exact List.cons.inj hxy |>.2
      · rw [if_neg hGT]
        have hfilt : ((allForests (S \ A) szs).image (fun Φ => (A, T) :: Φ)).filter
            (IsGoodForest sys) = ∅ := by
          ext Φ
          simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false,
            not_and]
          rintro ⟨Φ', _, rfl⟩ hGF
          rw [isGoodForest_cons_iff] at hGF
          exact hGT hGF.1
        rw [hfilt, Finset.sum_empty]
    · intro T₁ _ T₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro Φ h1 h2
      simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
      obtain ⟨⟨Φ₁, _, rfl⟩, _⟩ := h1
      obtain ⟨⟨Φ₂, _, happ⟩, _⟩ := h2
      exact hne (Prod.ext_iff.mp (List.cons.inj happ).1).2.symm
  · intro A₁ _ A₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro Φ h1 h2
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image] at h1 h2
    obtain ⟨⟨T₁, _, Φ₁, _, rfl⟩, _⟩ := h1
    obtain ⟨⟨T₂, _, Φ₂, _, happ⟩, _⟩ := h2
    exact hne (Prod.ext_iff.mp (List.cons.inj happ).1).1.symm

lemma forestSum_eq_aux (sys : SignedTransSystem α G K) :
    ∀ (szs : List ℕ) (S : Finset α),
      (∀ sz ∈ szs, ∃ d : ℕ, sz = 2 ^ d) → szs.sum = S.card →
      ∑ w ∈ orderings S, wordProd sys w =
        (2 ^ (S.card - szs.length) : ℕ) •
          ∑ Φ ∈ (allForests S szs).filter (IsGoodForest sys), forestProd sys Φ
  | [], S, _, hsum => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hsum.symm
    subst hS
    have hord : orderings (∅ : Finset α) = {[]} := by
      ext w
      simp [mem_orderings_iff]
      intro hw; subst hw; exact List.nodup_nil
    rw [hord, Finset.sum_singleton, wordProd_nil]
    have hfilt : (allForests (∅ : Finset α) []).filter (IsGoodForest sys) = {[]} := by
      ext x
      simp only [allForests, ite_true, Finset.mem_filter, Finset.mem_singleton, IsGoodForest]
      exact ⟨fun h => h.1, fun hx => ⟨hx, by subst hx; simp⟩⟩
    rw [hfilt, Finset.sum_singleton, forestProd_nil, List.length_nil, Finset.card_empty,
      Nat.sub_zero, pow_zero, one_smul]
  | sz :: szs, S, hpow, hsum => by
    have hpow_sz : ∃ d : ℕ, sz = 2 ^ d := hpow sz List.mem_cons_self
    have hpow_szs : ∀ s ∈ szs, ∃ d : ℕ, s = 2 ^ d :=
      fun s hs => hpow s (List.mem_cons_of_mem sz hs)
    have hsz_pos : 1 ≤ sz := by
      obtain ⟨d, rfl⟩ := hpow_sz
      exact Nat.one_le_pow d 2 (by omega)
    have hsz_le : sz ≤ S.card := by
      simp only [List.sum_cons] at hsum
      omega
    rw [orderings_split_sum sys S hsz_le]
    have h_inner : ∀ A ∈ S.powersetCard sz,
        (∑ u ∈ orderings A, wordProd sys u) * (∑ v ∈ orderings (S \ A), wordProd sys v) =
          (2 ^ (S.card - (sz :: szs).length) : ℕ) •
            ((∑ T ∈ (allTrees A).filter (IsGoodTree sys), treeProd sys A T) *
              (∑ Φ' ∈ (allForests (S \ A) szs).filter (IsGoodForest sys),
                forestProd sys Φ')) := by
      intro A hA
      obtain ⟨hAS, hAcard⟩ := Finset.mem_powersetCard.mp hA
      have hcard_diff : szs.sum = (S \ A).card := by
        rw [Finset.card_sdiff_of_subset hAS]
        simp only [List.sum_cons] at hsum
        omega
      have ih := forestSum_eq_aux sys szs (S \ A) hpow_szs hcard_diff
      rw [orderings_sum_by_trees sys (hAcard ▸ hpow_sz), ih, hAcard]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      have hszs_len : szs.length ≤ szs.sum := by
        clear ih hcard_diff hAcard hAS hA hpow_sz hsz_le hsz_pos hsum hpow S A
        induction szs with
        | nil => simp
        | cons s t ih_t =>
          have hs : 1 ≤ s := by
            obtain ⟨d, rfl⟩ := hpow_szs s List.mem_cons_self
            exact Nat.one_le_pow d 2 (by omega)
          have ht := ih_t (fun x hx => hpow_szs x (List.mem_cons_of_mem s hx))
          simp only [List.length_cons, List.sum_cons]
          omega
      rw [← pow_add]
      congr 1
      simp only [List.length_cons, List.sum_cons] at hsum ⊢
      omega
    rw [Finset.sum_congr rfl h_inner, ← Finset.smul_sum, ← allForests_cons_sum]

/-- **Corollary (`cor:forestsum`)**: For any nonempty label set `S` of size `k` with
binary digit sum `r = binaryDigitSum k`,
`∑_{w ordering S} B_w = 2 ^ (k - r) • ∑_{Φ good forest on S} B_Φ`. -/
theorem forestSum_eq (sys : SignedTransSystem α G K) (S : Finset α) :
    ∑ w ∈ orderings S, wordProd sys w =
      (2 ^ (S.card - binaryDigitSum S.card) : ℕ) •
        ∑ Φ ∈ (allForests S (binSizes S.card)).filter (IsGoodForest sys),
          forestProd sys Φ := by
  rw [← binSizes_length S.card]
  exact forestSum_eq_aux sys (binSizes S.card) S (binSizes_pow_two S.card) (binSizes_sum S.card)

end Forests

section Valuations

lemma binaryDigitSum_le_self (n : ℕ) : binaryDigitSum n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [binaryDigitSum_zero]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      have ih' := ih ((k + 1) / 2) hlt
      rw [binaryDigitSum_pos_rec (by omega)]
      split_ifs <;> omega

lemma binaryDigitSum_le_of_lt_pow_two {m t : ℕ} (hm : m < 2 ^ t) :
    binaryDigitSum m ≤ t := by
  induction t generalizing m with
  | zero =>
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp [binaryDigitSum_zero]
  | succ t ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp [binaryDigitSum_zero]
    · rw [binaryDigitSum_pos_rec hmpos]
      have hdiv : m / 2 < 2 ^ t := by rw [pow_succ'] at hm; omega
      have ih' := ih hdiv
      split_ifs <;> omega

lemma binaryDigitSum_le_pred_of_lt_pow_two_sub_one {m t : ℕ} (ht : 1 ≤ t)
    (hm : m < 2 ^ t - 1) : binaryDigitSum m ≤ t - 1 := by
  induction t generalizing m with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · have hm0 : m = 0 := by simp at hm; omega
      subst hm0
      simp [binaryDigitSum_zero]
    · rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp [binaryDigitSum_zero]
      · rw [binaryDigitSum_pos_rec hmpos]
        split_ifs with hmod
        · have hdiv : m / 2 < 2 ^ t - 1 := by
            rw [pow_succ'] at hm
            omega
          have ih' := ih htpos hdiv
          omega
        · have hdiv : m / 2 < 2 ^ t := by
            rw [pow_succ'] at hm
            omega
          have := binaryDigitSum_le_of_lt_pow_two hdiv
          omega

/-- **Legendre's formula** for `p = 2`: `padicValNat 2 n! + s_2(n) = n`. -/
theorem padicValNat_two_factorial (n : ℕ) :
    padicValNat 2 n.factorial + binaryDigitSum n = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [binaryDigitSum_zero]
    | succ k =>
      set m := k + 1
      have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
      have ih' := ih (m / 2) hlt
      have hlog1 : Nat.log 2 m < m + 2 :=
        lt_of_le_of_lt (Nat.log_le_self 2 m) (by omega)
      have hlog2 : Nat.log 2 (m / 2) < m + 1 :=
        lt_of_le_of_lt (Nat.log_le_self 2 (m / 2)) (by omega)
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h1 := padicValNat_factorial (p := 2) (n := m) (b := m + 2) hlog1
      have h2 := padicValNat_factorial (p := 2) (n := m / 2) (b := m + 1) hlog2
      have hsplit : ∑ i ∈ Finset.Ico 1 (m + 2), m / 2 ^ i =
          m / 2 ^ 1 + ∑ i ∈ Finset.Ico 2 (m + 2), m / 2 ^ i :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) (fun i => m / 2 ^ i)
      have hshift : ∑ i ∈ Finset.Ico 2 (m + 2), m / 2 ^ i =
          ∑ j ∈ Finset.Ico 1 (m + 1), (m / 2) / 2 ^ j := by
        rw [show Finset.Ico 2 (m + 2) = Finset.Ico (1 + 1) (m + 1 + 1) from rfl,
          ← Finset.sum_Ico_add' (fun i => m / 2 ^ i) 1 (m + 1) 1]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [pow_succ', Nat.div_div_eq_div_mul]
      have hfac : padicValNat 2 m.factorial = m / 2 + padicValNat 2 (m / 2).factorial := by
        rw [h1, hsplit, hshift, ← h2, pow_one]
      rw [hfac, binaryDigitSum_pos_rec (by omega)]
      split_ifs <;> omega

lemma padicValNat_two_sub_eq (k : ℕ) (hk : 1 ≤ k) :
    padicValNat 2 k ≤ k - binaryDigitSum k ∧
    (k - binaryDigitSum k : ℕ) - padicValNat 2 k = k - 1 - binaryDigitSum (k - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := padicValNat_two_factorial k
  have h2 := padicValNat_two_factorial (k - 1)
  have hfac : k.factorial = k * (k - 1).factorial :=
    (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
  have hmul : padicValNat 2 k.factorial =
      padicValNat 2 k + padicValNat 2 (k - 1).factorial := by
    rw [hfac]
    exact padicValNat.mul (by omega) (Nat.factorial_ne_zero (k - 1))
  omega

private lemma padicValRat_intCast_nonneg (c : ℤ) :
    0 ≤ padicValRat 2 (c : ℚ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _

private lemma padicValRat_neg_one_pow (m : ℕ) :
    padicValRat 2 ((-1 : ℚ) ^ m) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValRat.pow (-1 : ℚ), padicValRat.neg, padicValRat.one, mul_zero]

private lemma padicValRat_two_pow (m : ℕ) :
    padicValRat 2 ((2 : ℚ) ^ m) = (m : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValRat.pow (2 : ℚ), show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
    padicValRat.of_nat, padicValNat.self one_lt_two, Nat.cast_one, mul_one]

variable {α G K : Type*} [DecidableEq α] [Ring G] [AddCommGroup K]

/-- **Proposition (`prop:proper`)**: If `1 ≤ k < 2 ^ (s - 1)` and `tr(B_Φ) ∈ {0, 2^s, -2^s}`
for every signed translation `B_Φ`, then `L_S = 0` or `ν₂(L_S) ≥ k`. -/
theorem proper_label_set_valuation (sys : SignedTransSystem α G K)
    (tr : G →+ ℚ) (s : ℕ) (hs : 2 ≤ s)
    (htr : ∀ κ X, sys.isSignedTrans κ X →
      tr X = 0 ∨ tr X = (2 : ℚ) ^ s ∨ tr X = -((2 : ℚ) ^ s))
    (S : Finset α) (hS_pos : 1 ≤ S.card) (hS_lt : S.card < 2 ^ (s - 1)) :
    let L_S : ℚ := ((-1 : ℚ) ^ (S.card - 1) / (2 * S.card)) *
      ∑ w ∈ orderings S, tr (wordProd sys w)
    L_S = 0 ∨ (S.card : ℤ) ≤ padicValRat 2 L_S := by
  intro L_S
  set k := S.card
  set r := binaryDigitSum k
  set goodForests := (allForests S (binSizes k)).filter (IsGoodForest sys)
  have hforest := forestSum_eq sys S
  have htr_sum : ∑ w ∈ orderings S, tr (wordProd sys w) =
      (2 ^ (k - r) : ℚ) * ∑ Φ ∈ goodForests, tr (forestProd sys Φ) := by
    rw [← map_sum tr, hforest, map_nsmul, nsmul_eq_mul, map_sum]
    norm_cast
  have hΦ_int : ∀ Φ ∈ goodForests,
      ∃ c : ℤ, tr (forestProd sys Φ) = (c : ℚ) * (2 : ℚ) ^ s := by
    intro Φ hΦ
    rw [Finset.mem_filter] at hΦ
    have hF : IsForest S (binSizes k) Φ :=
      (mem_allForests_iff (binSizes_pow_two k)).mp hΦ.1
    have hST := isSignedTrans_forestProd sys hF hΦ.2
    rcases htr (classSum sys S) (forestProd sys Φ) hST with h0 | hpos | hneg
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [hpos]⟩
    · exact ⟨-1, by simp [hneg]⟩
  choose c hc using hΦ_int
  set C : ℤ := ∑ Φ ∈ goodForests.attach, c Φ.1 Φ.2
  have hsum_C : ∑ Φ ∈ goodForests, tr (forestProd sys Φ) = (C : ℚ) * (2 : ℚ) ^ s := by
    rw [← Finset.sum_attach goodForests (fun Φ => tr (forestProd sys Φ))]
    calc
      ∑ Φ ∈ goodForests.attach, tr (forestProd sys Φ.1)
        = ∑ Φ ∈ goodForests.attach, (c Φ.1 Φ.2 : ℚ) * (2 : ℚ) ^ s := by
          refine Finset.sum_congr rfl ?_
          intro Φ _
          exact hc Φ.1 Φ.2
      _ = (∑ Φ ∈ goodForests.attach, (c Φ.1 Φ.2 : ℚ)) * (2 : ℚ) ^ s := by
          rw [← Finset.sum_mul]
      _ = (C : ℚ) * (2 : ℚ) ^ s := by
          push_cast [C]; rfl
  by_cases hC0 : C = 0
  · left
    simp only [L_S, htr_sum, hsum_C, hC0, Int.cast_zero, zero_mul, mul_zero]
  · right
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hC_ne : (C : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hC0
    have hL_eq : L_S =
        ((-1 : ℚ) ^ (k - 1) * (C : ℚ) * (2 : ℚ) ^ (k - r + s - 1)) / (k : ℚ) := by
      have hs1 : 1 ≤ s := by omega
      have hpow_eq : (2 : ℚ) ^ (k - r) * (2 : ℚ) ^ s / 2 = (2 : ℚ) ^ (k - r + s - 1) := by
        rw [← pow_add]
        have hexp : k - r + s = (k - r + s - 1) + 1 := by omega
        conv_lhs => rw [hexp, pow_succ]
        ring
      calc
        L_S = ((-1 : ℚ) ^ (k - 1) / (2 * k)) *
            ((2 : ℚ) ^ (k - r) * ((C : ℚ) * (2 : ℚ) ^ s)) := by
          simp only [L_S, htr_sum, hsum_C, k]
        _ = (-1 : ℚ) ^ (k - 1) * (C : ℚ) * ((2 : ℚ) ^ (k - r) * (2 : ℚ) ^ s / 2) / k := by
          field_simp [hk_ne]
        _ = ((-1 : ℚ) ^ (k - 1) * (C : ℚ) * (2 : ℚ) ^ (k - r + s - 1)) / k := by
          rw [hpow_eq]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hnum_ne : (-1 : ℚ) ^ (k - 1) * (C : ℚ) * (2 : ℚ) ^ (k - r + s - 1) ≠ 0 := by
      positivity
    rw [hL_eq, padicValRat.div hnum_ne hk_ne,
      padicValRat.mul (mul_ne_zero (pow_ne_zero _ (by norm_num)) hC_ne) (by positivity),
      padicValRat.mul (pow_ne_zero _ (by norm_num)) hC_ne,
      padicValRat_neg_one_pow, padicValRat_two_pow, zero_add]
    have hC_val : 0 ≤ padicValRat 2 (C : ℚ) := padicValRat_intCast_nonneg C
    have hk_val : padicValRat 2 (k : ℚ) = (padicValNat 2 k : ℤ) := padicValRat.of_nat
    have hdig : binaryDigitSum (k - 1) ≤ s - 2 := by
      have h1 : 1 ≤ s - 1 := by omega
      have h2 : k - 1 < 2 ^ (s - 1) - 1 := by omega
      simpa [show s - 1 - 1 = s - 2 from by omega] using
        binaryDigitSum_le_pred_of_lt_pow_two_sub_one h1 h2
    have hleg := padicValNat_two_sub_eq k hS_pos
    have hleg1 : padicValNat 2 k ≤ k - r := hleg.1
    have hleg2 : (k - r) - padicValNat 2 k = k - 1 - binaryDigitSum (k - 1) := hleg.2
    have hr_le : r ≤ k := binaryDigitSum_le_self k
    have hk1_le : binaryDigitSum (k - 1) ≤ k - 1 := binaryDigitSum_le_self (k - 1)
    have hnat_ineq : k + padicValNat 2 k ≤ k - r + s - 1 := by omega
    rw [hk_val]
    omega

/-- **Proposition (`prop:fullformula`)**: When `b_{[M]} = 0` (`classSum sys S = 0`) and
`S.card = M = 2 ^ (s - 1)`, each good tree `T` on `S` has `treeProd sys S T = ε_T` with
`ε_T ∈ {1, -1}`, and `L_S = (-1)^(M-1) * 2^(M-1) * ∑_{T good} ε_T`.
If the number of good trees is odd, then `L_S ≠ 0` and `ν₂(L_S) = M - 1`. -/
theorem full_label_set_formula (sys : SignedTransSystem α G K)
    (tr : G →+ ℚ) (s : ℕ) (hs : 1 ≤ s)
    (htr_one : tr 1 = (2 : ℚ) ^ s)
    (hzero : ∀ {X : G}, sys.isSignedTrans 0 X → X = 1 ∨ X = -1)
    (S : Finset α) (hScard : S.card = 2 ^ (s - 1)) (hclass : classSum sys S = 0) :
    let M := S.card
    let goodTrees := (allTrees S).filter (IsGoodTree sys)
    let L_S : ℚ := ((-1 : ℚ) ^ (M - 1) / (2 * M)) *
      ∑ w ∈ orderings S, tr (wordProd sys w)
    ∃ ε : Finset (Finset α) → ℤ,
      (∀ T ∈ goodTrees, ε T = 1 ∨ ε T = -1) ∧
      L_S = (-1 : ℚ) ^ (M - 1) * (2 : ℚ) ^ (M - 1) * ∑ T ∈ goodTrees, (ε T : ℚ) := by
  intro M goodTrees L_S
  have hε_ex : ∀ T ∈ goodTrees, ∃ e : ℤ,
      (e = 1 ∨ e = -1) ∧ tr (treeProd sys S T) = (e : ℚ) * (2 : ℚ) ^ s := by
    intro T hT
    have hT' := Finset.mem_filter.mp hT
    have hIsTree : IsTree S T := (mem_allTrees_iff ⟨s - 1, hScard⟩).mp hT'.1
    have hST := (treeSum_of_isGood sys hIsTree hT'.2).1
    rw [hclass] at hST
    rcases hzero hST with h1 | hm1
    · exact ⟨1, Or.inl rfl, by simp [h1, htr_one]⟩
    · exact ⟨-1, Or.inr rfl, by simp [hm1, map_neg, htr_one]⟩
  let ε : Finset (Finset α) → ℤ := fun T =>
    if h : T ∈ goodTrees then Classical.choose (hε_ex T h) else 1
  have hε : ∀ T ∈ goodTrees,
      (ε T = 1 ∨ ε T = -1) ∧ tr (treeProd sys S T) = (ε T : ℚ) * (2 : ℚ) ^ s := by
    intro T hT
    simpa [ε, hT] using Classical.choose_spec (hε_ex T hT)
  refine ⟨ε, fun T hT => (hε T hT).1, ?_⟩
  have hforest := forestSum_eq sys S
  have hbin : binSizes M = [M] := by
    change binSizes S.card = [S.card]
    rw [hScard]
    exact binSizes_pow_two_self (s - 1)
  have hdig : binaryDigitSum M = 1 := by
    rw [← binSizes_length M, hbin, List.length_singleton]
  have hmap_forest : (allForests S (binSizes M)).filter (IsGoodForest sys) =
      goodTrees.image (fun T => [(S, T)]) := by
    ext Φ
    simp only [Finset.mem_filter, Finset.mem_image, goodTrees]
    constructor
    · rintro ⟨hΦ, hGF⟩
      have hF : IsForest S (binSizes M) Φ :=
        (mem_allForests_iff (binSizes_pow_two M)).mp hΦ
      change IsForest S (binSizes S.card) Φ at hF
      rw [hbin] at hF
      cases hF with
      | cons _ A R _ _ T Φ' hDisj hU hAcard hT hΦ' =>
        cases hΦ'
        have hAS : A = S := by simpa using hU
        subst hAS
        refine ⟨T, ⟨(mem_allTrees_iff ⟨s - 1, hScard⟩).mpr hT, ?_⟩, rfl⟩
        exact hGF (A, T) List.mem_cons_self
    · rintro ⟨T, ⟨hT, hGT⟩, rfl⟩
      have hIsTree : IsTree S T := (mem_allTrees_iff ⟨s - 1, hScard⟩).mp hT
      refine ⟨(mem_allForests_iff (binSizes_pow_two M)).mpr ?_, ?_⟩
      · change IsForest S (binSizes S.card) [(S, T)]
        rw [hbin]
        exact IsForest.cons S S ∅ S.card [] T [] (Finset.disjoint_empty_right S)
          (Finset.union_empty S) rfl hIsTree IsForest.nil
      · simpa [IsGoodForest] using hGT
  have hforest_sum : ∑ Φ ∈ (allForests S (binSizes M)).filter (IsGoodForest sys),
      tr (forestProd sys Φ) = (∑ T ∈ goodTrees, (ε T : ℚ)) * (2 : ℚ) ^ s := by
    change ∑ Φ ∈ (allForests S (binSizes S.card)).filter (IsGoodForest sys),
      tr (forestProd sys Φ) = _
    rw [hmap_forest, Finset.sum_image]
    · calc
        ∑ T ∈ goodTrees, tr (forestProd sys [(S, T)])
          = ∑ T ∈ goodTrees, tr (treeProd sys S T) := by
            refine Finset.sum_congr rfl ?_
            intro T _
            simp [forestProd]
        _ = ∑ T ∈ goodTrees, (ε T : ℚ) * (2 : ℚ) ^ s := by
            refine Finset.sum_congr rfl ?_
            intro T hT
            exact (hε T hT).2
        _ = (∑ T ∈ goodTrees, (ε T : ℚ)) * (2 : ℚ) ^ s := by
            rw [← Finset.sum_mul]
    · intro T₁ _ T₂ _ h
      exact (Prod.ext_iff.mp (List.cons.inj h).1).2
  have htr_ord : ∑ w ∈ orderings S, tr (wordProd sys w) =
      (2 : ℚ) ^ (M - 1) * ((∑ T ∈ goodTrees, (ε T : ℚ)) * (2 : ℚ) ^ s) := by
    rw [← map_sum tr, hforest, map_nsmul, nsmul_eq_mul, map_sum, hforest_sum]
    have hpow : ((2 ^ (S.card - binaryDigitSum S.card) : ℕ) : ℚ) = (2 : ℚ) ^ (M - 1) := by
      have hsub : S.card - binaryDigitSum S.card = M - 1 := by rw [← hdig]
      rw [hsub]
      norm_cast
    rw [hpow]
  have h2M : (2 : ℚ) * M = (2 : ℚ) ^ s := by
    have hM : M = 2 ^ (s - 1) := hScard
    rw [hM]
    push_cast
    have hexp : s = (s - 1) + 1 := by omega
    conv_rhs => rw [hexp, pow_succ']
  have h2s_ne : (2 : ℚ) ^ s ≠ 0 := by positivity
  calc
    L_S = ((-1 : ℚ) ^ (M - 1) / (2 : ℚ) ^ s) *
        ((2 : ℚ) ^ (M - 1) * ((∑ T ∈ goodTrees, (ε T : ℚ)) * (2 : ℚ) ^ s)) := by
      simp only [L_S, htr_ord, h2M]
    _ = (-1 : ℚ) ^ (M - 1) * (2 : ℚ) ^ (M - 1) * ∑ T ∈ goodTrees, (ε T : ℚ) := by
      field_simp [h2s_ne]

/-- **Valuation of `L_{[M]}`**: If the number of good trees on `S` (of size `M = 2 ^ (s - 1)`)
is odd and `b_{[M]} = 0`, then `L_S ≠ 0` and `ν₂(L_S) = M - 1`. -/
theorem full_label_set_valuation (sys : SignedTransSystem α G K)
    (tr : G →+ ℚ) (s : ℕ) (hs : 1 ≤ s)
    (htr_one : tr 1 = (2 : ℚ) ^ s)
    (hzero : ∀ {X : G}, sys.isSignedTrans 0 X → X = 1 ∨ X = -1)
    (S : Finset α) (hScard : S.card = 2 ^ (s - 1)) (hclass : classSum sys S = 0)
    (hodd : Odd ((allTrees S).filter (IsGoodTree sys)).card) :
    let M := S.card
    let L_S : ℚ := ((-1 : ℚ) ^ (M - 1) / (2 * M)) *
      ∑ w ∈ orderings S, tr (wordProd sys w)
    L_S ≠ 0 ∧ padicValRat 2 L_S = (M - 1 : ℤ) := by
  intro M L_S
  obtain ⟨ε, hε_pm, hL_eq⟩ := full_label_set_formula sys tr s hs htr_one hzero S hScard hclass
  set goodTrees := (allTrees S).filter (IsGoodTree sys)
  set C : ℤ := ∑ T ∈ goodTrees, ε T
  have hC_odd : Odd C := by
    have hmod : ∀ T ∈ goodTrees, ε T % 2 = 1 := by
      intro T hT
      rcases hε_pm T hT with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    have hsum_mod : C % 2 = (goodTrees.card : ℤ) % 2 := by
      rw [show C = ∑ T ∈ goodTrees, ε T from rfl, Finset.sum_int_mod]
      have h1 : ∑ T ∈ goodTrees, ε T % 2 = ∑ _T ∈ goodTrees, (1 : ℤ) :=
        Finset.sum_congr rfl hmod
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Int.odd_iff, hsum_mod]
    have hnat : goodTrees.card % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hC_ne : (C : ℚ) ≠ 0 := by
    intro h0
    have h0' : C = 0 := Int.cast_eq_zero.mp h0
    rw [h0'] at hC_odd
    exact absurd hC_odd (by decide)
  have hL_eq' : L_S = (-1 : ℚ) ^ (M - 1) * (2 : ℚ) ^ (M - 1) * (C : ℚ) := by
    simpa [C] using hL_eq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hM_pos : 1 ≤ M := by
    rw [show M = S.card from rfl, hScard]
    exact Nat.one_le_pow _ 2 (by omega)
  refine ⟨?_, ?_⟩
  · rw [hL_eq']
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)) hC_ne
  · rw [hL_eq', padicValRat.mul (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)) hC_ne,
      padicValRat.mul (pow_ne_zero _ (by norm_num)) (by positivity),
      padicValRat_neg_one_pow, padicValRat_two_pow, zero_add]
    have hC_val : padicValRat 2 (C : ℚ) = 0 := by
      rw [padicValRat.of_int]
      have hndiv : ¬ (2 : ℕ) ∣ C.natAbs := by
        intro hd
        have hd' : (2 : ℤ) ∣ C := Int.natCast_dvd.mpr hd
        obtain ⟨k, hk⟩ := hd'
        rw [hk] at hC_odd
        exact absurd hC_odd (by simp)
      simp [padicValInt, padicValNat.eq_zero_of_not_dvd hndiv]
    rw [hC_val, add_zero]
    omega

end Valuations


end Part3

end Arxiv.«2607.08630»
