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
public import Erdos390.Stage4ShellsCore

/-!
# Stage 4.2 Sorted-to-Ordered Combinatorics, Hole Removal, and Cardinal B-Spline Properties

This self-contained, certificate-independent module provides the combinatorial and analytic bridge
between `Erdos390Stage4ShellsCore.strictTuples` / `binPiecewise` and `discreteConv` / `cardinalBSpline`:
1. **Sorted-to-ordered multiplicity identities (`permWeight`)**: exact 0th, 1st, off-diagonal 2nd,
   and diagonal 2nd moments on `sortedLists S m s` expressed in terms of `ordConv S`, with zero
   diagonal correction.
2. **Hole-removal perturbation (`S ⊆ I`)**: nonnegativity and explicit `m * D * M² * A_sum^(m - 2)`
   upper bounds on `ordConv I m a s - ordConv S m a s`, plus the exact bridge from
   `ordConv (Finset.Ico A₀ (A₀ + m_bins * h))` to `discreteConv`.
3. **Elementary `cardinalBSpline` properties (`r ∈ {2, 3, 4}`)**: nonnegativity, compact support
   `[0, r]`, upper bound `≤ 1`, and global 1-Lipschitz continuity.
-/

@[expose] public section

open scoped Nat BigOperators
open Finset Erdos390Stage4ShellsCore

namespace Erdos390Stage4ShellsBin

/-! ### Section 1: Sorted-to-Ordered Multiplicity Identity (Zero Diagonal Error) -/

/-- All ordered lists that are permutations of `l` (subset of `listsOfLen l.toFinset l.length`). -/
def permClass (l : List ℕ) : Finset (List ℕ) :=
  (listsOfLen l.toFinset l.length).filter (fun l' => l'.Perm l)

lemma mem_permClass {l l' : List ℕ} : l' ∈ permClass l ↔ l'.Perm l := by
  unfold permClass
  simp only [Finset.mem_filter, mem_listsOfLen, List.mem_toFinset]
  constructor
  · exact fun h => h.2
  · intro hperm
    exact ⟨⟨hperm.length_eq, fun s hs => hperm.mem_iff.mp hs⟩, hperm⟩

/-- Normalized permutation multiplicity `|permClass l| / (l.length)! ∈ (0, 1]`. -/
noncomputable def permWeight (l : List ℕ) : ℝ :=
  ((permClass l).card : ℝ) / ((l.length.factorial : ℕ) : ℝ)

lemma permClass_card_pos (l : List ℕ) : 0 < (permClass l).card :=
  Finset.card_pos.mpr ⟨l, mem_permClass.mpr (List.Perm.refl l)⟩

lemma permClass_card_le_factorial (l : List ℕ) : (permClass l).card ≤ l.length.factorial := by
  induction l with
  | nil =>
    have hsub : permClass [] ⊆ ({[]} : Finset (List ℕ)) := by
      intro l' hl'
      rw [Finset.mem_singleton]
      exact (List.Perm.nil_eq (mem_permClass.mp hl').symm).symm
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | cons a tl ih =>
    let ins : ℕ → List ℕ → List ℕ := fun i tl' => tl'.take i ++ a :: tl'.drop i
    have hsub : permClass (a :: tl) ⊆
        (Finset.range (tl.length + 1)).biUnion fun i => (permClass tl).image (ins i) := by
      intro l' hl'
      have hperm : l'.Perm (a :: tl) := mem_permClass.mp hl'
      have ha : a ∈ l' := hperm.mem_iff.mpr (by simp)
      rcases List.append_of_mem ha with ⟨u, v, rfl⟩
      have hperm_tl : (u ++ v).Perm tl := by
        have h1 : (a :: (u ++ v)).Perm (u ++ a :: v) := List.perm_middle.symm
        exact (List.perm_cons a).mp (h1.trans hperm)
      have hulen : u.length < tl.length + 1 := by
        have hlen := hperm_tl.length_eq
        simp only [List.length_append] at hlen
        omega
      refine Finset.mem_biUnion.mpr ⟨u.length, Finset.mem_range.mpr hulen, ?_⟩
      refine Finset.mem_image.mpr ⟨u ++ v, mem_permClass.mpr hperm_tl, ?_⟩
      simp only [ins, List.take_left, List.drop_left]
    calc (permClass (a :: tl)).card
        ≤ ((Finset.range (tl.length + 1)).biUnion fun i => (permClass tl).image (ins i)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ Finset.range (tl.length + 1), ((permClass tl).image (ins i)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (tl.length + 1), (permClass tl).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = (tl.length + 1) * (permClass tl).card := by simp
      _ ≤ (tl.length + 1) * tl.length.factorial := Nat.mul_le_mul_left _ ih
      _ = (a :: tl).length.factorial := by simp [Nat.factorial_succ]

theorem permWeight_pos (l : List ℕ) : 0 < permWeight l := by
  unfold permWeight
  exact div_pos (Nat.cast_pos.mpr (permClass_card_pos l))
    (Nat.cast_pos.mpr (Nat.factorial_pos l.length))

theorem permWeight_le_one (l : List ℕ) : permWeight l ≤ 1 := by
  unfold permWeight
  rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos l.length))]
  exact_mod_cast permClass_card_le_factorial l

/-- Sorted (nondecreasing) lists of length `m` in `S` with sum `s`. -/
def sortedLists (S : Finset ℕ) (m s : ℕ) : Finset (List ℕ) :=
  (listsOfLen S m).filter (fun l => l.Pairwise (· ≤ ·) ∧ l.sum = s)

/-- Ordered lists of length `m` in `S` with sum `s`. -/
def ordLists (S : Finset ℕ) (m s : ℕ) : Finset (List ℕ) :=
  (listsOfLen S m).filter (fun l => l.sum = s)

/-- Ordered `m`-fold discrete convolution of `a` over `S` at target sum `s`. -/
def ordConv (S : Finset ℕ) (m : ℕ) (a : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ l ∈ ordLists S m s, (l.map a).prod

lemma ordLists_eq_biUnion_permClass (S : Finset ℕ) (m s : ℕ) :
    ordLists S m s = (sortedLists S m s).biUnion permClass := by
  ext l'
  simp only [ordLists, sortedLists, Finset.mem_filter, Finset.mem_biUnion, mem_listsOfLen,
    mem_permClass]
  constructor
  · rintro ⟨⟨hlen, hmem⟩, hsum⟩
    let l := l'.mergeSort (· ≤ ·)
    have hperm : l.Perm l' := List.mergeSort_perm l' (· ≤ ·)
    have hpw : l.Pairwise (· ≤ ·) := by
      have h := List.pairwise_mergeSort (le := fun x y : ℕ => decide (x ≤ y))
        (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l'
      exact h.imp (fun {a b} hab => by simpa using hab)
    refine ⟨l, ⟨⟨hperm.length_eq.trans hlen, fun x hx => hmem x (hperm.mem_iff.mp hx)⟩,
      hpw, hperm.sum_eq.trans hsum⟩, hperm.symm⟩
  · rintro ⟨l, ⟨⟨hlen, hmem⟩, _, hsum⟩, hperm⟩
    exact ⟨⟨hperm.length_eq.trans hlen, fun x hx => hmem x (hperm.mem_iff.mp hx)⟩,
      hperm.sum_eq.trans hsum⟩

/-- Master sorted-to-ordered identity for any permutation-invariant function `f : List ℕ → ℝ`. -/
theorem sum_sortedLists_permWeight_mul (S : Finset ℕ) (m s : ℕ) (f : List ℕ → ℝ)
    (hinv : ∀ l₁ l₂, l₁.Perm l₂ → f l₁ = f l₂) :
    ∑ l ∈ sortedLists S m s, permWeight l * f l =
      (1 / ((m.factorial : ℕ) : ℝ)) * ∑ l ∈ ordLists S m s, f l := by
  rw [ordLists_eq_biUnion_permClass, Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlen : l.length = m := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
    have hconst : ∑ l' ∈ permClass l, f l' = ((permClass l).card : ℝ) * f l := by
      calc ∑ l' ∈ permClass l, f l'
          = ∑ _l' ∈ permClass l, f l :=
            Finset.sum_congr rfl fun l' hl' => hinv l' l (mem_permClass.mp hl')
        _ = ((permClass l).card : ℝ) * f l := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, permWeight, hlen]
    ring
  · intro l₁ hl₁ l₂ hl₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l' h1 h2
    have hperm : l₁.Perm l₂ := (mem_permClass.mp h1).symm.trans (mem_permClass.mp h2)
    have hpw₁ : l₁.Pairwise (· ≤ ·) := (Finset.mem_filter.mp hl₁).2.1
    have hpw₂ : l₂.Pairwise (· ≤ ·) := (Finset.mem_filter.mp hl₂).2.1
    have heq : l₁ = l₂ :=
      hperm.eq_of_pairwise (fun _ _ _ _ hle1 hle2 => le_antisymm hle1 hle2) hpw₁ hpw₂
    exact hne heq

lemma ordConv_zero (S : Finset ℕ) (a : ℕ → ℝ) (s : ℕ) :
    ordConv S 0 a s = if s = 0 then 1 else 0 := by
  unfold ordConv ordLists listsOfLen
  by_cases hs : s = 0
  · subst hs; simp [Finset.filter_singleton]
  · simp [hs, Ne.symm hs, Finset.filter_singleton]

private lemma ordLists_succ_eq_biUnion (S : Finset ℕ) (m s : ℕ) :
    ordLists S (m + 1) s =
      (S.filter (· ≤ s)).biUnion fun x => (ordLists S m (s - x)).image (x :: ·) := by
  ext l
  simp only [ordLists, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, mem_listsOfLen]
  constructor
  · rintro ⟨⟨hlen, hmem⟩, hsum⟩
    cases l with
    | nil => simp at hlen
    | cons x tl =>
      simp only [List.sum_cons] at hsum
      refine ⟨x, ⟨hmem x (by simp), by omega⟩, tl,
        ⟨⟨by simpa using hlen, fun y hy => hmem y (by simp [hy])⟩, by omega⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxs⟩, tl, ⟨⟨hlen, hmem⟩, hsum⟩, rfl⟩
    refine ⟨⟨by simp [hlen], fun y hy => ?_⟩, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact hmem y hy'
    · simp only [List.sum_cons]; omega

private lemma sum_ordLists_succ (S : Finset ℕ) (m s : ℕ) (g : List ℕ → ℝ) :
    ∑ l ∈ ordLists S (m + 1) s, g l =
      ∑ x ∈ S.filter (· ≤ s), ∑ tl ∈ ordLists S m (s - x), g (x :: tl) := by
  rw [ordLists_succ_eq_biUnion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    exact Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)
  · intro x₁ _ x₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
    exact hne (List.cons.inj heq).1.symm

lemma ordConv_succ (S : Finset ℕ) (m : ℕ) (a : ℕ → ℝ) (s : ℕ) :
    ordConv S (m + 1) a s = ∑ x ∈ S.filter (· ≤ s), a x * ordConv S m a (s - x) := by
  unfold ordConv
  rw [sum_ordLists_succ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun tl _ => by simp

lemma ordConv_one (S : Finset ℕ) (a : ℕ → ℝ) (s : ℕ) :
    ordConv S 1 a s = if s ∈ S then a s else 0 := by
  rw [ordConv_succ]
  simp only [ordConv_zero, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ S
  · rw [ite_eq_left hs]
    have hmem : s ∈ S.filter (· ≤ s) := Finset.mem_filter.mpr ⟨hs, le_refl s⟩
    rw [Finset.sum_eq_single s]
    · simp
    · intro x hx hne
      have hle : x ≤ s := (Finset.mem_filter.mp hx).2
      rw [ite_eq_right (by omega)]
    · intro hnm; exact (hnm hmem).elim
  · rw [ite_eq_right hs]
    refine Finset.sum_eq_zero fun x hx => ?_
    have ⟨hxS, hle⟩ := Finset.mem_filter.mp hx
    have hne : x ≠ s := fun heq => hs (heq ▸ hxS)
    rw [ite_eq_right (by omega)]

private lemma sum_ordLists_moment1 (S : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℝ)
    {k : ℕ} (hk : k ∈ S) (s : ℕ) :
    ∑ l ∈ ordLists S m s, (l.count k : ℝ) * (l.map a).prod =
      if k ≤ s then (m : ℝ) * a k * ordConv S (m - 1) a (s - k) else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  clear hm
  induction n generalizing s with
  | zero =>
    rw [sum_ordLists_succ]
    simp only [Nat.succ_eq_add_one, zero_add, Nat.sub_self, Nat.cast_one, one_mul, ordConv_zero]
    have hterm : ∀ x ∈ S.filter (· ≤ s),
        ∑ tl ∈ ordLists S 0 (s - x), (((x :: tl).count k : ℕ) : ℝ) * (((x :: tl).map a).prod) =
          if x = k ∧ s - x = 0 then a k else 0 := by
      intro x _
      unfold ordLists listsOfLen
      by_cases h0 : s - x = 0
      · simp only [h0, Finset.filter_singleton, List.sum_nil, ite_true, Finset.sum_singleton,
          List.count_cons, List.count_nil, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, zero_add, beq_iff_eq]
        by_cases hxk : x = k
        · subst hxk; simp
        · simp [hxk]
      · rw [Finset.filter_singleton, List.sum_nil, ite_eq_right (Ne.symm h0), Finset.sum_empty,
          ite_eq_right (fun h => h0 h.2)]
    rw [Finset.sum_congr rfl hterm]
    by_cases hks : k ≤ s
    · rw [ite_eq_left hks]
      by_cases hsk : s - k = 0
      · rw [ite_eq_left hsk, mul_one]
        have hmem : k ∈ S.filter (· ≤ s) := Finset.mem_filter.mpr ⟨hk, hks⟩
        rw [Finset.sum_eq_single k]
        · simp [hsk]
        · intro x _ hne; simp [hne]
        · intro hnm; exact (hnm hmem).elim
      · rw [ite_eq_right hsk, mul_zero]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxk : x = k
        · subst hxk; simp [hsk]
        · simp [hxk]
    · rw [ite_eq_right hks]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxs : x ≤ s := (Finset.mem_filter.mp hx).2
      have hne : x ≠ k := by omega
      simp [hne]
  | succ n ih =>
    rw [sum_ordLists_succ]
    have hsplit : ∀ x ∈ S.filter (· ≤ s),
        ∑ tl ∈ ordLists S (n + 1) (s - x),
          (((x :: tl).count k : ℕ) : ℝ) * (((x :: tl).map a).prod) =
        (if x = k then a k * ordConv S (n + 1) a (s - k) else 0) +
        a x * ∑ tl ∈ ordLists S (n + 1) (s - x), (tl.count k : ℝ) * (tl.map a).prod := by
      intro x _
      have hbody : ∀ tl ∈ ordLists S (n + 1) (s - x),
          (((x :: tl).count k : ℕ) : ℝ) * (((x :: tl).map a).prod) =
          (if x = k then a k * (tl.map a).prod else 0) +
          a x * ((tl.count k : ℝ) * (tl.map a).prod) := by
        intro tl _
        simp only [List.count_cons, List.map_cons, List.prod_cons, beq_iff_eq]
        by_cases hxk : x = k
        · subst hxk; simp; ring
        · simp [hxk]; ring
      rw [Finset.sum_congr rfl hbody, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      by_cases hxk : x = k
      · subst hxk; simp only [ite_true, ← Finset.mul_sum]; rfl
      · simp [hxk]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hpart1 : ∑ x ∈ S.filter (· ≤ s), (if x = k then a k * ordConv S (n + 1) a (s - k) else 0) =
        if k ≤ s then a k * ordConv S (n + 1) a (s - k) else 0 := by
      by_cases hks : k ≤ s
      · rw [ite_eq_left hks, Finset.sum_eq_single k]
        · simp
        · intro x _ hne; simp [hne]
        · intro hnm; exact (hnm (Finset.mem_filter.mpr ⟨hk, hks⟩)).elim
      · rw [ite_eq_right hks]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxs : x ≤ s := (Finset.mem_filter.mp hx).2
        simp [show x ≠ k by omega]
    have hpart2 : ∑ x ∈ S.filter (· ≤ s),
          a x * ∑ tl ∈ ordLists S (n + 1) (s - x), (tl.count k : ℝ) * (tl.map a).prod =
        if k ≤ s then ((n + 1 : ℕ) : ℝ) * a k * ordConv S (n + 1) a (s - k) else 0 := by
      have hrew : ∀ x ∈ S.filter (· ≤ s),
          a x * ∑ tl ∈ ordLists S (n + 1) (s - x), (tl.count k : ℝ) * (tl.map a).prod =
          if k ≤ s - x then ((n + 1 : ℕ) : ℝ) * a k * (a x * ordConv S n a (s - x - k)) else 0 := by
        intro x _
        rw [ih (s - x)]
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hrew]
      by_cases hks : k ≤ s
      · rw [ite_eq_left hks, ordConv_succ, Finset.mul_sum]
        rw [← Finset.sum_filter]
        have hfilt : (S.filter (· ≤ s)).filter (fun x => k ≤ s - x) = S.filter (· ≤ s - k) := by
          ext x
          simp only [Finset.mem_filter, and_assoc]
          exact and_congr_right fun _ => by omega
        rw [hfilt]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Nat.sub_right_comm]
      · rw [ite_eq_right hks]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxs : x ≤ s := (Finset.mem_filter.mp hx).2
        rw [ite_eq_right (by omega)]
    rw [hpart1, hpart2]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    by_cases hks : k ≤ s
    · rw [ite_eq_left hks, ite_eq_left hks, ite_eq_left hks]; push_cast; ring
    · rw [ite_eq_right hks, ite_eq_right hks, ite_eq_right hks, add_zero]

private lemma sum_ordLists_moment2_offdiag (S : Finset ℕ) (m : ℕ) (hm : 2 ≤ m) (a : ℕ → ℝ)
    {k j : ℕ} (hk : k ∈ S) (hj : j ∈ S) (hkj : k ≠ j) (s : ℕ) :
    ∑ l ∈ ordLists S m s, (l.count k : ℝ) * (l.count j : ℝ) * (l.map a).prod =
      if k + j ≤ s then ((m : ℝ) * ((m : ℝ) - 1)) * a k * a j * ordConv S (m - 2) a (s - k - j)
      else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction n generalizing s with
  | zero =>
    -- `m = 2`: `ordLists S 2 s` splits by head `x` and tail `tl` of length `1`.
    change ∑ l ∈ ordLists S (1 + 1) s, (l.count k : ℝ) * (l.count j : ℝ) * (l.map a).prod = _
    rw [sum_ordLists_succ]
    have hsplit : ∀ x ∈ S.filter (· ≤ s),
        ∑ tl ∈ ordLists S 1 (s - x),
          (((x :: tl).count k : ℕ) : ℝ) * (((x :: tl).count j : ℕ) : ℝ) *
            (((x :: tl).map a).prod) =
        (if x = k then a k * ∑ tl ∈ ordLists S 1 (s - k), (tl.count j : ℝ) * (tl.map a).prod else 0) +
        (if x = j then a j * ∑ tl ∈ ordLists S 1 (s - j), (tl.count k : ℝ) * (tl.map a).prod else 0) := by
      intro x _
      have hbody : ∀ tl ∈ ordLists S 1 (s - x),
          (((x :: tl).count k : ℕ) : ℝ) * (((x :: tl).count j : ℕ) : ℝ) *
            (((x :: tl).map a).prod) =
          (if x = k then a k * ((tl.count j : ℝ) * (tl.map a).prod) else 0) +
          (if x = j then a j * ((tl.count k : ℝ) * (tl.map a).prod) else 0) := by
        intro tl htl
        have hlen : tl.length = 1 := (mem_listsOfLen.mp (Finset.mem_filter.mp htl).1).1
        have hprod0 : (tl.count k : ℝ) * (tl.count j : ℝ) = 0 := by
          rcases List.length_eq_one_iff.mp hlen with ⟨y, rfl⟩
          simp only [List.count_cons, List.count_nil, zero_add, beq_iff_eq]
          by_cases hyk : y = k
          · subst hyk; simp [hkj]
          · simp [hyk]
        simp only [List.count_cons, List.map_cons, List.prod_cons, beq_iff_eq]
        by_cases hxk : x = k
        · subst hxk
          simp only [ite_true, ite_eq_right hkj, Nat.cast_add, Nat.cast_one, add_zero]
          calc ((tl.count x : ℝ) + 1) * (tl.count j : ℝ) * (a x * (tl.map a).prod)
              = a x * (tl.map a).prod * ((tl.count x : ℝ) * (tl.count j : ℝ)) +
                a x * ((tl.count j : ℝ) * (tl.map a).prod) := by ring
            _ = a x * ((tl.count j : ℝ) * (tl.map a).prod) := by rw [hprod0]; ring
        · by_cases hxj : x = j
          · subst hxj
            simp only [ite_true, ite_eq_right hkj.symm, Nat.cast_add, Nat.cast_one, add_zero, zero_add]
            calc (tl.count k : ℝ) * ((tl.count x : ℝ) + 1) * (a x * (tl.map a).prod)
                = a x * (tl.map a).prod * ((tl.count k : ℝ) * (tl.count x : ℝ)) +
                  a x * ((tl.count k : ℝ) * (tl.map a).prod) := by ring
              _ = a x * ((tl.count k : ℝ) * (tl.map a).prod) := by rw [hprod0]; ring
          · simp only [ite_eq_right hxk, ite_eq_right hxj, add_zero]
            calc (tl.count k : ℝ) * (tl.count j : ℝ) * (a x * (tl.map a).prod)
                = a x * (tl.map a).prod * ((tl.count k : ℝ) * (tl.count j : ℝ)) := by ring
              _ = 0 := by rw [hprod0]; ring
      rw [Finset.sum_congr rfl hbody, Finset.sum_add_distrib]
      congr 1
      · by_cases hxk : x = k
        · subst hxk; simp [Finset.mul_sum]
        · simp [hxk]
      · by_cases hxj : x = j
        · subst hxj; simp [Finset.mul_sum]
        · simp [hxj]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hp1 : ∑ x ∈ S.filter (· ≤ s),
          (if x = k then a k * ∑ tl ∈ ordLists S 1 (s - k), (tl.count j : ℝ) * (tl.map a).prod else 0) =
        if k + j ≤ s then a k * a j * ordConv S 0 a (s - k - j) else 0 := by
      by_cases hks : k ≤ s
      · rw [Finset.sum_eq_single k]
        · rw [ite_eq_left rfl, sum_ordLists_moment1 S 1 (le_refl 1) a hj (s - k)]
          simp only [Nat.cast_one, one_mul, Nat.sub_self]
          by_cases hkj_le : k + j ≤ s
          · rw [ite_eq_left (by omega), ite_eq_left hkj_le]; ring
          · rw [ite_eq_right (by omega), ite_eq_right hkj_le, mul_zero]
        · intro x _ hne; simp [hne]
        · intro hnm; exact (hnm (Finset.mem_filter.mpr ⟨hk, hks⟩)).elim
      · rw [ite_eq_right (by omega)]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxs : x ≤ s := (Finset.mem_filter.mp hx).2
        simp [show x ≠ k by omega]
    have hp2 : ∑ x ∈ S.filter (· ≤ s),
          (if x = j then a j * ∑ tl ∈ ordLists S 1 (s - j), (tl.count k : ℝ) * (tl.map a).prod else 0) =
        if k + j ≤ s then a k * a j * ordConv S 0 a (s - k - j) else 0 := by
      by_cases hjs : j ≤ s
      · rw [Finset.sum_eq_single j]
        · rw [ite_eq_left rfl, sum_ordLists_moment1 S 1 (le_refl 1) a hk (s - j)]
          simp only [Nat.cast_one, one_mul, Nat.sub_self]
          by_cases hkj_le : k + j ≤ s
          · have hsub : s - j - k = s - k - j := by omega
            rw [ite_eq_left (by omega), ite_eq_left hkj_le, hsub]; ring
          · rw [ite_eq_right (by omega), ite_eq_right hkj_le, mul_zero]
        · intro x _ hne; simp [hne]
        · intro hnm; exact (hnm (Finset.mem_filter.mpr ⟨hj, hjs⟩)).elim
      · rw [ite_eq_right (by omega)]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxs : x ≤ s := (Finset.mem_filter.mp hx).2
        simp [show x ≠ j by omega]
    rw [hp1, hp2]
    by_cases hkj_le : k + j ≤ s
    · rw [ite_eq_left hkj_le, ite_eq_left hkj_le]
      simp only [zero_add, Nat.sub_self, Nat.cast_ofNat]
      ring
    · rw [ite_eq_right hkj_le, ite_eq_right hkj_le, add_zero]
  | succ n ih =>
    have hsucc : n + 1 + 2 = (n + 2) + 1 := by omega
    rw [hsucc, sum_ordLists_succ]
    have hsplit : ∀ x ∈ S.filter (· ≤ s),
        ∑ tl ∈ ordLists S (n + 2) (s - x),
          (((x :: tl).count k : ℕ) : ℝ) * (((x :: tl).count j : ℕ) : ℝ) *
            (((x :: tl).map a).prod) =
        ((if x = k then a k * ∑ tl ∈ ordLists S (n + 2) (s - k), (tl.count j : ℝ) * (tl.map a).prod else 0) +
         (if x = j then a j * ∑ tl ∈ ordLists S (n + 2) (s - j), (tl.count k : ℝ) * (tl.map a).prod else 0)) +
        a x * ∑ tl ∈ ordLists S (n + 2) (s - x), (tl.count k : ℝ) * (tl.count j : ℝ) * (tl.map a).prod := by
      intro x _
      have hbody : ∀ tl ∈ ordLists S (n + 2) (s - x),
          (((x :: tl).count k : ℕ) : ℝ) * (((x :: tl).count j : ℕ) : ℝ) *
            (((x :: tl).map a).prod) =
          ((if x = k then a k * ((tl.count j : ℝ) * (tl.map a).prod) else 0) +
           (if x = j then a j * ((tl.count k : ℝ) * (tl.map a).prod) else 0)) +
          a x * ((tl.count k : ℝ) * (tl.count j : ℝ) * (tl.map a).prod) := by
        intro tl _
        simp only [List.count_cons, List.map_cons, List.prod_cons, beq_iff_eq]
        by_cases hxk : x = k
        · subst hxk; simp [hkj]; ring
        · by_cases hxj : x = j
          · subst hxj; simp [hkj.symm]; ring
          · simp [hxk, hxj]; ring
      rw [Finset.sum_congr rfl hbody, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      congr 1
      congr 1
      · by_cases hxk : x = k
        · subst hxk; simp [Finset.mul_sum]
        · simp [hxk]
      · by_cases hxj : x = j
        · subst hxj; simp [Finset.mul_sum]
        · simp [hxj]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hp1 : ∑ x ∈ S.filter (· ≤ s),
          (if x = k then a k * ∑ tl ∈ ordLists S (n + 2) (s - k), (tl.count j : ℝ) * (tl.map a).prod else 0) =
        if k + j ≤ s then ((n + 2 : ℕ) : ℝ) * a k * a j * ordConv S (n + 1) a (s - k - j) else 0 := by
      by_cases hks : k ≤ s
      · rw [Finset.sum_eq_single k]
        · rw [ite_eq_left rfl, sum_ordLists_moment1 S (n + 2) (by omega) a hj (s - k)]
          have hsub1 : n + 2 - 1 = n + 1 := by omega
          rw [hsub1]
          by_cases hkj_le : k + j ≤ s
          · rw [ite_eq_left (by omega), ite_eq_left hkj_le]; ring
          · rw [ite_eq_right (by omega), ite_eq_right hkj_le, mul_zero]
        · intro x _ hne; simp [hne]
        · intro hnm; exact (hnm (Finset.mem_filter.mpr ⟨hk, hks⟩)).elim
      · rw [ite_eq_right (by omega)]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxs : x ≤ s := (Finset.mem_filter.mp hx).2
        simp [show x ≠ k by omega]
    have hp2 : ∑ x ∈ S.filter (· ≤ s),
          (if x = j then a j * ∑ tl ∈ ordLists S (n + 2) (s - j), (tl.count k : ℝ) * (tl.map a).prod else 0) =
        if k + j ≤ s then ((n + 2 : ℕ) : ℝ) * a k * a j * ordConv S (n + 1) a (s - k - j) else 0 := by
      by_cases hjs : j ≤ s
      · rw [Finset.sum_eq_single j]
        · rw [ite_eq_left rfl, sum_ordLists_moment1 S (n + 2) (by omega) a hk (s - j)]
          have hsub1 : n + 2 - 1 = n + 1 := by omega
          rw [hsub1]
          by_cases hkj_le : k + j ≤ s
          · have hsub : s - j - k = s - k - j := by omega
            rw [ite_eq_left (by omega), ite_eq_left hkj_le, hsub]; ring
          · rw [ite_eq_right (by omega), ite_eq_right hkj_le, mul_zero]
        · intro x _ hne; simp [hne]
        · intro hnm; exact (hnm (Finset.mem_filter.mpr ⟨hj, hjs⟩)).elim
      · rw [ite_eq_right (by omega)]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxs : x ≤ s := (Finset.mem_filter.mp hx).2
        simp [show x ≠ j by omega]
    have hp3 : ∑ x ∈ S.filter (· ≤ s),
          a x * ∑ tl ∈ ordLists S (n + 2) (s - x), (tl.count k : ℝ) * (tl.count j : ℝ) * (tl.map a).prod =
        if k + j ≤ s then
          (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * a k * a j *
            ordConv S (n + 1) a (s - k - j)
        else 0 := by
      have hrew : ∀ x ∈ S.filter (· ≤ s),
          a x * ∑ tl ∈ ordLists S (n + 2) (s - x),
            (tl.count k : ℝ) * (tl.count j : ℝ) * (tl.map a).prod =
          if k + j ≤ s - x then
            (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * a k * a j *
              (a x * ordConv S n a (s - x - k - j))
          else 0 := by
        intro x _
        rw [ih (s - x)]
        have hsub2 : n + 2 - 2 = n := by omega
        rw [hsub2]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hrew]
      by_cases hkj_le : k + j ≤ s
      · rw [ite_eq_left hkj_le, ordConv_succ, Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (S.filter (· ≤ s)).filter (fun x => k + j ≤ s - x) =
            S.filter (· ≤ s - k - j) := by
          ext x
          simp only [Finset.mem_filter, and_assoc]
          exact and_congr_right fun _ => by omega
        rw [hfilt]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Nat.sub_right_comm s x k, Nat.sub_right_comm (s - k) x j]
      · rw [ite_eq_right hkj_le]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxs : x ≤ s := (Finset.mem_filter.mp hx).2
        rw [ite_eq_right (by omega)]
    rw [hp1, hp2, hp3]
    have hsub2 : n + 2 + 1 - 2 = n + 1 := by omega
    rw [hsub2]
    by_cases hkj_le : k + j ≤ s
    · simp only [ite_eq_left hkj_le]
      push_cast; ring
    · simp only [ite_eq_right hkj_le, add_zero]

private lemma sum_ordLists_falling2 (S : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℝ)
    {k : ℕ} (hk : k ∈ S) (s : ℕ) :
    ∑ l ∈ ordLists S m s, (l.count k : ℝ) * ((l.count k : ℝ) - 1) * (l.map a).prod =
      if 2 ≤ m ∧ 2 * k ≤ s then
        ((m : ℝ) * ((m : ℝ) - 1)) * (a k) ^ 2 * ordConv S (m - 2) a (s - 2 * k)
      else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  clear hm
  induction n generalizing s with
  | zero =>
    have hfalse : ¬ (2 ≤ Nat.succ 0 ∧ 2 * k ≤ s) := by omega
    rw [ite_eq_right hfalse]
    refine Finset.sum_eq_zero fun l hl => ?_
    have hlen : l.length = 1 := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).1
    rcases List.length_eq_one_iff.mp hlen with ⟨y, rfl⟩
    simp only [List.count_cons, List.count_nil, zero_add, beq_iff_eq]
    by_cases hyk : y = k
    · subst hyk; simp
    · simp [hyk]
  | succ n ih =>
    have hsucc : Nat.succ (Nat.succ n) = (n + 1) + 1 := rfl
    rw [hsucc, sum_ordLists_succ]
    have hsplit : ∀ x ∈ S.filter (· ≤ s),
        ∑ tl ∈ ordLists S (n + 1) (s - x),
          (((x :: tl).count k : ℕ) : ℝ) * ((((x :: tl).count k : ℕ) : ℝ) - 1) *
            (((x :: tl).map a).prod) =
        (if x = k then 2 * a k * ∑ tl ∈ ordLists S (n + 1) (s - k), (tl.count k : ℝ) * (tl.map a).prod else 0) +
        a x * ∑ tl ∈ ordLists S (n + 1) (s - x),
          (tl.count k : ℝ) * ((tl.count k : ℝ) - 1) * (tl.map a).prod := by
      intro x _
      have hbody : ∀ tl ∈ ordLists S (n + 1) (s - x),
          (((x :: tl).count k : ℕ) : ℝ) * ((((x :: tl).count k : ℕ) : ℝ) - 1) *
            (((x :: tl).map a).prod) =
          (if x = k then 2 * a k * ((tl.count k : ℝ) * (tl.map a).prod) else 0) +
          a x * ((tl.count k : ℝ) * ((tl.count k : ℝ) - 1) * (tl.map a).prod) := by
        intro tl _
        simp only [List.count_cons, List.map_cons, List.prod_cons, beq_iff_eq]
        by_cases hxk : x = k
        · subst hxk; simp; ring
        · simp [hxk]; ring
      rw [Finset.sum_congr rfl hbody, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      by_cases hxk : x = k
      · subst hxk; simp [Finset.mul_sum]
      · simp [hxk]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hp1 : ∑ x ∈ S.filter (· ≤ s),
          (if x = k then 2 * a k * ∑ tl ∈ ordLists S (n + 1) (s - k), (tl.count k : ℝ) * (tl.map a).prod else 0) =
        if 2 * k ≤ s then 2 * ((n + 1 : ℕ) : ℝ) * (a k) ^ 2 * ordConv S n a (s - 2 * k) else 0 := by
      by_cases hks : k ≤ s
      · rw [Finset.sum_eq_single k]
        · rw [ite_eq_left rfl, sum_ordLists_moment1 S (n + 1) (by omega) a hk (s - k)]
          simp only [Nat.add_sub_cancel]
          by_cases h2k : 2 * k ≤ s
          · have hsub : s - k - k = s - 2 * k := by omega
            rw [ite_eq_left (by omega), ite_eq_left h2k, hsub]; ring
          · rw [ite_eq_right (by omega), ite_eq_right h2k, mul_zero]
        · intro x _ hne; simp [hne]
        · intro hnm; exact (hnm (Finset.mem_filter.mpr ⟨hk, hks⟩)).elim
      · rw [ite_eq_right (by omega)]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxs : x ≤ s := (Finset.mem_filter.mp hx).2
        simp [show x ≠ k by omega]
    have hp2 : ∑ x ∈ S.filter (· ≤ s),
          a x * ∑ tl ∈ ordLists S (n + 1) (s - x),
            (tl.count k : ℝ) * ((tl.count k : ℝ) - 1) * (tl.map a).prod =
        if 2 * k ≤ s then
          (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) * (a k) ^ 2 *
            ordConv S n a (s - 2 * k)
        else 0 := by
      cases n with
      | zero =>
        have hzero : ∀ x ∈ S.filter (· ≤ s),
            a x * ∑ tl ∈ ordLists S 1 (s - x),
              (tl.count k : ℝ) * ((tl.count k : ℝ) - 1) * (tl.map a).prod = 0 := by
          intro x _
          rw [ih (s - x)]
          have hfalse : ¬ (2 ≤ Nat.succ 0 ∧ 2 * k ≤ s - x) := by omega
          rw [ite_eq_right hfalse, mul_zero]
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
        split_ifs <;> norm_num
      | succ n' =>
        have hrew : ∀ x ∈ S.filter (· ≤ s),
            a x * ∑ tl ∈ ordLists S (n' + 2) (s - x),
              (tl.count k : ℝ) * ((tl.count k : ℝ) - 1) * (tl.map a).prod =
            if 2 * k ≤ s - x then
              (((n' + 2 : ℕ) : ℝ) * (((n' + 2 : ℕ) : ℝ) - 1)) * (a k) ^ 2 *
                (a x * ordConv S n' a (s - x - 2 * k))
            else 0 := by
          intro x _
          have hih := ih (s - x)
          change a x * ∑ tl ∈ ordLists S (Nat.succ (Nat.succ n')) (s - x),
            (tl.count k : ℝ) * ((tl.count k : ℝ) - 1) * (tl.map a).prod = _
          rw [hih]
          have h2le : 2 ≤ Nat.succ (Nat.succ n') := by omega
          have hsub : Nat.succ (Nat.succ n') - 2 = n' := by omega
          rw [hsub]
          by_cases h2k : 2 * k ≤ s - x
          · rw [ite_eq_left ⟨h2le, h2k⟩, ite_eq_left h2k]; push_cast; ring
          · rw [ite_eq_right (fun h => h2k h.2), ite_eq_right h2k, mul_zero]
        rw [Finset.sum_congr rfl hrew]
        by_cases h2k : 2 * k ≤ s
        · rw [ite_eq_left h2k, ordConv_succ, Finset.mul_sum, ← Finset.sum_filter]
          have hfilt : (S.filter (· ≤ s)).filter (fun x => 2 * k ≤ s - x) =
              S.filter (· ≤ s - 2 * k) := by
            ext x
            simp only [Finset.mem_filter, and_assoc]
            exact and_congr_right fun _ => by omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Nat.sub_right_comm]
        · rw [ite_eq_right h2k]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxs : x ≤ s := (Finset.mem_filter.mp hx).2
          rw [ite_eq_right (by omega)]
    rw [hp1, hp2]
    have h2le : 2 ≤ n + 1 + 1 := by omega
    have hsub2 : n + 1 + 1 - 2 = n := by omega
    rw [hsub2]
    by_cases h2k : 2 * k ≤ s
    · rw [ite_eq_left h2k, ite_eq_left h2k, ite_eq_left ⟨h2le, h2k⟩]
      push_cast; ring
    · rw [ite_eq_right h2k, ite_eq_right h2k, ite_eq_right (fun h => h2k h.2), add_zero]

/-- 0th moment on `sortedLists`: exact reduction to `(1 / m!) * ordConv S m a s`. -/
theorem sum_sortedLists_moment0 (S : Finset ℕ) (m s : ℕ) (a : ℕ → ℝ) :
    ∑ l ∈ sortedLists S m s, permWeight l * (l.map a).prod =
      (1 / ((m.factorial : ℕ) : ℝ)) * ordConv S m a s := by
  exact sum_sortedLists_permWeight_mul S m s (fun l => (l.map a).prod)
    (fun l₁ l₂ hperm => (hperm.map a).prod_eq)

/-- 1st moment (marginal) on `sortedLists`: exact reduction to `(m / m!) * a k * ordConv S (m-1)`. -/
theorem sum_sortedLists_moment1 (S : Finset ℕ) (m s : ℕ) (hm : 1 ≤ m) (a : ℕ → ℝ)
    {k : ℕ} (hk : k ∈ S) :
    ∑ l ∈ sortedLists S m s, (l.count k : ℝ) * permWeight l * (l.map a).prod =
      if k ≤ s then ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * a k * ordConv S (m - 1) a (s - k)
      else 0 := by
  have hlhs : ∑ l ∈ sortedLists S m s, (l.count k : ℝ) * permWeight l * (l.map a).prod =
      ∑ l ∈ sortedLists S m s, permWeight l * ((l.count k : ℝ) * (l.map a).prod) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hlhs, sum_sortedLists_permWeight_mul S m s (fun l => (l.count k : ℝ) * (l.map a).prod)
    (fun l₁ l₂ hperm => by rw [hperm.count_eq k, (hperm.map a).prod_eq]),
    sum_ordLists_moment1 S m hm a hk s]
  split_ifs <;> ring

/-- Off-diagonal 2nd moment on `sortedLists` (`k ≠ j`): zero diagonal error. -/
theorem sum_sortedLists_moment2_offdiag (S : Finset ℕ) (m s : ℕ) (hm : 2 ≤ m) (a : ℕ → ℝ)
    {k j : ℕ} (hk : k ∈ S) (hj : j ∈ S) (hkj : k ≠ j) :
    ∑ l ∈ sortedLists S m s, (l.count k : ℝ) * (l.count j : ℝ) * permWeight l * (l.map a).prod =
      if k + j ≤ s then
        (((m : ℝ) * ((m : ℝ) - 1)) / ((m.factorial : ℕ) : ℝ)) * a k * a j *
          ordConv S (m - 2) a (s - k - j)
      else 0 := by
  have hlhs : ∑ l ∈ sortedLists S m s,
        (l.count k : ℝ) * (l.count j : ℝ) * permWeight l * (l.map a).prod =
      ∑ l ∈ sortedLists S m s,
        permWeight l * ((l.count k : ℝ) * (l.count j : ℝ) * (l.map a).prod) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hlhs, sum_sortedLists_permWeight_mul S m s
    (fun l => (l.count k : ℝ) * (l.count j : ℝ) * (l.map a).prod)
    (fun l₁ l₂ hperm => by rw [hperm.count_eq k, hperm.count_eq j, (hperm.map a).prod_eq]),
    sum_ordLists_moment2_offdiag S m hm a hk hj hkj s]
  split_ifs <;> ring

/-- Diagonal 2nd moment on `sortedLists`: exact `1st moment + falling-2nd moment` identity. -/
theorem sum_sortedLists_moment2_diag (S : Finset ℕ) (m s : ℕ) (hm : 1 ≤ m) (a : ℕ → ℝ)
    {k : ℕ} (hk : k ∈ S) :
    ∑ l ∈ sortedLists S m s, ((l.count k : ℝ) ^ 2) * permWeight l * (l.map a).prod =
      (if k ≤ s then ((m : ℝ) / ((m.factorial : ℕ) : ℝ)) * a k * ordConv S (m - 1) a (s - k)
       else 0) +
      (if 2 ≤ m ∧ 2 * k ≤ s then
        (((m : ℝ) * ((m : ℝ) - 1)) / ((m.factorial : ℕ) : ℝ)) * (a k) ^ 2 *
          ordConv S (m - 2) a (s - 2 * k)
       else 0) := by
  have hlhs : ∑ l ∈ sortedLists S m s, ((l.count k : ℝ) ^ 2) * permWeight l * (l.map a).prod =
      (∑ l ∈ sortedLists S m s, (l.count k : ℝ) * permWeight l * (l.map a).prod) +
      (∑ l ∈ sortedLists S m s,
        permWeight l * ((l.count k : ℝ) * ((l.count k : ℝ) - 1) * (l.map a).prod)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hlhs, sum_sortedLists_moment1 S m s hm a hk,
    sum_sortedLists_permWeight_mul S m s
      (fun l => (l.count k : ℝ) * ((l.count k : ℝ) - 1) * (l.map a).prod)
      (fun l₁ l₂ hperm => by rw [hperm.count_eq k, (hperm.map a).prod_eq]),
    sum_ordLists_falling2 S m hm a hk s]
  congr 1
  split_ifs <;> ring

/-! ### Section 2: Hole-Removal Perturbation (`S ⊆ I`) and `discreteConv` Bridge -/

lemma ordConv_nonneg {S : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ x ∈ S, 0 ≤ a x) (m s : ℕ) :
    0 ≤ ordConv S m a s := by
  unfold ordConv
  refine Finset.sum_nonneg fun l hl => ?_
  have hmem := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2
  exact List.prod_nonneg fun y hy => by
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact ha x (hmem x hx)

lemma ordConv_le_M_mul_pow {I : Finset ℕ} {a : ℕ → ℝ} {M : ℝ}
    (ha : ∀ x ∈ I, 0 ≤ a x ∧ a x ≤ M) (hM : 0 ≤ M) {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    ordConv I m a s ≤ M * (∑ x ∈ I, a x) ^ (m - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  clear hm
  induction n generalizing s with
  | zero =>
    rw [ordConv_one]
    simp only [Nat.succ_eq_add_one, zero_add, Nat.sub_self, pow_zero, mul_one]
    split_ifs with hs
    · exact (ha s hs).2
    · exact hM
  | succ n ih =>
    rw [ordConv_succ]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hAsum_nn : 0 ≤ ∑ x ∈ I, a x := Finset.sum_nonneg fun x hx => (ha x hx).1
    calc ∑ x ∈ I.filter (· ≤ s), a x * ordConv I (n + 1) a (s - x)
        ≤ ∑ x ∈ I.filter (· ≤ s), a x * (M * (∑ y ∈ I, a y) ^ n) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxI : x ∈ I := (Finset.mem_filter.mp hx).1
          exact mul_le_mul_of_nonneg_left (by simpa using ih (s - x)) (ha x hxI).1
      _ ≤ ∑ x ∈ I, a x * (M * (∑ y ∈ I, a y) ^ n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun x hx _ => mul_nonneg (ha x hx).1 (mul_nonneg hM (pow_nonneg hAsum_nn n))
      _ = (∑ x ∈ I, a x) * (M * (∑ y ∈ I, a y) ^ n) := (Finset.sum_mul ..).symm
      _ = M * (∑ x ∈ I, a x) ^ (n + 1) := by rw [pow_succ]; ring

/-- Removing holes (`S ⊆ I`) can only decrease `ordConv` when `a ≥ 0` on `I`. -/
theorem ordConv_sub_nonneg {S I : Finset ℕ} (hSI : S ⊆ I) {a : ℕ → ℝ}
    (ha : ∀ x ∈ I, 0 ≤ a x) (m s : ℕ) :
    0 ≤ ordConv I m a s - ordConv S m a s := by
  have hsub : ordLists S m s ⊆ ordLists I m s := by
    intro l hl
    simp only [ordLists, Finset.mem_filter, mem_listsOfLen] at hl ⊢
    exact ⟨⟨hl.1.1, fun x hx => hSI (hl.1.2 x hx)⟩, hl.2⟩
  have hle : ordConv S m a s ≤ ordConv I m a s := by
    unfold ordConv
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun l hl _ => ?_
    have hmem := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2
    exact List.prod_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact ha x (hmem x hx)
  linarith

/-- Hole-removal perturbation at `m = 1`: exact indicator bound `≤ if s ∈ I \ S then M else 0`. -/
theorem ordConv_hole_sub_one {S I : Finset ℕ} (hSI : S ⊆ I) {a : ℕ → ℝ} {M : ℝ}
    (ha : ∀ x ∈ I, 0 ≤ a x ∧ a x ≤ M) (s : ℕ) :
    ordConv I 1 a s - ordConv S 1 a s ≤ if s ∈ I \ S then M else 0 := by
  rw [ordConv_one, ordConv_one]
  by_cases hsI : s ∈ I
  · by_cases hsS : s ∈ S
    · simp [hsI, hsS]
    · rw [ite_eq_left hsI, ite_eq_right hsS, sub_zero, ite_eq_left (Finset.mem_sdiff.mpr ⟨hsI, hsS⟩)]
      exact (ha s hsI).2
  · have hsS : s ∉ S := fun h => hsI (hSI h)
    simp [hsI, hsS]

/-- Hole-removal perturbation at `m = 1`: uniform bound `≤ M`. -/
theorem ordConv_hole_sub_one_le {S I : Finset ℕ} (hSI : S ⊆ I) {a : ℕ → ℝ} {M : ℝ}
    (ha : ∀ x ∈ I, 0 ≤ a x ∧ a x ≤ M) (hM : 0 ≤ M) (s : ℕ) :
    ordConv I 1 a s - ordConv S 1 a s ≤ M := by
  refine le_trans (ordConv_hole_sub_one hSI ha s) ?_
  split_ifs
  · exact le_refl M
  · exact hM

/-- Hole-removal perturbation for all `m ≥ 2`:
`ordConv I m a s - ordConv S m a s ≤ m * D * M² * (∑ x ∈ I, a x)^(m - 2)`. -/
theorem ordConv_hole_sub {S I : Finset ℕ} (hSI : S ⊆ I) {D : ℕ} (hD : (I \ S).card ≤ D)
    {a : ℕ → ℝ} {M : ℝ} (ha : ∀ x ∈ I, 0 ≤ a x ∧ a x ≤ M) (hM : 0 ≤ M)
    {m : ℕ} (hm : 2 ≤ m) (s : ℕ) :
    ordConv I m a s - ordConv S m a s ≤
      (m : ℝ) * (D : ℝ) * M ^ 2 * (∑ x ∈ I, a x) ^ (m - 2) := by
  have ha_nn : ∀ x ∈ I, 0 ≤ a x := fun x hx => (ha x hx).1
  have hAsum_nn : 0 ≤ ∑ x ∈ I, a x := Finset.sum_nonneg ha_nn
  have hD_R : ((I \ S).card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction n generalizing s with
  | zero =>
    -- Base case `m = 2`.
    simp only [zero_add, Nat.sub_self, pow_zero, mul_one, Nat.cast_ofNat]
    rw [ordConv_succ I 1 a s, ordConv_succ S 1 a s]
    have hunion : I.filter (· ≤ s) = (I \ S).filter (· ≤ s) ∪ S.filter (· ≤ s) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxI, hxs⟩
        by_cases hxS : x ∈ S
        · exact Or.inr ⟨hxS, hxs⟩
        · exact Or.inl ⟨⟨hxI, hxS⟩, hxs⟩
      · rintro (⟨⟨hxI, _⟩, hxs⟩ | ⟨hxS, hxs⟩)
        · exact ⟨hxI, hxs⟩
        · exact ⟨hSI hxS, hxs⟩
    have hdisj : Disjoint ((I \ S).filter (· ≤ s)) (S.filter (· ≤ s)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 (Finset.mem_filter.mp hx2).1
    rw [hunion, Finset.sum_union hdisj]
    have hrew : (∑ x ∈ (I \ S).filter (· ≤ s), a x * ordConv I 1 a (s - x)) +
          (∑ x ∈ S.filter (· ≤ s), a x * ordConv I 1 a (s - x)) -
          (∑ x ∈ S.filter (· ≤ s), a x * ordConv S 1 a (s - x)) =
        (∑ x ∈ (I \ S).filter (· ≤ s), a x * ordConv I 1 a (s - x)) +
        (∑ x ∈ S.filter (· ≤ s), a x * (ordConv I 1 a (s - x) - ordConv S 1 a (s - x))) := by
      rw [add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    have hT1 : ∑ x ∈ (I \ S).filter (· ≤ s), a x * ordConv I 1 a (s - x) ≤ (D : ℝ) * M ^ 2 := by
      calc ∑ x ∈ (I \ S).filter (· ≤ s), a x * ordConv I 1 a (s - x)
          ≤ ∑ _x ∈ (I \ S).filter (· ≤ s), M ^ 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxI : x ∈ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
            have h1 : ordConv I 1 a (s - x) ≤ M := by
              simpa using ordConv_le_M_mul_pow ha hM (le_refl 1) (s - x)
            have h2 : a x * ordConv I 1 a (s - x) ≤ M * M :=
              mul_le_mul (ha x hxI).2 h1 (ordConv_nonneg ha_nn 1 (s - x)) hM
            simpa [sq] using h2
        _ = (((I \ S).filter (· ≤ s)).card : ℝ) * M ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * M ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg M)
            have hc : ((I \ S).filter (· ≤ s)).card ≤ (I \ S).card := Finset.card_filter_le _ _
            exact le_trans (by exact_mod_cast hc) hD_R
    have hT2 : ∑ x ∈ S.filter (· ≤ s), a x * (ordConv I 1 a (s - x) - ordConv S 1 a (s - x)) ≤
        (D : ℝ) * M ^ 2 := by
      let B := (S.filter (· ≤ s)).filter (fun x => s - x ∈ I \ S)
      have hle_B : ∑ x ∈ S.filter (· ≤ s),
            a x * (ordConv I 1 a (s - x) - ordConv S 1 a (s - x)) ≤
          ∑ _x ∈ B, M ^ 2 := by
        calc ∑ x ∈ S.filter (· ≤ s), a x * (ordConv I 1 a (s - x) - ordConv S 1 a (s - x))
            ≤ ∑ x ∈ S.filter (· ≤ s), (if s - x ∈ I \ S then M ^ 2 else 0) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hxI : x ∈ I := hSI (Finset.mem_filter.mp hx).1
              have hdiff := ordConv_hole_sub_one hSI ha (s - x)
              have hdiff_nn := ordConv_sub_nonneg hSI ha_nn 1 (s - x)
              split_ifs with hmem
              · rw [ite_eq_left hmem] at hdiff
                have h2 := mul_le_mul (ha x hxI).2 hdiff hdiff_nn hM
                simpa [sq] using h2
              · rw [ite_eq_right hmem] at hdiff
                have h0 : ordConv I 1 a (s - x) - ordConv S 1 a (s - x) = 0 :=
                  le_antisymm hdiff hdiff_nn
                rw [h0, mul_zero]
          _ = ∑ _x ∈ B, M ^ 2 := by rw [← Finset.sum_filter]
      have hcard_B : B.card ≤ (I \ S).card := by
        have himg : B.image (fun x => s - x) ⊆ I \ S := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact (Finset.mem_filter.mp hx).2
        have hinj : Set.InjOn (fun x => s - x) B := by
          intro x₁ hx₁ x₂ hx₂ heq
          dsimp only at heq
          have h1 : x₁ ≤ s := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
          have h2 : x₂ ≤ s := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
          omega
        calc B.card = (B.image (fun x => s - x)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (I \ S).card := Finset.card_le_card himg
      calc ∑ x ∈ S.filter (· ≤ s), a x * (ordConv I 1 a (s - x) - ordConv S 1 a (s - x))
          ≤ ∑ _x ∈ B, M ^ 2 := hle_B
        _ = (B.card : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * M ^ 2 :=
            mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast hcard_B) hD_R) (sq_nonneg M)
    linarith
  | succ n ih =>
    have hsucc : n + 1 + 2 = (n + 2) + 1 := by omega
    rw [hsucc, ordConv_succ I (n + 2) a s, ordConv_succ S (n + 2) a s]
    have hunion : I.filter (· ≤ s) = (I \ S).filter (· ≤ s) ∪ S.filter (· ≤ s) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxI, hxs⟩
        by_cases hxS : x ∈ S
        · exact Or.inr ⟨hxS, hxs⟩
        · exact Or.inl ⟨⟨hxI, hxS⟩, hxs⟩
      · rintro (⟨⟨hxI, _⟩, hxs⟩ | ⟨hxS, hxs⟩)
        · exact ⟨hxI, hxs⟩
        · exact ⟨hSI hxS, hxs⟩
    have hdisj : Disjoint ((I \ S).filter (· ≤ s)) (S.filter (· ≤ s)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 (Finset.mem_filter.mp hx2).1
    rw [hunion, Finset.sum_union hdisj]
    have hrew : (∑ x ∈ (I \ S).filter (· ≤ s), a x * ordConv I (n + 2) a (s - x)) +
          (∑ x ∈ S.filter (· ≤ s), a x * ordConv I (n + 2) a (s - x)) -
          (∑ x ∈ S.filter (· ≤ s), a x * ordConv S (n + 2) a (s - x)) =
        (∑ x ∈ (I \ S).filter (· ≤ s), a x * ordConv I (n + 2) a (s - x)) +
        (∑ x ∈ S.filter (· ≤ s), a x * (ordConv I (n + 2) a (s - x) - ordConv S (n + 2) a (s - x))) := by
      rw [add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    have hT1 : ∑ x ∈ (I \ S).filter (· ≤ s), a x * ordConv I (n + 2) a (s - x) ≤
        (D : ℝ) * M ^ 2 * (∑ x ∈ I, a x) ^ (n + 1) := by
      calc ∑ x ∈ (I \ S).filter (· ≤ s), a x * ordConv I (n + 2) a (s - x)
          ≤ ∑ _x ∈ (I \ S).filter (· ≤ s), (M ^ 2 * (∑ y ∈ I, a y) ^ (n + 1)) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxI : x ∈ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
            have h1 : ordConv I (n + 2) a (s - x) ≤ M * (∑ y ∈ I, a y) ^ (n + 1) := by
              have h := ordConv_le_M_mul_pow ha hM (by omega : 1 ≤ n + 2) (s - x)
              simpa [show n + 2 - 1 = n + 1 by omega] using h
            have h2 := mul_le_mul (ha x hxI).2 h1 (ordConv_nonneg ha_nn (n + 2) (s - x)) hM
            linarith [show M * (M * (∑ y ∈ I, a y) ^ (n + 1)) =
              M ^ 2 * (∑ y ∈ I, a y) ^ (n + 1) by ring]
        _ = (((I \ S).filter (· ≤ s)).card : ℝ) * (M ^ 2 * (∑ y ∈ I, a y) ^ (n + 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * (M ^ 2 * (∑ y ∈ I, a y) ^ (n + 1)) := by
            refine mul_le_mul_of_nonneg_right ?_
              (mul_nonneg (sq_nonneg M) (pow_nonneg hAsum_nn (n + 1)))
            have hc : ((I \ S).filter (· ≤ s)).card ≤ (I \ S).card := Finset.card_filter_le _ _
            exact le_trans (by exact_mod_cast hc) hD_R
        _ = (D : ℝ) * M ^ 2 * (∑ x ∈ I, a x) ^ (n + 1) := by ring
    have hT2 : ∑ x ∈ S.filter (· ≤ s),
          a x * (ordConv I (n + 2) a (s - x) - ordConv S (n + 2) a (s - x)) ≤
        ((n + 2 : ℕ) : ℝ) * (D : ℝ) * M ^ 2 * (∑ x ∈ I, a x) ^ (n + 1) := by
      have hB_nn : 0 ≤ ((n + 2 : ℕ) : ℝ) * (D : ℝ) * M ^ 2 * (∑ y ∈ I, a y) ^ n := by
        positivity
      calc ∑ x ∈ S.filter (· ≤ s),
              a x * (ordConv I (n + 2) a (s - x) - ordConv S (n + 2) a (s - x))
          ≤ ∑ x ∈ S.filter (· ≤ s),
              a x * (((n + 2 : ℕ) : ℝ) * (D : ℝ) * M ^ 2 * (∑ y ∈ I, a y) ^ n) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxI : x ∈ I := hSI (Finset.mem_filter.mp hx).1
            have hih := ih (s - x)
            have hsub : n + 2 - 2 = n := by omega
            rw [hsub] at hih
            exact mul_le_mul_of_nonneg_left hih (ha x hxI).1
        _ ≤ ∑ x ∈ I, a x * (((n + 2 : ℕ) : ℝ) * (D : ℝ) * M ^ 2 * (∑ y ∈ I, a y) ^ n) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Subset.trans (Finset.filter_subset _ _) hSI)
              fun x hx _ => mul_nonneg (ha x hx).1 hB_nn
        _ = (∑ x ∈ I, a x) * (((n + 2 : ℕ) : ℝ) * (D : ℝ) * M ^ 2 * (∑ y ∈ I, a y) ^ n) :=
            (Finset.sum_mul ..).symm
        _ = ((n + 2 : ℕ) : ℝ) * (D : ℝ) * M ^ 2 * (∑ x ∈ I, a x) ^ (n + 1) := by
            rw [pow_succ]; ring
    have hsub : n + 2 + 1 - 2 = n + 1 := by omega
    rw [hsub]
    have hsum_eq : (D : ℝ) * M ^ 2 * (∑ x ∈ I, a x) ^ (n + 1) +
        ((n + 2 : ℕ) : ℝ) * (D : ℝ) * M ^ 2 * (∑ x ∈ I, a x) ^ (n + 1) =
        ((n + 2 + 1 : ℕ) : ℝ) * (D : ℝ) * M ^ 2 * (∑ x ∈ I, a x) ^ (n + 1) := by
      push_cast; ring
    linarith

/-- Exact bridge from `ordConv` on a bin-aligned prefix `Ico A₀ (A₀ + m_bins * h)` to
`Erdos390Stage4ShellsCore.discreteConv` (when `m_bins ≤ N_g`). -/
theorem ordConv_Ico_binPiecewise_eq_discreteConv {A₀ h m_bins N_g m s : ℕ}
    (hmb : m_bins ≤ N_g) (c : ℕ → ℝ) :
    ordConv (Finset.Ico A₀ (A₀ + m_bins * h)) m (binPiecewise A₀ h N_g c) s =
      discreteConv m A₀ h m_bins (binPiecewise A₀ h m_bins c) s := by
  unfold ordConv ordLists discreteConv
  refine Finset.sum_congr rfl fun l hl => ?_
  have hmem := (mem_listsOfLen.mp (Finset.mem_filter.mp hl).1).2
  congr 1
  refine List.map_congr_left fun x hx => ?_
  have ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp (hmem x hx)
  have hxhi' : x < A₀ + N_g * h := by
    have hmul : m_bins * h ≤ N_g * h := Nat.mul_le_mul_right h hmb
    omega
  rw [binPiecewise, binPiecewise, ite_eq_left ⟨hxlo, hxhi'⟩, ite_eq_left ⟨hxlo, hxhi⟩]

/-! ### Section 3: Elementary Properties of `cardinalBSpline` (`r ∈ {2, 3, 4}`) -/

private lemma cardinalBSpline_two_unfold (x : ℝ) :
    cardinalBSpline 2 x =
      max 0 x - 2 * max 0 (x - 1) + max 0 (x - 2) := by
  unfold cardinalBSpline
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.factorial, Nat.choose, Nat.reduceAdd, pow_zero, pow_one, one_mul, Nat.cast_one,
    Nat.cast_zero, Nat.cast_ofNat, sub_zero]
  ring

private lemma cardinalBSpline_three_unfold (x : ℝ) :
    cardinalBSpline 3 x =
      ((max 0 x) ^ 2 - 3 * (max 0 (x - 1)) ^ 2 + 3 * (max 0 (x - 2)) ^ 2 -
        (max 0 (x - 3)) ^ 2) / 2 := by
  unfold cardinalBSpline
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.factorial, Nat.choose, Nat.reduceAdd, pow_zero, pow_one, one_mul, Nat.cast_one,
    Nat.cast_zero, Nat.cast_ofNat, sub_zero]
  ring

private lemma cardinalBSpline_four_unfold (x : ℝ) :
    cardinalBSpline 4 x =
      ((max 0 x) ^ 3 - 4 * (max 0 (x - 1)) ^ 3 + 6 * (max 0 (x - 2)) ^ 3 -
        4 * (max 0 (x - 3)) ^ 3 + (max 0 (x - 4)) ^ 3) / 6 := by
  unfold cardinalBSpline
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    Nat.factorial, Nat.choose, Nat.reduceAdd, pow_zero, pow_one, one_mul, Nat.cast_one,
    Nat.cast_zero, Nat.cast_ofNat, sub_zero]
  ring

private lemma cardinalBSpline_four_symm (x : ℝ) :
    cardinalBSpline 4 (4 - x) = cardinalBSpline 4 x := by
  rw [cardinalBSpline_four_unfold, cardinalBSpline_four_unfold]
  -- Use `max 0 u = u + max 0 (-u)` for each of the 5 terms so the polynomial parts cancel.
  have hm : ∀ u : ℝ, max 0 u = u + max 0 (-u) := fun u => by
    by_cases hu : 0 ≤ u
    · rw [max_eq_right hu, max_eq_left (by linarith : -u ≤ 0), add_zero]
    · rw [max_eq_left (by linarith : u ≤ 0), max_eq_right (by linarith : 0 ≤ -u)]; ring
  have h0 : max (0 : ℝ) (4 - x) = (4 - x) + max 0 (x - 4) := by
    simpa [show -(4 - x) = x - 4 by ring] using hm (4 - x)
  have h1 : max (0 : ℝ) (4 - x - 1) = (3 - x) + max 0 (x - 3) := by
    have := hm (4 - x - 1)
    have heq : -(4 - x - 1) = x - 3 := by ring
    rw [heq] at this; linarith
  have h2 : max (0 : ℝ) (4 - x - 2) = (2 - x) + max 0 (x - 2) := by
    have := hm (4 - x - 2)
    have heq : -(4 - x - 2) = x - 2 := by ring
    rw [heq] at this; linarith
  have h3 : max (0 : ℝ) (4 - x - 3) = (1 - x) + max 0 (x - 1) := by
    have := hm (4 - x - 3)
    have heq : -(4 - x - 3) = x - 1 := by ring
    rw [heq] at this; linarith
  have h4 : max (0 : ℝ) (4 - x - 4) = (-x) + max 0 x := by
    have := hm (4 - x - 4)
    have heq : -(4 - x - 4) = x := by ring
    rw [heq] at this; linarith
  rw [h0, h1, h2, h3, h4]
  -- Wait: cross terms vanish because `u * max 0 (-u) = 0` for all `u`!
  have hcube : ∀ u : ℝ, (u + max 0 (-u)) ^ 3 = u ^ 3 + (max 0 (-u)) ^ 3 := fun u => by
    by_cases hu : 0 ≤ u
    · rw [max_eq_left (by linarith : -u ≤ 0)]; ring
    · rw [max_eq_right (by linarith : 0 ≤ -u)]; ring
  have hc0 : ((4 - x) + max 0 (x - 4)) ^ 3 = (4 - x) ^ 3 + (max 0 (x - 4)) ^ 3 := by
    simpa [show -(4 - x) = x - 4 by ring] using hcube (4 - x)
  have hc1 : ((3 - x) + max 0 (x - 3)) ^ 3 = (3 - x) ^ 3 + (max 0 (x - 3)) ^ 3 := by
    simpa [show -(3 - x) = x - 3 by ring] using hcube (3 - x)
  have hc2 : ((2 - x) + max 0 (x - 2)) ^ 3 = (2 - x) ^ 3 + (max 0 (x - 2)) ^ 3 := by
    simpa [show -(2 - x) = x - 2 by ring] using hcube (2 - x)
  have hc3 : ((1 - x) + max 0 (x - 1)) ^ 3 = (1 - x) ^ 3 + (max 0 (x - 1)) ^ 3 := by
    simpa [show -(1 - x) = x - 1 by ring] using hcube (1 - x)
  have hc4 : ((-x) + max 0 x) ^ 3 = (-x) ^ 3 + (max 0 x) ^ 3 := by
    simpa using hcube (-x)
  rw [hc0, hc1, hc2, hc3, hc4]
  ring

private lemma cardinalBSpline_two_bounds (x : ℝ) :
    0 ≤ cardinalBSpline 2 x ∧ cardinalBSpline 2 x ≤ 1 := by
  rw [cardinalBSpline_two_unfold]
  by_cases h0 : x ≤ 0
  · simp only [max_eq_left h0, max_eq_left (by linarith : x - 1 ≤ 0),
      max_eq_left (by linarith : x - 2 ≤ 0)]
    constructor <;> linarith
  · by_cases h1 : x ≤ 1
    · simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_left (by linarith : x - 1 ≤ 0),
        max_eq_left (by linarith : x - 2 ≤ 0)]
      constructor <;> linarith
    · by_cases h2 : x ≤ 2
      · simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_right (by linarith : 0 ≤ x - 1),
          max_eq_left (by linarith : x - 2 ≤ 0)]
        constructor <;> linarith
      · simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_right (by linarith : 0 ≤ x - 1),
          max_eq_right (by linarith : 0 ≤ x - 2)]
        constructor <;> linarith

private lemma cardinalBSpline_three_bounds (x : ℝ) :
    0 ≤ cardinalBSpline 3 x ∧ cardinalBSpline 3 x ≤ 1 := by
  rw [cardinalBSpline_three_unfold]
  by_cases h0 : x ≤ 0
  · simp only [max_eq_left h0, max_eq_left (by linarith : x - 1 ≤ 0),
      max_eq_left (by linarith : x - 2 ≤ 0), max_eq_left (by linarith : x - 3 ≤ 0)]
    constructor <;> norm_num
  · by_cases h1 : x ≤ 1
    · simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_left (by linarith : x - 1 ≤ 0),
        max_eq_left (by linarith : x - 2 ≤ 0), max_eq_left (by linarith : x - 3 ≤ 0)]
      constructor <;> nlinarith
    · by_cases h2 : x ≤ 2
      · simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_right (by linarith : 0 ≤ x - 1),
          max_eq_left (by linarith : x - 2 ≤ 0), max_eq_left (by linarith : x - 3 ≤ 0)]
        have hsq : 0 ≤ (x - 3 / 2) ^ 2 := sq_nonneg _
        constructor <;> nlinarith
      · by_cases h3 : x ≤ 3
        · simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_right (by linarith : 0 ≤ x - 1),
            max_eq_right (by linarith : 0 ≤ x - 2), max_eq_left (by linarith : x - 3 ≤ 0)]
          constructor <;> nlinarith
        · simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_right (by linarith : 0 ≤ x - 1),
            max_eq_right (by linarith : 0 ≤ x - 2), max_eq_right (by linarith : 0 ≤ x - 3)]
          constructor <;> linarith

private lemma cardinalBSpline_four_bounds_le_two {x : ℝ} (hx2 : x ≤ 2) :
    0 ≤ cardinalBSpline 4 x ∧ cardinalBSpline 4 x ≤ 1 := by
  rw [cardinalBSpline_four_unfold]
  by_cases h0 : x ≤ 0
  · simp only [max_eq_left h0, max_eq_left (by linarith : x - 1 ≤ 0),
      max_eq_left (by linarith : x - 2 ≤ 0), max_eq_left (by linarith : x - 3 ≤ 0),
      max_eq_left (by linarith : x - 4 ≤ 0)]
    constructor <;> norm_num
  · by_cases h1 : x ≤ 1
    · simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_left (by linarith : x - 1 ≤ 0),
        max_eq_left (by linarith : x - 2 ≤ 0), max_eq_left (by linarith : x - 3 ≤ 0),
        max_eq_left (by linarith : x - 4 ≤ 0)]
      have hsq : 0 ≤ x ^ 2 := sq_nonneg x
      constructor <;> nlinarith
    · simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_right (by linarith : 0 ≤ x - 1),
        max_eq_left (by linarith : x - 2 ≤ 0), max_eq_left (by linarith : x - 3 ≤ 0),
        max_eq_left (by linarith : x - 4 ≤ 0)]
      -- On `[1, 2]`: `6 M₄(x) = -3x³ + 12x² - 12x + 4 = 1 + (x - 1) * (3 * (2 - x) * x + 3 * (x - 1) * (2 - x) + (x - 1)²)`?
      -- Even simpler: let `u = x - 1 ∈ [0, 1]`; `6 M₄(1 + u) = 1 + 3u + 3u² - 3u³ = 1 + 3u + 3u²(1 - u) ∈ [1, 4]`.
      have hu0 : 0 ≤ x - 1 := by linarith
      have hu1 : 0 ≤ 2 - x := by linarith
      have hcube : 0 ≤ (x - 1) ^ 2 * (2 - x) := mul_nonneg (sq_nonneg _) hu1
      have hcube2 : 0 ≤ (x - 1) * (2 - x) ^ 2 := mul_nonneg hu0 (sq_nonneg _)
      have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
      constructor <;> nlinarith

private lemma cardinalBSpline_four_bounds (x : ℝ) :
    0 ≤ cardinalBSpline 4 x ∧ cardinalBSpline 4 x ≤ 1 := by
  by_cases hx2 : x ≤ 2
  · exact cardinalBSpline_four_bounds_le_two hx2
  · rw [← cardinalBSpline_four_symm x]
    exact cardinalBSpline_four_bounds_le_two (by linarith)

/-- Nonnegativity of cardinal B-splines `M₂, M₃, M₄`. -/
theorem cardinalBSpline_nonneg {r : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 4) (x : ℝ) :
    0 ≤ cardinalBSpline r x := by
  rcases hr with rfl | rfl | rfl
  · exact (cardinalBSpline_two_bounds x).1
  · exact (cardinalBSpline_three_bounds x).1
  · exact (cardinalBSpline_four_bounds x).1

/-- Upper bound `M_r(x) ≤ 1` for cardinal B-splines `M₂, M₃, M₄`. -/
theorem cardinalBSpline_le_one {r : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 4) (x : ℝ) :
    cardinalBSpline r x ≤ 1 := by
  rcases hr with rfl | rfl | rfl
  · exact (cardinalBSpline_two_bounds x).2
  · exact (cardinalBSpline_three_bounds x).2
  · exact (cardinalBSpline_four_bounds x).2

/-- Compact support of `M₂, M₃, M₄`: `M_r(x) = 0` outside `(0, r)`. -/
theorem cardinalBSpline_eq_zero_of_not_mem {r : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 4) {x : ℝ}
    (hx : x ≤ 0 ∨ (r : ℝ) ≤ x) :
    cardinalBSpline r x = 0 := by
  rcases hr with rfl | rfl | rfl
  · rw [cardinalBSpline_two_unfold]
    rcases hx with h0 | h2
    · simp only [max_eq_left h0, max_eq_left (by linarith : x - 1 ≤ 0),
        max_eq_left (by linarith : x - 2 ≤ 0)]
      ring
    · simp only [Nat.cast_ofNat] at h2
      simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_right (by linarith : 0 ≤ x - 1),
        max_eq_right (by linarith : 0 ≤ x - 2)]
      ring
  · rw [cardinalBSpline_three_unfold]
    rcases hx with h0 | h3
    · simp only [max_eq_left h0, max_eq_left (by linarith : x - 1 ≤ 0),
        max_eq_left (by linarith : x - 2 ≤ 0), max_eq_left (by linarith : x - 3 ≤ 0)]
      ring
    · simp only [Nat.cast_ofNat] at h3
      simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_right (by linarith : 0 ≤ x - 1),
        max_eq_right (by linarith : 0 ≤ x - 2), max_eq_right (by linarith : 0 ≤ x - 3)]
      ring
  · rw [cardinalBSpline_four_unfold]
    rcases hx with h0 | h4
    · simp only [max_eq_left h0, max_eq_left (by linarith : x - 1 ≤ 0),
        max_eq_left (by linarith : x - 2 ≤ 0), max_eq_left (by linarith : x - 3 ≤ 0),
        max_eq_left (by linarith : x - 4 ≤ 0)]
      ring
    · simp only [Nat.cast_ofNat] at h4
      simp only [max_eq_right (by linarith : 0 ≤ x), max_eq_right (by linarith : 0 ≤ x - 1),
        max_eq_right (by linarith : 0 ≤ x - 2), max_eq_right (by linarith : 0 ≤ x - 3),
        max_eq_right (by linarith : 0 ≤ x - 4)]
      ring

/-- Gluing 1-Lipschitz bounds across a breakpoint `c`. -/
private lemma lipschitz_glue {f : ℝ → ℝ} {a b : ℝ} (c : ℝ)
    (hL : ∀ x y, a ≤ x → x ≤ y → y ≤ c → |f x - f y| ≤ y - x)
    (hR : ∀ x y, c ≤ x → x ≤ y → y ≤ b → |f x - f y| ≤ y - x) :
    ∀ x y, a ≤ x → x ≤ y → y ≤ b → |f x - f y| ≤ y - x := by
  intro x y hax hxy hyb
  by_cases hyc : y ≤ c
  · exact hL x y hax hxy hyc
  · by_cases hcx : c ≤ x
    · exact hR x y hcx hxy hyb
    · have h1 := hL x c hax (by linarith) (le_refl c)
      have h2 := hR c y (le_refl c) (by linarith) hyb
      have htri : |f x - f y| ≤ |f x - f c| + |f c - f y| := by
        simpa [sub_add_sub_cancel] using abs_add_le (f x - f c) (f c - f y)
      linarith

/-- Gluing 1-Lipschitz bounds across a breakpoint `c` on the whole real line. -/
private lemma lipschitz_glue_univ {f : ℝ → ℝ} (c : ℝ)
    (hL : ∀ x y, x ≤ y → y ≤ c → |f x - f y| ≤ y - x)
    (hR : ∀ x y, c ≤ x → x ≤ y → |f x - f y| ≤ y - x) :
    ∀ x y, x ≤ y → |f x - f y| ≤ y - x := by
  intro x y hxy
  by_cases hyc : y ≤ c
  · exact hL x y hxy hyc
  · by_cases hcx : c ≤ x
    · exact hR x y hcx hxy
    · have h1 := hL x c (by linarith) (le_refl c)
      have h2 := hR c y (le_refl c) (by linarith)
      have htri : |f x - f y| ≤ |f x - f c| + |f c - f y| := by
        simpa [sub_add_sub_cancel] using abs_add_le (f x - f c) (f c - f y)
      linarith

private lemma cardinalBSpline_two_lipschitz_le {x y : ℝ} (hxy : x ≤ y) :
    |cardinalBSpline 2 x - cardinalBSpline 2 y| ≤ y - x := by
  have h01 : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → |cardinalBSpline 2 u - cardinalBSpline 2 v| ≤ v - u := by
    intro u v hu huv hv
    rw [cardinalBSpline_two_unfold, cardinalBSpline_two_unfold]
    simp only [max_eq_right hu, max_eq_left (by linarith : u - 1 ≤ 0),
      max_eq_left (by linarith : u - 2 ≤ 0), max_eq_right (by linarith : 0 ≤ v),
      max_eq_left (by linarith : v - 1 ≤ 0), max_eq_left (by linarith : v - 2 ≤ 0)]
    rw [abs_le]; constructor <;> linarith
  have h12 : ∀ u v, 1 ≤ u → u ≤ v → v ≤ 2 → |cardinalBSpline 2 u - cardinalBSpline 2 v| ≤ v - u := by
    intro u v hu huv hv
    rw [cardinalBSpline_two_unfold, cardinalBSpline_two_unfold]
    simp only [max_eq_right (by linarith : 0 ≤ u), max_eq_right (by linarith : 0 ≤ u - 1),
      max_eq_left (by linarith : u - 2 ≤ 0), max_eq_right (by linarith : 0 ≤ v),
      max_eq_right (by linarith : 0 ≤ v - 1), max_eq_left (by linarith : v - 2 ≤ 0)]
    rw [abs_le]; constructor <;> linarith
  have h02 := lipschitz_glue (a := 0) (b := 2) 1 h01 h12
  have hle0 : ∀ u v, u ≤ v → v ≤ 0 → |cardinalBSpline 2 u - cardinalBSpline 2 v| ≤ v - u := by
    intro u v huv hv
    rw [cardinalBSpline_eq_zero_of_not_mem (Or.inl rfl) (Or.inl (by linarith)),
      cardinalBSpline_eq_zero_of_not_mem (Or.inl rfl) (Or.inl hv)]
    simp; linarith
  have hge2 : ∀ u v, 2 ≤ u → u ≤ v → |cardinalBSpline 2 u - cardinalBSpline 2 v| ≤ v - u := by
    intro u v hu huv
    rw [cardinalBSpline_eq_zero_of_not_mem (Or.inl rfl) (Or.inr (by norm_num; linarith)),
      cardinalBSpline_eq_zero_of_not_mem (Or.inl rfl) (Or.inr (by norm_num; linarith))]
    simp; linarith
  have hge0 : ∀ u v, 0 ≤ u → u ≤ v → |cardinalBSpline 2 u - cardinalBSpline 2 v| ≤ v - u := by
    intro u v hu huv
    by_cases hv2 : v ≤ 2
    · exact h02 u v hu huv hv2
    · by_cases hu2 : 2 ≤ u
      · exact hge2 u v hu2 huv
      · have h1 := h02 u 2 hu (by linarith) (le_refl 2)
        have h2 := hge2 2 v (le_refl 2) (by linarith)
        have htri : |cardinalBSpline 2 u - cardinalBSpline 2 v| ≤
            |cardinalBSpline 2 u - cardinalBSpline 2 2| +
            |cardinalBSpline 2 2 - cardinalBSpline 2 v| := by
          simpa [sub_add_sub_cancel] using
            abs_add_le (cardinalBSpline 2 u - cardinalBSpline 2 2)
              (cardinalBSpline 2 2 - cardinalBSpline 2 v)
        linarith
  exact lipschitz_glue_univ 0 hle0 hge0 x y hxy

private lemma cardinalBSpline_three_lipschitz_le {x y : ℝ} (hxy : x ≤ y) :
    |cardinalBSpline 3 x - cardinalBSpline 3 y| ≤ y - x := by
  have h01 : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → |cardinalBSpline 3 u - cardinalBSpline 3 v| ≤ v - u := by
    intro u v hu huv hv
    rw [cardinalBSpline_three_unfold, cardinalBSpline_three_unfold]
    simp only [max_eq_right hu, max_eq_left (by linarith : u - 1 ≤ 0),
      max_eq_left (by linarith : u - 2 ≤ 0), max_eq_left (by linarith : u - 3 ≤ 0),
      max_eq_right (by linarith : 0 ≤ v), max_eq_left (by linarith : v - 1 ≤ 0),
      max_eq_left (by linarith : v - 2 ≤ 0), max_eq_left (by linarith : v - 3 ≤ 0)]
    rw [abs_le]; constructor <;> nlinarith
  have h12 : ∀ u v, 1 ≤ u → u ≤ v → v ≤ 2 → |cardinalBSpline 3 u - cardinalBSpline 3 v| ≤ v - u := by
    intro u v hu huv hv
    rw [cardinalBSpline_three_unfold, cardinalBSpline_three_unfold]
    simp only [max_eq_right (by linarith : 0 ≤ u), max_eq_right (by linarith : 0 ≤ u - 1),
      max_eq_left (by linarith : u - 2 ≤ 0), max_eq_left (by linarith : u - 3 ≤ 0),
      max_eq_right (by linarith : 0 ≤ v), max_eq_right (by linarith : 0 ≤ v - 1),
      max_eq_left (by linarith : v - 2 ≤ 0), max_eq_left (by linarith : v - 3 ≤ 0)]
    rw [abs_le]; constructor <;> nlinarith
  have h23 : ∀ u v, 2 ≤ u → u ≤ v → v ≤ 3 → |cardinalBSpline 3 u - cardinalBSpline 3 v| ≤ v - u := by
    intro u v hu huv hv
    rw [cardinalBSpline_three_unfold, cardinalBSpline_three_unfold]
    simp only [max_eq_right (by linarith : 0 ≤ u), max_eq_right (by linarith : 0 ≤ u - 1),
      max_eq_right (by linarith : 0 ≤ u - 2), max_eq_left (by linarith : u - 3 ≤ 0),
      max_eq_right (by linarith : 0 ≤ v), max_eq_right (by linarith : 0 ≤ v - 1),
      max_eq_right (by linarith : 0 ≤ v - 2), max_eq_left (by linarith : v - 3 ≤ 0)]
    rw [abs_le]; constructor <;> nlinarith
  have h02 := lipschitz_glue (a := 0) (b := 2) 1 h01 h12
  have h03 := lipschitz_glue (a := 0) (b := 3) 2 h02 h23
  have hle0 : ∀ u v, u ≤ v → v ≤ 0 → |cardinalBSpline 3 u - cardinalBSpline 3 v| ≤ v - u := by
    intro u v huv hv
    rw [cardinalBSpline_eq_zero_of_not_mem (Or.inr (Or.inl rfl)) (Or.inl (by linarith)),
      cardinalBSpline_eq_zero_of_not_mem (Or.inr (Or.inl rfl)) (Or.inl hv)]
    simp; linarith
  have hge3 : ∀ u v, 3 ≤ u → u ≤ v → |cardinalBSpline 3 u - cardinalBSpline 3 v| ≤ v - u := by
    intro u v hu huv
    rw [cardinalBSpline_eq_zero_of_not_mem (Or.inr (Or.inl rfl)) (Or.inr (by norm_num; linarith)),
      cardinalBSpline_eq_zero_of_not_mem (Or.inr (Or.inl rfl)) (Or.inr (by norm_num; linarith))]
    simp; linarith
  have hge0 : ∀ u v, 0 ≤ u → u ≤ v → |cardinalBSpline 3 u - cardinalBSpline 3 v| ≤ v - u := by
    intro u v hu huv
    by_cases hv3 : v ≤ 3
    · exact h03 u v hu huv hv3
    · by_cases hu3 : 3 ≤ u
      · exact hge3 u v hu3 huv
      · have h1 := h03 u 3 hu (by linarith) (le_refl 3)
        have h2 := hge3 3 v (le_refl 3) (by linarith)
        have htri : |cardinalBSpline 3 u - cardinalBSpline 3 v| ≤
            |cardinalBSpline 3 u - cardinalBSpline 3 3| +
            |cardinalBSpline 3 3 - cardinalBSpline 3 v| := by
          simpa [sub_add_sub_cancel] using
            abs_add_le (cardinalBSpline 3 u - cardinalBSpline 3 3)
              (cardinalBSpline 3 3 - cardinalBSpline 3 v)
        linarith
  exact lipschitz_glue_univ 0 hle0 hge0 x y hxy

private lemma cardinalBSpline_four_lipschitz_le {x y : ℝ} (hxy : x ≤ y) :
    |cardinalBSpline 4 x - cardinalBSpline 4 y| ≤ y - x := by
  have h01 : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → |cardinalBSpline 4 u - cardinalBSpline 4 v| ≤ v - u := by
    intro u v hu huv hv
    rw [cardinalBSpline_four_unfold, cardinalBSpline_four_unfold]
    simp only [max_eq_right hu, max_eq_left (by linarith : u - 1 ≤ 0),
      max_eq_left (by linarith : u - 2 ≤ 0), max_eq_left (by linarith : u - 3 ≤ 0),
      max_eq_left (by linarith : u - 4 ≤ 0), max_eq_right (by linarith : 0 ≤ v),
      max_eq_left (by linarith : v - 1 ≤ 0), max_eq_left (by linarith : v - 2 ≤ 0),
      max_eq_left (by linarith : v - 3 ≤ 0), max_eq_left (by linarith : v - 4 ≤ 0)]
    have hdiff : (u ^ 3 - 4 * 0 ^ 3 + 6 * 0 ^ 3 - 4 * 0 ^ 3 + 0 ^ 3) / 6 -
        (v ^ 3 - 4 * 0 ^ 3 + 6 * 0 ^ 3 - 4 * 0 ^ 3 + 0 ^ 3) / 6 =
        -(v - u) * ((u ^ 2 + u * v + v ^ 2) / 6) := by ring
    rw [hdiff]
    have hq0 : 0 ≤ (u ^ 2 + u * v + v ^ 2) / 6 := by nlinarith
    have hq1 : (u ^ 2 + u * v + v ^ 2) / 6 ≤ 1 := by nlinarith
    rw [abs_le]; constructor <;> nlinarith
  have h12 : ∀ u v, 1 ≤ u → u ≤ v → v ≤ 2 → |cardinalBSpline 4 u - cardinalBSpline 4 v| ≤ v - u := by
    intro u v hu huv hv
    rw [cardinalBSpline_four_unfold, cardinalBSpline_four_unfold]
    simp only [max_eq_right (by linarith : 0 ≤ u), max_eq_right (by linarith : 0 ≤ u - 1),
      max_eq_left (by linarith : u - 2 ≤ 0), max_eq_left (by linarith : u - 3 ≤ 0),
      max_eq_left (by linarith : u - 4 ≤ 0), max_eq_right (by linarith : 0 ≤ v),
      max_eq_right (by linarith : 0 ≤ v - 1), max_eq_left (by linarith : v - 2 ≤ 0),
      max_eq_left (by linarith : v - 3 ≤ 0), max_eq_left (by linarith : v - 4 ≤ 0)]
    let Q : ℝ := (-3 * (u ^ 2 + u * v + v ^ 2) + 12 * (u + v) - 12) / 6
    have hdiff : (u ^ 3 - 4 * (u - 1) ^ 3 + 6 * 0 ^ 3 - 4 * 0 ^ 3 + 0 ^ 3) / 6 -
        (v ^ 3 - 4 * (v - 1) ^ 3 + 6 * 0 ^ 3 - 4 * 0 ^ 3 + 0 ^ 3) / 6 = -(v - u) * Q := by
      dsimp only [Q]; ring
    rw [hdiff]
    have hq0 : 0 ≤ Q := by
      have hid : -3 * (u ^ 2 + u * v + v ^ 2) + 12 * (u + v) - 12 =
          3 * (2 - u) * u + 3 * (2 - v) * (v - 1) + 3 * (u - 1) * (2 - v) := by ring
      dsimp only [Q]
      rw [hid]
      nlinarith
    have hq1 : Q ≤ 1 := by
      have hsq1 : 0 ≤ (u - v) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (u + v - 8 / 3) ^ 2 := sq_nonneg _
      dsimp only [Q]
      nlinarith
    rw [abs_le]; constructor <;> nlinarith
  have h02 := lipschitz_glue (a := 0) (b := 2) 1 h01 h12
  have hle0 : ∀ u v, u ≤ v → v ≤ 0 → |cardinalBSpline 4 u - cardinalBSpline 4 v| ≤ v - u := by
    intro u v huv hv
    rw [cardinalBSpline_eq_zero_of_not_mem (Or.inr (Or.inr rfl)) (Or.inl (by linarith)),
      cardinalBSpline_eq_zero_of_not_mem (Or.inr (Or.inr rfl)) (Or.inl hv)]
    simp; linarith
  have hle2 : ∀ u v, u ≤ v → v ≤ 2 → |cardinalBSpline 4 u - cardinalBSpline 4 v| ≤ v - u := by
    intro u v huv hv
    by_cases hv0 : v ≤ 0
    · exact hle0 u v huv hv0
    · by_cases hu0 : 0 ≤ u
      · exact h02 u v hu0 huv hv
      · have h1 := hle0 u 0 (by linarith) (le_refl 0)
        have h2 := h02 0 v (le_refl 0) (by linarith) hv
        have htri : |cardinalBSpline 4 u - cardinalBSpline 4 v| ≤
            |cardinalBSpline 4 u - cardinalBSpline 4 0| +
            |cardinalBSpline 4 0 - cardinalBSpline 4 v| := by
          simpa [sub_add_sub_cancel] using
            abs_add_le (cardinalBSpline 4 u - cardinalBSpline 4 0)
              (cardinalBSpline 4 0 - cardinalBSpline 4 v)
        linarith
  have hge2 : ∀ u v, 2 ≤ u → u ≤ v → |cardinalBSpline 4 u - cardinalBSpline 4 v| ≤ v - u := by
    intro u v hu huv
    rw [← cardinalBSpline_four_symm u, ← cardinalBSpline_four_symm v, abs_sub_comm]
    have h := hle2 (4 - v) (4 - u) (by linarith) (by linarith)
    linarith
  exact lipschitz_glue_univ 2 hle2 hge2 x y hxy

/-- Global 1-Lipschitz bound `|M_r(x) - M_r(y)| ≤ |x - y|` for `r ∈ {2, 3, 4}`. -/
theorem cardinalBSpline_lipschitz {r : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 4) (x y : ℝ) :
    |cardinalBSpline r x - cardinalBSpline r y| ≤ |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    rcases hr with rfl | rfl | rfl
    · exact cardinalBSpline_two_lipschitz_le hxy
    · exact cardinalBSpline_three_lipschitz_le hxy
    · exact cardinalBSpline_four_lipschitz_le hxy
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
    rcases hr with rfl | rfl | rfl
    · exact cardinalBSpline_two_lipschitz_le hyx
    · exact cardinalBSpline_three_lipschitz_le hyx
    · exact cardinalBSpline_four_lipschitz_le hyx

end Erdos390Stage4ShellsBin
