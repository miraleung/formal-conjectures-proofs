/-
Copyright 2026 Mira Leung.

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

public import Constant1aMemIcoC1a.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Block-Packed Kronecker Convolution Bridge for `Constant1a.C1a`

Proves `Constant1a.AutoconvolutionUpperBound.c1a_le_of_kronecker`, reducing an
upper bound on Tao's optimization constant `C1a` to a block-packed Kronecker
polynomial multiplication and coefficient-bound check.
-/

@[expose] public section

open MeasureTheory Set

namespace Constant1a

namespace AutoconvolutionUpperBound

open Finset

/- ## Part 1: Block-packed Kronecker polynomial arithmetic -/

def polyEval (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + b * polyEval b xs

def mergeList (b : ℕ) : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x + y * b) :: mergeList b rest

def evalBlocksAux : ℕ → ℕ → List ℕ → ℕ
  | 0, _, x :: _ => x
  | 0, _, [] => 0
  | _, _, [] => 0
  | _, _, [x] => x
  | fuel + 1, b, xs => evalBlocksAux fuel (b * b) (mergeList b xs)

def evalGroup (b : ℕ) (xs : List ℕ) : ℕ :=
  evalBlocksAux 8 b xs

def evalGroups (Bgrp : ℕ) (gs : List (List ℕ)) (Bblk : ℕ) : ℕ :=
  evalBlocksAux 8 Bgrp (gs.map (evalGroup Bblk))

def unpackBlock (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => (x % B) :: unpackBlock B n (x / B)

def unpackList (B k : ℕ) (xs : List ℕ) : List ℕ :=
  xs.flatMap (unpackBlock B k)

def unpackGroups (B k : ℕ) (gs : List (List ℕ)) : List ℕ :=
  gs.flatMap (unpackList B k)

def sumBlock (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % B + sumBlock B n (x / B)

def sumList (B k : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => sumBlock B k x + sumList B k xs

def sumGroups (B k : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | g :: gs => sumList B k g + sumGroups B k gs

def allLeBlock (B M : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.beq x 0
  | n + 1, x => Nat.ble (x % B) M && allLeBlock B M n (x / B)

def allLeList (B M k : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => allLeBlock B M k x && allLeList B M k xs

def allLeGroups (B M k : ℕ) : List (List ℕ) → Bool
  | [] => true
  | g :: gs => allLeList B M k g && allLeGroups B M k gs

def allLtBlock (Bblk : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => Nat.ble (x + 1) Bblk && allLtBlock Bblk xs

def allLtGroups (Bblk : ℕ) : List (List ℕ) → Bool
  | [] => true
  | g :: gs => allLtBlock Bblk g && allLtGroups Bblk gs

lemma polyEval_append (b : ℕ) (xs ys : List ℕ) :
    polyEval b (xs ++ ys) = polyEval b xs + b ^ xs.length * polyEval b ys := by
  induction xs with
  | nil => simp [polyEval]
  | cons x xs ih =>
    simp only [List.cons_append, polyEval, List.length_cons, ih]
    ring

lemma polyEval_mergeList (b : ℕ) (xs : List ℕ) :
    polyEval (b * b) (mergeList b xs) = polyEval b xs := by
  match xs with
  | [] => simp [mergeList, polyEval]
  | [x] => simp [mergeList, polyEval]
  | x :: y :: rest =>
    simp only [mergeList, polyEval, polyEval_mergeList b rest]
    ring

lemma length_mergeList_le (b : ℕ) (xs : List ℕ) (k : ℕ) (h : xs.length ≤ 2 * k) :
    (mergeList b xs).length ≤ k := by
  match xs with
  | [] => simp [mergeList]
  | [x] =>
    simp only [mergeList, List.length_singleton]
    simp only [List.length_singleton] at h
    omega
  | x :: y :: rest =>
    simp only [mergeList, List.length_cons]
    simp only [List.length_cons] at h
    have h1 : rest.length ≤ 2 * (k - 1) := by omega
    have ih := length_mergeList_le b rest (k - 1) h1
    omega

lemma evalBlocksAux_eq_polyEval : ∀ (fuel b : ℕ) (xs : List ℕ),
    xs.length ≤ 2 ^ fuel → evalBlocksAux fuel b xs = polyEval b xs
  | 0, b, [], _ => by simp [evalBlocksAux, polyEval]
  | 0, b, [x], _ => by simp [evalBlocksAux, polyEval]
  | 0, _, _ :: _ :: _, h => by simp at h
  | fuel + 1, b, [], _ => by simp [evalBlocksAux, polyEval]
  | fuel + 1, b, [x], _ => by simp [evalBlocksAux, polyEval]
  | fuel + 1, b, x :: y :: rest, h => by
    simp only [evalBlocksAux]
    have hlen : (mergeList b (x :: y :: rest)).length ≤ 2 ^ fuel :=
      length_mergeList_le b (x :: y :: rest) (2 ^ fuel) (by simpa [pow_succ'] using h)
    rw [evalBlocksAux_eq_polyEval fuel (b * b) _ hlen, polyEval_mergeList]

lemma unpackBlock_length (B : ℕ) : ∀ (n x : ℕ), (unpackBlock B n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [unpackBlock, unpackBlock_length B n (x / B)]

lemma unpackBlock_sum (B : ℕ) : ∀ (n x : ℕ), (unpackBlock B n x).sum = sumBlock B n x
  | 0, _ => rfl
  | n + 1, x => by simp [unpackBlock, sumBlock, unpackBlock_sum B n (x / B)]

lemma polyEval_unpackBlock (B : ℕ) : ∀ (n x : ℕ), x < B ^ n →
    polyEval B (unpackBlock B n x) = x
  | 0, x, hx => by
    simp only [pow_zero, Nat.lt_one_iff] at hx
    simp [unpackBlock, polyEval, hx]
  | n + 1, x, hx => by
    have hB : 0 < B := by
      rcases Nat.eq_zero_or_pos B with rfl | hpos
      · simp at hx
      · exact hpos
    have hdiv : x / B < B ^ n := by
      rw [Nat.div_lt_iff_lt_mul hB]
      simpa [pow_succ, mul_comm] using hx
    simp only [unpackBlock, polyEval, polyEval_unpackBlock B n (x / B) hdiv]
    exact Nat.mod_add_div x B

lemma allLeBlock_spec (B M : ℕ) (hB : 0 < B) : ∀ (n x : ℕ), allLeBlock B M n x = true →
    x < B ^ n ∧ ∀ v ∈ unpackBlock B n x, v ≤ M
  | 0, x, h => by
    simp only [allLeBlock, Nat.beq_eq] at h
    subst h
    simp [unpackBlock]
  | n + 1, x, h => by
    simp only [allLeBlock, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨hmod, hrest⟩
    have ⟨hlt, hmem⟩ := allLeBlock_spec B M hB n (x / B) hrest
    refine ⟨?_, ?_⟩
    · have := Nat.mod_add_div x B
      have h1 : x % B < B := Nat.mod_lt x hB
      calc x = x % B + B * (x / B) := this.symm
        _ < B + B * (x / B) := by omega
        _ = B * (x / B + 1) := by ring
        _ ≤ B * B ^ n := Nat.mul_le_mul_left B hlt
        _ = B ^ (n + 1) := by rw [pow_succ']
    · intro v hv
      simp only [unpackBlock, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · exact hmod
      · exact hmem v hv'

lemma allLtBlock_spec (Bblk : ℕ) (xs : List ℕ) (h : allLtBlock Bblk xs = true) :
    ∀ x ∈ xs, x < Bblk := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [allLtBlock, Bool.and_eq_true, Nat.ble_eq] at h
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy'
    · omega
    · exact ih h.2 y hy'

lemma polyEval_unpackList (B k : ℕ) (xs : List ℕ) (hxs : ∀ x ∈ xs, x < B ^ k) :
    polyEval B (unpackList B k xs) = polyEval (B ^ k) xs := by
  induction xs with
  | nil => simp [unpackList, polyEval]
  | cons x xs ih =>
    simp only [unpackList, List.flatMap_cons]
    rw [polyEval_append, unpackBlock_length, polyEval_unpackBlock B k x (hxs x (by simp))]
    rw [← unpackList, ih (fun y hy => hxs y (by simp [hy]))]
    rfl

lemma unpackList_length (B k : ℕ) (xs : List ℕ) :
    (unpackList B k xs).length = xs.length * k := by
  induction xs with
  | nil => simp [unpackList]
  | cons x xs ih =>
    simp only [unpackList, List.flatMap_cons, List.length_append, unpackBlock_length,
      List.length_cons]
    rw [← unpackList, ih]
    ring

lemma unpackList_sum (B k : ℕ) (xs : List ℕ) :
    (unpackList B k xs).sum = sumList B k xs := by
  induction xs with
  | nil => simp [unpackList, sumList]
  | cons x xs ih =>
    simp only [unpackList, List.flatMap_cons, List.sum_append, unpackBlock_sum, sumList]
    rw [← unpackList, ih]

lemma unpackGroups_sum (B k : ℕ) (gs : List (List ℕ)) :
    (unpackGroups B k gs).sum = sumGroups B k gs := by
  induction gs with
  | nil => simp [unpackGroups, sumGroups]
  | cons g gs ih =>
    simp only [unpackGroups, List.flatMap_cons, List.sum_append, unpackList_sum, sumGroups]
    rw [← unpackGroups, ih]

lemma unpackGroups_length (B k m : ℕ) (gs : List (List ℕ)) (hm : ∀ g ∈ gs, g.length = m) :
    (unpackGroups B k gs).length = gs.length * (m * k) := by
  induction gs with
  | nil => simp [unpackGroups]
  | cons g gs ih =>
    simp only [unpackGroups, List.flatMap_cons, List.length_append, unpackList_length,
      List.length_cons]
    rw [hm g (by simp), ← unpackGroups, ih (fun g' hg' => hm g' (by simp [hg']))]
    ring

lemma allLeList_spec (B M k : ℕ) (hB : 0 < B) (xs : List ℕ)
    (h : allLeList B M k xs = true) :
    (∀ x ∈ xs, x < B ^ k) ∧ (∀ v ∈ unpackList B k xs, v ≤ M) := by
  induction xs with
  | nil => simp [unpackList]
  | cons x xs ih =>
    simp only [allLeList, Bool.and_eq_true] at h
    have ⟨hx1, hx2⟩ := allLeBlock_spec B M hB k x h.1
    have ⟨hxs1, hxs2⟩ := ih h.2
    refine ⟨?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact hx1
      · exact hxs1 y hy'
    · intro v hv
      simp only [unpackList, List.flatMap_cons, List.mem_append] at hv
      rcases hv with hv1 | hv2
      · exact hx2 v hv1
      · exact hxs2 v hv2

lemma allLeGroups_spec (B M k : ℕ) (hB : 0 < B) (gs : List (List ℕ))
    (h : allLeGroups B M k gs = true) :
    (∀ g ∈ gs, ∀ x ∈ g, x < B ^ k) ∧ (∀ v ∈ unpackGroups B k gs, v ≤ M) := by
  induction gs with
  | nil => simp [unpackGroups]
  | cons g gs ih =>
    simp only [allLeGroups, Bool.and_eq_true] at h
    have ⟨hg1, hg2⟩ := allLeList_spec B M k hB g h.1
    have ⟨hgs1, hgs2⟩ := ih h.2
    refine ⟨?_, ?_⟩
    · intro g' hg' x hx
      simp only [List.mem_cons] at hg'
      rcases hg' with rfl | hg''
      · exact hg1 x hx
      · exact hgs1 g' hg'' x hx
    · intro v hv
      simp only [unpackGroups, List.flatMap_cons, List.mem_append] at hv
      rcases hv with hv1 | hv2
      · exact hg2 v hv1
      · exact hgs2 v hv2

lemma allLtGroups_spec (Bblk : ℕ) (gs : List (List ℕ)) (h : allLtGroups Bblk gs = true) :
    ∀ g ∈ gs, ∀ x ∈ g, x < Bblk := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [allLtGroups, Bool.and_eq_true] at h
    intro g' hg' x hx
    simp only [List.mem_cons] at hg'
    rcases hg' with rfl | hg''
    · exact allLtBlock_spec Bblk g' h.1 x hx
    · exact ih h.2 g' hg'' x hx

lemma polyEval_unpackGroups (B k m : ℕ) (gs : List (List ℕ))
    (hm : ∀ g ∈ gs, g.length = m) (hm_le : m ≤ 256) (hgs_le : gs.length ≤ 256)
    (hlt : ∀ g ∈ gs, ∀ x ∈ g, x < B ^ k) :
    polyEval B (unpackGroups B k gs) = evalGroups (B ^ (k * m)) gs (B ^ k) := by
  have haux : ∀ (gs' : List (List ℕ)), (∀ g ∈ gs', g.length = m) →
      (∀ g ∈ gs', ∀ x ∈ g, x < B ^ k) →
      polyEval B (unpackGroups B k gs') = polyEval (B ^ (k * m)) (gs'.map (evalGroup (B ^ k))) := by
    intro gs' hm' hlt'
    induction gs' with
    | nil => simp [unpackGroups, polyEval]
    | cons g gs'' ih =>
      simp only [unpackGroups, List.flatMap_cons, List.map_cons, polyEval]
      rw [polyEval_append, unpackList_length, hm' g (by simp)]
      rw [polyEval_unpackList B k g (hlt' g (by simp))]
      rw [← unpackGroups, ih (fun g' hg' => hm' g' (by simp [hg']))
        (fun g' hg' => hlt' g' (by simp [hg']))]
      have hg_eval : evalGroup (B ^ k) g = polyEval (B ^ k) g := by
        unfold evalGroup
        apply evalBlocksAux_eq_polyEval
        rw [hm' g (by simp)]
        omega
      rw [hg_eval, mul_comm m k]
  rw [haux gs hm hlt]
  unfold evalGroups
  rw [evalBlocksAux_eq_polyEval]
  simpa using hgs_le

/- ## Part 2: Kronecker convolution uniqueness -/

def listConv (a : List ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin a.length, ∑ j : Fin a.length, if i.val + j.val = k then a[i] * a[j] else 0

lemma list_sum_eq_fin_sum (a : List ℕ) : a.sum = ∑ i : Fin a.length, a[i] := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, ih]
    change x + ∑ i : Fin xs.length, xs[i] = ∑ i : Fin (xs.length + 1), (x :: xs)[i]
    rw [Fin.sum_univ_succ]
    rfl

lemma polyEval_eq_fin_sum (B : ℕ) (a : List ℕ) :
    polyEval B a = ∑ i : Fin a.length, a[i] * B ^ i.val := by
  induction a with
  | nil => simp [polyEval]
  | cons x xs ih =>
    rw [polyEval, ih, Finset.mul_sum]
    change x + ∑ i : Fin xs.length, B * (xs[i] * B ^ i.val) =
      ∑ i : Fin (xs.length + 1), (x :: xs)[i] * B ^ i.val
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    change x + ∑ i : Fin xs.length, B * (xs[i] * B ^ i.val) =
      x + ∑ i : Fin xs.length, xs[i] * B ^ (i.val + 1)
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ']
    ring

lemma polyEval_eq_range_sum (B : ℕ) (a : List ℕ) :
    polyEval B a = ∑ k ∈ Finset.range a.length, a.getD k 0 * B ^ k := by
  rw [polyEval_eq_fin_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [List.getD_eq_getElem?_getD, i.isLt]

lemma polyEval_sq_eq_sum_listConv (B : ℕ) (a : List ℕ) :
    polyEval B a * polyEval B a = ∑ k ∈ Finset.range (2 * a.length), listConv a k * B ^ k := by
  rw [polyEval_eq_fin_sum, Finset.sum_mul_sum]
  calc ∑ i : Fin a.length, ∑ j : Fin a.length, (a[i] * B ^ i.val) * (a[j] * B ^ j.val)
      = ∑ i : Fin a.length, ∑ j : Fin a.length, (a[i] * a[j]) * B ^ (i.val + j.val) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [pow_add]; ring
    _ = ∑ i : Fin a.length, ∑ j : Fin a.length,
          ∑ k ∈ Finset.range (2 * a.length),
            if i.val + j.val = k then (a[i] * a[j]) * B ^ k else 0 := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_ite_eq]
        have hlt : i.val + j.val ∈ Finset.range (2 * a.length) := by
          simp only [Finset.mem_range]; omega
        simp [hlt]
    _ = ∑ k ∈ Finset.range (2 * a.length), listConv a k * B ^ k := by
        conv_lhs =>
          arg 2; ext i
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        simp only [listConv, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> ring

lemma listConv_le_sum_sq (a : List ℕ) (k : ℕ) :
    listConv a k ≤ a.sum * a.sum := by
  rw [list_sum_eq_fin_sum, Finset.sum_mul_sum]
  unfold listConv
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

lemma base_digits_unique (B : ℕ) : ∀ (L : ℕ) (u v : ℕ → ℕ),
    (∀ k < L, u k < B) → (∀ k < L, v k < B) →
    (∑ k ∈ Finset.range L, u k * B ^ k) = (∑ k ∈ Finset.range L, v k * B ^ k) →
    ∀ k < L, u k = v k
  | 0, _, _, _, _, _, _, hk => by omega
  | L + 1, u, v, hu, hv, heq, k, hk => by
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hu 0 (by omega))
    have hsum_split : ∀ (f : ℕ → ℕ),
        ∑ j ∈ Finset.range (L + 1), f j * B ^ j =
        f 0 + B * ∑ j ∈ Finset.range L, f (j + 1) * B ^ j := by
      intro f
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Finset.mul_sum]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      rw [pow_succ']; ring
    rw [hsum_split u, hsum_split v] at heq
    have h0 : u 0 = v 0 := by
      have hm := congrArg (· % B) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (hu 0 (by omega)), Nat.mod_eq_of_lt (hv 0 (by omega))] at hm
      exact hm
    have htail : ∑ j ∈ Finset.range L, u (j + 1) * B ^ j =
        ∑ j ∈ Finset.range L, v (j + 1) * B ^ j := by
      rw [h0] at heq
      exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel heq)
    cases k with
    | zero => exact h0
    | succ k' =>
      exact base_digits_unique B L (fun j => u (j + 1)) (fun j => v (j + 1))
        (fun j hj => hu (j + 1) (by omega)) (fun j hj => hv (j + 1) (by omega))
        htail k' (by omega)

lemma listConv_le_of_kronecker (B M : ℕ) (a q : List ℕ)
    (hq_len : q.length = 2 * a.length)
    (hS : a.sum * a.sum < B)
    (hM_lt : M < B)
    (hq_le : ∀ v ∈ q, v ≤ M)
    (hmul : polyEval B a * polyEval B a = polyEval B q) :
    ∀ k < 2 * a.length, listConv a k ≤ M := by
  rw [polyEval_sq_eq_sum_listConv, polyEval_eq_range_sum, hq_len] at hmul
  have heq := base_digits_unique B (2 * a.length) (listConv a) (fun k => q.getD k 0)
    (fun k _ => lt_of_le_of_lt (listConv_le_sum_sq a k) hS)
    (fun k hk => by
      have hk' : k < q.length := hq_len ▸ hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
      exact lt_of_le_of_lt (hq_le (q[k]) (List.getElem_mem hk')) hM_lt)
    hmul
  intro k hk
  rw [heq k hk]
  have hk' : k < q.length := hq_len ▸ hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
  exact hq_le (q[k]) (List.getElem_mem hk')

/- ## Part 3: Measure-theoretic step-function bridge to `C1a` -/

noncomputable def binInterval (N : ℕ) (i : ℕ) : Set ℝ :=
  Set.Ico (-1 / 4 + (i : ℝ) / (2 * (N : ℝ))) (-1 / 4 + ((i : ℝ) + 1) / (2 * (N : ℝ)))

noncomputable def stepFun (a : List ℕ) (x : ℝ) : ℝ :=
  ∑ i : Fin a.length, (binInterval a.length i.val).indicator (fun _ => (a[i] : ℝ)) x

lemma stepFun_nonneg (a : List ℕ) : 0 ≤ stepFun a := by
  intro x
  apply Finset.sum_nonneg
  intro i _
  exact Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) x

lemma stepFun_memLp (a : List ℕ) : MemLp (stepFun a) 2 volume := by
  have h : ∀ s : Finset (Fin a.length),
      MemLp (fun x => ∑ i ∈ s,
        (binInterval a.length i.val).indicator (fun _ => (a[i] : ℝ)) x) 2 volume := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      have hfun : (fun x => ∑ j ∈ s.cons i hi,
          (binInterval a.length j.val).indicator (fun _ => (a[j] : ℝ)) x) =
          (fun x => (binInterval a.length i.val).indicator (fun _ => (a[i] : ℝ)) x +
            ∑ j ∈ s, (binInterval a.length j.val).indicator (fun _ => (a[j] : ℝ)) x) := by
        ext x; exact Finset.sum_cons hi
      rw [hfun]
      have hm : MeasurableSet (binInterval a.length i.val) := measurableSet_Ico
      have hfin : volume (binInterval a.length i.val) ≠ ⊤ := by simp [binInterval]
      exact (memLp_indicator_const 2 hm (a[i] : ℝ) (Or.inr hfin)).add ih
  exact h Finset.univ

lemma integral_stepFun (a : List ℕ) (hN : 0 < a.length) :
    ∫ x in (-1 / 4 : ℝ)..(1 / 4 : ℝ), stepFun a x =
      (a.sum : ℝ) / (2 * (a.length : ℝ)) := by
  have hNpos : (0 : ℝ) < (a.length : ℝ) := Nat.cast_pos.mpr hN
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)]
  rw [setIntegral_congr_set Ico_ae_eq_Ioc.symm]
  unfold stepFun
  rw [integral_finsetSum]
  · have hterm : ∀ i : Fin a.length,
        ∫ x in Ico (-1 / 4 : ℝ) (1 / 4),
          (binInterval a.length i.val).indicator (fun _ => (a[i] : ℝ)) x =
        (a[i] : ℝ) / (2 * (a.length : ℝ)) := by
      intro i
      have hsub : binInterval a.length i.val ⊆ Ico (-1 / 4 : ℝ) (1 / 4) := by
        intro x hx
        simp only [binInterval, Set.mem_Ico] at hx ⊢
        have hi1 : (i.val : ℝ) + 1 ≤ (a.length : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt i.isLt
        have h1 : 0 ≤ (i.val : ℝ) / (2 * (a.length : ℝ)) := by positivity
        have h2 : ((i.val : ℝ) + 1) / (2 * (a.length : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        constructor <;> linarith
      have hm : MeasurableSet (binInterval a.length i.val) := measurableSet_Ico
      rw [setIntegral_indicator hm, Set.inter_eq_right.mpr hsub]
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      have hvol : (volume (binInterval a.length i.val)).toReal = 1 / (2 * (a.length : ℝ)) := by
        unfold binInterval
        rw [Real.volume_Ico, ENNReal.toReal_ofReal (by
          have : (0 : ℝ) < 1 / (2 * (a.length : ℝ)) := by positivity
          linarith [add_div (i.val : ℝ) 1 (2 * (a.length : ℝ))])]
        ring
      rw [hvol]
      ring
    simp_rw [hterm, ← Finset.sum_div]
    congr 1
    have hsum : (a.sum : ℝ) = ∑ i : Fin a.length, (a[i] : ℝ) := by
      rw [list_sum_eq_fin_sum, Nat.cast_sum]
    exact hsum.symm
  · intro i _
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (hs := by simp)) |>.integrableOn

lemma tent_sum_le_one (u : ℝ) (L : ℕ) :
    ∑ k ∈ Finset.range L, max (0 : ℝ) (1 - |u - ((k : ℝ) + 1)|) ≤ 1 := by
  let m : ℤ := ⌊u⌋
  have hm_le : (m : ℝ) ≤ u := Int.floor_le u
  have hm_lt : u < (m : ℝ) + 1 := Int.lt_floor_add_one u
  have hzero : ∀ k : ℕ, ((k : ℤ) + 1 ≠ m) → ((k : ℤ) + 1 ≠ m + 1) →
      max (0 : ℝ) (1 - |u - ((k : ℝ) + 1)|) = 0 := by
    intro k h1 h2
    apply max_eq_left
    have hcases : (k : ℤ) + 1 ≤ m - 1 ∨ m + 2 ≤ (k : ℤ) + 1 := by omega
    rcases hcases with hle | hge
    · have hle' : (k : ℝ) + 1 ≤ (m : ℝ) - 1 := by exact_mod_cast hle
      have : 1 ≤ u - ((k : ℝ) + 1) := by linarith
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hge' : (m : ℝ) + 2 ≤ (k : ℝ) + 1 := by exact_mod_cast hge
      have : 1 ≤ ((k : ℝ) + 1) - u := by linarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
  -- Bound by sum over at most the two indices k with k + 1 = m or k + 1 = m + 1
  let f : ℕ → ℝ := fun k => max (0 : ℝ) (1 - |u - ((k : ℝ) + 1)|)
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k => le_max_left _ _
  have hval_m : ∀ k : ℕ, (k : ℤ) + 1 = m → f k = 1 - (u - (m : ℝ)) := by
    intro k hk
    have hk' : (k : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hk
    simp only [f, hk', abs_of_nonneg (sub_nonneg.mpr hm_le)]
    exact max_eq_right (by linarith)
  have hval_m1 : ∀ k : ℕ, (k : ℤ) + 1 = m + 1 → f k = u - (m : ℝ) := by
    intro k hk
    have hk' : (k : ℝ) + 1 = (m : ℝ) + 1 := by exact_mod_cast hk
    simp only [f, hk']
    have : |u - ((m : ℝ) + 1)| = (m : ℝ) + 1 - u := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [this]
    have h1 : 1 - ((m : ℝ) + 1 - u) = u - (m : ℝ) := by ring
    rw [h1]
    exact max_eq_right (by linarith)
  -- Split the finite sum into two possible surviving indices: (m - 1).toNat and m.toNat
  let S : Finset ℕ := {(m - 1).toNat, m.toNat}
  have hsub : ∑ k ∈ Finset.range L, f k ≤ ∑ k ∈ S, f k := by
    calc ∑ k ∈ Finset.range L, f k
        = ∑ k ∈ (Finset.range L) ∩ S, f k := by
          symm
          apply Finset.sum_subset Finset.inter_subset_left
          intro k hk hnot
          apply hzero k
          · intro h1
            apply hnot
            rw [Finset.mem_inter]
            refine ⟨hk, ?_⟩
            simp only [S, Finset.mem_insert, Finset.mem_singleton]
            left; omega
          · intro h2
            apply hnot
            rw [Finset.mem_inter]
            refine ⟨hk, ?_⟩
            simp only [S, Finset.mem_insert, Finset.mem_singleton]
            right; omega
      _ ≤ ∑ k ∈ S, f k :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun k _ _ => hf_nonneg k)
  refine hsub.trans ?_
  by_cases hm_pos : 1 ≤ m
  · have hne : (m - 1).toNat ≠ m.toNat := by omega
    rw [Finset.sum_pair hne]
    have h1 : (((m - 1).toNat : ℤ) + 1) = m := by omega
    have h2 : ((m.toNat : ℤ) + 1) = m + 1 := by omega
    rw [hval_m _ h1, hval_m1 _ h2]
    linarith
  · by_cases hm0 : m = 0
    · simp only [S, hm0, zero_sub, Int.toNat_of_nonpos (by decide : (-1 : ℤ) ≤ 0), Int.toNat_zero,
        Finset.pair_eq_singleton, Finset.sum_singleton]
      rw [hval_m1 0 (by omega)]
      rw [hm0] at hm_lt ⊢
      simp only [Int.cast_zero, sub_zero] at hm_lt ⊢
      linarith
    · -- m ≤ -1: both elements of S are 0, and f 0 = 0 since 1 ≠ m and 1 ≠ m + 1
      have hm_le_neg1 : m ≤ -1 := by omega
      have h1 : (m - 1).toNat = 0 := Int.toNat_of_nonpos (by omega)
      have h2 : m.toNat = 0 := Int.toNat_of_nonpos (by omega)
      simp only [S, h1, h2, Finset.pair_eq_singleton, Finset.sum_singleton]
      dsimp only [f]
      rw [hzero 0 (by omega) (by omega)]
      norm_num

lemma volume_inter_bin_le (N : ℕ) (hN : 0 < N) (t : ℝ) (i j : ℕ) :
    (volume (binInterval N i ∩ {x : ℝ | t - x ∈ binInterval N j})).toReal ≤
      max (0 : ℝ) (1 - |2 * (N : ℝ) * (t + 1 / 2) - (((i + j : ℕ) : ℝ) + 1)|) /
        (2 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set δ : ℝ := 1 / (2 * (N : ℝ))
  have hδpos : 0 < δ := by positivity
  set L : ℝ := max (-1 / 4 + (i : ℝ) * δ) (t + 1 / 4 - ((j : ℝ) + 1) * δ)
  set R : ℝ := min (-1 / 4 + ((i : ℝ) + 1) * δ) (t + 1 / 4 - (j : ℝ) * δ)
  have hsub : binInterval N i ∩ {x : ℝ | t - x ∈ binInterval N j} ⊆ Set.Icc L R := by
    intro x ⟨hx1, hx2⟩
    simp only [binInterval, Set.mem_Ico, Set.mem_ofPred_eq] at hx1 hx2
    simp only [Set.mem_Icc, L, R, max_le_iff, le_min_iff]
    have hdiv : ∀ r : ℝ, r / (2 * (N : ℝ)) = r * δ := fun r => by simp [δ, div_eq_mul_inv]
    simp only [hdiv] at hx1 hx2
    exact ⟨⟨hx1.1, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hvol_le : (volume (binInterval N i ∩ {x : ℝ | t - x ∈ binInterval N j})).toReal ≤
      (volume (Set.Icc L R)).toReal :=
    ENNReal.toReal_mono (by simp) (measure_mono hsub)
  refine hvol_le.trans ?_
  rw [Real.volume_Icc]
  have hRL : R - L = (1 - |2 * (N : ℝ) * (t + 1 / 2) - (((i + j : ℕ) : ℝ) + 1)|) * δ := by
    set u : ℝ := 2 * (N : ℝ) * (t + 1 / 2)
    have ht : t + 1 / 4 = -1 / 4 + u * δ := by
      simp only [u, δ]
      field_simp
      ring
    have hL : L = -1 / 4 + max (i : ℝ) (u - (j : ℝ) - 1) * δ := by
      have harg : t + 1 / 4 - ((j : ℝ) + 1) * δ = -1 / 4 + (u - (j : ℝ) - 1) * δ := by
        rw [ht]; ring
      simp only [L, harg]
      rw [← add_max, max_mul_of_nonneg _ _ hδpos.le]
    have hR : R = -1 / 4 + min ((i : ℝ) + 1) (u - (j : ℝ)) * δ := by
      have harg : t + 1 / 4 - (j : ℝ) * δ = -1 / 4 + (u - (j : ℝ)) * δ := by
        rw [ht]; ring
      simp only [R, harg]
      rw [← add_min, min_mul_of_nonneg _ _ hδpos.le]
    rw [hR, hL]
    have hkey : min ((i : ℝ) + 1) (u - (j : ℝ)) - max (i : ℝ) (u - (j : ℝ) - 1) =
        1 - |u - (((i + j : ℕ) : ℝ) + 1)| := by
      push_cast
      set d : ℝ := u - ((i : ℝ) + (j : ℝ) + 1)
      have h1 : u - (j : ℝ) = (i : ℝ) + 1 + d := by simp only [d]; ring
      have h2 : u - (j : ℝ) - 1 = (i : ℝ) + d := by simp only [d]; ring
      rw [h2, h1]
      rcases le_or_gt 0 d with hd | hd
      · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg hd]; ring
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_neg hd]; ring
    calc (-1 / 4 + min ((i : ℝ) + 1) (u - (j : ℝ)) * δ) -
          (-1 / 4 + max (i : ℝ) (u - (j : ℝ) - 1) * δ)
        = (min ((i : ℝ) + 1) (u - (j : ℝ)) - max (i : ℝ) (u - (j : ℝ) - 1)) * δ := by ring
      _ = (1 - |u - (((i + j : ℕ) : ℝ) + 1)|) * δ := by rw [hkey]
  have htoReal : (ENNReal.ofReal (R - L)).toReal = max (0 : ℝ) (R - L) := by
    rcases le_or_gt 0 (R - L) with h | h
    · rw [ENNReal.toReal_ofReal h, max_eq_right h]
    · rw [ENNReal.ofReal_of_nonpos h.le, ENNReal.toReal_zero, max_eq_left h.le]
  rw [htoReal, hRL]
  calc max (0 : ℝ) ((1 - |2 * (N : ℝ) * (t + 1 / 2) - (((i + j : ℕ) : ℝ) + 1)|) * δ)
      = max (0 * δ) ((1 - |2 * (N : ℝ) * (t + 1 / 2) - (((i + j : ℕ) : ℝ) + 1)|) * δ) := by simp
    _ = max (0 : ℝ) (1 - |2 * (N : ℝ) * (t + 1 / 2) - (((i + j : ℕ) : ℝ) + 1)|) * δ :=
        (max_mul_of_nonneg _ _ hδpos.le).symm
    _ = max (0 : ℝ) (1 - |2 * (N : ℝ) * (t + 1 / 2) - (((i + j : ℕ) : ℝ) + 1)|) / (2 * (N : ℝ)) := by
        simp [δ, div_eq_mul_inv]
    _ ≤ _ := le_rfl

lemma autoconv_stepFun_le (a : List ℕ) (M : ℕ) (hN : 0 < a.length)
    (hconv : ∀ k < 2 * a.length, listConv a k ≤ M) (t : ℝ) :
    ∫ x, stepFun a (t - x) * stepFun a x ≤ (M : ℝ) / (2 * (a.length : ℝ)) := by
  have hNpos : (0 : ℝ) < (a.length : ℝ) := Nat.cast_pos.mpr hN
  have hexpand : ∀ x : ℝ, stepFun a (t - x) * stepFun a x =
      ∑ i : Fin a.length, ∑ j : Fin a.length,
        (binInterval a.length i.val ∩ {y : ℝ | t - y ∈ binInterval a.length j.val}).indicator
          (fun _ => ((a[i] * a[j] : ℕ) : ℝ)) x := by
    intro x
    unfold stepFun
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases hi : x ∈ binInterval a.length i.val <;>
      by_cases hj : t - x ∈ binInterval a.length j.val
    · simp [hi, hj, mul_comm]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  simp_rw [hexpand]
  have hint : ∀ i j : Fin a.length,
      Integrable ((binInterval a.length i.val ∩ {y : ℝ | t - y ∈ binInterval a.length j.val}).indicator
        (fun _ => ((a[i] * a[j] : ℕ) : ℝ))) volume := by
    intro i j
    have hm1 : MeasurableSet (binInterval a.length i.val) := measurableSet_Ico
    have hm2 : MeasurableSet {y : ℝ | t - y ∈ binInterval a.length j.val} :=
      (measurable_const.sub measurable_id) measurableSet_Ico
    refine (integrable_indicator_iff (hm1.inter hm2)).mpr ?_
    refine integrableOn_const (hs := ?_)
    exact ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by simp [binInterval]))
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  have hterm : ∀ i : Fin a.length,
      ∫ x, ∑ j : Fin a.length,
        (binInterval a.length i.val ∩ {y : ℝ | t - y ∈ binInterval a.length j.val}).indicator
          (fun _ => ((a[i] * a[j] : ℕ) : ℝ)) x =
      ∑ j : Fin a.length,
        ((a[i] * a[j] : ℕ) : ℝ) *
          (volume (binInterval a.length i.val ∩ {y : ℝ | t - y ∈ binInterval a.length j.val})).toReal := by
    intro i
    rw [integral_finsetSum _ (fun j _ => hint i j)]
    apply Finset.sum_congr rfl; intro j _
    have hm : MeasurableSet (binInterval a.length i.val ∩ {y : ℝ | t - y ∈ binInterval a.length j.val}) :=
      measurableSet_Ico.inter ((measurable_const.sub measurable_id) measurableSet_Ico)
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
  simp_rw [hterm]
  set u : ℝ := 2 * (a.length : ℝ) * (t + 1 / 2)
  set K : ℕ → ℝ := fun k => max (0 : ℝ) (1 - |u - ((k : ℝ) + 1)|)
  calc ∑ i : Fin a.length, ∑ j : Fin a.length,
        ((a[i] * a[j] : ℕ) : ℝ) *
          (volume (binInterval a.length i.val ∩ {y : ℝ | t - y ∈ binInterval a.length j.val})).toReal
      ≤ ∑ i : Fin a.length, ∑ j : Fin a.length,
          ((a[i] * a[j] : ℕ) : ℝ) * (K (i.val + j.val) / (2 * (a.length : ℝ))) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        exact mul_le_mul_of_nonneg_left (volume_inter_bin_le a.length hN t i.val j.val)
          (Nat.cast_nonneg _)
    _ = (∑ i : Fin a.length, ∑ j : Fin a.length,
          ((a[i] * a[j] : ℕ) : ℝ) * K (i.val + j.val)) / (2 * (a.length : ℝ)) := by
        simp_rw [← mul_div_assoc, ← Finset.sum_div]
    _ = (∑ k ∈ Finset.range (2 * a.length),
          (listConv a k : ℝ) * K k) / (2 * (a.length : ℝ)) := by
        congr 1
        have hre : ∀ i j : Fin a.length,
            ((a[i] * a[j] : ℕ) : ℝ) * K (i.val + j.val) =
            ∑ k ∈ Finset.range (2 * a.length),
              if i.val + j.val = k then ((a[i] * a[j] : ℕ) : ℝ) * K k else 0 := by
          intro i j
          rw [Finset.sum_ite_eq]
          have : i.val + j.val ∈ Finset.range (2 * a.length) := by
            simp only [Finset.mem_range]; omega
          simp [this]
        simp_rw [hre]
        conv_lhs =>
          arg 2; ext i
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        simp only [listConv, Nat.cast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> simp
    _ ≤ (∑ k ∈ Finset.range (2 * a.length), (M : ℝ) * K k) / (2 * (a.length : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Finset.sum_le_sum; intro k hk
        rw [Finset.mem_range] at hk
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hconv k hk)) (le_max_left _ _)
    _ = ((M : ℝ) * ∑ k ∈ Finset.range (2 * a.length), K k) / (2 * (a.length : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ ((M : ℝ) * 1) / (2 * (a.length : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (tent_sum_le_one u (2 * a.length)) (Nat.cast_nonneg _)
    _ = (M : ℝ) / (2 * (a.length : ℝ)) := by ring

lemma zero_mem_c1a_set :
    (0 : ℝ) ∈ {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
      C * (∫ x in (-1 / 4)..(1 / 4), f x) ^ 2
        ≤ sSup {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)}} := by
  intro f hf0 hf2
  simp only [zero_mul]
  have hbdd : BddAbove {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)} := by
    refine ⟨∫ x, f x ^ 2, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    have hsq : Integrable (fun x => f x ^ 2) volume := hf2.integrable_sq
    have hsq_t : Integrable (fun x => f (t - x) ^ 2) volume :=
      hsq.comp_sub_left t
    have hf2_t : MemLp (fun x => f (t - x)) 2 volume :=
      hf2.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)
    have hmul : Integrable (fun x => f (t - x) * f x) volume :=
      hf2_t.integrable_mul hf2
    have hpt : ∀ x, f (t - x) * f x ≤ (f (t - x) ^ 2 + f x ^ 2) / 2 := by
      intro x
      nlinarith [sq_nonneg (f (t - x) - f x)]
    calc ∫ x, f (t - x) * f x
        ≤ ∫ x, (f (t - x) ^ 2 + f x ^ 2) / 2 :=
          integral_mono hmul ((hsq_t.add hsq).div_const 2) hpt
      _ = ((∫ x, f (t - x) ^ 2) + (∫ x, f x ^ 2)) / 2 := by
          rw [integral_div, integral_add hsq_t hsq]
      _ = ∫ x, f x ^ 2 := by
          rw [MeasureTheory.integral_sub_left_eq_self (fun x => f x ^ 2) volume t]
          ring
  have hmem0 : (∫ x, f (0 - x) * f x) ∈ {∫ x, f (t - x) * f x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)} :=
    ⟨0, by norm_num, rfl⟩
  have h0_nonneg : 0 ≤ ∫ x, f (0 - x) * f x :=
    integral_nonneg (fun x => mul_nonneg (hf0 (0 - x)) (hf0 x))
  exact h0_nonneg.trans (le_csSup hbdd hmem0)

lemma c1a_le_of_stepFun (a : List ℕ) (M : ℕ) (hN : 0 < a.length) (hS : 0 < a.sum)
    (hconv : ∀ k < 2 * a.length, listConv a k ≤ M) :
    C1a ≤ (2 * (a.length : ℝ) * (M : ℝ)) / ((a.sum : ℝ) ^ 2) := by
  unfold C1a
  refine csSup_le ⟨0, zero_mem_c1a_set⟩ ?_
  intro C hC
  have hspec := hC (stepFun_nonneg a) (stepFun_memLp a)
  rw [integral_stepFun a hN] at hspec
  have hsup_le : sSup {∫ x, stepFun a (t - x) * stepFun a x | t ∈ Icc (-1 / 2 : ℝ) (1 / 2)} ≤
      (M : ℝ) / (2 * (a.length : ℝ)) := by
    apply csSup_le
    · exact ⟨_, 0, by norm_num, rfl⟩
    · rintro _ ⟨t, _, rfl⟩
      exact autoconv_stepFun_le a M hN hconv t
  have hcomb : C * ((a.sum : ℝ) / (2 * (a.length : ℝ))) ^ 2 ≤
      (M : ℝ) / (2 * (a.length : ℝ)) := hspec.trans hsup_le
  have hNpos : (0 : ℝ) < (a.length : ℝ) := Nat.cast_pos.mpr hN
  have hSpos : (0 : ℝ) < (a.sum : ℝ) := Nat.cast_pos.mpr hS
  have hden_pos : 0 < ((a.sum : ℝ) / (2 * (a.length : ℝ))) ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (a.sum : ℝ) ^ 2)]
  have hmul : C * (a.sum : ℝ) ^ 2 / (2 * (a.length : ℝ)) ^ 2 ≤ (M : ℝ) / (2 * (a.length : ℝ)) := by
    simpa [div_pow, mul_div_assoc] using hcomb
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hmul
  nlinarith

/-- Master theorem: Kronecker-verified block witness implies `C1a ≤ bound`. -/
lemma c1a_le_of_kronecker
    (B Bblk Bgrp k m S M : ℕ) (pGroups qGroups : List (List ℕ)) (bound : ℝ)
    (hB : 0 < B)
    (hBblk : Bblk = B ^ k)
    (hBgrp : Bgrp = Bblk ^ m)
    (hm_le : m ≤ 256)
    (hp_len : pGroups.length ≤ 256)
    (hq_len : qGroups.length = 2 * pGroups.length)
    (hq_le : qGroups.length ≤ 256)
    (hp_inner : ∀ g ∈ pGroups, g.length = m)
    (hq_inner : ∀ g ∈ qGroups, g.length = m)
    (hN_pos : 0 < pGroups.length * (m * k))
    (hS_pos : 0 < S)
    (hS_sq_lt : S * S < B)
    (hM_lt : M < B)
    (hp_lt : allLtGroups Bblk pGroups = true)
    (hsum : sumGroups B k pGroups = S)
    (hle : allLeGroups B M k qGroups = true)
    (hmul : evalGroups Bgrp pGroups Bblk * evalGroups Bgrp pGroups Bblk =
            evalGroups Bgrp qGroups Bblk)
    (hbound : (2 * ((pGroups.length * (m * k) : ℕ) : ℝ) * (M : ℝ)) / ((S : ℝ) ^ 2) ≤ bound) :
    C1a ≤ bound := by
  set a := unpackGroups B k pGroups
  set c := unpackGroups B k qGroups
  have hBgrp' : Bgrp = B ^ (k * m) := by rw [hBgrp, hBblk, ← pow_mul]
  have ha_len : a.length = pGroups.length * (m * k) := unpackGroups_length B k m pGroups hp_inner
  have hc_len : c.length = 2 * a.length := by
    rw [unpackGroups_length B k m qGroups hq_inner, ha_len, hq_len]; ring
  have ha_sum : a.sum = S := by rw [unpackGroups_sum, hsum]
  have hp_lt' : ∀ g ∈ pGroups, ∀ x ∈ g, x < B ^ k := by
    rw [← hBblk]; exact allLtGroups_spec Bblk pGroups hp_lt
  have ⟨hq_lt', hc_le⟩ := allLeGroups_spec B M k hB qGroups hle
  have hpa : polyEval B a = evalGroups Bgrp pGroups Bblk := by
    rw [hBblk, hBgrp']
    exact polyEval_unpackGroups B k m pGroups hp_inner hm_le hp_len hp_lt'
  have hqc : polyEval B c = evalGroups Bgrp qGroups Bblk := by
    rw [hBblk, hBgrp']
    exact polyEval_unpackGroups B k m qGroups hq_inner hm_le hq_le hq_lt'
  have hpoly_mul : polyEval B a * polyEval B a = polyEval B c := by
    rw [hpa, hqc, hmul]
  have hconv : ∀ idx < 2 * a.length, listConv a idx ≤ M :=
    listConv_le_of_kronecker B M a c hc_len (ha_sum.symm ▸ hS_sq_lt) hM_lt hc_le hpoly_mul
  have hc1a := c1a_le_of_stepFun a M (ha_len.symm ▸ hN_pos) (ha_sum.symm ▸ hS_pos) hconv
  rw [ha_len, ha_sum] at hc1a
  exact hc1a.trans hbound

end AutoconvolutionUpperBound

end Constant1a
