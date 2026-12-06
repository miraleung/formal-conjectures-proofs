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

/-!
# Disproof of the Block-Design Variant of Erdős Problem 664

We disprove `Erdos664.erdos_664.variants.block_design` by exhibiting, for `c = 1/4` and every
`K : ℕ`, a pairwise balanced block design `(R, {L ∩ R : L ∈ PG(2, q)})` obtained as a subset
`R ⊆ PG(2, q)` of the finite projective plane of large prime order `q` such that every block has
size strictly greater than `(1/4) √|R|`, yet every transversal `B ⊆ R` meets some block in more
than `K` points.

The proof consists of four self-contained parts:
1. Explicit coordinates and incidence axioms for `PG(2, q)` (`q` prime).
2. An inductive weighted hypergraph container lemma (Scythe reduction + Kleitman–Winston base case).
3. Application to the line-degree-normalized `(K + 1)`-uniform collinearity hypergraph on subsets
   `C ⊆ PG(2, q)` of size `> 6 K q`, yielding `exp(o(q))` containers of size `≤ 6 K q`.
4. Pure `Finset.powerset` counting over `R ⊆ PG(2, q)`: an elementary `(16 / 27)^{(q+1)/4}`
   binomial tail for block sizes and greedy pairwise-disjoint light-line intersections per container.

Following the projective-plane container framework of Jiaxi Nie, *Block Designs with Large
Transversal–Block Intersections* (`arXiv:2609.07736`, 2026).
-/

open Finset Real Filter

namespace Erdos664BlockDesign

/-! ### Part 1: Explicit Finite Projective Plane `PG(2, q)` -/

section ProjectivePlane

/-- Canonical points (and dually lines) of the projective plane `PG(2, q)`:
`aff x y` represents `(x, y, 1)`, `inf x` represents `(x, 1, 0)`, and `apex` represents `(1, 0, 0)`. -/
private inductive PG (q : ℕ) : Type
  | aff (x y : ZMod q)
  | inf (x : ZMod q)
  | apex
  deriving DecidableEq

private def pgEquivSum (q : ℕ) : PG q ≃ (ZMod q × ZMod q) ⊕ ZMod q ⊕ Unit where
  toFun
    | .aff x y => Sum.inl (x, y)
    | .inf x => Sum.inr (Sum.inl x)
    | .apex => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (x, y) => .aff x y
    | Sum.inr (Sum.inl x) => .inf x
    | Sum.inr (Sum.inr ()) => .apex
  left_inv p := by cases p <;> rfl
  right_inv s := by rcases s with ⟨x, y⟩ | x | ⟨⟩ <;> rfl

private instance instFintypePG (q : ℕ) [NeZero q] : Fintype (PG q) :=
  Fintype.ofEquiv _ (pgEquivSum q).symm

private theorem card_PG (q : ℕ) [NeZero q] : Fintype.card (PG q) = q ^ 2 + q + 1 := by
  rw [Fintype.card_congr (pgEquivSum q)]
  simp [ZMod.card]
  ring

private def coord {q : ℕ} : PG q → ZMod q × ZMod q × ZMod q
  | .aff x y => (x, y, 1)
  | .inf x => (x, 1, 0)
  | .apex => (1, 0, 0)

private def dot {q : ℕ} (u v : ZMod q × ZMod q × ZMod q) : ZMod q :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

private def cross {q : ℕ} (u v : ZMod q × ZMod q × ZMod q) : ZMod q × ZMod q × ZMod q :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

private def inc {q : ℕ} (p l : PG q) : Prop :=
  dot (coord p) (coord l) = 0

private instance instDecidableRelInc {q : ℕ} : DecidableRel (@inc q) :=
  fun p l => inferInstanceAs (Decidable (dot (coord p) (coord l) = 0))

private theorem inc_comm {q : ℕ} (p l : PG q) : inc p l ↔ inc l p := by
  simp only [inc, dot]
  have h : (coord p).1 * (coord l).1 + (coord p).2.1 * (coord l).2.1 +
      (coord p).2.2 * (coord l).2.2 =
      (coord l).1 * (coord p).1 + (coord l).2.1 * (coord p).2.1 +
      (coord l).2.2 * (coord p).2.2 := by ring
  rw [h]

private def linePts {q : ℕ} [NeZero q] (l : PG q) : Finset (PG q) :=
  Finset.univ.filter (fun p => inc p l)

private theorem mem_linePts {q : ℕ} [NeZero q] {p l : PG q} :
    p ∈ linePts l ↔ inc p l := by
  simp [linePts]

private theorem dot_cross_left {q : ℕ} (u v : ZMod q × ZMod q × ZMod q) :
    dot u (cross u v) = 0 := by
  simp only [dot, cross]; ring

private theorem dot_cross_right {q : ℕ} (u v : ZMod q × ZMod q × ZMod q) :
    dot v (cross u v) = 0 := by
  simp only [dot, cross]; ring

private theorem cross_cross_eq {q : ℕ} (u v w : ZMod q × ZMod q × ZMod q) :
    cross (cross u v) w =
      (dot u w * v.1 - dot v w * u.1,
       dot u w * v.2.1 - dot v w * u.2.1,
       dot u w * v.2.2 - dot v w * u.2.2) := by
  simp only [cross, dot]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private noncomputable def normVec {q : ℕ} [Fact q.Prime]
    (u : ZMod q × ZMod q × ZMod q) : PG q :=
  if u.2.2 ≠ 0 then .aff (u.1 * u.2.2⁻¹) (u.2.1 * u.2.2⁻¹)
  else if u.2.1 ≠ 0 then .inf (u.1 * u.2.1⁻¹)
  else .apex

private theorem coord_ne_zero {q : ℕ} [Fact q.Prime] (p : PG q) : coord p ≠ (0, 0, 0) := by
  cases p <;> intro h <;> simp [coord] at h

private theorem coord_normVec {q : ℕ} [Fact q.Prime] (u : ZMod q × ZMod q × ZMod q)
    (hu : u ≠ (0, 0, 0)) :
    ∃ c : ZMod q, c ≠ 0 ∧ coord (normVec u) = (c * u.1, c * u.2.1, c * u.2.2) := by
  unfold normVec
  split_ifs with h3 h2
  · refine ⟨u.2.2⁻¹, inv_ne_zero h3, ?_⟩
    simp only [coord, inv_mul_cancel₀ h3]
    refine Prod.ext (by ring) (Prod.ext (by ring) rfl)
  · refine ⟨u.2.1⁻¹, inv_ne_zero h2, ?_⟩
    push Not at h3
    simp only [coord, h3, inv_mul_cancel₀ h2, mul_zero]
    refine Prod.ext (by ring) (Prod.ext rfl rfl)
  · push Not at h3 h2
    have h1 : u.1 ≠ 0 := by
      intro h1
      exact hu (Prod.ext h1 (Prod.ext h2 h3))
    refine ⟨u.1⁻¹, inv_ne_zero h1, ?_⟩
    simp only [coord, h2, h3, inv_mul_cancel₀ h1, mul_zero]

private theorem normVec_coord {q : ℕ} [Fact q.Prime] (p : PG q) :
    normVec (coord p) = p := by
  cases p with
  | aff x y => simp [coord, normVec]
  | inf x => simp [coord, normVec]
  | apex => simp [coord, normVec]

private theorem eq_of_cross_coord_eq_zero {q : ℕ} [Fact q.Prime] {p₁ p₂ : PG q}
    (h : cross (coord p₁) (coord p₂) = (0, 0, 0)) : p₁ = p₂ := by
  cases p₁ with
  | aff x₁ y₁ =>
    cases p₂ with
    | aff x₂ y₂ =>
      simp only [coord, cross, Prod.mk.injEq] at h
      have hx : x₁ = x₂ := by linear_combination -h.2.1
      have hy : y₁ = y₂ := by linear_combination h.1
      rw [hx, hy]
    | inf x₂ =>
      simp only [coord, cross, Prod.mk.injEq] at h
      have : (1 : ZMod q) = 0 := by linear_combination -h.1
      exact absurd this one_ne_zero
    | apex =>
      simp only [coord, cross, Prod.mk.injEq] at h
      have : (1 : ZMod q) = 0 := by linear_combination h.2.1
      exact absurd this one_ne_zero
  | inf x₁ =>
    cases p₂ with
    | aff x₂ y₂ =>
      simp only [coord, cross, Prod.mk.injEq] at h
      have : (1 : ZMod q) = 0 := by linear_combination h.1
      exact absurd this one_ne_zero
    | inf x₂ =>
      simp only [coord, cross, Prod.mk.injEq] at h
      have hx : x₁ = x₂ := by linear_combination h.2.2
      rw [hx]
    | apex =>
      simp only [coord, cross, Prod.mk.injEq] at h
      have : (1 : ZMod q) = 0 := by linear_combination -h.2.2
      exact absurd this one_ne_zero
  | apex =>
    cases p₂ with
    | aff x₂ y₂ =>
      simp only [coord, cross, Prod.mk.injEq] at h
      have : (1 : ZMod q) = 0 := by linear_combination -h.2.1
      exact absurd this one_ne_zero
    | inf x₂ =>
      simp only [coord, cross, Prod.mk.injEq] at h
      have : (1 : ZMod q) = 0 := by linear_combination h.2.2
      exact absurd this one_ne_zero
    | apex => rfl

private theorem normVec_eq_of_cross_eq_zero {q : ℕ} [Fact q.Prime]
    {u v : ZMod q × ZMod q × ZMod q} (hu : u ≠ (0, 0, 0)) (hv : v ≠ (0, 0, 0))
    (h : cross u v = (0, 0, 0)) : normVec u = normVec v := by
  obtain ⟨c₁, hc₁, hcu⟩ := coord_normVec u hu
  obtain ⟨c₂, hc₂, hcv⟩ := coord_normVec v hv
  apply eq_of_cross_coord_eq_zero
  rw [hcu, hcv]
  simp only [cross, Prod.mk.injEq] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · calc c₁ * u.2.1 * (c₂ * v.2.2) - c₁ * u.2.2 * (c₂ * v.2.1)
        = c₁ * c₂ * (u.2.1 * v.2.2 - u.2.2 * v.2.1) := by ring
      _ = 0 := by rw [h.1, mul_zero]
  · calc c₁ * u.2.2 * (c₂ * v.1) - c₁ * u.1 * (c₂ * v.2.2)
        = c₁ * c₂ * (u.2.2 * v.1 - u.1 * v.2.2) := by ring
      _ = 0 := by rw [h.2.1, mul_zero]
  · calc c₁ * u.1 * (c₂ * v.2.1) - c₁ * u.2.1 * (c₂ * v.1)
        = c₁ * c₂ * (u.1 * v.2.1 - u.2.1 * v.1) := by ring
      _ = 0 := by rw [h.2.2, mul_zero]

private theorem existsUnique_line {q : ℕ} [Fact q.Prime] {p₁ p₂ : PG q} (h : p₁ ≠ p₂) :
    ∃! l : PG q, inc p₁ l ∧ inc p₂ l := by
  have hcr : cross (coord p₁) (coord p₂) ≠ (0, 0, 0) :=
    fun hz => h (eq_of_cross_coord_eq_zero hz)
  refine ⟨normVec (cross (coord p₁) (coord p₂)), ?_, ?_⟩
  · obtain ⟨c, _, hc⟩ := coord_normVec (cross (coord p₁) (coord p₂)) hcr
    constructor
    · simp only [inc, hc, dot]
      calc (coord p₁).1 * (c * (cross (coord p₁) (coord p₂)).1) +
            (coord p₁).2.1 * (c * (cross (coord p₁) (coord p₂)).2.1) +
            (coord p₁).2.2 * (c * (cross (coord p₁) (coord p₂)).2.2)
          = c * dot (coord p₁) (cross (coord p₁) (coord p₂)) := by simp only [dot]; ring
        _ = 0 := by rw [dot_cross_left, mul_zero]
    · simp only [inc, hc, dot]
      calc (coord p₂).1 * (c * (cross (coord p₁) (coord p₂)).1) +
            (coord p₂).2.1 * (c * (cross (coord p₁) (coord p₂)).2.1) +
            (coord p₂).2.2 * (c * (cross (coord p₁) (coord p₂)).2.2)
          = c * dot (coord p₂) (cross (coord p₁) (coord p₂)) := by simp only [dot]; ring
        _ = 0 := by rw [dot_cross_right, mul_zero]
  · rintro l ⟨h₁, h₂⟩
    have hcc : cross (cross (coord p₁) (coord p₂)) (coord l) = (0, 0, 0) := by
      rw [cross_cross_eq]
      simp only [inc] at h₁ h₂
      simp [h₁, h₂]
    have hnorm := normVec_eq_of_cross_eq_zero hcr (coord_ne_zero l) hcc
    rw [normVec_coord] at hnorm
    exact hnorm.symm

private theorem linePts_card {q : ℕ} [Fact q.Prime] (l : PG q) :
    (linePts l).card = q + 1 := by
  cases l with
  | apex =>
    have hset : linePts (.apex : PG q) =
        insert (.inf 0) (Finset.univ.image (fun y : ZMod q => PG.aff 0 y)) := by
      ext p
      simp only [mem_linePts, inc, dot, coord, mul_zero, add_zero, mul_one,
        mem_insert, mem_image, mem_univ, true_and]
      cases p with
      | aff x y =>
        simp only [PG.aff.injEq, reduceCtorEq, false_or]
        constructor
        · intro hx; exact ⟨y, hx.symm, rfl⟩
        · rintro ⟨y', rfl, rfl⟩; rfl
      | inf x =>
        simp only [PG.inf.injEq, reduceCtorEq, exists_false, or_false]
      | apex =>
        simp only [reduceCtorEq, one_ne_zero, exists_false, or_false]
    rw [hset, card_insert_of_notMem, card_image_of_injective]
    · simp [ZMod.card]
    · intro a b hab; exact (PG.aff.injEq _ _ _ _).mp hab |>.2
    · simp
  | inf a =>
    by_cases ha : a = 0
    · subst ha
      have hset : linePts (.inf (0 : ZMod q)) =
          insert .apex (Finset.univ.image (fun x : ZMod q => PG.aff x 0)) := by
        ext p
        simp only [mem_linePts, inc, dot, coord, mul_zero, zero_add, add_zero, mul_one,
          mem_insert, mem_image, mem_univ, true_and]
        cases p with
        | aff x y =>
          simp only [PG.aff.injEq, reduceCtorEq, false_or]
          constructor
          · intro hy; exact ⟨x, rfl, hy.symm⟩
          · rintro ⟨x', rfl, rfl⟩; rfl
        | inf x =>
          simp only [reduceCtorEq, one_ne_zero, exists_false, or_false]
        | apex =>
          simp only [true_or]
      rw [hset, card_insert_of_notMem, card_image_of_injective]
      · simp [ZMod.card]
      · intro x y hxy; exact (PG.aff.injEq _ _ _ _).mp hxy |>.1
      · simp
    · have hset : linePts (.inf a) =
          insert (.inf (-a⁻¹)) (Finset.univ.image (fun x : ZMod q => PG.aff x (-(x * a)))) := by
        ext p
        simp only [mem_linePts, inc, dot, coord, mul_zero, add_zero, mul_one,
          mem_insert, mem_image, mem_univ, true_and]
        cases p with
        | aff x y =>
          simp only [PG.aff.injEq, reduceCtorEq, false_or]
          constructor
          · intro hxy
            refine ⟨x, rfl, ?_⟩
            exact (eq_neg_of_add_eq_zero_right hxy).symm
          · rintro ⟨x', rfl, rfl⟩
            exact add_neg_cancel _
        | inf x =>
          simp only [PG.inf.injEq, reduceCtorEq, exists_false, or_false]
          constructor
          · intro hxa
            have h1 : x * a = -1 := eq_neg_of_add_eq_zero_left hxa
            calc x = x * a * a⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
              _ = -a⁻¹ := by rw [h1]; exact neg_one_mul _
          · rintro rfl
            calc -a⁻¹ * a + 1 = -(a⁻¹ * a) + 1 := by congr 1; exact neg_mul _ _
              _ = 0 := by rw [inv_mul_cancel₀ ha]; exact neg_add_cancel _
        | apex =>
          simp only [reduceCtorEq, exists_false, or_false, one_mul, add_zero]
          exact ⟨fun h => absurd h ha, False.elim⟩
      rw [hset, card_insert_of_notMem, card_image_of_injective]
      · simp [ZMod.card]
      · intro x y hxy; exact (PG.aff.injEq _ _ _ _).mp hxy |>.1
      · simp
  | aff a b =>
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha
        have hset : linePts (.aff (0 : ZMod q) 0) =
            insert .apex (Finset.univ.image (fun x : ZMod q => PG.inf x)) := by
          ext p
          simp only [mem_linePts, inc, dot, coord, mul_zero, add_zero, zero_add, mul_one,
            mem_insert, mem_image, mem_univ, true_and]
          cases p with
          | aff x y => simp [one_ne_zero]
          | inf x => simp
          | apex => simp
        rw [hset, card_insert_of_notMem, card_image_of_injective]
        · simp [ZMod.card]
        · intro x y hxy; exact (PG.inf.injEq _ _).mp hxy
        · simp
      · have hset : linePts (.aff a (0 : ZMod q)) =
            insert (.inf 0) (Finset.univ.image (fun y : ZMod q => PG.aff (-a⁻¹) y)) := by
          ext p
          simp only [mem_linePts, inc, dot, coord, mul_zero, add_zero, mul_one,
            mem_insert, mem_image, mem_univ, true_and]
          cases p with
          | aff x y =>
            simp only [PG.aff.injEq, reduceCtorEq, false_or]
            constructor
            · intro hxa
              refine ⟨y, ?_, rfl⟩
              have h1 : x * a = -1 := eq_neg_of_add_eq_zero_left hxa
              calc -a⁻¹ = x * a * a⁻¹ := by rw [h1]; exact (neg_one_mul _).symm
                _ = x := by rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
            · rintro ⟨y', rfl, rfl⟩
              calc -a⁻¹ * a + 1 = -(a⁻¹ * a) + 1 := by congr 1; exact neg_mul _ _
                _ = 0 := by rw [inv_mul_cancel₀ ha]; exact neg_add_cancel _
          | inf x =>
            simp only [PG.inf.injEq, reduceCtorEq, exists_false, or_false, add_zero]
            exact ⟨fun h => (mul_eq_zero.mp h).resolve_right ha, fun h => by rw [h, zero_mul]⟩
          | apex =>
            simp only [reduceCtorEq, exists_false, or_false, one_mul, add_zero]
            exact ⟨fun h => absurd h ha, False.elim⟩
        rw [hset, card_insert_of_notMem, card_image_of_injective]
        · simp [ZMod.card]
        · intro x y hxy; exact (PG.aff.injEq _ _ _ _).mp hxy |>.2
        · simp
    · by_cases ha : a = 0
      · subst ha
        have hset : linePts (.aff (0 : ZMod q) b) =
            insert .apex (Finset.univ.image (fun x : ZMod q => PG.aff x (-b⁻¹))) := by
          ext p
          simp only [mem_linePts, inc, dot, coord, mul_zero, zero_add, mul_one,
            mem_insert, mem_image, mem_univ, true_and]
          cases p with
          | aff x y =>
            simp only [PG.aff.injEq, reduceCtorEq, false_or]
            constructor
            · intro hyb
              refine ⟨x, rfl, ?_⟩
              have h1 : y * b = -1 := eq_neg_of_add_eq_zero_left hyb
              calc -b⁻¹ = y * b * b⁻¹ := by rw [h1]; exact (neg_one_mul _).symm
                _ = y := by rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]
            · rintro ⟨x', rfl, rfl⟩
              calc -b⁻¹ * b + 1 = -(b⁻¹ * b) + 1 := by congr 1; exact neg_mul _ _
                _ = 0 := by rw [inv_mul_cancel₀ hb]; exact neg_add_cancel _
          | inf x =>
            simp only [reduceCtorEq, exists_false, or_false, one_mul, add_zero]
            exact ⟨fun h => absurd h hb, False.elim⟩
          | apex => simp
        rw [hset, card_insert_of_notMem, card_image_of_injective]
        · simp [ZMod.card]
        · intro x y hxy; exact (PG.aff.injEq _ _ _ _).mp hxy |>.1
        · simp
      · have hset : linePts (.aff a b) =
            insert (.inf (-b * a⁻¹))
              (Finset.univ.image (fun x : ZMod q => PG.aff x (-(x * a + 1) * b⁻¹))) := by
          ext p
          simp only [mem_linePts, inc, dot, coord, mul_one,
            mem_insert, mem_image, mem_univ, true_and]
          cases p with
          | aff x y =>
            simp only [PG.aff.injEq, reduceCtorEq, false_or]
            constructor
            · intro hxy
              refine ⟨x, rfl, ?_⟩
              have h1 : y * b = -(x * a + 1) := by
                have h2 : y * b + (x * a + 1) = 0 := by
                  rw [add_comm (y * b), add_assoc, add_comm 1, ← add_assoc]; exact hxy
                exact eq_neg_of_add_eq_zero_left h2
              calc -(x * a + 1) * b⁻¹ = y * b * b⁻¹ := by rw [h1]
                _ = y := by rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]
            · rintro ⟨x', rfl, rfl⟩
              calc x' * a + -(x' * a + 1) * b⁻¹ * b + 1
                  = x' * a + -(x' * a + 1) * (b⁻¹ * b) + 1 := by rw [mul_assoc]
                _ = x' * a + 1 + -(x' * a + 1) := by rw [inv_mul_cancel₀ hb, mul_one, add_right_comm]
                _ = 0 := add_neg_cancel _
          | inf x =>
            simp only [PG.inf.injEq, reduceCtorEq, exists_false, or_false, one_mul, add_zero]
            constructor
            · intro hxb
              have h1 : x * a = -b := eq_neg_of_add_eq_zero_left hxb
              calc x = x * a * a⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
                _ = -b * a⁻¹ := by rw [h1]
            · rintro rfl
              calc -b * a⁻¹ * a + b = -b * (a⁻¹ * a) + b := by rw [mul_assoc]
                _ = 0 := by rw [inv_mul_cancel₀ ha, mul_one]; exact neg_add_cancel _
          | apex =>
            simp only [reduceCtorEq, exists_false, or_false, one_mul, zero_mul, add_zero]
            exact ⟨fun h => absurd h ha, False.elim⟩
        rw [hset, card_insert_of_notMem, card_image_of_injective]
        · simp [ZMod.card]
        · intro x y hxy; exact (PG.aff.injEq _ _ _ _).mp hxy |>.1
        · simp

private theorem card_lines_through {q : ℕ} [Fact q.Prime] (p : PG q) :
    (Finset.univ.filter (fun l : PG q => p ∈ linePts l)).card = q + 1 := by
  have heq : Finset.univ.filter (fun l : PG q => p ∈ linePts l) = linePts p := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_linePts, inc_comm]
  rw [heq, linePts_card]

private theorem sum_linePts_inter_card {q : ℕ} [Fact q.Prime] (C : Finset (PG q)) :
    ∑ l : PG q, (C ∩ linePts l).card = C.card * (q + 1) := by
  calc ∑ l : PG q, (C ∩ linePts l).card
      = ∑ l : PG q, ∑ p ∈ C, if p ∈ linePts l then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
    _ = ∑ p ∈ C, ∑ l : PG q, if p ∈ linePts l then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ p ∈ C, (Finset.univ.filter (fun l : PG q => p ∈ linePts l)).card := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
    _ = ∑ _p ∈ C, (q + 1) := Finset.sum_congr rfl fun p _ => card_lines_through p
    _ = C.card * (q + 1) := by simp

end ProjectivePlane

/-! ### Part 2: Weighted Hypergraph Container Lemma -/

section WeightedContainers

variable {V : Type*} [Fintype V] [DecidableEq V]

private def edges (V : Type*) [Fintype V] (r : ℕ) : Finset (Finset V) :=
  Finset.powersetCard r Finset.univ

private def totalW (r : ℕ) (w : Finset V → ℝ) : ℝ :=
  ∑ e ∈ edges V r, w e

private def deg (r : ℕ) (w : Finset V → ℝ) (S : Finset V) : ℝ :=
  ∑ e ∈ (edges V r).filter (fun e => S ⊆ e), w e

private noncomputable def avgDeg (r : ℕ) (w : Finset V → ℝ) : ℝ :=
  (r : ℝ) * totalW r w / (Fintype.card V : ℝ)

private def IsIndep (r : ℕ) (w : Finset V → ℝ) (I : Finset V) : Prop :=
  ∀ e ∈ edges V r, 0 < w e → ¬ e ⊆ I

private def restrictW (w : Finset V → ℝ) (A : Finset V) (e : Finset V) : ℝ :=
  if e ⊆ A then w e else 0

private def delVertex (w : Finset V → ℝ) (v : V) (e : Finset V) : ℝ :=
  if v ∈ e then 0 else w e

omit [DecidableEq V] in
private theorem mem_edges_iff {r : ℕ} {e : Finset V} :
    e ∈ edges V r ↔ e.card = r := by
  simp [edges]

omit [DecidableEq V] in
private theorem totalW_nonneg {r : ℕ} {w : Finset V → ℝ} (hw : ∀ e, 0 ≤ w e) :
    0 ≤ totalW r w :=
  Finset.sum_nonneg fun e _ => hw e

private theorem deg_nonneg {r : ℕ} {w : Finset V → ℝ} (hw : ∀ e, 0 ≤ w e) (S : Finset V) :
    0 ≤ deg r w S :=
  Finset.sum_nonneg fun e _ => hw e

private theorem deg_mono_w {r : ℕ} {w₁ w₂ : Finset V → ℝ} (h : ∀ e, w₁ e ≤ w₂ e) (S : Finset V) :
    deg r w₁ S ≤ deg r w₂ S :=
  Finset.sum_le_sum fun e _ => h e

private theorem deg_anti_set {r : ℕ} {w : Finset V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) : deg r w S₂ ≤ deg r w S₁ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    simp only [mem_filter] at he ⊢
    exact ⟨he.1, hS.trans he.2⟩
  · intro e _ _; exact hw e

private theorem sum_deg_eq (r j : ℕ) (w : Finset V → ℝ) :
    ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset V), deg r w S =
      (r.choose j : ℝ) * totalW r w := by
  unfold deg totalW
  have h1 : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset V),
      ∑ e ∈ (edges V r).filter (fun e => S ⊆ e), w e =
        ∑ e ∈ edges V r, if S ⊆ e then w e else 0 := by
    intro S _; rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : (Finset.powersetCard j (Finset.univ : Finset V)).filter (fun S => S ⊆ e) =
      Finset.powersetCard j e := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨fun ⟨hc, hs⟩ => ⟨hs, hc⟩, fun ⟨hs, hc⟩ => ⟨hc, hs⟩⟩
  rw [hfilt, Finset.card_powersetCard, mem_edges_iff.mp he]

private theorem sum_deg_singleton (r : ℕ) (w : Finset V → ℝ) :
    ∑ v : V, deg r w {v} = (r : ℝ) * totalW r w := by
  have h := sum_deg_eq (V := V) r 1 w
  rw [Nat.choose_one_right] at h
  rw [← h]
  refine Finset.sum_nbij (fun v => ({v} : Finset V)) ?_ ?_ ?_ ?_
  · intro v _; simp
  · intro a _ b _ hab; exact Finset.singleton_injective hab
  · intro S hS
    simp only [Finset.mem_coe, mem_powersetCard, subset_univ, true_and, card_eq_one] at hS
    obtain ⟨v, rfl⟩ := hS
    exact ⟨v, by simp, rfl⟩
  · intro _ _; rfl

private theorem sum_deg_supported (r : ℕ) (w : Finset V → ℝ) (A : Finset V)
    (hsupp : ∀ e ∈ edges V r, w e ≠ 0 → e ⊆ A) :
    ∑ v ∈ A, deg r w {v} = (r : ℝ) * totalW r w := by
  rw [← sum_deg_singleton]
  apply Finset.sum_subset (subset_univ A)
  intro v _ hv
  unfold deg
  apply Finset.sum_eq_zero
  intro e he
  simp only [mem_filter, singleton_subset_iff] at he
  by_contra hne
  exact hv (hsupp e he.1 hne he.2)

private theorem exists_max_deg_in (r : ℕ) (w : Finset V → ℝ) (A : Finset V) (hA : A.Nonempty)
    (hsupp : ∀ e ∈ edges V r, w e ≠ 0 → e ⊆ A) :
    ∃ v ∈ A, (r : ℝ) * totalW r w ≤ (A.card : ℝ) * deg r w {v} := by
  obtain ⟨v, hvA, hvmax⟩ := Finset.exists_max_image A (fun x => deg r w {x}) hA
  refine ⟨v, hvA, ?_⟩
  calc (r : ℝ) * totalW r w
      = ∑ x ∈ A, deg r w {x} := (sum_deg_supported r w A hsupp).symm
    _ ≤ ∑ _x ∈ A, deg r w {v} := Finset.sum_le_sum fun x hx => hvmax x hx
    _ = (A.card : ℝ) * deg r w {v} := by simp

private noncomputable def pickMax (r : ℕ) (w : Finset V → ℝ) (A : Finset V)
    (hA : A.Nonempty) : V :=
  (Finset.exists_max_image A (fun x => deg r w {x}) hA).choose

private theorem pickMax_mem (r : ℕ) (w : Finset V → ℝ) (A : Finset V) (hA : A.Nonempty) :
    pickMax r w A hA ∈ A :=
  (Finset.exists_max_image A (fun x => deg r w {x}) hA).choose_spec.1

private theorem pickMax_ge (r : ℕ) (w : Finset V → ℝ) (A : Finset V) (hA : A.Nonempty)
    (hsupp : ∀ e ∈ edges V r, w e ≠ 0 → e ⊆ A) :
    (r : ℝ) * totalW r w ≤ (A.card : ℝ) * deg r w {pickMax r w A hA} := by
  have hmax := (Finset.exists_max_image A (fun x => deg r w {x}) hA).choose_spec.2
  calc (r : ℝ) * totalW r w
      = ∑ x ∈ A, deg r w {x} := (sum_deg_supported r w A hsupp).symm
    _ ≤ ∑ _x ∈ A, deg r w {pickMax r w A hA} := Finset.sum_le_sum fun x hx => hmax x hx
    _ = (A.card : ℝ) * deg r w {pickMax r w A hA} := by simp

private theorem card_powerset_le (V : Type*) [Fintype V] [DecidableEq V] (s : ℕ) :
    ((Finset.univ : Finset V).powerset.filter (fun T => T.card ≤ s)).card ≤
      (Fintype.card V + 1) ^ s := by
  induction s with
  | zero =>
    have hfilt : ((Finset.univ : Finset V).powerset.filter (fun T => T.card ≤ 0)) = {∅} := by
      ext T
      simp only [mem_filter, mem_powerset, subset_univ, true_and, Nat.le_zero, card_eq_zero,
        mem_singleton]
    rw [hfilt]; simp
  | succ s ih =>
    let prev := (Finset.univ : Finset V).powerset.filter (fun T => T.card ≤ s)
    let cur := (Finset.univ : Finset V).powerset.filter (fun T => T.card ≤ s + 1)
    let f : Option V × Finset V → Finset V := fun p =>
      match p.1 with
      | none => p.2
      | some v => insert v p.2
    have hsub : cur ⊆ ((Finset.univ : Finset (Option V)) ×ˢ prev).image f := by
      intro T hT
      simp only [cur, mem_filter, mem_powerset, subset_univ, true_and] at hT
      simp only [mem_image, mem_product, mem_univ, true_and]
      by_cases hle : T.card ≤ s
      · exact ⟨(none, T), by simp [prev, hle], rfl⟩
      · have hne : T.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hem; simp [hem] at hle
        obtain ⟨v, hv⟩ := hne
        refine ⟨(some v, T.erase v), ?_, Finset.insert_erase hv⟩
        simp only [prev, mem_filter, mem_powerset, subset_univ, true_and]
        have := Finset.card_erase_of_mem hv
        omega
    calc cur.card
        ≤ (((Finset.univ : Finset (Option V)) ×ˢ prev).image f).card := Finset.card_le_card hsub
      _ ≤ ((Finset.univ : Finset (Option V)) ×ˢ prev).card := Finset.card_image_le
      _ = (Fintype.card V + 1) * prev.card := by simp [Finset.card_product, Fintype.card_option]
      _ ≤ (Fintype.card V + 1) * (Fintype.card V + 1) ^ s := Nat.mul_le_mul_left _ ih
      _ = (Fintype.card V + 1) ^ (s + 1) := by ring

private theorem totalW_sub_restrictW_le (r : ℕ) (w : Finset V → ℝ) (hw : ∀ e, 0 ≤ w e)
    (A : Finset V) :
    totalW r w - totalW r (restrictW w A) ≤ ∑ v ∈ (Finset.univ \ A), deg r w {v} := by
  have h1 : totalW r w - totalW r (restrictW w A) =
      ∑ e ∈ (edges V r).filter (fun e => ¬ e ⊆ A), w e := by
    unfold totalW restrictW
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [h1]
  have h2 : ∑ v ∈ (Finset.univ \ A), deg r w {v} =
      ∑ e ∈ edges V r, ((e ∩ (Finset.univ \ A)).card : ℝ) * w e := by
    unfold deg
    have ha : ∀ v ∈ Finset.univ \ A,
        ∑ e ∈ (edges V r).filter (fun e => {v} ⊆ e), w e =
          ∑ e ∈ edges V r, if v ∈ e then w e else 0 := by
      intro v _; rw [Finset.sum_filter]; simp [singleton_subset_iff]
    rw [Finset.sum_congr rfl ha, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hf : (Finset.univ \ A).filter (fun v => v ∈ e) = e ∩ (Finset.univ \ A) := by
      ext v; simp [and_comm]
    rw [hf]
  rw [h2, Finset.sum_filter]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases hsub : e ⊆ A
  · simp only [hsub, not_true_eq_false, ↓reduceIte]
    exact mul_nonneg (Nat.cast_nonneg _) (hw e)
  · simp only [hsub, not_false_eq_true, ↓reduceIte]
    have hex : ∃ v ∈ e, v ∉ A := Finset.not_subset.mp hsub
    obtain ⟨v, hve, hvA⟩ := hex
    have hpos : 1 ≤ (e ∩ (Finset.univ \ A)).card :=
      Finset.one_le_card.mpr ⟨v, mem_inter.mpr ⟨hve, mem_sdiff.mpr ⟨mem_univ v, hvA⟩⟩⟩
    have hposR : (1 : ℝ) ≤ ((e ∩ (Finset.univ \ A)).card : ℝ) := by exact_mod_cast hpos
    calc w e = 1 * w e := (one_mul _).symm
      _ ≤ ((e ∩ (Finset.univ \ A)).card : ℝ) * w e :=
          mul_le_mul_of_nonneg_right hposR (hw e)

/-! #### Base case `r = 2`: Weighted Kleitman–Winston graph containers -/

private noncomputable def kwLoop (w0 : Finset V → ℝ) (I : Finset V) :
    ℕ → Finset V → Finset V → Finset V × Finset V
  | 0, A, T => (A, T)
  | fuel + 1, A, T =>
    if hA : A.Nonempty then
      let wA := restrictW w0 A
      if totalW 2 wA < (1 / 2 : ℝ) * totalW 2 w0 then
        (A, T)
      else
        let v := pickMax 2 wA A hA
        if v ∈ I then
          let A' := (A.erase v).filter (fun u => ¬ (0 < w0 {v, u}))
          kwLoop w0 I fuel A' (insert v T)
        else
          kwLoop w0 I fuel (A.erase v) T
    else
      (A, T)

private lemma deg_eq_self_of_card {r : ℕ} (w : Finset V → ℝ) {e : Finset V} (he : e.card = r) :
    deg r w e = w e := by
  unfold deg
  have hfilt : (edges V r).filter (fun e' => e ⊆ e') = {e} := by
    ext e'
    simp only [mem_filter, mem_edges_iff, mem_singleton]
    constructor
    · rintro ⟨hc, hsub⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    · rintro rfl
      exact ⟨he, Subset.rfl⟩
  rw [hfilt, Finset.sum_singleton]

omit [DecidableEq V] in
private lemma card_pos_of_totalW_pos {r : ℕ} {w : Finset V → ℝ}
    (hr : 1 ≤ r) (hW : 0 < totalW r w) : 0 < Fintype.card V := by
  by_contra h0
  have hzero : Fintype.card V = 0 := Nat.eq_zero_of_not_pos h0
  have hempty : edges V r = ∅ := by
    ext e
    simp only [mem_edges_iff, notMem_empty, iff_false]
    intro hc
    have hle : e.card ≤ Fintype.card V := Finset.card_le_univ e
    omega
  rw [totalW, hempty, Finset.sum_empty] at hW
  exact lt_irrefl 0 hW

private theorem kwLoop_props (w0 : Finset V → ℝ) (hw0 : ∀ e, 0 ≤ w0 e)
    (hW : 0 < totalW 2 w0) (C τ : ℝ) (hC : 0 < C) (hτ : 0 < τ)
    (hD2 : ∀ e ∈ edges V 2, w0 e ≤ C * τ * avgDeg 2 w0)
    (I : Finset V) (hI : IsIndep 2 w0 I) :
    ∀ (fuel : ℕ) (A T : Finset V),
      A.card ≤ fuel →
      Disjoint A T →
      I ⊆ A ∪ T →
      T ⊆ I →
      let res := kwLoop w0 I fuel A T
      res.1 ⊆ A ∧
      T ⊆ res.2 ∧
      res.2 ⊆ T ∪ A ∧
      res.2 ⊆ I ∧
      I ⊆ res.1 ∪ res.2 ∧
      totalW 2 (restrictW w0 res.1) < (1 / 2 : ℝ) * totalW 2 w0 ∧
      ((res.2.card - T.card : ℕ) : ℝ) ≤ 2 * C * τ * ((A.card - res.1.card : ℕ) : ℝ) ∧
      kwLoop w0 res.2 fuel A T = res := by
  intro fuel
  induction fuel with
  | zero =>
    intro A T hfuel hdisj hIT hTI
    have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hfuel)
    subst hA
    have htot : totalW 2 (restrictW w0 (∅ : Finset V)) = 0 := by
      unfold totalW restrictW
      apply Finset.sum_eq_zero
      intro e he
      have hne : e ≠ ∅ := by
        intro h; rw [mem_edges_iff, h] at he; simp at he
      simp [Finset.subset_empty.not.mpr hne]
    simp only [kwLoop, htot, Nat.sub_self, Nat.cast_zero, mul_zero]
    exact ⟨Subset.rfl, Subset.rfl, subset_union_left, hTI, hIT, by linarith, le_rfl, trivial⟩
  | succ fuel ih =>
    intro A T hfuel hdisj hIT hTI
    by_cases hA : A.Nonempty
    · set wA := restrictW w0 A
      by_cases hstop : totalW 2 wA < (1 / 2 : ℝ) * totalW 2 w0
      · have hres : kwLoop w0 I (fuel + 1) A T = (A, T) := by
          simp only [kwLoop, dite_eq_left hA]; exact ite_eq_left hstop
        rw [hres]
        refine ⟨Subset.rfl, Subset.rfl, subset_union_left, hTI, hIT, hstop, by simp, ?_⟩
        simp only [kwLoop, dite_eq_left hA]; exact ite_eq_left hstop
      · push Not at hstop
        set v := pickMax 2 wA A hA
        have hvA : v ∈ A := pickMax_mem 2 wA A hA
        by_cases hvI : v ∈ I
        · set A' := (A.erase v).filter (fun u => ¬ (0 < w0 {v, u}))
          set T' := insert v T
          have hres : kwLoop w0 I (fuel + 1) A T = kwLoop w0 I fuel A' T' := by
            simp only [kwLoop, dite_eq_left hA, ite_eq_right (not_lt.mpr hstop), ite_eq_left hvI, wA, v, A', T']
          rw [hres]
          have hA'sub : A' ⊆ A.erase v := filter_subset _ _
          have hA'subA : A' ⊆ A := hA'sub.trans (erase_subset v A)
          have hA'card_lt : A'.card < A.card :=
            lt_of_le_of_lt (card_le_card hA'sub) (card_erase_lt_of_mem hvA)
          have hfuel' : A'.card ≤ fuel := by omega
          have hdisj' : Disjoint A' T' := by
            rw [Finset.disjoint_insert_right]
            exact ⟨fun h => (mem_erase.mp (hA'sub h)).1 rfl, hdisj.mono_left hA'subA⟩
          have hT'I : T' ⊆ I := insert_subset_iff.mpr ⟨hvI, hTI⟩
          have hIT' : I ⊆ A' ∪ T' := by
            intro x hxI
            rcases mem_union.mp (hIT hxI) with hxA | hxT
            · by_cases hxv : x = v
              · exact mem_union_right _ (hxv ▸ mem_insert_self v T)
              · apply mem_union_left
                refine mem_filter.mpr ⟨mem_erase.mpr ⟨hxv, hxA⟩, ?_⟩
                intro hpos
                have hedge : ({v, x} : Finset V) ∈ edges V 2 := by
                  rw [mem_edges_iff, Finset.card_pair (Ne.symm hxv)]
                exact hI {v, x} hedge hpos (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
            · exact mem_union_right _ (mem_insert_of_mem hxT)
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih A' T' hfuel' hdisj' hIT' hT'I
          set res := kwLoop w0 I fuel A' T'
          have hsupp : ∀ e ∈ edges V 2, wA e ≠ 0 → e ⊆ A := by
            intro e _ hne
            by_contra hns
            exact hne (by simp [wA, restrictW, hns])
          have hdeg_lb : (2 : ℝ) * totalW 2 wA ≤ (A.card : ℝ) * deg 2 wA {v} :=
            pickMax_ge 2 wA A hA hsupp
          have hcardA_le : (A.card : ℝ) ≤ (Fintype.card V : ℝ) := by
            exact_mod_cast Finset.card_le_univ A
          have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
            exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
          have hdeg_avg : (1 / 2 : ℝ) * avgDeg 2 w0 ≤ deg 2 wA {v} := by
            unfold avgDeg
            have hstep1 : totalW 2 w0 ≤ (A.card : ℝ) * deg 2 wA {v} := by linarith
            have hstep2 : (A.card : ℝ) * deg 2 wA {v} ≤ (Fintype.card V : ℝ) * deg 2 wA {v} :=
              mul_le_mul_of_nonneg_right hcardA_le (deg_nonneg (fun e => by unfold wA restrictW; split_ifs; exact hw0 e; exact le_rfl) {v})
            rw [mul_div_assoc', div_le_iff₀ hNpos]
            linarith
          set Nv := (A.erase v).filter (fun u => 0 < w0 {v, u})
          have hdeg_ub : deg 2 wA {v} ≤ (Nv.card : ℝ) * (C * τ * avgDeg 2 w0) := by
            have hsum_eq : deg 2 wA {v} = ∑ u ∈ Nv, w0 {v, u} := by
              unfold deg
              have hf1 : ∑ e ∈ (edges V 2).filter (fun e => {v} ⊆ e), wA e =
                  ∑ e ∈ ((edges V 2).filter (fun e => {v} ⊆ e)).filter (fun e => 0 < wA e), wA e := by
                symm
                apply Finset.sum_filter_of_ne
                intro e _ hne
                have hnn : 0 ≤ wA e := by unfold wA restrictW; split_ifs; exact hw0 e; exact le_rfl
                exact lt_of_le_of_ne hnn (Ne.symm hne)
              rw [hf1]
              symm
              refine Finset.sum_nbij (fun u => ({v, u} : Finset V)) ?_ ?_ ?_ ?_
              · intro u hu
                obtain ⟨hu_er, hu_pos⟩ := mem_filter.mp hu
                obtain ⟨huv, huA⟩ := mem_erase.mp hu_er
                have hsubA : ({v, u} : Finset V) ⊆ A := by
                  intro z hz; simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact hvA
                  · exact huA
                refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
                · rw [mem_edges_iff, card_pair (Ne.symm huv)]
                · simp
                · simpa [wA, restrictW, hsubA] using hu_pos
              · intro u1 _ u2 _ heq
                dsimp only at heq
                have h1 : u1 ∈ ({v, u2} : Finset V) := heq ▸ by simp
                have h2 : u2 ∈ ({v, u1} : Finset V) := heq.symm ▸ by simp
                simp only [mem_insert, mem_singleton] at h1 h2
                rcases h1 with rfl | rfl
                · rcases h2 with rfl | rfl <;> rfl
                · rfl
              · intro e he
                obtain ⟨he1, hpos⟩ := mem_filter.mp he
                obtain ⟨he2, hvsub⟩ := mem_filter.mp he1
                rw [mem_edges_iff] at he2
                have hv_in : v ∈ e := hvsub (mem_singleton_self v)
                have he_sub : e ⊆ A := by
                  by_contra hns
                  simp [wA, restrictW, hns] at hpos
                have her_card : (e.erase v).card = 1 := by
                  rw [card_erase_of_mem hv_in, he2]
                obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp her_card
                have hu_in_er : u ∈ e.erase v := hu_eq ▸ mem_singleton_self u
                obtain ⟨huv, hue⟩ := mem_erase.mp hu_in_er
                have he_eq : ({v, u} : Finset V) = e := by
                  ext z
                  by_cases hzv : z = v
                  · subst hzv; simp [hv_in]
                  · have : z ∈ e.erase v ↔ z = u := by rw [hu_eq, mem_singleton]
                    simp [hzv, ← this, mem_erase]
                refine ⟨u, mem_filter.mpr ⟨mem_erase.mpr ⟨huv, he_sub hue⟩, ?_⟩, he_eq⟩
                simpa [wA, restrictW, he_sub, he_eq] using hpos
              · intro u hu
                obtain ⟨hu_er, _⟩ := mem_filter.mp hu
                have huA : u ∈ A := (mem_erase.mp hu_er).2
                have hsubA : ({v, u} : Finset V) ⊆ A := by
                  intro z hz; simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact hvA
                  · exact huA
                simp [wA, restrictW, hsubA]
            rw [hsum_eq]
            calc ∑ u ∈ Nv, w0 {v, u}
                ≤ ∑ _u ∈ Nv, (C * τ * avgDeg 2 w0) := by
                  refine Finset.sum_le_sum fun u hu => ?_
                  have hne : v ≠ u := (mem_erase.mp (mem_filter.mp hu).1).1.symm
                  exact hD2 {v, u} (by rw [mem_edges_iff, card_pair hne])
              _ = (Nv.card : ℝ) * (C * τ * avgDeg 2 w0) := by simp
          have hNv_lb : 1 ≤ 2 * C * τ * (Nv.card : ℝ) := by
            have havg_pos : 0 < avgDeg 2 w0 := by
              unfold avgDeg; positivity
            nlinarith
          have hcard_drop : Nv.card ≤ A.card - A'.card := by
            have hpart : A'.card + Nv.card = (A.erase v).card := by
              rw [← Finset.card_union_of_disjoint
                (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
              congr 1
              ext u
              simp only [mem_union, mem_filter]
              tauto
            have her := Finset.card_erase_of_mem hvA
            have hle : A'.card ≤ A.card := card_le_card hA'subA
            omega
          have hv_not_T : v ∉ T := Finset.disjoint_left.mp hdisj hvA
          have hT'card : T'.card = T.card + 1 := card_insert_of_notMem hv_not_T
          have hres2_ge : T'.card ≤ res.2.card := card_le_card h2
          have hres1_le : res.1.card ≤ A'.card := card_le_card h1
          have hA'leA : A'.card ≤ A.card := card_le_card hA'subA
          have hcount : ((res.2.card - T.card : ℕ) : ℝ) ≤
              2 * C * τ * ((A.card - res.1.card : ℕ) : ℝ) := by
            have hsubT : ((res.2.card - T.card : ℕ) : ℝ) =
                ((res.2.card - T'.card : ℕ) : ℝ) + 1 := by
              have : res.2.card - T.card = (res.2.card - T'.card) + 1 := by omega
              exact_mod_cast this
            have hsubA : ((A.card - res.1.card : ℕ) : ℝ) ≥
                ((A'.card - res.1.card : ℕ) : ℝ) + (Nv.card : ℝ) := by
              have : A'.card - res.1.card + Nv.card ≤ A.card - res.1.card := by omega
              exact_mod_cast this
            have h2Cτ : 0 ≤ 2 * C * τ := by positivity
            rw [hsubT]
            nlinarith
          have hreplay : kwLoop w0 res.2 (fuel + 1) A T = res := by
            have hv_res2 : v ∈ res.2 := h2 (mem_insert_self v T)
            simp only [kwLoop, dite_eq_left hA, ite_eq_right (not_lt.mpr hstop), ite_eq_left hv_res2, wA, v]
            exact h8
          refine ⟨h1.trans hA'subA, (subset_insert v T).trans h2, ?_, h4, h5, h6, hcount, hreplay⟩
          calc res.2 ⊆ T' ∪ A' := h3
            _ ⊆ T ∪ A := by
              intro x hx
              rcases mem_union.mp hx with hxT' | hxA'
              · rcases mem_insert.mp hxT' with rfl | hxT
                · exact mem_union_right _ hvA
                · exact mem_union_left _ hxT
              · exact mem_union_right _ (hA'subA hxA')
        · set A' := A.erase v
          have hres : kwLoop w0 I (fuel + 1) A T = kwLoop w0 I fuel A' T := by
            simp only [kwLoop, dite_eq_left hA, ite_eq_right (not_lt.mpr hstop), ite_eq_right hvI, wA, v, A']
          rw [hres]
          have hA'subA : A' ⊆ A := erase_subset v A
          have hfuel' : A'.card ≤ fuel := by
            have : A'.card < A.card := card_erase_lt_of_mem hvA; omega
          have hdisj' : Disjoint A' T := hdisj.mono_left hA'subA
          have hIT' : I ⊆ A' ∪ T := by
            intro x hxI
            rcases mem_union.mp (hIT hxI) with hxA | hxT
            · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hvI (h ▸ hxI), hxA⟩)
            · exact mem_union_right _ hxT
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih A' T hfuel' hdisj' hIT' hTI
          set res := kwLoop w0 I fuel A' T
          have hcount : ((res.2.card - T.card : ℕ) : ℝ) ≤
              2 * C * τ * ((A.card - res.1.card : ℕ) : ℝ) := by
            have hle : A'.card - res.1.card ≤ A.card - res.1.card :=
              Nat.sub_le_sub_right (card_le_card hA'subA) _
            have hleR : ((A'.card - res.1.card : ℕ) : ℝ) ≤ ((A.card - res.1.card : ℕ) : ℝ) := by
              exact_mod_cast hle
            have h2Cτ : 0 ≤ 2 * C * τ := by positivity
            exact h7.trans (mul_le_mul_of_nonneg_left hleR h2Cτ)
          have hreplay : kwLoop w0 res.2 (fuel + 1) A T = res := by
            have hv_not_res2 : v ∉ res.2 := by
              intro hv2
              rcases mem_union.mp (h3 hv2) with hvT | hvA'
              · exact Finset.disjoint_left.mp hdisj hvA hvT
              · exact (mem_erase.mp hvA').1 rfl
            simp only [kwLoop, dite_eq_left hA, ite_eq_right (not_lt.mpr hstop), ite_eq_right hv_not_res2, wA, v]
            exact h8
          exact ⟨h1.trans hA'subA, h2, h3.trans (union_subset_union_right hA'subA),
            h4, h5, h6, hcount, hreplay⟩
    · have hres : kwLoop w0 I (fuel + 1) A T = (A, T) := by
        simp only [kwLoop, dite_eq_right hA]
      rw [hres]
      have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst hAe
      have htot : totalW 2 (restrictW w0 (∅ : Finset V)) = 0 := by
        unfold totalW restrictW
        apply Finset.sum_eq_zero
        intro e he
        have hne : e ≠ ∅ := by
          intro h; rw [mem_edges_iff, h] at he; simp at he
        simp [Finset.subset_empty.not.mpr hne]
      refine ⟨Subset.rfl, Subset.rfl, subset_union_left, hTI, hIT, by linarith, by simp, ?_⟩
      simp only [kwLoop, dite_eq_right hA]

private lemma totalW_restrictW_card_bound {r : ℕ} (hr : 1 ≤ r) (w0 : Finset V → ℝ)
    (hw0 : ∀ e, 0 ≤ w0 e) (hW : 0 < totalW r w0) (C : ℝ) (hC : 0 < C)
    (hD1 : ∀ S : Finset V, S.card = 1 → deg r w0 S ≤ C * avgDeg r w0)
    (A : Finset V) (hsmall : totalW r (restrictW w0 A) < (1 / 2 : ℝ) * totalW r w0) :
    (A.card : ℝ) ≤ (1 - 1 / (2 * (r : ℝ) * C)) * (Fintype.card V : ℝ) := by
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast card_pos_of_totalW_pos hr hW
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hdiff_lb : (1 / 2 : ℝ) * totalW r w0 < totalW r w0 - totalW r (restrictW w0 A) := by
    linarith
  have hdiff_ub : totalW r w0 - totalW r (restrictW w0 A) ≤
      ((Fintype.card V - A.card : ℕ) : ℝ) * (C * avgDeg r w0) := by
    calc totalW r w0 - totalW r (restrictW w0 A)
        ≤ ∑ v ∈ Finset.univ \ A, deg r w0 {v} := totalW_sub_restrictW_le r w0 hw0 A
      _ ≤ ∑ _v ∈ Finset.univ \ A, (C * avgDeg r w0) :=
          Finset.sum_le_sum fun v _ => hD1 {v} (card_singleton v)
      _ = ((Finset.univ \ A).card : ℝ) * (C * avgDeg r w0) := by simp
      _ = ((Fintype.card V - A.card : ℕ) : ℝ) * (C * avgDeg r w0) := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ A), Finset.card_univ]
  have hAleN : A.card ≤ Fintype.card V := Finset.card_le_univ A
  have hsubR : ((Fintype.card V - A.card : ℕ) : ℝ) = (Fintype.card V : ℝ) - (A.card : ℝ) := by
    rw [Nat.cast_sub hAleN]
  rw [hsubR] at hdiff_ub
  have havg_eq : avgDeg r w0 = (r : ℝ) * totalW r w0 / (Fintype.card V : ℝ) := rfl
  rw [havg_eq] at hdiff_ub
  have h1 : (1 / 2 : ℝ) * totalW r w0 <
      ((Fintype.card V : ℝ) - (A.card : ℝ)) * (C * ((r : ℝ) * totalW r w0 / (Fintype.card V : ℝ))) :=
    lt_of_lt_of_le hdiff_lb hdiff_ub
  have h2 : (Fintype.card V : ℝ) / (2 * (r : ℝ) * C) ≤ (Fintype.card V : ℝ) - (A.card : ℝ) := by
    have hdenom : 0 < 2 * (r : ℝ) * C := by positivity
    rw [div_le_iff₀ hdenom]
    have hmul : (1 / 2 : ℝ) * totalW r w0 * (Fintype.card V : ℝ) <
        ((Fintype.card V : ℝ) - (A.card : ℝ)) * C * (r : ℝ) * totalW r w0 := by
      have h' := mul_lt_mul_of_pos_right h1 hNpos
      have hrw : ((Fintype.card V : ℝ) - (A.card : ℝ)) *
          (C * ((r : ℝ) * totalW r w0 / (Fintype.card V : ℝ))) * (Fintype.card V : ℝ) =
          ((Fintype.card V : ℝ) - (A.card : ℝ)) * C * (r : ℝ) * totalW r w0 := by
        field_simp [hNpos.ne']
      linarith
    have hdiv : (1 / 2 : ℝ) * (Fintype.card V : ℝ) <
        ((Fintype.card V : ℝ) - (A.card : ℝ)) * C * (r : ℝ) := by
      nlinarith
    linarith
  have h3 : (1 - 1 / (2 * (r : ℝ) * C)) * (Fintype.card V : ℝ) =
      (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (2 * (r : ℝ) * C) := by
    ring
  linarith

private theorem container_step_two (w0 : Finset V → ℝ) (hw0 : ∀ e, 0 ≤ w0 e)
    (hW : 0 < totalW 2 w0) (C τ : ℝ) (hC : 1 ≤ C) (hτ : 0 < τ)
    (hD1 : ∀ S : Finset V, S.card = 1 → deg 2 w0 S ≤ C * avgDeg 2 w0)
    (hD2 : ∀ S : Finset V, S.card = 2 → deg 2 w0 S ≤ C * τ * avgDeg 2 w0)
    (hτ_ub : τ ≤ 1 / (16 * C ^ 2)) :
    ∃ 𝒞 : Finset (Finset V),
      (∀ I : Finset V, IsIndep 2 w0 I → ∃ A ∈ 𝒞, I ⊆ A) ∧
      (∀ A ∈ 𝒞, (A.card : ℝ) ≤ (1 - 1 / (8 * C)) * (Fintype.card V : ℝ)) ∧
      𝒞.card ≤ (Fintype.card V + 1) ^ ⌊2 * C * τ * (Fintype.card V : ℝ)⌋₊ := by
  set N := Fintype.card V
  set k := ⌊2 * C * τ * (N : ℝ)⌋₊
  set ℱ := Finset.univ.powerset.filter (fun T : Finset V => T.card ≤ k)
  set 𝒞 := (ℱ.image (fun T => let res := kwLoop w0 T N Finset.univ ∅; res.1 ∪ res.2)).filter
      (fun A => (A.card : ℝ) ≤ (1 - 1 / (8 * C)) * (N : ℝ))
  refine ⟨𝒞, ?_, ?_, ?_⟩
  · intro I hI
    have hD2' : ∀ e ∈ edges V 2, w0 e ≤ C * τ * avgDeg 2 w0 := by
      intro e he
      rw [mem_edges_iff] at he
      simpa [deg_eq_self_of_card w0 he] using hD2 e he
    have hprops := kwLoop_props w0 hw0 hW C τ (by linarith) hτ hD2' I hI N Finset.univ ∅
      (by simp [N]) (Finset.disjoint_empty_right _) (by simp) (empty_subset _)
    obtain ⟨_, _, _, _, hIsub, htot, hTcard, hreplay⟩ := hprops
    set res := kwLoop w0 I N Finset.univ ∅
    have hT_le_k : res.2.card ≤ k := by
      apply Nat.le_floor
      have hcard_le : (((Finset.univ : Finset V).card - res.1.card : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.sub_le (Finset.univ : Finset V).card res.1.card
      have h2Cτ : 0 ≤ 2 * C * τ := by positivity
      calc (res.2.card : ℝ) = ((res.2.card - (∅ : Finset V).card : ℕ) : ℝ) := by simp
        _ ≤ 2 * C * τ * (((Finset.univ : Finset V).card - res.1.card : ℕ) : ℝ) := hTcard
        _ ≤ 2 * C * τ * (N : ℝ) := mul_le_mul_of_nonneg_left hcard_le h2Cτ
    have hT_mem : res.2 ∈ ℱ := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hT_le_k⟩
    have hA_card : (res.1.card : ℝ) ≤ (1 - 1 / (4 * C)) * (N : ℝ) := by
      have h := totalW_restrictW_card_bound (by norm_num) w0 hw0 hW C (by linarith) hD1 res.1 htot
      have hrw : 2 * ((2 : ℕ) : ℝ) * C = 4 * C := by norm_num
      rw [hrw] at h
      exact h
    have hT_card_R : (res.2.card : ℝ) ≤ (1 / (8 * C)) * (N : ℝ) := by
      have hk_le : (res.2.card : ℝ) ≤ 2 * C * τ * (N : ℝ) := by
        have hcard_le : (((Finset.univ : Finset V).card - res.1.card : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.sub_le (Finset.univ : Finset V).card res.1.card
        have h2Cτ : 0 ≤ 2 * C * τ := by positivity
        calc (res.2.card : ℝ) = ((res.2.card - (∅ : Finset V).card : ℕ) : ℝ) := by simp
          _ ≤ 2 * C * τ * (((Finset.univ : Finset V).card - res.1.card : ℕ) : ℝ) := hTcard
          _ ≤ 2 * C * τ * (N : ℝ) := mul_le_mul_of_nonneg_left hcard_le h2Cτ
      have h2Cτ_le : 2 * C * τ ≤ 1 / (8 * C) := by
        have hCpos : 0 < C := by linarith
        have hmul := mul_le_mul_of_nonneg_left hτ_ub (show (0 : ℝ) ≤ 2 * C by positivity)
        have hrw : 2 * C * (1 / (16 * C ^ 2)) = 1 / (8 * C) := by field_simp [hCpos.ne']; ring
        linarith
      exact hk_le.trans (mul_le_mul_of_nonneg_right h2Cτ_le (Nat.cast_nonneg N))
    have hunion_card : ((res.1 ∪ res.2).card : ℝ) ≤ (1 - 1 / (8 * C)) * (N : ℝ) := by
      have hu : ((res.1 ∪ res.2).card : ℝ) ≤ (res.1.card : ℝ) + (res.2.card : ℝ) := by
        exact_mod_cast Finset.card_union_le res.1 res.2
      have hring : (1 - 1 / (4 * C)) * (N : ℝ) + 1 / (8 * C) * (N : ℝ) =
          (1 - 1 / (8 * C)) * (N : ℝ) := by ring
      linarith
    refine ⟨res.1 ∪ res.2, mem_filter.mpr ⟨mem_image.mpr ⟨res.2, hT_mem, ?_⟩, hunion_card⟩, hIsub⟩
    dsimp only
    rw [hreplay]
  · intro A hA
    exact (mem_filter.mp hA).2
  · calc 𝒞.card
        ≤ (ℱ.image (fun T => let res := kwLoop w0 T N Finset.univ ∅; res.1 ∪ res.2)).card :=
          card_filter_le _ _
      _ ≤ ℱ.card := card_image_le
      _ ≤ (N + 1) ^ k := card_powerset_le V k

/-! #### Inductive step `r ≥ 3`: Weighted Scythe Algorithm (Saxton–Thomason) -/

private noncomputable def activeW (r : ℕ) (w0 : Finset V → ℝ) (b : ℕ → ℝ)
    (A : Finset V) (a : Finset V → ℝ) (e : Finset V) : ℝ :=
  if e ⊆ A ∧ ∀ S ∈ e.powerset, 1 ≤ S.card → S.card ≤ r - 1 → deg (r - 1) a S < b S.card
  then w0 e else 0

private lemma activeW_nonneg {r : ℕ} {w0 : Finset V → ℝ} (hw0 : ∀ e, 0 ≤ w0 e)
    (b : ℕ → ℝ) (A : Finset V) (a : Finset V → ℝ) (e : Finset V) :
    0 ≤ activeW r w0 b A a e := by
  unfold activeW; split_ifs; exact hw0 e; exact le_rfl

private lemma activeW_le {r : ℕ} {w0 : Finset V → ℝ} (hw0 : ∀ e, 0 ≤ w0 e)
    (b : ℕ → ℝ) (A : Finset V) (a : Finset V → ℝ) (e : Finset V) :
    activeW r w0 b A a e ≤ w0 e := by
  unfold activeW; split_ifs; exact le_rfl; exact hw0 e

private lemma activeW_supp {r : ℕ} {w0 : Finset V → ℝ} (b : ℕ → ℝ)
    (A : Finset V) (a : Finset V → ℝ) {e : Finset V} (h : activeW r w0 b A a e ≠ 0) :
    e ⊆ A := by
  unfold activeW at h
  split_ifs at h with hcond
  · exact hcond.1
  · exact absurd rfl h

private lemma totalW_activeW_empty {r : ℕ} (hr : 1 ≤ r) (w0 : Finset V → ℝ)
    (b : ℕ → ℝ) (a : Finset V → ℝ) :
    totalW r (activeW r w0 b ∅ a) = 0 := by
  unfold totalW activeW
  apply Finset.sum_eq_zero
  intro e he
  have hne : e ≠ ∅ := by
    intro h; rw [mem_edges_iff, h] at he; simp at he; omega
  have hns : ¬ e ⊆ (∅ : Finset V) := fun hs => hne (Finset.subset_empty.mp hs)
  simp [hns]

private noncomputable def addLink (r : ℕ) (w : Finset V → ℝ) (v : V) (a : Finset V → ℝ)
    (f : Finset V) : ℝ :=
  a f + if f.card = r - 1 ∧ v ∉ f then w (insert v f) else 0

omit [Fintype V] in
private lemma addLink_nonneg {r : ℕ} {w a : Finset V → ℝ}
    (hw : ∀ e, 0 ≤ w e) (ha : ∀ f, 0 ≤ a f) (v : V) (f : Finset V) :
    0 ≤ addLink r w v a f := by
  unfold addLink
  have h1 := ha f
  split_ifs
  · linarith [hw (insert v f)]
  · linarith

private lemma totalW_addLink {r : ℕ} (hr : 2 ≤ r) (w a : Finset V → ℝ) (v : V) :
    totalW (r - 1) (addLink r w v a) = totalW (r - 1) a + deg r w {v} := by
  unfold totalW addLink deg
  rw [Finset.sum_add_distrib]
  congr 1
  have hfilt : ∑ f ∈ edges V (r - 1), (if f.card = r - 1 ∧ v ∉ f then w (insert v f) else 0) =
      ∑ f ∈ (edges V (r - 1)).filter (fun f => v ∉ f), w (insert v f) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [mem_edges_iff] at hf
    simp [hf]
  rw [hfilt]
  refine Finset.sum_nbij (fun f => insert v f) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨hf1, hvf⟩ := mem_filter.mp hf
    rw [mem_edges_iff] at hf1
    refine mem_filter.mpr ⟨?_, by simp⟩
    rw [mem_edges_iff, card_insert_of_notMem hvf]
    omega
  · intro f1 hf1 f2 hf2 heq
    have hv1 : v ∉ f1 := (mem_filter.mp hf1).2
    have hv2 : v ∉ f2 := (mem_filter.mp hf2).2
    have h1 := congrArg (fun s => s.erase v) heq
    simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using h1
  · intro e he
    obtain ⟨he1, hvsub⟩ := mem_filter.mp he
    rw [mem_edges_iff] at he1
    have hve : v ∈ e := hvsub (mem_singleton_self v)
    refine ⟨e.erase v, mem_filter.mpr ⟨?_, notMem_erase v e⟩, insert_erase hve⟩
    rw [mem_edges_iff, card_erase_of_mem hve]
    omega
  · intro _ _; rfl

private lemma deg_addLink_mem {r : ℕ} (w a : Finset V → ℝ) {v : V} {S : Finset V} (hvS : v ∈ S) :
    deg (r - 1) (addLink r w v a) S = deg (r - 1) a S := by
  unfold deg addLink
  refine Finset.sum_congr rfl fun f hf => ?_
  have hvf : v ∈ f := (mem_filter.mp hf).2 hvS
  simp [hvf]

private lemma deg_addLink_notMem {r : ℕ} (hr : 2 ≤ r) (w a : Finset V → ℝ)
    {v : V} {S : Finset V} (hvS : v ∉ S) :
    deg (r - 1) (addLink r w v a) S = deg (r - 1) a S + deg r w (insert v S) := by
  unfold deg addLink
  rw [Finset.sum_add_distrib]
  congr 1
  have hfilt : ∑ f ∈ (edges V (r - 1)).filter (fun f => S ⊆ f),
      (if f.card = r - 1 ∧ v ∉ f then w (insert v f) else 0) =
      ∑ f ∈ ((edges V (r - 1)).filter (fun f => S ⊆ f)).filter (fun f => v ∉ f), w (insert v f) := by
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hc : f.card = r - 1 := mem_edges_iff.mp (mem_filter.mp hf).1
    simp [hc]
  rw [hfilt]
  refine Finset.sum_nbij (fun f => insert v f) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨hf1, hvf⟩ := mem_filter.mp hf
    obtain ⟨hf2, hSf⟩ := mem_filter.mp hf1
    rw [mem_edges_iff] at hf2
    refine mem_filter.mpr ⟨?_, insert_subset_insert v hSf⟩
    rw [mem_edges_iff, card_insert_of_notMem hvf]
    omega
  · intro f1 hf1 f2 hf2 heq
    have hv1 : v ∉ f1 := (mem_filter.mp hf1).2
    have hv2 : v ∉ f2 := (mem_filter.mp hf2).2
    have h1 := congrArg (fun s => s.erase v) heq
    simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using h1
  · intro e he
    obtain ⟨he1, hsub⟩ := mem_filter.mp he
    rw [mem_edges_iff] at he1
    have hve : v ∈ e := hsub (mem_insert_self v S)
    have hSer : S ⊆ e.erase v := by
      intro x hxS
      exact mem_erase.mpr ⟨fun hxv => hvS (hxv ▸ hxS), hsub (mem_insert_of_mem hxS)⟩
    refine ⟨e.erase v, mem_filter.mpr ⟨mem_filter.mpr ⟨?_, hSer⟩, notMem_erase v e⟩,
      insert_erase hve⟩
    rw [mem_edges_iff, card_erase_of_mem hve]
    omega
  · intro _ _; rfl

private lemma isIndep_addLink {r : ℕ} (hr : 2 ≤ r) {w0 w a : Finset V → ℝ}
    {I : Finset V} (hI : IsIndep r w0 I) {v : V} (hvI : v ∈ I)
    (hw_le : ∀ e, w e ≤ w0 e) (ha_ind : IsIndep (r - 1) a I)
    (ha_nn : ∀ f, 0 ≤ a f) :
    IsIndep (r - 1) (addLink r w v a) I := by
  intro f hf hpos hfI
  unfold addLink at hpos
  have ha0 : a f = 0 := by
    by_contra hne
    exact ha_ind f hf (lt_of_le_of_ne (ha_nn f) (Ne.symm hne)) hfI
  rw [ha0, zero_add] at hpos
  split_ifs at hpos with hcond
  · have hedge : insert v f ∈ edges V r := by
      rw [mem_edges_iff, card_insert_of_notMem hcond.2]
      omega
    have hw0pos : 0 < w0 (insert v f) := lt_of_lt_of_le hpos (hw_le (insert v f))
    exact hI (insert v f) hedge hw0pos (insert_subset_iff.mpr ⟨hvI, hfI⟩)
  · exact lt_irrefl 0 hpos

private lemma totalW_restrictW_sub_activeW_le {r : ℕ}
    {w0 : Finset V → ℝ} (hw0 : ∀ e, 0 ≤ w0 e) (b : ℕ → ℝ) (A : Finset V) (a : Finset V → ℝ) :
    totalW r (restrictW w0 A) - totalW r (activeW r w0 b A a) ≤
      ∑ j ∈ Finset.Icc 1 (r - 1),
        ∑ S ∈ (edges V j).filter (fun S => b j ≤ deg (r - 1) a S), deg r w0 S := by
  have hrhs : ∑ j ∈ Finset.Icc 1 (r - 1),
      ∑ S ∈ (edges V j).filter (fun S => b j ≤ deg (r - 1) a S), deg r w0 S =
      ∑ e ∈ edges V r,
        (∑ j ∈ Finset.Icc 1 (r - 1),
          (((edges V j).filter (fun S => b j ≤ deg (r - 1) a S ∧ S ⊆ e)).card : ℝ)) * w0 e := by
    have hinner : ∀ j ∈ Finset.Icc 1 (r - 1),
        ∑ S ∈ (edges V j).filter (fun S => b j ≤ deg (r - 1) a S), deg r w0 S =
        ∑ e ∈ edges V r,
          (((edges V j).filter (fun S => b j ≤ deg (r - 1) a S ∧ S ⊆ e)).card : ℝ) * w0 e := by
      intro j _
      trans ∑ S ∈ (edges V j).filter (fun S => b j ≤ deg (r - 1) a S),
          ∑ e ∈ edges V r, (if S ⊆ e then w0 e else 0)
      · refine Finset.sum_congr rfl fun S _ => ?_
        unfold deg
        rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_mul]
  rw [hrhs]
  unfold totalW
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  unfold restrictW activeW
  by_cases heA : e ⊆ A
  · by_cases hsat : ∀ S ∈ e.powerset, 1 ≤ S.card → S.card ≤ r - 1 → deg (r - 1) a S < b S.card
    · rw [ite_eq_left heA, ite_eq_left ⟨heA, hsat⟩, sub_self]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (hw0 e)
    · rw [ite_eq_left heA, ite_eq_right (fun h => hsat h.2), sub_zero]
      push Not at hsat
      obtain ⟨S0, hS0p, hS0ge, hS0le, hS0sat⟩ := hsat
      have hS0sub : S0 ⊆ e := mem_powerset.mp hS0p
      have hge1 : (1 : ℝ) ≤ ∑ j ∈ Finset.Icc 1 (r - 1),
          (((edges V j).filter (fun S => b j ≤ deg (r - 1) a S ∧ S ⊆ e)).card : ℝ) := by
        have hmem_Icc : S0.card ∈ Finset.Icc 1 (r - 1) := Finset.mem_Icc.mpr ⟨hS0ge, hS0le⟩
        have hS0_in : S0 ∈ (edges V S0.card).filter (fun S => b S0.card ≤ deg (r - 1) a S ∧ S ⊆ e) :=
          mem_filter.mpr ⟨mem_edges_iff.mpr rfl, hS0sat, hS0sub⟩
        have h1 : (1 : ℝ) ≤ (((edges V S0.card).filter
            (fun S => b S0.card ≤ deg (r - 1) a S ∧ S ⊆ e)).card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr ⟨S0, hS0_in⟩
        exact h1.trans (Finset.single_le_sum
          (f := fun j => (((edges V j).filter (fun S => b j ≤ deg (r - 1) a S ∧ S ⊆ e)).card : ℝ))
          (fun _ _ => Nat.cast_nonneg _) hmem_Icc)
      calc w0 e = 1 * w0 e := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hge1 (hw0 e)
  · rw [ite_eq_right heA, ite_eq_right (fun h => heA h.1), sub_self]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (hw0 e)

private noncomputable def scytheLoop (r : ℕ) (w0 : Finset V → ℝ) (b : ℕ → ℝ) (target : ℝ)
    (I : Finset V) :
    ℕ → Finset V → Finset V → (Finset V → ℝ) → Finset V × Finset V × (Finset V → ℝ)
  | 0, A, T, a => (A, T, a)
  | fuel + 1, A, T, a =>
    if hA : A.Nonempty then
      let w := activeW r w0 b A a
      if totalW r w < (1 / 4 : ℝ) * totalW r w0 ∨ target ≤ totalW (r - 1) a then
        (A, T, a)
      else
        let v := pickMax r w A hA
        if v ∈ I then
          scytheLoop r w0 b target I fuel (A.erase v) (insert v T) (addLink r w v a)
        else
          scytheLoop r w0 b target I fuel (A.erase v) T a
    else
      (A, T, a)

private theorem scytheLoop_props {r : ℕ} (hr : 3 ≤ r) (w0 : Finset V → ℝ) (hw0 : ∀ e, 0 ≤ w0 e)
    (hW : 0 < totalW r w0) (C τ : ℝ) (_hC : 1 ≤ C) (_hτ : 0 < τ)
    (hD : ∀ j, 1 ≤ j → j ≤ r → ∀ S : Finset V, S.card = j →
      deg r w0 S ≤ C * τ ^ (j - 1) * avgDeg r w0)
    (hτN : 4 * C ≤ τ * (Fintype.card V : ℝ))
    (b : ℕ → ℝ) (I : Finset V) (hI : IsIndep r w0 I) :
    let target := (1 / 4 : ℝ) * τ * (Fintype.card V : ℝ) * avgDeg r w0
    ∀ (fuel : ℕ) (A T : Finset V) (a : Finset V → ℝ),
      A.card ≤ fuel →
      Disjoint A T →
      I ⊆ A ∪ T →
      T ⊆ I →
      (∀ f, 0 ≤ a f) →
      IsIndep (r - 1) a I →
      totalW (r - 1) a ≤ 2 * target →
      (∀ j, 1 ≤ j → j ≤ r - 1 → ∀ S : Finset V, S.card = j →
        deg (r - 1) a S ≤ b j + C * τ ^ j * avgDeg r w0) →
      let res := scytheLoop r w0 b target I fuel A T a
      res.1 ⊆ A ∧
      T ⊆ res.2.1 ∧
      res.2.1 ⊆ T ∪ A ∧
      res.2.1 ⊆ I ∧
      I ⊆ res.1 ∪ res.2.1 ∧
      (∀ f, 0 ≤ res.2.2 f) ∧
      IsIndep (r - 1) res.2.2 I ∧
      totalW (r - 1) res.2.2 ≤ 2 * target ∧
      (∀ j, 1 ≤ j → j ≤ r - 1 → ∀ S : Finset V, S.card = j →
        deg (r - 1) res.2.2 S ≤ b j + C * τ ^ j * avgDeg r w0) ∧
      (totalW r (activeW r w0 b res.1 res.2.2) < (1 / 4 : ℝ) * totalW r w0 ∨
        target ≤ totalW (r - 1) res.2.2) ∧
      ((res.2.1.card - T.card : ℕ) : ℝ) * ((1 / 4 : ℝ) * avgDeg r w0) ≤
        totalW (r - 1) res.2.2 - totalW (r - 1) a ∧
      scytheLoop r w0 b target res.2.1 fuel A T a = res := by
  intro target fuel
  induction fuel with
  | zero =>
    intro A T a hfuel hdisj hIT hTI ha_nn ha_ind ha_tot ha_deg
    have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hfuel)
    subst hA
    have h0 : totalW r (activeW r w0 b ∅ a) = 0 := totalW_activeW_empty (by omega) w0 b a
    simp only [scytheLoop, h0, Nat.sub_self, Nat.cast_zero, zero_mul, sub_self]
    exact ⟨Subset.rfl, Subset.rfl, subset_union_left, hTI, hIT, ha_nn, ha_ind, ha_tot, ha_deg,
      Or.inl (by linarith), le_rfl, trivial⟩
  | succ fuel ih =>
    intro A T a hfuel hdisj hIT hTI ha_nn ha_ind ha_tot ha_deg
    by_cases hA : A.Nonempty
    · set w := activeW r w0 b A a
      by_cases hstop : totalW r w < (1 / 4 : ℝ) * totalW r w0 ∨ target ≤ totalW (r - 1) a
      · have hres : scytheLoop r w0 b target I (fuel + 1) A T a = (A, T, a) := by
          simp only [scytheLoop, dite_eq_left hA, ite_eq_left hstop, w]
        rw [hres]
        refine ⟨Subset.rfl, Subset.rfl, subset_union_left, hTI, hIT, ha_nn, ha_ind, ha_tot, ha_deg,
          hstop, by simp, ?_⟩
        simp only [scytheLoop, dite_eq_left hA]; exact ite_eq_left hstop
      · push Not at hstop
        obtain ⟨hWge, ha_lt⟩ := hstop
        have hnotstop : ¬ (totalW r (activeW r w0 b A a) < (1 / 4 : ℝ) * totalW r w0 ∨
            target ≤ totalW (r - 1) a) := by
          push Not; exact ⟨hWge, ha_lt⟩
        set v := pickMax r w A hA
        have hvA : v ∈ A := pickMax_mem r w A hA
        by_cases hvI : v ∈ I
        · set A' := A.erase v
          set T' := insert v T
          set a' := addLink r w v a
          have hres : scytheLoop r w0 b target I (fuel + 1) A T a =
              scytheLoop r w0 b target I fuel A' T' a' := by
            simp only [scytheLoop, dite_eq_left hA, ite_eq_right hnotstop, ite_eq_left hvI, w, v, A', T', a']
          rw [hres]
          have hA'sub : A' ⊆ A := erase_subset v A
          have hfuel' : A'.card ≤ fuel := by
            have : A'.card < A.card := card_erase_lt_of_mem hvA; omega
          have hdisj' : Disjoint A' T' := by
            rw [Finset.disjoint_insert_right]
            exact ⟨notMem_erase v A, hdisj.mono_left hA'sub⟩
          have hT'I : T' ⊆ I := insert_subset_iff.mpr ⟨hvI, hTI⟩
          have hIT' : I ⊆ A' ∪ T' := by
            intro x hxI
            rcases mem_union.mp (hIT hxI) with hxA | hxT
            · by_cases hxv : x = v
              · exact mem_union_right _ (hxv ▸ mem_insert_self v T)
              · exact mem_union_left _ (mem_erase.mpr ⟨hxv, hxA⟩)
            · exact mem_union_right _ (mem_insert_of_mem hxT)
          have hw_nn : ∀ e, 0 ≤ w e := activeW_nonneg hw0 b A a
          have hw_le : ∀ e, w e ≤ w0 e := activeW_le hw0 b A a
          have ha'_nn : ∀ f, 0 ≤ a' f := addLink_nonneg hw_nn ha_nn v
          have ha'_ind : IsIndep (r - 1) a' I :=
            isIndep_addLink (by omega) hI hvI hw_le ha_ind ha_nn
          have htot_eq : totalW (r - 1) a' = totalW (r - 1) a + deg r w {v} :=
            totalW_addLink (by omega) w a v
          have hdeg_le_w0 : ∀ S, deg r w S ≤ deg r w0 S := fun S =>
            Finset.sum_le_sum fun e _ => hw_le e
          have havg_nn : 0 ≤ avgDeg r w0 := by
            unfold avgDeg; positivity
          have hdeg_v_ub : deg r w {v} ≤ C * avgDeg r w0 := by
            have h1 := hD 1 le_rfl (by omega) {v} (card_singleton v)
            simp only [Nat.sub_self, pow_zero, mul_one] at h1
            exact (hdeg_le_w0 {v}).trans h1
          have ha'_tot : totalW (r - 1) a' ≤ 2 * target := by
            have hC_le : C * avgDeg r w0 ≤ target := by
              have : 4 * C * avgDeg r w0 ≤ τ * (Fintype.card V : ℝ) * avgDeg r w0 :=
                mul_le_mul_of_nonneg_right hτN havg_nn
              dsimp only [target]
              linarith
            linarith
          have ha'_deg : ∀ j, 1 ≤ j → j ≤ r - 1 → ∀ S : Finset V, S.card = j →
              deg (r - 1) a' S ≤ b j + C * τ ^ j * avgDeg r w0 := by
            intro j hj1 hj2 S hSc
            by_cases hvS : v ∈ S
            · rw [deg_addLink_mem w a hvS]
              exact ha_deg j hj1 hj2 S hSc
            · rw [deg_addLink_notMem (by omega) w a hvS]
              by_cases hsat : b j ≤ deg (r - 1) a S
              · have hzero : deg r w (insert v S) = 0 := by
                  unfold deg
                  apply Finset.sum_eq_zero
                  intro e he
                  have hSsub : S ⊆ e := (subset_insert v S).trans (mem_filter.mp he).2
                  unfold w activeW
                  split_ifs with hcond
                  · exfalso
                    have hlt := hcond.2 S (mem_powerset.mpr hSsub) (by omega) (by omega)
                    rw [hSc] at hlt
                    linarith
                  · rfl
                rw [hzero, add_zero]
                exact ha_deg j hj1 hj2 S hSc
              · push Not at hsat
                have hSc' : (insert v S).card = j + 1 := by
                  rw [card_insert_of_notMem hvS, hSc]
                have hstep := hD (j + 1) (by omega) (by omega) (insert v S) hSc'
                simp only [Nat.add_sub_cancel] at hstep
                have hle := (hdeg_le_w0 (insert v S)).trans hstep
                linarith
          have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
            exact_mod_cast card_pos_of_totalW_pos (by omega) hW
          have hdeg_v_lb : (1 / 4 : ℝ) * avgDeg r w0 ≤ deg r w {v} := by
            have hge := pickMax_ge r w A hA (fun e _ hne => activeW_supp b A a hne)
            have hcardA : (A.card : ℝ) ≤ (Fintype.card V : ℝ) := by
              exact_mod_cast Finset.card_le_univ A
            have hdeg_nn : 0 ≤ deg r w {v} := deg_nonneg hw_nn {v}
            have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            have h1 : (r : ℝ) * ((1 / 4 : ℝ) * totalW r w0) ≤ (r : ℝ) * totalW r w :=
              mul_le_mul_of_nonneg_left hWge hr_nn
            have h2 : (A.card : ℝ) * deg r w {v} ≤ (Fintype.card V : ℝ) * deg r w {v} :=
              mul_le_mul_of_nonneg_right hcardA hdeg_nn
            unfold avgDeg
            rw [mul_div_assoc', div_le_iff₀ hNpos]
            linarith
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
            ih A' T' a' hfuel' hdisj' hIT' hT'I ha'_nn ha'_ind ha'_tot ha'_deg
          set res := scytheLoop r w0 b target I fuel A' T' a'
          have hv_not_T : v ∉ T := Finset.disjoint_left.mp hdisj hvA
          have hT'card : T'.card = T.card + 1 := card_insert_of_notMem hv_not_T
          have hres_ge : T'.card ≤ res.2.1.card := card_le_card h2
          have hcount : ((res.2.1.card - T.card : ℕ) : ℝ) * ((1 / 4 : ℝ) * avgDeg r w0) ≤
              totalW (r - 1) res.2.2 - totalW (r - 1) a := by
            have hsub : ((res.2.1.card - T.card : ℕ) : ℝ) =
                ((res.2.1.card - T'.card : ℕ) : ℝ) + 1 := by
              have : res.2.1.card - T.card = (res.2.1.card - T'.card) + 1 := by omega
              exact_mod_cast this
            rw [hsub]
            linarith
          have hreplay : scytheLoop r w0 b target res.2.1 (fuel + 1) A T a = res := by
            have hv_res : v ∈ res.2.1 := h2 (mem_insert_self v T)
            simp only [scytheLoop, dite_eq_left hA, ite_eq_right hnotstop, ite_eq_left hv_res, w, v]
            exact h12
          refine ⟨h1.trans hA'sub, (subset_insert v T).trans h2, ?_, h4, h5, h6, h7, h8, h9, h10,
            hcount, hreplay⟩
          calc res.2.1 ⊆ T' ∪ A' := h3
            _ ⊆ T ∪ A := by
              intro x hx
              rcases mem_union.mp hx with hxT' | hxA'
              · rcases mem_insert.mp hxT' with rfl | hxT
                · exact mem_union_right _ hvA
                · exact mem_union_left _ hxT
              · exact mem_union_right _ (hA'sub hxA')
        · set A' := A.erase v
          have hres : scytheLoop r w0 b target I (fuel + 1) A T a =
              scytheLoop r w0 b target I fuel A' T a := by
            simp only [scytheLoop, dite_eq_left hA, ite_eq_right hnotstop, ite_eq_right hvI, w, v, A']
          rw [hres]
          have hA'sub : A' ⊆ A := erase_subset v A
          have hfuel' : A'.card ≤ fuel := by
            have : A'.card < A.card := card_erase_lt_of_mem hvA; omega
          have hdisj' : Disjoint A' T := hdisj.mono_left hA'sub
          have hIT' : I ⊆ A' ∪ T := by
            intro x hxI
            rcases mem_union.mp (hIT hxI) with hxA | hxT
            · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hvI (h ▸ hxI), hxA⟩)
            · exact mem_union_right _ hxT
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
            ih A' T a hfuel' hdisj' hIT' hTI ha_nn ha_ind ha_tot ha_deg
          set res := scytheLoop r w0 b target I fuel A' T a
          have hreplay : scytheLoop r w0 b target res.2.1 (fuel + 1) A T a = res := by
            have hv_not_res : v ∉ res.2.1 := by
              intro hvr
              rcases mem_union.mp (h3 hvr) with hvT | hvA'
              · exact Finset.disjoint_left.mp hdisj hvA hvT
              · exact (mem_erase.mp hvA').1 rfl
            simp only [scytheLoop, dite_eq_left hA, ite_eq_right hnotstop, ite_eq_right hv_not_res, w, v]
            exact h12
          exact ⟨h1.trans hA'sub, h2, h3.trans (union_subset_union_right hA'sub), h4, h5,
            h6, h7, h8, h9, h10, h11, hreplay⟩
    · have hres : scytheLoop r w0 b target I (fuel + 1) A T a = (A, T, a) := by
        simp only [scytheLoop, dite_eq_right hA]
      rw [hres]
      have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst hAe
      have h0 : totalW r (activeW r w0 b ∅ a) = 0 := totalW_activeW_empty (by omega) w0 b a
      refine ⟨Subset.rfl, Subset.rfl, subset_union_left, hTI, hIT, ha_nn, ha_ind, ha_tot, ha_deg,
        Or.inl (by linarith), by simp, ?_⟩
      simp only [scytheLoop, dite_eq_right hA]

private noncomputable def containerCNext (r : ℕ) (C : ℝ) : ℝ :=
  2 * ((2 ^ (r + 2) * r : ℝ) + 1) * C

private lemma one_le_containerCNext {r : ℕ} {C : ℝ} (hC : 1 ≤ C) :
    1 ≤ containerCNext r C := by
  unfold containerCNext
  have h1 : (0 : ℝ) ≤ (2 ^ (r + 2) * r : ℝ) := by positivity
  nlinarith

private noncomputable def containerAlpha : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | 2, C => 1 / (8 * C)
  | r + 3, C =>
    min (1 / (4 * ((r + 3 : ℕ) : ℝ) * C))
        (containerAlpha (r + 2) (containerCNext (r + 3) C))

private noncomputable def containerBeta : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, C => 2 * C
  | r + 3, C => 2 + containerBeta (r + 2) (containerCNext (r + 3) C)

private noncomputable def containerMinTauN : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, _ => 0
  | r + 3, C => max (4 * C) (containerMinTauN (r + 2) (containerCNext (r + 3) C))

private noncomputable def containerMaxTau : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | 2, C => 1 / (16 * C ^ 2)
  | r + 3, C =>
    min (1 / (8 * ((r + 3 : ℕ) : ℝ) * C))
        (containerMaxTau (r + 2) (containerCNext (r + 3) C))

private lemma containerAlpha_pos : ∀ r, 2 ≤ r → ∀ C, 1 ≤ C → 0 < containerAlpha r C := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    match r with
    | 0 => intro h; omega
    | 1 =>
      intro _ C hC
      simp only [containerAlpha]
      positivity
    | k + 2 =>
      intro _ C hC
      simp only [containerAlpha]
      refine lt_min ?_ (ih (by omega) _ (one_le_containerCNext hC))
      positivity

private lemma containerAlpha_lt_one : ∀ r, 2 ≤ r → ∀ C, 1 ≤ C → containerAlpha r C < 1 := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r _ =>
    match r with
    | 0 => intro h; omega
    | 1 =>
      intro _ C hC
      simp only [containerAlpha]
      rw [div_lt_one (by positivity)]
      linarith
    | k + 2 =>
      intro _ C hC
      simp only [containerAlpha]
      refine (min_le_left _ _).trans_lt ?_
      rw [div_lt_one (by positivity)]
      have hge : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k + 3 by omega)
      nlinarith

private lemma containerBeta_nonneg : ∀ r C, 1 ≤ C → 0 ≤ containerBeta r C := by
  intro r
  induction r with
  | zero => intro _ _; simp [containerBeta]
  | succ r ih =>
    match r with
    | 0 => intro _ _; simp [containerBeta]
    | 1 => intro C hC; simp [containerBeta]; positivity
    | k + 2 =>
      intro C hC
      simp only [containerBeta]
      linarith [ih (containerCNext (k + 3) C) (one_le_containerCNext hC)]

private lemma containerMaxTau_pos : ∀ r, 2 ≤ r → ∀ C, 1 ≤ C → 0 < containerMaxTau r C := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    match r with
    | 0 => intro h; omega
    | 1 =>
      intro _ C hC
      simp only [containerMaxTau]
      positivity
    | k + 2 =>
      intro _ C hC
      simp only [containerMaxTau]
      refine lt_min ?_ (ih (by omega) _ (one_le_containerCNext hC))
      positivity

private lemma pruned_weight_bound {r : ℕ} (hr : 3 ≤ r) (w0 : Finset V → ℝ)
    (hW : 0 < totalW r w0) (C τ : ℝ) (hC : 1 ≤ C) (hτ : 0 < τ)
    (hD : ∀ j, 1 ≤ j → j ≤ r → ∀ S : Finset V, S.card = j →
      deg r w0 S ≤ C * τ ^ (j - 1) * avgDeg r w0)
    (a : Finset V → ℝ) (ha_nn : ∀ f, 0 ≤ a f)
    (ha_tot : totalW (r - 1) a ≤ (1 / 2 : ℝ) * τ * (Fintype.card V : ℝ) * avgDeg r w0) :
    let b := fun j => (2 ^ (r + 2) * r : ℝ) * C * τ ^ j * avgDeg r w0
    ∑ j ∈ Finset.Icc 1 (r - 1),
      ∑ S ∈ (edges V j).filter (fun S => b j ≤ deg (r - 1) a S), deg r w0 S ≤
      (1 / 8 : ℝ) * totalW r w0 := by
  intro b
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast card_pos_of_totalW_pos (by omega) hW
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have havg_pos : 0 < avgDeg r w0 := by unfold avgDeg; positivity
  have hCpos : 0 < C := by linarith
  have hKpos : (0 : ℝ) < (2 ^ (r + 2) * r : ℝ) := by positivity
  have hterm : ∀ j ∈ Finset.Icc 1 (r - 1),
      ∑ S ∈ (edges V j).filter (fun S => b j ≤ deg (r - 1) a S), deg r w0 S ≤
      (((r - 1).choose j : ℕ) : ℝ) * totalW (r - 1) a / ((2 ^ (r + 2) * r : ℝ) * τ) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    set Sat := (edges V j).filter (fun S => b j ≤ deg (r - 1) a S)
    have hbj_pos : 0 < b j := by dsimp only [b]; positivity
    have hSat_ub : (Sat.card : ℝ) * b j ≤ (((r - 1).choose j : ℕ) : ℝ) * totalW (r - 1) a := by
      calc (Sat.card : ℝ) * b j
          = ∑ _S ∈ Sat, b j := by simp
        _ ≤ ∑ S ∈ Sat, deg (r - 1) a S := Finset.sum_le_sum fun S hS => (mem_filter.mp hS).2
        _ ≤ ∑ S ∈ edges V j, deg (r - 1) a S :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun S _ _ => deg_nonneg ha_nn S)
        _ = (((r - 1).choose j : ℕ) : ℝ) * totalW (r - 1) a := sum_deg_eq (r - 1) j a
    have hsum_deg : ∑ S ∈ Sat, deg r w0 S ≤ (Sat.card : ℝ) * (C * τ ^ (j - 1) * avgDeg r w0) := by
      calc ∑ S ∈ Sat, deg r w0 S
          ≤ ∑ _S ∈ Sat, (C * τ ^ (j - 1) * avgDeg r w0) :=
            Finset.sum_le_sum fun S hS => hD j hj1 (by omega) S (mem_edges_iff.mp (mem_filter.mp hS).1)
        _ = (Sat.card : ℝ) * (C * τ ^ (j - 1) * avgDeg r w0) := by simp
    have hpow : τ ^ j = τ ^ (j - 1) * τ := by
      cases j with
      | zero => omega
      | succ j' => simp [pow_succ]
    have hratio : C * τ ^ (j - 1) * avgDeg r w0 = b j / ((2 ^ (r + 2) * r : ℝ) * τ) := by
      dsimp only [b]
      rw [hpow]
      field_simp [hKpos.ne', hτ.ne']
    rw [hratio] at hsum_deg
    calc ∑ S ∈ Sat, deg r w0 S
        ≤ (Sat.card : ℝ) * (b j / ((2 ^ (r + 2) * r : ℝ) * τ)) := hsum_deg
      _ = ((Sat.card : ℝ) * b j) / ((2 ^ (r + 2) * r : ℝ) * τ) := by ring
      _ ≤ (((r - 1).choose j : ℕ) : ℝ) * totalW (r - 1) a / ((2 ^ (r + 2) * r : ℝ) * τ) :=
          div_le_div_of_nonneg_right hSat_ub (by positivity)
  have hsum_choose : ∑ j ∈ Finset.Icc 1 (r - 1), (((r - 1).choose j : ℕ) : ℝ) ≤ (2 ^ r : ℝ) := by
    have hnat : ∑ j ∈ Finset.Icc 1 (r - 1), (r - 1).choose j ≤ 2 ^ r := by
      have hsub : Finset.Icc 1 (r - 1) ⊆ Finset.range r := by
        intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      calc ∑ j ∈ Finset.Icc 1 (r - 1), (r - 1).choose j
          ≤ ∑ j ∈ Finset.range r, (r - 1).choose j := Finset.sum_le_sum_of_subset hsub
        _ = 2 ^ (r - 1) := by
            have : r = (r - 1) + 1 := by omega
            conv_lhs => rw [this]
            exact Nat.sum_range_choose (r - 1)
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le r 1)
    exact_mod_cast hnat
  have ha_tot' : totalW (r - 1) a ≤ (1 / 2 : ℝ) * τ * (r : ℝ) * totalW r w0 := by
    have hrw : (Fintype.card V : ℝ) * avgDeg r w0 = (r : ℝ) * totalW r w0 := by
      unfold avgDeg; field_simp [hNpos.ne']
    calc totalW (r - 1) a
        ≤ (1 / 2 : ℝ) * τ * ((Fintype.card V : ℝ) * avgDeg r w0) := by linarith
      _ = (1 / 2 : ℝ) * τ * ((r : ℝ) * totalW r w0) := by rw [hrw]
      _ = (1 / 2 : ℝ) * τ * (r : ℝ) * totalW r w0 := by ring
  have ha_tot_nn : 0 ≤ totalW (r - 1) a := by
    unfold totalW; exact Finset.sum_nonneg fun f _ => ha_nn f
  calc ∑ j ∈ Finset.Icc 1 (r - 1),
        ∑ S ∈ (edges V j).filter (fun S => b j ≤ deg (r - 1) a S), deg r w0 S
      ≤ ∑ j ∈ Finset.Icc 1 (r - 1),
          (((r - 1).choose j : ℕ) : ℝ) * totalW (r - 1) a / ((2 ^ (r + 2) * r : ℝ) * τ) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.Icc 1 (r - 1), (((r - 1).choose j : ℕ) : ℝ)) *
          (totalW (r - 1) a / ((2 ^ (r + 2) * r : ℝ) * τ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (2 ^ r : ℝ) * (totalW (r - 1) a / ((2 ^ (r + 2) * r : ℝ) * τ)) :=
        mul_le_mul_of_nonneg_right hsum_choose (div_nonneg ha_tot_nn (by positivity))
    _ ≤ (2 ^ r : ℝ) * (((1 / 2 : ℝ) * τ * (r : ℝ) * totalW r w0) / ((2 ^ (r + 2) * r : ℝ) * τ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha_tot' (by positivity)) (by positivity)
    _ = (1 / 8 : ℝ) * totalW r w0 := by
        rw [pow_add]
        have h2r : (2 ^ r : ℝ) ≠ 0 := by positivity
        field_simp [h2r, hrpos.ne', hτ.ne']
        ring

private theorem container_step :
    ∀ r, 2 ≤ r →
      ∀ (w0 : Finset V → ℝ), (∀ e, 0 ≤ w0 e) → 0 < totalW r w0 →
      ∀ (C τ : ℝ), 1 ≤ C → 0 < τ →
      (∀ j, 1 ≤ j → j ≤ r → ∀ S : Finset V, S.card = j →
        deg r w0 S ≤ C * τ ^ (j - 1) * avgDeg r w0) →
      containerMinTauN r C ≤ τ * (Fintype.card V : ℝ) →
      τ ≤ containerMaxTau r C →
      ∃ 𝒞 : Finset (Finset V),
        (∀ I : Finset V, IsIndep r w0 I → ∃ A ∈ 𝒞, I ⊆ A) ∧
        (∀ A ∈ 𝒞, (A.card : ℝ) ≤ (1 - containerAlpha r C) * (Fintype.card V : ℝ)) ∧
        𝒞.card ≤ (Fintype.card V + 1) ^ ⌊containerBeta r C * τ * (Fintype.card V : ℝ)⌋₊ := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    match r with
    | 0 => intro h; omega
    | 1 =>
      intro _ w0 hw0 hW C τ hC hτ hD _ hτ_ub
      simp only [containerAlpha, containerBeta, containerMaxTau] at hτ_ub ⊢
      have hD1 : ∀ S : Finset V, S.card = 1 → deg 2 w0 S ≤ C * avgDeg 2 w0 := by
        intro S hS; simpa using hD 1 le_rfl (by omega) S hS
      have hD2 : ∀ S : Finset V, S.card = 2 → deg 2 w0 S ≤ C * τ * avgDeg 2 w0 := by
        intro S hS; simpa using hD 2 (by omega) le_rfl S hS
      exact container_step_two w0 hw0 hW C τ hC hτ hD1 hD2 hτ_ub
    | k + 2 =>
      intro _ w0 hw0 hW C τ hC hτ hD hτN hτ_ub
      set r := k + 3
      set N := Fintype.card V
      set C' := containerCNext r C
      have hC' : 1 ≤ C' := one_le_containerCNext hC
      have hτN_4C : 4 * C ≤ τ * (N : ℝ) := le_trans (le_max_left _ _) hτN
      have hτN_ih : containerMinTauN (k + 2) C' ≤ τ * (N : ℝ) :=
        le_trans (le_max_right _ _) hτN
      have hτ_8rC : τ ≤ 1 / (8 * (r : ℝ) * C) := le_trans hτ_ub (min_le_left _ _)
      have hτ_ih : τ ≤ containerMaxTau (k + 2) C' := le_trans hτ_ub (min_le_right _ _)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast card_pos_of_totalW_pos (by omega) hW
      have havg_pos : 0 < avgDeg r w0 := by unfold avgDeg; positivity
      set b : ℕ → ℝ := fun j => (2 ^ (r + 2) * r : ℝ) * C * τ ^ j * avgDeg r w0
      set target : ℝ := (1 / 4 : ℝ) * τ * (N : ℝ) * avgDeg r w0
      set k1 := ⌊2 * τ * (N : ℝ)⌋₊
      set k2 := ⌊containerBeta (k + 2) C' * τ * (N : ℝ)⌋₊
      set ℱ := Finset.univ.powerset.filter (fun T : Finset V => T.card ≤ k1)
      -- For each T ∈ ℱ, define its local container family 𝒞_T of size ≤ (N+1)^k2
      let P_B : (Finset V → ℝ) → Prop := fun a =>
        (∀ f, 0 ≤ a f) ∧
        0 < totalW (k + 2) a ∧
        (∀ j, 1 ≤ j → j ≤ k + 2 → ∀ S : Finset V, S.card = j →
          deg (k + 2) a S ≤ C' * τ ^ (j - 1) * avgDeg (k + 2) a)
      let famT : Finset V → Finset (Finset V) := fun T =>
        let res := scytheLoop r w0 b target T N Finset.univ ∅ 0
        if hB : P_B res.2.2 then
          Classical.choose (ih (by omega) res.2.2 hB.1 hB.2.1 C' τ hC' hτ hB.2.2 hτN_ih hτ_ih)
        else
          if ((res.1 ∪ res.2.1).card : ℝ) ≤ (1 - containerAlpha r C) * (N : ℝ) then
            {res.1 ∪ res.2.1}
          else ∅
      have hfamT_card : ∀ T, (famT T).card ≤ (N + 1) ^ k2 := by
        intro T
        dsimp only [famT]
        split_ifs with hB hsz
        · exact (Classical.choose_spec
            (ih (by omega) _ hB.1 hB.2.1 C' τ hC' hτ hB.2.2 hτN_ih hτ_ih)).2.2
        · rw [card_singleton]
          exact Nat.one_le_pow _ _ (Nat.succ_pos N)
        · rw [card_empty]
          exact Nat.zero_le _
      have hfamT_sz : ∀ T A, A ∈ famT T →
          (A.card : ℝ) ≤ (1 - containerAlpha r C) * (N : ℝ) := by
        intro T A hA
        dsimp only [famT] at hA
        split_ifs at hA with hB hsz
        · have hle := (Classical.choose_spec
            (ih (by omega) _ hB.1 hB.2.1 C' τ hC' hτ hB.2.2 hτN_ih hτ_ih)).2.1 A hA
          have hα : containerAlpha r C ≤ containerAlpha (k + 2) C' := min_le_right _ _
          have hmul : (1 - containerAlpha (k + 2) C') * (N : ℝ) ≤
              (1 - containerAlpha r C) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
          exact hle.trans hmul
        · rw [mem_singleton] at hA; subst hA; exact hsz
        · simp at hA
      set 𝒞 := ℱ.biUnion famT
      refine ⟨𝒞, ?_, ?_, ?_⟩
      · intro I hI
        have h0_nn : ∀ f : Finset V, (0 : ℝ) ≤ (0 : Finset V → ℝ) f := fun _ => le_rfl
        have h0_ind : IsIndep (r - 1) (0 : Finset V → ℝ) I := fun _ _ hpos _ => lt_irrefl 0 hpos
        have h0_tot : totalW (r - 1) (0 : Finset V → ℝ) = 0 := by simp [totalW]
        have h0_deg : ∀ j, 1 ≤ j → j ≤ r - 1 → ∀ S : Finset V, S.card = j →
            deg (r - 1) (0 : Finset V → ℝ) S ≤ b j + C * τ ^ j * avgDeg r w0 := by
          intro j _ _ S _
          have hd0 : deg (r - 1) (0 : Finset V → ℝ) S = 0 := by simp [deg]
          rw [hd0]
          dsimp only [b]
          positivity
        have hprops := scytheLoop_props (by omega : 3 ≤ r) w0 hw0 hW C τ hC hτ hD hτN_4C b I hI
          N Finset.univ ∅ 0 (by simp [N]) (Finset.disjoint_empty_right _) (by simp)
          (empty_subset _) h0_nn h0_ind (by rw [h0_tot]; positivity) h0_deg
        obtain ⟨_, _, _, _, hIsub, ha_nn, ha_ind, ha_tot, ha_deg, hstop, hTcount, hreplay⟩ := hprops
        set res := scytheLoop r w0 b target I N Finset.univ ∅ 0
        -- Show res.2.1 ∈ ℱ
        have hT_le_2τN : (res.2.1.card : ℝ) ≤ 2 * τ * (N : ℝ) := by
          have h1 : (res.2.1.card : ℝ) * ((1 / 4 : ℝ) * avgDeg r w0) ≤
              totalW (r - 1) res.2.2 := by
            simpa [h0_tot] using hTcount
          have h2 : totalW (r - 1) res.2.2 ≤ 2 * target := ha_tot
          dsimp only [target] at h2
          nlinarith
        have hT_mem : res.2.1 ∈ ℱ :=
          mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), Nat.le_floor hT_le_2τN⟩
        -- Case split on whether Exit B (target ≤ totalW (k+2) res.2.2) holds
        by_cases hB_tot : target ≤ totalW (k + 2) res.2.2
        · -- Exit B: verify P_B res.2.2 holds
          have htarget_pos : 0 < target := by dsimp only [target]; positivity
          have hW_a_pos : 0 < totalW (k + 2) res.2.2 := lt_of_lt_of_le htarget_pos hB_tot
          have havg_a_lb : (1 / 2 : ℝ) * τ * avgDeg r w0 ≤ avgDeg (k + 2) res.2.2 := by
            have havg_eq : avgDeg (k + 2) res.2.2 =
                ((k + 2 : ℕ) : ℝ) * totalW (k + 2) res.2.2 / (N : ℝ) := rfl
            have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
              exact_mod_cast (show 2 ≤ k + 2 by omega)
            rw [havg_eq, le_div_iff₀ hNpos]
            dsimp only [target] at hB_tot
            nlinarith
          have hdeg_a : ∀ j, 1 ≤ j → j ≤ k + 2 → ∀ S : Finset V, S.card = j →
              deg (k + 2) res.2.2 S ≤ C' * τ ^ (j - 1) * avgDeg (k + 2) res.2.2 := by
            intro j hj1 hj2 S hSc
            have hd := ha_deg j hj1 (by omega) S hSc
            have hpow : τ ^ j = τ ^ (j - 1) * τ := by
              cases j with
              | zero => omega
              | succ j' => simp [pow_succ]
            calc deg (k + 2) res.2.2 S
                ≤ b j + C * τ ^ j * avgDeg r w0 := hd
              _ = 2 * ((2 ^ (r + 2) * r : ℝ) + 1) * C * τ ^ (j - 1) *
                    ((1 / 2 : ℝ) * τ * avgDeg r w0) := by
                  dsimp only [b]; rw [hpow]; ring
              _ ≤ 2 * ((2 ^ (r + 2) * r : ℝ) + 1) * C * τ ^ (j - 1) *
                    avgDeg (k + 2) res.2.2 := by
                  have hfac : 0 ≤ 2 * ((2 ^ (r + 2) * r : ℝ) + 1) * C * τ ^ (j - 1) := by positivity
                  exact mul_le_mul_of_nonneg_left havg_a_lb hfac
              _ = C' * τ ^ (j - 1) * avgDeg (k + 2) res.2.2 := by
                  dsimp only [C', containerCNext]
          have hPB : P_B res.2.2 := ⟨ha_nn, hW_a_pos, hdeg_a⟩
          obtain ⟨A, hA_mem, hIA⟩ := (Classical.choose_spec
            (ih (by omega) res.2.2 hPB.1 hPB.2.1 C' τ hC' hτ hPB.2.2 hτN_ih hτ_ih)).1 I ha_ind
          refine ⟨A, mem_biUnion.mpr ⟨res.2.1, hT_mem, ?_⟩, hIA⟩
          dsimp only [famT]
          rw [hreplay, dite_eq_left hPB]
          exact hA_mem
        · -- Exit A: totalW r (activeW ... res.1 res.2.2) < (1/4) * totalW r w0
          have hExitA : totalW r (activeW r w0 b res.1 res.2.2) < (1 / 4 : ℝ) * totalW r w0 :=
            hstop.resolve_right hB_tot
          have hpruned := pruned_weight_bound (by omega : 3 ≤ r) w0 hW C τ hC hτ hD
            res.2.2 ha_nn (by linarith)
          have hsub_le := totalW_restrictW_sub_activeW_le (r := r) hw0 b res.1 res.2.2
          have hrestrict_lt : totalW r (restrictW w0 res.1) < (1 / 2 : ℝ) * totalW r w0 := by
            linarith
          have hD1 : ∀ S : Finset V, S.card = 1 → deg r w0 S ≤ C * avgDeg r w0 := by
            intro S hS; simpa using hD 1 le_rfl (by omega) S hS
          have hA_card := totalW_restrictW_card_bound (by omega) w0 hw0 hW C (by linarith) hD1
            res.1 hrestrict_lt
          have h2τ_le : 2 * τ ≤ 1 / (4 * (r : ℝ) * C) := by
            have hrC : (0 : ℝ) < (r : ℝ) * C := by positivity
            have hrw : 2 * (1 / (8 * (r : ℝ) * C)) = 1 / (4 * (r : ℝ) * C) := by
              field_simp [hrC.ne']; ring
            linarith
          have hunion_card : ((res.1 ∪ res.2.1).card : ℝ) ≤
              (1 - containerAlpha r C) * (N : ℝ) := by
            have hu : ((res.1 ∪ res.2.1).card : ℝ) ≤ (res.1.card : ℝ) + (res.2.1.card : ℝ) := by
              exact_mod_cast Finset.card_union_le res.1 res.2.1
            have hT_le : (res.2.1.card : ℝ) ≤ (1 / (4 * (r : ℝ) * C)) * (N : ℝ) :=
              hT_le_2τN.trans (mul_le_mul_of_nonneg_right h2τ_le (Nat.cast_nonneg N))
            have hα_le : containerAlpha r C ≤ 1 / (4 * (r : ℝ) * C) := min_le_left _ _
            have h1 : (1 - 1 / (2 * (r : ℝ) * C)) * (N : ℝ) +
                (1 / (4 * (r : ℝ) * C)) * (N : ℝ) =
                (1 - 1 / (4 * (r : ℝ) * C)) * (N : ℝ) := by ring
            have h2 : (1 - 1 / (4 * (r : ℝ) * C)) * (N : ℝ) ≤
                (1 - containerAlpha r C) * (N : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
            linarith
          by_cases hPB : P_B res.2.2
          · -- Even if P_B happens to hold (e.g. target > totalW > 0), IH still covers I!
            obtain ⟨A, hA_mem, hIA⟩ := (Classical.choose_spec
              (ih (by omega) res.2.2 hPB.1 hPB.2.1 C' τ hC' hτ hPB.2.2 hτN_ih hτ_ih)).1 I ha_ind
            refine ⟨A, mem_biUnion.mpr ⟨res.2.1, hT_mem, ?_⟩, hIA⟩
            dsimp only [famT]
            rw [hreplay, dite_eq_left hPB]
            exact hA_mem
          · refine ⟨res.1 ∪ res.2.1, mem_biUnion.mpr ⟨res.2.1, hT_mem, ?_⟩, hIsub⟩
            dsimp only [famT]
            rw [hreplay, dite_eq_right hPB, ite_eq_left hunion_card]
            exact mem_singleton_self _
      · intro A hA
        obtain ⟨T, _, hAT⟩ := mem_biUnion.mp hA
        exact hfamT_sz T A hAT
      · have hsum_k : k1 + k2 ≤ ⌊containerBeta r C * τ * (N : ℝ)⌋₊ := by
          apply Nat.le_floor
          have h1 : (k1 : ℝ) ≤ 2 * τ * (N : ℝ) := Nat.floor_le (by positivity)
          have h2 : (k2 : ℝ) ≤ containerBeta (k + 2) C' * τ * (N : ℝ) :=
            Nat.floor_le (by have := containerBeta_nonneg (k + 2) C' hC'; positivity)
          have hβ : containerBeta r C = 2 + containerBeta (k + 2) C' := rfl
          rw [Nat.cast_add, hβ]
          linarith
        calc 𝒞.card
            ≤ ∑ T ∈ ℱ, (famT T).card := card_biUnion_le
          _ ≤ ∑ _T ∈ ℱ, (N + 1) ^ k2 := Finset.sum_le_sum fun T _ => hfamT_card T
          _ = ℱ.card * (N + 1) ^ k2 := by simp
          _ ≤ (N + 1) ^ k1 * (N + 1) ^ k2 :=
              Nat.mul_le_mul_right _ (card_powerset_le V k1)
          _ = (N + 1) ^ (k1 + k2) := (pow_add _ _ _).symm
          _ ≤ (N + 1) ^ ⌊containerBeta r C * τ * (N : ℝ)⌋₊ :=
              Nat.pow_le_pow_right (Nat.succ_pos N) hsum_k

end WeightedContainers

/-! ### Part 3: Weighted Collinearity Hypergraph & Iterated Containers on `PG(2, q)` -/

section CollinearityContainers

private def isHeavy {q : ℕ} [Fact q.Prime] (C : Finset (PG q)) (l : PG q) : Prop :=
  C.card ≤ 3 * q * (C ∩ linePts l).card

private instance isHeavy_decidable {q : ℕ} [Fact q.Prime] (C : Finset (PG q)) (l : PG q) :
    Decidable (isHeavy C l) :=
  inferInstanceAs (Decidable (C.card ≤ 3 * q * (C ∩ linePts l).card))

private noncomputable def collinW {q : ℕ} [Fact q.Prime] (C : Finset (PG q)) (K : ℕ)
    (e : Finset {x : PG q // x ∈ C}) : ℝ :=
  ∑ l : PG q,
    if e.card = K + 1 ∧ isHeavy C l ∧ (∀ x ∈ e, x.val ∈ linePts l) then
      1 / (((C ∩ linePts l).card - 1).choose K : ℝ)
    else 0

private lemma collinW_nonneg {q : ℕ} [Fact q.Prime] (C : Finset (PG q)) (K : ℕ)
    (e : Finset {x : PG q // x ∈ C}) : 0 ≤ collinW C K e := by
  unfold collinW
  refine Finset.sum_nonneg fun l _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

private lemma card_filter_coe_linePts {q : ℕ} [Fact q.Prime] (C : Finset (PG q)) (l : PG q) :
    (Finset.univ.filter (fun x : {x : PG q // x ∈ C} => x.val ∈ linePts l)).card =
      (C ∩ linePts l).card := by
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    exact mem_inter.mpr ⟨x.property, (mem_filter.mp hx).2⟩
  · intro x1 _ x2 _ h
    exact Subtype.ext h
  · intro p hp
    obtain ⟨hpC, hpl⟩ := mem_inter.mp hp
    exact ⟨⟨p, hpC⟩, mem_filter.mpr ⟨mem_univ _, hpl⟩, rfl⟩

private lemma card_edges_superset_subset {V : Type*} [Fintype V] [DecidableEq V]
    (S L : Finset V) (hSL : S ⊆ L) (r : ℕ) (hSr : S.card ≤ r) :
    ((edges V r).filter (fun e => S ⊆ e ∧ e ⊆ L)).card =
      (L.card - S.card).choose (r - S.card) := by
  have hcard_eq : ((edges V r).filter (fun e => S ⊆ e ∧ e ⊆ L)).card =
      (Finset.powersetCard (r - S.card) (L \ S)).card := by
    symm
    refine Finset.card_bij (fun T _ => S ∪ T) ?_ ?_ ?_
    · intro T hT
      obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.mp hT
      have hdisj : Disjoint S T := Finset.disjoint_sdiff.mono_right hTsub
      refine mem_filter.mpr ⟨?_, subset_union_left, union_subset hSL (hTsub.trans sdiff_subset)⟩
      rw [mem_edges_iff, Finset.card_union_of_disjoint hdisj, hTcard]
      omega
    · intro T1 hT1 T2 hT2 heq
      have hd1 : Disjoint S T1 := Finset.disjoint_sdiff.mono_right (mem_powersetCard.mp hT1).1
      have hd2 : Disjoint S T2 := Finset.disjoint_sdiff.mono_right (mem_powersetCard.mp hT2).1
      have h1 := congrArg (fun u => u \ S) heq
      simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using h1
    · intro e he
      obtain ⟨her, hSe, heL⟩ := mem_filter.mp he
      rw [mem_edges_iff] at her
      refine ⟨e \ S, mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff heL Subset.rfl, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSe, her]
      · exact Finset.union_sdiff_of_subset hSe
  rw [hcard_eq, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hSL]

private lemma deg_collinW_eq {q : ℕ} [Fact q.Prime] (C : Finset (PG q)) (K : ℕ)
    (S : Finset {x : PG q // x ∈ C}) (hS : S.card ≤ K + 1) :
    deg (K + 1) (collinW C K) S =
      ∑ l : PG q,
        if isHeavy C l ∧ (∀ x ∈ S, x.val ∈ linePts l) then
          (((C ∩ linePts l).card - S.card).choose (K + 1 - S.card) : ℝ) /
            (((C ∩ linePts l).card - 1).choose K : ℝ)
        else 0 := by
  unfold deg collinW
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  set L : Finset {x : PG q // x ∈ C} := Finset.univ.filter (fun x => x.val ∈ linePts l)
  by_cases hcond : isHeavy C l ∧ (∀ x ∈ S, x.val ∈ linePts l)
  · rw [ite_eq_left hcond]
    have hSL : S ⊆ L := fun x hx => mem_filter.mpr ⟨mem_univ x, hcond.2 x hx⟩
    have h1 : ∑ e ∈ (edges {x : PG q // x ∈ C} (K + 1)).filter (fun e => S ⊆ e),
        (if e.card = K + 1 ∧ isHeavy C l ∧ (∀ x ∈ e, x.val ∈ linePts l) then
          1 / (((C ∩ linePts l).card - 1).choose K : ℝ) else 0) =
        ∑ _e ∈ (edges {x : PG q // x ∈ C} (K + 1)).filter (fun e => S ⊆ e ∧ e ⊆ L),
          (1 / (((C ∩ linePts l).card - 1).choose K : ℝ)) := by
      conv_rhs => rw [← Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he => ?_
      have hec : e.card = K + 1 := mem_edges_iff.mp (mem_filter.mp he).1
      have hiff : (∀ x ∈ e, x.val ∈ linePts l) ↔ e ⊆ L := by
        constructor
        · intro h x hx; exact mem_filter.mpr ⟨mem_univ x, h x hx⟩
        · intro h x hx; exact (mem_filter.mp (h hx)).2
      by_cases heL : e ⊆ L
      · rw [ite_eq_left ⟨hec, hcond.1, hiff.mpr heL⟩, ite_eq_left heL]
      · rw [ite_eq_right (fun h => heL (hiff.mp h.2.2)), ite_eq_right heL]
    rw [h1, Finset.sum_const, nsmul_eq_mul,
      card_edges_superset_subset S L hSL (K + 1) hS, card_filter_coe_linePts]
    ring
  · rw [ite_eq_right hcond]
    apply Finset.sum_eq_zero
    intro e he
    have hSe : S ⊆ e := (mem_filter.mp he).2
    have hneg : ¬ (e.card = K + 1 ∧ isHeavy C l ∧ (∀ x ∈ e, x.val ∈ linePts l)) := by
      rintro ⟨_, hl, hall⟩
      exact hcond ⟨hl, fun x hx => hall x (hSe hx)⟩
    rw [ite_eq_right hneg]

private lemma succ_mul_choose_eq (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp [Nat.choose_one_right, mul_comm]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : (n + 1) * (n + 1).choose (k + 1) =
          (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) := by
        rw [Nat.choose_succ_succ n k, mul_add]
      have h4 : (n + 2).choose (k + 2) =
          (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      calc (n + 1 + 1) * (n + 1).choose (k + 1)
          = (n + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) := by ring
        _ = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) +
              (n + 1).choose (k + 1) := by rw [h3]
        _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 2) * (k + 2) +
              (n + 1).choose (k + 1) := by rw [h1, h2]
        _ = ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) * (k + 1 + 1) := by ring
        _ = (n + 1 + 1).choose (k + 1 + 1) * (k + 1 + 1) := by rw [h4]

private lemma choose_ratio_le {K c : ℕ} (hK : 1 ≤ K) (hc : 2 * K < c) :
    ∀ j, 1 ≤ j → j ≤ K + 1 →
      (((c - j).choose (K + 1 - j) : ℕ) : ℝ) / (((c - 1).choose K : ℕ) : ℝ) ≤
        ((2 * (K : ℝ)) / (c : ℝ)) ^ (j - 1) := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    cases j with
    | zero =>
      intro _ _
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
      have hpos : (0 : ℝ) < (((c - 1).choose K : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : K ≤ c - 1)
      rw [div_self hpos.ne']
    | succ j' =>
      intro _ hj2
      have hih := ih (by omega) (by omega)
      have hident : (c - (j' + 1)) * (c - (j' + 2)).choose (K + 1 - (j' + 2)) =
          (c - (j' + 1)).choose (K + 1 - (j' + 1)) * (K + 1 - (j' + 1)) := by
        have h1 : c - (j' + 1) = (c - (j' + 2)) + 1 := by omega
        have h2 : K + 1 - (j' + 1) = (K + 1 - (j' + 2)) + 1 := by omega
        rw [h1, h2]
        exact succ_mul_choose_eq (c - (j' + 2)) (K + 1 - (j' + 2))
      have hidentR : ((c - (j' + 1) : ℕ) : ℝ) * (((c - (j' + 2)).choose (K + 1 - (j' + 2)) : ℕ) : ℝ) =
          (((c - (j' + 1)).choose (K + 1 - (j' + 1)) : ℕ) : ℝ) * ((K + 1 - (j' + 1) : ℕ) : ℝ) := by
        exact_mod_cast hident
      have hcsub_pos : (0 : ℝ) < ((c - (j' + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < c - (j' + 1) by omega)
      have hstep : ((K + 1 - (j' + 1) : ℕ) : ℝ) / ((c - (j' + 1) : ℕ) : ℝ) ≤
          (2 * (K : ℝ)) / (c : ℝ) := by
        have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
        rw [div_le_div_iff₀ hcsub_pos hcpos]
        have hnum : K + 1 - (j' + 1) ≤ K := by omega
        have hden : c ≤ 2 * (c - (j' + 1)) := by omega
        have hmul : (K + 1 - (j' + 1)) * c ≤ K * (2 * (c - (j' + 1))) :=
          Nat.mul_le_mul hnum hden
        have hmulR : ((K + 1 - (j' + 1) : ℕ) : ℝ) * (c : ℝ) ≤
            (K : ℝ) * (2 * ((c - (j' + 1) : ℕ) : ℝ)) := by
          exact_mod_cast hmul
        linarith
      have hch_pos : (0 : ℝ) < (((c - 1).choose K : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : K ≤ c - 1)
      have hval : (((c - (j' + 2)).choose (K + 1 - (j' + 2)) : ℕ) : ℝ) /
            (((c - 1).choose K : ℕ) : ℝ) =
          ((((c - (j' + 1)).choose (K + 1 - (j' + 1)) : ℕ) : ℝ) /
            (((c - 1).choose K : ℕ) : ℝ)) *
          (((K + 1 - (j' + 1) : ℕ) : ℝ) / ((c - (j' + 1) : ℕ) : ℝ)) := by
        have h1 : (((c - (j' + 2)).choose (K + 1 - (j' + 2)) : ℕ) : ℝ) =
            (((c - (j' + 1)).choose (K + 1 - (j' + 1)) : ℕ) : ℝ) *
            ((K + 1 - (j' + 1) : ℕ) : ℝ) / ((c - (j' + 1) : ℕ) : ℝ) := by
          rw [eq_div_iff hcsub_pos.ne']
          linarith
        rw [h1]
        ring
      rw [hval]
      have hpow : ((2 * (K : ℝ)) / (c : ℝ)) ^ (j' + 2 - 1) =
          ((2 * (K : ℝ)) / (c : ℝ)) ^ (j' + 1 - 1) * ((2 * (K : ℝ)) / (c : ℝ)) := by
        have : j' + 2 - 1 = (j' + 1 - 1) + 1 := by omega
        rw [this, pow_succ]
      rw [hpow]
      exact mul_le_mul hih hstep (by positivity) (by positivity)

private theorem collinW_properties {q : ℕ} [Fact q.Prime] {K : ℕ} (hK : 2 ≤ K)
    (C : Finset (PG q)) (hC : 6 * K * q < C.card) :
    let τ : ℝ := (6 * (K : ℝ) * (q : ℝ) / (C.card : ℝ)) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ))
    0 < τ ∧
    (∀ e, 0 ≤ collinW C K e) ∧
    0 < totalW (K + 1) (collinW C K) ∧
    (∀ j, 1 ≤ j → j ≤ K + 1 → ∀ S : Finset {x : PG q // x ∈ C}, S.card = j →
      deg (K + 1) (collinW C K) S ≤ 2 * τ ^ (j - 1) * avgDeg (K + 1) (collinW C K)) ∧
    (∀ B : Finset (PG q), B ⊆ C → (∀ l : PG q, (B ∩ linePts l).card ≤ K) →
      IsIndep (K + 1) (collinW C K)
        (Finset.univ.filter (fun x : {x : PG q // x ∈ C} => x.val ∈ B))) := by
  intro τ
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (show 0 < C.card by omega)
  have hqrpow_pos : (0 : ℝ) < (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := Real.rpow_pos_of_pos hq_pos _
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  -- Heavy lines have > 2K points in C
  have hheavy_gt : ∀ l : PG q, isHeavy C l → 2 * K < (C ∩ linePts l).card := by
    intro l hl
    unfold isHeavy at hl
    have hmul : 3 * q * (2 * K) < 3 * q * (C ∩ linePts l).card := by
      have : 3 * q * (2 * K) = 6 * K * q := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Single-vertex degree formula
  have hdeg1 : ∀ x : {x : PG q // x ∈ C},
      deg (K + 1) (collinW C K) {x} =
        ∑ l : PG q, if isHeavy C l ∧ x.val ∈ linePts l then (1 : ℝ) else 0 := by
    intro x
    rw [deg_collinW_eq C K {x} (by simp)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [mem_singleton, forall_eq, card_singleton, Nat.add_sub_cancel]
    split_ifs with hcond
    · have hcgt := hheavy_gt l hcond.1
      have hch_pos : (0 : ℝ) < (((C ∩ linePts l).card - 1).choose K : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : K ≤ (C ∩ linePts l).card - 1)
      rw [div_self hch_pos.ne']
    · rfl
  -- Single-vertex degree ≤ q + 1
  have hdeg1_ub : ∀ x : {x : PG q // x ∈ C}, deg (K + 1) (collinW C K) {x} ≤ (q : ℝ) + 1 := by
    intro x
    rw [hdeg1 x]
    calc ∑ l : PG q, (if isHeavy C l ∧ x.val ∈ linePts l then (1 : ℝ) else 0)
        ≤ ∑ l : PG q, (if x.val ∈ linePts l then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun l _ => ?_
          by_cases h1 : isHeavy C l <;> by_cases h2 : x.val ∈ linePts l <;> simp [h1, h2]
      _ = ((Finset.univ.filter (fun l : PG q => x.val ∈ linePts l)).card : ℝ) := by
          rw [Finset.sum_boole]
      _ = (q : ℝ) + 1 := by
          rw [card_lines_through x.val]; push_cast; ring
  -- Average degree ≥ (1/2) * (q + 1)
  have havg_lb : (1 / 2 : ℝ) * ((q : ℝ) + 1) ≤ avgDeg (K + 1) (collinW C K) := by
    have hsum_deg1 : ∑ x : {x : PG q // x ∈ C}, deg (K + 1) (collinW C K) {x} =
        ∑ l : PG q, if isHeavy C l then ((C ∩ linePts l).card : ℝ) else 0 := by
      simp_rw [hdeg1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : isHeavy C l
      · simp only [hl, true_and, ↓reduceIte, Finset.sum_boole]
        exact_mod_cast card_filter_coe_linePts C l
      · simp [hl]
    have hsum_all : ∑ l : PG q, ((C ∩ linePts l).card : ℝ) = (C.card : ℝ) * ((q : ℝ) + 1) := by
      have hnat := sum_linePts_inter_card C
      exact_mod_cast hnat
    have hsum_light : ∑ l : PG q, (if isHeavy C l then (0 : ℝ) else ((C ∩ linePts l).card : ℝ)) ≤
        (1 / 2 : ℝ) * (C.card : ℝ) * ((q : ℝ) + 1) := by
      have hterm : ∀ l : PG q,
          (if isHeavy C l then (0 : ℝ) else ((C ∩ linePts l).card : ℝ)) ≤
            (C.card : ℝ) / (3 * (q : ℝ)) := by
        intro l
        split_ifs with hl
        · positivity
        · unfold isHeavy at hl
          have hlt : 3 * q * (C ∩ linePts l).card < C.card := Nat.lt_of_not_ge hl
          have hltR : 3 * (q : ℝ) * ((C ∩ linePts l).card : ℝ) ≤ (C.card : ℝ) := by
            exact_mod_cast hlt.le
          rw [le_div_iff₀ (by positivity)]
          linarith
      calc ∑ l : PG q, (if isHeavy C l then (0 : ℝ) else ((C ∩ linePts l).card : ℝ))
          ≤ ∑ _l : PG q, ((C.card : ℝ) / (3 * (q : ℝ))) := Finset.sum_le_sum fun l _ => hterm l
        _ = ((Fintype.card (PG q) : ℕ) : ℝ) * ((C.card : ℝ) / (3 * (q : ℝ))) := by simp
        _ = ((q ^ 2 + q + 1 : ℕ) : ℝ) * ((C.card : ℝ) / (3 * (q : ℝ))) := by rw [card_PG]
        _ ≤ (1 / 2 : ℝ) * (C.card : ℝ) * ((q : ℝ) + 1) := by
            have hpoly : 2 * (q ^ 2 + q + 1) ≤ 3 * q * (q + 1) := by nlinarith
            have hpolyR : 2 * ((q ^ 2 + q + 1 : ℕ) : ℝ) ≤ 3 * (q : ℝ) * ((q : ℝ) + 1) := by
              exact_mod_cast hpoly
            have hq3 : (0 : ℝ) < 3 * (q : ℝ) := by positivity
            have h1 : ((q ^ 2 + q + 1 : ℕ) : ℝ) / (3 * (q : ℝ)) ≤ (1 / 2 : ℝ) * ((q : ℝ) + 1) := by
              rw [div_le_iff₀ hq3]; linarith
            have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg C.card)
            have h2' : ((q ^ 2 + q + 1 : ℕ) : ℝ) * ((C.card : ℝ) / (3 * (q : ℝ))) =
                ((q ^ 2 + q + 1 : ℕ) : ℝ) / (3 * (q : ℝ)) * (C.card : ℝ) := by ring
            linarith
    have hsplit : ∑ l : PG q, (if isHeavy C l then ((C ∩ linePts l).card : ℝ) else 0) +
        ∑ l : PG q, (if isHeavy C l then (0 : ℝ) else ((C ∩ linePts l).card : ℝ)) =
        ∑ l : PG q, ((C ∩ linePts l).card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
    have hsum_lb : (1 / 2 : ℝ) * (C.card : ℝ) * ((q : ℝ) + 1) ≤
        ∑ x : {x : PG q // x ∈ C}, deg (K + 1) (collinW C K) {x} := by
      rw [hsum_deg1]; linarith
    have hcardV : Fintype.card {x : PG q // x ∈ C} = C.card := Fintype.card_coe C
    unfold avgDeg
    rw [hcardV, le_div_iff₀ hC_pos, ← sum_deg_singleton]
    linarith
  have hW_pos : 0 < totalW (K + 1) (collinW C K) := by
    have hcardV : Fintype.card {x : PG q // x ∈ C} = C.card := Fintype.card_coe C
    have havg_pos : 0 < avgDeg (K + 1) (collinW C K) := by linarith
    unfold avgDeg at havg_pos
    rw [hcardV, div_pos_iff_of_pos_right hC_pos] at havg_pos
    have hK1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  refine ⟨hτ_pos, collinW_nonneg C K, hW_pos, ?_, ?_⟩
  · intro j hj1 hj2 S hSc
    by_cases hj_eq1 : j = 1
    · subst hj_eq1
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hSc
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact (hdeg1_ub x).trans (by linarith)
    · have hj2_ge : 2 ≤ j := by omega
      rw [deg_collinW_eq C K S (by omega)]
      have hS_ge2 : 1 < S.card := by omega
      obtain ⟨x, hxS, y, hyS, hxy⟩ := Finset.one_lt_card.mp hS_ge2
      have hxy_val : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
      obtain ⟨l0, ⟨hxl0, hyl0⟩, hl0_uniq⟩ := existsUnique_line hxy_val
      have hsum_single : ∑ l : PG q,
          (if isHeavy C l ∧ (∀ z ∈ S, z.val ∈ linePts l) then
            (((C ∩ linePts l).card - S.card).choose (K + 1 - S.card) : ℝ) /
              (((C ∩ linePts l).card - 1).choose K : ℝ)
          else 0) =
          if isHeavy C l0 ∧ (∀ z ∈ S, z.val ∈ linePts l0) then
            (((C ∩ linePts l0).card - S.card).choose (K + 1 - S.card) : ℝ) /
              (((C ∩ linePts l0).card - 1).choose K : ℝ)
          else 0 := by
        rw [Finset.sum_eq_single l0]
        · intro l _ hne
          rw [ite_eq_right]
          rintro ⟨_, hall⟩
          exact hne (hl0_uniq l ⟨(mem_linePts.mp (hall x hxS)), (mem_linePts.mp (hall y hyS))⟩)
        · intro h; exact absurd (mem_univ l0) h
      rw [hsum_single]
      split_ifs with hcond
      · rw [hSc]
        have hcgt := hheavy_gt l0 hcond.1
        have hratio := choose_ratio_le (by omega : 1 ≤ K) hcgt j hj1 hj2
        have hbase_le : (2 * (K : ℝ)) / ((C ∩ linePts l0).card : ℝ) ≤
            (6 * (K : ℝ) * (q : ℝ)) / (C.card : ℝ) := by
          have hc0_pos : (0 : ℝ) < ((C ∩ linePts l0).card : ℝ) := by
            exact_mod_cast (show 0 < (C ∩ linePts l0).card by omega)
          rw [div_le_div_iff₀ hc0_pos hC_pos]
          have hhR : (C.card : ℝ) ≤ 3 * (q : ℝ) * ((C ∩ linePts l0).card : ℝ) := by
            exact_mod_cast hcond.1
          nlinarith
        have hpow_le : ((2 * (K : ℝ)) / ((C ∩ linePts l0).card : ℝ)) ^ (j - 1) ≤
            ((6 * (K : ℝ) * (q : ℝ)) / (C.card : ℝ)) ^ (j - 1) :=
          pow_le_pow_left₀ (by positivity) hbase_le (j - 1)
        have hqpow_le : ((q : ℝ) ^ ((1 : ℝ) / (K : ℝ))) ^ (j - 1) ≤ (q : ℝ) + 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
          have hexp : (1 : ℝ) / (K : ℝ) * ((j - 1 : ℕ) : ℝ) ≤ 1 := by
            rw [one_div_mul_eq_div, div_le_one hK_pos]
            exact_mod_cast (show j - 1 ≤ K by omega)
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
          calc (q : ℝ) ^ ((1 : ℝ) / (K : ℝ) * ((j - 1 : ℕ) : ℝ))
              ≤ (q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 hexp
            _ = (q : ℝ) := Real.rpow_one _
            _ ≤ (q : ℝ) + 1 := by linarith
        have hτpow : ((6 * (K : ℝ) * (q : ℝ)) / (C.card : ℝ)) ^ (j - 1) =
            τ ^ (j - 1) * ((q : ℝ) ^ ((1 : ℝ) / (K : ℝ))) ^ (j - 1) := by
          dsimp only [τ]
          rw [← mul_pow, div_mul_cancel₀ _ hqrpow_pos.ne']
        calc (((C ∩ linePts l0).card - j).choose (K + 1 - j) : ℝ) /
              (((C ∩ linePts l0).card - 1).choose K : ℝ)
            ≤ ((2 * (K : ℝ)) / ((C ∩ linePts l0).card : ℝ)) ^ (j - 1) := hratio
          _ ≤ ((6 * (K : ℝ) * (q : ℝ)) / (C.card : ℝ)) ^ (j - 1) := hpow_le
          _ = τ ^ (j - 1) * ((q : ℝ) ^ ((1 : ℝ) / (K : ℝ))) ^ (j - 1) := hτpow
          _ ≤ τ ^ (j - 1) * ((q : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hqpow_le (by positivity)
          _ ≤ τ ^ (j - 1) * (2 * avgDeg (K + 1) (collinW C K)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 * τ ^ (j - 1) * avgDeg (K + 1) (collinW C K) := by ring
      · have havg_nn : 0 ≤ avgDeg (K + 1) (collinW C K) := by linarith
        positivity
  · intro B _ hB e he hpos heI
    rw [mem_edges_iff] at he
    unfold collinW at hpos
    have hex : ∃ l ∈ (Finset.univ : Finset (PG q)),
        0 < (if e.card = K + 1 ∧ isHeavy C l ∧ (∀ x ∈ e, x.val ∈ linePts l) then
          1 / (((C ∩ linePts l).card - 1).choose K : ℝ) else 0) := by
      by_contra hall
      push Not at hall
      have hle : ∑ l : PG q, (if e.card = K + 1 ∧ isHeavy C l ∧ (∀ x ∈ e, x.val ∈ linePts l) then
          1 / (((C ∩ linePts l).card - 1).choose K : ℝ) else 0) ≤ 0 :=
        Finset.sum_nonpos hall
      linarith
    obtain ⟨l, _, hlpos⟩ := hex
    split_ifs at hlpos with hcond
    · have hmap_sub : e.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ B ∩ linePts l := by
        intro p hp
        obtain ⟨x, hxe, rfl⟩ := Finset.mem_map.mp hp
        exact mem_inter.mpr ⟨(mem_filter.mp (heI hxe)).2, hcond.2.2 x hxe⟩
      have hcard_le : K + 1 ≤ (B ∩ linePts l).card := by
        calc K + 1 = e.card := he.symm
          _ = (e.map ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
          _ ≤ (B ∩ linePts l).card := card_le_card hmap_sub
      have := hB l
      omega
    · exact lt_irrefl 0 hlpos

private theorem iterated_containers_aux {q : ℕ} [Fact q.Prime] {K : ℕ} (hK : 2 ≤ K)
    (hmin : containerMinTauN (K + 1) 2 ≤
      6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
    (hmax : 1 / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ containerMaxTau (K + 1) 2) :
    let α := containerAlpha (K + 1) 2
    let β := containerBeta (K + 1) 2
    let E := ⌊β * (6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)))⌋₊
    ∀ L : ℕ, ∃ 𝒞 : Finset (Finset (PG q)),
      (∀ B : Finset (PG q), (∀ l : PG q, (B ∩ linePts l).card ≤ K) → ∃ C ∈ 𝒞, B ⊆ C) ∧
      (∀ C ∈ 𝒞, C.card ≤ 6 * K * q ∨
        (C.card : ℝ) ≤ (1 - α) ^ L * ((Fintype.card (PG q) : ℕ) : ℝ)) ∧
      𝒞.card ≤ (Fintype.card (PG q) + 1) ^ (L * E) := by
  intro α β E L
  have hα_pos : 0 < α := containerAlpha_pos (K + 1) (by omega) 2 (by norm_num)
  have hα_lt1 : α < 1 := containerAlpha_lt_one (K + 1) (by omega) 2 (by norm_num)
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  induction L with
  | zero =>
    refine ⟨{Finset.univ}, ?_, ?_, ?_⟩
    · intro B _; exact ⟨Finset.univ, mem_singleton_self _, subset_univ B⟩
    · intro C hC
      rw [mem_singleton] at hC; subst hC
      right; simp
    · simp
  | succ L ih =>
    obtain ⟨𝒞L, hcovL, hszL, hcardL⟩ := ih
    set NPG := Fintype.card (PG q)
    let stepFam : Finset (PG q) → Finset (Finset (PG q)) := fun C =>
      if hbig : 6 * K * q < C.card then
        let props := collinW_properties hK C hbig
        let τ : ℝ := (6 * (K : ℝ) * (q : ℝ) / (C.card : ℝ)) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ))
        have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (show 0 < C.card by omega)
        have hτN : containerMinTauN (K + 1) 2 ≤ τ * (Fintype.card {x : PG q // x ∈ C} : ℝ) := by
          rw [Fintype.card_coe]
          have hrw : τ * (C.card : ℝ) =
              6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
            dsimp only [τ]
            field_simp [hCpos.ne']
          rw [hrw]; exact hmin
        have hτub : τ ≤ containerMaxTau (K + 1) 2 := by
          have hfrac : 6 * (K : ℝ) * (q : ℝ) / (C.card : ℝ) ≤ 1 := by
            rw [div_le_one hCpos]
            exact_mod_cast hbig.le
          have hqr_pos : (0 : ℝ) < (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
            Real.rpow_pos_of_pos hq_pos _
          have h1 : τ ≤ 1 / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
            div_le_div_of_nonneg_right hfrac hqr_pos.le
          exact h1.trans hmax
        (Classical.choose (container_step (K + 1) (by omega) (collinW C K) props.2.1 props.2.2.1
          2 τ (by norm_num) props.1 props.2.2.2.1 hτN hτub)).image
            (fun A => A.map ⟨Subtype.val, Subtype.val_injective⟩)
      else
        {C}
    refine ⟨𝒞L.biUnion stepFam, ?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨C, hCmem, hBC⟩ := hcovL B hB
      by_cases hbig : 6 * K * q < C.card
      · set props := collinW_properties hK C hbig
        set τ : ℝ := (6 * (K : ℝ) * (q : ℝ) / (C.card : ℝ)) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ))
        have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (show 0 < C.card by omega)
        have hτN : containerMinTauN (K + 1) 2 ≤ τ * (Fintype.card {x : PG q // x ∈ C} : ℝ) := by
          rw [Fintype.card_coe]
          have hrw : τ * (C.card : ℝ) =
              6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
            dsimp only [τ]; field_simp [hCpos.ne']
          rw [hrw]; exact hmin
        have hτub : τ ≤ containerMaxTau (K + 1) 2 := by
          have hfrac : 6 * (K : ℝ) * (q : ℝ) / (C.card : ℝ) ≤ 1 := by
            rw [div_le_one hCpos]; exact_mod_cast hbig.le
          have hqr_pos : (0 : ℝ) < (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
            Real.rpow_pos_of_pos hq_pos _
          exact (div_le_div_of_nonneg_right hfrac hqr_pos.le).trans hmax
        have hspec := Classical.choose_spec
          (container_step (K + 1) (by omega) (collinW C K) props.2.1 props.2.2.1
            2 τ (by norm_num) props.1 props.2.2.2.1 hτN hτub)
        set I : Finset {x : PG q // x ∈ C} := Finset.univ.filter (fun x => x.val ∈ B)
        obtain ⟨A, hAmem, hIA⟩ := hspec.1 I (props.2.2.2.2 B hBC hB)
        refine ⟨A.map ⟨Subtype.val, Subtype.val_injective⟩,
          mem_biUnion.mpr ⟨C, hCmem, ?_⟩, ?_⟩
        · dsimp only [stepFam]
          rw [dite_eq_left hbig]
          exact mem_image.mpr ⟨A, hAmem, rfl⟩
        · intro p hpB
          have hxI : (⟨p, hBC hpB⟩ : {x : PG q // x ∈ C}) ∈ I :=
            mem_filter.mpr ⟨mem_univ _, hpB⟩
          exact Finset.mem_map.mpr ⟨⟨p, hBC hpB⟩, hIA hxI, rfl⟩
      · refine ⟨C, mem_biUnion.mpr ⟨C, hCmem, ?_⟩, hBC⟩
        dsimp only [stepFam]
        rw [dite_eq_right hbig]
        exact mem_singleton_self C
    · intro C' hC'
      obtain ⟨C, hCmem, hC'step⟩ := mem_biUnion.mp hC'
      dsimp only [stepFam] at hC'step
      split_ifs at hC'step with hbig
      · obtain ⟨A, hAmem, rfl⟩ := mem_image.mp hC'step
        have hspec := Classical.choose_spec
          (container_step (K + 1) (by omega) (collinW C K)
            (collinW_properties hK C hbig).2.1 (collinW_properties hK C hbig).2.2.1
            2 ((6 * (K : ℝ) * (q : ℝ) / (C.card : ℝ)) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
            (by norm_num) (collinW_properties hK C hbig).1
            (collinW_properties hK C hbig).2.2.2.1
            (by
              rw [Fintype.card_coe]
              have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (show 0 < C.card by omega)
              have hrw : (6 * (K : ℝ) * (q : ℝ) / (C.card : ℝ)) /
                  (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) * (C.card : ℝ) =
                  6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
                field_simp [hCpos.ne']
              rw [hrw]; exact hmin)
            (by
              have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (show 0 < C.card by omega)
              have hfrac : 6 * (K : ℝ) * (q : ℝ) / (C.card : ℝ) ≤ 1 := by
                rw [div_le_one hCpos]; exact_mod_cast hbig.le
              have hqr_pos : (0 : ℝ) < (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
                Real.rpow_pos_of_pos hq_pos _
              exact (div_le_div_of_nonneg_right hfrac hqr_pos.le).trans hmax))
        have hAcard := hspec.2.1 A hAmem
        rw [Fintype.card_coe] at hAcard
        have hCsz : (C.card : ℝ) ≤ (1 - α) ^ L * (NPG : ℝ) := (hszL C hCmem).resolve_left (by omega)
        right
        rw [Finset.card_map]
        calc (A.card : ℝ) ≤ (1 - α) * (C.card : ℝ) := hAcard
          _ ≤ (1 - α) * ((1 - α) ^ L * (NPG : ℝ)) :=
              mul_le_mul_of_nonneg_left hCsz (by linarith)
          _ = (1 - α) ^ (L + 1) * (NPG : ℝ) := by rw [pow_succ']; ring
      · rw [mem_singleton] at hC'step; subst hC'step
        left; omega
    · have hstep_card : ∀ C ∈ 𝒞L, (stepFam C).card ≤ (NPG + 1) ^ E := by
        intro C _
        dsimp only [stepFam]
        split_ifs with hbig
        · have hspec := Classical.choose_spec
            (container_step (K + 1) (by omega) (collinW C K)
              (collinW_properties hK C hbig).2.1 (collinW_properties hK C hbig).2.2.1
              2 ((6 * (K : ℝ) * (q : ℝ) / (C.card : ℝ)) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
              (by norm_num) (collinW_properties hK C hbig).1
              (collinW_properties hK C hbig).2.2.2.1
              (by
                rw [Fintype.card_coe]
                have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (show 0 < C.card by omega)
                have hrw : (6 * (K : ℝ) * (q : ℝ) / (C.card : ℝ)) /
                    (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) * (C.card : ℝ) =
                    6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
                  field_simp [hCpos.ne']
                rw [hrw]; exact hmin)
              (by
                have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (show 0 < C.card by omega)
                have hfrac : 6 * (K : ℝ) * (q : ℝ) / (C.card : ℝ) ≤ 1 := by
                  rw [div_le_one hCpos]; exact_mod_cast hbig.le
                have hqr_pos : (0 : ℝ) < (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
                  Real.rpow_pos_of_pos hq_pos _
                exact (div_le_div_of_nonneg_right hfrac hqr_pos.le).trans hmax))
          have hcardA := hspec.2.2
          conv_rhs at hcardA => simp only [Fintype.card_coe]
          have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (show 0 < C.card by omega)
          have hEq : β * ((6 * (K : ℝ) * (q : ℝ) / (C.card : ℝ)) /
              (q : ℝ) ^ ((1 : ℝ) / (K : ℝ))) * (C.card : ℝ) =
              β * (6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ))) := by
            field_simp [hCpos.ne']
          conv_rhs at hcardA => rw [hEq]
          exact le_trans card_image_le
            (hcardA.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (Finset.card_le_univ C) 1) E))
        · rw [card_singleton]
          exact Nat.one_le_pow E (NPG + 1) (Nat.succ_pos NPG)
      calc (𝒞L.biUnion stepFam).card
          ≤ ∑ C ∈ 𝒞L, (stepFam C).card := card_biUnion_le
        _ ≤ ∑ _C ∈ 𝒞L, (NPG + 1) ^ E := Finset.sum_le_sum hstep_card
        _ = 𝒞L.card * (NPG + 1) ^ E := by simp
        _ ≤ (NPG + 1) ^ (L * E) * (NPG + 1) ^ E := Nat.mul_le_mul_right _ hcardL
        _ = (NPG + 1) ^ ((L + 1) * E) := by
            rw [← pow_add]; congr 1; ring

private theorem iterated_containers {q : ℕ} [Fact q.Prime] {K : ℕ} (hK : 2 ≤ K)
    (hmin : containerMinTauN (K + 1) 2 ≤
      6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
    (hmax : 1 / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ containerMaxTau (K + 1) 2) :
    let α := containerAlpha (K + 1) 2
    let β := containerBeta (K + 1) 2
    let L := ⌈2 * Real.log ((q : ℝ) + 1) / α⌉₊
    let E := ⌊β * (6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)))⌋₊
    ∃ 𝒞 : Finset (Finset (PG q)),
      (∀ B : Finset (PG q), (∀ l : PG q, (B ∩ linePts l).card ≤ K) → ∃ C ∈ 𝒞, B ⊆ C) ∧
      (∀ C ∈ 𝒞, C.card ≤ 6 * K * q) ∧
      𝒞.card ≤ (q ^ 2 + q + 2) ^ (L * E) := by
  intro α β L E
  obtain ⟨𝒞, hcov, hsz, hcard⟩ := iterated_containers_aux hK hmin hmax L
  have hα_pos : 0 < α := containerAlpha_pos (K + 1) (by omega) 2 (by norm_num)
  have hα_lt1 : α < 1 := containerAlpha_lt_one (K + 1) (by omega) 2 (by norm_num)
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  refine ⟨𝒞, hcov, ?_, ?_⟩
  · intro C hC
    rcases hsz C hC with hle | hdecay
    · exact hle
    · have h1mα : 1 - α ≤ Real.exp (-α) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-α)
      have hpow : (1 - α) ^ L ≤ Real.exp (-((L : ℝ) * α)) := by
        calc (1 - α) ^ L ≤ (Real.exp (-α)) ^ L := pow_le_pow_left₀ (by linarith) h1mα L
          _ = Real.exp ((L : ℝ) * (-α)) := (Real.exp_nat_mul (-α) L).symm
          _ = Real.exp (-((L : ℝ) * α)) := by ring_nf
      have hLge : 2 * Real.log ((q : ℝ) + 1) / α ≤ (L : ℝ) := Nat.le_ceil _
      have hLα : 2 * Real.log ((q : ℝ) + 1) ≤ (L : ℝ) * α := by
        rwa [div_le_iff₀ hα_pos] at hLge
      have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have hexp_le : Real.exp (-((L : ℝ) * α)) ≤ 1 / ((q : ℝ) + 1) ^ 2 := by
        calc Real.exp (-((L : ℝ) * α))
            ≤ Real.exp (-(2 * Real.log ((q : ℝ) + 1))) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (2 * Real.log ((q : ℝ) + 1)))⁻¹ := by
              rw [← Real.exp_neg]
          _ = (Real.exp (Real.log ((q : ℝ) + 1)) ^ 2)⁻¹ := by
              rw [show (2 : ℝ) * Real.log ((q : ℝ) + 1) =
                    ((2 : ℕ) : ℝ) * Real.log ((q : ℝ) + 1) by norm_num, Real.exp_nat_mul]
          _ = 1 / ((q : ℝ) + 1) ^ 2 := by
              rw [Real.exp_log hq1_pos, one_div]
      have hN_le : ((Fintype.card (PG q) : ℕ) : ℝ) ≤ ((q : ℝ) + 1) ^ 2 := by
        rw [card_PG]
        have : q ^ 2 + q + 1 ≤ (q + 1) ^ 2 := by nlinarith
        exact_mod_cast this
      have hC_le1 : (C.card : ℝ) ≤ 1 := by
        calc (C.card : ℝ)
            ≤ (1 - α) ^ L * ((Fintype.card (PG q) : ℕ) : ℝ) := hdecay
          _ ≤ (1 / ((q : ℝ) + 1) ^ 2) * ((q : ℝ) + 1) ^ 2 :=
              mul_le_mul (hpow.trans hexp_le) hN_le (Nat.cast_nonneg _) (by positivity)
          _ = 1 := by field_simp [hq1_pos.ne']
      have hC_nat : C.card ≤ 1 := by exact_mod_cast hC_le1
      have : 1 ≤ 6 * K * q := by nlinarith
      omega
  · have hbase : Fintype.card (PG q) + 1 = q ^ 2 + q + 2 := by rw [card_PG]
    rwa [hbase] at hcard

end CollinearityContainers

/-! ### Part 4: Finite Powerset Counting, Disjoint Light Lines, and Final Disproof -/

section CountingAndDisproof

private lemma sum_powerset_three_pow {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ T ∈ S.powerset, (3 : ℕ) ^ (S.card - T.card) = 4 ^ S.card := by
  induction S using Finset.induction with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ T ∈ S.powerset, (3 : ℕ) ^ ((insert x S).card - T.card) =
          3 * ∑ T ∈ S.powerset, (3 : ℕ) ^ (S.card - T.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hle : T.card ≤ S.card := card_le_card (mem_powerset.mp hT)
        rw [card_insert_of_notMem hx]
        have : S.card + 1 - T.card = (S.card - T.card) + 1 := by omega
        rw [this, pow_succ']
      have h2 : ∑ T ∈ S.powerset.image (insert x), (3 : ℕ) ^ ((insert x S).card - T.card) =
          ∑ T ∈ S.powerset, (3 : ℕ) ^ (S.card - T.card) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun T hT => ?_
          have hxT : x ∉ T := fun h => hx (mem_powerset.mp hT h)
          rw [card_insert_of_notMem hx, card_insert_of_notMem hxT, Nat.add_sub_add_right]
        · intro T1 hT1 T2 hT2 heq
          have hx1 : x ∉ T1 := fun h => hx (mem_powerset.mp hT1 h)
          have hx2 : x ∉ T2 := fun h => hx (mem_powerset.mp hT2 h)
          have h := congrArg (fun u => u.erase x) heq
          simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using h
      rw [h1, h2, ih, card_insert_of_notMem hx, pow_succ']
      ring
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨T', _, rfl⟩ := mem_image.mp hT2
      exact hx (mem_powerset.mp hT1 (mem_insert_self x T'))

private lemma card_powerset_le_quarter {α : Type*} [DecidableEq α] (S : Finset α) :
    ((S.powerset.filter (fun T => T.card ≤ S.card / 4)).card : ℝ) ≤
      (16 / 27 : ℝ) ^ (S.card / 4) * (2 : ℝ) ^ S.card := by
  set m := S.card
  set Bad := S.powerset.filter (fun T => T.card ≤ m / 4)
  have hnat1 : Bad.card * 3 ^ (m - m / 4) ≤ 4 ^ m := by
    calc Bad.card * 3 ^ (m - m / 4)
        = ∑ _T ∈ Bad, (3 : ℕ) ^ (m - m / 4) := by simp
      _ ≤ ∑ T ∈ Bad, (3 : ℕ) ^ (m - T.card) := by
          refine Finset.sum_le_sum fun T hT => ?_
          have hle : T.card ≤ m / 4 := (mem_filter.mp hT).2
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ ∑ T ∈ S.powerset, (3 : ℕ) ^ (m - T.card) :=
          Finset.sum_le_sum_of_subset (filter_subset _ _)
      _ = 4 ^ m := sum_powerset_three_pow S
  have hnat2 : Bad.card * 3 ^ m ≤ 4 ^ m * 3 ^ (m / 4) := by
    have hmul := Nat.mul_le_mul_right (3 ^ (m / 4)) hnat1
    have hexp : 3 ^ (m - m / 4) * 3 ^ (m / 4) = 3 ^ m := by
      rw [← pow_add]; congr 1; omega
    calc Bad.card * 3 ^ m = Bad.card * 3 ^ (m - m / 4) * 3 ^ (m / 4) := by
            rw [mul_assoc, hexp]
      _ ≤ 4 ^ m * 3 ^ (m / 4) := hmul
  have hnat4 : Bad.card ^ 4 * 81 ^ m ≤ 768 ^ m := by
    have hpow4 := Nat.pow_le_pow_left hnat2 4
    rw [mul_pow, mul_pow] at hpow4
    have h81 : (3 ^ m) ^ 4 = 81 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h256 : (4 ^ m) ^ 4 = 256 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h3 : (3 ^ (m / 4)) ^ 4 ≤ 3 ^ m := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc Bad.card ^ 4 * 81 ^ m
        = Bad.card ^ 4 * (3 ^ m) ^ 4 := by rw [h81]
      _ ≤ (4 ^ m) ^ 4 * (3 ^ (m / 4)) ^ 4 := hpow4
      _ ≤ 256 ^ m * 3 ^ m := by rw [h256]; exact Nat.mul_le_mul_left _ h3
      _ = 768 ^ m := by rw [← mul_pow]; norm_num
  have hR4 : ((Bad.card : ℝ) / (2 : ℝ) ^ m) ^ 4 ≤ ((16 / 27 : ℝ) ^ (m / 4)) ^ 4 := by
    have hnat4R : (Bad.card : ℝ) ^ 4 * (81 : ℝ) ^ m ≤ (768 : ℝ) ^ m := by exact_mod_cast hnat4
    have h1 : ((Bad.card : ℝ) / (2 : ℝ) ^ m) ^ 4 ≤ (16 / 27 : ℝ) ^ m := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have h16 : ((2 : ℝ) ^ m) ^ 4 = (16 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h16, ← mul_pow]
      have h81_pos : (0 : ℝ) < (81 : ℝ) ^ m := by positivity
      have hmul : (Bad.card : ℝ) ^ 4 * (81 : ℝ) ^ m ≤ ((16 / 27 : ℝ) * 16) ^ m * (81 : ℝ) ^ m := by
        rw [← mul_pow]
        have hrw : (16 / 27 : ℝ) * 16 * 81 = 768 := by norm_num
        rw [hrw]
        exact hnat4R
      exact le_of_mul_le_mul_right hmul h81_pos
    have h2 : (16 / 27 : ℝ) ^ m ≤ (16 / 27 : ℝ) ^ (4 * (m / 4)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : (16 / 27 : ℝ) ^ (4 * (m / 4)) = ((16 / 27 : ℝ) ^ (m / 4)) ^ 4 := by
      rw [mul_comm, pow_mul]
    linarith
  have hdiv : (Bad.card : ℝ) / (2 : ℝ) ^ m ≤ (16 / 27 : ℝ) ^ (m / 4) :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hR4
  rwa [div_le_iff₀ (by positivity)] at hdiv

private lemma card_powerset_split {α : Type*} [DecidableEq α] (U S : Finset α) (hSU : S ⊆ U)
    (P : Finset α → Prop) [DecidablePred P] :
    (U.powerset.filter (fun R => P (R ∩ S))).card =
      2 ^ (U.card - S.card) * (S.powerset.filter P).card := by
  have hbij : (U.powerset.filter (fun R => P (R ∩ S))).card =
      ((U \ S).powerset ×ˢ (S.powerset.filter P)).card := by
    refine Finset.card_bij (fun R _ => (R \ S, R ∩ S)) ?_ ?_ ?_
    · intro R hR
      obtain ⟨hRU, hP⟩ := mem_filter.mp hR
      exact Finset.mem_product.mpr ⟨mem_powerset.mpr (Finset.sdiff_subset_sdiff (mem_powerset.mp hRU) Subset.rfl),
        mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, hP⟩⟩
    · intro R1 _ R2 _ heq
      have h1 : R1 \ S = R2 \ S := (Prod.mk.inj heq).1
      have h2 : R1 ∩ S = R2 ∩ S := (Prod.mk.inj heq).2
      rw [← Finset.sdiff_union_inter R1 S, ← Finset.sdiff_union_inter R2 S, h1, h2]
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have h1sub : p.1 ⊆ U \ S := mem_powerset.mp hp1
      have h2sub : p.2 ⊆ S := mem_powerset.mp (mem_filter.mp hp2).1
      have hP : P p.2 := (mem_filter.mp hp2).2
      have hdisj : Disjoint p.1 S := Finset.sdiff_disjoint.mono_left h1sub
      have hinter : (p.1 ∪ p.2) ∩ S = p.2 := by
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
          empty_union, Finset.inter_eq_left.mpr h2sub]
      have hsdiff : (p.1 ∪ p.2) \ S = p.1 := by
        rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdisj,
          Finset.sdiff_eq_empty_iff_subset.mpr h2sub, union_empty]
      refine ⟨p.1 ∪ p.2, mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset (h1sub.trans sdiff_subset) (h2sub.trans hSU)), by rwa [hinter]⟩, ?_⟩
      exact Prod.ext hsdiff hinter
  rw [hbij, Finset.card_product, Finset.card_powerset, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hSU]

private lemma card_powerset_inter_le_quarter {α : Type*} [DecidableEq α] (U S : Finset α)
    (hSU : S ⊆ U) :
    ((U.powerset.filter (fun R => (R ∩ S).card ≤ S.card / 4)).card : ℝ) ≤
      (16 / 27 : ℝ) ^ (S.card / 4) * (2 : ℝ) ^ U.card := by
  rw [card_powerset_split U S hSU (fun T => T.card ≤ S.card / 4)]
  push_cast
  calc (2 : ℝ) ^ (U.card - S.card) *
        ((S.powerset.filter (fun T => T.card ≤ S.card / 4)).card : ℝ)
      ≤ (2 : ℝ) ^ (U.card - S.card) * ((16 / 27 : ℝ) ^ (S.card / 4) * (2 : ℝ) ^ S.card) :=
        mul_le_mul_of_nonneg_left (card_powerset_le_quarter S) (by positivity)
    _ = (16 / 27 : ℝ) ^ (S.card / 4) * ((2 : ℝ) ^ (U.card - S.card) * (2 : ℝ) ^ S.card) := by ring
    _ = (16 / 27 : ℝ) ^ (S.card / 4) * (2 : ℝ) ^ U.card := by
        rw [← pow_add, Nat.sub_add_cancel (card_le_card hSU)]

private lemma card_powerset_hit_disjoint {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (I : Finset ι) (S : ι → Finset α) :
    ∀ U : Finset α,
      (∀ i ∈ I, S i ⊆ U) →
      Set.PairwiseDisjoint (I : Set ι) S →
      ((U.powerset.filter (fun R => ∀ i ∈ I, (R ∩ S i).Nonempty)).card : ℝ) =
        (∏ i ∈ I, (1 - (1 / 2 : ℝ) ^ (S i).card)) * (2 : ℝ) ^ U.card := by
  induction I using Finset.induction with
  | empty =>
    intro U _ _
    simp
  | insert i0 I hi0 ih =>
    intro U hSU hpd
    have hi0U : S i0 ⊆ U := hSU i0 (mem_insert_self i0 I)
    have hSU' : ∀ j ∈ I, S j ⊆ U \ S i0 := by
      intro j hj
      have hne : j ≠ i0 := fun h => hi0 (h ▸ hj)
      have hdisj : Disjoint (S j) (S i0) :=
        hpd (mem_insert_of_mem hj) (mem_insert_self i0 I) hne
      exact Finset.subset_sdiff.mpr ⟨hSU j (mem_insert_of_mem hj), hdisj⟩
    have hpd' : Set.PairwiseDisjoint (I : Set ι) S :=
      hpd.subset (by intro j hj; exact mem_insert_of_mem hj)
    -- Bijection R ↦ (R \ S i0, R ∩ S i0)
    have hbij : (U.powerset.filter (fun R => ∀ i ∈ insert i0 I, (R ∩ S i).Nonempty)).card =
        (((U \ S i0).powerset.filter (fun R1 => ∀ j ∈ I, (R1 ∩ S j).Nonempty)) ×ˢ
          ((S i0).powerset.filter Finset.Nonempty)).card := by
      refine Finset.card_bij (fun R _ => (R \ S i0, R ∩ S i0)) ?_ ?_ ?_
      · intro R hR
        obtain ⟨hRU, hhit⟩ := mem_filter.mp hR
        refine Finset.mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
            (Finset.sdiff_subset_sdiff (mem_powerset.mp hRU) Subset.rfl), ?_⟩,
          mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, hhit i0 (mem_insert_self i0 I)⟩⟩
        intro j hj
        have hdisj : Disjoint (S j) (S i0) :=
          hpd (mem_insert_of_mem hj) (mem_insert_self i0 I) (fun h => hi0 (h ▸ hj))
        have heq : (R \ S i0) ∩ S j = R ∩ S j := by
          ext x
          rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨hxR, _⟩, hxSj⟩ => ⟨hxR, hxSj⟩,
            fun ⟨hxR, hxSj⟩ => ⟨⟨hxR, Finset.disjoint_left.mp hdisj hxSj⟩, hxSj⟩⟩
        rw [heq]
        exact hhit j (mem_insert_of_mem hj)
      · intro R1 _ R2 _ heq
        have h1 : R1 \ S i0 = R2 \ S i0 := (Prod.mk.inj heq).1
        have h2 : R1 ∩ S i0 = R2 ∩ S i0 := (Prod.mk.inj heq).2
        rw [← Finset.sdiff_union_inter R1 (S i0), ← Finset.sdiff_union_inter R2 (S i0), h1, h2]
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        obtain ⟨h1sub, h1hit⟩ := mem_filter.mp hp1
        obtain ⟨h2sub, h2ne⟩ := mem_filter.mp hp2
        have h1sub' : p.1 ⊆ U \ S i0 := mem_powerset.mp h1sub
        have h2sub' : p.2 ⊆ S i0 := mem_powerset.mp h2sub
        have hdisj : Disjoint p.1 (S i0) := Finset.sdiff_disjoint.mono_left h1sub'
        have hinter0 : (p.1 ∪ p.2) ∩ S i0 = p.2 := by
          rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
            empty_union, Finset.inter_eq_left.mpr h2sub']
        have hsdiff0 : (p.1 ∪ p.2) \ S i0 = p.1 := by
          rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdisj,
            Finset.sdiff_eq_empty_iff_subset.mpr h2sub', union_empty]
        refine ⟨p.1 ∪ p.2, mem_filter.mpr ⟨mem_powerset.mpr
          (union_subset (h1sub'.trans sdiff_subset) (h2sub'.trans hi0U)), ?_⟩,
          Prod.ext hsdiff0 hinter0⟩
        intro i hi
        rcases mem_insert.mp hi with rfl | hj
        · rwa [hinter0]
        · have hdisj2 : Disjoint (S i0) (S i) :=
            hpd (mem_insert_self i0 I) (mem_insert_of_mem hj) (fun h => hi0 (h ▸ hj))
          have hdisj_p2 : Disjoint p.2 (S i) := hdisj2.mono_left h2sub'
          rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj_p2,
            union_empty]
          exact h1hit i hj
    have hnonempty_card : (((S i0).powerset.filter Finset.Nonempty).card : ℝ) =
        (2 : ℝ) ^ (S i0).card - 1 := by
      have hfilt : (S i0).powerset.filter Finset.Nonempty = (S i0).powerset.erase ∅ := by
        ext T
        simp only [mem_filter, mem_erase, Finset.nonempty_iff_ne_empty]
        tauto
      rw [hfilt, card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
      have h1 : 1 ≤ 2 ^ (S i0).card := Nat.one_le_pow _ _ (by norm_num)
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [hbij, Finset.card_product]
    push_cast
    rw [ih (U \ S i0) hSU' hpd', hnonempty_card, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hi0U, Finset.prod_insert hi0]
    have hle : (S i0).card ≤ U.card := card_le_card hi0U
    have h2pow : (2 : ℝ) ^ (U.card - (S i0).card) * (2 : ℝ) ^ (S i0).card = (2 : ℝ) ^ U.card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hfac : ((2 : ℝ) ^ (S i0).card - 1) * (2 : ℝ) ^ (U.card - (S i0).card) =
        (1 - (1 / 2 : ℝ) ^ (S i0).card) * (2 : ℝ) ^ U.card := by
      have h2ne : (2 : ℝ) ^ (S i0).card ≠ 0 := by positivity
      calc ((2 : ℝ) ^ (S i0).card - 1) * (2 : ℝ) ^ (U.card - (S i0).card)
          = (1 - (1 / 2 : ℝ) ^ (S i0).card) *
              ((2 : ℝ) ^ (U.card - (S i0).card) * (2 : ℝ) ^ (S i0).card) := by
            rw [one_div_pow]; field_simp [h2ne]
        _ = (1 - (1 / 2 : ℝ) ^ (S i0).card) * (2 : ℝ) ^ U.card := by rw [h2pow]
    calc (∏ i ∈ I, (1 - (1 / 2 : ℝ) ^ (S i).card)) * (2 : ℝ) ^ (U.card - (S i0).card) *
          ((2 : ℝ) ^ (S i0).card - 1)
        = (∏ i ∈ I, (1 - (1 / 2 : ℝ) ^ (S i).card)) *
            (((2 : ℝ) ^ (S i0).card - 1) * (2 : ℝ) ^ (U.card - (S i0).card)) := by ring
      _ = (∏ i ∈ I, (1 - (1 / 2 : ℝ) ^ (S i).card)) *
            ((1 - (1 / 2 : ℝ) ^ (S i0).card) * (2 : ℝ) ^ U.card) := by rw [hfac]
      _ = (1 - (1 / 2 : ℝ) ^ (S i0).card) * (∏ i ∈ I, (1 - (1 / 2 : ℝ) ^ (S i).card)) *
            (2 : ℝ) ^ U.card := by ring

private lemma greedy_disjoint_lines {q : ℕ} [Fact q.Prime] (C : Finset (PG q)) (M : ℕ)
    (ℒ : Finset (PG q)) (hℒ : ∀ l ∈ ℒ, (C ∩ linePts l).card ≤ M) :
    ∀ t : ℕ, t * (M * (q + 1) + 1) ≤ ℒ.card →
      ∃ Lset : Finset (PG q), Lset ⊆ ℒ ∧ Lset.card = t ∧
        Set.PairwiseDisjoint (Lset : Set (PG q)) (fun l => C ∩ linePts l) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨Lset, hLsub, hLcard, hLpd⟩ := ih (by nlinarith)
    set Upts : Finset (PG q) := Lset.biUnion (fun l => C ∩ linePts l)
    set Bad : Finset (PG q) :=
      Lset ∪ Upts.biUnion (fun x => Finset.univ.filter (fun l' : PG q => x ∈ linePts l'))
    have hUpts_card : Upts.card ≤ t * M := by
      calc Upts.card
          ≤ ∑ l ∈ Lset, (C ∩ linePts l).card := card_biUnion_le
        _ ≤ ∑ _l ∈ Lset, M := Finset.sum_le_sum fun l hl => hℒ l (hLsub hl)
        _ = t * M := by simp [hLcard]
    have hBad_card : Bad.card ≤ t * (M * (q + 1) + 1) := by
      calc Bad.card
          ≤ Lset.card +
              (Upts.biUnion (fun x => Finset.univ.filter (fun l' : PG q => x ∈ linePts l'))).card :=
            card_union_le _ _
        _ ≤ t + ∑ x ∈ Upts, (Finset.univ.filter (fun l' : PG q => x ∈ linePts l')).card := by
            rw [hLcard]; exact Nat.add_le_add_left card_biUnion_le t
        _ = t + Upts.card * (q + 1) := by
            congr 1
            rw [Finset.sum_congr rfl (fun x _ => card_lines_through x)]
            simp
        _ ≤ t + (t * M) * (q + 1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hUpts_card) t
        _ = t * (M * (q + 1) + 1) := by ring
    have hlt : Bad.card < ℒ.card := by nlinarith
    have hex : ∃ l_new ∈ ℒ, l_new ∉ Bad := by
      by_contra hall
      push Not at hall
      exact absurd (card_le_card (show ℒ ⊆ Bad from hall)) (not_le.mpr hlt)
    obtain ⟨l_new, hl_mem, hl_not_bad⟩ := hex
    have hl_not_L : l_new ∉ Lset := fun h => hl_not_bad (mem_union_left _ h)
    refine ⟨insert l_new Lset, insert_subset_iff.mpr ⟨hl_mem, hLsub⟩,
      by rw [card_insert_of_notMem hl_not_L, hLcard], ?_⟩
    rw [Finset.coe_insert]
    refine hLpd.insert fun l hl _ => ?_
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    apply hl_not_bad
    apply mem_union_right
    exact mem_biUnion.mpr ⟨x, mem_biUnion.mpr ⟨l, hl, hx2⟩,
      mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hx1).2⟩⟩

private theorem exists_disjoint_light_lines {q : ℕ} [Fact q.Prime] {K : ℕ} (hK : 2 ≤ K)
    (C : Finset (PG q)) (hC : C.card ≤ 6 * K * q) :
    ∃ Lset : Finset (PG q),
      Lset.card = q / (50 * K) ∧
      (∀ l ∈ Lset, (C ∩ linePts l).card ≤ 12 * K) ∧
      Set.PairwiseDisjoint (Lset : Set (PG q)) (fun l => C ∩ linePts l) := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  set ℒ := Finset.univ.filter (fun l : PG q => (C ∩ linePts l).card ≤ 12 * K)
  set ℋ := Finset.univ \ ℒ
  have hℋ_bound : 12 * K * ℋ.card ≤ 6 * K * q * (q + 1) := by
    calc 12 * K * ℋ.card
        = ∑ _l ∈ ℋ, (12 * K) := by simp [mul_comm]
      _ ≤ ∑ l ∈ ℋ, (C ∩ linePts l).card := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hnot : ¬ (C ∩ linePts l).card ≤ 12 * K := by
            intro hle
            exact (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨mem_univ _, hle⟩)
          omega
      _ ≤ ∑ l : PG q, (C ∩ linePts l).card :=
          Finset.sum_le_sum_of_subset (subset_univ ℋ)
      _ = C.card * (q + 1) := sum_linePts_inter_card C
      _ ≤ 6 * K * q * (q + 1) := Nat.mul_le_mul_right _ hC
  have h2ℋ : 2 * ℋ.card ≤ q * (q + 1) := by
    have hmul : 6 * K * (2 * ℋ.card) ≤ 6 * K * (q * (q + 1)) := by linarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hpart : ℋ.card + ℒ.card = q ^ 2 + q + 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (subset_univ ℒ), Finset.card_univ, card_PG]
    have hle : ℒ.card ≤ q ^ 2 + q + 1 := by rw [← card_PG]; exact Finset.card_le_univ ℒ
    omega
  have h2ℒ : q ^ 2 ≤ 2 * ℒ.card := by nlinarith
  have hM : 12 * K * (q + 1) + 1 ≤ 25 * K * q := by nlinarith
  have ht_le : (q / (50 * K)) * (12 * K * (q + 1) + 1) ≤ ℒ.card := by
    have h1 : 2 * ((q / (50 * K)) * (12 * K * (q + 1) + 1)) ≤
        2 * ((q / (50 * K)) * (25 * K * q)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hM)
    have h2 : 2 * ((q / (50 * K)) * (25 * K * q)) = ((q / (50 * K)) * (50 * K)) * q := by ring
    have h3 : (q / (50 * K)) * (50 * K) ≤ q := Nat.div_mul_le_self q (50 * K)
    have h4 : ((q / (50 * K)) * (50 * K)) * q ≤ q ^ 2 := by
      calc ((q / (50 * K)) * (50 * K)) * q ≤ q * q := Nat.mul_le_mul_right q h3
        _ = q ^ 2 := (sq q).symm
    omega
  obtain ⟨Lset, hLsub, hLcard, hLpd⟩ :=
    greedy_disjoint_lines C (12 * K) ℒ (fun l hl => (mem_filter.mp hl).2) (q / (50 * K)) ht_le
  exact ⟨Lset, hLcard, fun l hl => (mem_filter.mp (hLsub hl)).2, hLpd⟩

private lemma real_log_le_rpow_div {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ x ^ a / a := by
  have h1 : Real.log (x ^ a) ≤ x ^ a - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ ha]
  linarith

private lemma exists_good_prime_cond3 {q : ℕ}
    (hq_ge : ⌈(128 / (-Real.log (16 / 27 : ℝ))) ^ 2⌉₊ +
      ⌈16 * (-Real.log (1 / 2 : ℝ)) / (-Real.log (16 / 27 : ℝ))⌉₊ + 8 ≤ q) :
    ((q ^ 2 + q + 1 : ℕ) : ℝ) * (16 / 27 : ℝ) ^ ((q + 1) / 4) < 1 / 2 := by
  set γ1 : ℝ := -Real.log (16 / 27 : ℝ)
  set M_log : ℝ := -Real.log (1 / 2 : ℝ)
  have hγ1_pos : 0 < γ1 := by
    have hlt : Real.log (16 / 27 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  have hq_ge4 : 4 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hpos_lhs : 0 < ((q ^ 2 + q + 1 : ℕ) : ℝ) * (16 / 27 : ℝ) ^ ((q + 1) / 4) := by positivity
  rw [← Real.exp_log hpos_lhs, ← Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num)]
  apply Real.exp_lt_exp.mpr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hpoly : ((q ^ 2 + q + 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ 4 := by
    have hq4 : q ^ 4 = q ^ 2 * q ^ 2 := by ring
    have hq2 : 16 ≤ q ^ 2 := by nlinarith
    have : q ^ 2 + q + 1 ≤ q ^ 4 := by nlinarith
    exact_mod_cast this
  have hlog_poly : Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ) ≤ 8 * (q : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ) ≤ 4 * Real.log (q : ℝ) := by
      calc Real.log ((q ^ 2 + q + 1 : ℕ) : ℝ)
          ≤ Real.log ((q : ℝ) ^ 4) := Real.log_le_log (by positivity) hpoly
        _ = 4 * Real.log (q : ℝ) := by rw [Real.log_pow]; norm_num
    have h2 : Real.log (q : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
      real_log_le_rpow_div hq_pos (by norm_num)
    linarith only [h1, h2]
  have hdiv8 : (q : ℝ) / 8 ≤ (((q + 1) / 4 : ℕ) : ℝ) := by
    have hnat : q ≤ 8 * ((q + 1) / 4) := by omega
    have hnatR : (q : ℝ) ≤ 8 * (((q + 1) / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith only [hnatR]
  have hneg_term : (((q + 1) / 4 : ℕ) : ℝ) * Real.log (16 / 27 : ℝ) ≤ -(γ1 / 8) * (q : ℝ) := by
    have heq : Real.log (16 / 27 : ℝ) = -γ1 := by dsimp only [γ1]; ring
    rw [heq]
    nlinarith only [hdiv8, hγ1_pos]
  have hsqrt_ge : 128 / γ1 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (128 / γ1) ^ 2 ≤ ((⌈(128 / γ1) ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈(128 / γ1) ^ 2⌉₊ : ℕ) : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (show ⌈(128 / γ1) ^ 2⌉₊ ≤ q by omega)
    have hsq : ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (q : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
    linarith only [h1, h2, hsq]
  have h8_le : 8 * (q : ℝ) ^ (1 / 2 : ℝ) ≤ (γ1 / 16) * (q : ℝ) := by
    have hq_eq : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) = (q : ℝ) := by
      rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
    have hmul : 8 ≤ (γ1 / 16) * (q : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_ge (show (0 : ℝ) ≤ γ1 / 16 by positivity)
      have hrw : γ1 / 16 * (128 / γ1) = 8 := by field_simp [hγ1_pos.ne']; ring
      linarith only [h1, hrw]
    nlinarith only [hmul, hq_eq, Real.rpow_pos_of_pos hq_pos (1 / 2 : ℝ)]
  have hM_lt : M_log < (γ1 / 16) * (q : ℝ) := by
    have h1 : 16 * M_log / γ1 ≤ ((⌈16 * M_log / γ1⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈16 * M_log / γ1⌉₊ : ℕ) : ℝ) < (q : ℝ) := by
      exact_mod_cast (show ⌈16 * M_log / γ1⌉₊ < q by omega)
    have hlt : 16 * M_log / γ1 < (q : ℝ) := lt_of_le_of_lt h1 h2
    rw [div_lt_iff₀ hγ1_pos] at hlt
    linarith only [hlt]
  have hloghalf : Real.log (1 / 2 : ℝ) = -M_log := by dsimp only [M_log]; ring
  rw [hloghalf]
  linarith only [hlog_poly, hneg_term, h8_le, hM_lt]

private lemma exists_good_prime_cond4 {K q : ℕ} (hK : 2 ≤ K)
    {α β : ℝ} (hα_pos : 0 < α) (hβ_nn : 0 ≤ β)
    (hq_ge :
      let p : ℝ := (1 / 2 : ℝ) ^ (12 * K)
      let γ2 : ℝ := -Real.log (1 - p)
      let B2 : ℝ := γ2 / (100 * (K : ℝ))
      let A2 : ℝ := 4 * (4 / α + 1) * (6 * (K : ℝ) * β)
      let M_log : ℝ := -Real.log (1 / 2 : ℝ)
      ⌈(2 * A2 * (4 * (K : ℝ)) ^ 2 / B2) ^ (2 * K)⌉₊ + ⌈2 * M_log / B2⌉₊ + 100 * K + 4 ≤ q) :
    (((q ^ 2 + q + 2 : ℕ) : ℝ) ^
      (⌈2 * Real.log ((q : ℝ) + 1) / α⌉₊ *
        ⌊β * (6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)))⌋₊)) *
      (1 - (1 / 2 : ℝ) ^ (12 * K)) ^ (q / (50 * K)) < 1 / 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  set p : ℝ := (1 / 2 : ℝ) ^ (12 * K)
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_lt1 : p < 1 := by
    dsimp only [p]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  set γ2 : ℝ := -Real.log (1 - p)
  have hγ2_pos : 0 < γ2 := by
    have hlt : Real.log (1 - p) < 0 := Real.log_neg (by linarith only [hp_lt1]) (by linarith only [hp_pos])
    linarith only [hlt]
  set B2 : ℝ := γ2 / (100 * (K : ℝ))
  have hB2_pos : 0 < B2 := by dsimp only [B2]; positivity
  set A2 : ℝ := 4 * (4 / α + 1) * (6 * (K : ℝ) * β)
  have hA2_nn : 0 ≤ A2 := by dsimp only [A2]; positivity
  set M_log : ℝ := -Real.log (1 / 2 : ℝ)
  have hq_ge' : ⌈(2 * A2 * (4 * (K : ℝ)) ^ 2 / B2) ^ (2 * K)⌉₊ +
      ⌈2 * M_log / B2⌉₊ + 100 * K + 4 ≤ q := hq_ge
  have hq_ge4 : 4 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set L := ⌈2 * Real.log ((q : ℝ) + 1) / α⌉₊
  set E := ⌊β * (6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)))⌋₊
  have h1mp_pos : 0 < 1 - p := by linarith only [hp_lt1]
  have hpos_lhs : 0 < (((q ^ 2 + q + 2 : ℕ) : ℝ) ^ (L * E)) *
      (1 - p) ^ (q / (50 * K)) := by positivity
  rw [← Real.exp_log hpos_lhs, ← Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num)]
  apply Real.exp_lt_exp.mpr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hlog_base : Real.log ((q ^ 2 + q + 2 : ℕ) : ℝ) ≤ 4 * Real.log (q : ℝ) := by
    have hle : ((q ^ 2 + q + 2 : ℕ) : ℝ) ≤ (q : ℝ) ^ 4 := by
      have hq4 : q ^ 4 = q ^ 2 * q ^ 2 := by ring
      have hq2 : 16 ≤ q ^ 2 := by nlinarith
      have : q ^ 2 + q + 2 ≤ q ^ 4 := by nlinarith
      exact_mod_cast this
    calc Real.log ((q ^ 2 + q + 2 : ℕ) : ℝ)
        ≤ Real.log ((q : ℝ) ^ 4) := Real.log_le_log (by positivity) hle
      _ = 4 * Real.log (q : ℝ) := by rw [Real.log_pow]; norm_num
  have h1_le_logq : 1 ≤ Real.log (q : ℝ) := by
    have hexp : Real.exp 1 ≤ (q : ℝ) := by
      have hlt := Real.exp_one_lt_d9
      have hq4R : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge4
      linarith only [hlt, hq4R]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (q : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  have hL_ub : (L : ℝ) ≤ (4 / α + 1) * Real.log (q : ℝ) := by
    have hlogq1 : Real.log ((q : ℝ) + 1) ≤ 2 * Real.log (q : ℝ) := by
      have hle : (q : ℝ) + 1 ≤ (q : ℝ) ^ 2 := by
        have : q + 1 ≤ q ^ 2 := by nlinarith
        exact_mod_cast this
      calc Real.log ((q : ℝ) + 1) ≤ Real.log ((q : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) hle
        _ = 2 * Real.log (q : ℝ) := by rw [Real.log_pow]; norm_num
    have hceil : (L : ℝ) ≤ 2 * Real.log ((q : ℝ) + 1) / α + 1 :=
      (Nat.ceil_lt_add_one (by
        have : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith only [hq_pos])
        positivity)).le
    have hdiv : 2 * Real.log ((q : ℝ) + 1) / α ≤ 4 / α * Real.log (q : ℝ) := by
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogq1 (by norm_num : (0 : ℝ) ≤ 2)) hα_pos.le
      have h2 : 2 * (2 * Real.log (q : ℝ)) / α = 4 / α * Real.log (q : ℝ) := by ring
      linarith only [h1, h2]
    linarith only [hceil, hdiv, h1_le_logq]
  have hE_ub : (E : ℝ) ≤ 6 * (K : ℝ) * β * (q : ℝ) ^ (1 - (1 : ℝ) / (K : ℝ)) := by
    have h1 : (E : ℝ) ≤ β * (6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ))) :=
      Nat.floor_le (by positivity)
    have hrw : (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) = (q : ℝ) ^ (1 - (1 : ℝ) / (K : ℝ)) := by
      rw [Real.rpow_sub hq_pos, Real.rpow_one]
    have hrw2 : β * (6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ))) =
        6 * (K : ℝ) * β * (q : ℝ) ^ (1 - (1 : ℝ) / (K : ℝ)) := by
      rw [mul_div_assoc, hrw]; ring
    linarith only [h1, hrw2]
  have hpos_log_ub : ((L * E : ℕ) : ℝ) * Real.log ((q ^ 2 + q + 2 : ℕ) : ℝ) ≤
      A2 * (4 * (K : ℝ)) ^ 2 * (q : ℝ) ^ (1 - (1 : ℝ) / (2 * (K : ℝ))) := by
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := by linarith only [h1_le_logq]
    have hE_nn : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    have hlogq_rpow : Real.log (q : ℝ) ≤ (4 * (K : ℝ)) * (q : ℝ) ^ ((1 : ℝ) / (4 * (K : ℝ))) := by
      have h := real_log_le_rpow_div hq_pos (show (0 : ℝ) < 1 / (4 * (K : ℝ)) by positivity)
      have hrw : (q : ℝ) ^ ((1 : ℝ) / (4 * (K : ℝ))) / (1 / (4 * (K : ℝ))) =
          (4 * (K : ℝ)) * (q : ℝ) ^ ((1 : ℝ) / (4 * (K : ℝ))) := by
        field_simp [hK_pos.ne']
      linarith only [h, hrw]
    have hlogq_sq : (Real.log (q : ℝ)) ^ 2 ≤
        (4 * (K : ℝ)) ^ 2 * (q : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ))) := by
      have hsq := pow_le_pow_left₀ hlogq_nn hlogq_rpow 2
      have hrpow2 : ((q : ℝ) ^ ((1 : ℝ) / (4 * (K : ℝ)))) ^ (2 : ℕ) =
          (q : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
        congr 1
        push_cast; field_simp [hK_pos.ne']; ring
      rw [mul_pow, hrpow2] at hsq
      exact hsq
    have hprod_rpow : (q : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ))) *
          (q : ℝ) ^ (1 - (1 : ℝ) / (K : ℝ)) =
        (q : ℝ) ^ (1 - (1 : ℝ) / (2 * (K : ℝ))) := by
      rw [← Real.rpow_add hq_pos]
      congr 1
      field_simp [hK_pos.ne']; ring
    have hlog_base_nn : 0 ≤ Real.log ((q ^ 2 + q + 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ q ^ 2 + q + 2 by omega))
    calc ((L * E : ℕ) : ℝ) * Real.log ((q ^ 2 + q + 2 : ℕ) : ℝ)
        = (L : ℝ) * (E : ℝ) * Real.log ((q ^ 2 + q + 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((4 / α + 1) * Real.log (q : ℝ)) *
            (6 * (K : ℝ) * β * (q : ℝ) ^ (1 - (1 : ℝ) / (K : ℝ))) *
            (4 * Real.log (q : ℝ)) := by
          have h1 := mul_le_mul hL_ub hE_ub hE_nn (by positivity)
          exact mul_le_mul h1 hlog_base hlog_base_nn (by positivity)
      _ = A2 * (Real.log (q : ℝ)) ^ 2 * (q : ℝ) ^ (1 - (1 : ℝ) / (K : ℝ)) := by
          dsimp only [A2]; ring
      _ ≤ A2 * ((4 * (K : ℝ)) ^ 2 * (q : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ)))) *
            (q : ℝ) ^ (1 - (1 : ℝ) / (K : ℝ)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlogq_sq hA2_nn) (by positivity)
      _ = A2 * (4 * (K : ℝ)) ^ 2 *
            ((q : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ))) * (q : ℝ) ^ (1 - (1 : ℝ) / (K : ℝ))) := by
          ring
      _ = A2 * (4 * (K : ℝ)) ^ 2 * (q : ℝ) ^ (1 - (1 : ℝ) / (2 * (K : ℝ))) := by
          rw [hprod_rpow]
  have hneg_log_ub : ((q / (50 * K) : ℕ) : ℝ) * Real.log (1 - p) ≤ -B2 * (q : ℝ) := by
    have hdiv_ge : q ≤ 100 * K * (q / (50 * K)) := by
      have hdm := Nat.div_add_mod q (50 * K)
      have hmod : q % (50 * K) < 50 * K := Nat.mod_lt q (by omega)
      have hq100 : 100 * K ≤ q := by omega
      nlinarith
    have hdiv_geR : (q : ℝ) / (100 * (K : ℝ)) ≤ ((q / (50 * K) : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hR : (q : ℝ) ≤ 100 * (K : ℝ) * ((q / (50 * K) : ℕ) : ℝ) := by exact_mod_cast hdiv_ge
      linarith only [hR]
    have hlog1mp : Real.log (1 - p) = -γ2 := by dsimp only [γ2]; ring
    rw [hlog1mp]
    have h1 : (q : ℝ) / (100 * (K : ℝ)) * γ2 ≤ ((q / (50 * K) : ℕ) : ℝ) * γ2 :=
      mul_le_mul_of_nonneg_right hdiv_geR hγ2_pos.le
    have h2 : (q : ℝ) / (100 * (K : ℝ)) * γ2 = B2 * (q : ℝ) := by dsimp only [B2]; ring
    linarith only [h1, h2]
  have hpos_half : A2 * (4 * (K : ℝ)) ^ 2 * (q : ℝ) ^ (1 - (1 : ℝ) / (2 * (K : ℝ))) ≤
      (B2 / 2) * (q : ℝ) := by
    have hpow2K : ((q : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ)))) ^ (2 * K) = (q : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
      have hexp : (1 : ℝ) / (2 * (K : ℝ)) * ((2 * K : ℕ) : ℝ) = 1 := by
        push_cast; field_simp [hK_pos.ne']
      rw [hexp, Real.rpow_one]
    have hle_q : (2 * A2 * (4 * (K : ℝ)) ^ 2 / B2) ^ (2 * K) ≤ (q : ℝ) := by
      have h1 : (2 * A2 * (4 * (K : ℝ)) ^ 2 / B2) ^ (2 * K) ≤
          ((⌈(2 * A2 * (4 * (K : ℝ)) ^ 2 / B2) ^ (2 * K)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      have h2 : ((⌈(2 * A2 * (4 * (K : ℝ)) ^ 2 / B2) ^ (2 * K)⌉₊ : ℕ) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (show ⌈(2 * A2 * (4 * (K : ℝ)) ^ 2 / B2) ^ (2 * K)⌉₊ ≤ q by omega)
      linarith only [h1, h2]
    have hbase : 2 * A2 * (4 * (K : ℝ)) ^ 2 / B2 ≤ (q : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ))) := by
      refine le_of_pow_le_pow_left₀ (by omega : 2 * K ≠ 0) (by positivity) ?_
      rwa [hpow2K]
    have hmul1 : A2 * (4 * (K : ℝ)) ^ 2 ≤ (B2 / 2) * (q : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ))) := by
      rw [div_le_iff₀ hB2_pos] at hbase
      linarith only [hbase]
    have hq_split : (q : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ))) *
        (q : ℝ) ^ (1 - (1 : ℝ) / (2 * (K : ℝ))) = (q : ℝ) := by
      rw [← Real.rpow_add hq_pos]
      have : (1 : ℝ) / (2 * (K : ℝ)) + (1 - (1 : ℝ) / (2 * (K : ℝ))) = 1 := by ring
      rw [this, Real.rpow_one]
    calc A2 * (4 * (K : ℝ)) ^ 2 * (q : ℝ) ^ (1 - (1 : ℝ) / (2 * (K : ℝ)))
        ≤ (B2 / 2) * (q : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ))) *
            (q : ℝ) ^ (1 - (1 : ℝ) / (2 * (K : ℝ))) :=
          mul_le_mul_of_nonneg_right hmul1 (by positivity)
      _ = (B2 / 2) * ((q : ℝ) ^ ((1 : ℝ) / (2 * (K : ℝ))) *
            (q : ℝ) ^ (1 - (1 : ℝ) / (2 * (K : ℝ)))) := by ring
      _ = (B2 / 2) * (q : ℝ) := by rw [hq_split]
  have hM_lt : M_log < (B2 / 2) * (q : ℝ) := by
    have h1 : 2 * M_log / B2 ≤ ((⌈2 * M_log / B2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 * M_log / B2⌉₊ : ℕ) : ℝ) < (q : ℝ) := by
      exact_mod_cast (show ⌈2 * M_log / B2⌉₊ < q by omega)
    have hlt : 2 * M_log / B2 < (q : ℝ) := lt_of_le_of_lt h1 h2
    rw [div_lt_iff₀ hB2_pos] at hlt
    linarith only [hlt]
  have hloghalf : Real.log (1 / 2 : ℝ) = -M_log := by dsimp only [M_log]; ring
  rw [hloghalf]
  linarith only [hpos_log_ub, hneg_log_ub, hpos_half, hM_lt]

private theorem exists_good_prime {K : ℕ} (hK : 2 ≤ K) :
    let α := containerAlpha (K + 1) 2
    let β := containerBeta (K + 1) 2
    ∃ q : ℕ, q.Prime ∧
      containerMinTauN (K + 1) 2 ≤ 6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ∧
      1 / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤ containerMaxTau (K + 1) 2 ∧
      ((q ^ 2 + q + 1 : ℕ) : ℝ) * (16 / 27 : ℝ) ^ ((q + 1) / 4) < 1 / 2 ∧
      (((q ^ 2 + q + 2 : ℕ) : ℝ) ^
        (⌈2 * Real.log ((q : ℝ) + 1) / α⌉₊ *
          ⌊β * (6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)))⌋₊)) *
        (1 - (1 / 2 : ℝ) ^ (12 * K)) ^ (q / (50 * K)) < 1 / 2 := by
  intro α β
  have hα_pos : 0 < α := containerAlpha_pos (K + 1) (by omega) 2 (by norm_num)
  have hβ_nn : 0 ≤ β := containerBeta_nonneg (K + 1) 2 (by norm_num)
  have hmax_pos : 0 < containerMaxTau (K + 1) 2 :=
    containerMaxTau_pos (K + 1) (by omega) 2 (by norm_num)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  let γ1 : ℝ := -Real.log (16 / 27 : ℝ)
  let p : ℝ := (1 / 2 : ℝ) ^ (12 * K)
  let γ2 : ℝ := -Real.log (1 - p)
  let B2 : ℝ := γ2 / (100 * (K : ℝ))
  let A2 : ℝ := 4 * (4 / α + 1) * (6 * (K : ℝ) * β)
  let M_log : ℝ := -Real.log (1 / 2 : ℝ)
  set N1 : ℕ := ⌈(max (containerMinTauN (K + 1) 2) 1) ^ 2⌉₊ + 1
  set N2 : ℕ := ⌈(1 / containerMaxTau (K + 1) 2) ^ K⌉₊ + 1
  set N3 : ℕ := ⌈(128 / γ1) ^ 2⌉₊ + ⌈16 * M_log / γ1⌉₊ + 8
  set N4 : ℕ := ⌈(2 * A2 * (4 * (K : ℝ)) ^ 2 / B2) ^ (2 * K)⌉₊ + ⌈2 * M_log / B2⌉₊ + 100 * K + 4
  set N0 : ℕ := max (max N1 N2) (max N3 N4)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes N0
  have hqN1 : N1 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq_ge
  have hqN2 : N2 ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq_ge
  have hqN3 : N3 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq_ge
  have hqN4 : N4 ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq_ge
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  refine ⟨q, hq_prime, ?_, ?_, exists_good_prime_cond3 hqN3,
    exists_good_prime_cond4 hK hα_pos hβ_nn hqN4⟩
  · -- Condition 1: minTauN ≤ 6 * K * q / q ^ (1 / K)
    have hq_rpow_eq : (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) =
        (q : ℝ) ^ (1 - (1 : ℝ) / (K : ℝ)) := by
      rw [Real.rpow_sub hq_pos, Real.rpow_one]
    rw [mul_div_assoc, hq_rpow_eq]
    have hexp_ge : (1 / 2 : ℝ) ≤ 1 - (1 : ℝ) / (K : ℝ) := by
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hinv : (1 : ℝ) / (K : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hK_pos (by norm_num)]; linarith only [hK2]
      linarith only [hinv]
    have hsqrt_le : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ (1 - (1 : ℝ) / (K : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_ge
    have hq_ge_sq : (max (containerMinTauN (K + 1) 2) 1) ^ 2 ≤ (q : ℝ) := by
      have h1 : (max (containerMinTauN (K + 1) 2) 1) ^ 2 ≤
          ((⌈(max (containerMinTauN (K + 1) 2) 1) ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      have h2 : ((⌈(max (containerMinTauN (K + 1) 2) 1) ^ 2⌉₊ : ℕ) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (show ⌈(max (containerMinTauN (K + 1) 2) 1) ^ 2⌉₊ ≤ q by omega)
      linarith only [h1, h2]
    have hsqrt_ge : max (containerMinTauN (K + 1) 2) 1 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (q : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
      have hsq_le : (max (containerMinTauN (K + 1) 2) 1) ^ 2 ≤ ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        linarith only [hq_ge_sq, hsq]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq_le
    have h6K : (1 : ℝ) ≤ 6 * (K : ℝ) := by
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith only [hK2]
    have hmin_le : containerMinTauN (K + 1) 2 ≤ (q : ℝ) ^ (1 - (1 : ℝ) / (K : ℝ)) :=
      (le_max_left _ _).trans (hsqrt_ge.trans hsqrt_le)
    have hrpow_nn : 0 ≤ (q : ℝ) ^ (1 - (1 : ℝ) / (K : ℝ)) := by positivity
    nlinarith only [h6K, hmin_le, hrpow_nn]
  · -- Condition 2: 1 / q ^ (1 / K) ≤ maxTau
    have hpowK : ((q : ℝ) ^ ((1 : ℝ) / (K : ℝ))) ^ K = (q : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, one_div_mul_cancel hK_pos.ne',
        Real.rpow_one]
    have hle_q : (1 / containerMaxTau (K + 1) 2) ^ K ≤ (q : ℝ) := by
      have h1 : (1 / containerMaxTau (K + 1) 2) ^ K ≤
          ((⌈(1 / containerMaxTau (K + 1) 2) ^ K⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      have h2 : ((⌈(1 / containerMaxTau (K + 1) 2) ^ K⌉₊ : ℕ) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (show ⌈(1 / containerMaxTau (K + 1) 2) ^ K⌉₊ ≤ q by omega)
      linarith only [h1, h2]
    have hbase : 1 / containerMaxTau (K + 1) 2 ≤ (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
      refine le_of_pow_le_pow_left₀ (by omega : K ≠ 0) (by positivity) ?_
      rwa [hpowK]
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hq_pos _)]
    have hmul := mul_le_mul_of_nonneg_left hbase hmax_pos.le
    rw [mul_one_div_cancel hmax_pos.ne'] at hmul
    linarith only [hmul]

private theorem exists_good_subset {K : ℕ} (hK : 2 ≤ K) :
    ∃ (q : ℕ) (_ : Fact q.Prime) (R : Finset (PG q)),
      (∀ l : PG q, (q + 1) / 4 < (R ∩ linePts l).card) ∧
      ¬ ∃ B : Finset (PG q), B ⊆ R ∧
        (∀ l : PG q, (B ∩ linePts l).Nonempty) ∧
        (∀ l : PG q, (B ∩ linePts l).card ≤ K) := by
  obtain ⟨q, hq_prime, hmin, hmax, hbad1, hbad2⟩ := exists_good_prime hK
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨𝒞, hcov, hCsz, hCcard⟩ := iterated_containers hK hmin hmax
  set U : Finset (PG q) := Finset.univ
  set BadLines : Finset (Finset (PG q)) :=
    Finset.univ.biUnion (fun l : PG q =>
      U.powerset.filter (fun R => (R ∩ linePts l).card ≤ (q + 1) / 4))
  -- For each C ∈ 𝒞, choose q / (50 * K) disjoint light lines
  let lightLines : Finset (PG q) → Finset (PG q) := fun C =>
    if h : C.card ≤ 6 * K * q then
      Classical.choose (exists_disjoint_light_lines hK C h)
    else ∅
  set BadContainers : Finset (Finset (PG q)) :=
    𝒞.biUnion (fun C =>
      U.powerset.filter (fun R => ∀ l ∈ lightLines C, (R ∩ (C ∩ linePts l)).Nonempty))
  have hBad1_card : (BadLines.card : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ U.card := by
    have hle : (BadLines.card : ℝ) ≤
        ((q ^ 2 + q + 1 : ℕ) : ℝ) * (16 / 27 : ℝ) ^ ((q + 1) / 4) * (2 : ℝ) ^ U.card := by
      have h1 : BadLines.card ≤
          ∑ l : PG q, (U.powerset.filter (fun R => (R ∩ linePts l).card ≤ (q + 1) / 4)).card :=
        card_biUnion_le
      have h1R : (BadLines.card : ℝ) ≤
          ∑ l : PG q, ((U.powerset.filter (fun R => (R ∩ linePts l).card ≤ (q + 1) / 4)).card : ℝ) := by
        exact_mod_cast h1
      calc (BadLines.card : ℝ)
          ≤ ∑ l : PG q,
              ((U.powerset.filter (fun R => (R ∩ linePts l).card ≤ (q + 1) / 4)).card : ℝ) := h1R
        _ ≤ ∑ _l : PG q, ((16 / 27 : ℝ) ^ ((q + 1) / 4) * (2 : ℝ) ^ U.card) := by
            refine Finset.sum_le_sum fun l _ => ?_
            have h := card_powerset_inter_le_quarter U (linePts l) (subset_univ _)
            rwa [linePts_card] at h
        _ = ((Fintype.card (PG q) : ℕ) : ℝ) * ((16 / 27 : ℝ) ^ ((q + 1) / 4) * (2 : ℝ) ^ U.card) := by
            simp
        _ = ((q ^ 2 + q + 1 : ℕ) : ℝ) * (16 / 27 : ℝ) ^ ((q + 1) / 4) * (2 : ℝ) ^ U.card := by
            rw [card_PG]; ring
    exact lt_of_le_of_lt hle (mul_lt_mul_of_pos_right hbad1 (by positivity))
  have hBad2_card : (BadContainers.card : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ U.card := by
    have h1 : BadContainers.card ≤
        ∑ C ∈ 𝒞, (U.powerset.filter
          (fun R => ∀ l ∈ lightLines C, (R ∩ (C ∩ linePts l)).Nonempty)).card :=
      card_biUnion_le
    have h1R : (BadContainers.card : ℝ) ≤
        ∑ C ∈ 𝒞, ((U.powerset.filter
          (fun R => ∀ l ∈ lightLines C, (R ∩ (C ∩ linePts l)).Nonempty)).card : ℝ) := by
      exact_mod_cast h1
    have hterm : ∀ C ∈ 𝒞,
        ((U.powerset.filter
          (fun R => ∀ l ∈ lightLines C, (R ∩ (C ∩ linePts l)).Nonempty)).card : ℝ) ≤
        (1 - (1 / 2 : ℝ) ^ (12 * K)) ^ (q / (50 * K)) * (2 : ℝ) ^ U.card := by
      intro C hC
      have hsz := hCsz C hC
      have hspec := Classical.choose_spec (exists_disjoint_light_lines hK C hsz)
      have hLL : lightLines C = Classical.choose (exists_disjoint_light_lines hK C hsz) := by
        dsimp only [lightLines]; rw [dite_eq_left hsz]
      have hcard_eq := card_powerset_hit_disjoint
        (Classical.choose (exists_disjoint_light_lines hK C hsz))
        (fun l => C ∩ linePts l) U (fun _ _ => subset_univ _) hspec.2.2
      have hlhs_eq : ((U.powerset.filter
          (fun R => ∀ l ∈ lightLines C, (R ∩ (C ∩ linePts l)).Nonempty)).card : ℝ) =
          (∏ l ∈ Classical.choose (exists_disjoint_light_lines hK C hsz),
            (1 - (1 / 2 : ℝ) ^ (C ∩ linePts l).card)) * (2 : ℝ) ^ U.card := by
        rw [← hcard_eq]
        congr 2
        ext R
        simp only [mem_filter, hLL]
      rw [hlhs_eq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc ∏ l ∈ Classical.choose (exists_disjoint_light_lines hK C hsz),
            (1 - (1 / 2 : ℝ) ^ (C ∩ linePts l).card)
          ≤ ∏ _l ∈ Classical.choose (exists_disjoint_light_lines hK C hsz),
              (1 - (1 / 2 : ℝ) ^ (12 * K)) := by
            refine Finset.prod_le_prod₀ ?_ ?_
            · intro l _
              have : (1 / 2 : ℝ) ^ (C ∩ linePts l).card ≤ 1 :=
                pow_le_one₀ (by norm_num) (by norm_num)
              linarith
            · intro l hl
              have hle := hspec.2.1 l hl
              have hpow : (1 / 2 : ℝ) ^ (12 * K) ≤ (1 / 2 : ℝ) ^ (C ∩ linePts l).card :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
              linarith
        _ = (1 - (1 / 2 : ℝ) ^ (12 * K)) ^ (q / (50 * K)) := by
            rw [Finset.prod_const, hspec.1]
    have hCcardR : (𝒞.card : ℝ) ≤
        ((q ^ 2 + q + 2 : ℕ) : ℝ) ^
          (⌈2 * Real.log ((q : ℝ) + 1) / containerAlpha (K + 1) 2⌉₊ *
            ⌊containerBeta (K + 1) 2 * (6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)))⌋₊) := by
      exact_mod_cast hCcard
    have hle : (BadContainers.card : ℝ) ≤
        ((q ^ 2 + q + 2 : ℕ) : ℝ) ^
          (⌈2 * Real.log ((q : ℝ) + 1) / containerAlpha (K + 1) 2⌉₊ *
            ⌊containerBeta (K + 1) 2 * (6 * (K : ℝ) * (q : ℝ) / (q : ℝ) ^ ((1 : ℝ) / (K : ℝ)))⌋₊) *
        (1 - (1 / 2 : ℝ) ^ (12 * K)) ^ (q / (50 * K)) * (2 : ℝ) ^ U.card := by
      calc (BadContainers.card : ℝ)
          ≤ ∑ _C ∈ 𝒞, ((1 - (1 / 2 : ℝ) ^ (12 * K)) ^ (q / (50 * K)) * (2 : ℝ) ^ U.card) :=
            h1R.trans (Finset.sum_le_sum hterm)
        _ = (𝒞.card : ℝ) * ((1 - (1 / 2 : ℝ) ^ (12 * K)) ^ (q / (50 * K)) * (2 : ℝ) ^ U.card) := by
            simp
        _ ≤ _ := by
            have hfac_nn : 0 ≤ (1 - (1 / 2 : ℝ) ^ (12 * K)) ^ (q / (50 * K)) * (2 : ℝ) ^ U.card := by
              have hle1 : (1 / 2 : ℝ) ^ (12 * K) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              have hnn : 0 ≤ 1 - (1 / 2 : ℝ) ^ (12 * K) := by linarith
              positivity
            have hmul := mul_le_mul_of_nonneg_right hCcardR hfac_nn
            linarith
    exact lt_of_le_of_lt hle (mul_lt_mul_of_pos_right hbad2 (by positivity))
  have hUnion_lt : (BadLines ∪ BadContainers).card < U.powerset.card := by
    have hR : ((BadLines ∪ BadContainers).card : ℝ) < (U.powerset.card : ℝ) := by
      have hu : ((BadLines ∪ BadContainers).card : ℝ) ≤ (BadLines.card : ℝ) + (BadContainers.card : ℝ) := by
        exact_mod_cast card_union_le BadLines BadContainers
      rw [Finset.card_powerset]
      push_cast
      linarith
    exact_mod_cast hR
  have hexR : ∃ R ∈ U.powerset, R ∉ BadLines ∪ BadContainers := by
    by_contra hall
    push Not at hall
    exact absurd (card_le_card (show U.powerset ⊆ BadLines ∪ BadContainers from hall))
      (not_le.mpr hUnion_lt)
  obtain ⟨R, hRU, hRgood⟩ := hexR
  refine ⟨q, ⟨hq_prime⟩, R, ?_, ?_⟩
  · intro l
    by_contra hle
    push Not at hle
    apply hRgood
    apply mem_union_left
    exact mem_biUnion.mpr ⟨l, mem_univ l, mem_filter.mpr ⟨hRU, hle⟩⟩
  · rintro ⟨B, hBR, hBhit, hBcard⟩
    obtain ⟨C, hCmem, hBC⟩ := hcov B hBcard
    apply hRgood
    apply mem_union_right
    refine mem_biUnion.mpr ⟨C, hCmem, mem_filter.mpr ⟨hRU, ?_⟩⟩
    intro l _
    obtain ⟨x, hx⟩ := hBhit l
    obtain ⟨hxB, hxl⟩ := mem_inter.mp hx
    exact ⟨x, mem_inter.mpr ⟨hBR hxB, mem_inter.mpr ⟨hBC hxB, hxl⟩⟩⟩

end CountingAndDisproof

/-! ### Main Theorem -/

/-- Disproof of the block-design variant of Erdős Problem #664 (`erdos_664.variants.block_design`). -/
public theorem not_block_design :
    ¬ (∀ c : ℝ, 0 < c → ∃ K : ℕ, ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
      (∀ i, c * √n < (A i).card) → (∀ x y : Fin n, x ≠ y → ∃! i, x ∈ A i ∧ y ∈ A i) →
        ∃ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) ∧
          ∀ i, (B ∩ A i).card ≤ K) := by
  intro h
  obtain ⟨K, hK⟩ := h (1 / 4 : ℝ) (by norm_num)
  set K' := max K 2
  have hK' : 2 ≤ K' := le_max_right K 2
  obtain ⟨q, hq, R, hR1, hR2⟩ := exists_good_subset hK'
  have : Fact q.Prime := hq
  set n := R.card
  set m := Fintype.card (PG q)
  let eV : Fin n ≃ {x : PG q // x ∈ R} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let eL : Fin m ≃ PG q := (Fintype.equivFin (PG q)).symm
  let A : Fin m → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun u : Fin n => (eV u).val ∈ linePts (eL i))
  have hA_card : ∀ i : Fin m, (A i).card = (R ∩ linePts (eL i)).card := by
    intro i
    refine Finset.card_bij (fun u _ => (eV u).val) ?_ ?_ ?_
    · intro u hu
      exact mem_inter.mpr ⟨(eV u).property, (mem_filter.mp hu).2⟩
    · intro u1 _ u2 _ heq
      exact eV.injective (Subtype.ext heq)
    · intro p hp
      obtain ⟨hpR, hpl⟩ := mem_inter.mp hp
      refine ⟨eV.symm ⟨p, hpR⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa using hpl
      · simp
  have hA_size : ∀ i : Fin m, (1 / 4 : ℝ) * √(n : ℝ) < ((A i).card : ℝ) := by
    intro i
    rw [hA_card i]
    have hlt1 : (q + 1) / 4 < (R ∩ linePts (eL i)).card := hR1 (eL i)
    have hlt4 : q + 1 < 4 * (R ∩ linePts (eL i)).card := by omega
    have hlt4R : (q : ℝ) + 1 < 4 * ((R ∩ linePts (eL i)).card : ℝ) := by exact_mod_cast hlt4
    have hn_lt : (n : ℝ) < ((q : ℝ) + 1) ^ 2 := by
      have hle : n ≤ q ^ 2 + q + 1 := by
        calc n = R.card := rfl
          _ ≤ Fintype.card (PG q) := Finset.card_le_univ R
          _ = q ^ 2 + q + 1 := card_PG q
      have hq_pos : 0 < q := (Fact.out : q.Prime).pos
      have hlt : n < (q + 1) ^ 2 := by nlinarith
      exact_mod_cast hlt
    have hsqrt_lt : √(n : ℝ) < (q : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hn_lt
    linarith
  have hA_uniq : ∀ x y : Fin n, x ≠ y → ∃! i : Fin m, x ∈ A i ∧ y ∈ A i := by
    intro x y hxy
    have hxy_val : (eV x).val ≠ (eV y).val := fun h => hxy (eV.injective (Subtype.ext h))
    obtain ⟨l, ⟨hxl, hyl⟩, hl_uniq⟩ := existsUnique_line hxy_val
    refine ⟨eL.symm l, ?_, ?_⟩
    · simp only [A, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
      exact ⟨mem_linePts.mpr hxl, mem_linePts.mpr hyl⟩
    · intro i ⟨hxi, hyi⟩
      simp only [A, mem_filter, mem_univ, true_and] at hxi hyi
      have heq : eL i = l := hl_uniq (eL i) ⟨mem_linePts.mp hxi, mem_linePts.mp hyi⟩
      exact (Equiv.eq_symm_apply eL).mpr heq
  obtain ⟨B, hBhit, hBcard⟩ := hK n m A hA_size hA_uniq
  set B_PG : Finset (PG q) := B.image (fun u => (eV u).val)
  have hB_sub : B_PG ⊆ R := by
    intro p hp
    obtain ⟨u, _, rfl⟩ := mem_image.mp hp
    exact (eV u).property
  have hB_inter : ∀ l : PG q,
      B_PG ∩ linePts l = (B ∩ A (eL.symm l)).image (fun u => (eV u).val) := by
    intro l
    ext p
    simp only [B_PG, A, mem_inter, mem_image, mem_filter, mem_univ, true_and,
      Equiv.apply_symm_apply]
    constructor
    · rintro ⟨⟨u, huB, rfl⟩, hpl⟩
      exact ⟨u, ⟨huB, hpl⟩, rfl⟩
    · rintro ⟨u, ⟨huB, hpl⟩, rfl⟩
      exact ⟨⟨u, huB, rfl⟩, hpl⟩
  apply hR2
  refine ⟨B_PG, hB_sub, ?_, ?_⟩
  · intro l
    rw [hB_inter l]
    exact (hBhit (eL.symm l)).image _
  · intro l
    rw [hB_inter l]
    calc ((B ∩ A (eL.symm l)).image (fun u => (eV u).val)).card
        ≤ (B ∩ A (eL.symm l)).card := card_image_le
      _ ≤ K := hBcard (eL.symm l)
      _ ≤ K' := le_max_left K 2

end Erdos664BlockDesign
