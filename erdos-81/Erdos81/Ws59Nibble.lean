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
# Weighted `r`-Uniform Rödl Nibble Theorem

This file formalizes finite product-measure expectations over `Finset.univ.powerset`
and proves the weighted `r`-uniform Rödl nibble theorem using elementary finite sums.
-/

@[expose] public section

namespace Ws59Nibble

section ProdExpect

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Product Bernoulli weight of a subset `S : Finset E` under edge probabilities `p : E → ℝ`. -/
def prodWeight (p : E → ℝ) (S : Finset E) : ℝ :=
  (∏ e ∈ S, p e) * (∏ e ∈ Finset.univ \ S, (1 - p e))

/-- Expectation of `f : Finset E → ℝ` under the product Bernoulli measure with parameters `p`. -/
def prodExpect (p : E → ℝ) (f : Finset E → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset E).powerset, prodWeight p S * f S

lemma prodWeight_nonneg {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (S : Finset E) :
    0 ≤ prodWeight p S := by
  unfold prodWeight
  apply mul_nonneg
  · exact Finset.prod_nonneg fun e _ ↦ (hp e).1
  · exact Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (hp e).2

lemma sum_prodWeight (p : E → ℝ) :
    ∑ S ∈ (Finset.univ : Finset E).powerset, prodWeight p S = 1 := by
  have h := Finset.prod_add p (fun e ↦ 1 - p e) (Finset.univ : Finset E)
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  exact h.symm

lemma prodExpect_add (p : E → ℝ) (f g : Finset E → ℝ) :
    prodExpect p (fun S ↦ f S + g S) = prodExpect p f + prodExpect p g := by
  simp only [prodExpect, mul_add, Finset.sum_add_distrib]

lemma prodExpect_sub (p : E → ℝ) (f g : Finset E → ℝ) :
    prodExpect p (fun S ↦ f S - g S) = prodExpect p f - prodExpect p g := by
  simp only [prodExpect, mul_sub, Finset.sum_sub_distrib]

lemma prodExpect_mul_left (p : E → ℝ) (c : ℝ) (f : Finset E → ℝ) :
    prodExpect p (fun S ↦ c * f S) = c * prodExpect p f := by
  simp only [prodExpect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ring

lemma prodExpect_const (p : E → ℝ) (c : ℝ) :
    prodExpect p (fun _ ↦ c) = c := by
  simp only [prodExpect, ← Finset.sum_mul, sum_prodWeight, one_mul]

lemma prodExpect_mono {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    {f g : Finset E → ℝ} (h : ∀ S, f S ≤ g S) :
    prodExpect p f ≤ prodExpect p g := by
  refine Finset.sum_le_sum fun S _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (h S) (prodWeight_nonneg hp S)

lemma prodExpect_sum {ι : Type*} (p : E → ℝ) (s : Finset ι) (f : ι → Finset E → ℝ) :
    prodExpect p (fun S ↦ ∑ i ∈ s, f i S) = ∑ i ∈ s, prodExpect p (f i) := by
  simp only [prodExpect, Finset.mul_sum]
  exact Finset.sum_comm

lemma exists_le_prodExpect {p : E → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (f : Finset E → ℝ) :
    ∃ S : Finset E, f S ≤ prodExpect p f := by
  have hne : ((Finset.univ : Finset E).powerset).Nonempty :=
    ⟨∅, Finset.empty_mem_powerset _⟩
  obtain ⟨S₀, _, hmin⟩ := Finset.exists_min_image _ f hne
  refine ⟨S₀, ?_⟩
  calc f S₀ = prodExpect p (fun _ ↦ f S₀) := (prodExpect_const p (f S₀)).symm
    _ ≤ prodExpect p f := prodExpect_mono hp fun S ↦
        hmin S (Finset.mem_powerset.mpr (Finset.subset_univ S))

lemma prodExpect_indicator_subset_disjoint (p : E → ℝ) {A B : Finset E} (hAB : Disjoint A B) :
    prodExpect p (fun S ↦ if A ⊆ S ∧ Disjoint B S then (1 : ℝ) else 0) =
      (∏ e ∈ A, p e) * (∏ e ∈ B, (1 - p e)) := by
  let g : E → ℝ := fun e ↦ if e ∈ B then 0 else p e
  let h : E → ℝ := fun e ↦ if e ∈ A then 0 else 1 - p e
  have h1 : prodExpect p (fun S ↦ if A ⊆ S ∧ Disjoint B S then (1 : ℝ) else 0) =
      ∑ S ∈ (Finset.univ : Finset E).powerset, (∏ e ∈ S, g e) * (∏ e ∈ Finset.univ \ S, h e) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    dsimp only
    by_cases hS : A ⊆ S ∧ Disjoint B S
    · rw [ite_eq_left hS, mul_one]
      unfold prodWeight
      congr 1
      · refine Finset.prod_congr rfl fun e he ↦ ?_
        have heB : e ∉ B := Finset.disjoint_right.mp hS.2 he
        simp [g, heB]
      · refine Finset.prod_congr rfl fun e he ↦ ?_
        have heS : e ∉ S := (Finset.mem_sdiff.mp he).2
        have heA : e ∉ A := fun ha ↦ heS (hS.1 ha)
        simp [h, heA]
    · rw [ite_eq_right hS, mul_zero]
      rw [not_and_or] at hS
      rcases hS with hA | hB
      · rw [Finset.not_subset] at hA
        obtain ⟨e, heA, heS⟩ := hA
        have heDiff : e ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heS⟩
        have hzero : ∏ x ∈ Finset.univ \ S, h x = 0 :=
          Finset.prod_eq_zero heDiff (by simp [h, heA])
        rw [hzero, mul_zero]
      · rw [Finset.not_disjoint_iff] at hB
        obtain ⟨e, heB, heS⟩ := hB
        have hzero : ∏ x ∈ S, g x = 0 :=
          Finset.prod_eq_zero heS (by simp [g, heB])
        rw [hzero, zero_mul]
  rw [h1, ← Finset.prod_add]
  have h2 : ∏ e : E, (g e + h e) =
      (∏ e ∈ A, (g e + h e)) * (∏ e ∈ B, (g e + h e)) *
        (∏ e ∈ Finset.univ \ (A ∪ B), (g e + h e)) := by
    rw [← Finset.prod_union hAB]
    have hdisj : Disjoint (A ∪ B) (Finset.univ \ (A ∪ B)) := disjoint_sdiff_self_right
    rw [← Finset.prod_union hdisj]
    have hunion : (A ∪ B) ∪ (Finset.univ \ (A ∪ B)) = (Finset.univ : Finset E) :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [hunion]
  rw [h2]
  have hA : ∏ e ∈ A, (g e + h e) = ∏ e ∈ A, p e := by
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have heB : e ∉ B := Finset.disjoint_left.mp hAB he
    simp [g, h, he, heB]
  have hB : ∏ e ∈ B, (g e + h e) = ∏ e ∈ B, (1 - p e) := by
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have heA : e ∉ A := Finset.disjoint_right.mp hAB he
    simp [g, h, he, heA]
  have hC : ∏ e ∈ Finset.univ \ (A ∪ B), (g e + h e) = 1 := by
    refine Finset.prod_eq_one fun e he ↦ ?_
    have hnot : e ∉ A ∪ B := (Finset.mem_sdiff.mp he).2
    rw [Finset.mem_union, not_or] at hnot
    simp [g, h, hnot.1, hnot.2]
  rw [hA, hB, hC, mul_one]

lemma prodExpect_indicator_mem (p : E → ℝ) (e : E) :
    prodExpect p (fun S ↦ if e ∈ S then (1 : ℝ) else 0) = p e := by
  have h := prodExpect_indicator_subset_disjoint p (A := {e}) (B := ∅)
    (Finset.disjoint_empty_right _)
  simp only [Finset.singleton_subset_iff, Finset.disjoint_empty_left, and_true,
    Finset.prod_singleton, Finset.prod_empty, mul_one] at h
  exact h

lemma prodExpect_indicator_pair (p : E → ℝ) {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    prodExpect p (fun S ↦ if e₁ ∈ S ∧ e₂ ∈ S then (1 : ℝ) else 0) = p e₁ * p e₂ := by
  have h := prodExpect_indicator_subset_disjoint p (A := {e₁, e₂}) (B := ∅)
    (Finset.disjoint_empty_right _)
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.disjoint_empty_left,
    and_true, Finset.prod_pair hne, Finset.prod_empty, mul_one] at h
  exact h

lemma prodExpect_indicator_disjoint (p : E → ℝ) (A : Finset E) :
    prodExpect p (fun S ↦ if Disjoint A S then (1 : ℝ) else 0) = ∏ e ∈ A, (1 - p e) := by
  have h := prodExpect_indicator_subset_disjoint p (A := ∅) (B := A)
    (Finset.disjoint_empty_left _)
  simp only [Finset.empty_subset, true_and, Finset.prod_empty, one_mul] at h
  exact h

lemma prodExpect_exp_sum (p : E → ℝ) (g : E → ℝ) :
    prodExpect p (fun S ↦ Real.exp (∑ e ∈ S, g e)) =
      ∏ e : E, (p e * Real.exp (g e) + (1 - p e)) := by
  unfold prodExpect prodWeight
  have h1 : ∑ S ∈ (Finset.univ : Finset E).powerset,
      (∏ e ∈ S, p e) * (∏ e ∈ Finset.univ \ S, (1 - p e)) * Real.exp (∑ e ∈ S, g e) =
      ∑ S ∈ (Finset.univ : Finset E).powerset,
      (∏ e ∈ S, (p e * Real.exp (g e))) * (∏ e ∈ Finset.univ \ S, (1 - p e)) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Real.exp_sum, Finset.prod_mul_distrib]
    ring
  rw [h1, ← Finset.prod_add]

lemma prodExpect_card (p : E → ℝ) :
    prodExpect p (fun S ↦ (S.card : ℝ)) = ∑ e : E, p e := by
  have h : (fun S : Finset E ↦ (S.card : ℝ)) =
      fun S ↦ ∑ e : E, if e ∈ S then (1 : ℝ) else 0 := by
    ext S
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  rw [h, prodExpect_sum]
  refine Finset.sum_congr rfl fun e _ ↦ prodExpect_indicator_mem p e

lemma prodExpect_card_dev_sq (p : E → ℝ) :
    prodExpect p (fun S ↦ ((S.card : ℝ) - ∑ e : E, p e) ^ 2) =
      ∑ e : E, p e * (1 - p e) := by
  have hexpand : (fun S : Finset E ↦ ((S.card : ℝ) - ∑ e : E, p e) ^ 2) =
      fun S ↦ ∑ e : E, ∑ f : E,
        ((if e ∈ S then (1 : ℝ) else 0) - p e) * ((if f ∈ S then (1 : ℝ) else 0) - p f) := by
    ext S
    have hcard : (S.card : ℝ) = ∑ e : E, if e ∈ S then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [hcard, ← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
  rw [hexpand, prodExpect_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [prodExpect_sum]
  rw [Finset.sum_eq_single e]
  · have hdiag : (fun S : Finset E ↦
        ((if e ∈ S then (1 : ℝ) else 0) - p e) * ((if e ∈ S then (1 : ℝ) else 0) - p e)) =
        fun S ↦ (1 - 2 * p e) * (if e ∈ S then (1 : ℝ) else 0) + (p e) ^ 2 := by
      ext S
      by_cases he : e ∈ S <;> simp [he] <;> ring
    rw [hdiag, prodExpect_add, prodExpect_mul_left, prodExpect_indicator_mem, prodExpect_const]
    ring
  · intro f _ hfe
    have hoff : (fun S : Finset E ↦
        ((if e ∈ S then (1 : ℝ) else 0) - p e) * ((if f ∈ S then (1 : ℝ) else 0) - p f)) =
        fun S ↦ (if e ∈ S ∧ f ∈ S then (1 : ℝ) else 0)
          - p f * (if e ∈ S then (1 : ℝ) else 0)
          - p e * (if f ∈ S then (1 : ℝ) else 0)
          + p e * p f := by
      ext S
      by_cases he : e ∈ S <;> by_cases hf : f ∈ S <;> simp [he, hf] <;> ring
    rw [hoff, prodExpect_add, prodExpect_sub, prodExpect_sub,
      prodExpect_indicator_pair p hfe.symm, prodExpect_mul_left, prodExpect_mul_left,
      prodExpect_indicator_mem, prodExpect_indicator_mem, prodExpect_const]
    ring
  · intro hne
    exact absurd (Finset.mem_univ e) hne

end ProdExpect

section ElementaryExp

private lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

private lemma exp_neg_sub_two_sq_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - 2 * x ^ 2) ≤ 1 - x := by
  have h1 : 1 + (x + 2 * x ^ 2) ≤ Real.exp (x + 2 * x ^ 2) := by
    have := Real.add_one_le_exp (x + 2 * x ^ 2)
    linarith
  have h2 : 1 ≤ (1 - x) * (1 + (x + 2 * x ^ 2)) := by nlinarith
  have h3 : 1 ≤ (1 - x) * Real.exp (x + 2 * x ^ 2) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hpos : 0 < Real.exp (x + 2 * x ^ 2) := Real.exp_pos _
  have h5 : Real.exp (-x - 2 * x ^ 2) * Real.exp (x + 2 * x ^ 2) = 1 := by
    rw [← Real.exp_add]
    have : (-x - 2 * x ^ 2) + (x + 2 * x ^ 2) = 0 := by ring
    rw [this, Real.exp_zero]
  nlinarith

private lemma exp_neg_two_mul_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  calc Real.exp (-2 * x) ≤ Real.exp (-x - 2 * x ^ 2) := by
        apply Real.exp_le_exp.mpr; nlinarith
    _ ≤ 1 - x := exp_neg_sub_two_sq_le x hx0 hx1

private lemma exp_le_one_add_two_mul (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := one_sub_le_exp_neg x
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have hpos : 0 < 1 - x := by linarith
  nlinarith

private lemma exp_sub_exp_le_abs_of_nonpos {a b : ℝ} (ha : a ≤ 0) :
    Real.exp a - Real.exp b ≤ |a - b| := by
  by_cases hab : a ≤ b
  · have : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
    linarith [abs_nonneg (a - b)]
  · push Not at hab
    have h1 : Real.exp a ≤ 1 := Real.exp_le_one_iff.mpr ha
    have h2 : 1 - (a - b) ≤ Real.exp (b - a) := by
      have := Real.add_one_le_exp (b - a)
      linarith
    have h3 : Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    have h4 : 0 ≤ 1 - Real.exp (b - a) := by
      have : Real.exp (b - a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have h5 : Real.exp a - Real.exp b ≤ 1 - Real.exp (b - a) := by
      rw [h3]
      nlinarith
    have h6 : 1 - Real.exp (b - a) ≤ a - b := by linarith
    have h7 : a - b ≤ |a - b| := le_abs_self _
    linarith

private lemma prod_one_sub_le_exp_neg_sum {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, p i ≤ 1) :
    ∏ i ∈ s, (1 - p i) ≤ Real.exp (-∑ i ∈ s, p i) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i hi ↦ sub_nonneg.mpr (hp i hi)) fun i _ ↦
    one_sub_le_exp_neg (p i)

private lemma exp_neg_two_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1 / 2) :
    Real.exp (-2 * ∑ i ∈ s, p i) ≤ ∏ i ∈ s, (1 - p i) := by
  have h : -2 * ∑ i ∈ s, p i = ∑ i ∈ s, (-2 * p i) := by rw [Finset.mul_sum]
  rw [h, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) fun i hi ↦
    exp_neg_two_mul_le (p i) (hp i hi).1 (hp i hi).2

private lemma exp_neg_sum_sub_two_sq_le_prod_one_sub {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1 / 2) :
    Real.exp (-∑ i ∈ s, p i - 2 * ∑ i ∈ s, p i ^ 2) ≤ ∏ i ∈ s, (1 - p i) := by
  have h : -∑ i ∈ s, p i - 2 * ∑ i ∈ s, p i ^ 2 = ∑ i ∈ s, (-p i - 2 * p i ^ 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [h, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) fun i hi ↦
    exp_neg_sub_two_sq_le (p i) (hp i hi).1 (hp i hi).2

end ElementaryExp

section WHypergraph

/-- A weighted `r`-uniform hypergraph on vertex type `V` and edge index type `E`. -/
structure WHypergraph (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (r : ℕ) where
  verts : E → Finset V
  uniform : ∀ e, (verts e).card = r
  weight : E → ℝ
  weight_nonneg : ∀ e, 0 ≤ weight e

/-- Weighted degree of vertex `v` in `H`. -/
def WHypergraph.wdeg {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {r : ℕ}
    (H : WHypergraph V E r) (v : V) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e ↦ v ∈ H.verts e), H.weight e

/-- Weighted codegree of vertices `u` and `v` in `H`. -/
def WHypergraph.wcodeg {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {r : ℕ}
    (H : WHypergraph V E r) (u v : V) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e ↦ u ∈ H.verts e ∧ v ∈ H.verts e), H.weight e

section WHypergraphLemmas

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {r : ℕ}

lemma WHypergraph.wdeg_nonneg (H : WHypergraph V E r) (v : V) : 0 ≤ H.wdeg v :=
  Finset.sum_nonneg fun e _ ↦ H.weight_nonneg e

lemma WHypergraph.wcodeg_nonneg (H : WHypergraph V E r) (u v : V) : 0 ≤ H.wcodeg u v :=
  Finset.sum_nonneg fun e _ ↦ H.weight_nonneg e

lemma WHypergraph.wcodeg_comm (H : WHypergraph V E r) (u v : V) : H.wcodeg u v = H.wcodeg v u := by
  unfold WHypergraph.wcodeg
  congr 1
  ext e
  simp [and_comm]

lemma WHypergraph.sum_wdeg (H : WHypergraph V E r) :
    ∑ v : V, H.wdeg v = (r : ℝ) * ∑ e : E, H.weight e := by
  unfold WHypergraph.wdeg
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h1 : (∑ v : V, if v ∈ H.verts e then H.weight e else 0) =
      ∑ v ∈ H.verts e, H.weight e := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp
  rw [h1, Finset.sum_const, nsmul_eq_mul, H.uniform e]

lemma WHypergraph.sum_wcodeg_erase (H : WHypergraph V E r) (v : V) :
    ∑ u ∈ Finset.univ.erase v, H.wcodeg u v = ((r - 1 : ℕ) : ℝ) * H.wdeg v := by
  unfold WHypergraph.wcodeg WHypergraph.wdeg
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hv : v ∈ H.verts e
  · rw [ite_eq_left hv]
    have h1 : (∑ u ∈ Finset.univ.erase v, if u ∈ H.verts e ∧ v ∈ H.verts e then H.weight e else 0) =
        ∑ u ∈ (H.verts e).erase v, H.weight e := by
      rw [← Finset.sum_filter]
      congr 1
      ext u
      simp [hv]
    rw [h1, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hv, H.uniform e]
  · rw [ite_eq_right hv, mul_zero]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp [hv]

lemma WHypergraph.one_div_card_le_of_hyp (H : WHypergraph V E r) (hr : 2 ≤ r)
    {D δ σ : ℝ} (hD : 0 < D) (hN : 0 < Fintype.card V) (hδ : δ ≤ 1 / 2)
    (hI2 : ∑ v : V, |H.wdeg v - D| ≤ δ * (Fintype.card V : ℝ) * D)
    (hI3a : ∀ u v : V, u ≠ v → H.wcodeg u v ≤ σ * D) :
    1 / (Fintype.card V : ℝ) ≤ 2 * σ := by
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hN
  have hND : (0 : ℝ) < (Fintype.card V : ℝ) * D := mul_pos hNpos hD
  have hsum_deg : (1 - δ) * (Fintype.card V : ℝ) * D ≤ ∑ v : V, H.wdeg v := by
    have h1 : ∑ v : V, (D - H.wdeg v) ≤ ∑ v : V, |H.wdeg v - D| := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have := neg_le_abs (H.wdeg v - D)
      linarith
    have h2 : ∑ v : V, (D - H.wdeg v) = (Fintype.card V : ℝ) * D - ∑ v : V, H.wdeg v := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hsum_deg_half : (1 / 2 : ℝ) * ((Fintype.card V : ℝ) * D) ≤ ∑ v : V, H.wdeg v := by
    have : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
    have hmul := mul_le_mul_of_nonneg_right this hND.le
    linarith
  have hσD : 0 ≤ σ * D := by
    by_cases h1 : 2 ≤ Fintype.card V
    · obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card h1
      exact (H.wcodeg_nonneg u v).trans (hI3a u v huv)
    · have hcard1 : Fintype.card V = 1 := by omega
      exfalso
      have hdeg0 : ∑ v : V, H.wdeg v = 0 := by
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have hzero : ((r - 1 : ℕ) : ℝ) * H.wdeg v = 0 := by
          rw [← H.sum_wcodeg_erase]
          have hempty : (Finset.univ : Finset V).erase v = ∅ := by
            rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ v),
              Finset.card_univ, hcard1]
          rw [hempty, Finset.sum_empty]
        have hr1 : ((r - 1 : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (show r - 1 ≠ 0 by omega)
        exact (mul_eq_zero.mp hzero).resolve_left hr1
      linarith
  have hsum_codeg : ((r - 1 : ℕ) : ℝ) * ∑ v : V, H.wdeg v ≤
      (Fintype.card V : ℝ) * (Fintype.card V : ℝ) * σ * D := by
    rw [Finset.mul_sum]
    calc ∑ v : V, ((r - 1 : ℕ) : ℝ) * H.wdeg v
        = ∑ v : V, ∑ u ∈ Finset.univ.erase v, H.wcodeg u v := by
          refine Finset.sum_congr rfl fun v _ ↦ (H.sum_wcodeg_erase v).symm
      _ ≤ ∑ v : V, ∑ u ∈ Finset.univ.erase v, (σ * D) := by
          refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u hu ↦ ?_
          exact hI3a u v (Finset.ne_of_mem_erase hu)
      _ ≤ ∑ _v : V, (Fintype.card V : ℝ) * (σ * D) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.erase v).card : ℝ) ≤ (Fintype.card V : ℝ) := by
            exact_mod_cast (Finset.card_le_card (Finset.erase_subset v Finset.univ)).trans_eq
              Finset.card_univ
          exact mul_le_mul_of_nonneg_right hcard hσD
      _ = (Fintype.card V : ℝ) * (Fintype.card V : ℝ) * σ * D := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hr1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ r - 1 by omega)
  have hsum_nn : 0 ≤ ∑ v : V, H.wdeg v := Finset.sum_nonneg fun v _ ↦ H.wdeg_nonneg v
  have h1 : (1 / 2 : ℝ) * ((Fintype.card V : ℝ) * D) ≤
      (Fintype.card V : ℝ) * σ * ((Fintype.card V : ℝ) * D) := by
    have hmul : ∑ v : V, H.wdeg v ≤ ((r - 1 : ℕ) : ℝ) * ∑ v : V, H.wdeg v :=
      le_mul_of_one_le_left hsum_nn hr1
    linarith
  have h2 : (1 / 2 : ℝ) ≤ (Fintype.card V : ℝ) * σ :=
    le_of_mul_le_mul_right h1 hND
  rw [div_le_iff₀ hNpos]
  linarith

end WHypergraphLemmas

/-- Special case `r = 1` of the weighted Rödl nibble theorem. -/
private lemma weighted_rodl_nibble_one (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ δ₀ > 0, ∃ σ₀ > 0,
      ∀ (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (H : WHypergraph V E 1) (D : ℝ),
        0 < D →
        (∀ v, H.wdeg v ≤ (1 + δ₀) * D) →
        (∑ v : V, |H.wdeg v - D| ≤ δ₀ * (Fintype.card V : ℝ) * D) →
        (∀ u v : V, u ≠ v → H.wcodeg u v ≤ σ₀ * D) →
        (∀ e : E, H.weight e ≤ σ₀ * D) →
        ∃ M : Finset E,
          (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint (H.verts e₁) (H.verts e₂)) ∧
          (1 - ζ) * (Fintype.card V : ℝ) / (1 : ℝ) ≤ (M.card : ℝ) := by
  refine ⟨min ζ 1, lt_min hζ one_pos, 1, one_pos, ?_⟩
  intro V E _ _ _ _ H D hD _ hI2 _ _
  classical
  let posV : Finset V := Finset.univ.filter (fun v ↦ 0 < H.wdeg v)
  have hpick : ∀ v ∈ posV, ∃ e : E, v ∈ H.verts e := by
    intro v hv
    have hpos : 0 < H.wdeg v := (Finset.mem_filter.mp hv).2
    by_contra hnone
    push Not at hnone
    have hzero : H.wdeg v = 0 := by
      unfold WHypergraph.wdeg
      refine Finset.sum_eq_zero fun e he ↦ ?_
      exact absurd (Finset.mem_filter.mp he).2 (hnone e)
    linarith
  let pick : {v // v ∈ posV} → E := fun v ↦ (hpick v.1 v.2).choose
  let M : Finset E := posV.attach.image pick
  have hverts : ∀ v : {v // v ∈ posV}, H.verts (pick v) = {v.1} := by
    intro v
    have hmem : v.1 ∈ H.verts (pick v) := (hpick v.1 v.2).choose_spec
    exact (Finset.card_eq_one.mp (H.uniform _)).elim fun w hw ↦ by
      rw [hw] at hmem ⊢
      rw [Finset.mem_singleton.mp hmem]
  have hinj : Function.Injective pick := by
    intro v₁ v₂ heq
    have h1 := hverts v₁
    have h2 := hverts v₂
    rw [heq] at h1
    have : ({v₁.1} : Finset V) = {v₂.1} := h1.symm.trans h2
    exact Subtype.ext (Finset.singleton_injective this)
  refine ⟨M, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hne
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp he₂
    rw [hverts v₁, hverts v₂, Finset.disjoint_singleton]
    intro heqv
    apply hne
    have : v₁ = v₂ := Subtype.ext heqv
    rw [this]
  · have hMcard : M.card = posV.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    have hzeroV : ((Finset.univ \ posV).card : ℝ) * D ≤ ∑ v : V, |H.wdeg v - D| := by
      calc ((Finset.univ \ posV).card : ℝ) * D
          = ∑ v ∈ Finset.univ \ posV, |H.wdeg v - D| := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hnot : ¬ 0 < H.wdeg v := by
              have hmem := (Finset.mem_sdiff.mp hv).2
              simpa [posV] using hmem
            have h0 : H.wdeg v = 0 := le_antisymm (not_lt.mp hnot) (H.wdeg_nonneg v)
            rw [h0, zero_sub, abs_neg, abs_of_pos hD]
        _ ≤ ∑ v : V, |H.wdeg v - D| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
    have hcard_split : (posV.card : ℝ) + ((Finset.univ \ posV).card : ℝ) =
        (Fintype.card V : ℝ) := by
      exact_mod_cast (Finset.card_add_card_compl posV).trans (by simp)
    have hcompl : ((Finset.univ \ posV).card : ℝ) ≤ min ζ 1 * (Fintype.card V : ℝ) := by
      nlinarith
    have hmin_le : min ζ 1 ≤ ζ := min_le_left _ _
    have hN_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    rw [hMcard, div_one]
    nlinarith

end WHypergraph

section NibbleHelpers

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {r : ℕ}

private def star (H : WHypergraph V E r) (v : V) : Finset E :=
  Finset.univ.filter (fun e ↦ v ∈ H.verts e)

private def nbrs (H : WHypergraph V E r) (e : E) : Finset E :=
  Finset.univ.filter (fun f ↦ ¬ Disjoint (H.verts e) (H.verts f))

private def survVerts (H : WHypergraph V E r) (S : Finset E) : Finset V :=
  Finset.univ.filter (fun v ↦ Disjoint (star H v) S)

private def survInd (H : WHypergraph V E r) (v : V) (S : Finset E) : ℝ :=
  if Disjoint (star H v) S then 1 else 0

private def edgeSurvInd (H : WHypergraph V E r) (e : E) (S : Finset E) : ℝ :=
  if Disjoint (nbrs H e) S then 1 else 0

private def resDeg (H : WHypergraph V E r) (S : Finset E) (v : V) : ℝ :=
  ∑ e ∈ star H v, H.weight e * edgeSurvInd H e S

private def isolated (H : WHypergraph V E r) (S : Finset E) : Finset E :=
  S.filter (fun e ↦ ∀ f ∈ S, f ≠ e → Disjoint (H.verts e) (H.verts f))

private def conflicts (H : WHypergraph V E r) (S : Finset E) : ℝ :=
  ∑ e : E, ∑ f ∈ Finset.univ.filter (fun f ↦ f ≠ e ∧ ¬ Disjoint (H.verts e) (H.verts f)),
    if e ∈ S ∧ f ∈ S then (1 : ℝ) else 0

private lemma star_subset_nbrs (H : WHypergraph V E r) {v : V} {e : E} (hv : v ∈ H.verts e) :
    star H v ⊆ nbrs H e := by
  intro f hf
  simp only [star, nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
  exact Finset.not_disjoint_iff.mpr ⟨v, hv, hf⟩

private lemma mem_survVerts_iff (H : WHypergraph V E r) (S : Finset E) (v : V) :
    v ∈ survVerts H S ↔ Disjoint (star H v) S := by
  simp [survVerts]

private lemma verts_subset_survVerts_iff (H : WHypergraph V E r) (S : Finset E) (e : E) :
    H.verts e ⊆ survVerts H S ↔ Disjoint (nbrs H e) S := by
  constructor
  · intro hsub
    rw [Finset.disjoint_left]
    intro f hf hfS
    simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨v, hve, hvf⟩ := Finset.not_disjoint_iff.mp hf
    have hv : v ∈ survVerts H S := hsub hve
    rw [mem_survVerts_iff, Finset.disjoint_left] at hv
    exact hv (by simp [star, hvf]) hfS
  · intro hdisj v hve
    rw [mem_survVerts_iff]
    exact Finset.disjoint_of_subset_left (star_subset_nbrs H hve) hdisj

private lemma isolated_pairwise_disjoint (H : WHypergraph V E r) (S : Finset E) :
    ∀ e₁ ∈ isolated H S, ∀ e₂ ∈ isolated H S, e₁ ≠ e₂ → Disjoint (H.verts e₁) (H.verts e₂) := by
  intro e₁ he₁ e₂ he₂ hne
  rw [isolated, Finset.mem_filter] at he₁ he₂
  exact he₁.2 e₂ he₂.1 hne.symm

private lemma isolated_disjoint_survVerts (H : WHypergraph V E r) (S : Finset E)
    {e : E} (he : e ∈ isolated H S) :
    Disjoint (H.verts e) (survVerts H S) := by
  have heS : e ∈ S := (Finset.mem_filter.mp he).1
  rw [Finset.disjoint_left]
  intro v hve hv
  rw [mem_survVerts_iff, Finset.disjoint_left] at hv
  exact hv (by simp [star, hve]) heS

private lemma conflicts_nonneg (H : WHypergraph V E r) (S : Finset E) :
    0 ≤ conflicts H S := by
  unfold conflicts
  refine Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun f _ ↦ ?_
  split_ifs <;> norm_num

private lemma card_isolated_ge (H : WHypergraph V E r) (S : Finset E) :
    (S.card : ℝ) - conflicts H S ≤ ((isolated H S).card : ℝ) := by
  have hsub : isolated H S ⊆ S := Finset.filter_subset _ S
  have hsdiff : ((S \ isolated H S).card : ℝ) ≤ conflicts H S := by
    have h1 : ((S \ isolated H S).card : ℝ) =
        ∑ e ∈ S \ isolated H S, (1 : ℝ) := by simp
    rw [h1]
    calc ∑ e ∈ S \ isolated H S, (1 : ℝ)
        ≤ ∑ e ∈ S \ isolated H S,
            ∑ f ∈ Finset.univ.filter (fun f ↦ f ≠ e ∧ ¬ Disjoint (H.verts e) (H.verts f)),
              if e ∈ S ∧ f ∈ S then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          rw [Finset.mem_sdiff, isolated, Finset.mem_filter, not_and] at he
          have heS : e ∈ S := he.1
          have hnot : ¬ ∀ f ∈ S, f ≠ e → Disjoint (H.verts e) (H.verts f) := he.2 heS
          push Not at hnot
          obtain ⟨f, hfS, hfe, hnd⟩ := hnot
          have hfmem : f ∈ Finset.univ.filter
              (fun f ↦ f ≠ e ∧ ¬ Disjoint (H.verts e) (H.verts f)) := by
            simp [hfe, hnd]
          calc (1 : ℝ) = (if e ∈ S ∧ f ∈ S then (1 : ℝ) else 0) := by simp [heS, hfS]
            _ ≤ ∑ g ∈ Finset.univ.filter
                (fun f ↦ f ≠ e ∧ ¬ Disjoint (H.verts e) (H.verts f)),
                if e ∈ S ∧ g ∈ S then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun g ↦ if e ∈ S ∧ g ∈ S then (1 : ℝ) else 0)
                  (fun g _ ↦ by split_ifs <;> norm_num) hfmem
      _ ≤ conflicts H S := by
          unfold conflicts
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ ?_
          exact Finset.sum_nonneg fun f _ ↦ by split_ifs <;> norm_num
  have hcard : ((S \ isolated H S).card : ℝ) + ((isolated H S).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  linarith

private lemma prodExpect_conflicts_le (H : WHypergraph V E r)
    {D ε δ : ℝ} (hD : 0 < D) (hε : 0 ≤ ε)
    (hI1 : ∀ v, H.wdeg v ≤ (1 + δ) * D) :
    let p : E → ℝ := fun e ↦ ε * H.weight e / D
    prodExpect p (conflicts H) ≤ (r : ℝ) * ε * (1 + δ) * ∑ e : E, p e := by
  intro p
  have hp_nn : ∀ e, 0 ≤ p e := fun e ↦ div_nonneg (mul_nonneg hε (H.weight_nonneg e)) hD.le
  unfold conflicts
  rw [prodExpect_sum]
  calc ∑ e : E, prodExpect p (fun S ↦
        ∑ f ∈ Finset.univ.filter (fun f ↦ f ≠ e ∧ ¬ Disjoint (H.verts e) (H.verts f)),
          if e ∈ S ∧ f ∈ S then (1 : ℝ) else 0)
      = ∑ e : E, ∑ f ∈ Finset.univ.filter (fun f ↦ f ≠ e ∧ ¬ Disjoint (H.verts e) (H.verts f)),
          p e * p f := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [prodExpect_sum]
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        have hfe : f ≠ e := (Finset.mem_filter.mp hf).2.1
        exact prodExpect_indicator_pair p hfe.symm
    _ ≤ ∑ e : E, p e * ((r : ℝ) * ε * (1 + δ)) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hp_nn e)
        calc ∑ f ∈ Finset.univ.filter (fun f ↦ f ≠ e ∧ ¬ Disjoint (H.verts e) (H.verts f)), p f
            ≤ ∑ f ∈ nbrs H e, p f := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun f _ _ ↦ hp_nn f)
              intro f hf
              simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
              exact hf.2
          _ ≤ ∑ v ∈ H.verts e, ∑ f ∈ star H v, p f := by
              have h1 : ∑ f ∈ nbrs H e, p f ≤
                  ∑ f ∈ nbrs H e, ∑ v ∈ H.verts e, if v ∈ H.verts f then p f else 0 := by
                refine Finset.sum_le_sum fun f hf ↦ ?_
                have hnd : ¬ Disjoint (H.verts e) (H.verts f) := (Finset.mem_filter.mp hf).2
                obtain ⟨v, hve, hvf⟩ := Finset.not_disjoint_iff.mp hnd
                calc p f = (if v ∈ H.verts f then p f else 0) := by simp [hvf]
                  _ ≤ ∑ u ∈ H.verts e, if u ∈ H.verts f then p f else 0 :=
                      Finset.single_le_sum (f := fun u ↦ if u ∈ H.verts f then p f else 0)
                        (fun u _ ↦ by split_ifs <;> [exact hp_nn f; exact le_rfl]) hve
              calc ∑ f ∈ nbrs H e, p f
                  ≤ ∑ f ∈ nbrs H e, ∑ v ∈ H.verts e, if v ∈ H.verts f then p f else 0 := h1
                _ ≤ ∑ f : E, ∑ v ∈ H.verts e, if v ∈ H.verts f then p f else 0 := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ ↦ ?_
                    exact Finset.sum_nonneg fun u _ ↦ by split_ifs <;> [exact hp_nn f; exact le_rfl]
                _ = ∑ v ∈ H.verts e, ∑ f ∈ star H v, p f := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun v _ ↦ ?_
                    rw [star, Finset.sum_filter]
          _ ≤ ∑ _v ∈ H.verts e, (ε * (1 + δ)) := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              have hstar : ∑ f ∈ star H v, p f = ε * H.wdeg v / D := by
                simp only [p, WHypergraph.wdeg, star, ← Finset.sum_div, ← Finset.mul_sum]
              rw [hstar, div_le_iff₀ hD]
              have := hI1 v
              nlinarith
          _ = (r : ℝ) * ε * (1 + δ) := by
              rw [Finset.sum_const, H.uniform e, nsmul_eq_mul]; ring
    _ = (r : ℝ) * ε * (1 + δ) * ∑ e : E, p e := by
        rw [← Finset.sum_mul]; ring

private lemma prodExpect_survInd (H : WHypergraph V E r) (p : E → ℝ) (v : V) :
    prodExpect p (survInd H v) = ∏ e ∈ star H v, (1 - p e) :=
  prodExpect_indicator_disjoint p (star H v)

private lemma prodExpect_survInd_mul (H : WHypergraph V E r) (p : E → ℝ) (u v : V) :
    prodExpect p (fun S ↦ survInd H u S * survInd H v S) =
      ∏ e ∈ star H u ∪ star H v, (1 - p e) := by
  have h : (fun S : Finset E ↦ survInd H u S * survInd H v S) =
      fun S ↦ if Disjoint (star H u ∪ star H v) S then (1 : ℝ) else 0 := by
    ext S
    unfold survInd
    by_cases hu : Disjoint (star H u) S <;> by_cases hv : Disjoint (star H v) S <;>
      simp [Finset.disjoint_union_left, hu, hv]
  rw [h]
  exact prodExpect_indicator_disjoint p (star H u ∪ star H v)

private lemma prodExpect_survVerts_dev_sq_le (H : WHypergraph V E r) (hr : 2 ≤ r)
    {D ε δ σ : ℝ} (hD : 0 < D) (hN : 0 < Fintype.card V)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (16 * (r : ℝ)))
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1 / 4)
    (hI1 : ∀ v, H.wdeg v ≤ (1 + δ) * D)
    (hI2 : ∑ v : V, |H.wdeg v - D| ≤ δ * (Fintype.card V : ℝ) * D)
    (hI3a : ∀ u v : V, u ≠ v → H.wcodeg u v ≤ σ * D)
    (hI3b : ∀ e : E, H.weight e ≤ σ * D) :
    let p : E → ℝ := fun e ↦ ε * H.weight e / D
    let q : ℝ := Real.exp (-ε)
    prodExpect p (fun S ↦ ((survVerts H S).card - q * (Fintype.card V : ℝ)) ^ 2) ≤
      (6 * σ + (δ + 2 * σ) ^ 2) * (Fintype.card V : ℝ) ^ 2 := by
  intro p q
  have hε_small : ε ≤ 1 / 16 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have : 16 ≤ 16 * (r : ℝ) := by nlinarith
    exact hε_le.trans (one_div_le_one_div_of_le (by norm_num) this)
  have hp_max : ∀ e, p e ≤ ε * σ := fun e ↦ by
    rw [div_le_iff₀ hD]
    have h1 := mul_le_mul_of_nonneg_left (hI3b e) hε_pos.le
    linarith
  have hp_bounds : ∀ e, 0 ≤ p e ∧ p e ≤ 1 / 2 := fun e ↦
    ⟨div_nonneg (mul_nonneg hε_pos.le (H.weight_nonneg e)) hD.le,
      (hp_max e).trans (by nlinarith)⟩
  have hp01 : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := fun e ↦ ⟨(hp_bounds e).1, (hp_bounds e).2.trans (by norm_num)⟩
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hN
  have hN_inv : 1 / (Fintype.card V : ℝ) ≤ 2 * σ :=
    H.one_div_card_le_of_hyp hr hD hN (by linarith) hI2 hI3a
  have hN_le : (Fintype.card V : ℝ) ≤ 2 * σ * (Fintype.card V : ℝ) ^ 2 := by
    rw [div_le_iff₀ hNpos] at hN_inv
    nlinarith
  have hIv_abs : ∀ v : V, |prodExpect p (survInd H v) - q| ≤
      (ε / D) * |H.wdeg v - D| + 2 * σ := by
    intro v
    rw [prodExpect_survInd]
    let sv : ℝ := ∑ e ∈ star H v, p e
    have hsv_eq : sv = (ε / D) * H.wdeg v := by
      simp only [sv, p, WHypergraph.wdeg, star, ← Finset.sum_div, ← Finset.mul_sum]
      ring
    have hsv_nn : 0 ≤ sv := Finset.sum_nonneg fun e _ ↦ (hp_bounds e).1
    have hsv_le : sv ≤ ε * (1 + δ) := by
      rw [hsv_eq, div_mul_eq_mul_div, div_le_iff₀ hD]
      have := mul_le_mul_of_nonneg_left (hI1 v) hε_pos.le
      linarith
    have hsq_sum : ∑ e ∈ star H v, p e ^ 2 ≤ σ := by
      have h1 : ε * (ε * (1 + δ)) ≤ 1 := by nlinarith
      calc ∑ e ∈ star H v, p e ^ 2
          = ∑ e ∈ star H v, p e * p e := by simp only [sq]
        _ ≤ ∑ e ∈ star H v, (ε * σ) * p e :=
            Finset.sum_le_sum fun e _ ↦
              mul_le_mul_of_nonneg_right (hp_max e) (hp_bounds e).1
        _ = (ε * σ) * sv := by rw [← Finset.mul_sum]
        _ ≤ (ε * σ) * (ε * (1 + δ)) :=
            mul_le_mul_of_nonneg_left hsv_le (mul_nonneg hε_pos.le hσ_pos.le)
        _ = σ * (ε * (ε * (1 + δ))) := by ring
        _ ≤ σ * 1 := mul_le_mul_of_nonneg_left h1 hσ_pos.le
        _ = σ := mul_one σ
    have hupper : ∏ e ∈ star H v, (1 - p e) ≤ Real.exp (-sv) :=
      prod_one_sub_le_exp_neg_sum (star H v) fun e _ ↦ (hp01 e).2
    have hlower : Real.exp (-sv - 2 * σ) ≤ ∏ e ∈ star H v, (1 - p e) := by
      calc Real.exp (-sv - 2 * σ)
          ≤ Real.exp (-sv - 2 * ∑ e ∈ star H v, p e ^ 2) := by
            apply Real.exp_le_exp.mpr; linarith
        _ ≤ ∏ e ∈ star H v, (1 - p e) :=
            exp_neg_sum_sub_two_sq_le_prod_one_sub (star H v) fun e _ ↦ hp_bounds e
    have hdiff_eq : |sv - ε| = (ε / D) * |H.wdeg v - D| := by
      rw [hsv_eq]
      have h1 : (ε / D) * H.wdeg v - ε = (ε / D) * (H.wdeg v - D) := by field_simp
      rw [h1, abs_mul, abs_of_pos (div_pos hε_pos hD)]
    rw [abs_le]
    constructor
    · have h1 := exp_sub_exp_le_abs_of_nonpos (a := -ε) (b := -sv - 2 * σ) (by linarith)
      have h2 : |-ε - (-sv - 2 * σ)| = |(sv - ε) + 2 * σ| := by congr 1; ring
      have h3 : |(sv - ε) + 2 * σ| ≤ |sv - ε| + 2 * σ := by
        calc |(sv - ε) + 2 * σ| ≤ |sv - ε| + |2 * σ| := abs_add_le _ _
          _ = |sv - ε| + 2 * σ := by rw [abs_of_pos (show (0 : ℝ) < 2 * σ by linarith)]
      linarith
    · have h1 := exp_sub_exp_le_abs_of_nonpos (a := -sv) (b := -ε) (by linarith)
      have h2 : |-sv - -ε| = |sv - ε| := by rw [← abs_neg]; congr 1; ring
      linarith
  have hcov : ∀ u v : V, u ≠ v →
      prodExpect p (fun S ↦ (survInd H u S - q) * (survInd H v S - q)) ≤
        4 * σ + |prodExpect p (survInd H u) - q| * |prodExpect p (survInd H v) - q| := by
    intro u v huv
    have hexp : (fun S : Finset E ↦ (survInd H u S - q) * (survInd H v S - q)) =
        fun S ↦ survInd H u S * survInd H v S - q * survInd H u S - q * survInd H v S + q * q := by
      ext S; ring
    rw [hexp, prodExpect_add, prodExpect_sub, prodExpect_sub,
      prodExpect_mul_left, prodExpect_mul_left, prodExpect_const]
    have hsplit : prodExpect p (fun S ↦ survInd H u S * survInd H v S) -
          q * prodExpect p (survInd H u) - q * prodExpect p (survInd H v) + q * q =
        (prodExpect p (fun S ↦ survInd H u S * survInd H v S) -
          prodExpect p (survInd H u) * prodExpect p (survInd H v)) +
        (prodExpect p (survInd H u) - q) * (prodExpect p (survInd H v) - q) := by ring
    rw [hsplit]
    have hprod_id :
        prodExpect p (fun S ↦ survInd H u S * survInd H v S) *
          (∏ e ∈ star H u ∩ star H v, (1 - p e)) =
        prodExpect p (survInd H u) * prodExpect p (survInd H v) := by
      rw [prodExpect_survInd_mul, prodExpect_survInd, prodExpect_survInd]
      exact Finset.prod_union_inter
    have hinter_sum : ∑ e ∈ star H u ∩ star H v, p e ≤ σ := by
      have heq : star H u ∩ star H v =
          Finset.univ.filter (fun e ↦ u ∈ H.verts e ∧ v ∈ H.verts e) := by
        ext e; simp [star]
      rw [heq]
      have hsum : ∑ e ∈ Finset.univ.filter (fun e ↦ u ∈ H.verts e ∧ v ∈ H.verts e), p e =
          ε * H.wcodeg u v / D := by
        simp only [p, WHypergraph.wcodeg, ← Finset.sum_div, ← Finset.mul_sum]
      rw [hsum, div_le_iff₀ hD]
      have h1 := mul_le_mul_of_nonneg_left (hI3a u v huv) hε_pos.le
      have h2 : ε * (σ * D) ≤ 1 * (σ * D) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hσ_pos.le hD.le)
      linarith
    have hinter_ge : Real.exp (-2 * σ) ≤ ∏ e ∈ star H u ∩ star H v, (1 - p e) := by
      calc Real.exp (-2 * σ)
          ≤ Real.exp (-2 * ∑ e ∈ star H u ∩ star H v, p e) := by
            apply Real.exp_le_exp.mpr; linarith
        _ ≤ ∏ e ∈ star H u ∩ star H v, (1 - p e) :=
            exp_neg_two_sum_le_prod_one_sub _ fun e _ ↦ hp_bounds e
    have hmul_nn : 0 ≤ prodExpect p (fun S ↦ survInd H u S * survInd H v S) := by
      rw [prodExpect_survInd_mul]
      exact Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (hp01 e).2
    have hIu_le : prodExpect p (survInd H u) ≤ 1 := by
      rw [prodExpect_survInd]
      exact Finset.prod_le_one₀ (fun e _ ↦ sub_nonneg.mpr (hp01 e).2)
        (fun e _ ↦ by linarith [(hp_bounds e).1])
    have hIv_le : prodExpect p (survInd H v) ≤ 1 := by
      rw [prodExpect_survInd]
      exact Finset.prod_le_one₀ (fun e _ ↦ sub_nonneg.mpr (hp01 e).2)
        (fun e _ ↦ by linarith [(hp_bounds e).1])
    have hIu_nn : 0 ≤ prodExpect p (survInd H u) := by
      rw [prodExpect_survInd]
      exact Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (hp01 e).2
    have hIv_nn : 0 ≤ prodExpect p (survInd H v) := by
      rw [prodExpect_survInd]
      exact Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (hp01 e).2
    have hprod_le : prodExpect p (fun S ↦ survInd H u S * survInd H v S) ≤
        prodExpect p (survInd H u) * prodExpect p (survInd H v) * Real.exp (2 * σ) := by
      have h1 : prodExpect p (fun S ↦ survInd H u S * survInd H v S) * Real.exp (-2 * σ) ≤
          prodExpect p (survInd H u) * prodExpect p (survInd H v) := by
        rw [← hprod_id]
        exact mul_le_mul_of_nonneg_left hinter_ge hmul_nn
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * σ)).le
      have hcancel : Real.exp (-2 * σ) * Real.exp (2 * σ) = 1 := by
        rw [← Real.exp_add]; simp
      linarith [show prodExpect p (fun S ↦ survInd H u S * survInd H v S) * Real.exp (-2 * σ) *
          Real.exp (2 * σ) = prodExpect p (fun S ↦ survInd H u S * survInd H v S) by
        rw [mul_assoc, hcancel, mul_one]]
    have hexp_bound : Real.exp (2 * σ) ≤ 1 + 4 * σ := by
      have := exp_le_one_add_two_mul (2 * σ) (by linarith) (by linarith)
      linarith
    have hcov_bound : prodExpect p (fun S ↦ survInd H u S * survInd H v S) -
        prodExpect p (survInd H u) * prodExpect p (survInd H v) ≤ 4 * σ := by
      have h1 : prodExpect p (survInd H u) * prodExpect p (survInd H v) ≤ 1 := by nlinarith
      have h2 : prodExpect p (survInd H u) * prodExpect p (survInd H v) * Real.exp (2 * σ) -
          prodExpect p (survInd H u) * prodExpect p (survInd H v) =
          prodExpect p (survInd H u) * prodExpect p (survInd H v) * (Real.exp (2 * σ) - 1) := by
        ring
      have h3 : 0 ≤ Real.exp (2 * σ) - 1 := by
        have := Real.one_le_exp (show (0 : ℝ) ≤ 2 * σ by linarith)
        linarith
      nlinarith
    have habs_bound : (prodExpect p (survInd H u) - q) * (prodExpect p (survInd H v) - q) ≤
        |prodExpect p (survInd H u) - q| * |prodExpect p (survInd H v) - q| := by
      rw [← abs_mul]
      exact le_abs_self _
    linarith
  have hdiag : ∀ v : V, prodExpect p (fun S ↦ (survInd H v S - q) * (survInd H v S - q)) ≤ 1 := by
    intro v
    have hq01 : 0 ≤ q ∧ q ≤ 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    calc prodExpect p (fun S ↦ (survInd H v S - q) * (survInd H v S - q))
        ≤ prodExpect p (fun _ ↦ (1 : ℝ)) := by
          refine prodExpect_mono hp01 fun S ↦ ?_
          unfold survInd
          split_ifs <;> nlinarith
      _ = 1 := prodExpect_const p 1
  have hsum_abs : ∑ v : V, |prodExpect p (survInd H v) - q| ≤
      (δ + 2 * σ) * (Fintype.card V : ℝ) := by
    have hεδ : ε * δ ≤ δ := by nlinarith
    calc ∑ v : V, |prodExpect p (survInd H v) - q|
        ≤ ∑ v : V, ((ε / D) * |H.wdeg v - D| + 2 * σ) :=
          Finset.sum_le_sum fun v _ ↦ hIv_abs v
      _ = (ε / D) * (∑ v : V, |H.wdeg v - D|) + 2 * σ * (Fintype.card V : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring
      _ ≤ (ε / D) * (δ * (Fintype.card V : ℝ) * D) + 2 * σ * (Fintype.card V : ℝ) := by
          gcongr
      _ = (ε * δ) * (Fintype.card V : ℝ) + 2 * σ * (Fintype.card V : ℝ) := by
          field_simp
      _ ≤ δ * (Fintype.card V : ℝ) + 2 * σ * (Fintype.card V : ℝ) := by
          have := mul_le_mul_of_nonneg_right hεδ hNpos.le
          linarith
      _ = (δ + 2 * σ) * (Fintype.card V : ℝ) := by ring
  have hexpand : (fun S : Finset E ↦ ((survVerts H S).card - q * (Fintype.card V : ℝ)) ^ 2) =
      fun S ↦ ∑ u : V, ∑ v : V, (survInd H u S - q) * (survInd H v S - q) := by
    ext S
    have hcard : ((survVerts H S).card : ℝ) = ∑ v : V, survInd H v S := by
      unfold survVerts survInd
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hqN : q * (Fintype.card V : ℝ) = ∑ _v : V, q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    rw [hcard, hqN, ← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
  rw [hexpand, prodExpect_sum]
  calc ∑ u : V, prodExpect p (fun S ↦ ∑ v : V, (survInd H u S - q) * (survInd H v S - q))
      = ∑ u : V, ∑ v : V, prodExpect p (fun S ↦ (survInd H u S - q) * (survInd H v S - q)) := by
        refine Finset.sum_congr rfl fun u _ ↦ prodExpect_sum p Finset.univ _
    _ ≤ ∑ u : V, ∑ v : V,
          ((if u = v then (1 : ℝ) else 4 * σ) +
            |prodExpect p (survInd H u) - q| * |prodExpect p (survInd H v) - q|) := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        by_cases huv : u = v
        · subst huv
          rw [ite_eq_left rfl]
          have h1 := hdiag u
          have h2 : 0 ≤ |prodExpect p (survInd H u) - q| * |prodExpect p (survInd H u) - q| :=
            mul_self_nonneg _
          linarith
        · rw [ite_eq_right huv]
          exact hcov u v huv
    _ ≤ (Fintype.card V : ℝ) + 4 * σ * (Fintype.card V : ℝ) ^ 2 +
          (∑ v : V, |prodExpect p (survInd H v) - q|) ^ 2 := by
        simp only [Finset.sum_add_distrib]
        have h1 : (∑ u : V, ∑ v : V, if u = v then (1 : ℝ) else 4 * σ) ≤
            (Fintype.card V : ℝ) + 4 * σ * (Fintype.card V : ℝ) ^ 2 := by
          calc ∑ u : V, ∑ v : V, (if u = v then (1 : ℝ) else 4 * σ)
              ≤ ∑ u : V, ∑ v : V, ((if u = v then (1 : ℝ) else 0) + 4 * σ) := by
                refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
                split_ifs <;> linarith
            _ = (Fintype.card V : ℝ) + 4 * σ * (Fintype.card V : ℝ) ^ 2 := by
                simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
                  Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                ring
        have h2 : (∑ u : V, ∑ v : V,
              |prodExpect p (survInd H u) - q| * |prodExpect p (survInd H v) - q|) =
            (∑ v : V, |prodExpect p (survInd H v) - q|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
        linarith
    _ ≤ 2 * σ * (Fintype.card V : ℝ) ^ 2 + 4 * σ * (Fintype.card V : ℝ) ^ 2 +
          ((δ + 2 * σ) * (Fintype.card V : ℝ)) ^ 2 := by
        have hsum_nn : 0 ≤ ∑ v : V, |prodExpect p (survInd H v) - q| :=
          Finset.sum_nonneg fun v _ ↦ abs_nonneg _
        have hsq : (∑ v : V, |prodExpect p (survInd H v) - q|) ^ 2 ≤
            ((δ + 2 * σ) * (Fintype.card V : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hsum_nn hsum_abs 2
        linarith
    _ = (6 * σ + (δ + 2 * σ) ^ 2) * (Fintype.card V : ℝ) ^ 2 := by ring

private lemma sum_p_nbrs_sdiff_star_bounds (H : WHypergraph V E r)
    {D ε σ : ℝ} (hD : 0 < D) (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (hI3a : ∀ u v : V, u ≠ v → H.wcodeg u v ≤ σ * D)
    {v : V} {e : E} (hv : v ∈ H.verts e) :
    let p : E → ℝ := fun f ↦ ε * H.weight f / D
    (∑ u ∈ (H.verts e).erase v, (ε / D) * H.wdeg u) - (r : ℝ) ^ 2 * ε * σ ≤
      ∑ f ∈ nbrs H e \ star H v, p f ∧
    ∑ f ∈ nbrs H e \ star H v, p f ≤
      ∑ u ∈ (H.verts e).erase v, (ε / D) * H.wdeg u := by
  intro p
  have hp_nn : ∀ f, 0 ≤ p f := fun f ↦ div_nonneg (mul_nonneg hε (H.weight_nonneg f)) hD.le
  have hSdeg : ∑ u ∈ (H.verts e).erase v, (ε / D) * H.wdeg u =
      ∑ f : E, p f * (((H.verts e).erase v ∩ H.verts f).card : ℝ) := by
    have h1 : ∀ u : V, (ε / D) * H.wdeg u = ∑ f : E, if u ∈ H.verts f then p f else 0 := by
      intro u
      simp only [WHypergraph.wdeg, p, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
  have ht_eq : ∑ f ∈ nbrs H e \ star H v, p f =
      ∑ f : E, p f * (if f ∈ nbrs H e \ star H v then (1 : ℝ) else 0) := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1; ext f; simp
  have hmem_iff : ∀ f : E, f ∈ nbrs H e \ star H v ↔
      ((H.verts e).erase v ∩ H.verts f).Nonempty ∧ v ∉ H.verts f := by
    intro f
    simp only [Finset.mem_sdiff, nbrs, star, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.not_disjoint_iff, Finset.Nonempty, Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨u, hue, huf⟩, hvf⟩
      exact ⟨⟨u, ⟨fun huv ↦ hvf (huv ▸ huf), hue⟩, huf⟩, hvf⟩
    · rintro ⟨⟨u, ⟨_, hue⟩, huf⟩, hvf⟩
      exact ⟨⟨u, hue, huf⟩, hvf⟩
  constructor
  · have hpoint : ∀ f : E,
        (((H.verts e).erase v ∩ H.verts f).card : ℝ) -
          (if f ∈ nbrs H e \ star H v then (1 : ℝ) else 0) ≤
        ∑ u ∈ (H.verts e).erase v, ∑ w ∈ (H.verts e).erase u,
          if u ∈ H.verts f ∧ w ∈ H.verts f then (1 : ℝ) else 0 := by
      intro f
      set A := (H.verts e).erase v ∩ H.verts f
      have hA_sub : A ⊆ (H.verts e).erase v := Finset.inter_subset_left
      by_cases hA : A.Nonempty
      · by_cases hvf : v ∈ H.verts f
        · have hnot : f ∉ nbrs H e \ star H v := by
            rw [hmem_iff]; exact fun h ↦ h.2 hvf
          rw [ite_eq_right hnot, sub_zero]
          calc (A.card : ℝ) = ∑ _u ∈ A, (1 : ℝ) := by simp
            _ ≤ ∑ u ∈ A, ∑ w ∈ (H.verts e).erase u,
                  if u ∈ H.verts f ∧ w ∈ H.verts f then (1 : ℝ) else 0 := by
                refine Finset.sum_le_sum fun u hu ↦ ?_
                have huf : u ∈ H.verts f := (Finset.mem_inter.mp hu).2
                have huv : u ≠ v := (Finset.mem_erase.mp (Finset.mem_inter.mp hu).1).1
                have hv_mem : v ∈ (H.verts e).erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
                calc (1 : ℝ) = (if u ∈ H.verts f ∧ v ∈ H.verts f then (1 : ℝ) else 0) := by
                      simp [huf, hvf]
                  _ ≤ ∑ w ∈ (H.verts e).erase u,
                      if u ∈ H.verts f ∧ w ∈ H.verts f then (1 : ℝ) else 0 :=
                      Finset.single_le_sum
                        (f := fun w ↦ if u ∈ H.verts f ∧ w ∈ H.verts f then (1 : ℝ) else 0)
                        (fun w _ ↦ by split_ifs <;> norm_num) hv_mem
            _ ≤ ∑ u ∈ (H.verts e).erase v, ∑ w ∈ (H.verts e).erase u,
                  if u ∈ H.verts f ∧ w ∈ H.verts f then (1 : ℝ) else 0 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun u _ _ ↦
                  Finset.sum_nonneg fun w _ ↦ by split_ifs <;> norm_num
        · have hyes : f ∈ nbrs H e \ star H v := (hmem_iff f).mpr ⟨hA, hvf⟩
          rw [ite_eq_left hyes]
          by_cases hcard1 : A.card = 1
          · rw [hcard1, Nat.cast_one, sub_self]
            exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦ by
              split_ifs <;> norm_num
          · have hcard2 : 2 ≤ A.card := by
              have := hA.card_pos; omega
            have hge : (A.card : ℝ) ≤ ∑ u ∈ (H.verts e).erase v, ∑ w ∈ (H.verts e).erase u,
                if u ∈ H.verts f ∧ w ∈ H.verts f then (1 : ℝ) else 0 := by
              calc (A.card : ℝ) = ∑ _u ∈ A, (1 : ℝ) := by simp
                _ ≤ ∑ u ∈ A, ∑ w ∈ (H.verts e).erase u,
                      if u ∈ H.verts f ∧ w ∈ H.verts f then (1 : ℝ) else 0 := by
                    refine Finset.sum_le_sum fun u hu ↦ ?_
                    have hne : (A.erase u).Nonempty := by
                      rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega
                    obtain ⟨w, hw⟩ := hne
                    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
                    have hwA : w ∈ A := (Finset.mem_erase.mp hw).2
                    have huf : u ∈ H.verts f := (Finset.mem_inter.mp hu).2
                    have hwf : w ∈ H.verts f := (Finset.mem_inter.mp hwA).2
                    have hwe : w ∈ H.verts e :=
                      Finset.mem_of_mem_erase (Finset.mem_inter.mp hwA).1
                    have hw_mem : w ∈ (H.verts e).erase u := Finset.mem_erase.mpr ⟨hwu, hwe⟩
                    calc (1 : ℝ) = (if u ∈ H.verts f ∧ w ∈ H.verts f then (1 : ℝ) else 0) := by
                          simp [huf, hwf]
                      _ ≤ ∑ w' ∈ (H.verts e).erase u,
                          if u ∈ H.verts f ∧ w' ∈ H.verts f then (1 : ℝ) else 0 :=
                          Finset.single_le_sum
                            (f := fun w' ↦ if u ∈ H.verts f ∧ w' ∈ H.verts f then (1 : ℝ) else 0)
                            (fun w' _ ↦ by split_ifs <;> norm_num) hw_mem
                _ ≤ ∑ u ∈ (H.verts e).erase v, ∑ w ∈ (H.verts e).erase u,
                      if u ∈ H.verts f ∧ w ∈ H.verts f then (1 : ℝ) else 0 := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun u _ _ ↦
                      Finset.sum_nonneg fun w _ ↦ by split_ifs <;> norm_num
            linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hA
        have hnot : f ∉ nbrs H e \ star H v := by
          rw [hmem_iff]
          change ¬ (A.Nonempty ∧ v ∉ H.verts f)
          rw [hA]; simp
        rw [hA, Finset.card_empty, Nat.cast_zero, ite_eq_right hnot, sub_zero]
        exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦ by
          split_ifs <;> norm_num
    have hdiff_le : (∑ u ∈ (H.verts e).erase v, (ε / D) * H.wdeg u) -
        ∑ f ∈ nbrs H e \ star H v, p f ≤
        ∑ u ∈ (H.verts e).erase v, ∑ w ∈ (H.verts e).erase u, (ε / D) * H.wcodeg u w := by
      rw [hSdeg, ht_eq, ← Finset.sum_sub_distrib]
      calc ∑ f : E, (p f * (((H.verts e).erase v ∩ H.verts f).card : ℝ) -
              p f * (if f ∈ nbrs H e \ star H v then (1 : ℝ) else 0))
          = ∑ f : E, p f * ((((H.verts e).erase v ∩ H.verts f).card : ℝ) -
              (if f ∈ nbrs H e \ star H v then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun f _ ↦ by ring
        _ ≤ ∑ f : E, p f * (∑ u ∈ (H.verts e).erase v, ∑ w ∈ (H.verts e).erase u,
              if u ∈ H.verts f ∧ w ∈ H.verts f then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun f _ ↦
              mul_le_mul_of_nonneg_left (hpoint f) (hp_nn f)
        _ = ∑ u ∈ (H.verts e).erase v, ∑ w ∈ (H.verts e).erase u, (ε / D) * H.wcodeg u w := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            simp only [WHypergraph.wcodeg, p, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            split_ifs <;> ring
    have hcard_le : ∀ x : V, (((H.verts e).erase x).card : ℝ) ≤ (r : ℝ) := fun x ↦ by
      exact_mod_cast (Finset.card_le_card (Finset.erase_subset x (H.verts e))).trans_eq
        (H.uniform e)
    have hcodeg_sum : ∑ u ∈ (H.verts e).erase v, ∑ w ∈ (H.verts e).erase u,
        (ε / D) * H.wcodeg u w ≤ (r : ℝ) ^ 2 * ε * σ := by
      calc ∑ u ∈ (H.verts e).erase v, ∑ w ∈ (H.verts e).erase u, (ε / D) * H.wcodeg u w
          ≤ ∑ u ∈ (H.verts e).erase v, ∑ _w ∈ (H.verts e).erase u, (ε * σ) := by
            refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w hw ↦ ?_
            have hwu : u ≠ w := (Finset.mem_erase.mp hw).1.symm
            rw [div_mul_eq_mul_div, div_le_iff₀ hD]
            have := mul_le_mul_of_nonneg_left (hI3a u w hwu) hε
            linarith
        _ ≤ ∑ _u ∈ (H.verts e).erase v, ((r : ℝ) * (ε * σ)) := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard_le u) (mul_nonneg hε hσ)
        _ ≤ (r : ℝ) * ((r : ℝ) * (ε * σ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard_le v)
              (mul_nonneg (Nat.cast_nonneg r) (mul_nonneg hε hσ))
        _ = (r : ℝ) ^ 2 * ε * σ := by ring
    linarith
  · rw [hSdeg, ht_eq]
    refine Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left ?_ (hp_nn f)
    by_cases hf : f ∈ nbrs H e \ star H v
    · rw [ite_eq_left hf]
      have hne : ((H.verts e).erase v ∩ H.verts f).Nonempty := ((hmem_iff f).mp hf).1
      exact_mod_cast Nat.succ_le_of_lt hne.card_pos
    · rw [ite_eq_right hf]
      exact Nat.cast_nonneg _

private lemma prodExpect_edgeSurvInd (H : WHypergraph V E r) (p : E → ℝ)
    {v : V} {e : E} (hv : v ∈ H.verts e) :
    prodExpect p (edgeSurvInd H e) =
      prodExpect p (survInd H v) * ∏ f ∈ nbrs H e \ star H v, (1 - p f) := by
  unfold edgeSurvInd
  rw [prodExpect_indicator_disjoint, prodExpect_survInd]
  have hsub : star H v ⊆ nbrs H e := star_subset_nbrs H hv
  rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]

private lemma prodExpect_edgeSurvInd_mul (H : WHypergraph V E r) (p : E → ℝ)
    {v : V} {e₁ e₂ : E} (hv₁ : v ∈ H.verts e₁) (hv₂ : v ∈ H.verts e₂) :
    prodExpect p (fun S ↦ edgeSurvInd H e₁ S * edgeSurvInd H e₂ S) =
      prodExpect p (survInd H v) *
        ∏ f ∈ (nbrs H e₁ \ star H v) ∪ (nbrs H e₂ \ star H v), (1 - p f) := by
  have hfun : (fun S : Finset E ↦ edgeSurvInd H e₁ S * edgeSurvInd H e₂ S) =
      fun S ↦ if Disjoint (nbrs H e₁ ∪ nbrs H e₂) S then (1 : ℝ) else 0 := by
    ext S
    unfold edgeSurvInd
    by_cases h1 : Disjoint (nbrs H e₁) S <;> by_cases h2 : Disjoint (nbrs H e₂) S <;>
      simp [Finset.disjoint_union_left, h1, h2]
  rw [hfun, prodExpect_indicator_disjoint, prodExpect_survInd]
  have hsub1 : star H v ⊆ nbrs H e₁ := star_subset_nbrs H hv₁
  have hsub2 : star H v ⊆ nbrs H e₂ := star_subset_nbrs H hv₂
  have hunion : star H v ∪ ((nbrs H e₁ \ star H v) ∪ (nbrs H e₂ \ star H v)) =
      nbrs H e₁ ∪ nbrs H e₂ := by
    ext f
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (star H v) ((nbrs H e₁ \ star H v) ∪ (nbrs H e₂ \ star H v)) := by
    rw [Finset.disjoint_union_right]
    exact ⟨disjoint_sdiff_self_right, disjoint_sdiff_self_right⟩
  rw [← Finset.prod_union hdisj, hunion]

/-- Lower bound on the expected residual degree `E[resDeg H S v]`. -/
private lemma prodExpect_resDeg_ge (H : WHypergraph V E r) (hr : 2 ≤ r)
    {D ε δ σ : ℝ} (hD : 0 < D)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (16 * (r : ℝ)))
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1 / (2 * (r : ℝ)))
    (hI1 : ∀ v, H.wdeg v ≤ (1 + δ) * D)
    (hI3a : ∀ u v : V, u ≠ v → H.wcodeg u v ≤ σ * D)
    (hI3b : ∀ e : E, H.weight e ≤ σ * D) (v : V) :
    let p : E → ℝ := fun e ↦ ε * H.weight e / D
    let q_deg : ℝ := Real.exp (-ε * ((r : ℝ) - 1))
    prodExpect p (survInd H v) * q_deg * (1 - (δ + σ)) * H.wdeg v ≤
      prodExpect p (fun S ↦ resDeg H S v) := by
  intro p q_deg
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_eq : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hrε_le : (r : ℝ) * ε ≤ 1 / 16 := by
    have h1 := mul_le_mul_of_nonneg_left hε_le hr_pos.le
    have h2 : (r : ℝ) * (1 / (16 * (r : ℝ))) = 1 / 16 := by field_simp
    linarith
  have hε_small : ε ≤ 1 / 16 := by nlinarith
  have hσ_small : σ ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ 2 * (r : ℝ) := by linarith
    exact hσ_le.trans (one_div_le_one_div_of_le (by norm_num) h1)
  have hp_max : ∀ e, p e ≤ ε * σ := fun e ↦ by
    rw [div_le_iff₀ hD]
    have := mul_le_mul_of_nonneg_left (hI3b e) hε_pos.le
    linarith
  have hp_bounds : ∀ e, 0 ≤ p e ∧ p e ≤ 1 / 2 := fun e ↦
    ⟨div_nonneg (mul_nonneg hε_pos.le (H.weight_nonneg e)) hD.le, (hp_max e).trans (by nlinarith)⟩
  have hIv_nn : 0 ≤ prodExpect p (survInd H v) := by
    rw [prodExpect_survInd]
    exact Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr ((hp_bounds e).2.trans (by norm_num))
  have hq_pos : 0 < q_deg := Real.exp_pos _
  unfold resDeg
  rw [prodExpect_sum]
  calc prodExpect p (survInd H v) * q_deg * (1 - (δ + σ)) * H.wdeg v
      = ∑ e ∈ star H v, H.weight e * (prodExpect p (survInd H v) * q_deg * (1 - (δ + σ))) := by
        rw [← Finset.sum_mul, WHypergraph.wdeg, star]; ring
    _ ≤ ∑ e ∈ star H v, prodExpect p (fun S ↦ H.weight e * edgeSurvInd H e S) := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have hve : v ∈ H.verts e := (Finset.mem_filter.mp he).2
        rw [prodExpect_mul_left, prodExpect_edgeSurvInd H p hve]
        refine mul_le_mul_of_nonneg_left ?_ (H.weight_nonneg e)
        rw [mul_assoc (prodExpect p (survInd H v))]
        refine mul_le_mul_of_nonneg_left ?_ hIv_nn
        have ht_ub := (sum_p_nbrs_sdiff_star_bounds H hD hε_pos.le hσ_pos.le hI3a hve).2
        have hSdeg_ub : ∑ u ∈ (H.verts e).erase v, (ε / D) * H.wdeg u ≤
            ((r : ℝ) - 1) * ε * (1 + δ) := by
          calc ∑ u ∈ (H.verts e).erase v, (ε / D) * H.wdeg u
              ≤ ∑ _u ∈ (H.verts e).erase v, (ε * (1 + δ)) := by
                refine Finset.sum_le_sum fun u _ ↦ ?_
                rw [div_mul_eq_mul_div, div_le_iff₀ hD]
                have := mul_le_mul_of_nonneg_left (hI1 u) hε_pos.le
                linarith
            _ = ((r : ℝ) - 1) * ε * (1 + δ) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem hve, H.uniform e,
                  nsmul_eq_mul, hr1_eq]
                ring
        set t := ∑ f ∈ nbrs H e \ star H v, p f
        have ht_le : t ≤ ((r : ℝ) - 1) * ε * (1 + δ) := ht_ub.trans hSdeg_ub
        have hsq_le : ∑ f ∈ nbrs H e \ star H v, p f ^ 2 ≤ ε * σ * t := by
          calc ∑ f ∈ nbrs H e \ star H v, p f ^ 2
              = ∑ f ∈ nbrs H e \ star H v, p f * p f := by simp only [sq]
            _ ≤ ∑ f ∈ nbrs H e \ star H v, (ε * σ) * p f :=
                Finset.sum_le_sum fun f _ ↦
                  mul_le_mul_of_nonneg_right (hp_max f) (hp_bounds f).1
            _ = ε * σ * t := by rw [← Finset.mul_sum]
        have hexp_le : -ε * ((r : ℝ) - 1) - (δ + σ) ≤
            -t - 2 * ∑ f ∈ nbrs H e \ star H v, p f ^ 2 := by
          have h0 : 0 ≤ 1 + 2 * ε * σ := by positivity
          have h1 : t * (1 + 2 * ε * σ) ≤ ((r : ℝ) - 1) * ε * (1 + δ) * (1 + 2 * ε * σ) :=
            mul_le_mul_of_nonneg_right ht_le h0
          have h2 : ((r : ℝ) - 1) * ε * (1 + δ) * (1 + 2 * ε * σ) - ((r : ℝ) - 1) * ε =
              (((r : ℝ) - 1) * ε) * δ + (((r : ℝ) - 1) * ε) * (2 * ε * (1 + δ)) * σ := by ring
          have hre1 : ((r : ℝ) - 1) * ε ≤ 1 := by nlinarith
          have hre_nn : 0 ≤ ((r : ℝ) - 1) * ε := by nlinarith
          have h2e : 2 * ε * (1 + δ) ≤ 1 := by nlinarith
          have h3 : (((r : ℝ) - 1) * ε) * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hre1 hδ_pos.le
          have h4 : (((r : ℝ) - 1) * ε) * (2 * ε * (1 + δ)) ≤ 1 := by nlinarith
          have h5 : (((r : ℝ) - 1) * ε) * (2 * ε * (1 + δ)) * σ ≤ 1 * σ :=
            mul_le_mul_of_nonneg_right h4 hσ_pos.le
          linarith
        calc q_deg * (1 - (δ + σ))
            ≤ q_deg * Real.exp (-(δ + σ)) :=
              mul_le_mul_of_nonneg_left (one_sub_le_exp_neg (δ + σ)) hq_pos.le
          _ = Real.exp (-ε * ((r : ℝ) - 1) - (δ + σ)) := by
              rw [← Real.exp_add]; congr 1
          _ ≤ Real.exp (-t - 2 * ∑ f ∈ nbrs H e \ star H v, p f ^ 2) :=
              Real.exp_le_exp.mpr hexp_le
          _ ≤ ∏ f ∈ nbrs H e \ star H v, (1 - p f) :=
              exp_neg_sum_sub_two_sq_le_prod_one_sub _ fun f _ ↦ hp_bounds f

/-- Upper bound on the second moment `E[(resDeg H S v)^2]` for a single vertex `v`. -/
private lemma prodExpect_resDeg_sq_le (H : WHypergraph V E r) (hr : 2 ≤ r)
    {D ε δ σ : ℝ} (hD : 0 < D)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (16 * (r : ℝ)))
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1 / (2 * (r : ℝ)))
    (hI1 : ∀ v, H.wdeg v ≤ (1 + δ) * D)
    (hI3a : ∀ u v : V, u ≠ v → H.wcodeg u v ≤ σ * D)
    (hI3b : ∀ e : E, H.weight e ≤ σ * D) (v : V) :
    let p : E → ℝ := fun e ↦ ε * H.weight e / D
    let q_deg : ℝ := Real.exp (-ε * ((r : ℝ) - 1))
    let err : V → ℝ := fun u ↦ |H.wdeg u - D| / D
    let Yv : ℝ := ε * ∑ e ∈ star H v, H.weight e * ∑ u ∈ (H.verts e).erase v, err u
    prodExpect p (fun S ↦ (resDeg H S v) ^ 2) ≤
      prodExpect p (survInd H v) * Real.exp (4 * (r : ℝ) ^ 2 * ε * σ) *
        (q_deg * H.wdeg v + Yv) ^ 2 + 2 * (r : ℝ) * σ * D ^ 2 := by
  intro p q_deg err Yv
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_eq : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hrε_le : (r : ℝ) * ε ≤ 1 / 16 := by
    have h1 := mul_le_mul_of_nonneg_left hε_le hr_pos.le
    have h2 : (r : ℝ) * (1 / (16 * (r : ℝ))) = 1 / 16 := by field_simp
    linarith
  have hε_small : ε ≤ 1 / 16 := by nlinarith
  have hσ_small : σ ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ 2 * (r : ℝ) := by linarith
    exact hσ_le.trans (one_div_le_one_div_of_le (by norm_num) h1)
  have hp_max : ∀ e, p e ≤ ε * σ := fun e ↦ by
    rw [div_le_iff₀ hD]
    have := mul_le_mul_of_nonneg_left (hI3b e) hε_pos.le
    linarith
  have hp_bounds : ∀ e, 0 ≤ p e ∧ p e ≤ 1 / 2 := fun e ↦
    ⟨div_nonneg (mul_nonneg hε_pos.le (H.weight_nonneg e)) hD.le, (hp_max e).trans (by nlinarith)⟩
  have hp01 : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := fun e ↦ ⟨(hp_bounds e).1, (hp_bounds e).2.trans (by norm_num)⟩
  have hIv_bounds : 0 ≤ prodExpect p (survInd H v) ∧ prodExpect p (survInd H v) ≤ 1 := by
    rw [prodExpect_survInd]
    exact ⟨Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (hp01 e).2,
      Finset.prod_le_one₀ (fun e _ ↦ sub_nonneg.mpr (hp01 e).2)
        (fun e _ ↦ by linarith [(hp_bounds e).1])⟩
  let Xv : ℝ := ∑ e ∈ star H v, H.weight e * ∏ f ∈ nbrs H e \ star H v, (1 - p f)
  have hXv_nn : 0 ≤ Xv := Finset.sum_nonneg fun e _ ↦
    mul_nonneg (H.weight_nonneg e) (Finset.prod_nonneg fun f _ ↦ sub_nonneg.mpr (hp01 f).2)
  have hXv_le : Xv ≤ Real.exp ((r : ℝ) ^ 2 * ε * σ) * (q_deg * H.wdeg v + Yv) := by
    have hterm : ∀ e ∈ star H v,
        ∏ f ∈ nbrs H e \ star H v, (1 - p f) ≤
          Real.exp ((r : ℝ) ^ 2 * ε * σ) *
            (q_deg + ε * ∑ u ∈ (H.verts e).erase v, err u) := by
      intro e he
      have hve : v ∈ H.verts e := (Finset.mem_filter.mp he).2
      have hlb := (sum_p_nbrs_sdiff_star_bounds H hD hε_pos.le hσ_pos.le hI3a hve).1
      set Sdeg := ∑ u ∈ (H.verts e).erase v, (ε / D) * H.wdeg u
      have hSdeg_nn : 0 ≤ Sdeg := Finset.sum_nonneg fun u _ ↦
        mul_nonneg (div_nonneg hε_pos.le hD.le) (H.wdeg_nonneg u)
      have hexp_diff : Real.exp (-Sdeg) - q_deg ≤ ε * ∑ u ∈ (H.verts e).erase v, err u := by
        have h1 := exp_sub_exp_le_abs_of_nonpos (a := -Sdeg) (b := -ε * ((r : ℝ) - 1)) (by linarith)
        have h2 : -Sdeg - -ε * ((r : ℝ) - 1) =
            ∑ u ∈ (H.verts e).erase v, ((ε / D) * (D - H.wdeg u)) := by
          have hcard : ((H.verts e).erase v).card = r - 1 := by
            rw [Finset.card_erase_of_mem hve, H.uniform e]
          have hconst : ε * ((r : ℝ) - 1) = ∑ _u ∈ (H.verts e).erase v, ε := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, hr1_eq, mul_comm]
          have hsum_eq : ε * ((r : ℝ) - 1) - Sdeg =
              ∑ u ∈ (H.verts e).erase v, (ε - (ε / D) * H.wdeg u) := by
            rw [hconst, ← Finset.sum_sub_distrib]
          have : -Sdeg - -ε * ((r : ℝ) - 1) = ε * ((r : ℝ) - 1) - Sdeg := by ring
          rw [this, hsum_eq]
          refine Finset.sum_congr rfl fun u _ ↦ by field_simp
        have h3 : |∑ u ∈ (H.verts e).erase v, ((ε / D) * (D - H.wdeg u))| ≤
            ε * ∑ u ∈ (H.verts e).erase v, err u := by
          calc |∑ u ∈ (H.verts e).erase v, ((ε / D) * (D - H.wdeg u))|
              ≤ ∑ u ∈ (H.verts e).erase v, |(ε / D) * (D - H.wdeg u)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ε * ∑ u ∈ (H.verts e).erase v, err u := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [abs_mul, abs_of_pos (div_pos hε_pos hD), abs_sub_comm]
                dsimp only [err]; ring
        dsimp only [q_deg]
        rw [h2] at h1
        linarith only [h1, h3]
      calc ∏ f ∈ nbrs H e \ star H v, (1 - p f)
          ≤ Real.exp (-∑ f ∈ nbrs H e \ star H v, p f) :=
            prod_one_sub_le_exp_neg_sum _ fun f _ ↦ (hp01 f).2
        _ ≤ Real.exp (-Sdeg + (r : ℝ) ^ 2 * ε * σ) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp ((r : ℝ) ^ 2 * ε * σ) * Real.exp (-Sdeg) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((r : ℝ) ^ 2 * ε * σ) *
              (q_deg + ε * ∑ u ∈ (H.verts e).erase v, err u) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    calc Xv ≤ ∑ e ∈ star H v, H.weight e *
            (Real.exp ((r : ℝ) ^ 2 * ε * σ) *
              (q_deg + ε * ∑ u ∈ (H.verts e).erase v, err u)) :=
          Finset.sum_le_sum fun e he ↦
            mul_le_mul_of_nonneg_left (hterm e he) (H.weight_nonneg e)
      _ = Real.exp ((r : ℝ) ^ 2 * ε * σ) * (q_deg * H.wdeg v + Yv) := by
          dsimp only [Yv, WHypergraph.wdeg, star]
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ by ring
          · rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ by ring
  have hexpand : (fun S : Finset E ↦ (resDeg H S v) ^ 2) =
      fun S ↦ ∑ e₁ ∈ star H v, ∑ e₂ ∈ star H v,
        (H.weight e₁ * H.weight e₂) * (edgeSurvInd H e₁ S * edgeSurvInd H e₂ S) := by
    ext S
    unfold resDeg
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ by ring
  rw [hexpand, prodExpect_sum]
  have hpair : ∀ e₁ ∈ star H v, ∀ e₂ ∈ star H v,
      prodExpect p (fun S ↦ (H.weight e₁ * H.weight e₂) *
        (edgeSurvInd H e₁ S * edgeSurvInd H e₂ S)) ≤
      (if Disjoint ((H.verts e₁).erase v) ((H.verts e₂).erase v) then 0 else
        H.weight e₁ * H.weight e₂) +
      prodExpect p (survInd H v) * Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) *
        (H.weight e₁ * ∏ f ∈ nbrs H e₁ \ star H v, (1 - p f)) *
        (H.weight e₂ * ∏ f ∈ nbrs H e₂ \ star H v, (1 - p f)) := by
    intro e₁ he₁ e₂ he₂
    have hv₁ : v ∈ H.verts e₁ := (Finset.mem_filter.mp he₁).2
    have hv₂ : v ∈ H.verts e₂ := (Finset.mem_filter.mp he₂).2
    rw [prodExpect_mul_left, prodExpect_edgeSurvInd_mul H p hv₁ hv₂]
    have hterm2_nn : 0 ≤ prodExpect p (survInd H v) * Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) *
        (H.weight e₁ * ∏ f ∈ nbrs H e₁ \ star H v, (1 - p f)) *
        (H.weight e₂ * ∏ f ∈ nbrs H e₂ \ star H v, (1 - p f)) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg hIv_bounds.1 (Real.exp_pos _).le) ?_) ?_
      · exact mul_nonneg (H.weight_nonneg e₁)
          (Finset.prod_nonneg fun f _ ↦ sub_nonneg.mpr (hp01 f).2)
      · exact mul_nonneg (H.weight_nonneg e₂)
          (Finset.prod_nonneg fun f _ ↦ sub_nonneg.mpr (hp01 f).2)
    by_cases hdisj : Disjoint ((H.verts e₁).erase v) ((H.verts e₂).erase v)
    · rw [ite_eq_left hdisj, zero_add]
      set A₁ := nbrs H e₁ \ star H v
      set A₂ := nbrs H e₂ \ star H v
      have hprod_id : (∏ f ∈ A₁ ∪ A₂, (1 - p f)) * (∏ f ∈ A₁ ∩ A₂, (1 - p f)) =
          (∏ f ∈ A₁, (1 - p f)) * (∏ f ∈ A₂, (1 - p f)) := Finset.prod_union_inter
      have hinter_sum : ∑ f ∈ A₁ ∩ A₂, p f ≤ (r : ℝ) ^ 2 * ε * σ := by
        have hpoint : ∀ f ∈ A₁ ∩ A₂,
            p f ≤ ∑ u₁ ∈ (H.verts e₁).erase v, ∑ u₂ ∈ (H.verts e₂).erase v,
              if u₁ ∈ H.verts f ∧ u₂ ∈ H.verts f then p f else 0 := by
          intro f hf
          have hf1 : f ∈ A₁ := (Finset.mem_inter.mp hf).1
          have hf2 : f ∈ A₂ := (Finset.mem_inter.mp hf).2
          have hv_nf : v ∉ H.verts f := by
            have := (Finset.mem_sdiff.mp hf1).2
            simpa [star] using this
          have hnd1 : ¬ Disjoint (H.verts e₁) (H.verts f) := by
            have := (Finset.mem_sdiff.mp hf1).1
            simpa [nbrs] using this
          have hnd2 : ¬ Disjoint (H.verts e₂) (H.verts f) := by
            have := (Finset.mem_sdiff.mp hf2).1
            simpa [nbrs] using this
          obtain ⟨u₁, hu₁e, hu₁f⟩ := Finset.not_disjoint_iff.mp hnd1
          obtain ⟨u₂, hu₂e, hu₂f⟩ := Finset.not_disjoint_iff.mp hnd2
          have hu₁ : u₁ ∈ (H.verts e₁).erase v :=
            Finset.mem_erase.mpr ⟨fun h ↦ hv_nf (h ▸ hu₁f), hu₁e⟩
          have hu₂ : u₂ ∈ (H.verts e₂).erase v :=
            Finset.mem_erase.mpr ⟨fun h ↦ hv_nf (h ▸ hu₂f), hu₂e⟩
          calc p f = (if u₁ ∈ H.verts f ∧ u₂ ∈ H.verts f then p f else 0) := by
                simp [hu₁f, hu₂f]
            _ ≤ ∑ u₂' ∈ (H.verts e₂).erase v,
                if u₁ ∈ H.verts f ∧ u₂' ∈ H.verts f then p f else 0 :=
                Finset.single_le_sum
                  (f := fun u₂' ↦ if u₁ ∈ H.verts f ∧ u₂' ∈ H.verts f then p f else 0)
                  (fun _ _ ↦ by split_ifs <;> [exact (hp_bounds f).1; exact le_rfl]) hu₂
            _ ≤ ∑ u₁' ∈ (H.verts e₁).erase v, ∑ u₂' ∈ (H.verts e₂).erase v,
                if u₁' ∈ H.verts f ∧ u₂' ∈ H.verts f then p f else 0 :=
                Finset.single_le_sum
                  (f := fun u₁' ↦ ∑ u₂' ∈ (H.verts e₂).erase v,
                    if u₁' ∈ H.verts f ∧ u₂' ∈ H.verts f then p f else 0)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                    by split_ifs <;> [exact (hp_bounds f).1; exact le_rfl]) hu₁
        have hcard1 : (((H.verts e₁).erase v).card : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast (Finset.card_le_card (Finset.erase_subset v _)).trans_eq (H.uniform e₁)
        have hcard2 : (((H.verts e₂).erase v).card : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast (Finset.card_le_card (Finset.erase_subset v _)).trans_eq (H.uniform e₂)
        calc ∑ f ∈ A₁ ∩ A₂, p f
            ≤ ∑ f ∈ A₁ ∩ A₂, ∑ u₁ ∈ (H.verts e₁).erase v, ∑ u₂ ∈ (H.verts e₂).erase v,
                if u₁ ∈ H.verts f ∧ u₂ ∈ H.verts f then p f else 0 :=
              Finset.sum_le_sum hpoint
          _ ≤ ∑ f : E, ∑ u₁ ∈ (H.verts e₁).erase v, ∑ u₂ ∈ (H.verts e₂).erase v,
                if u₁ ∈ H.verts f ∧ u₂ ∈ H.verts f then p f else 0 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ ↦ ?_
              exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                by split_ifs <;> [exact (hp_bounds f).1; exact le_rfl]
          _ = ∑ u₁ ∈ (H.verts e₁).erase v, ∑ u₂ ∈ (H.verts e₂).erase v,
                (ε / D) * H.wcodeg u₁ u₂ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
              simp only [WHypergraph.wcodeg, p, Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ ↦ ?_
              split_ifs <;> ring
          _ ≤ ∑ u₁ ∈ (H.verts e₁).erase v, ∑ _u₂ ∈ (H.verts e₂).erase v, (ε * σ) := by
              refine Finset.sum_le_sum fun u₁ hu₁ ↦ Finset.sum_le_sum fun u₂ hu₂ ↦ ?_
              have hne : u₁ ≠ u₂ := fun h ↦ Finset.disjoint_left.mp hdisj hu₁ (h ▸ hu₂)
              rw [div_mul_eq_mul_div, div_le_iff₀ hD]
              have := mul_le_mul_of_nonneg_left (hI3a u₁ u₂ hne) hε_pos.le
              linarith
          _ ≤ (r : ℝ) * ((r : ℝ) * (ε * σ)) := by
              calc ∑ u₁ ∈ (H.verts e₁).erase v, ∑ _u₂ ∈ (H.verts e₂).erase v, (ε * σ)
                  ≤ ∑ _u₁ ∈ (H.verts e₁).erase v, ((r : ℝ) * (ε * σ)) := by
                    refine Finset.sum_le_sum fun _ _ ↦ ?_
                    rw [Finset.sum_const, nsmul_eq_mul]
                    exact mul_le_mul_of_nonneg_right hcard2 (mul_nonneg hε_pos.le hσ_pos.le)
                _ ≤ (r : ℝ) * ((r : ℝ) * (ε * σ)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    exact mul_le_mul_of_nonneg_right hcard1
                      (mul_nonneg hr_pos.le (mul_nonneg hε_pos.le hσ_pos.le))
          _ = (r : ℝ) ^ 2 * ε * σ := by ring
      have hinter_ge : Real.exp (-2 * (r : ℝ) ^ 2 * ε * σ) ≤ ∏ f ∈ A₁ ∩ A₂, (1 - p f) := by
        calc Real.exp (-2 * (r : ℝ) ^ 2 * ε * σ)
            ≤ Real.exp (-2 * ∑ f ∈ A₁ ∩ A₂, p f) := by
              apply Real.exp_le_exp.mpr; linarith
          _ ≤ ∏ f ∈ A₁ ∩ A₂, (1 - p f) :=
              exp_neg_two_sum_le_prod_one_sub _ fun f _ ↦ hp_bounds f
      have hunion_nn : 0 ≤ ∏ f ∈ A₁ ∪ A₂, (1 - p f) :=
        Finset.prod_nonneg fun f _ ↦ sub_nonneg.mpr (hp01 f).2
      have hunion_le : ∏ f ∈ A₁ ∪ A₂, (1 - p f) ≤
          Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) *
            (∏ f ∈ A₁, (1 - p f)) * (∏ f ∈ A₂, (1 - p f)) := by
        have h1 : (∏ f ∈ A₁ ∪ A₂, (1 - p f)) * Real.exp (-2 * (r : ℝ) ^ 2 * ε * σ) ≤
            (∏ f ∈ A₁, (1 - p f)) * (∏ f ∈ A₂, (1 - p f)) := by
          rw [← hprod_id]
          exact mul_le_mul_of_nonneg_left hinter_ge hunion_nn
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * (r : ℝ) ^ 2 * ε * σ)).le
        have hcancel : Real.exp (-2 * (r : ℝ) ^ 2 * ε * σ) *
            Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) = 1 := by
          rw [← Real.exp_add]
          have : -2 * (r : ℝ) ^ 2 * ε * σ + 2 * (r : ℝ) ^ 2 * ε * σ = 0 := by ring
          rw [this, Real.exp_zero]
        have h3 : (∏ f ∈ A₁ ∪ A₂, (1 - p f)) * Real.exp (-2 * (r : ℝ) ^ 2 * ε * σ) *
            Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) = ∏ f ∈ A₁ ∪ A₂, (1 - p f) := by
          rw [mul_assoc, hcancel, mul_one]
        linarith [show (∏ f ∈ A₁, (1 - p f)) * (∏ f ∈ A₂, (1 - p f)) *
            Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) =
            Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) *
              (∏ f ∈ A₁, (1 - p f)) * (∏ f ∈ A₂, (1 - p f)) by ring]
      have hmult : (H.weight e₁ * H.weight e₂) *
          (prodExpect p (survInd H v) * ∏ f ∈ A₁ ∪ A₂, (1 - p f)) ≤
          (H.weight e₁ * H.weight e₂) * (prodExpect p (survInd H v) *
            (Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) *
              (∏ f ∈ A₁, (1 - p f)) * (∏ f ∈ A₂, (1 - p f)))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hunion_le hIv_bounds.1)
          (mul_nonneg (H.weight_nonneg e₁) (H.weight_nonneg e₂))
      linarith
    · rw [ite_eq_right hdisj]
      have hprod_le1 : ∏ f ∈ (nbrs H e₁ \ star H v) ∪ (nbrs H e₂ \ star H v), (1 - p f) ≤ 1 :=
        Finset.prod_le_one₀ (fun f _ ↦ sub_nonneg.mpr (hp01 f).2)
          (fun f _ ↦ by linarith [(hp_bounds f).1])
      have h1 : prodExpect p (survInd H v) *
          ∏ f ∈ (nbrs H e₁ \ star H v) ∪ (nbrs H e₂ \ star H v), (1 - p f) ≤ 1 := by
        have hnn : 0 ≤ ∏ f ∈ (nbrs H e₁ \ star H v) ∪ (nbrs H e₂ \ star H v), (1 - p f) :=
          Finset.prod_nonneg fun f _ ↦ sub_nonneg.mpr (hp01 f).2
        nlinarith
      have h2 : (H.weight e₁ * H.weight e₂) * (prodExpect p (survInd H v) *
          ∏ f ∈ (nbrs H e₁ \ star H v) ∪ (nbrs H e₂ \ star H v), (1 - p f)) ≤
          H.weight e₁ * H.weight e₂ := by
        have hnn := mul_nonneg (H.weight_nonneg e₁) (H.weight_nonneg e₂)
        nlinarith
      linarith
  have hcaseA : ∑ e₁ ∈ star H v, ∑ e₂ ∈ star H v,
      (if Disjoint ((H.verts e₁).erase v) ((H.verts e₂).erase v) then (0 : ℝ) else
        H.weight e₁ * H.weight e₂) ≤ 2 * (r : ℝ) * σ * D ^ 2 := by
    calc ∑ e₁ ∈ star H v, ∑ e₂ ∈ star H v,
          (if Disjoint ((H.verts e₁).erase v) ((H.verts e₂).erase v) then (0 : ℝ) else
            H.weight e₁ * H.weight e₂)
        ≤ ∑ e₁ ∈ star H v, H.weight e₁ * ((r : ℝ) * σ * D) := by
          refine Finset.sum_le_sum fun e₁ he₁ ↦ ?_
          have hinner : ∑ e₂ ∈ star H v,
              (if Disjoint ((H.verts e₁).erase v) ((H.verts e₂).erase v) then (0 : ℝ) else
                H.weight e₁ * H.weight e₂) ≤
              H.weight e₁ * ∑ u ∈ (H.verts e₁).erase v, H.wcodeg u v := by
            have h1 : ∑ e₂ ∈ star H v,
                (if Disjoint ((H.verts e₁).erase v) ((H.verts e₂).erase v) then (0 : ℝ) else
                  H.weight e₁ * H.weight e₂) ≤
                ∑ e₂ ∈ star H v, H.weight e₁ *
                  ∑ u ∈ (H.verts e₁).erase v,
                    if u ∈ H.verts e₂ then H.weight e₂ else 0 := by
              refine Finset.sum_le_sum fun e₂ _ ↦ ?_
              by_cases hdisj : Disjoint ((H.verts e₁).erase v) ((H.verts e₂).erase v)
              · rw [ite_eq_left hdisj]
                exact mul_nonneg (H.weight_nonneg e₁) (Finset.sum_nonneg fun _ _ ↦
                  by split_ifs <;> [exact H.weight_nonneg e₂; exact le_rfl])
              · rw [ite_eq_right hdisj]
                refine mul_le_mul_of_nonneg_left ?_ (H.weight_nonneg e₁)
                obtain ⟨u, hu₁, hu₂⟩ := Finset.not_disjoint_iff.mp hdisj
                have hu₂' : u ∈ H.verts e₂ := Finset.mem_of_mem_erase hu₂
                calc H.weight e₂ = (if u ∈ H.verts e₂ then H.weight e₂ else 0) := by
                      simp [hu₂']
                  _ ≤ ∑ u' ∈ (H.verts e₁).erase v,
                      if u' ∈ H.verts e₂ then H.weight e₂ else 0 :=
                      Finset.single_le_sum
                        (f := fun u' ↦ if u' ∈ H.verts e₂ then H.weight e₂ else 0)
                        (fun _ _ ↦ by split_ifs <;> [exact H.weight_nonneg e₂; exact le_rfl]) hu₁
            calc _ ≤ ∑ e₂ ∈ star H v, H.weight e₁ *
                  ∑ u ∈ (H.verts e₁).erase v,
                    if u ∈ H.verts e₂ then H.weight e₂ else 0 := h1
              _ = H.weight e₁ * ∑ u ∈ (H.verts e₁).erase v, H.wcodeg u v := by
                  rw [← Finset.mul_sum, Finset.sum_comm]
                  congr 1
                  refine Finset.sum_congr rfl fun u _ ↦ ?_
                  simp only [WHypergraph.wcodeg, star, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
                  by_cases hv₂ : v ∈ H.verts e₂ <;> by_cases hu₂ : u ∈ H.verts e₂ <;>
                    simp [hv₂, hu₂]
          have hcodeg_le : ∑ u ∈ (H.verts e₁).erase v, H.wcodeg u v ≤ (r : ℝ) * σ * D := by
            have hcard : (((H.verts e₁).erase v).card : ℝ) ≤ (r : ℝ) := by
              exact_mod_cast (Finset.card_le_card (Finset.erase_subset v _)).trans_eq (H.uniform e₁)
            calc ∑ u ∈ (H.verts e₁).erase v, H.wcodeg u v
                ≤ ∑ _u ∈ (H.verts e₁).erase v, (σ * D) :=
                  Finset.sum_le_sum fun u hu ↦ hI3a u v (Finset.ne_of_mem_erase hu)
              _ = (((H.verts e₁).erase v).card : ℝ) * (σ * D) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (r : ℝ) * (σ * D) :=
                  mul_le_mul_of_nonneg_right hcard (mul_nonneg hσ_pos.le hD.le)
              _ = (r : ℝ) * σ * D := by ring
          exact hinner.trans (mul_le_mul_of_nonneg_left hcodeg_le (H.weight_nonneg e₁))
      _ = H.wdeg v * ((r : ℝ) * σ * D) := by rw [← Finset.sum_mul, WHypergraph.wdeg, star]
      _ ≤ (2 * D) * ((r : ℝ) * σ * D) := by
          have hw2D : H.wdeg v ≤ 2 * D := by have := hI1 v; nlinarith
          exact mul_le_mul_of_nonneg_right hw2D (by positivity)
      _ = 2 * (r : ℝ) * σ * D ^ 2 := by ring
  calc ∑ e₁ ∈ star H v, prodExpect p (fun S ↦ ∑ e₂ ∈ star H v,
        (H.weight e₁ * H.weight e₂) * (edgeSurvInd H e₁ S * edgeSurvInd H e₂ S))
      = ∑ e₁ ∈ star H v, ∑ e₂ ∈ star H v,
          prodExpect p (fun S ↦ (H.weight e₁ * H.weight e₂) *
            (edgeSurvInd H e₁ S * edgeSurvInd H e₂ S)) :=
        Finset.sum_congr rfl fun e₁ _ ↦ prodExpect_sum p (star H v) _
    _ ≤ ∑ e₁ ∈ star H v, ∑ e₂ ∈ star H v,
          ((if Disjoint ((H.verts e₁).erase v) ((H.verts e₂).erase v) then (0 : ℝ) else
            H.weight e₁ * H.weight e₂) +
          prodExpect p (survInd H v) * Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) *
            (H.weight e₁ * ∏ f ∈ nbrs H e₁ \ star H v, (1 - p f)) *
            (H.weight e₂ * ∏ f ∈ nbrs H e₂ \ star H v, (1 - p f))) :=
        Finset.sum_le_sum fun e₁ he₁ ↦ Finset.sum_le_sum fun e₂ he₂ ↦ hpair e₁ he₁ e₂ he₂
    _ = (∑ e₁ ∈ star H v, ∑ e₂ ∈ star H v,
          if Disjoint ((H.verts e₁).erase v) ((H.verts e₂).erase v) then (0 : ℝ) else
            H.weight e₁ * H.weight e₂) +
        prodExpect p (survInd H v) * Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) * Xv ^ 2 := by
        simp only [Finset.sum_add_distrib]
        congr 1
        have hfact : ∑ e₁ ∈ star H v, ∑ e₂ ∈ star H v,
            prodExpect p (survInd H v) * Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) *
              (H.weight e₁ * ∏ f ∈ nbrs H e₁ \ star H v, (1 - p f)) *
              (H.weight e₂ * ∏ f ∈ nbrs H e₂ \ star H v, (1 - p f)) =
            prodExpect p (survInd H v) * Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) *
              (∑ e₁ ∈ star H v, ∑ e₂ ∈ star H v,
                (H.weight e₁ * ∏ f ∈ nbrs H e₁ \ star H v, (1 - p f)) *
                (H.weight e₂ * ∏ f ∈ nbrs H e₂ \ star H v, (1 - p f))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₂ _ ↦ by ring
        rw [hfact, ← Finset.sum_mul_sum, ← sq]
    _ ≤ 2 * (r : ℝ) * σ * D ^ 2 +
          prodExpect p (survInd H v) * Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) *
            (Real.exp ((r : ℝ) ^ 2 * ε * σ) * (q_deg * H.wdeg v + Yv)) ^ 2 := by
        have hsq := pow_le_pow_left₀ hXv_nn hXv_le 2
        have hcoeff : 0 ≤ prodExpect p (survInd H v) * Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) :=
          mul_nonneg hIv_bounds.1 (Real.exp_pos _).le
        linarith [mul_le_mul_of_nonneg_left hsq hcoeff]
    _ = prodExpect p (survInd H v) * Real.exp (4 * (r : ℝ) ^ 2 * ε * σ) *
          (q_deg * H.wdeg v + Yv) ^ 2 + 2 * (r : ℝ) * σ * D ^ 2 := by
        have hexp : Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) *
            Real.exp ((r : ℝ) ^ 2 * ε * σ) ^ 2 = Real.exp (4 * (r : ℝ) ^ 2 * ε * σ) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; push_cast; ring
        calc 2 * (r : ℝ) * σ * D ^ 2 +
              prodExpect p (survInd H v) * Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) *
                (Real.exp ((r : ℝ) ^ 2 * ε * σ) * (q_deg * H.wdeg v + Yv)) ^ 2
            = prodExpect p (survInd H v) *
                (Real.exp (2 * (r : ℝ) ^ 2 * ε * σ) * Real.exp ((r : ℝ) ^ 2 * ε * σ) ^ 2) *
                (q_deg * H.wdeg v + Yv) ^ 2 + 2 * (r : ℝ) * σ * D ^ 2 := by ring
          _ = prodExpect p (survInd H v) * Real.exp (4 * (r : ℝ) ^ 2 * ε * σ) *
                (q_deg * H.wdeg v + Yv) ^ 2 + 2 * (r : ℝ) * σ * D ^ 2 := by rw [hexp]

/-- Single-vertex upper bound on `E[survInd v * (resDeg v - D')^2]`. -/
private lemma prodExpect_resDeg_dev_sq_single_le (H : WHypergraph V E r) (hr : 2 ≤ r)
    {D ε δ σ : ℝ} (hD : 0 < D)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (16 * (r : ℝ)))
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1 / (2 * (r : ℝ)))
    (hI1 : ∀ v, H.wdeg v ≤ (1 + δ) * D)
    (hI3a : ∀ u v : V, u ≠ v → H.wcodeg u v ≤ σ * D)
    (hI3b : ∀ e : E, H.weight e ≤ σ * D) (v : V)
    (hYv : 0 ≤ ε * ∑ e ∈ star H v, H.weight e *
        ∑ u ∈ (H.verts e).erase v, |H.wdeg u - D| / D ∧
      ε * ∑ e ∈ star H v, H.weight e *
        ∑ u ∈ (H.verts e).erase v, |H.wdeg u - D| / D ≤ D) :
    let p : E → ℝ := fun e ↦ ε * H.weight e / D
    let q_deg : ℝ := Real.exp (-ε * ((r : ℝ) - 1))
    let D' : ℝ := D * q_deg
    let Yv : ℝ := ε * ∑ e ∈ star H v, H.weight e *
        ∑ u ∈ (H.verts e).erase v, |H.wdeg u - D| / D
    prodExpect p (fun S ↦ survInd H v S * (resDeg H S v - D') ^ 2) ≤
      |H.wdeg v - D| * D + 18 * (4 * (r : ℝ) ^ 2 * ε * σ) * D ^ 2 +
      5 * D * Yv + 4 * (δ + σ) * D ^ 2 + 2 * (r : ℝ) * σ * D ^ 2 := by
  intro p q_deg D' Yv
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrε_le : (r : ℝ) * ε ≤ 1 / 16 := by
    have h1 := mul_le_mul_of_nonneg_left hε_le hr_pos.le
    have h2 : (r : ℝ) * (1 / (16 * (r : ℝ))) = 1 / 16 := by field_simp
    linarith only [h1, h2]
  have hε_small : ε ≤ 1 / 16 := by nlinarith only [hrε_le, hr2, hε_pos]
  have hrσ_le : (r : ℝ) * σ ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hσ_le hr_pos.le
    have h2 : (r : ℝ) * (1 / (2 * (r : ℝ))) = 1 / 2 := by field_simp
    linarith only [h1, h2]
  have hσ_small : σ ≤ 1 / 4 := by nlinarith only [hrσ_le, hr2, hσ_pos]
  set κ := 4 * (r : ℝ) ^ 2 * ε * σ
  have hκ_nn : 0 ≤ κ := by positivity
  have hκ_le : κ ≤ 1 / 2 := by
    have h1 : κ = 4 * ((r : ℝ) * ε) * ((r : ℝ) * σ) := by dsimp only [κ]; ring
    have h2 : 4 * ((r : ℝ) * ε) * ((r : ℝ) * σ) ≤ 4 * (1 / 16) * (1 / 2) :=
      mul_le_mul (by linarith only [hrε_le]) hrσ_le (mul_nonneg hr_pos.le hσ_pos.le) (by norm_num)
    linarith only [h1, h2]
  have hp01 : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := fun e ↦ by
    refine ⟨div_nonneg (mul_nonneg hε_pos.le (H.weight_nonneg e)) hD.le, ?_⟩
    rw [div_le_iff₀ hD]
    have h1 := mul_le_mul_of_nonneg_left (hI3b e) hε_pos.le
    have h2 : ε * σ ≤ 1 := by nlinarith only [hε_small, hσ_small, hε_pos, hσ_pos]
    have h3 := mul_le_mul_of_nonneg_right h2 hD.le
    linarith only [h1, h3]
  have hq_le1 : q_deg ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hr2, hε_pos])
  have hq_pos : 0 < q_deg := Real.exp_pos _
  have hD'_le : D' ≤ D := mul_le_of_le_one_right hD.le hq_le1
  have hD'_pos : 0 < D' := mul_pos hD hq_pos
  have hIv_le1 : prodExpect p (survInd H v) ≤ 1 := by
    rw [prodExpect_survInd]
    exact Finset.prod_le_one₀ (fun e _ ↦ sub_nonneg.mpr (hp01 e).2)
      (fun e _ ↦ by linarith only [(hp01 e).1])
  have hsplit_v : (fun S : Finset E ↦ survInd H v S * (resDeg H S v - D') ^ 2) =
      fun S ↦ (resDeg H S v) ^ 2 - 2 * D' * resDeg H S v + D' ^ 2 * survInd H v S := by
    ext S
    by_cases hS : Disjoint (star H v) S
    · simp only [survInd, ite_eq_left hS]; ring
    · simp only [survInd, ite_eq_right hS, zero_mul, mul_zero, add_zero]
      have hzero : resDeg H S v = 0 := by
        unfold resDeg
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hve : v ∈ H.verts e := (Finset.mem_filter.mp he).2
        have hnd : ¬ Disjoint (nbrs H e) S := fun h ↦
          hS (Finset.disjoint_of_subset_left (star_subset_nbrs H hve) h)
        simp [edgeSurvInd, hnd]
      rw [hzero]; ring
  rw [hsplit_v, prodExpect_add, prodExpect_sub, prodExpect_mul_left, prodExpect_mul_left]
  have hres_ge := prodExpect_resDeg_ge H hr hD hε_pos hε_le hδ_pos hδ_le hσ_pos hσ_le
    hI1 hI3a hI3b v
  have hres_sq_le := prodExpect_resDeg_sq_le H hr hD hε_pos hε_le hδ_pos hδ_le hσ_pos hσ_le
    hI1 hI3a hI3b v
  have hexp_κ : Real.exp κ ≤ 1 + 2 * κ := exp_le_one_add_two_mul κ hκ_nn hκ_le
  have hexp_κ_ge1 : 1 ≤ Real.exp κ := Real.one_le_exp hκ_nn
  have hcombine : prodExpect p (survInd H v) * Real.exp κ * (q_deg * H.wdeg v + Yv) ^ 2 -
      2 * D' * (prodExpect p (survInd H v) * q_deg * (1 - (δ + σ)) * H.wdeg v) +
      D' ^ 2 * prodExpect p (survInd H v) =
      prodExpect p (survInd H v) *
        ((q_deg * H.wdeg v - D') ^ 2 + (Real.exp κ - 1) * (q_deg * H.wdeg v + Yv) ^ 2 +
          2 * q_deg * H.wdeg v * Yv + Yv ^ 2 + 2 * D' * q_deg * (δ + σ) * H.wdeg v) := by
    ring
  have hw_nn : 0 ≤ H.wdeg v := H.wdeg_nonneg v
  have hw_le2D : H.wdeg v ≤ 2 * D := by
    have := hI1 v; nlinarith only [this, hδ_le, hD]
  have hinner_nn : 0 ≤ (q_deg * H.wdeg v - D') ^ 2 +
      (Real.exp κ - 1) * (q_deg * H.wdeg v + Yv) ^ 2 +
      2 * q_deg * H.wdeg v * Yv + Yv ^ 2 + 2 * D' * q_deg * (δ + σ) * H.wdeg v := by
    have h1 : 0 ≤ (q_deg * H.wdeg v - D') ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (Real.exp κ - 1) * (q_deg * H.wdeg v + Yv) ^ 2 :=
      mul_nonneg (by linarith only [hexp_κ_ge1]) (sq_nonneg _)
    have h3 : 0 ≤ 2 * q_deg * H.wdeg v * Yv :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq_pos.le) hw_nn) hYv.1
    have h4 : 0 ≤ Yv ^ 2 := sq_nonneg _
    have h5 : 0 ≤ 2 * D' * q_deg * (δ + σ) * H.wdeg v :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD'_pos.le) hq_pos.le)
        (by linarith only [hδ_pos, hσ_pos])) hw_nn
    linarith only [h1, h2, h3, h4, h5]
  have hp1 : (q_deg * H.wdeg v - D') ^ 2 ≤ |H.wdeg v - D| * D := by
    have h1 : (q_deg * H.wdeg v - D') ^ 2 = q_deg ^ 2 * (H.wdeg v - D) ^ 2 := by
      dsimp only [D']; ring
    have h2 : q_deg ^ 2 ≤ 1 := by nlinarith only [hq_pos, hq_le1]
    have h3 : (H.wdeg v - D) ^ 2 = |H.wdeg v - D| * |H.wdeg v - D| := by
      rw [← sq, sq_abs]
    have h4 : |H.wdeg v - D| ≤ D := by
      rw [abs_le]; have := hI1 v; constructor <;> nlinarith only [hw_nn, this, hδ_le, hD]
    have h5 : (H.wdeg v - D) ^ 2 ≤ |H.wdeg v - D| * D := by
      rw [h3]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    rw [h1]
    exact (mul_le_of_le_one_left (sq_nonneg _) h2).trans h5
  have hp2 : (Real.exp κ - 1) * (q_deg * H.wdeg v + Yv) ^ 2 ≤ 18 * κ * D ^ 2 := by
    have h1 : q_deg * H.wdeg v + Yv ≤ 3 * D := by
      have hqw : q_deg * H.wdeg v ≤ 1 * (2 * D) :=
        mul_le_mul hq_le1 hw_le2D hw_nn (by norm_num)
      linarith only [hqw, hYv.2]
    have h2 : 0 ≤ q_deg * H.wdeg v + Yv :=
      add_nonneg (mul_nonneg hq_pos.le hw_nn) hYv.1
    have h3 : (q_deg * H.wdeg v + Yv) ^ 2 ≤ 9 * D ^ 2 := by
      have := pow_le_pow_left₀ h2 h1 2
      linarith only [this]
    have h5 : Real.exp κ - 1 ≤ 2 * κ := by linarith only [hexp_κ]
    have h6 := mul_le_mul h5 h3 (sq_nonneg _) (by linarith only [hκ_nn])
    linarith only [h6]
  have hp3 : 2 * q_deg * H.wdeg v * Yv + Yv ^ 2 ≤ 5 * D * Yv := by
    have h1 : q_deg * H.wdeg v ≤ 2 * D := by
      have := mul_le_mul hq_le1 hw_le2D hw_nn (by norm_num)
      linarith only [this]
    have h2 : 2 * q_deg * H.wdeg v * Yv ≤ 4 * D * Yv := by
      have := mul_le_mul_of_nonneg_right h1 hYv.1
      linarith only [this]
    have h3 : Yv ^ 2 ≤ D * Yv := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hYv.2 hYv.1
    linarith only [h2, h3]
  have hp4 : 2 * D' * q_deg * (δ + σ) * H.wdeg v ≤ 4 * (δ + σ) * D ^ 2 := by
    have h1 : D' * q_deg ≤ D := by
      have := mul_le_mul hD'_le hq_le1 hq_pos.le hD.le
      linarith only [this]
    have h2 : 2 * (D' * q_deg) * H.wdeg v ≤ 4 * D ^ 2 := by
      have := mul_le_mul h1 hw_le2D hw_nn hD.le
      linarith only [this]
    have h3 : 2 * D' * q_deg * (δ + σ) * H.wdeg v = (δ + σ) * (2 * (D' * q_deg) * H.wdeg v) := by
      ring
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith only [hδ_pos, hσ_pos] : (0 : ℝ) ≤ δ + σ)
    linarith only [h3, h4]
  have hmul_Iv : prodExpect p (survInd H v) *
      ((q_deg * H.wdeg v - D') ^ 2 + (Real.exp κ - 1) * (q_deg * H.wdeg v + Yv) ^ 2 +
        2 * q_deg * H.wdeg v * Yv + Yv ^ 2 + 2 * D' * q_deg * (δ + σ) * H.wdeg v) ≤
      (q_deg * H.wdeg v - D') ^ 2 + (Real.exp κ - 1) * (q_deg * H.wdeg v + Yv) ^ 2 +
        2 * q_deg * H.wdeg v * Yv + Yv ^ 2 + 2 * D' * q_deg * (δ + σ) * H.wdeg v :=
    mul_le_of_le_one_left hinner_nn hIv_le1
  have hsub_le : -2 * D' * prodExpect p (fun S ↦ resDeg H S v) ≤
      -2 * D' * (prodExpect p (survInd H v) * q_deg * (1 - (δ + σ)) * H.wdeg v) := by
    have := mul_le_mul_of_nonneg_left hres_ge (by linarith only [hD'_pos] : (0 : ℝ) ≤ 2 * D')
    linarith only [this]
  linarith only [hres_sq_le, hsub_le, hcombine, hmul_Iv, hp1, hp2, hp3, hp4]

private lemma prodExpect_sum_resDeg_dev_sq_le (H : WHypergraph V E r) (hr : 2 ≤ r)
    {D ε δ σ : ℝ} (hD : 0 < D)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (16 * (r : ℝ)))
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1 / (2 * (r : ℝ)))
    (hI1 : ∀ v, H.wdeg v ≤ (1 + δ) * D)
    (hI2 : ∑ v : V, |H.wdeg v - D| ≤ δ * (Fintype.card V : ℝ) * D)
    (hI3a : ∀ u v : V, u ≠ v → H.wcodeg u v ≤ σ * D)
    (hI3b : ∀ e : E, H.weight e ≤ σ * D) :
    let p : E → ℝ := fun e ↦ ε * H.weight e / D
    let q_deg : ℝ := Real.exp (-ε * ((r : ℝ) - 1))
    let D' : ℝ := D * q_deg
    prodExpect p (fun S ↦ ∑ v : V, survInd H v S * (resDeg H S v - D') ^ 2) ≤
      (40 * δ + 60 * (r : ℝ) * σ) * (Fintype.card V : ℝ) * D' ^ 2 := by
  intro p q_deg D'
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_eq : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hrε_le : (r : ℝ) * ε ≤ 1 / 16 := by
    have h1 := mul_le_mul_of_nonneg_left hε_le hr_pos.le
    have h2 : (r : ℝ) * (1 / (16 * (r : ℝ))) = 1 / 16 := by field_simp
    linarith only [h1, h2]
  have hq_ge_half : (1 / 2 : ℝ) ≤ q_deg := by
    have h1 := one_sub_le_exp_neg (ε * ((r : ℝ) - 1))
    have h2 : -(ε * ((r : ℝ) - 1)) = -ε * ((r : ℝ) - 1) := by ring
    rw [h2] at h1
    nlinarith only [h1, hrε_le, hε_pos]
  let err : V → ℝ := fun u ↦ |H.wdeg u - D| / D
  have herr_bounds : ∀ u : V, 0 ≤ err u ∧ err u ≤ 1 := by
    intro u
    refine ⟨div_nonneg (abs_nonneg _) hD.le, ?_⟩
    rw [div_le_iff₀ hD, one_mul, abs_le]
    have h1 := H.wdeg_nonneg u
    have h2 := hI1 u
    constructor <;> nlinarith only [h1, h2, hδ_le, hD]
  let Y : V → ℝ := fun v ↦
    ε * ∑ e ∈ star H v, H.weight e * ∑ u ∈ (H.verts e).erase v, err u
  have hY_eq : ∀ v : V, Y v = ε * ∑ u ∈ Finset.univ.erase v, err u * H.wcodeg u v := by
    intro v
    dsimp only [Y]
    congr 1
    have h1 : ∑ e ∈ star H v, H.weight e * ∑ u ∈ (H.verts e).erase v, err u =
        ∑ e : E, ∑ u ∈ Finset.univ.erase v,
          if u ∈ H.verts e ∧ v ∈ H.verts e then err u * H.weight e else 0 := by
      rw [star, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hv : v ∈ H.verts e
      · rw [ite_eq_left hv, Finset.mul_sum]
        have hinner : (∑ u ∈ Finset.univ.erase v,
              if u ∈ H.verts e ∧ v ∈ H.verts e then err u * H.weight e else 0) =
            ∑ u ∈ (H.verts e).erase v, err u * H.weight e := by
          rw [← Finset.sum_filter]
          congr 1; ext u; simp [hv]
        rw [hinner]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      · rw [ite_eq_right hv]
        symm
        refine Finset.sum_eq_zero fun u _ ↦ by simp [hv]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [WHypergraph.wcodeg, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring
  have hY_bounds : ∀ v : V, 0 ≤ Y v ∧ Y v ≤ D := by
    intro v
    rw [hY_eq v]
    constructor
    · refine mul_nonneg hε_pos.le (Finset.sum_nonneg fun u _ ↦ ?_)
      exact mul_nonneg (herr_bounds u).1 (H.wcodeg_nonneg u v)
    · calc ε * ∑ u ∈ Finset.univ.erase v, err u * H.wcodeg u v
          ≤ ε * ∑ u ∈ Finset.univ.erase v, (1 * H.wcodeg u v) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) hε_pos.le
            exact mul_le_mul_of_nonneg_right (herr_bounds u).2 (H.wcodeg_nonneg u v)
        _ = (ε * ((r : ℝ) - 1)) * H.wdeg v := by
            simp only [one_mul, H.sum_wcodeg_erase, hr1_eq]; ring
        _ ≤ (1 / 2) * (2 * D) :=
            mul_le_mul (by nlinarith only [hrε_le, hε_pos])
              (by have := hI1 v; nlinarith only [this, hδ_le, hD]) (H.wdeg_nonneg v) (by norm_num)
        _ = D := by ring
  have hsum_Y : ∑ v : V, Y v ≤ δ * (Fintype.card V : ℝ) * D := by
    simp_rw [hY_eq]
    rw [← Finset.mul_sum]
    have hswap : ∑ v : V, ∑ u ∈ Finset.univ.erase v, err u * H.wcodeg u v =
        ∑ u : V, err u * (((r - 1 : ℕ) : ℝ) * H.wdeg u) := by
      have h1 : ∀ v : V, ∑ u ∈ Finset.univ.erase v, err u * H.wcodeg u v =
          ∑ u : V, if u ≠ v then err u * H.wcodeg u v else 0 := by
        intro v
        rw [← Finset.sum_filter]
        congr 1; ext u; simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have h2 : (∑ v : V, if u ≠ v then err u * H.wcodeg u v else 0) =
          ∑ v ∈ Finset.univ.erase u, err u * H.wcodeg v u := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext v; simp [ne_comm]) fun v _ ↦ by rw [H.wcodeg_comm]
      rw [h2, ← Finset.mul_sum, H.sum_wcodeg_erase]
    rw [hswap]
    have hsum_err : ∑ u : V, err u ≤ δ * (Fintype.card V : ℝ) := by
      simp only [err, ← Finset.sum_div]
      rw [div_le_iff₀ hD]
      exact hI2
    calc ε * ∑ u : V, err u * (((r - 1 : ℕ) : ℝ) * H.wdeg u)
        ≤ ε * ∑ u : V, err u * (((r : ℝ) - 1) * ((1 + δ) * D)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) hε_pos.le
          rw [hr1_eq]
          refine mul_le_mul_of_nonneg_left ?_ (herr_bounds u).1
          exact mul_le_mul_of_nonneg_left (hI1 u) (by linarith only [hr2])
      _ = (ε * ((r : ℝ) - 1) * (1 + δ)) * D * ∑ u : V, err u := by
          rw [← Finset.sum_mul]; ring
      _ ≤ 1 * D * (δ * (Fintype.card V : ℝ)) := by
          have hcoef : ε * ((r : ℝ) - 1) * (1 + δ) ≤ 1 := by
            have h1 : ε * ((r : ℝ) - 1) ≤ 1 / 16 := by nlinarith only [hrε_le, hε_pos]
            have h2 : 0 ≤ ε * ((r : ℝ) - 1) := by nlinarith only [hε_pos, hr2]
            nlinarith only [h1, h2, hδ_le]
          have hnn : 0 ≤ ∑ u : V, err u := Finset.sum_nonneg fun u _ ↦ (herr_bounds u).1
          have h1 : (ε * ((r : ℝ) - 1) * (1 + δ)) * D ≤ 1 * D :=
            mul_le_mul_of_nonneg_right hcoef hD.le
          have h2 : (ε * ((r : ℝ) - 1) * (1 + δ)) * D * ∑ u : V, err u ≤
              1 * D * ∑ u : V, err u :=
            mul_le_mul_of_nonneg_right h1 hnn
          have h3 := mul_le_mul_of_nonneg_left hsum_err hD.le
          linarith only [h2, h3]
      _ = δ * (Fintype.card V : ℝ) * D := by ring
  rw [prodExpect_sum]
  have hsum_le : ∑ v : V, prodExpect p (fun S ↦ survInd H v S * (resDeg H S v - D') ^ 2) ≤
      (10 * δ + 15 * (r : ℝ) * σ) * (Fintype.card V : ℝ) * D ^ 2 := by
    calc ∑ v : V, prodExpect p (fun S ↦ survInd H v S * (resDeg H S v - D') ^ 2)
        ≤ ∑ v : V, (|H.wdeg v - D| * D + 18 * (4 * (r : ℝ) ^ 2 * ε * σ) * D ^ 2 +
            5 * D * Y v + 4 * (δ + σ) * D ^ 2 + 2 * (r : ℝ) * σ * D ^ 2) :=
          Finset.sum_le_sum fun v _ ↦
            prodExpect_resDeg_dev_sq_single_le H hr hD hε_pos hε_le hδ_pos hδ_le hσ_pos hσ_le
              hI1 hI3a hI3b v (hY_bounds v)
      _ = (∑ v : V, |H.wdeg v - D|) * D +
          18 * (4 * (r : ℝ) ^ 2 * ε * σ) * (Fintype.card V : ℝ) * D ^ 2 +
          5 * D * (∑ v : V, Y v) +
          4 * (δ + σ) * (Fintype.card V : ℝ) * D ^ 2 +
          2 * (r : ℝ) * σ * (Fintype.card V : ℝ) * D ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ (δ * (Fintype.card V : ℝ) * D) * D +
          18 * (4 * (r : ℝ) ^ 2 * ε * σ) * (Fintype.card V : ℝ) * D ^ 2 +
          5 * D * (δ * (Fintype.card V : ℝ) * D) +
          4 * (δ + σ) * (Fintype.card V : ℝ) * D ^ 2 +
          2 * (r : ℝ) * σ * (Fintype.card V : ℝ) * D ^ 2 := by
          gcongr
      _ ≤ (10 * δ + 15 * (r : ℝ) * σ) * (Fintype.card V : ℝ) * D ^ 2 := by
          have hκ_r : 18 * (4 * (r : ℝ) ^ 2 * ε * σ) ≤ 9 * (r : ℝ) * σ := by
            have h1 : 18 * (4 * (r : ℝ) ^ 2 * ε * σ) = (72 * ((r : ℝ) * ε)) * ((r : ℝ) * σ) := by
              ring
            have h2 : 72 * ((r : ℝ) * ε) ≤ 9 := by linarith only [hrε_le]
            rw [h1, mul_assoc (9 : ℝ)]
            exact mul_le_mul_of_nonneg_right h2 (mul_nonneg hr_pos.le hσ_pos.le)
          have h4σ : 4 * σ ≤ 4 * (r : ℝ) * σ := by nlinarith only [hr2, hσ_pos]
          have hND2 : 0 ≤ (Fintype.card V : ℝ) * D ^ 2 :=
            mul_nonneg (Nat.cast_nonneg _) (sq_nonneg D)
          have hcoef : δ + 18 * (4 * (r : ℝ) ^ 2 * ε * σ) + 5 * δ + 4 * (δ + σ) + 2 * (r : ℝ) * σ ≤
              10 * δ + 15 * (r : ℝ) * σ := by linarith only [hκ_r, h4σ]
          have hrew : (δ * (Fintype.card V : ℝ) * D) * D +
              18 * (4 * (r : ℝ) ^ 2 * ε * σ) * (Fintype.card V : ℝ) * D ^ 2 +
              5 * D * (δ * (Fintype.card V : ℝ) * D) +
              4 * (δ + σ) * (Fintype.card V : ℝ) * D ^ 2 +
              2 * (r : ℝ) * σ * (Fintype.card V : ℝ) * D ^ 2 =
              (δ + 18 * (4 * (r : ℝ) ^ 2 * ε * σ) + 5 * δ + 4 * (δ + σ) + 2 * (r : ℝ) * σ) *
                ((Fintype.card V : ℝ) * D ^ 2) := by ring
          have hstep := mul_le_mul_of_nonneg_right hcoef hND2
          have hrew2 : (10 * δ + 15 * (r : ℝ) * σ) * (Fintype.card V : ℝ) * D ^ 2 =
              (10 * δ + 15 * (r : ℝ) * σ) * ((Fintype.card V : ℝ) * D ^ 2) := by ring
          linarith only [hrew, hrew2, hstep]
  have hD2_le : D ^ 2 ≤ 4 * D' ^ 2 := by
    have hD_le : D ≤ 2 * D' := by dsimp only [D']; nlinarith only [hq_ge_half, hD]
    have := pow_le_pow_left₀ hD.le hD_le 2
    linarith only [this]
  have hcoef_nn : 0 ≤ (10 * δ + 15 * (r : ℝ) * σ) * (Fintype.card V : ℝ) :=
    mul_nonneg (by nlinarith only [hδ_pos, hr_pos, hσ_pos]) (Nat.cast_nonneg _)
  calc ∑ v : V, prodExpect p (fun S ↦ survInd H v S * (resDeg H S v - D') ^ 2)
      ≤ (10 * δ + 15 * (r : ℝ) * σ) * (Fintype.card V : ℝ) * D ^ 2 := hsum_le
    _ ≤ (10 * δ + 15 * (r : ℝ) * σ) * (Fintype.card V : ℝ) * (4 * D' ^ 2) :=
        mul_le_mul_of_nonneg_left hD2_le hcoef_nn
    _ = (40 * δ + 60 * (r : ℝ) * σ) * (Fintype.card V : ℝ) * D' ^ 2 := by ring

private def induce (H : WHypergraph V E r) (V'' : Finset V) (E'' : Finset E)
    (hE'' : ∀ e ∈ E'', H.verts e ⊆ V'') :
    WHypergraph {v : V // v ∈ V''} {e : E // e ∈ E''} r where
  verts e := Finset.univ.filter (fun v : {v // v ∈ V''} ↦ v.1 ∈ H.verts e.1)
  uniform e := by
    have himg : (Finset.univ.filter (fun v : {v // v ∈ V''} ↦ v.1 ∈ H.verts e.1)).image
        Subtype.val = H.verts e.1 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      constructor
      · rintro ⟨y, _, hy, rfl⟩; exact hy
      · intro hx; exact ⟨x, hE'' e.1 e.2 hx, hx, rfl⟩
    calc (Finset.univ.filter (fun v : {v // v ∈ V''} ↦ v.1 ∈ H.verts e.1)).card
        = ((Finset.univ.filter (fun v : {v // v ∈ V''} ↦ v.1 ∈ H.verts e.1)).image
            Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ = (H.verts e.1).card := by rw [himg]
      _ = r := H.uniform e.1
  weight e := H.weight e.1
  weight_nonneg e := H.weight_nonneg e.1

private lemma induce_wdeg_eq (H : WHypergraph V E r) (V'' : Finset V) (E'' : Finset E)
    (hE'' : ∀ e ∈ E'', H.verts e ⊆ V'') (v : {v : V // v ∈ V''}) :
    (induce H V'' E'' hE'').wdeg v =
      ∑ e ∈ E''.filter (fun e ↦ v.1 ∈ H.verts e), H.weight e := by
  unfold WHypergraph.wdeg induce
  dsimp only
  refine Finset.sum_nbij (fun e ↦ e.1) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨e.2, he⟩
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter] at he
    exact ⟨⟨e, he.1⟩, by simp [he.2], rfl⟩
  · intro e _; rfl

private lemma induce_wcodeg_le (H : WHypergraph V E r) (V'' : Finset V) (E'' : Finset E)
    (hE'' : ∀ e ∈ E'', H.verts e ⊆ V'') (u v : {v : V // v ∈ V''}) :
    (induce H V'' E'' hE'').wcodeg u v ≤ H.wcodeg u.1 v.1 := by
  unfold WHypergraph.wcodeg induce
  dsimp only
  have heq : ∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ E''} ↦
        u ∈ Finset.univ.filter (fun x : {x // x ∈ V''} ↦ x.1 ∈ H.verts e.1) ∧
        v ∈ Finset.univ.filter (fun x : {x // x ∈ V''} ↦ x.1 ∈ H.verts e.1)), H.weight e.1 =
      ∑ e ∈ E''.filter (fun e ↦ u.1 ∈ H.verts e ∧ v.1 ∈ H.verts e), H.weight e := by
    refine Finset.sum_nbij (fun e ↦ e.1) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨e.2, he⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter] at he
      refine ⟨⟨e, he.1⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact he.2
    · intro e _; rfl
  rw [heq]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ ↦ H.weight_nonneg e)
  intro e he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact he.2

private lemma induce_wdeg_le_resDeg (H : WHypergraph V E r) (S : Finset E)
    (V'' : Finset V) (hV'' : V'' ⊆ survVerts H S)
    (E'' : Finset E) (hE'' : ∀ e ∈ E'', H.verts e ⊆ V'') (v : {v : V // v ∈ V''}) :
    (induce H V'' E'' hE'').wdeg v ≤ resDeg H S v.1 := by
  rw [induce_wdeg_eq]
  unfold resDeg
  have h1 : ∑ e ∈ star H v.1, H.weight e * edgeSurvInd H e S =
      ∑ e ∈ (star H v.1).filter (fun e ↦ Disjoint (nbrs H e) S), H.weight e := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ by unfold edgeSurvInd; split_ifs <;> ring
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ ↦ H.weight_nonneg e)
  intro e he
  simp only [Finset.mem_filter, star, Finset.mem_univ, true_and] at he ⊢
  refine ⟨he.2, (verts_subset_survVerts_iff H S e).mp ?_⟩
  exact (hE'' e he.1).trans hV''

private lemma sum_resDeg_sub_induce_wdeg_le (H : WHypergraph V E r) (S : Finset E)
    (V'' : Finset V) (hV'' : V'' ⊆ survVerts H S)
    (E'' : Finset E) (hE''_def : E'' = Finset.univ.filter (fun e ↦ H.verts e ⊆ V''))
    (hE'' : ∀ e ∈ E'', H.verts e ⊆ V'') :
    ∑ v : {v : V // v ∈ V''}, (resDeg H S v.1 - (induce H V'' E'' hE'').wdeg v) ≤
      (r : ℝ) * ∑ u ∈ survVerts H S \ V'', resDeg H S u := by
  let badE : Finset E := Finset.univ.filter (fun e ↦ Disjoint (nbrs H e) S ∧ ¬ H.verts e ⊆ V'')
  have hdiff : ∀ v : {v : V // v ∈ V''},
      resDeg H S v.1 - (induce H V'' E'' hE'').wdeg v =
        ∑ e ∈ badE.filter (fun e ↦ v.1 ∈ H.verts e), H.weight e := by
    intro v
    rw [induce_wdeg_eq]
    unfold resDeg
    have h1 : ∑ e ∈ star H v.1, H.weight e * edgeSurvInd H e S =
        ∑ e ∈ (star H v.1).filter (fun e ↦ Disjoint (nbrs H e) S), H.weight e := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ by unfold edgeSurvInd; split_ifs <;> ring
    rw [h1]
    have hsub : E''.filter (fun e ↦ v.1 ∈ H.verts e) ⊆
        (star H v.1).filter (fun e ↦ Disjoint (nbrs H e) S) := by
      intro e he
      simp only [Finset.mem_filter, star, Finset.mem_univ, true_and] at he ⊢
      exact ⟨he.2, (verts_subset_survVerts_iff H S e).mp ((hE'' e he.1).trans hV'')⟩
    have hsdiff : ((star H v.1).filter (fun e ↦ Disjoint (nbrs H e) S)) \
        (E''.filter (fun e ↦ v.1 ∈ H.verts e)) = badE.filter (fun e ↦ v.1 ∈ H.verts e) := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_filter, star, badE, hE''_def, Finset.mem_univ,
        true_and]
      tauto
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  simp_rw [hdiff]
  have hsum_v : ∑ v : {v : V // v ∈ V''}, ∑ e ∈ badE.filter (fun e ↦ v.1 ∈ H.verts e), H.weight e =
      ∑ v ∈ V'', ∑ e ∈ badE.filter (fun e ↦ v ∈ H.verts e), H.weight e := by
    refine Finset.sum_nbij (fun v ↦ v.1) (fun v _ ↦ v.2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsum_v]
  calc ∑ v ∈ V'', ∑ e ∈ badE.filter (fun e ↦ v ∈ H.verts e), H.weight e
      ≤ ∑ v : V, ∑ e ∈ badE.filter (fun e ↦ v ∈ H.verts e), H.weight e := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦
          Finset.sum_nonneg fun e _ ↦ H.weight_nonneg e
    _ = ∑ e ∈ badE, (r : ℝ) * H.weight e := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have h1 : (∑ v : V, if v ∈ H.verts e then H.weight e else 0) =
            ∑ _v ∈ H.verts e, H.weight e := by
          rw [← Finset.sum_filter]
          congr 1; ext v; simp
        rw [h1, Finset.sum_const, H.uniform e, nsmul_eq_mul]
    _ = (r : ℝ) * ∑ e ∈ badE, H.weight e := by rw [← Finset.mul_sum]
    _ ≤ (r : ℝ) * ∑ u ∈ survVerts H S \ V'', resDeg H S u := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
        have hbad_le : ∑ e ∈ badE, H.weight e ≤
            ∑ e ∈ badE, ∑ u ∈ survVerts H S \ V'',
              if u ∈ H.verts e then H.weight e * edgeSurvInd H e S else 0 := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          have hdisj : Disjoint (nbrs H e) S := (Finset.mem_filter.mp he).2.1
          have hnot : ¬ H.verts e ⊆ V'' := (Finset.mem_filter.mp he).2.2
          have hsubV : H.verts e ⊆ survVerts H S := (verts_subset_survVerts_iff H S e).mpr hdisj
          rw [Finset.not_subset] at hnot
          obtain ⟨u, hue, huV''⟩ := hnot
          have hu : u ∈ survVerts H S \ V'' := Finset.mem_sdiff.mpr ⟨hsubV hue, huV''⟩
          calc H.weight e = (if u ∈ H.verts e then H.weight e * edgeSurvInd H e S else 0) := by
                simp [hue, edgeSurvInd, hdisj]
            _ ≤ ∑ u' ∈ survVerts H S \ V'',
                if u' ∈ H.verts e then H.weight e * edgeSurvInd H e S else 0 :=
                Finset.single_le_sum
                  (f := fun u' ↦ if u' ∈ H.verts e then H.weight e * edgeSurvInd H e S else 0)
                  (fun u' _ ↦ by
                    split_ifs
                    · exact mul_nonneg (H.weight_nonneg e) (by simp [edgeSurvInd, hdisj])
                    · exact le_rfl) hu
        calc ∑ e ∈ badE, H.weight e
            ≤ ∑ e ∈ badE, ∑ u ∈ survVerts H S \ V'',
                if u ∈ H.verts e then H.weight e * edgeSurvInd H e S else 0 := hbad_le
          _ ≤ ∑ e : E, ∑ u ∈ survVerts H S \ V'',
                if u ∈ H.verts e then H.weight e * edgeSurvInd H e S else 0 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦
                Finset.sum_nonneg fun u _ ↦ by
                  split_ifs
                  · exact mul_nonneg (H.weight_nonneg e) (by unfold edgeSurvInd; split_ifs <;> norm_num)
                  · exact le_rfl
          _ = ∑ u ∈ survVerts H S \ V'', resDeg H S u := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              unfold resDeg star
              rw [Finset.sum_filter]

end NibbleHelpers

section NibbleMain

/-- Expectation bound for the 4-term Markov selector in one nibble round. -/
private lemma nibble_select_sample_raw {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {r : ℕ} (H : WHypergraph V E r) (hr : 2 ≤ r)
    {D ε δ δ' σ : ℝ} (hD : 0 < D) (hN : 0 < Fintype.card V)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (16 * (r : ℝ)))
    (hδ'_pos : 0 < δ')
    (hδ_pos : 0 < δ) (hδ_q : δ ≤ 1 / 4)
    (hδ_d24 : δ ≤ δ' / 24) (hδ_eta : δ ≤ (δ' ^ 3 / (64 * (r : ℝ))) / 320)
    (hσ_pos : 0 < σ) (hσ_2r : σ ≤ 1 / (2 * (r : ℝ)))
    (hσ_e3 : σ ≤ ε ^ 3 / (64 * (r : ℝ))) (hσ_d2 : σ ≤ δ' ^ 2 / 768)
    (hσ_d48 : σ ≤ δ' / 48) (hσ_eta : σ ≤ (δ' ^ 3 / (64 * (r : ℝ))) / (480 * (r : ℝ)))
    (hI1 : ∀ v, H.wdeg v ≤ (1 + δ) * D)
    (hI2 : ∑ v : V, |H.wdeg v - D| ≤ δ * (Fintype.card V : ℝ) * D)
    (hI3a : ∀ u v : V, u ≠ v → H.wcodeg u v ≤ σ * D)
    (hI3b : ∀ e : E, H.weight e ≤ σ * D) :
    let p : E → ℝ := fun e ↦ ε * H.weight e / D
    let μS : ℝ := ∑ e : E, p e
    let N : ℝ := (Fintype.card V : ℝ)
    let q : ℝ := Real.exp (-ε)
    let D' : ℝ := D * Real.exp (-ε * ((r : ℝ) - 1))
    let ηD : ℝ := δ' ^ 3 / (64 * (r : ℝ))
    ∃ S : Finset E,
      ((S.card : ℝ) - μS) ^ 2 ≤ ((ε / 2) * (ε / (r : ℝ)) * N) ^ 2 ∧
      conflicts H S ≤ 4 * (r : ℝ) * ε * (1 + δ) ^ 2 * (ε / (r : ℝ)) * N ∧
      (((survVerts H S).card : ℝ) - q * N) ^ 2 ≤ ((δ' / 4) * N) ^ 2 ∧
      ∑ v : V, survInd H v S * (resDeg H S v - D') ^ 2 ≤ ηD * N * D' ^ 2 := by
  intro p μS N q D' ηD
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hε_small : ε ≤ 1 / 16 := by
    have : (16 : ℝ) ≤ 16 * (r : ℝ) := by linarith only [hr2]
    exact hε_le.trans (one_div_le_one_div_of_le (by norm_num) this)
  have hσ_q : σ ≤ 1 / 4 := by
    have : (4 : ℝ) ≤ 2 * (r : ℝ) := by linarith only [hr2]
    exact hσ_2r.trans (one_div_le_one_div_of_le (by norm_num) this)
  have hp01 : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := fun e ↦ by
    refine ⟨div_nonneg (mul_nonneg hε_pos.le (H.weight_nonneg e)) hD.le, ?_⟩
    rw [div_le_iff₀ hD]
    have h1 := mul_le_mul_of_nonneg_left (hI3b e) hε_pos.le
    have h2 : ε * σ ≤ 1 := by nlinarith only [hε_small, hσ_q, hε_pos, hσ_pos]
    have h3 := mul_le_mul_of_nonneg_right h2 hD.le
    linarith only [h1, h3]
  have hD'_pos : 0 < D' := mul_pos hD (Real.exp_pos _)
  have hηD_pos : 0 < ηD := by positivity
  have hN_inv : 1 / N ≤ 2 * σ :=
    H.one_div_card_le_of_hyp hr hD hN (by linarith only [hδ_q]) hI2 hI3a
  have hμS_ub : μS ≤ (1 + δ) * (ε / (r : ℝ)) * N := by
    have hμS_eq : μS = (ε / ((r : ℝ) * D)) * ∑ v : V, H.wdeg v := by
      rw [H.sum_wdeg]
      dsimp only [μS, p]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      field_simp
    have hsum_deg_ub : ∑ v : V, H.wdeg v ≤ (1 + δ) * N * D := by
      calc ∑ v : V, H.wdeg v ≤ ∑ _v : V, ((1 + δ) * D) := Finset.sum_le_sum fun v _ ↦ hI1 v
        _ = (1 + δ) * N * D := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [hμS_eq]
    have h2 := mul_le_mul_of_nonneg_left hsum_deg_ub (by positivity : (0 : ℝ) ≤ ε / ((r : ℝ) * D))
    have h3 : ε / ((r : ℝ) * D) * ((1 + δ) * N * D) = (1 + δ) * (ε / (r : ℝ)) * N := by field_simp
    linarith only [h2, h3]
  let d1 : ℝ := ((ε / 2) * (ε / (r : ℝ)) * N) ^ 2
  let d2 : ℝ := 4 * (r : ℝ) * ε * (1 + δ) ^ 2 * (ε / (r : ℝ)) * N
  let d3 : ℝ := ((δ' / 4) * N) ^ 2
  let d4 : ℝ := ηD * N * D' ^ 2
  have hd1 : 0 < d1 := by positivity
  have hd2 : 0 < d2 := by positivity
  have hd3 : 0 < d3 := by positivity
  have hd4 : 0 < d4 := by positivity
  let T1 : Finset E → ℝ := fun S ↦ ((S.card : ℝ) - μS) ^ 2 / d1
  let T2 : Finset E → ℝ := fun S ↦ conflicts H S / d2
  let T3 : Finset E → ℝ := fun S ↦ (((survVerts H S).card : ℝ) - q * N) ^ 2 / d3
  let T4 : Finset E → ℝ := fun S ↦ (∑ v : V, survInd H v S * (resDeg H S v - D') ^ 2) / d4
  have hET1 : prodExpect p T1 ≤ 1 / 4 := by
    have h1 : T1 = fun S ↦ d1⁻¹ * ((S.card : ℝ) - μS) ^ 2 := by ext S; dsimp only [T1]; ring
    rw [h1, prodExpect_mul_left, prodExpect_card_dev_sq, inv_mul_le_iff₀ hd1]
    have hvar : ∑ e : E, p e * (1 - p e) ≤ μS :=
      Finset.sum_le_sum fun e _ ↦ by have hpe := hp01 e; nlinarith only [hpe.1, hpe.2]
    have hvar2 : ∑ e : E, p e * (1 - p e) ≤ 2 * (ε / (r : ℝ)) * N := by
      have hnn : 0 ≤ (ε / (r : ℝ)) * N := by positivity
      have hle : (1 + δ) * ((ε / (r : ℝ)) * N) ≤ 2 * ((ε / (r : ℝ)) * N) :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ_q]) hnn
      linarith only [hvar, hμS_ub, hle]
    have hN_ge : 1 ≤ 2 * σ * N := by rw [div_le_iff₀ hNpos] at hN_inv; linarith only [hN_inv]
    have hstep : 2 * (ε / (r : ℝ)) * N ≤ 2 * (ε / (r : ℝ)) * N * (2 * σ * N) := by
      have hnn : 0 ≤ 2 * (ε / (r : ℝ)) * N := by positivity
      calc 2 * (ε / (r : ℝ)) * N = 2 * (ε / (r : ℝ)) * N * 1 := (mul_one _).symm
        _ ≤ 2 * (ε / (r : ℝ)) * N * (2 * σ * N) := mul_le_mul_of_nonneg_left hN_ge hnn
    have h64 : 64 * (r : ℝ) * σ ≤ ε ^ 3 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 64 * (r : ℝ))] at hσ_e3
      linarith only [hσ_e3]
    have hstep2 : 2 * (ε / (r : ℝ)) * N * (2 * σ * N) ≤ d1 * (1 / 4) := by
      have hrew2 : 2 * (ε / (r : ℝ)) * N * (2 * σ * N) =
          (64 * (r : ℝ) * σ * (ε * N ^ 2)) / (16 * (r : ℝ) ^ 2) := by field_simp; ring
      rw [hrew2, div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (r : ℝ) ^ 2)]
      have hrew3 : d1 * (1 / 4) * (16 * (r : ℝ) ^ 2) = ε ^ 3 * (ε * N ^ 2) := by
        dsimp only [d1]; field_simp; ring
      rw [hrew3]
      exact mul_le_mul_of_nonneg_right h64 (mul_nonneg hε_pos.le (sq_nonneg N))
    linarith only [hvar2, hstep, hstep2]
  have hET2 : prodExpect p T2 ≤ 1 / 4 := by
    have h1 : T2 = fun S ↦ d2⁻¹ * conflicts H S := by ext S; dsimp only [T2]; ring
    rw [h1, prodExpect_mul_left, inv_mul_le_iff₀ hd2]
    have hconf := prodExpect_conflicts_le H hD hε_pos.le hI1
    have h3 := mul_le_mul_of_nonneg_left hμS_ub
      (mul_nonneg (mul_nonneg hr_pos.le hε_pos.le) (by linarith only [hδ_pos] : (0 : ℝ) ≤ 1 + δ))
    have h4 : (r : ℝ) * ε * (1 + δ) * ((1 + δ) * (ε / (r : ℝ)) * N) = d2 * (1 / 4) := by
      dsimp only [d2]; ring
    linarith only [hconf, h3, h4]
  have hET3 : prodExpect p T3 ≤ 1 / 4 := by
    have h1 : T3 = fun S ↦ d3⁻¹ * (((survVerts H S).card : ℝ) - q * N) ^ 2 := by
      ext S; dsimp only [T3]; ring
    rw [h1, prodExpect_mul_left, inv_mul_le_iff₀ hd3]
    have hV := prodExpect_survVerts_dev_sq_le H hr hD hN hε_pos hε_le hδ_pos hδ_q
      hσ_pos hσ_q hI1 hI2 hI3a hI3b
    have hcoef : 6 * σ + (δ + 2 * σ) ^ 2 ≤ (δ' / 4) ^ 2 * (1 / 4) := by
      have h6 : 6 * σ ≤ δ' ^ 2 / 128 := by linarith only [hσ_d2]
      have hds2 : (δ + 2 * σ) ^ 2 ≤ (δ' / 12) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hδ_pos, hσ_pos]) (by linarith only [hδ_d24, hσ_d48]) 2
      have hnum : δ' ^ 2 / 128 + (δ' / 12) ^ 2 ≤ (δ' / 4) ^ 2 * (1 / 4) := by
        have hsq : 0 ≤ δ' ^ 2 := sq_nonneg δ'
        linarith only [hsq]
      linarith only [h6, hds2, hnum]
    have hrew : d3 * (1 / 4) = ((δ' / 4) ^ 2 * (1 / 4)) * N ^ 2 := by dsimp only [d3]; ring
    rw [hrew]
    exact hV.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg N))
  have hET4 : prodExpect p T4 ≤ 1 / 4 := by
    have h1 : T4 = fun S ↦ d4⁻¹ * ∑ v : V, survInd H v S * (resDeg H S v - D') ^ 2 := by
      ext S; dsimp only [T4]; ring
    rw [h1, prodExpect_mul_left, inv_mul_le_iff₀ hd4]
    have hD_exp := prodExpect_sum_resDeg_dev_sq_le H hr hD hε_pos hε_le hδ_pos hδ_q
      hσ_pos hσ_2r hI1 hI2 hI3a hI3b
    have h60 : 60 * (r : ℝ) * σ ≤ ηD / 8 := by
      have h1 := mul_le_mul_of_nonneg_left hσ_eta (by linarith only [hr_pos] : (0 : ℝ) ≤ 60 * (r : ℝ))
      have h2 : 60 * (r : ℝ) * ((δ' ^ 3 / (64 * (r : ℝ))) / (480 * (r : ℝ))) = ηD / 8 := by
        dsimp only [ηD]; field_simp; ring
      linarith only [h1, h2]
    have hδ40 : 40 * δ ≤ ηD / 8 := by
      dsimp only [ηD]; linarith only [hδ_eta]
    have hcoef : 40 * δ + 60 * (r : ℝ) * σ ≤ ηD * (1 / 4) := by linarith only [hδ40, h60]
    have hmul : (40 * δ + 60 * (r : ℝ) * σ) * N * D' ^ 2 ≤ d4 * (1 / 4) := by
      have h2 := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hNpos.le (sq_nonneg D'))
      have h3 : (40 * δ + 60 * (r : ℝ) * σ) * N * D' ^ 2 =
          (40 * δ + 60 * (r : ℝ) * σ) * (N * D' ^ 2) := by ring
      have h4 : d4 * (1 / 4) = ηD * (1 / 4) * (N * D' ^ 2) := by dsimp only [d4]; ring
      linarith only [h2, h3, h4]
    exact hD_exp.trans hmul
  let F : Finset E → ℝ := fun S ↦ T1 S + T2 S + T3 S + T4 S
  have hEF : prodExpect p F ≤ 1 := by
    dsimp only [F]
    rw [prodExpect_add, prodExpect_add, prodExpect_add]
    linarith only [hET1, hET2, hET3, hET4]
  obtain ⟨S, hFS⟩ := exists_le_prodExpect hp01 F
  have hT1_nn : 0 ≤ T1 S := div_nonneg (sq_nonneg _) hd1.le
  have hT2_nn : 0 ≤ T2 S := div_nonneg (conflicts_nonneg H S) hd2.le
  have hT3_nn : 0 ≤ T3 S := div_nonneg (sq_nonneg _) hd3.le
  have hT4_nn : 0 ≤ T4 S := div_nonneg (Finset.sum_nonneg fun v _ ↦
    mul_nonneg (by unfold survInd; split_ifs <;> norm_num) (sq_nonneg _)) hd4.le
  have hFS' : T1 S + T2 S + T3 S + T4 S ≤ 1 := hFS.trans hEF
  exact ⟨S,
    (div_le_one hd1).mp (by linarith only [hFS', hT2_nn, hT3_nn, hT4_nn]),
    (div_le_one hd2).mp (by linarith only [hFS', hT1_nn, hT3_nn, hT4_nn]),
    (div_le_one hd3).mp (by linarith only [hFS', hT1_nn, hT2_nn, hT4_nn]),
    (div_le_one hd4).mp (by linarith only [hFS', hT1_nn, hT2_nn, hT3_nn])⟩

/-- Probabilistic selection step of one nibble round: finds a deterministic sample `S : Finset E`
simultaneously controlling `|isolated H S|`, `|survVerts H S|`, and `∑_{v ∈ V'} (resDeg - D')^2`. -/
private lemma nibble_select_sample {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {r : ℕ} (H : WHypergraph V E r) (hr : 2 ≤ r)
    {D ε δ δ' σ : ℝ} (hD : 0 < D) (hN : 0 < Fintype.card V)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (16 * (r : ℝ)))
    (hδ'_pos : 0 < δ')
    (hδ_pos : 0 < δ) (hδ_q : δ ≤ 1 / 4) (hδ_e : δ ≤ ε / 2)
    (hδ_d24 : δ ≤ δ' / 24) (hδ_eta : δ ≤ (δ' ^ 3 / (64 * (r : ℝ))) / 320)
    (hσ_pos : 0 < σ) (hσ_2r : σ ≤ 1 / (2 * (r : ℝ)))
    (hσ_e3 : σ ≤ ε ^ 3 / (64 * (r : ℝ))) (hσ_d2 : σ ≤ δ' ^ 2 / 768)
    (hσ_d48 : σ ≤ δ' / 48) (hσ_eta : σ ≤ (δ' ^ 3 / (64 * (r : ℝ))) / (480 * (r : ℝ)))
    (hI1 : ∀ v, H.wdeg v ≤ (1 + δ) * D)
    (hI2 : ∑ v : V, |H.wdeg v - D| ≤ δ * (Fintype.card V : ℝ) * D)
    (hI3a : ∀ u v : V, u ≠ v → H.wcodeg u v ≤ σ * D)
    (hI3b : ∀ e : E, H.weight e ≤ σ * D) :
    let q : ℝ := Real.exp (-ε)
    let D' : ℝ := D * Real.exp (-ε * ((r : ℝ) - 1))
    let ηD : ℝ := δ' ^ 3 / (64 * (r : ℝ))
    ∃ S : Finset E,
      (1 - 9 * (r : ℝ) * ε) * (ε / (r : ℝ)) * (Fintype.card V : ℝ) ≤ ((isolated H S).card : ℝ) ∧
      (q - δ' / 4) * (Fintype.card V : ℝ) ≤ ((survVerts H S).card : ℝ) ∧
      ∑ v ∈ survVerts H S, (resDeg H S v - D') ^ 2 ≤ ηD * (Fintype.card V : ℝ) * D' ^ 2 := by
  intro q D' ηD
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hN
  set N : ℝ := (Fintype.card V : ℝ)
  set p : E → ℝ := fun e ↦ ε * H.weight e / D
  set μS : ℝ := ∑ e : E, p e
  have hμS_lb : (1 - δ) * (ε / (r : ℝ)) * N ≤ μS := by
    have hμS_eq : μS = (ε / ((r : ℝ) * D)) * ∑ v : V, H.wdeg v := by
      rw [H.sum_wdeg]
      dsimp only [μS, p]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      field_simp
    have hsum_deg_lb : (1 - δ) * N * D ≤ ∑ v : V, H.wdeg v := by
      have h1 : ∑ v : V, (D - H.wdeg v) ≤ ∑ v : V, |H.wdeg v - D| :=
        Finset.sum_le_sum fun v _ ↦ by linarith [neg_le_abs (H.wdeg v - D)]
      have h2 : ∑ v : V, (D - H.wdeg v) = N * D - ∑ v : V, H.wdeg v := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith only [h1, h2, hI2]
    rw [hμS_eq]
    have h2 := mul_le_mul_of_nonneg_left hsum_deg_lb (by positivity : (0 : ℝ) ≤ ε / ((r : ℝ) * D))
    have h3 : ε / ((r : ℝ) * D) * ((1 - δ) * N * D) = (1 - δ) * (ε / (r : ℝ)) * N := by field_simp
    linarith only [h2, h3]
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ := nibble_select_sample_raw H hr hD hN hε_pos hε_le hδ'_pos
    hδ_pos hδ_q hδ_d24 hδ_eta hσ_pos hσ_2r hσ_e3 hσ_d2 hσ_d48 hσ_eta hI1 hI2 hI3a hI3b
  refine ⟨S, ?_, ?_, ?_⟩
  · have habs : |(S.card : ℝ) - μS| ≤ (ε / 2) * (ε / (r : ℝ)) * N :=
      abs_le_of_sq_le_sq hS1 (by positivity)
    have hScard_lb : μS - (ε / 2) * (ε / (r : ℝ)) * N ≤ (S.card : ℝ) := by
      linarith only [(abs_le.mp habs).1]
    have hiso := card_isolated_ge H S
    have hconf_le : conflicts H S ≤ 8 * (r : ℝ) * ε * (ε / (r : ℝ)) * N := by
      have h1 : (1 + δ) ^ 2 ≤ 2 := by nlinarith only [hδ_pos, hδ_q]
      have hnn : 0 ≤ 4 * (r : ℝ) * ε * ((ε / (r : ℝ)) * N) := by positivity
      have h2 := mul_le_mul_of_nonneg_left h1 hnn
      have h3 : 4 * (r : ℝ) * ε * (1 + δ) ^ 2 * (ε / (r : ℝ)) * N =
          4 * (r : ℝ) * ε * ((ε / (r : ℝ)) * N) * (1 + δ) ^ 2 := by ring
      have h4 : 8 * (r : ℝ) * ε * (ε / (r : ℝ)) * N =
          4 * (r : ℝ) * ε * ((ε / (r : ℝ)) * N) * 2 := by ring
      linarith only [hS2, h2, h3, h4]
    have hpos : 0 ≤ (ε / (r : ℝ)) * N := by positivity
    have hcoef : 1 - 9 * (r : ℝ) * ε ≤ (1 - δ) - ε / 2 - 8 * (r : ℝ) * ε := by
      nlinarith only [hδ_e, hr2, hε_pos]
    have hstep := mul_le_mul_of_nonneg_right hcoef hpos
    linarith only [hiso, hScard_lb, hμS_lb, hconf_le, hstep]
  · have habs : |((survVerts H S).card : ℝ) - q * N| ≤ (δ' / 4) * N :=
      abs_le_of_sq_le_sq hS3 (by positivity)
    linarith only [(abs_le.mp habs).1]
  · have heq : ∑ v ∈ survVerts H S, (resDeg H S v - D') ^ 2 =
        ∑ v : V, survInd H v S * (resDeg H S v - D') ^ 2 := by
      rw [survVerts, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      unfold survInd; split_ifs <;> ring
    rw [heq]; exact hS4

/-- Deterministic cleanup step of one nibble round: deletes high-residual-degree vertices `B'`
from `survVerts H S` to form `V''` and verifies `(I1, I2, I3)` for the induced hypergraph `H''`. -/
private lemma nibble_cleanup {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {r : ℕ} (H : WHypergraph V E r) (hr : 2 ≤ r)
    {D ε δ δ' σ σ' : ℝ} (hD : 0 < D)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (16 * (r : ℝ)))
    (hδ_le : δ ≤ 1 / 4)
    (hδ'_pos : 0 < δ') (hδ'_le : δ' ≤ 1 / 4)
    (hσ'_pos : 0 < σ') (hσ_le : σ ≤ σ' / 2)
    (hI1 : ∀ v, H.wdeg v ≤ (1 + δ) * D)
    (hI3a : ∀ u v : V, u ≠ v → H.wcodeg u v ≤ σ * D)
    (hI3b : ∀ e : E, H.weight e ≤ σ * D)
    (S : Finset E)
    (hV'_lb : (Real.exp (-ε) - δ' / 4) * (Fintype.card V : ℝ) ≤ ((survVerts H S).card : ℝ))
    (hsum_V' : ∑ v ∈ survVerts H S, (resDeg H S v - D * Real.exp (-ε * ((r : ℝ) - 1))) ^ 2 ≤
      (δ' ^ 3 / (64 * (r : ℝ))) * (Fintype.card V : ℝ) *
        (D * Real.exp (-ε * ((r : ℝ) - 1))) ^ 2) :
    ∃ (V'' : Finset V) (E'' : Finset E) (hE'' : ∀ e ∈ E'', H.verts e ⊆ V''),
      V'' ⊆ survVerts H S ∧
      (Real.exp (-ε) - δ' / 2) * (Fintype.card V : ℝ) ≤ (V''.card : ℝ) ∧
      let D' := D * Real.exp (-ε * ((r : ℝ) - 1))
      let H'' := induce H V'' E'' hE''
      0 < D' ∧
      (∀ v, H''.wdeg v ≤ (1 + δ') * D') ∧
      (∑ v, |H''.wdeg v - D'| ≤ δ' * (Fintype.card {v // v ∈ V''} : ℝ) * D') ∧
      (∀ u v, u ≠ v → H''.wcodeg u v ≤ σ' * D') ∧
      (∀ e, H''.weight e ≤ σ' * D') := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  set N : ℝ := (Fintype.card V : ℝ)
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  set q : ℝ := Real.exp (-ε)
  set q_deg : ℝ := Real.exp (-ε * ((r : ℝ) - 1))
  set D' : ℝ := D * q_deg
  set ηD : ℝ := δ' ^ 3 / (64 * (r : ℝ))
  have hrε_le : (r : ℝ) * ε ≤ 1 / 16 := by
    have h1 := mul_le_mul_of_nonneg_left hε_le hr_pos.le
    have h2 : (r : ℝ) * (1 / (16 * (r : ℝ))) = 1 / 16 := by field_simp
    linarith
  have hε_small : ε ≤ 1 / 16 := by nlinarith
  have hq_deg_half : (1 / 2 : ℝ) ≤ q_deg := by
    have h1 := one_sub_le_exp_neg (ε * ((r : ℝ) - 1))
    have h2 : -(ε * ((r : ℝ) - 1)) = -ε * ((r : ℝ) - 1) := by ring
    rw [h2] at h1
    nlinarith
  have hD'_pos : 0 < D' := mul_pos hD (Real.exp_pos _)
  let B' : Finset V := (survVerts H S).filter (fun v ↦ (1 + δ') * D' < resDeg H S v)
  let V'' : Finset V := survVerts H S \ B'
  let E'' : Finset E := Finset.univ.filter (fun e ↦ H.verts e ⊆ V'')
  have hE'' : ∀ e ∈ E'', H.verts e ⊆ V'' := fun e he ↦ (Finset.mem_filter.mp he).2
  have hV''_sub : V'' ⊆ survVerts H S := Finset.sdiff_subset
  have hB'_sub : B' ⊆ survVerts H S := Finset.filter_subset _ _
  have hB'_card : (B'.card : ℝ) ≤ (ηD / δ' ^ 2) * N := by
    have h1 : (B'.card : ℝ) * (δ' * D') ^ 2 ≤ ∑ v ∈ survVerts H S, (resDeg H S v - D') ^ 2 := by
      calc (B'.card : ℝ) * (δ' * D') ^ 2
          = ∑ _v ∈ B', (δ' * D') ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ B', (resDeg H S v - D') ^ 2 := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hgt : (1 + δ') * D' < resDeg H S v := (Finset.mem_filter.mp hv).2
            exact pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ ≤ ∑ v ∈ survVerts H S, (resDeg H S v - D') ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hB'_sub fun _ _ _ ↦ sq_nonneg _
    have h3 : (B'.card : ℝ) * δ' ^ 2 * D' ^ 2 ≤ ηD * N * D' ^ 2 := by linarith
    have h4 : (B'.card : ℝ) * δ' ^ 2 ≤ ηD * N := le_of_mul_le_mul_right h3 (sq_pos_of_pos hD'_pos)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < δ' ^ 2)]
    exact h4
  have hη_over_d2 : ηD / δ' ^ 2 = δ' / (64 * (r : ℝ)) := by dsimp only [ηD]; field_simp
  have hV''_card_eq : (V''.card : ℝ) + (B'.card : ℝ) = ((survVerts H S).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hB'_sub
  have hV''_lb : (q - δ' / 2) * N ≤ (V''.card : ℝ) := by
    have h1 : ηD / δ' ^ 2 ≤ δ' / 4 := by
      rw [hη_over_d2]
      exact div_le_div_of_nonneg_left hδ'_pos.le (by norm_num) (by linarith)
    nlinarith
  have hV''_ge_quarter : (1 / 4 : ℝ) * N ≤ (V''.card : ℝ) := by
    have hq_ge : (1 / 2 : ℝ) ≤ q := by have := one_sub_le_exp_neg ε; linarith
    nlinarith
  let H'' := induce H V'' E'' hE''
  refine ⟨V'', E'', hE'', hV''_sub, hV''_lb, hD'_pos, ?_, ?_, ?_, ?_⟩
  · intro v
    have h1 := induce_wdeg_le_resDeg H S V'' hV''_sub E'' hE'' v
    have hnotB : v.1 ∉ B' := (Finset.mem_sdiff.mp v.2).2
    have hmemV' : v.1 ∈ survVerts H S := (Finset.mem_sdiff.mp v.2).1
    have hle : resDeg H S v.1 ≤ (1 + δ') * D' := by
      by_contra hgt
      push Not at hgt
      exact hnotB (Finset.mem_filter.mpr ⟨hmemV', hgt⟩)
    exact h1.trans hle
  · have htri : ∑ v : {v // v ∈ V''}, |H''.wdeg v - D'| ≤
        ∑ v : {v // v ∈ V''}, |resDeg H S v.1 - D'| +
        ∑ v : {v // v ∈ V''}, (resDeg H S v.1 - H''.wdeg v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hle := induce_wdeg_le_resDeg H S V'' hV''_sub E'' hE'' v
      have h1 : H''.wdeg v - D' = (resDeg H S v.1 - D') - (resDeg H S v.1 - H''.wdeg v) := by ring
      rw [h1]
      calc |(resDeg H S v.1 - D') - (resDeg H S v.1 - H''.wdeg v)|
          ≤ |resDeg H S v.1 - D'| + |resDeg H S v.1 - H''.wdeg v| := abs_sub _ _
        _ = |resDeg H S v.1 - D'| + (resDeg H S v.1 - H''.wdeg v) := by
            rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have htermA : ∑ v : {v // v ∈ V''}, |resDeg H S v.1 - D'| ≤ (δ' / 8) * N * D' := by
      have h1 : ∑ v : {v // v ∈ V''}, |resDeg H S v.1 - D'| =
          ∑ v ∈ V'', |resDeg H S v - D'| :=
        Finset.sum_nbij (fun v ↦ v.1) (fun v _ ↦ v.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      rw [h1]
      have hamgm : ∀ x : ℝ, |x| ≤ (δ' / 16) * D' + 4 / (δ' * D') * x ^ 2 := by
        intro x
        have hsq : 0 ≤ (2 * |x| - (δ' / 4) * D') ^ 2 := sq_nonneg _
        have hpos : 0 < δ' * D' := mul_pos hδ'_pos hD'_pos
        have hrew : (2 * |x| - (δ' / 4) * D') ^ 2 =
            4 * x ^ 2 - δ' * D' * |x| + (δ' / 4) ^ 2 * D' ^ 2 := by
          rw [sub_sq, mul_pow, sq_abs]; ring
        have h2 : δ' * D' * |x| ≤ (δ' / 4) ^ 2 * D' ^ 2 + 4 * x ^ 2 := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hpos).le
        have h4 : (δ' * D')⁻¹ * (δ' * D' * |x|) = |x| := by field_simp
        have h5 : (δ' * D')⁻¹ * ((δ' / 4) ^ 2 * D' ^ 2 + 4 * x ^ 2) =
            (δ' / 16) * D' + 4 / (δ' * D') * x ^ 2 := by field_simp; ring
        linarith
      calc ∑ v ∈ V'', |resDeg H S v - D'|
          ≤ ∑ v ∈ survVerts H S, |resDeg H S v - D'| :=
            Finset.sum_le_sum_of_subset_of_nonneg hV''_sub fun _ _ _ ↦ abs_nonneg _
        _ ≤ ∑ v ∈ survVerts H S, ((δ' / 16) * D' + 4 / (δ' * D') * (resDeg H S v - D') ^ 2) :=
            Finset.sum_le_sum fun v _ ↦ hamgm _
        _ = ((survVerts H S).card : ℝ) * ((δ' / 16) * D') +
            4 / (δ' * D') * ∑ v ∈ survVerts H S, (resDeg H S v - D') ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        _ ≤ N * ((δ' / 16) * D') + 4 / (δ' * D') * (ηD * N * D' ^ 2) := by
            have hcard_le : ((survVerts H S).card : ℝ) ≤ N := by
              dsimp only [N]
              exact_mod_cast (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
            have h1 := mul_le_mul_of_nonneg_right hcard_le (by positivity : (0 : ℝ) ≤ (δ' / 16) * D')
            have h2 := mul_le_mul_of_nonneg_left hsum_V' (by positivity : (0 : ℝ) ≤ 4 / (δ' * D'))
            linarith
        _ ≤ (δ' / 8) * N * D' := by
            have hrew : 4 / (δ' * D') * (ηD * N * D' ^ 2) = (δ' ^ 2 / (16 * (r : ℝ))) * N * D' := by
              dsimp only [ηD]; field_simp; ring
            rw [hrew]
            have hsmall : δ' ^ 2 / (16 * (r : ℝ)) ≤ δ' / 16 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
            have hND' : 0 ≤ N * D' := by positivity
            nlinarith
    have htermB : ∑ v : {v // v ∈ V''}, (resDeg H S v.1 - H''.wdeg v) ≤ (δ' / 16) * N * D' := by
      have h1 := sum_resDeg_sub_induce_wdeg_le H S V'' hV''_sub E'' rfl hE''
      have hsdiff_eq : survVerts H S \ V'' = B' := Finset.sdiff_sdiff_eq_self hB'_sub
      rw [hsdiff_eq] at h1
      have hres_ub : ∀ u : V, resDeg H S u ≤ 4 * D' := by
        intro u
        have hle_deg : resDeg H S u ≤ H.wdeg u := by
          unfold resDeg WHypergraph.wdeg star
          refine Finset.sum_le_sum fun e _ ↦ ?_
          unfold edgeSurvInd
          split_ifs
          · linarith
          · linarith [H.weight_nonneg e]
        have := hI1 u
        dsimp only [D']
        nlinarith
      calc ∑ v : {v // v ∈ V''}, (resDeg H S v.1 - H''.wdeg v)
          ≤ (r : ℝ) * ∑ u ∈ B', resDeg H S u := h1
        _ ≤ (r : ℝ) * ∑ _u ∈ B', (4 * D') :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hres_ub u) hr_pos.le
        _ = (r : ℝ) * ((B'.card : ℝ) * (4 * D')) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (r : ℝ) * (((ηD / δ' ^ 2) * N) * (4 * D')) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hB'_card (by positivity)) hr_pos.le
        _ = (δ' / 16) * N * D' := by rw [hη_over_d2]; field_simp; ring
    rw [Fintype.card_coe]
    have h1 : (3 / 16 : ℝ) * N ≤ (V''.card : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hδ'_pos.le) hD'_pos.le
    linarith
  · intro u v huv
    have huv1 : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    calc H''.wcodeg u v ≤ H.wcodeg u.1 v.1 := induce_wcodeg_le H V'' E'' hE'' u v
      _ ≤ σ * D := hI3a u.1 v.1 huv1
      _ ≤ (σ' / 2) * D := mul_le_mul_of_nonneg_right hσ_le hD.le
      _ = σ' * (D * (1 / 2)) := by ring
      _ ≤ σ' * D' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_deg_half hD.le) hσ'_pos.le
  · intro e
    calc H''.weight e = H.weight e.1 := rfl
      _ ≤ σ * D := hI3b e.1
      _ ≤ (σ' / 2) * D := mul_le_mul_of_nonneg_right hσ_le hD.le
      _ = σ' * (D * (1 / 2)) := by ring
      _ ≤ σ' * D' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_deg_half hD.le) hσ'_pos.le

/-- One-round Rödl nibble lemma: given target tolerances `(δ', σ')`, produces input tolerances
`(δ, σ)` such that any nearly-regular, low-codegree weighted `r`-uniform hypergraph (`r ≥ 2`)
admits a partial matching `M₀` and an induced residual hypergraph on `V''` disjoint from `M₀`
with the target regularity and codegree bounds. -/
private lemma nibble_one_round (r : ℕ) (hr : 2 ≤ r)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (16 * (r : ℝ)))
    (δ' : ℝ) (hδ'_pos : 0 < δ') (hδ'_le : δ' ≤ 1 / 4)
    (σ' : ℝ) (hσ'_pos : 0 < σ') :
    ∃ δ > 0, ∃ σ > 0,
      ∀ (V : Type*) (E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (H : WHypergraph V E r) (D : ℝ),
        0 < D →
        0 < Fintype.card V →
        (∀ v, H.wdeg v ≤ (1 + δ) * D) →
        (∑ v : V, |H.wdeg v - D| ≤ δ * (Fintype.card V : ℝ) * D) →
        (∀ u v : V, u ≠ v → H.wcodeg u v ≤ σ * D) →
        (∀ e : E, H.weight e ≤ σ * D) →
        ∃ (M₀ : Finset E) (V'' : Finset V) (E'' : Finset E)
          (hE'' : ∀ e ∈ E'', H.verts e ⊆ V''),
          (∀ e₁ ∈ M₀, ∀ e₂ ∈ M₀, e₁ ≠ e₂ → Disjoint (H.verts e₁) (H.verts e₂)) ∧
          (∀ e ∈ M₀, Disjoint (H.verts e) V'') ∧
          (1 - 9 * (r : ℝ) * ε) * (ε / (r : ℝ)) * (Fintype.card V : ℝ) ≤ (M₀.card : ℝ) ∧
          (Real.exp (-ε) - δ' / 2) * (Fintype.card V : ℝ) ≤ (V''.card : ℝ) ∧
          let D' := D * Real.exp (-ε * ((r : ℝ) - 1))
          let H'' := induce H V'' E'' hE''
          0 < D' ∧
          (∀ v, H''.wdeg v ≤ (1 + δ') * D') ∧
          (∑ v, |H''.wdeg v - D'| ≤ δ' * (Fintype.card {v // v ∈ V''} : ℝ) * D') ∧
          (∀ u v, u ≠ v → H''.wcodeg u v ≤ σ' * D') ∧
          (∀ e, H''.weight e ≤ σ' * D') := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  let ηD : ℝ := δ' ^ 3 / (64 * (r : ℝ))
  have hηD_pos : 0 < ηD := by positivity
  let δ : ℝ := min (1 / 4) (min (ε / 2) (min (δ' / 24) (ηD / 320)))
  let σ : ℝ := min (σ' / 2) (min (1 / (2 * (r : ℝ))) (min (ε ^ 3 / (64 * (r : ℝ)))
    (min (δ' ^ 2 / 768) (min (δ' / 48) (ηD / (480 * (r : ℝ)))))))
  have hδ_pos : 0 < δ := by positivity
  have hσ_pos : 0 < σ := by positivity
  refine ⟨δ, hδ_pos, σ, hσ_pos, ?_⟩
  intro V E _ _ _ _ H D hD hN hI1 hI2 hI3a hI3b
  have hδ_q : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_e : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_d24 : δ ≤ δ' / 24 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_eta : δ ≤ ηD / 320 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hσ_s' : σ ≤ σ' / 2 := min_le_left _ _
  have hσ_2r : σ ≤ 1 / (2 * (r : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hσ_e3 : σ ≤ ε ^ 3 / (64 * (r : ℝ)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hσ_d2 : σ ≤ δ' ^ 2 / 768 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hσ_d48 : σ ≤ δ' / 48 :=
    ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans (min_le_left _ _)
  have hσ_eta : σ ≤ ηD / (480 * (r : ℝ)) :=
    ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨S, hM0, hV', hD_sum⟩ := nibble_select_sample H hr hD hN hε_pos hε_le hδ'_pos
    hδ_pos hδ_q hδ_e hδ_d24 hδ_eta hσ_pos hσ_2r hσ_e3 hσ_d2 hσ_d48 hσ_eta hI1 hI2 hI3a hI3b
  obtain ⟨V'', E'', hE'', hV''_sub, hV''_lb, hD'_pos, hI1', hI2', hI3a', hI3b'⟩ :=
    nibble_cleanup H hr hD hε_pos hε_le hδ_q hδ'_pos hδ'_le hσ'_pos hσ_s' hI1 hI3a hI3b S hV' hD_sum
  exact ⟨isolated H S, V'', E'', hE'',
    isolated_pairwise_disjoint H S,
    fun e he ↦ Finset.disjoint_of_subset_right hV''_sub (isolated_disjoint_survVerts H S he),
    hM0, hV''_lb, hD'_pos, hI1', hI2', hI3a', hI3b'⟩

/-- `T`-round iterated Rödl nibble lemma for `r ≥ 2`. -/
private lemma nibble_iter.{u, v} (r : ℕ) (hr : 2 ≤ r)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (16 * (r : ℝ)))
    (γ : ℝ) (hγ_pos : 0 < γ) (hγ_lt : γ < Real.exp (-ε)) (T : ℕ) :
    ∃ δ > 0, ∃ σ > 0,
      ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (H : WHypergraph V E r) (D : ℝ),
        0 < D →
        (∀ x, H.wdeg x ≤ (1 + δ) * D) →
        (∑ x : V, |H.wdeg x - D| ≤ δ * (Fintype.card V : ℝ) * D) →
        (∀ x y : V, x ≠ y → H.wcodeg x y ≤ σ * D) →
        (∀ e : E, H.weight e ≤ σ * D) →
        ∃ M : Finset E,
          (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint (H.verts e₁) (H.verts e₂)) ∧
          (1 - 9 * (r : ℝ) * ε) * (ε / (r : ℝ)) *
            (∑ t ∈ Finset.range T, (Real.exp (-ε) - γ) ^ t) * (Fintype.card V : ℝ) ≤ (M.card : ℝ) := by
  induction T with
  | zero =>
    refine ⟨1, one_pos, 1, one_pos, ?_⟩
    intro V E _ _ _ _ H D _ _ _ _ _
    exact ⟨∅, by simp, by simp⟩
  | succ T ih =>
    obtain ⟨δ_next, hδ_next_pos, σ_next, hσ_next_pos, hnext⟩ := ih
    let δ' : ℝ := min δ_next (min (2 * γ) (1 / 4))
    have hδ'_pos : 0 < δ' := lt_min hδ_next_pos (lt_min (by linarith) (by norm_num))
    have hδ'_le_next : δ' ≤ δ_next := min_le_left _ _
    have hδ'_le_2γ : δ' ≤ 2 * γ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ'_le_quarter : δ' ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨δ, hδ_pos, σ, hσ_pos, hround⟩ :=
      nibble_one_round r hr ε hε_pos hε_le δ' hδ'_pos hδ'_le_quarter σ_next hσ_next_pos
    refine ⟨δ, hδ_pos, σ, hσ_pos, ?_⟩
    intro V E _ _ _ _ H D hD hI1 hI2 hI3a hI3b
    by_cases hN : Fintype.card V = 0
    · refine ⟨∅, by simp, ?_⟩
      simp [hN]
    · have hNpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hN
      obtain ⟨M₀, V'', E'', hE'', hM₀_disj, hM₀_V'', hM₀_card, hV''_card,
        hD'_pos, hH''_I1, hH''_I2, hH''_I3a, hH''_I3b⟩ :=
        hround V E H D hD hNpos hI1 hI2 hI3a hI3b
      let D' := D * Real.exp (-ε * ((r : ℝ) - 1))
      let H'' := induce H V'' E'' hE''
      have hH''_I1' : ∀ x, H''.wdeg x ≤ (1 + δ_next) * D' := fun x ↦
        (hH''_I1 x).trans (by nlinarith)
      have hH''_I2' : ∑ x, |H''.wdeg x - D'| ≤
          δ_next * (Fintype.card {x // x ∈ V''} : ℝ) * D' :=
        hH''_I2.trans (by
          have : 0 ≤ (Fintype.card {x // x ∈ V''} : ℝ) * D' := by positivity
          nlinarith)
      obtain ⟨M_rest, hM_rest_disj, hM_rest_card⟩ :=
        hnext {x // x ∈ V''} {e // e ∈ E''} H'' D' hD'_pos hH''_I1' hH''_I2' hH''_I3a hH''_I3b
      let M₁ : Finset E := M_rest.map ⟨Subtype.val, Subtype.val_injective⟩
      have hcross : ∀ e₀ ∈ M₀, ∀ e₁ ∈ M₁, Disjoint (H.verts e₀) (H.verts e₁) := by
        intro e₀ he₀ e₁ he₁
        obtain ⟨⟨e₁', he₁'E⟩, _, rfl⟩ := Finset.mem_map.mp he₁
        exact Finset.disjoint_of_subset_right (hE'' e₁' he₁'E) (hM₀_V'' e₀ he₀)
      have hM_disj_sets : Disjoint M₀ M₁ := by
        rw [Finset.disjoint_left]
        intro e he₀ he₁
        have hd : H.verts e = ∅ := Finset.bot_eq_empty ▸ disjoint_self.mp (hcross e he₀ e he₁)
        have hcard0 : (H.verts e).card = 0 := by rw [hd, Finset.card_empty]
        have := H.uniform e
        omega
      refine ⟨M₀ ∪ M₁, ?_, ?_⟩
      · intro e₁ he₁ e₂ he₂ hne
        rw [Finset.mem_union] at he₁ he₂
        rcases he₁ with h1 | h1 <;> rcases he₂ with h2 | h2
        · exact hM₀_disj e₁ h1 e₂ h2 hne
        · exact hcross e₁ h1 e₂ h2
        · exact (hcross e₂ h2 e₁ h1).symm
        · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.mp h2
          have hxne : x₁ ≠ x₂ := fun h ↦ hne (congrArg Subtype.val h)
          have hd := hM_rest_disj x₁ hx₁ x₂ hx₂ hxne
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          dsimp only [Function.Embedding.coeFn_mk] at hu₁ hu₂
          have huV : u ∈ V'' := hE'' x₁.1 x₁.2 hu₁
          have hm1 : (⟨u, huV⟩ : {x // x ∈ V''}) ∈ H''.verts x₁ := by
            simp only [H'', induce, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hu₁
          have hm2 : (⟨u, huV⟩ : {x // x ∈ V''}) ∈ H''.verts x₂ := by
            simp only [H'', induce, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hu₂
          exact Finset.disjoint_left.mp hd hm1 hm2
      · have hcard_union : ((M₀ ∪ M₁).card : ℝ) = (M₀.card : ℝ) + (M_rest.card : ℝ) := by
          rw [Finset.card_union_of_disjoint hM_disj_sets, Finset.card_map, Nat.cast_add]
        rw [hcard_union]
        have hfactor_nn : 0 ≤ (1 - 9 * (r : ℝ) * ε) * (ε / (r : ℝ)) := by
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
          have hrε : (r : ℝ) * ε ≤ 1 / 16 := by
            have h1 := mul_le_mul_of_nonneg_left hε_le hr_pos.le
            have h2 : (r : ℝ) * (1 / (16 * (r : ℝ))) = 1 / 16 := by field_simp
            linarith
          have : 0 ≤ 1 - 9 * (r : ℝ) * ε := by linarith
          positivity
        have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, (Real.exp (-ε) - γ) ^ t :=
          Finset.sum_nonneg fun t _ ↦ pow_nonneg (by linarith) t
        have hV''_ge : (Real.exp (-ε) - γ) * (Fintype.card V : ℝ) ≤
            (Fintype.card {x // x ∈ V''} : ℝ) := by
          rw [Fintype.card_coe]
          have : (Real.exp (-ε) - γ) * (Fintype.card V : ℝ) ≤
              (Real.exp (-ε) - δ' / 2) * (Fintype.card V : ℝ) := by
            nlinarith
          exact this.trans hV''_card
        have hrest_lb : (1 - 9 * (r : ℝ) * ε) * (ε / (r : ℝ)) *
            (∑ t ∈ Finset.range T, (Real.exp (-ε) - γ) ^ t) *
            ((Real.exp (-ε) - γ) * (Fintype.card V : ℝ)) ≤ (M_rest.card : ℝ) :=
          (mul_le_mul_of_nonneg_left hV''_ge (mul_nonneg hfactor_nn hsum_nn)).trans hM_rest_card
        have hgeom : ∑ t ∈ Finset.range (T + 1), (Real.exp (-ε) - γ) ^ t =
            1 + (∑ t ∈ Finset.range T, (Real.exp (-ε) - γ) ^ t) * (Real.exp (-ε) - γ) := by
          rw [Finset.sum_range_succ', pow_zero, Finset.sum_mul, add_comm]
          simp_rw [pow_succ]
        rw [hgeom]
        linarith

/-- **Weighted `r`-Uniform Rödl Nibble Theorem**.
Every nearly-regular weighted `r`-uniform hypergraph with small maximum weight and codegree
admits a matching covering all but a `ζ`-fraction of vertices. -/
theorem weighted_rodl_nibble (r : ℕ) (hr : 1 ≤ r) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ δ₀ > 0, ∃ σ₀ > 0,
      ∀ (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (H : WHypergraph V E r) (D : ℝ),
        0 < D →
        (∀ v, H.wdeg v ≤ (1 + δ₀) * D) →
        (∑ v : V, |H.wdeg v - D| ≤ δ₀ * (Fintype.card V : ℝ) * D) →
        (∀ u v : V, u ≠ v → H.wcodeg u v ≤ σ₀ * D) →
        (∀ e : E, H.weight e ≤ σ₀ * D) →
        ∃ M : Finset E,
          (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint (H.verts e₁) (H.verts e₂)) ∧
          (1 - ζ) * (Fintype.card V : ℝ) / (r : ℝ) ≤ (M.card : ℝ) := by
  by_cases hr1 : r = 1
  · subst hr1
    simpa using weighted_rodl_nibble_one ζ hζ
  · have hr2 : 2 ≤ r := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    let ζ' : ℝ := min ζ (1 / 2)
    have hζ'_pos : 0 < ζ' := lt_min hζ (by norm_num)
    have hζ'_le_half : ζ' ≤ 1 / 2 := min_le_right _ _
    have hζ'_le : ζ' ≤ ζ := min_le_left _ _
    let ε : ℝ := ζ' / (36 * (r : ℝ))
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ 1 / (16 * (r : ℝ)) := by
      dsimp only [ε]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hε_small : ε ≤ 1 / 72 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      dsimp only [ε]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    let γ : ℝ := ε * (ζ' / 4)
    have hγ_pos : 0 < γ := by positivity
    have hq_ge : 1 - ε ≤ Real.exp (-ε) := one_sub_le_exp_neg ε
    have hq_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hγ_lt : γ < Real.exp (-ε) := by
      have : γ ≤ 1 / 100 := by dsimp only [γ]; nlinarith
      linarith
    set a : ℝ := Real.exp (-ε) - γ
    have ha_pos : 0 < a := by linarith
    have ha_lt1 : a < 1 := by linarith
    obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (show 0 < ζ' / 4 by linarith) ha_lt1
    obtain ⟨δ₀, hδ₀, σ₀, hσ₀, hiter⟩ := nibble_iter r hr2 ε hε_pos hε_le γ hγ_pos hγ_lt T
    refine ⟨δ₀, hδ₀, σ₀, hσ₀, ?_⟩
    intro V E _ _ _ _ H D hD hI1 hI2 hI3a hI3b
    obtain ⟨M, hMdisj, hMcard⟩ := hiter V E H D hD hI1 hI2 hI3a hI3b
    refine ⟨M, hMdisj, ?_⟩
    have h1_sub_a_pos : 0 < 1 - a := by linarith
    have hgeom : ∑ t ∈ Finset.range T, a ^ t = (1 - a ^ T) / (1 - a) := by
      rw [geom_sum_eq (ne_of_lt ha_lt1)]
      have hne1 : a - 1 ≠ 0 := by linarith
      have hne2 : 1 - a ≠ 0 := by linarith
      rw [div_eq_div_iff hne1 hne2]
      ring
    have h1_sub_a : 1 - a ≤ ε * (1 + ζ' / 4) := by
      dsimp only [a, γ]; linarith
    have hratio : 1 - ζ' / 4 ≤ ε / (1 - a) := by
      rw [le_div_iff₀ h1_sub_a_pos]
      have h1 : (1 - ζ' / 4) * (1 - a) ≤ (1 - ζ' / 4) * (ε * (1 + ζ' / 4)) :=
        mul_le_mul_of_nonneg_left h1_sub_a (by linarith)
      have h2 : (1 - ζ' / 4) * (ε * (1 + ζ' / 4)) = ε * (1 - (ζ' / 4) ^ 2) := by ring
      nlinarith [sq_nonneg (ζ' / 4)]
    have hnum : 1 - ζ' / 4 ≤ 1 - a ^ T := by linarith
    have h9rε : 1 - 9 * (r : ℝ) * ε = 1 - ζ' / 4 := by
      dsimp only [ε]; field_simp; ring
    have hprod : 1 - ζ ≤ (1 - 9 * (r : ℝ) * ε) * (ε * ∑ t ∈ Finset.range T, a ^ t) := by
      rw [h9rε, hgeom]
      have h1 : (1 - ζ' / 4) * (1 - ζ' / 4) ≤ ε * ((1 - a ^ T) / (1 - a)) := by
        have hrew : ε * ((1 - a ^ T) / (1 - a)) = (ε / (1 - a)) * (1 - a ^ T) := by ring
        rw [hrew]
        exact mul_le_mul hratio hnum (by linarith) (by positivity)
      have h2 : (1 - ζ' / 4) ^ 3 ≤ (1 - ζ' / 4) * (ε * ((1 - a ^ T) / (1 - a))) := by
        have h3 : (1 - ζ' / 4) ^ 3 = (1 - ζ' / 4) * ((1 - ζ' / 4) * (1 - ζ' / 4)) := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_left h1 (by linarith)
      have hcube : 1 - 3 * (ζ' / 4) ≤ (1 - ζ' / 4) ^ 3 := by
        have : (1 - ζ' / 4) ^ 3 - (1 - 3 * (ζ' / 4)) = (ζ' / 4) ^ 2 * (3 - ζ' / 4) := by ring
        nlinarith [sq_nonneg (ζ' / 4)]
      linarith
    have hrew_lhs : (1 - 9 * (r : ℝ) * ε) * (ε / (r : ℝ)) * (∑ t ∈ Finset.range T, a ^ t) *
        (Fintype.card V : ℝ) =
        ((1 - 9 * (r : ℝ) * ε) * (ε * ∑ t ∈ Finset.range T, a ^ t)) *
          (Fintype.card V : ℝ) / (r : ℝ) := by ring
    have hfinal : (1 - ζ) * (Fintype.card V : ℝ) / (r : ℝ) ≤
        (1 - 9 * (r : ℝ) * ε) * (ε / (r : ℝ)) * (∑ t ∈ Finset.range T, a ^ t) *
          (Fintype.card V : ℝ) := by
      rw [hrew_lhs]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _)) hr_pos.le
    exact hfinal.trans hMcard

end NibbleMain

end Ws59Nibble
