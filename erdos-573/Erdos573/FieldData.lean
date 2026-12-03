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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Erdos573Clean

/-- The prime `659` used for the finite field construction. -/
def pVal : ℕ := 659

instance : Fact (Nat.Prime 659) := ⟨by norm_num⟩

/-- Generator `2^14 mod 659 = 568` of the order-47 subgroup `M ≤ (ZMod 659)ˣ`. -/
def mGen : ZMod 659 := 568

/-- Subgroup `M ≤ (ZMod 659)ˣ` of order `47` (index `14`). -/
def MSet : Finset (ZMod 659) :=
  (Finset.range 47).image (fun i => mGen ^ i)

/-- First piece-half label set `S = {1, ..., 7}` in `ZMod 659`. -/
def SSet : Finset (ZMod 659) := {1, 2, 3, 4, 5, 6, 7}

/-- Second piece-half label set `T = {-1, ..., -7}` in `ZMod 659`. -/
def TSet : Finset (ZMod 659) := {-1, -2, -3, -4, -5, -6, -7}

/-- Forbidden `φ(u⁻¹)` values `F = {1, ..., 10}` in `ZMod 659`. -/
def FSet : Finset (ZMod 659) := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}

/-- The label set in `ZMod 659` for piece `(m, b)`. -/
def pieceLabels (m : ZMod 659) (b : Bool) : Finset (ZMod 659) :=
  (if b then SSet else TSet).image (m * ·)

lemma mGen_pow_47 : mGen ^ 47 = 1 := by decide
lemma mGen_ne_zero : mGen ≠ 0 := by decide

private lemma mGen_pow_ne_one : ∀ k ∈ Finset.Ioo 0 47, mGen ^ k ≠ 1 := by decide

lemma MSet_card : MSet.card = 47 := by
  rw [MSet, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hpow : mGen ^ (j - i) = 1 := by
      have h1 : mGen ^ i * mGen ^ (j - i) = mGen ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one]
        exact hij.symm
      exact mul_left_cancel₀ (pow_ne_zero i mGen_ne_zero) h1
    exact mGen_pow_ne_one (j - i) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) hpow
  · have hpow : mGen ^ (i - j) = 1 := by
      have h1 : mGen ^ j * mGen ^ (i - j) = mGen ^ j * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one]
        exact hij
      exact mul_left_cancel₀ (pow_ne_zero j mGen_ne_zero) h1
    exact mGen_pow_ne_one (i - j) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) hpow

lemma SSet_card : SSet.card = 7 := by decide
lemma TSet_card : TSet.card = 7 := by decide
lemma FSet_card : FSet.card = 10 := by decide

lemma zero_not_mem_FSet : (0 : ZMod 659) ∉ FSet := by decide
lemma zero_not_mem_SSet : (0 : ZMod 659) ∉ SSet := by decide
lemma zero_not_mem_TSet : (0 : ZMod 659) ∉ TSet := by decide

lemma ne_zero_of_mem_MSet {m : ZMod 659} (hm : m ∈ MSet) : m ≠ 0 := by
  simp only [MSet, Finset.mem_image, Finset.mem_range] at hm
  rcases hm with ⟨i, _, rfl⟩
  exact pow_ne_zero i mGen_ne_zero

lemma mul_mem_MSet {m₁ m₂ : ZMod 659} (hm₁ : m₁ ∈ MSet) (hm₂ : m₂ ∈ MSet) :
    m₁ * m₂ ∈ MSet := by
  simp only [MSet, Finset.mem_image, Finset.mem_range] at hm₁ hm₂ ⊢
  rcases hm₁ with ⟨i, _, rfl⟩
  rcases hm₂ with ⟨j, _, rfl⟩
  refine ⟨(i + j) % 47, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [← pow_add]
  have hdiv : i + j = 47 * ((i + j) / 47) + (i + j) % 47 := (Nat.div_add_mod (i + j) 47).symm
  calc mGen ^ ((i + j) % 47)
      = (mGen ^ 47) ^ ((i + j) / 47) * mGen ^ ((i + j) % 47) := by rw [mGen_pow_47, one_pow, one_mul]
    _ = mGen ^ (47 * ((i + j) / 47) + (i + j) % 47) := by rw [pow_add, pow_mul]
    _ = mGen ^ (i + j) := by rw [← hdiv]

lemma inv_mem_MSet {m : ZMod 659} (hm : m ∈ MSet) : m⁻¹ ∈ MSet := by
  simp only [MSet, Finset.mem_image, Finset.mem_range] at hm ⊢
  rcases hm with ⟨i, hi, rfl⟩
  refine ⟨(47 - i) % 47, Nat.mod_lt _ (by norm_num), ?_⟩
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  rw [← pow_add]
  have h47 : i + (47 - i) % 47 = 47 * ((i + (47 - i) % 47) / 47) := by omega
  rw [h47, pow_mul, mGen_pow_47, one_pow]

lemma mem_FSet_of_mem_SSet {s : ZMod 659} (hs : s ∈ SSet) : s ∈ FSet := by
  simp only [SSet, FSet, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma neg_mem_FSet_of_mem_TSet {t : ZMod 659} (ht : t ∈ TSet) : -t ∈ FSet := by
  simp only [TSet, FSet, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma ne_zero_of_mem_pieceLabels {m : ZMod 659} (hm : m ∈ MSet) (b : Bool) {c : ZMod 659}
    (hc : c ∈ pieceLabels m b) : c ≠ 0 := by
  have hm0 : m ≠ 0 := ne_zero_of_mem_MSet hm
  simp only [pieceLabels, Finset.mem_image] at hc
  rcases hc with ⟨a, ha, rfl⟩
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha
  · exact mul_ne_zero hm0 (fun h => zero_not_mem_TSet (h ▸ ha))
  · exact mul_ne_zero hm0 (fun h => zero_not_mem_SSet (h ▸ ha))

lemma pieceLabels_card {m : ZMod 659} (hm : m ∈ MSet) (b : Bool) :
    (pieceLabels m b).card = 7 := by
  have hm0 : m ≠ 0 := ne_zero_of_mem_MSet hm
  rw [pieceLabels, Finset.card_image_of_injective _ (mul_right_injective₀ hm0)]
  cases b
  · exact TSet_card
  · exact SSet_card

/-- A element `x ∈ ZMod 659` is in `MSet` iff `x ≠ 0 ∧ x ^ 47 = 1`, wait:
`x ∈ MSet → x ^ 47 = 1`, which is way faster to negate (`x ^ 47 ≠ 1`)! -/
private lemma pow_47_eq_one_of_mem_MSet {m : ZMod 659} (hm : m ∈ MSet) : m ^ 47 = 1 := by
  simp only [MSet, Finset.mem_image, Finset.mem_range] at hm
  rcases hm with ⟨i, _, rfl⟩
  rw [← pow_mul, mul_comm, pow_mul, mGen_pow_47, one_pow]

private lemma ST_ratio_pow_47_ne_one :
    ∀ a ∈ SSet ∪ TSet, ∀ b ∈ SSet ∪ TSet, a ≠ b → (a * b⁻¹) ^ 47 ≠ 1 := by
  decide +kernel

private lemma SSet_disjoint_TSet : Disjoint SSet TSet := by decide

lemma pieceLabels_disjoint :
    ∀ m₁ ∈ MSet, ∀ m₂ ∈ MSet, ∀ b₁ b₂ : Bool,
      (m₁, b₁) ≠ (m₂, b₂) → Disjoint (pieceLabels m₁ b₁) (pieceLabels m₂ b₂) := by
  intro m₁ hm₁ m₂ hm₂ b₁ b₂ hne
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  simp only [pieceLabels, Finset.mem_image] at hc₁ hc₂
  rcases hc₁ with ⟨a₁, ha₁, rfl⟩
  rcases hc₂ with ⟨a₂, ha₂, heq⟩
  have hm₁0 : m₁ ≠ 0 := ne_zero_of_mem_MSet hm₁
  have ha₁_ST : a₁ ∈ SSet ∪ TSet := by
    cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha₁
    · exact Finset.mem_union_right _ ha₁
    · exact Finset.mem_union_left _ ha₁
  have ha₂_ST : a₂ ∈ SSet ∪ TSet := by
    cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha₂
    · exact Finset.mem_union_right _ ha₂
    · exact Finset.mem_union_left _ ha₂
  have ha₂0 : a₂ ≠ 0 := by
    rcases Finset.mem_union.mp ha₂_ST with h | h
    · exact fun h0 => zero_not_mem_SSet (h0 ▸ h)
    · exact fun h0 => zero_not_mem_TSet (h0 ▸ h)
  by_cases ha : a₁ = a₂
  · subst ha
    have hm_eq : m₁ = m₂ := mul_right_cancel₀ ha₂0 heq.symm
    subst hm_eq
    have hb : b₁ ≠ b₂ := fun h => hne (by subst h; rfl)
    cases b₁ <;> cases b₂ <;> simp at hb ha₁ ha₂
    · exact Finset.disjoint_left.mp SSet_disjoint_TSet ha₂ ha₁
    · exact Finset.disjoint_left.mp SSet_disjoint_TSet ha₁ ha₂
  · have hratio : a₁ * a₂⁻¹ = m₁⁻¹ * m₂ := by
      have h1 : m₁ * a₁ = m₂ * a₂ := heq.symm
      calc a₁ * a₂⁻¹ = m₁⁻¹ * (m₁ * a₁) * a₂⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hm₁0, one_mul]
        _ = m₁⁻¹ * (m₂ * a₂) * a₂⁻¹ := by rw [h1]
        _ = m₁⁻¹ * m₂ := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ ha₂0, mul_one]
    have hmem : a₁ * a₂⁻¹ ∈ MSet := hratio ▸ mul_mem_MSet (inv_mem_MSet hm₁) hm₂
    exact ST_ratio_pow_47_ne_one a₁ ha₁_ST a₂ ha₂_ST ha (pow_47_eq_one_of_mem_MSet hmem)

lemma internal_pairs_card :
    ((SSet ×ˢ TSet).filter fun p => p.1 - p.2 ∈ FSet).card = 39 := by
  decide

end Erdos573Clean
