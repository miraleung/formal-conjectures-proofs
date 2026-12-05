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

@[expose] public section

open Filter

/-- A Sidon set is a set such that all pairwise sums of elements are distinct apart from
commutativity of addition. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Set

theorem IsSidon.subset {α : Type*} [AddCommMonoid α] {A B : Set α}
    (hB : IsSidon B) (hAB : A ⊆ B) : IsSidon A :=
  fun _ _ _ _ _ _ _ _ _ ↦ hB _ (hAB ‹_›) _ (hAB ‹_›) _ (hAB ‹_›) _ (hAB ‹_›) ‹_›

end Set

namespace Finset

instance {α : Type*} [AddCommMonoid α] (A : Finset α) [DecidableEq α] :
    Decidable (IsSidon (A : Set α)) := by
  refine decidable_of_iff (∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)) ?_
  rfl

/-- In a Sidon set, a positive difference determines its endpoints. -/
theorem IsSidon.eq_of_tsub {β : Type*} [AddCommMonoid β] [PartialOrder β]
    [ExistsAddOfLE β] [AddLeftMono β] [Sub β] [OrderedSub β]
    {A : Finset β} (hS : IsSidon (A : Set β))
    {a₁ b₁ a₂ b₂ : β} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (hlt₁ : b₁ < a₁) (hlt₂ : b₂ < a₂) (heq : a₁ - b₁ = a₂ - b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : a₁ + b₂ = a₂ + b₁ := by
    calc
      a₁ + b₂ = (a₁ - b₁ + b₁) + b₂ := by rw [tsub_add_cancel_of_le hlt₁.le]
      _ = (a₂ - b₂ + b₂) + b₁ := by rw [heq]; ac_rfl
      _ = a₂ + b₁ := by rw [tsub_add_cancel_of_le hlt₂.le]
  rcases hS a₁ ha₁ a₂ ha₂ b₂ hb₂ b₁ hb₁ hsum with h | h
  · exact ⟨h.1, h.2.symm⟩
  · exact (hlt₁.ne' h.1).elim

/-- The maximum size of a Sidon set in the supplied `Finset`. -/
def maxSidonSubsetCard {α : Type*} [AddCommMonoid α] (A : Finset α) [DecidableEq α] : ℕ :=
  (A.powerset.filter fun B : Finset α ↦ IsSidon (B : Set α)).sup Finset.card

theorem le_maxSidonSubsetCard_iff {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (n : ℕ) (hn : 0 < n) (A : Finset α) :
    n ≤ A.maxSidonSubsetCard ↔
      ∃ B ⊆ A, B.card = n ∧ IsSidon (B : Set α) := by
  rw [Finset.maxSidonSubsetCard, Finset.le_sup_iff hn]
  constructor
  · rintro ⟨B, hB, hnB⟩
    obtain ⟨C, hCB, hC⟩ := Finset.exists_subset_card_eq hnB
    obtain ⟨hBA, hB⟩ := Finset.mem_filter.mp hB
    exact ⟨C, hCB.trans (Finset.mem_powerset.mp hBA), hC,
      Set.IsSidon.subset hB (Finset.coe_subset.mpr hCB)⟩
  · rintro ⟨B, hBA, rfl, hB⟩
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBA, hB⟩, le_rfl⟩

end Finset

namespace Green31

/-- Let `F(N)` be the largest Sidon subset of `{1, ..., N}`. -/
noncomputable def F (N : ℕ) : ℝ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

end Green31

namespace Green31

def green_31.upper.answer : ℕ → ℝ := sorry

theorem green_31.upper :
    (∃ᶠ N in atTop, F N ≤ green_31.upper.answer N) ∧
    ∃ c < (0.94349 : ℝ), ∃ C : ℝ, ∀ᶠ N in atTop, green_31.upper.answer N - Real.sqrt (N : ℝ) ≤ c *
      (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  sorry

def green_31.variants.upper_eventually.answer : ℕ → ℝ := sorry

theorem green_31.variants.upper_eventually :
    (∀ᶠ N in atTop, F N ≤ green_31.variants.upper_eventually.answer N) ∧
    ∃ c < (0.94349 : ℝ), ∃ C : ℝ, ∀ᶠ N in atTop, green_31.variants.upper_eventually.answer N -
      Real.sqrt (N : ℝ) ≤ c * (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  sorry

end Green31
