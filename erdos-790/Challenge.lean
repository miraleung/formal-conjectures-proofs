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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem 790

Statement-only surface for Palomar Comparator verification, matching
`Erdos790.erdos_790.parts.iii` and `Erdos790.erdos_790.variants.near_linear` in
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/790.lean`).

*References:*
- [erdosproblems.com/790](https://www.erdosproblems.com/790)
-/

@[expose] public section

open Filter

namespace Erdos790

/-- No element equals a sum of two or more distinct other elements.
All integers, including zero, are allowed. -/
def DistinctSubsetSumFree (B : Finset ℤ) : Prop :=
  ∀ a ∈ B, ∀ S : Finset ℤ,
    S ⊆ B.erase a → 2 ≤ S.card → (∑ x ∈ S, x) ≠ a

def Guarantees (n k : ℕ) : Prop :=
  ∀ A : Finset ℤ, A.card = n →
    ∃ B ⊆ A, DistinctSubsetSumFree B ∧ k ≤ B.card

noncomputable def l (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (Guarantees n) n

/-- Is it true that $l(n)<n^{1-c}$ for some $c>0$?
The inequality is interpreted as holding for all sufficiently large $n$.
-/
theorem erdos_790.parts.iii :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (l n : ℝ) < (n : ℝ) ^ (1 - c) := by
  sorry

/-- Choi, Komlós and Szemerédi suggest in the closing paragraph of [CKS75]
that $l(n)\geq n^{1-o(1)}$.
-/
theorem erdos_790.variants.near_linear :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 - ε) ≤ (l n : ℝ) := by
  sorry

end Erdos790
