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
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Erdős Problem 876, Part (i)

Statement-only surface for Palomar Comparator verification, matching
`Erdos876.erdos_876.parts.i` in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/876.lean`).

*References:*
- [erdosproblems.com/876](https://www.erdosproblems.com/876)
- [Er62c] Erdős, P., *Some remarks on number theory. III*, Mat. Lapok 13 (1962), 28–38.
- [Er98] Erdős, P., *Some of my new and almost new problems and results in combinatorial number
  theory*, Number theory (Eger, 1996) (1998), 169–180.
- [DEM99] Deshouillers, J.-M., Erdős, P., and Melfi, G., *On a question about sum-free sequences*,
  Discrete Math. 200 (1999), 49–54.
-/

@[expose] public section

open Filter

/-- The set of subset sums of a set `A ⊆ M`.
Matches `FormalConjecturesForMathlib.NumberTheory.AdditivelyComplete.subsetSums`. -/
def subsetSums {M : Type*} [AddCommMonoid M] (A : Set M) : Set M :=
  {n | ∃ B : Finset M, ↑B ⊆ A ∧ n = ∑ i ∈ B, i}

namespace Erdos876

/-- `A` is *sum-free* in the sense of Erdős: its elements are positive and no element is a sum of
distinct smaller elements of `A`. -/
def IsSubsetSumFree (A : Set ℕ) : Prop :=
  ∀ a ∈ A, 0 < a ∧ a ∉ subsetSums (A ∩ Set.Iio a)

/-- For an infinite set `A = {a₁ < a₂ < ⋯}`, `Nat.nth (· ∈ A) k` is $a_{k+1}$, because the
enumeration starts at index `0`. Hence `gap A n` is $a_{n+1}-a_n$ for $n\geq 1$. -/
noncomputable def gap (A : Set ℕ) (n : ℕ) : ℕ :=
  Nat.nth (· ∈ A) n - Nat.nth (· ∈ A) (n - 1)

/--
Let $A=\{a_1<a_2<\cdots\}\subset \mathbb{N}$ be an infinite sum-free set - that is, there are no
solutions to $a=b_1+\cdots+b_r$ with $b_1<\cdots<b_r<a\in A$. Is it possible that
$a_{n+1}-a_n<n$ for all sufficiently large $n$?

Disproved: no such infinite sum-free set exists.
-/
theorem erdos_876.parts.i :
    ¬ ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧ ∀ᶠ n : ℕ in atTop, gap A n < n := by
  sorry

end Erdos876
