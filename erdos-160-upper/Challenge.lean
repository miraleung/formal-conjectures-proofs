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

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Erdős Problem 160 (Improved Upper Bound)

Statement-only surface for Palomar Comparator verification, matching
`Erdos160.erdos_160.better_upper` and `Erdos160.erdos_160.known_upper` in
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/160.lean`)
with the concrete upper-bound witness `answer n = n ^ (log 7 / log 19)`.

Reference:
- [erdosproblems.com/160](https://www.erdosproblems.com/160)
-/

@[expose] public section

section APDefs

variable {α : Type*} [AddCommMonoid α]

/-- A set `s` is an arithmetic progression of length `l` with first term `a` and difference `d`. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- A set `s` is an arithmetic progression of length `l`. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

end APDefs

namespace Erdos160

/--
Let $h(n)$ be the smallest $k$ such that $\{1,\ldots,n\}$ can be coloured with $k$ colours
so that every four-term arithmetic progression must contain at least three distinct colours.
-/
noncomputable def erdos_160.h (n : ℕ) : ℕ :=
    sInf {k | ∃ (colouring : Finset.Icc 1 n → Fin k), ∀ (progression : Set ℕ),
    (progression ⊆ Finset.Icc 1 n ∧ progression.IsAPOfLength 4) →
    3 ≤ (colouring '' {k | (k : ℕ) ∈ progression}).ncard}

open Filter Real

/-- Known upper bound $h(n) \ll n^{2/3}$. -/
theorem erdos_160.known_upper :
    (fun n => (erdos_160.h n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ((2 : ℝ) / 3) := by
  sorry

/-- Concrete upper-bound witness $n^{\log 7 / \log 19} = o(n^{2/3})$. -/
noncomputable def erdos_160.better_upper.answer : ℕ → ℝ :=
  fun n => (n : ℝ) ^ (Real.log 7 / Real.log 19)

/-- Improved upper bound on $h(n)$ beating $n^{2/3}$. -/
theorem erdos_160.better_upper :
    (fun n => (erdos_160.h n : ℝ)) =O[atTop] erdos_160.better_upper.answer ∧
    erdos_160.better_upper.answer =o[atTop] fun n => (n : ℝ) ^ ((2 : ℝ) / 3) := by
  sorry

end Erdos160
