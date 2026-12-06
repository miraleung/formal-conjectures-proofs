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

open Filter Asymptotics

namespace Erdos1189

/-- `M` is a covering set: all its elements are $> 1$ and some choice of residues
`a m (mod m)`, one for each `m ∈ M`, is such that every integer satisfies at least one of the
congruences. -/
def IsCoveringSet (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, 1 < m) ∧ ∃ a : ℕ → ℤ, ∀ z : ℤ, ∃ m ∈ M, z ≡ a m [ZMOD m]

/-- `M` is an irreducible covering set: it is a covering set and no proper subset of it is. -/
def IsIrreducibleCoveringSet (M : Finset ℕ) : Prop :=
  IsCoveringSet M ∧ ∀ N : Finset ℕ, N ⊂ M → ¬ IsCoveringSet N

/-- The maximum of $\sum 1/n_i$ over the irreducible covering sets $\{n_1, \ldots, n_k\}$ of size
`k`. There are only finitely many such sets, so the `sSup` is a maximum, except that it is `0` if
there are none. -/
noncomputable def maxReciprocalSum (k : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k ∧
    s = ∑ m ∈ M, (m : ℝ)⁻¹}

end Erdos1189

namespace Erdos1189

def erdos_1189.parts.iii.answer : ℕ → ℝ := sorry

theorem erdos_1189.parts.iii :
    maxReciprocalSum =Θ[atTop] erdos_1189.parts.iii.answer := by
  sorry

end Erdos1189
