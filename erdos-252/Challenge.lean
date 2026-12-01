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

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Erdős Problem 252

Statement-only surface for Palomar Comparator verification, matching
`Erdos252.erdos_252` and `Erdos252.erdos_252.variants.k_ge_five` in
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/252.lean`).

*References:*
- [erdosproblems.com/252](https://www.erdosproblems.com/252)
-/

@[expose] public section

open scoped Nat ArithmeticFunction.sigma

namespace Erdos252

/-- The series `∑ σ k n / n!`. -/
noncomputable def erdos_252_sum (k : ℕ) : ℝ := ∑' n, σ k n / (n ! : ℝ)

/-- Erdős Problem 252: irrationality of the sum for a given $k$. -/
theorem erdos_252 :
    ∀ k ≥ 1, Irrational (erdos_252_sum k) := by
  sorry

/-- For a fixed `k ≥ 5`, is `∑ σ k n / n!` irrational?. -/
theorem erdos_252.variants.k_ge_five :
    ∀ k ≥ 5, Irrational (erdos_252_sum k) := by
  sorry

end Erdos252
