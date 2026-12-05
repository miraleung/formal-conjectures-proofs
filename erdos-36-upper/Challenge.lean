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

open scoped Topology
open Filter

namespace Erdos36

/-- The number of solutions to `a - b = k` for `a ∈ A` and `b ∈ B`. -/
def Overlap (A B : Finset ℤ) (k : ℤ) : ℕ :=
  ((A.product B).filter <| fun (a, b) => a - b = k).card

/-- The maximum overlap for a given pair of sets `A` and `B`. -/
noncomputable def MaxOverlap (A B : Finset ℤ) : ℕ := iSup <| Overlap A B

/-- The minimum `MaxOverlap` over balanced partitions `(A, B)` of `{1, ..., 2n}`. -/
noncomputable def M (n : ℕ) : ℕ :=
  sInf {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B)
    (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (_same_card : A.card = B.card)}

/-- The quotient `M(N) / N`. -/
noncomputable def MinOverlapQuotient (N : ℕ) := (M N : ℝ) / N

end Erdos36

namespace Erdos36

def erdos_36.variants.upper.answer : ℝ := sorry

theorem erdos_36.variants.upper :
    ∃ (c : ℝ), c < 0.380926853433087 ∧ atTop.limsup MinOverlapQuotient ≤ c ∧ c =
      erdos_36.variants.upper.answer := by
  sorry

end Erdos36
