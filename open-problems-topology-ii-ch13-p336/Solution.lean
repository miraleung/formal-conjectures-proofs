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
import Problem336.Proof

@[expose] public section

open Set
open scoped Cardinal

namespace OpenProblemsInTopologyII.Chapter13

/-- Every assignment of open neighborhoods admits a closed discrete set of centers
whose assigned neighborhoods cover the space. -/
def IsDSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ N : X → Set X, (∀ x, IsOpen (N x) ∧ x ∈ N x) →
    ∃ D : Set X, IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = univ

/-- Question 1. Is every regular Lindelöf space a $D$-space? (Disproved in ZFC.) -/
theorem problem_336 :
    ¬ ∀ (X : Type*) (_ : TopologicalSpace X), T3Space X → LindelofSpace X → IsDSpace X :=
  Problem336Internal.problem_336_proof

end OpenProblemsInTopologyII.Chapter13
