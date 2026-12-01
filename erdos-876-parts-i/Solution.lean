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

public import Erdos876PartsI

/-!
# Proved Solution

Connects `Erdos876.erdos_876.parts.i` (matching `Challenge.lean` and
`FormalConjectures/ErdosProblems/876.lean`) to the complete disproof in `Erdos876PartsI`.
-/

@[expose] public section

open Filter

namespace Erdos876

theorem erdos_876.parts.i :
    ¬ ∃ A : Set ℕ, A.Infinite ∧ IsSubsetSumFree A ∧ ∀ᶠ n : ℕ in atTop, gap A n < n :=
  erdos_876_parts_i_proof

end Erdos876
