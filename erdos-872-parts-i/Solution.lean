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

public import Erdos872PartsI

/-!
# Proved Solution

Connects `Erdos872.erdos_872.parts.i` (matching `Challenge.lean` and
`FormalConjectures/ErdosProblems/872.lean`) to the complete disproof in `Erdos872PartsI`.
-/

@[expose] public section

open Filter

namespace Erdos872

theorem erdos_872.parts.i :
    ¬ ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, (L n : ℝ) ≥ ε * n :=
  erdos_872_parts_i_proof

end Erdos872
