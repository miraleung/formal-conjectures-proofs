/-
Copyright 2026 Mira Leung.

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

public import Erdos332

/-!
# Proved Solution

Connects `Erdos332.erdos_332.variants.sufficient_condition` (matching `Challenge.lean` and
`FormalConjectures/ErdosProblems/332.lean`) to the complete proof in `Erdos332`.
-/

@[expose] public section

namespace Erdos332

theorem erdos_332.variants.sufficient_condition (A : Set ℕ) :
    sufficientCondition A → HasBoundedGaps (D_A A) :=
  erdos_332_proof A

end Erdos332
