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

public import Erdos573

/-!
# Proved Solution

Connects `Erdos573.erdos_573` (matching `Challenge.lean` and
`FormalConjectures/ErdosProblems/573.lean`) to the complete proof in `Erdos573`.
-/

@[expose] public section

open Filter Asymptotics SimpleGraph

namespace Erdos573

theorem erdos_573 :
    ¬ ((fun n : ℕ ↦ (cycleExtremalNumber {3, 4} n : ℝ)) ~[atTop]
      fun n : ℕ ↦ ((n : ℝ) / 2) ^ (3 / 2 : ℝ)) :=
  erdos_573_proof

end Erdos573
