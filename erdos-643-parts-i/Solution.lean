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

public import Erdos643PartsI

/-!
# Proved Solution

Connects `Erdos643.erdos_643.parts.i` (matching `Challenge.lean` and
`FormalConjectures/ErdosProblems/643.lean`) to the complete proof in
`Erdos643PartsI`.
-/

@[expose] public section

namespace Erdos643

open Filter Asymptotics

theorem erdos_643.parts.i :
    ∀ t : ℕ, 1 ≤ t →
      (fun n ↦ (forcingThreshold n t : ℝ)) ~[atTop] erdos_643.parts.i.answer t :=
  erdos_643_parts_i_proof

end Erdos643
