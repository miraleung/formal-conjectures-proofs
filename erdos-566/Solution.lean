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

public import Erdos566

/-!
# Proved Solution

Connects `Erdos566.erdos_566` (matching `Challenge.lean` and
`FormalConjectures/ErdosProblems/566.lean`) to the complete disproof in `Erdos566`.
-/

@[expose] public section

namespace Erdos566

open SimpleGraph

theorem erdos_566 :
    ¬ ∀ (p : ℕ) (G : SimpleGraph (Fin p)),
      (∀ S : Finset (Fin p), 2 ≤ S.card → (G.induce S).edgeSet.ncard ≤ 2 * S.card - 3) →
      SimpleGraph.IsRamseySizeLinear G := by
  change ¬ Erdos566.OriginalStatement
  exact Erdos566.original_statement_false

end Erdos566
