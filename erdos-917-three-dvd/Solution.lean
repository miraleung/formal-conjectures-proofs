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

public import Erdos917ThreeDvd

/-!
# Proved Solution

Connects `Erdos917.erdos_917.variants.three_dvd` (matching `Challenge.lean` and
`FormalConjectures/ErdosProblems/917.lean`) to the complete proof in
`Erdos917ThreeDvd`.
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos917

theorem erdos_917.variants.three_dvd :
    ¬ (∀ k : ℕ, 6 ≤ k → 3 ∣ k →
      (fun n : ℕ ↦ (f k n : ℝ)) ~[atTop] conjecturedValue k) :=
  erdos_917_three_dvd_proof

end Erdos917
