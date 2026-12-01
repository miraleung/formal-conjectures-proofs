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

public import Mathoverflow235893

/-!
# Proved Solution

Connects `Mathoverflow235893.mathoverflow_235893` (matching `Challenge.lean` and
`FormalConjectures/Mathoverflow/235893.lean`) to the complete proof in
`Mathoverflow235893`.
-/

@[expose] public section

open scoped EuclideanGeometry

namespace Mathoverflow235893

theorem mathoverflow_235893 :
    ¬ (∀ n > 1, ∀ (f : ℝ^n ≃ ℝ^n), IsConnectedMap f → IsConnectedMap f.symm) :=
  mathoverflow_235893_proof

end Mathoverflow235893
