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

public import Erdos1066HigherDim

/-!
# Proved Solution

Connects `Erdos1066.erdos_1066.variants.higher_dim` (matching `Challenge.lean`
and `FormalConjectures/ErdosProblems/1066.lean`) to the complete proof in
`Erdos1066HigherDim`.
-/

@[expose] public section

open scoped EuclideanGeometry

namespace Erdos1066

theorem erdos_1066.variants.higher_dim :
    ¬ ∃ c > (0 : ℝ), ∀ d n : ℕ, 1 ≤ d → c * n / d ≤ (gDim d n : ℝ) :=
  erdos_1066_higher_dim_proof

end Erdos1066
