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

public import Green15

/-!
# Proved Solution

Connects `Green15.green_15` (matching `Challenge.lean` and
`FormalConjectures/GreensOpenProblems/15.lean`) to the complete proof in
`Green15`.
-/

@[expose] public section

open Set
open scoped NNReal

namespace Green15

theorem green_15 :
    ∃ K : ℝ≥0, ∃ f : ℕ → ℤ, LipschitzWith K f ∧
      IsAPOfLengthFree {((n, f n) : ℤ × ℤ) | (n : ℕ)} 3 :=
  green_15_proof

end Green15
