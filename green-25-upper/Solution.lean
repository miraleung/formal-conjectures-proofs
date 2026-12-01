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

public import Green25Upper

/-!
# Proved Solution

Connects `Green25.green_25.upper` (matching `Challenge.lean` and
`FormalConjectures/GreensOpenProblems/25.lean`) to the complete proof in
`Green25Upper`.
-/

@[expose] public section

open Asymptotics Filter Finset

namespace Green25

theorem green_25.upper :
    -- Ensure k is a valid partition size
    (∀ᶠ N in atTop, 1 ≤ green_25.upper.answer N ∧ green_25.upper.answer N ≤ N) ∧
    (fun N => (green_25.upper.answer N : ℝ)) =o[atTop] bestUpper ∧
    ¬ ∀ᶠ N in atTop, Property25 (green_25.upper.answer N) N :=
  green_25_upper_proof

end Green25
