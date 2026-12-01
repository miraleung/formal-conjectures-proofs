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

public import Erdos790

/-!
# Proved Solution

Connects `Erdos790.erdos_790.parts.iii` and `Erdos790.erdos_790.variants.near_linear`
(matching `Challenge.lean` and `FormalConjectures/ErdosProblems/790.lean`)
to the complete proof in `Erdos790`.
-/

@[expose] public section

open Filter

namespace Erdos790

theorem erdos_790.parts.iii :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (l n : ℝ) < (n : ℝ) ^ (1 - c) :=
  erdos_790_parts_iii_proof

theorem erdos_790.variants.near_linear :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 - ε) ≤ (l n : ℝ) :=
  erdos_790_variants_near_linear_proof

end Erdos790
