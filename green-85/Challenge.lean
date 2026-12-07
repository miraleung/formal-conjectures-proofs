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

public import Mathlib

/-!
# Green's Open Problem 85 (Carbery's Rectangle Problem)

Statement-only surface for Palomar Comparator verification, matching
`Green85.green_85` in `google-deepmind/formal-conjectures`
(`FormalConjectures/GreensOpenProblems/85.lean`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Green85

/--
Suppose that $A$ is an open subset of $[0, 1]^2$ with measure $\alpha$. Are there four points in
$A$ determining an axis-parallel rectangle with area $\ge c \alpha^2$?

The answer is no, disproved by Vjekoslav Kovač (2026),
[Nontrivial bounds for Carbery's rectangle problem](https://hexagonmath.org/2611.01444v1).
-/
theorem green_85 :
  ¬ (∃ c > 0, ∀ A : Set (ℝ × ℝ),
    IsOpen A →
    A ⊆ Icc 0 1 ×ˢ Icc 0 1 →
    A.Nonempty →
    let α := (volume A).toReal
    ∃ x₁ x₂ y₁ y₂,
      {(x₁, y₁), (x₂, y₁), (x₂, y₂), (x₁, y₂)} ⊆ A ∧
      c * α ^ 2 ≤ |x₁ - x₂| * |y₁ - y₂|) := by
  sorry

end Green85
