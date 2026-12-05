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

public import Erdos995

/-!
# Proved Solution

Connects the disproof of `Erdos995.erdos_995` (matching `Challenge.lean` and
`FormalConjectures/ErdosProblems/995.lean`) to the complete dyadic spike counterexample
in `Erdos995`.
-/

@[expose] public section

open MeasureTheory Filter Asymptotics Set

namespace Erdos995

theorem erdos_995 :
    ¬ (∀ (n : ℕ → ℕ), IsLacunary n → ∀ (f : ℝ → ℝ),
      MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) →
      ∫ x in (0 : ℝ)..1, f x = 0 →
      ∀ᵐ α ∂(volume.restrict (Icc (0 : ℝ) 1)),
        partialSum n f α =o[atTop] fun N => (N : ℝ) * Real.sqrt (Real.log (Real.log N))) := by
  exact Ws50Bridge.disproof

end Erdos995
