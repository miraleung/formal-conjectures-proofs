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

public import ReedOmegaDeltaChi62

/-!
# Proved Solution

Connects `ReedOmegaDeltaChi.reed_conjecture_Δ_6_ω_2` (matching `Challenge.lean` and
`FormalConjectures/Paper/ReedOmegaDeltaChi.lean`) to the complete proof in
`ReedOmegaDeltaChi62`.
-/

@[expose] public section

namespace ReedOmegaDeltaChi

theorem reed_conjecture_Δ_6_ω_2 :
  ∀ {V : Type} (G : SimpleGraph V), G.emaxDegree = 6 ∧ G.cliqueNum = 2 → G.chromaticNumber ≤ 5 :=
  reed_conjecture_Δ_6_ω_2_proof

end ReedOmegaDeltaChi
