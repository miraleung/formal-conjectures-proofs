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

public import Erdos174

/-!
# Proved Solution

Connects `Erdos174.erdos_174.variants.graham` to the complete proof in `Erdos174`.
-/

@[expose] public section

namespace Erdos174

theorem erdos_174.variants.graham :
    ¬ ∀ {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))),
      A.Finite → EuclideanGeometry.Cospherical A → IsRamsey A :=
  erdos_174_graham_proof

end Erdos174
