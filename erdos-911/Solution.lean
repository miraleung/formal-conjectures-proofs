/-
Copyright 2026 The Formal Conjectures Authors.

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
public import Erdos911.Defs
import Erdos911.Ws44PolyRed
import Erdos911.Ws44LocalSparsity
import Erdos911.Ws44EntropyBlocks
import Erdos911.Ws44NarrowDegree
import Erdos911.Ws44Incidence
import Erdos911.Ws44Main

@[expose] public section

open Filter SimpleGraph

namespace Erdos911

theorem erdos_911 :
    ∃ f : ℝ → ℝ, Tendsto (fun x ↦ f x / x) atTop atTop ∧
      ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
        C * n ≤ (G.edgeSet.ncard : ℝ) →
          f C * G.edgeSet.ncard < (sizeRamsey G G : ℝ) :=
  Erdos911Ws44.erdos_911_assembled
    Erdos911Ws44.poly_degree_reduction
    Erdos911Ws44.local_sparsity_reduction
    Erdos911Ws44.refined_class_diversity_exists
    Erdos911Ws44.narrow_degree_sizeRamsey_of_local_density
    Erdos911Ws44.incidence_exact_right_degree_sizeRamsey

end Erdos911
