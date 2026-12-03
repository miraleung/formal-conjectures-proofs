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

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A distance graph in ℝ² for an arbitrary set `A` of distances:
two distinct points are adjacent exactly when the distance between them is a member of `A`.
The condition `x ≠ y` keeps the graph loopless; it is redundant when `A ⊆ (0, ∞)`. -/
def SimpleGraph.DistancePlaneGraph (A : Set ℝ) (V : Set (EuclideanSpace ℝ (Fin 2))) :
    SimpleGraph V where
  Adj x y := x ≠ y ∧ Dist.dist x y ∈ A
  symm.symm x y := fun ⟨hne, hd⟩ ↦ ⟨hne.symm, by rw [_root_.dist_comm]; exact hd⟩
  loopless.irrefl x := by
    rintro ⟨hne, -⟩
    exact hne rfl

open Filter
open scoped EuclideanGeometry

namespace Erdos706

theorem erdos_706 :
    ¬ (∃ C : ℕ, ∀ᶠ r : ℕ in atTop, ∀ (P : Finset ℝ²) (A : Finset ℝ), A.card = r →
      (∀ a ∈ A, 0 < a) →
      (SimpleGraph.DistancePlaneGraph (A : Set ℝ) (P : Set ℝ²)).chromaticNumber ≤
        (r ^ C : ℕ)) := by
  sorry

end Erdos706
