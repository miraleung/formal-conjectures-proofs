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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Topology.MetricSpace.Congruence

/-!
# Erdős Problem 174 (Graham's Cospherical Conjecture)

Statement-only surface for Palomar Comparator verification, matching
`Erdos174.erdos_174.variants.graham` in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/174.lean`).
-/

@[expose] public section

namespace Erdos174

/-- A finite set `A ⊆ ℝⁿ` is Ramsey if for every number `k ≥ 1` of colours there is a
dimension `d` such that every colouring of `ℝᵈ` with `k` colours has a monochromatic copy of
`A`. A copy of `A` is the image of a map `p : A → ℝᵈ` that preserves all distances. -/
def IsRamsey {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A.Finite ∧ ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, ∀ c : EuclideanSpace ℝ (Fin d) → Fin k,
    ∃ p : A → EuclideanSpace ℝ (Fin d),
      Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p ∧ ∃ i, ∀ a, c (p a) = i

end Erdos174

namespace Erdos174

/--
Graham has conjectured that every spherical set is Ramsey.

Disproved by Pálvölgyi (arXiv:2609.23327) using a seven-point cospherical set parametrized by a
transcendental real number `r > 2` and a derivation on `ℝ` with `D r = 1`.
-/
theorem erdos_174.variants.graham :
    ¬ ∀ {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))),
      A.Finite → EuclideanGeometry.Cospherical A → IsRamsey A := by
  sorry

end Erdos174
