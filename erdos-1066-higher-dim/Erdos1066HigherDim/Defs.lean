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
public import Mathlib.Data.Nat.Lattice

/-!
# Shared Definitions for Erdős Problem 1066 (Higher-Dimensional Variant)
-/

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

open scoped EuclideanGeometry

namespace Erdos1066

/-- $g_d(n)$: the largest $m$ such that every set $X$ of $n$ points of $\mathbb{R}^d$ with any two
distinct points at distance at least $1$ contains at least $m$ points with pairwise distances
greater than $1$. For $d \geq 1$ the set of such $m$ contains $0$ and is bounded by $n$, so `sSup`
is a true maximum. -/
noncomputable def gDim (d n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ X : Finset (ℝ^d), X.card = n →
    (X : Set (ℝ^d)).Pairwise (fun x y ↦ 1 ≤ dist x y) →
      ∃ Y ⊆ X, m ≤ Y.card ∧ (Y : Set (ℝ^d)).Pairwise (fun x y ↦ 1 < dist x y)}

end Erdos1066
