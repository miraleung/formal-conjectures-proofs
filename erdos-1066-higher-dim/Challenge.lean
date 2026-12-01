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
# Erdős Problem 1066 (Higher-Dimensional Variant)

Statement-only surface for Palomar Comparator verification, matching
`Erdos1066.erdos_1066.variants.higher_dim` in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/1066.lean`).

*References:*
- [erdosproblems.com/1066](https://www.erdosproblems.com/1066)
- [Po85] Pollack, R., *Increasing the minimum distance of a set of points*.
  J. Combin. Theory Ser. A 40 (1985), 450.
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

/--
Pollack [Po85] also reports a letter from Erdős which poses the more general problem of, given
$n$ points in $\mathbb{R}^d$ with minimum distance $1$, let $g_d(n)$ be maximal such that there
always exist at least $g_d(n)$ many points which have minimum distance $>1$. Is it true that
$g_d(n) \gg n/d$ in general?

We read this with a constant independent of $d$ and $n$.
-/
theorem erdos_1066.variants.higher_dim :
    ¬ ∃ c > (0 : ℝ), ∀ d n : ℕ, 1 ≤ d → c * n / d ≤ (gDim d n : ℝ) := by
  sorry

end Erdos1066
