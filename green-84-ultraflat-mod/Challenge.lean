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

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Ben Green's Open Problem 84 (Modular Ultraflat Variant)

Statement-only surface for Palomar Comparator verification, matching
`Green84.green_84.variants.ultraflat_mod` in `google-deepmind/formal-conjectures`
(`FormalConjectures/GreensOpenProblems/84.lean`).

*Reference:*
- Ben Green, *100 open problems* (2024), Problem 84,
  https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.84
-/

@[expose] public section

open Filter
open scoped Finset Topology

namespace Green84

/-- The additive character `e(x) = e ^ (2 * π * i * x)`, matching
`FormalConjecturesForMathlib.Analysis.SpecialFunctions.AdditiveCharacter.additiveChar`. -/
noncomputable def additiveChar (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

/--
`fourierMod A r` is the Fourier coefficient $\sum_{a \in A} e(ar/q)$ of a set
$A \subset \mathbb{Z}/q\mathbb{Z}$ at $r \in \mathbb{Z}/q\mathbb{Z}$. The product $ar$ is
represented by its value in $\{0, \dots, q - 1\}$.
-/
noncomputable def fourierMod {q : ℕ} (A : Finset (ZMod q)) (r : ZMod q) : ℂ :=
  ∑ a ∈ A, additiveChar (((a * r).val : ℝ) / q)

/--
[Gr24]: "I am not sure if it known whether or not there exists, for infinitely many $q$, a subset
$A \subset \mathbb{Z}/q\mathbb{Z}$ of size $\sim q^{1/3}$, all of whose nontrivial Fourier
coefficients have size $O(q^{1/6})$."

We read $\sim$ as asymptotic equality, $|A_q| / q^{1/3} \to 1$ as $q \to \infty$ in an infinite
set $Q$, and the $O(q^{1/6})$ bound as uniform in $q \in Q$.
-/
theorem green_84.variants.ultraflat_mod :
    ∃ Q : Set ℕ, Q.Infinite ∧ ∃ C : ℝ, ∃ A : (q : ℕ) → Finset (ZMod q),
      Tendsto (fun q ↦ (#(A q) : ℝ) / (q : ℝ) ^ ((1 : ℝ) / 3))
        (atTop ⊓ Filter.principal Q) (𝓝 1) ∧
      ∀ q ∈ Q, ∀ r : ZMod q, r ≠ 0 → ‖fourierMod (A q) r‖ ≤ C * (q : ℝ) ^ ((1 : ℝ) / 6) := by
  sorry

end Green84
