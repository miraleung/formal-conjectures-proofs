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
# Ben Green's Open Problem 55

Statement-only surface for Palomar Comparator verification, matching
`Green55.green_55` in `google-deepmind/formal-conjectures`
(`FormalConjectures/GreensOpenProblems/55.lean`) together with the exact
`FormalConjecturesForMathlib` definitions `𝔽`, `multiplicativeDerivative`,
and `Green55.boxNorm4`.
-/

@[expose] public section

/-- `𝔽 p n` is the vector space `(Z/pZ)^n`. When `p` is prime, this is $\mathbb{F}_p^n$. -/
abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p

/--
The multiplicative derivative $\Delta_h f(x) = f(x) \overline{f(x+h)}$.
-/
noncomputable def multiplicativeDerivative {G : Type*} [AddGroup G] (h : G) (f : G → ℂ) : G → ℂ :=
  fun x ↦ f x * star (f (x + h))

namespace Green55

open scoped BigOperators
open Complex

/-- Shorthand notation for `𝔽 p n` over `p, n` as variables. -/
local macro "𝔽ₚⁿ" : term => `(𝔽 $(Lean.mkIdent `p) $(Lean.mkIdent `n))

/--
The fourth power of the box norm of a function $g : G \times G \to \mathbb{C}$ on a finite type $G$.
See [GrTa10, Appendix B.1].
-/
noncomputable def boxNorm4 {G : Type*} [Fintype G] (g : G × G → ℂ) : ℝ :=
  (1 / (Nat.card G : ℝ)^4) * (∑ x₁ : G, ∑ x₂ : G, ∑ y₁ : G, ∑ y₂ : G,
    g (x₁, y₁) * star (g (x₁, y₂)) * star (g (x₂, y₁)) * g (x₂, y₂)).re

/--
The diagonal-direction inverse question [Gr24, Problem 55; Au14, §1.3].

Let $p$ be an odd prime and suppose that $f : \mathbb{F}_p^n \times \mathbb{F}_p^n \to \mathbb{C}$
is a function bounded pointwise by 1. Suppose that
$\mathbb{E}_h \lVert \Delta_{(h,h)} f \rVert_{\square}^4 \geq \delta$.

Does $f$ correlate with a function of the form
$a(x)b(y)c(x-y)e_p(B(x,y))$, where $a, b, c : \mathbb{F}_p^n \to \mathbb{C}$ are each
bounded pointwise in modulus by $1$ ($|a(x)| \le 1$, $|b(y)| \le 1$, $|c(z)| \le 1$ for all
$x, y, z \in \mathbb{F}_p^n$), $B$ is bilinear, and
$e_p(t) = \exp(2\pi i t/p)$?

NOTE: here "correlate" means that the inner product is at least $C(\delta) > 0$, see [GTZ12, Conjecture 1.2].
-/
theorem green_55 :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ C : ℝ → ℝ, (∀ δ > 0, 0 < C δ) ∧
      ∀ (δ : ℝ), 0 < δ → ∀ (n : ℕ), 1 ≤ n →
      ∀ (f : 𝔽ₚⁿ × 𝔽ₚⁿ → ℂ), (∀ x, ‖f x‖ ≤ 1) →
      δ ≤ 1 →
      (1 / (p^n : ℝ)) * ∑ h : 𝔽ₚⁿ, boxNorm4 (multiplicativeDerivative (h, h) f) ≥ δ →
      ∃ (a b c : 𝔽ₚⁿ → ℂ) (B : 𝔽ₚⁿ →ₗ[ZMod p] 𝔽ₚⁿ →ₗ[ZMod p] ZMod p),
        (∀ x, ‖a x‖ ≤ 1) ∧ (∀ x, ‖b x‖ ≤ 1) ∧ (∀ x, ‖c x‖ ≤ 1) ∧
        ‖(1 / (p^(2*n) : ℝ)) * ∑ x : 𝔽ₚⁿ, ∑ y : 𝔽ₚⁿ,
          f (x, y) * star (a x * b y * c (x - y) * ZMod.stdAddChar (B x y))‖ ≥ C δ := by
  sorry

end Green55
