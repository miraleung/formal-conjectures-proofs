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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem 820 (Power-of-Two Upper Bound Variant)

Statement-only surface for Palomar Comparator verification, matching
`Erdos820.erdos_820.variants.two_pow_upper` in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/820.lean`).

*References:*
- [erdosproblems.com/820](https://www.erdosproblems.com/820)
- [Er74b] Erdős, P., *Remarks on some problems in number theory*. Math. Balkanica (1974),
  197-202.
-/

@[expose] public section

open Filter

namespace Erdos820

/-- $K(n)$ is the smallest integer $k \geq 2$ such that $(k^n-1, 2^n-1) = 1$.

For $n \geq 2$ the value $k = 2$ never works, and $k = 2^n - 1$ always works. For $n = 1$ we
get $K(1) = 2$, and for $n = 0$ the set is empty, so `K 0 = 0`. -/
noncomputable def K (n : ℕ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ Nat.Coprime (k ^ n - 1) (2 ^ n - 1)}

/--
Let $K(n)$ be the smallest $k$ such that $(k^n-1, 2^n-1) = 1$. Does a similar upper bound hold
for $K(n)$? That is, is there a constant $c > 0$ such that, for all $\epsilon > 0$,
$$
K(n) < \exp\left(n^{(c+\epsilon)/\log\log n}\right)
$$
for all large enough $n$?
-/
theorem erdos_820.variants.two_pow_upper :
    ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (K n : ℝ) < Real.exp ((n : ℝ) ^ ((c + ε) / Real.log (Real.log (n : ℝ)))) := by
  sorry

end Erdos820
