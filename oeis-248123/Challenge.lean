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
# OEIS A248123 Conjecture: Least $m > 0$ coprime to $n$ such that $mn \mid C(m+n)$

Statement-only surface for Palomar Comparator verification, matching
`OeisA248123.a` and `OeisA248123.conjecture` in `google-deepmind/formal-conjectures`
(`FormalConjectures/OEIS/248123.lean`).
-/

@[expose] public section

namespace OeisA248123

open Nat Set

/-- Least integer $m > 0$ such that $\gcd(m, n) = 1$ and $m \cdot n \mid C(m+n)$, where $C(k)$ is
the $k$-th Catalan number. Returns $0$ if no such $m$ exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ Nat.gcd m n = 1 ∧ (m * n) ∣ catalan (m + n) }

/-- Conjecture: $a(n)$ exists for all $n > 0$.
Since $a(n)$ is defined as the infimum of a set of positive integers, existence is equivalent
to $0 < a(n)$. -/
theorem conjecture (n : ℕ) (hn : 0 < n) : 0 < a n := by
  sorry

end OeisA248123
