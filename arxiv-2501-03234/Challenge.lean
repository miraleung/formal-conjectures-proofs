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
# ArXiv 2501.03234 Conjecture 4.4

Statement-only surface for Palomar Comparator verification, matching
`Arxiv.«2501.03234».conjecture_4_4` in `google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean`) together with
`Arxiv.«2501.03234».S'` and `Arxiv.«2501.03234».S`.
-/

@[expose] public section

namespace Arxiv.«2501.03234»

/-- Inner parity sum `S'(h, k)`. -/
def S' (h k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Ico 1 k, (-1 : ℤ) ^ (j + 1 + ⌊(h * j : ℚ) / k⌋₊)

/-- The theta arithmetic sum `S(k)`. -/
def S (k : ℕ) : ℤ := ∑ h ∈ Finset.Ico 1 k, S' h k

/--
**Conjecture 4.4**: Given a natural number $n \in \mathbb{N}$, for all large
enough odd primes $k$ (depending on $n$), $n k < S(k)$.
-/
theorem conjecture_4_4 (n : ℕ) :
    ∀ᶠ (k : ℕ) in Filter.atTop, k.Prime → Odd k → n * k < S k := by
  sorry

end Arxiv.«2501.03234»
