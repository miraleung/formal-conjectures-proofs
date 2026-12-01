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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card

/-!
# Ben Green's Open Problem 88

Statement-only surface for Palomar Comparator verification, matching
`Green88.green_88` in `google-deepmind/formal-conjectures`
(`FormalConjectures/GreensOpenProblems/88.lean`).
-/

@[expose] public section

namespace Arxiv.«1609.08688»

/--
Let $a = (a_1, a_2, a_3)$ and $b = (b_1, b_2, b_3)$ be two triples of integers.
Say that $a$ is $2$-less than $b$, or $a <_2 b$, if $a_i < b_i$ for at least
two coordinates $i$.
-/
def lt₂ {α : Type*} [LT α] (a b : Fin 3 → α) : Prop :=
  ∃ (i j : Fin 3), i ≠ j ∧ a i < b i ∧ a j < b j

local infix:50 " <₂ " => lt₂

/-- Two triples $t_1$ and $t_2$ are $2$-comparable if one of them is $2$-less
than the other. -/
def IsComparable₂ {α : Type*} [LT α] (t₁ t₂ : Fin 3 → α) : Prop :=
  t₁ <₂ t₂ ∨ t₂ <₂ t₁

end Arxiv.«1609.08688»

open Arxiv.«1609.08688»

namespace Green88

/--
[Gr24, Problem 88]: Is there an absolute constant $\delta > 0$ such that every pairwise
$2$-comparable set $S \subseteq [N]^3$ satisfies $|S| \leq N^{2 - \delta}$?
-/
theorem green_88 :
    ∃ δ > (0 : ℝ), ∀ (N : ℕ) (S : Finset (Fin 3 → Fin N)),
      (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂ →
        (S.card : ℝ) ≤ (N : ℝ) ^ (2 - δ) := by
  sorry

end Green88
