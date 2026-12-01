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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem 643 (Part i)

Statement-only surface for Palomar Comparator verification, matching
`Erdos643.erdos_643.parts.i` in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/643.lean`), with the concrete closed-form
asymptotic function `Erdos643.erdos_643.parts.i.answer`.

*References:*
- [erdosproblems.com/643](https://www.erdosproblems.com/643)
- Z. Füredi, *Hypergraphs in which all disjoint pairs have distinct unions*,
  Combinatorica (1984), 161–168.
- O. Pikhurko and J. Verstraëte, *The maximum size of hypergraphs without
  generalized 4-cycles*, J. Combin. Theory Ser. A (2009), 637–649.
- H. Huang, J. Ma, and T. Yang, *Extremal hypergraphs without generalized
  4-cycles*, arXiv:2609.37744 (2026).
- Y. Liu, *Extremal Uniform Hypergraphs with Distinct Unions of Disjoint Edges* (2026).
- L. Zhang, *Extremal 3-uniform hypergraphs without generalized 4-cycles*,
  arXiv:2610.34038 (2026).
-/

@[expose] public section

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- Every edge has exactly `r` vertices. -/
def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

/-- Two distinct disjoint pairs of edges with the same union. -/
def HasRepeatedDisjointUnion (H : Finset (Finset V)) : Prop :=
  ∃ A ∈ H, ∃ B ∈ H, ∃ C ∈ H, ∃ D ∈ H,
    Disjoint A B ∧ Disjoint C D ∧ A ∪ B = C ∪ D ∧
    A ≠ B ∧ C ≠ D ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D

end Finset

namespace Hypergraph

open scoped Classical in
/-- Maximum number of edges among `r`-uniform families satisfying `P` on `n` labeled vertices.
The value is zero if no family is admissible. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

end Hypergraph

namespace Erdos643

open Filter Asymptotics

/-- The least number of edges forcing two distinct disjoint pairs with the same union.
It is one more than the maximum size of an avoiding family. -/
noncomputable def forcingThreshold (n t : ℕ) : ℕ :=
  Hypergraph.extremalNumber n t (fun H ↦ ¬ H.HasRepeatedDisjointUnion) + 1

/-- Closed-form asymptotic answer for `erdos_643.parts.i`:
$n$ for $t = 1$, $\frac{1}{2} n^{3/2}$ for $t = 2$, and $\binom{n}{t - 1}$ for $t \ge 3$. -/
noncomputable def erdos_643.parts.i.answer (t n : ℕ) : ℝ :=
  match t with
  | 1 => (n : ℝ)
  | 2 => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)
  | _ => (n.choose (t - 1) : ℝ)

/--
Let $f(n;t)$ be minimal such that if a $t$-uniform hypergraph on $n$ vertices contains at least
$f(n;t)$ edges then there must be four edges $A,B,C,D$ such that
$$A\cup B= C\cup D$$
and
$$A\cap B=C\cap D=\emptyset.$$
Estimate $f(n;t)$ — in particular, $f(n;1) \sim n$, $f(n;2) \sim \frac{1}{2} n^{3/2}$,
and $f(n;t) \sim \binom{n}{t-1}$ for every $t \ge 3$.
-/
theorem erdos_643.parts.i :
    ∀ t : ℕ, 1 ≤ t →
      (fun n ↦ (forcingThreshold n t : ℝ)) ~[atTop] erdos_643.parts.i.answer t := by
  sorry

end Erdos643
