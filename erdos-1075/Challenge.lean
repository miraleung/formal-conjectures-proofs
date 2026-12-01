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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem 1075

Statement-only surface for Palomar Comparator verification, matching the disproof
statement of `Erdos1075.erdos_1075` in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/1075.lean`).

*References:*
- [erdosproblems.com/1075](https://www.erdosproblems.com/1075)
- [Er64f] Erdős, P., On extremal problems of graphs and generalized graphs. Israel J. Math. (1964),
  183--190.
- [Gu26] Gu, Q., Counterexamples to Erdős Problem 1075. hexagon:2611.01428v1 (2026).
-/

@[expose] public section

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- Every edge has exactly `r` vertices. -/
def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

/-- The edges induced on a vertex set. -/
def hypergraphInduce (H : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  H.filter (· ⊆ S)

end Finset

namespace Erdos1075

open Filter

/--
Let $r\geq 3$. There exists $c_r>r^{-r}$ such that, for any $\epsilon>0$, if $n$ is sufficiently
large, the following holds. Any $r$-uniform hypergraph on $n$ vertices with at least
$(1+\epsilon)(n/r)^r$ many edges contains a subgraph on $m$ vertices with at least $c_rm^r$ edges,
where $m=m(n)\to \infty$ as $n\to \infty$.

Disproved by Qiyuan Gu (2026) for all $r \geq 5$, using explicit 5-uniform hypergraphs $G_n$
whose Lagrangians satisfy $\lambda(G_n) \leq 5^{-5} + 1/(4!n)$ and unbalanced blow-ups $B_{n,M}$.
-/
theorem erdos_1075 :
    ¬ (∀ r : ℕ, 3 ≤ r → ∃ c : ℝ, (r : ℝ)⁻¹ ^ r < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
        H.IsUniform r → (1 + ε) * ((n : ℝ) / r) ^ r ≤ H.card →
          ∃ S : Finset (Fin n), S.card = m n ∧
            c * (S.card : ℝ) ^ r ≤ (H.hypergraphInduce S).card) := by
  sorry

end Erdos1075
