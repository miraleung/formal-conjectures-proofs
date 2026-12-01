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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Exponential

/-!
# Erdős Problem 597

Statement-only surface for Palomar Comparator verification, matching
`Erdos597.erdos_597` in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/597.lean`).
-/

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal Ordinal

namespace Erdos597

/--
The graph-target ordinal partition relation $\alpha \to (\beta, G)^2$: for every red/blue
colouring of the edges of the complete graph on $\alpha$, either there is a red clique of
order type $\beta$, or there is a blue copy of the graph $G$ (an injective map sending the
edges of $G$ to blue edges).
-/
def OrdinalGraphRamsey {W : Type*} (α β : Ordinal.{0}) (G : SimpleGraph W) : Prop :=
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    (∃ s, red.IsClique s ∧ typeLT s = β) ∨
    (∃ f : W → α.ToType, Function.Injective f ∧
      ∀ a b, G.Adj a b → blue.Adj (f a) (f b))

end Erdos597

open Cardinal Ordinal
open scoped Cardinal Ordinal

namespace Erdos597

/--
**Erdős Problem 597** [Er87]. Let $G$ be a graph on at most $\aleph_1$
vertices which contains no $K_4$ and no $K_{\aleph_0,\aleph_0}$ (the complete bipartite
graph with $\aleph_0$ vertices in each class). Is it true that
$$\omega_1^2 \to (\omega_1 \omega, G)^2?$$

This is false in ZFC: the $\aleph_1$-branching tree on finite sequences of countable
ordinals is a counterexample, witnessed by the nested-interval graph on $\omega_1 \times \omega_1$.
-/
theorem erdos_597 :
    ¬ ∀ (W : Type) (G : SimpleGraph W), #W ≤ ℵ_ 1 → G.CliqueFree 4 →
      (¬ ∃ A B : Set W, Disjoint A B ∧ A.Infinite ∧ B.Infinite ∧
        ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) →
      OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) G := by
  sorry

end Erdos597
