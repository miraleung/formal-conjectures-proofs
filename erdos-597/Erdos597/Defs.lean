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
# Shared Definitions for Erdős Problem 597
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
