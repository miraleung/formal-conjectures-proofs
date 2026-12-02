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

public import Arxiv250717780Conj3

/-!
# Proved Solution

Connects `Arxiv.«2507.17780».tx_graffiti_conjecture_3` (matching `Challenge.lean`
and `FormalConjectures/Arxiv/2507.17780/3.lean`) to the complete sorry-free
disproof in `Arxiv250717780Conj3.Proof`.
-/

@[expose] public section

open SimpleGraph

namespace Arxiv.«2507.17780»

theorem tx_graffiti_conjecture_3 :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (r : ℕ) (_hReg : ∀ v, G.degree v = r) (_hr : 1 ≤ r),
      G.indepDominationNumber ≤ G.saturationNumber :=
  tx_graffiti_conjecture_3_proof

end Arxiv.«2507.17780»
