/-
Copyright 2026 The Formal Conjectures Authors.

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

public import DisjointNPPairsProof

/-!
# Proved Solution

Connects `DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP`
(matching `Challenge.lean` and `FormalConjectures/Paper/DisjointNPPairs.lean`) to the
complete sorry-free proof in `DisjointNPPairsProof.Proof`.
-/

@[expose] public section

namespace DisjointNPPairs

open ComplexityTheory

/--
**If `NP = coNP` then a complete disjoint NP pair exists** [GSSZ04, Pu17].

The pair `(SAT, ¬SAT)` is then a disjoint NP pair, and every disjoint NP pair `(A, B)` reduces
to it via a Cook–Levin reduction of `A` to `SAT`, since `B` is disjoint from `A`.
-/
theorem no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP (h : NP = coNP) :
    ∃ A B : DecisionProblem, IsCompleteNPPair A B :=
  no_complete_disjoint_NP_pair_exists_of_NP_eq_coNP h

end DisjointNPPairs
