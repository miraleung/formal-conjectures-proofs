/-
Copyright 2026 Mira Leung.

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

public import Erdos252

/-!
# Proved Solution

Connects `Erdos252.erdos_252` and `Erdos252.erdos_252.variants.k_ge_five`
(matching `Challenge.lean` and `FormalConjectures/ErdosProblems/252.lean`)
to the complete proof in `Erdos252`.
-/

@[expose] public section

namespace Erdos252

theorem erdos_252 :
    ∀ k ≥ 1, Irrational (erdos_252_sum k) :=
  erdos_252_proof

theorem erdos_252.variants.k_ge_five :
    ∀ k ≥ 5, Irrational (erdos_252_sum k) :=
  erdos_252_k_ge_five_proof

end Erdos252
