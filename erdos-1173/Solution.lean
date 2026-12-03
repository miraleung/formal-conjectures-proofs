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

public import Erdos1173

/-!
# Proved Solution

Connects `Erdos1173.erdos_1173` (matching `Challenge.lean` and
`FormalConjectures/ErdosProblems/1173.lean`) to the complete sorry-free
proof `Erdos1173.erdos_1173_proof`.
-/

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal Ordinal

namespace Erdos1173

theorem erdos_1173 :
    GCH →
    ¬ ∀ f : (ω_ (ω + 1)).ToType → Set (ω_ (ω + 1)).ToType,
      IsSetMapping f →
      ∃ Y : Set (ω_ (ω + 1)).ToType, IsFreeSet f Y ∧ #Y = ℵ_ (ω + 1) :=
  erdos_1173_proof

end Erdos1173
