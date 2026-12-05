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

public import Erdos160Upper

/-!
# Proved Solution

Connects `Erdos160.erdos_160.better_upper` and `Erdos160.erdos_160.known_upper`
(matching `Challenge.lean` and `FormalConjectures/ErdosProblems/160.lean`) to the
complete base-19 7-coloring proof in `Erdos160Upper`.
-/

@[expose] public section

open Filter Real

namespace Erdos160

theorem erdos_160.known_upper :
    (fun n => (erdos_160.h n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ ((2 : ℝ) / 3) :=
  Internal.h_isBigO_answer.trans Internal.answer_isLittleO_two_thirds.isBigO

theorem erdos_160.better_upper :
    (fun n => (erdos_160.h n : ℝ)) =O[atTop] erdos_160.better_upper.answer ∧
    erdos_160.better_upper.answer =o[atTop] fun n => (n : ℝ) ^ ((2 : ℝ) / 3) :=
  ⟨Internal.h_isBigO_answer, Internal.answer_isLittleO_two_thirds⟩

end Erdos160
