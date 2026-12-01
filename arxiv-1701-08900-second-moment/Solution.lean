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

public import Arxiv170108900SecondMoment

/-!
# Proved Solution

Connects `Arxiv.«1701.08900».second_moment` and
`Arxiv.«1701.08900».second_moment_one_extra_worker` (matching `Challenge.lean` and
`FormalConjectures/Arxiv/1701.08900/SecondMoment.lean`) to the complete disproofs in
`Arxiv170108900SecondMoment`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Arxiv.«1701.08900»

open StableMarriage.Unbalanced

theorem second_moment :
    ¬ (∀ (d : ℕ → ℕ), (∀ n, 1 ≤ d n) →
      Tendsto (fun n ↦ (d n : ℝ) / n) atTop (𝓝 0) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        secondMomentNumStableMatchings n (n + d n) ≤
          C * (expectedNumStableMatchings n (n + d n)) ^ 2) :=
  second_moment_proof

theorem second_moment_one_extra_worker :
    ¬ (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      secondMomentNumStableMatchings n (n + 1) ≤
        C * (expectedNumStableMatchings n (n + 1)) ^ 2) :=
  second_moment_one_extra_worker_proof

end Arxiv.«1701.08900»
