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

public import Erdos643PartsI.Defs
public import Erdos643PartsI.PrimeGap
public import Erdos643PartsI.Case12
public import Erdos643PartsI.LocalStar
public import Erdos643PartsI.Baranyai
public import Erdos643PartsI.DeletionLemma
public import Erdos643PartsI.RankGe4
public import Erdos643PartsI.Rank3
public import Erdos643PartsI.Rank3Sec3
public import Erdos643PartsI.Rank3Sec4

/-!
# Main Proof Assembly for Erdős Problem 643 (Part i)
-/

@[expose] public section

namespace Erdos643

open Filter Asymptotics

/-- Complete proof of `Erdos643.erdos_643.parts.i` combining ranks `t = 1`, `t = 2`,
`t = 3`, and `t ≥ 4`. -/
theorem erdos_643_parts_i_proof :
    ∀ t : ℕ, 1 ≤ t →
      (fun n ↦ (forcingThreshold n t : ℝ)) ~[atTop] erdos_643.parts.i.answer t := by
  intro t ht
  rcases eq_or_ne t 1 with rfl | ht1
  · exact Erdos643Case12.forcingThreshold_one_isEquivalent
  · rcases eq_or_ne t 2 with rfl | ht2
    · exact Erdos643Case12.forcingThreshold_two_isEquivalent_of_prime_gap
        exists_prime_in_short_interval
    · rcases eq_or_ne t 3 with rfl | ht3
      · exact Erdos643Rank3.forcingThreshold_three_isEquivalent
      · have ht4 : 4 ≤ t := by omega
        have h := Erdos643RankGe4.forcingThreshold_ge_four_isEquivalent t ht4
        have hans : erdos_643.parts.i.answer t = fun n : ℕ ↦ (n.choose (t - 1) : ℝ) := by
          funext n
          cases t with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ k =>
              cases k with
              | zero => omega
              | succ j => rfl
        rwa [hans]

end Erdos643
