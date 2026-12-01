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

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Pittel's Second-Moment Conjecture for Nearly Balanced Markets

Statement-only surface for Palomar Comparator verification, matching
`Arxiv.«1701.08900».second_moment` and `Arxiv.«1701.08900».second_moment_one_extra_worker`
in `google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/1701.08900/SecondMoment.lean`).

*Reference:* B. Pittel, [On Likely Solutions of the Stable Matching Problem with Unequal Numbers
of Men and Women](https://arxiv.org/abs/1701.08900) (2017), unnumbered conjecture on
[page 7](https://arxiv.org/pdf/1701.08900#page=7), following Theorem 1.3.

Disproved by Tohid Atashbar (2026), *Pittel's second-moment conjecture for nearly balanced
stable matching markets is false, and with one extra worker the true order is $(\log n)^2$*.
-/

@[expose] public section

namespace StableMarriage.Unbalanced

/-- Complete strict rankings for `n` firms and `m` workers, with smaller ranks preferred. -/
structure Profile (n m : ℕ) where
  /-- Each firm's ranks of workers. -/
  firmRank : Fin n → Equiv.Perm (Fin m)
  /-- Each worker's ranks of firms. -/
  workerRank : Fin m → Equiv.Perm (Fin n)
  deriving Inhabited

instance {n m : ℕ} : Fintype (Profile n m) :=
  Fintype.ofEquiv
    ((Fin n → Equiv.Perm (Fin m)) × (Fin m → Equiv.Perm (Fin n)))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun p ↦ (p.firmRank, p.workerRank)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- A matching assigns every firm a distinct worker. -/
abbrev Matching (n m : ℕ) := Fin n ↪ Fin m

/-- A pair blocks if the firm prefers the worker, and the worker prefers the firm to its
assigned firm, if any. The universal condition is vacuous for an unmatched worker. -/
def IsBlockingPair {n m : ℕ} (p : Profile n m) (μ : Matching n m)
    (i : Fin n) (j : Fin m) : Prop :=
  μ i ≠ j ∧ p.firmRank i j < p.firmRank i (μ i) ∧
    ∀ k, μ k = j → p.workerRank j i < p.workerRank j k

/-- A matching is stable when it has no blocking pair. -/
def IsStable {n m : ℕ} (p : Profile n m) (μ : Matching n m) : Prop :=
  ∀ i j, ¬ IsBlockingPair p μ i j

/-- The number of stable matchings covering all firms. -/
noncomputable def numStableMatchings {n m : ℕ} (p : Profile n m) : ℕ := by
  classical
  exact Fintype.card {μ : Matching n m // IsStable p μ}

instance {n m : ℕ} : MeasurableSpace (Profile n m) := ⊤

/-- The joint law of independent uniform rankings on both sides. -/
noncomputable def uniformProfile (n m : ℕ) : PMF (Profile n m) :=
  PMF.uniformOfFintype (Profile n m)

/-- The first moment of the number of stable matchings. -/
noncomputable def expectedNumStableMatchings (n m : ℕ) : ℝ :=
  ∫ p, (numStableMatchings p : ℝ) ∂((uniformProfile n m).toMeasure)

/-- The second moment of the number of stable matchings, under the same profile law. -/
noncomputable def secondMomentNumStableMatchings (n m : ℕ) : ℝ :=
  ∫ p, (numStableMatchings p : ℝ) ^ 2 ∂((uniformProfile n m).toMeasure)

end StableMarriage.Unbalanced

open Filter
open scoped Topology

namespace Arxiv.«1701.08900»

open StableMarriage.Unbalanced

/--
Pittel's second-moment conjecture for a market with $d_n \ge 1$ and $d_n/n \to 0$ is false.
-/
theorem second_moment :
    ¬ (∀ (d : ℕ → ℕ), (∀ n, 1 ≤ d n) →
      Tendsto (fun n ↦ (d n : ℝ) / n) atTop (𝓝 0) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        secondMomentNumStableMatchings n (n + d n) ≤
          C * (expectedNumStableMatchings n (n + d n)) ^ 2) := by
  sorry

/-- Pittel's second-moment conjecture for a market with exactly one more worker than firm is false. -/
theorem second_moment_one_extra_worker :
    ¬ (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      secondMomentNumStableMatchings n (n + 1) ≤
        C * (expectedNumStableMatchings n (n + 1)) ^ 2) := by
  sorry

end Arxiv.«1701.08900»
