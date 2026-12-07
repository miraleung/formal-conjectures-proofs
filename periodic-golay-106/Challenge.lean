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

public import Mathlib

/-!
# Periodic Golay pairs of length 106

Statement-only surface for Palomar Comparator verification, matching
`Arxiv.«2408.15611».exists_periodic_golay_pair_106` in `google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/2408.15611/PeriodicGolayPairs.lean`) under the canonicalized
namespace `Arxiv2408_15611`.

*References:*
- P. Wu and Q. Peng,
  [Periodic Golay pairs of length 106](https://hexagonmath.org/2611.01342v1),
  Hexagon `2611.01342v1` (2026).
- T. Lumsden, I. Kotsireas, and C. Bright,
  [New Results on Periodic Golay Pairs](https://arxiv.org/abs/2408.15611),
  Mathematics of Computation (2025).
-/

@[expose] public section

namespace Arxiv2408_15611

/-- A binary sequence of length $v$, represented as a function into the subtype $\{\pm 1\}$. -/
abbrev BinarySequence (v : ℕ) := Fin v → {x : ℤ // x = 1 ∨ x = -1}

/-- The periodic autocorrelation
$\operatorname{PAF}(A,s)=\sum_{k=0}^{v-1}a_k a_{k+s}$, with indices taken modulo $v$. -/
def periodicAutocorrelation {v : ℕ} (A : BinarySequence v) (s : Fin v) : ℤ :=
  ∑ k : Fin v, (A k).1 * (A (k + s)).1

/-- Two binary sequences form a periodic Golay pair when their periodic autocorrelations sum to
zero at every nonzero cyclic shift. -/
def IsPeriodicGolayPair {v : ℕ} (A B : BinarySequence v) : Prop :=
  ∀ s : Fin v, s.val ≠ 0 →
    periodicAutocorrelation A s + periodicAutocorrelation B s = 0

/--
A periodic Golay pair of length $106$ exists.
-/
theorem exists_periodic_golay_pair_106 :
    ∃ A B : BinarySequence 106, IsPeriodicGolayPair A B := by
  sorry

end Arxiv2408_15611
