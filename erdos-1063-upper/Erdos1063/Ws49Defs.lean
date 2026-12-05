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

public import Erdos1063.Defs

/-!
# Shared Definitions for the Upper Bound in Erdős Problem 1063

Defines the prime partition (`goodPrimes`, `badPrimes`), the base modulus, the pigeonhole witness
bound, and the closed-form subexponential upper bound `answerExpr` used in the proof of
`Erdos1063.erdos_1063.better_upper`.
-/

@[expose] public section

namespace Erdos1063

/-- Primes in `(y, k - 1]` whose remainder of `k` exceeds `2 * Δ`. -/
def goodPrimes (k y Δ : ℕ) : Finset ℕ :=
  (Finset.Icc (y + 1) (k - 1)).filter fun p => p.Prime ∧ 2 * Δ < k % p

/-- Primes in `[2, k - 1]` not included in `goodPrimes k y Δ`. -/
def badPrimes (k y Δ : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (k - 1)).filter fun p => p.Prime ∧ p ∉ goodPrimes k y Δ

/-- Product of maximal prime powers `≤ k - 1` over `badPrimes k y Δ`. -/
def badModulus (k y Δ : ℕ) : ℕ :=
  ∏ p ∈ badPrimes k y Δ, p ^ Nat.log p (k - 1)

/-- Base modulus `k * C(k - 1, Δ) * badModulus k y Δ`. -/
def baseModulus (k y Δ : ℕ) : ℕ :=
  k * (k - 1).choose Δ * badModulus k y Δ

/-- Pigeonhole box count product `∏ p ∈ goodPrimes k y Δ, (p / Δ + 1)`. -/
def pigeonholeBound (k y Δ : ℕ) : ℕ :=
  ∏ p ∈ goodPrimes k y Δ, (p / Δ + 1)

/-- Explicit upper bound on the constructed witness `m = t₀ * baseModulus + Δ`. -/
def witnessBound (k y Δ : ℕ) : ℕ :=
  pigeonholeBound k y Δ * baseModulus k y Δ + Δ

/-- Explicit closed-form subexponential upper bound for `Erdos1063.erdos_1063.better_upper`. -/
noncomputable def answerExpr (k : ℕ) : ℝ :=
  Real.exp (12 * (k : ℝ) * Real.log (Real.log k) / Real.log k)

end Erdos1063
