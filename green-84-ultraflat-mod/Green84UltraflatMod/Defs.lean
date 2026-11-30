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

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Shared Definitions for Green's Open Problem 84 (Modular Ultraflat Variant)
-/

@[expose] public section

open scoped Finset

namespace Green84

/-- The additive character `e(x) = e ^ (2 * π * i * x)`, matching
`FormalConjecturesForMathlib.Analysis.SpecialFunctions.AdditiveCharacter.additiveChar`. -/
noncomputable def additiveChar (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

@[inherit_doc]
scoped[ExponentialSum] notation "e" => Green84.additiveChar

/--
`fourierMod A r` is the Fourier coefficient $\sum_{a \in A} e(ar/q)$ of a set
$A \subset \mathbb{Z}/q\mathbb{Z}$ at $r \in \mathbb{Z}/q\mathbb{Z}$. The product $ar$ is
represented by its value in $\{0, \dots, q - 1\}$.
-/
noncomputable def fourierMod {q : ℕ} (A : Finset (ZMod q)) (r : ZMod q) : ℂ :=
  ∑ a ∈ A, additiveChar (((a * r).val : ℝ) / q)

end Green84
