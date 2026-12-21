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

public import Mathlib.Basic.Complex.Basic
public import SymbolLengthMilnorK

/-!
# Proved Solution

Connects `SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two_ge`
(matching `Challenge.lean` and `FormalConjectures/Other/SymbolLengthMilnorKTheory.lean`)
to the complete sorry-free proof in `SymbolLengthMilnorK.Proof`.
-/

@[expose] public section

open MilnorK

namespace SymbolLengthMilnorKTheory

/--
The matching lower bound in degree $2$ [BecherHoffmann2004, Proposition 4.5], by an argument going
back to Nakayama: for distinct monic irreducibles $f_1, \dots, f_{m-1}$ in $\mathbb{C}[x_1]$ the
tensor product of the symbol algebras $(f_i, x_{i+1})_p$ is a division algebra over
$\mathbb{C}(x_1, \dots, x_m)$, so no $k < m - 1$ bounds the symbol length of
$K^M_2(\mathbb{C}(x_1, \dots, x_m))/p$.
-/
theorem symbol_length_problem.variants.degree_two_ge (m : ℕ) (hm : 1 ≤ m) (p : ℕ)
    (hp : p.Prime) :
    ∀ k ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p 2, m - 1 ≤ k :=
  symbol_length_problem_degree_two_ge m hm p hp

end SymbolLengthMilnorKTheory
