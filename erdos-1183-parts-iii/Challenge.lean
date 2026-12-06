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

public import Mathlib

@[expose] public section

open Filter

namespace Erdos1183

/-- A family `ℱ` of subsets is monochromatic for the colouring `c` if all its members have the
same colour. -/
def IsMonochromatic {n : ℕ} (c : Finset (Fin n) → Bool) (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∃ b : Bool, ∀ A ∈ ℱ, c A = b

/-- $F(n)$: the largest $m$ such that every $2$-colouring `c` of the subsets of
$\{1,\ldots,n\}$ has a monochromatic family of at least $m$ sets that is closed under
unions (`SupClosed`; the supremum of two finsets is their union). -/
noncomputable def F (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ c : Finset (Fin n) → Bool, ∃ ℱ : Finset (Finset (Fin n)),
    m ≤ ℱ.card ∧ IsMonochromatic c ℱ ∧ SupClosed (ℱ : Set (Finset (Fin n)))}

end Erdos1183

namespace Erdos1183

theorem erdos_1183.parts.iii :
    (∀ c : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ c < (F n : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (F n : ℝ) < (1 + ε) ^ n := by
  sorry

end Erdos1183
