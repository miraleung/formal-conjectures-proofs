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
public import Erdos390.Lower
public import Erdos390.Upper
public import Erdos390.Stage4PackGlue
public import Erdos390.Stage4TinyAdapter
public import Erdos390.Stage4Shells

@[expose] public section

/-!
# Stage 4.2 Final Packing & Upper-Bound Assembly (`Erdos390Stage4Pack`)

Instantiates `Erdos390Stage4PackGlue.stage42_pack_of_tiny_and_shells` with
`Erdos390Stage4TinyAdapter.stage4_tiny_prop` and `Erdos390Stage4Shells.stage4_shells` to discharge
`Erdos390Upper.Stage42PackProp`, and feeds it to `Erdos390Upper.exists_rep_upper_of_stage42`.
-/

namespace Erdos390Stage4Pack

open scoped Nat

/-- Stage 4.2 packing contract discharged from `Erdos390Stage4TinyAdapter` and `Erdos390Stage4Shells`. -/
theorem stage42_pack : Erdos390Upper.Stage42PackProp :=
  Erdos390Stage4PackGlue.stage42_pack_of_tiny_and_shells
    Erdos390Stage4TinyAdapter.stage4_tiny_prop
    Erdos390Stage4Shells.stage4_shells

/-- Asymptotic upper-bound factorial representation for every `ε > 0`. -/
theorem exists_rep_upper :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∃ S : Finset ℕ,
        S ⊆ Finset.Ioc n
          (2 * n + Nat.floor ((Erdos390Lower.C0 + ε) * (n : ℝ) / Real.log (n : ℝ))) ∧
        ∏ x ∈ S, x = n ! :=
  Erdos390Upper.exists_rep_upper_of_stage42 stage42_pack

end Erdos390Stage4Pack
