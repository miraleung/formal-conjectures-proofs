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
import Oeis229232

/-!
# OEIS A229232 Conjectures 4 and 5 — Solution

Exports `OeisA229232.conjecture_4` and `OeisA229232.conjecture_5` for Palomar
Comparator verification.
-/

@[expose] public section

namespace OeisA229232

theorem conjecture_4 (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F > 7) :
    let m := Fintype.card F - 1
    ∃ a : Fin m ≃ Fˣ,
      ∀ i : Fin m, IsPrimitiveRoot
        ((a i : F) *
          (a ⟨(i.val + 1) % m,
            Nat.mod_lt _ (Nat.sub_pos_of_lt
              (Nat.lt_trans (Nat.succ_lt_succ (Nat.zero_lt_succ 5)) hF))⟩ : F) - 1) m :=
  conjecture_4_proof F hF

theorem conjecture_5 (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F > 7) :
    let m := Fintype.card F - 1
    ∃ b : Fin m ≃ Fˣ,
      ∀ i : Fin m, IsPrimitiveRoot
        ((b i : F) *
          (b ⟨(i.val + 1) % m,
            Nat.mod_lt _ (Nat.sub_pos_of_lt
              (Nat.lt_trans (Nat.succ_lt_succ (Nat.zero_lt_succ 5)) hF))⟩ : F) + 1) m :=
  conjecture_5_proof F hF

end OeisA229232
