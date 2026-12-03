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
# OEIS A229232 Conjectures 4 and 5

Statement-only surface for Palomar Comparator verification, matching
`OeisA229232.conjecture_4` and `OeisA229232.conjecture_5` in
`google-deepmind/formal-conjectures` (`FormalConjectures/OEIS/229232.lean`).
-/

@[expose] public section

namespace OeisA229232

/--
Conjecture: Let $F$ be a finite field with $q > 7$ elements. Then, there is a circular
permutation $a_1, \dots, a_{q-1}$ of the $q-1$ nonzero elements of $F$ such that all the $q-1$
elements $a_1 a_2 - 1, a_2 a_3 - 1, \dots, a_{q-2} a_{q-1} - 1, a_{q-1} a_1 - 1$ are
primitive elements of the field $F$ (i.e., generators of the multiplicative group
$F \setminus \{0\}$).
- _Zhi-Wei Sun_
-/
theorem conjecture_4 (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F > 7) :
    let m := Fintype.card F - 1
    ∃ a : Fin m ≃ Fˣ,
      ∀ i : Fin m, IsPrimitiveRoot
        ((a i : F) *
          (a ⟨(i.val + 1) % m,
            Nat.mod_lt _ (Nat.sub_pos_of_lt
              (Nat.lt_trans (Nat.succ_lt_succ (Nat.zero_lt_succ 5)) hF))⟩ : F) - 1) m := by
  sorry

/--
Conjecture: Let $F$ be a finite field with $q > 7$ elements. There is a circular permutation
$b_1, \dots, b_{q-1}$ of the $q-1$ nonzero elements of $F$ such that all the $q-1$ elements
$b_1 b_2 + 1, b_2 b_3 + 1, \dots, b_{q-2} b_{q-1} + 1, b_{q-1} b_1 + 1$ are primitive elements
of the field $F$ (i.e., generators of the multiplicative group $F \setminus \{0\}$).
- _Zhi-Wei Sun_
-/
theorem conjecture_5 (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F > 7) :
    let m := Fintype.card F - 1
    ∃ b : Fin m ≃ Fˣ,
      ∀ i : Fin m, IsPrimitiveRoot
        ((b i : F) *
          (b ⟨(i.val + 1) % m,
            Nat.mod_lt _ (Nat.sub_pos_of_lt
              (Nat.lt_trans (Nat.succ_lt_succ (Nat.zero_lt_succ 5)) hF))⟩ : F) + 1) m := by
  sorry

end OeisA229232
