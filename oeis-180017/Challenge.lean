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

namespace OeisA180017

/-- Difference of sums of digits of `n` in ternary and in binary. -/
def a (n : ℕ) : ℤ :=
  (Nat.digits 3 n).sum - (Nat.digits 2 n).sum

end OeisA180017

namespace OeisA180017

theorem conjecture (z : ℤ) : Set.Infinite {n : ℕ | a n = z} := by
  sorry

end OeisA180017
