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

public import OeisA248123

/-!
# Proved Solution

Connects `OeisA248123.conjecture` (matching `Challenge.lean` and
`FormalConjectures/OEIS/248123.lean`) to the complete sorry-free proof
in `OeisA248123.Proof`.
-/

@[expose] public section

namespace OeisA248123

open Nat Set

theorem conjecture (n : ℕ) (hn : 0 < n) : 0 < a n :=
  conjecture_proof n hn

end OeisA248123
