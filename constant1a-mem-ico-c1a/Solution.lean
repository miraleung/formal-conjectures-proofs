/-
Copyright 2026 Mira Leung.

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

public import Constant1aMemIcoC1a

/-!
# Proved Solution

Connects `Constant1a.mem_Ico_c1a` (matching `Challenge.lean` and
`FormalConjectures/OptimizationConstants/1a.lean`) to the complete proof in
`Constant1aMemIcoC1a`.
-/

@[expose] public section

namespace Constant1a

theorem mem_Ico_c1a : mem_Ico_c1a.answer ∈ Set.Ico C1a 1.5028628587 :=
  mem_Ico_c1a_proof

end Constant1a
