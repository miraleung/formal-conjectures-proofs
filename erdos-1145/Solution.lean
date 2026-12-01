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

public import Erdos1145

/-!
# Proved Solution

Connects `Erdos1145.erdos_1145` (matching `Challenge.lean` and
`FormalConjectures/ErdosProblems/1145.lean`) to the complete proof in `Erdos1145`.
-/

@[expose] public section

namespace Erdos1145

theorem erdos_1145 : ¬ Erdos1145Prop :=
  erdos_1145_proof

end Erdos1145
