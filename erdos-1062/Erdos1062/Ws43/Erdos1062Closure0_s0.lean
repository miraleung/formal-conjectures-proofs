/-
Copyright 2025 The Formal Conjectures Authors.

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

public import Erdos1062.Ws43.Erdos1062ClosureCheck
import Erdos1062.Ws43.Erdos1062ClosureFast8

/-!
# Erdős Problem 1062 — Closure Shard 0 Small 0
-/


@[expose] public section

namespace Erdos1062Closure

def shard0Small0 : List (Nat × Nat × Nat × Nat × List (List Nat)) := []

theorem shard0_s0_ok : checkShard shard0Small0 = true := rfl

end Erdos1062Closure
