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
import Erdos1062.Ws43.Erdos1062Closure1_s1

/-!
# Erdős Problem 1062 — Closure Shard 1 Small 2
-/


@[expose] public section

namespace Erdos1062Closure

def shard1Small2 : List (Nat × Nat × Nat × Nat × List (List Nat)) := []

theorem shard1_s2_ok : checkShard shard1Small2 = true := rfl

end Erdos1062Closure
