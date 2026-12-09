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
import Erdos1062.Ws43.Erdos1062Closure7_s1

/-!
# Erdős Problem 1062 — Closure Shard 2 Small 9
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def shard2Small9_e0 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 46, 68, 1, [
  [
    0x0]])

private theorem shard2_s9_e0_ok : checkShard [shard2Small9_e0] = true := by decide +kernel

def shard2Small9 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [shard2Small9_e0]

theorem shard2_s9_ok : checkShard shard2Small9 = true := by
  rw [shard2Small9]
  exact checkShard_cons shard2_s9_e0_ok (rfl)

end Erdos1062Closure
