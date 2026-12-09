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
import Erdos1062.Ws43.Erdos1062ClosureFast7

/-!
# Erdős Problem 1062 — Closure Shard 0 Small 8
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def shard0Small8_e0 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 46, 4, 1, [
  [
    0x0]])

private theorem shard0_s8_e0_ok : checkShard [shard0Small8_e0] = true := by decide +kernel

def shard0Small8 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [shard0Small8_e0]

theorem shard0_s8_ok : checkShard shard0Small8 = true := by
  rw [shard0Small8]
  exact checkShard_cons shard0_s8_e0_ok (rfl)

end Erdos1062Closure
