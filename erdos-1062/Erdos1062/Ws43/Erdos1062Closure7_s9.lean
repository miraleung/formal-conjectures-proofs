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

public import Mathlib
public import Erdos1062.Ws43.Erdos1062ClosureCheck

/-!
# Erdős Problem 1062 — Closure Shard 7 Small 9
-/


@[expose] public section

namespace Erdos1062Closure

def shard7Small9 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (0, 42, 29, 1, [
  [
    0x0]]),
  (0, 46, 2, 1, [
  [
    0x0]]),
  (0, 47, 68, 1, [
  [
    0x0]])
]

theorem shard7_s9_ok : checkShard shard7Small9 = true := by decide +kernel

end Erdos1062Closure
