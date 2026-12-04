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
# Erdős Problem 1062 — Closure Shard 5 Small 10
-/


@[expose] public section

namespace Erdos1062Closure

def shard5Small10 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (0, 36, 41, 1, [
  [
    0x0]]),
  (0, 39, 41, 1, [
  [
    0x0]]),
  (0, 40, 41, 1, [
  [
    0x0]]),
  (0, 41, 53, 1, [
  [
    0x0]]),
  (0, 45, 68, 1, [
  [
    0x0]]),
  (0, 47, 4, 1, [
  [
    0x0]])
]

theorem shard5_s10_ok : checkShard shard5Small10 = true := by decide +kernel

end Erdos1062Closure
