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
# Erdős Problem 1062 — Closure Shard 1 Small 9
-/


@[expose] public section

namespace Erdos1062Closure

def shard1Small9 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (0, 12, 28, 1, [
  [
    0x0]]),
  (0, 14, 15, 1, [
  [
    0x0]]),
  (0, 17, 5, 1, [
  [
    0x0]]),
  (0, 22, 14, 1, [
  [
    0x0]]),
  (0, 32, 41, 1, [
  [
    0x0]]),
  (0, 37, 41, 1, [
  [
    0x0]]),
  (0, 39, 45, 1, [
  [
    0x0]]),
  (0, 40, 45, 1, [
  [
    0x0]]),
  (0, 45, 2, 1, [
  [
    0x0]]),
  (0, 46, 39, 1, [
  [
    0x0]])
]

theorem shard1_s9_ok : checkShard shard1Small9 = true := by decide +kernel

end Erdos1062Closure
