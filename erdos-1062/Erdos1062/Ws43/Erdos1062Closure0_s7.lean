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
# Erdős Problem 1062 — Closure Shard 0 Small 7
-/


@[expose] public section

namespace Erdos1062Closure

def shard0Small7 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (0, 7, 36, 1, [
  [
    0x0]]),
  (0, 8, 23, 1, [
  [
    0x0]]),
  (0, 9, 21, 1, [
  [
    0x0]]),
  (0, 9, 36, 1, [
  [
    0x0]]),
  (0, 10, 36, 1, [
  [
    0x0]]),
  (0, 11, 30, 1, [
  [
    0x0]]),
  (0, 12, 27, 1, [
  [
    0x0]]),
  (0, 14, 14, 1, [
  [
    0x0]]),
  (0, 16, 7, 1, [
  [
    0x0]]),
  (0, 21, 15, 1, [
  [
    0x0]]),
  (0, 31, 41, 1, [
  [
    0x0]]),
  (0, 36, 60, 1, [
  [
    0x0]]),
  (0, 39, 44, 1, [
  [
    0x0]]),
  (0, 40, 44, 1, [
  [
    0x0]]),
  (0, 45, 0, 1, [
  [
    0x0]])
]

theorem shard0_s7_ok : checkShard shard0Small7 = true := by decide +kernel

end Erdos1062Closure
