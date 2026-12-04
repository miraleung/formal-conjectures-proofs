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
# Erdős Problem 1062 — Closure Shard 5 Small 8
-/


@[expose] public section

namespace Erdos1062Closure

def shard5Small8 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (2, 0, 34, 1, [
  [
    0x0]]),
  (2, 0, 35, 1, [
  [
    0x0]]),
  (2, 4, 31, 1, [
  [
    0x0]]),
  (2, 4, 32, 1, [
  [
    0x0]]),
  (2, 4, 33, 1, [
  [
    0x0]]),
  (2, 4, 35, 1, [
  [
    0x0]]),
  (2, 5, 31, 1, [
  [
    0x0]]),
  (2, 5, 32, 1, [
  [
    0x0]]),
  (2, 5, 33, 1, [
  [
    0x0]]),
  (2, 5, 35, 1, [
  [
    0x0]]),
  (2, 39, 1, 1, [
  [
    0x0]]),
  (2, 39, 2, 1, [
  [
    0x0]]),
  (0, 0, 0, 1, [
  [
    0x0]]),
  (0, 0, 68, 1, [
  [
    0x0]]),
  (0, 1, 63, 1, [
  [
    0x0]])
]

theorem shard5_s8_ok : checkShard shard5Small8 = true := by decide +kernel

end Erdos1062Closure
