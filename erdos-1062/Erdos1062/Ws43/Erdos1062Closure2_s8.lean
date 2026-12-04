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
# Erdős Problem 1062 — Closure Shard 2 Small 8
-/


@[expose] public section

namespace Erdos1062Closure

def shard2Small8 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (0, 7, 66, 1, [
  [
    0x0]]),
  (0, 8, 30, 1, [
  [
    0x0]]),
  (0, 9, 23, 1, [
  [
    0x0]]),
  (0, 10, 22, 1, [
  [
    0x0]]),
  (0, 11, 22, 1, [
  [
    0x0]]),
  (0, 11, 32, 1, [
  [
    0x0]]),
  (0, 12, 29, 1, [
  [
    0x0]]),
  (0, 14, 16, 1, [
  [
    0x0]]),
  (0, 17, 6, 1, [
  [
    0x0]]),
  (0, 22, 15, 1, [
  [
    0x0]]),
  (0, 33, 41, 1, [
  [
    0x0]]),
  (0, 38, 41, 1, [
  [
    0x0]]),
  (0, 39, 46, 1, [
  [
    0x0]]),
  (0, 40, 46, 1, [
  [
    0x0]]),
  (0, 45, 3, 1, [
  [
    0x0]])
]

theorem shard2_s8_ok : checkShard shard2Small8 = true := by decide +kernel

end Erdos1062Closure
