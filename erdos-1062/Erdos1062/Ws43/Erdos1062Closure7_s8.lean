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
# Erdős Problem 1062 — Closure Shard 7 Small 8
-/


@[expose] public section

namespace Erdos1062Closure

def shard7Small8 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (0, 6, 66, 1, [
  [
    0x0]]),
  (0, 7, 35, 1, [
  [
    0x0]]),
  (0, 8, 22, 1, [
  [
    0x0]]),
  (0, 9, 20, 1, [
  [
    0x0]]),
  (0, 9, 35, 1, [
  [
    0x0]]),
  (0, 10, 31, 1, [
  [
    0x0]]),
  (0, 11, 29, 1, [
  [
    0x0]]),
  (0, 12, 26, 1, [
  [
    0x0]]),
  (0, 13, 18, 1, [
  [
    0x0]]),
  (0, 16, 6, 1, [
  [
    0x0]]),
  (0, 21, 14, 1, [
  [
    0x0]]),
  (0, 23, 18, 1, [
  [
    0x0]]),
  (0, 36, 59, 1, [
  [
    0x0]]),
  (0, 39, 43, 1, [
  [
    0x0]]),
  (0, 40, 43, 1, [
  [
    0x0]])
]

theorem shard7_s8_ok : checkShard shard7Small8 = true := by decide +kernel

end Erdos1062Closure
