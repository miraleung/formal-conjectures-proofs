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
# Erdős Problem 1062 — Closure Shard 4 Small 7
-/


@[expose] public section

namespace Erdos1062Closure

def shard4Small7 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (0, 44, 53, 67, [
  [
    0x10198010196067c031400010198010196067c031400010198010196067c031400010198010196067c03140006,
    0x1019401019206780314000101940101920678031400]]),
  (0, 7, 37, 45, [
  [
    0x5d93d05d93a010203090005d93e05d93b010203090005d93e05d93b010203090005d93f05d93c010203090004]]),
  (0, 10, 21, 43, [
  [
    0x1f36a01f3680bb2480402040f0001f36e01f36c0bb24c0402040f0001f36e01f36c0bb24c0402040f0003]]),
  (0, 39, 67, 29, [
  [
    0x1f36d01f36b0bb24b0202040f0001f36e01f36c0bb24c0202040f0002]]),
  (0, 0, 36, 1, [
  [
    0x0]]),
  (0, 1, 62, 1, [
  [
    0x0]]),
  (0, 2, 63, 1, [
  [
    0x0]]),
  (0, 3, 62, 1, [
  [
    0x0]]),
  (0, 5, 36, 1, [
  [
    0x0]]),
  (0, 6, 62, 1, [
  [
    0x0]]),
  (0, 7, 31, 1, [
  [
    0x0]]),
  (0, 7, 68, 1, [
  [
    0x0]]),
  (0, 8, 33, 1, [
  [
    0x0]]),
  (0, 9, 29, 1, [
  [
    0x0]]),
  (0, 10, 28, 1, [
  [
    0x0]])
]

theorem shard4_s7_ok : checkShard shard4Small7 = true := by decide +kernel

end Erdos1062Closure
