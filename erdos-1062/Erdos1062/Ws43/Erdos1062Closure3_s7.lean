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
# Erdős Problem 1062 — Closure Shard 3 Small 7
-/


@[expose] public section

namespace Erdos1062Closure

def shard3Small7 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (1, 22, 15, 73, [
  [
    0x2d012a060d030700012c0129060d030700012d012a060d030700012d012a060d030700012e012b060d03070008,
    0x12b0128060d030700012c0129060d030700012c0129060d03070001]]),
  (0, 12, 30, 57, [
  [
    0x60006b490800420800333a10003060006b490800420800333a10003060006b490800420800333a10003060004,
    0x6b490800420800333a10003]]),
  (0, 4, 37, 45, [
  [
    0x5d93d05d93a010203090005d93e05d93b010203090005d93e05d93b010203090005d93f05d93c010203090004]]),
  (0, 9, 37, 45, [
  [
    0x5d93d05d93a010203090005d93e05d93b010203090005d93e05d93b010203090005d93f05d93c010203090004]]),
  (1, 21, 14, 37, [
  [
    0x12c0129060d030700012d012a060d030700012d012a060d030700012e012b060d03070004]]),
  (0, 3, 4, 1, [
  [
    0x0]]),
  (0, 4, 36, 1, [
  [
    0x0]]),
  (0, 6, 36, 1, [
  [
    0x0]]),
  (0, 7, 4, 1, [
  [
    0x0]]),
  (0, 7, 67, 1, [
  [
    0x0]]),
  (0, 8, 31, 1, [
  [
    0x0]]),
  (0, 9, 28, 1, [
  [
    0x0]]),
  (0, 10, 23, 1, [
  [
    0x0]]),
  (0, 11, 24, 1, [
  [
    0x0]]),
  (0, 11, 36, 1, [
  [
    0x0]])
]

theorem shard3_s7_ok : checkShard shard3Small7 = true := by decide +kernel

end Erdos1062Closure
