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
# Erdős Problem 1062 — Closure Shard 6 Small 7
-/


@[expose] public section

namespace Erdos1062Closure

def shard6Small7 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (0, 14, 35, 59, [
  [
    0x66063c030e0001680166063c030e0005d94c05d9490202030b0001690167063d030e0001690167063d030e0006,
    0x5d94f05d94c0202030b00016801]]),
  (0, 0, 37, 45, [
  [
    0x5d93d05d93a010203090005d93e05d93b010203090005d93e05d93b010203090005d93f05d93c010203090004]]),
  (0, 8, 37, 45, [
  [
    0x5d93d05d93a010203090005d93e05d93b010203090005d93e05d93b010203090005d93f05d93c010203090004]]),
  (0, 7, 2, 37, [
  [
    0x14601440618030a00014601440618030a00014701450619030a00014701450619030a0004]]),
  (0, 2, 65, 1, [
  [
    0x0]]),
  (0, 3, 64, 1, [
  [
    0x0]]),
  (0, 6, 4, 1, [
  [
    0x0]]),
  (0, 6, 64, 1, [
  [
    0x0]]),
  (0, 7, 33, 1, [
  [
    0x0]]),
  (0, 8, 21, 1, [
  [
    0x0]]),
  (0, 8, 36, 1, [
  [
    0x0]]),
  (0, 9, 33, 1, [
  [
    0x0]]),
  (0, 10, 30, 1, [
  [
    0x0]]),
  (0, 11, 28, 1, [
  [
    0x0]]),
  (0, 12, 25, 1, [
  [
    0x0]])
]

theorem shard6_s7_ok : checkShard shard6Small7 = true := by decide +kernel

end Erdos1062Closure
