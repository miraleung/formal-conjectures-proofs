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
# Erdős Problem 1062 — Closure Shard 1 Small 8
-/


@[expose] public section

namespace Erdos1062Closure

def shard1Small8 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (0, 6, 37, 45, [
  [
    0x5d93d05d93a010203090005d93e05d93b010203090005d93e05d93b010203090005d93f05d93c010203090004]]),
  (0, 42, 53, 45, [
  [
    0x10802c108029010003070010802d10802a010003070010802d10802a010003070010802e10802b010003070004]]),
  (1, 39, 67, 29, [
  [
    0x1f36c01f36a0bb24b0202040f0001f36d01f36b0bb24c0202040f0002]]),
  (0, 1, 2, 1, [
  [
    0x0]]),
  (0, 1, 65, 1, [
  [
    0x0]]),
  (0, 3, 0, 1, [
  [
    0x0]]),
  (0, 3, 67, 1, [
  [
    0x0]]),
  (0, 6, 33, 1, [
  [
    0x0]]),
  (0, 6, 68, 1, [
  [
    0x0]]),
  (0, 7, 64, 1, [
  [
    0x0]]),
  (0, 8, 28, 1, [
  [
    0x0]]),
  (0, 9, 22, 1, [
  [
    0x0]]),
  (0, 10, 20, 1, [
  [
    0x0]]),
  (0, 11, 20, 1, [
  [
    0x0]]),
  (0, 11, 31, 1, [
  [
    0x0]])
]

theorem shard1_s8_ok : checkShard shard1Small8 = true := by decide +kernel

end Erdos1062Closure
