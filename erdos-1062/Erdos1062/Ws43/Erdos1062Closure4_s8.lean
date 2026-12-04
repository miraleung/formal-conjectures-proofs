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
# Erdős Problem 1062 — Closure Shard 4 Small 8
-/


@[expose] public section

namespace Erdos1062Closure

def shard4Small8 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (0, 11, 25, 1, [
  [
    0x0]]),
  (0, 12, 22, 1, [
  [
    0x0]]),
  (0, 13, 15, 1, [
  [
    0x0]]),
  (0, 14, 18, 1, [
  [
    0x0]]),
  (0, 20, 14, 1, [
  [
    0x0]]),
  (0, 23, 14, 1, [
  [
    0x0]]),
  (0, 34, 60, 1, [
  [
    0x0]]),
  (0, 39, 4, 1, [
  [
    0x0]]),
  (0, 39, 51, 1, [
  [
    0x0]]),
  (0, 41, 29, 1, [
  [
    0x0]]),
  (0, 45, 39, 1, [
  [
    0x0]]),
  (0, 47, 2, 1, [
  [
    0x0]])
]

theorem shard4_s8_ok : checkShard shard4Small8 = true := by decide +kernel

end Erdos1062Closure
