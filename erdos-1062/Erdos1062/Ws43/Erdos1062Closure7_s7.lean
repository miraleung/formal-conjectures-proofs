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
# Erdős Problem 1062 — Closure Shard 7 Small 7
-/


@[expose] public section

namespace Erdos1062Closure

def shard7Small7 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (0, 41, 51, 109, [
  [
    0x3d013b06130309000141013f06130309000141013f0613030900013e013c0613030900013e013c06130309000c,
    0x3d013b0612030900013d013b06120309000140013e06130309000140013e0613030900013d013b061303090001,
    0x13c013a0612030900013c013a061203090001]]),
  (0, 14, 19, 89, [
  [
    0x118b2c118b290202030700118b2d118b2a0202030700118b2d118b2a0202030700118b2e118b2b020203070008,
    0x118b2b118b280202030700118b2c118b290202030700118b2c118b290202030700118b2d118b2a0202030700]]),
  (2, 34, 38, 37, [
  [
    0x1330130061303080001340131061303080001340131061303080001350132061303080004]]),
  (1, 22, 14, 73, [
  [
    0x2d012a060d030700012c0129060d030700012d012a060d030700012d012a060d030700012e012b060d03070008,
    0x12b0128060d030700012c0129060d030700012c0129060d03070001]]),
  (2, 33, 40, 29, [
  [
    0x118b33118b3166c2130202040800118b34118b3266c213020204080002]]),
  (1, 39, 0, 57, [
  [
    0xf000169015f020f000169015f020f00016a0160020f00016a0160020f00016a0160020f00016a0160020f0008,
    0x169015f020f000169015f02]]),
  (0, 6, 2, 37, [
  [
    0x14601440618030a00014601440618030a00014701450619030a00014701450619030a0004]]),
  (0, 12, 31, 29, [
  [
    0x10a0104020600010a0104020600010a0104020600010a010402060004]]),
  (2, 39, 68, 1, [
  [
    0x0]]),
  (0, 0, 2, 1, [
  [
    0x0]]),
  (0, 1, 0, 1, [
  [
    0x0]]),
  (0, 1, 64, 1, [
  [
    0x0]]),
  (0, 2, 66, 1, [
  [
    0x0]]),
  (0, 3, 65, 1, [
  [
    0x0]]),
  (0, 6, 31, 1, [
  [
    0x0]])
]

theorem shard7_s7_ok : checkShard shard7Small7 = true := by decide +kernel

end Erdos1062Closure
