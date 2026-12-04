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
# Erdős Problem 1062 — Closure Shard 2 Small 7
-/


@[expose] public section

namespace Erdos1062Closure

def shard2Small7 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [
  (0, 36, 38, 109, [
  [
    0x34013106130308000137013406130308000134013106130308000138013506130308000135013206130308000c,
    0x330130061203080001340131061203080001360133061303080001330130061303080001370134061303080001,
    0x132012f061203080001330130061203080001]]),
  (0, 10, 37, 89, [
  [
    0x5d93d05d93a010203090005d93e05d93b010203090005d93e05d93b010203090005d93f05d93c010203090008,
    0x5d93c05d939010203090005d93d05d93a010203090005d93d05d93a010203090005d93e05d93b0102030900]]),
  (0, 42, 46, 89, [
  [
    0x10802c108029010003070010802d10802a010003070010802d10802a010003070010802e10802b010003070008,
    0x10802b108028010003070010802c108029010003070010802c108029010003070010802d10802a0100030700]]),
  (0, 34, 61, 67, [
  [
    0x118b3e118b3b0202030900118b3b118b380202030900118b3f118b3c0202030900118b3c118b39020203090006,
    0x118b3a118b370202030900118b3b118b380202030900]]),
  (0, 39, 0, 57, [
  [
    0xf00016a0160020f00016a0160020f00016b0161020f00016b0161020f00016b0161020f00016b0161020f0008,
    0x16a0160020f00016a016002]]),
  (0, 5, 37, 45, [
  [
    0x5d93d05d93a010203090005d93e05d93b010203090005d93e05d93b010203090005d93f05d93c010203090004]]),
  (0, 36, 61, 45, [
  [
    0x118b3e118b3b0202030900118b3b118b380202030900118b3f118b3c0202030900118b3c118b39020203090004]]),
  (0, 12, 32, 29, [
  [
    0x10a0104020600010a0104020600010a0104020600010a010402060004]]),
  (0, 0, 4, 1, [
  [
    0x0]]),
  (0, 1, 4, 1, [
  [
    0x0]]),
  (0, 2, 62, 1, [
  [
    0x0]]),
  (0, 3, 2, 1, [
  [
    0x0]]),
  (0, 4, 4, 1, [
  [
    0x0]]),
  (0, 6, 35, 1, [
  [
    0x0]]),
  (0, 7, 0, 1, [
  [
    0x0]])
]

theorem shard2_s7_ok : checkShard shard2Small7 = true := by decide +kernel

end Erdos1062Closure
