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

public import Erdos1062.Ws43.Erdos1062ClosureCheck
import Erdos1062.Ws43.Erdos1062Closure7_s8

/-!
# Erdős Problem 1062 — Closure Shard 0 Small 6
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def shard0Small6_e0 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (1, 23, 18, 145, [
  [
    0x2d012a060d030700012c0129060d030700012d012a060d030700012d012a060d030700012e012b060d03070010,
    0x2c0129060c030700012d012a060c030700012b0128060d030700012c0129060d030700012c0129060d03070001,
    0x2b0128060c030700012b0128060c030700012c0129060c030700012b0128060c030700012c0129060c03070001,
    0x12a0127060c03070001]])

private theorem shard0_s6_e0_ok : checkShard [shard0Small6_e0] = true := by decide +kernel

def shard0Small6_e1 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 9, 34, 117, [
  [
    0x5f0402041100510181517f03e6660402041100510181517f03e6660402041100517b517903e660040204110009,
    0x510180517e03e6650402041100510180517e03e6650402041100517d517b03e6620402041100517a517803e6,
    0x51018351018103e668040204110051018351018103e66804020411]])

private theorem shard0_s6_e1_ok : checkShard [shard0Small6_e1] = true := by decide +kernel

def shard0Small6_e2 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 20, 19, 113, [
  [
    0x700118b2c118b2a66c20d0202040700118b2c118b2a66c20d0202040700118b2d118b2b66c20d020204070008,
    0x202040700118b2b118b2966c20d0202040700118b2c118b2a66c20d0202040700118b2b118b2966c20d020204,
    0x118b2a118b2866c20d0202040700118b2b118b2966c20d]])

private theorem shard0_s6_e2_ok : checkShard [shard0Small6_e2] = true := by decide +kernel

def shard0Small6_e3 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 4, 2, 109, [
  [
    0x4501430618030a00014901470619030a00014901470619030a00014601440619030a00014601440619030a000c,
    0x4801460618030a00014801460618030a00014501430618030a00014501430618030a00014501430618030a0001,
    0x14401420617030a00014401420617030a0001]])

private theorem shard0_s6_e3_ok : checkShard [shard0Small6_e3] = true := by decide +kernel

def shard0Small6_e4 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 13, 34, 109, [
  [
    0x670165063c030e00016b0169063d030e00016b0169063d030e0001680166063d030e0001680166063d030e000c,
    0x680166063c030e0001680166063c030e00016a0168063c030e00016a0168063c030e0001670165063c030e0001,
    0x16b0169063c030e00016b0169063c030e0001]])

private theorem shard0_s6_e4_ok : checkShard [shard0Small6_e4] = true := by decide +kernel

def shard0Small6_e5 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 13, 35, 95, [
  [
    0x5d9490202030b00016b0169063d030e00016b0169063d030e0001680166063d030e0001680166063d030e000a,
    0x4c0202030b00016a0168063c030e00016a0168063c030e0001670165063c030e0001670165063c030e0005d94c,
    0x5d94f05d9]])

private theorem shard0_s6_e5_ok : checkShard [shard0Small6_e5] = true := by decide +kernel

def shard0Small6_e6 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 14, 36, 73, [
  [
    0x680166063c030e0001680166063c030e0001680166063c030e0001690167063d030e0001690167063d030e0008,
    0x1670165063b030e0001670165063b030e0001680166063c030e0001]])

private theorem shard0_s6_e6_ok : checkShard [shard0Small6_e6] = true := by decide +kernel

def shard0Small6_e7 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (1, 22, 16, 73, [
  [
    0x2d012a060d030700012c0129060d030700012d012a060d030700012d012a060d030700012e012b060d03070008,
    0x12b0128060d030700012c0129060d030700012c0129060d03070001]])

private theorem shard0_s6_e7_ok : checkShard [shard0Small6_e7] = true := by decide +kernel

def shard0Small6_e8 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 21, 19, 57, [
  [
    0x700118b2c118b2a66c20d0202040700118b2c118b2a66c20d0202040700118b2d118b2b66c20d020204070004,
    0x118b2b118b2966c20d020204]])

private theorem shard0_s6_e8_ok : checkShard [shard0Small6_e8] = true := by decide +kernel

def shard0Small6_e9 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 5, 4, 45, [
  [
    0x48034048031010003080004803504803201000308000480350480320100030800048036048033010003080004]])

private theorem shard0_s6_e9_ok : checkShard [shard0Small6_e9] = true := by decide +kernel

def shard0Small6_e10 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 11, 35, 45, [
  [
    0x5d94e05d94b0202030b0005d94b05d9480202030b0005d94f05d94c0202030b0005d94c05d9490202030b0004]])

private theorem shard0_s6_e10_ok : checkShard [shard0Small6_e10] = true := by decide +kernel

def shard0Small6_e11 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (1, 21, 15, 37, [
  [
    0x12c0129060d030700012d012a060d030700012d012a060d030700012e012b060d03070004]])

private theorem shard0_s6_e11_ok : checkShard [shard0Small6_e11] = true := by decide +kernel

def shard0Small6_e12 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 3, 66, 1, [
  [
    0x0]])

private theorem shard0_s6_e12_ok : checkShard [shard0Small6_e12] = true := by decide +kernel

def shard0Small6_e13 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 6, 32, 1, [
  [
    0x0]])

private theorem shard0_s6_e13_ok : checkShard [shard0Small6_e13] = true := by decide +kernel

def shard0Small6_e14 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 6, 67, 1, [
  [
    0x0]])

private theorem shard0_s6_e14_ok : checkShard [shard0Small6_e14] = true := by decide +kernel

def shard0Small6 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [shard0Small6_e0, shard0Small6_e1, shard0Small6_e2, shard0Small6_e3, shard0Small6_e4, shard0Small6_e5, shard0Small6_e6, shard0Small6_e7, shard0Small6_e8, shard0Small6_e9, shard0Small6_e10, shard0Small6_e11, shard0Small6_e12, shard0Small6_e13, shard0Small6_e14]

theorem shard0_s6_ok : checkShard shard0Small6 = true := by
  rw [shard0Small6]
  exact checkShard_cons shard0_s6_e0_ok (checkShard_cons shard0_s6_e1_ok (checkShard_cons shard0_s6_e2_ok (checkShard_cons shard0_s6_e3_ok (checkShard_cons shard0_s6_e4_ok (checkShard_cons shard0_s6_e5_ok (checkShard_cons shard0_s6_e6_ok (checkShard_cons shard0_s6_e7_ok (checkShard_cons shard0_s6_e8_ok (checkShard_cons shard0_s6_e9_ok (checkShard_cons shard0_s6_e10_ok (checkShard_cons shard0_s6_e11_ok (checkShard_cons shard0_s6_e12_ok (checkShard_cons shard0_s6_e13_ok (checkShard_cons shard0_s6_e14_ok (rfl)))))))))))))))

end Erdos1062Closure
