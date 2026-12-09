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
import Erdos1062.Ws43.Erdos1062Closure2_s8

/-!
# Erdős Problem 1062 — Closure Shard 4 Small 7
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def shard4Small7_e0 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 44, 53, 67, [
  [
    0x10198010196067c031400010198010196067c031400010198010196067c031400010198010196067c03140006,
    0x1019401019206780314000101940101920678031400]])

private theorem shard4_s7_e0_ok : checkShard [shard4Small7_e0] = true := by decide +kernel

def shard4Small7_e1 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 7, 37, 45, [
  [
    0x5d93d05d93a010203090005d93e05d93b010203090005d93e05d93b010203090005d93f05d93c010203090004]])

private theorem shard4_s7_e1_ok : checkShard [shard4Small7_e1] = true := by decide +kernel

def shard4Small7_e2 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 10, 21, 43, [
  [
    0x1f36a01f3680bb2480402040f0001f36e01f36c0bb24c0402040f0001f36e01f36c0bb24c0402040f0003]])

private theorem shard4_s7_e2_ok : checkShard [shard4Small7_e2] = true := by decide +kernel

def shard4Small7_e3 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 39, 67, 29, [
  [
    0x1f36d01f36b0bb24b0202040f0001f36e01f36c0bb24c0202040f0002]])

private theorem shard4_s7_e3_ok : checkShard [shard4Small7_e3] = true := by decide +kernel

def shard4Small7_e4 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 0, 36, 1, [
  [
    0x0]])

private theorem shard4_s7_e4_ok : checkShard [shard4Small7_e4] = true := by decide +kernel

def shard4Small7_e5 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 1, 62, 1, [
  [
    0x0]])

private theorem shard4_s7_e5_ok : checkShard [shard4Small7_e5] = true := by decide +kernel

def shard4Small7_e6 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 2, 63, 1, [
  [
    0x0]])

private theorem shard4_s7_e6_ok : checkShard [shard4Small7_e6] = true := by decide +kernel

def shard4Small7_e7 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 3, 62, 1, [
  [
    0x0]])

private theorem shard4_s7_e7_ok : checkShard [shard4Small7_e7] = true := by decide +kernel

def shard4Small7_e8 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 5, 36, 1, [
  [
    0x0]])

private theorem shard4_s7_e8_ok : checkShard [shard4Small7_e8] = true := by decide +kernel

def shard4Small7_e9 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 6, 62, 1, [
  [
    0x0]])

private theorem shard4_s7_e9_ok : checkShard [shard4Small7_e9] = true := by decide +kernel

def shard4Small7_e10 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 7, 31, 1, [
  [
    0x0]])

private theorem shard4_s7_e10_ok : checkShard [shard4Small7_e10] = true := by decide +kernel

def shard4Small7_e11 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 7, 68, 1, [
  [
    0x0]])

private theorem shard4_s7_e11_ok : checkShard [shard4Small7_e11] = true := by decide +kernel

def shard4Small7_e12 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 8, 33, 1, [
  [
    0x0]])

private theorem shard4_s7_e12_ok : checkShard [shard4Small7_e12] = true := by decide +kernel

def shard4Small7_e13 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 9, 29, 1, [
  [
    0x0]])

private theorem shard4_s7_e13_ok : checkShard [shard4Small7_e13] = true := by decide +kernel

def shard4Small7_e14 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 10, 28, 1, [
  [
    0x0]])

private theorem shard4_s7_e14_ok : checkShard [shard4Small7_e14] = true := by decide +kernel

def shard4Small7 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [shard4Small7_e0, shard4Small7_e1, shard4Small7_e2, shard4Small7_e3, shard4Small7_e4, shard4Small7_e5, shard4Small7_e6, shard4Small7_e7, shard4Small7_e8, shard4Small7_e9, shard4Small7_e10, shard4Small7_e11, shard4Small7_e12, shard4Small7_e13, shard4Small7_e14]

theorem shard4_s7_ok : checkShard shard4Small7 = true := by
  rw [shard4Small7]
  exact checkShard_cons shard4_s7_e0_ok (checkShard_cons shard4_s7_e1_ok (checkShard_cons shard4_s7_e2_ok (checkShard_cons shard4_s7_e3_ok (checkShard_cons shard4_s7_e4_ok (checkShard_cons shard4_s7_e5_ok (checkShard_cons shard4_s7_e6_ok (checkShard_cons shard4_s7_e7_ok (checkShard_cons shard4_s7_e8_ok (checkShard_cons shard4_s7_e9_ok (checkShard_cons shard4_s7_e10_ok (checkShard_cons shard4_s7_e11_ok (checkShard_cons shard4_s7_e12_ok (checkShard_cons shard4_s7_e13_ok (checkShard_cons shard4_s7_e14_ok (rfl)))))))))))))))

end Erdos1062Closure
