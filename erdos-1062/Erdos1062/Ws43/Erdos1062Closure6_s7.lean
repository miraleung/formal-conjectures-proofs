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
import Erdos1062.Ws43.Erdos1062Closure5_s8

/-!
# Erdős Problem 1062 — Closure Shard 6 Small 7
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def shard6Small7_e0 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 14, 35, 59, [
  [
    0x66063c030e0001680166063c030e0005d94c05d9490202030b0001690167063d030e0001690167063d030e0006,
    0x5d94f05d94c0202030b00016801]])

private theorem shard6_s7_e0_ok : checkShard [shard6Small7_e0] = true := by decide +kernel

def shard6Small7_e1 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 0, 37, 45, [
  [
    0x5d93d05d93a010203090005d93e05d93b010203090005d93e05d93b010203090005d93f05d93c010203090004]])

private theorem shard6_s7_e1_ok : checkShard [shard6Small7_e1] = true := by decide +kernel

def shard6Small7_e2 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 8, 37, 45, [
  [
    0x5d93d05d93a010203090005d93e05d93b010203090005d93e05d93b010203090005d93f05d93c010203090004]])

private theorem shard6_s7_e2_ok : checkShard [shard6Small7_e2] = true := by decide +kernel

def shard6Small7_e3 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 7, 2, 37, [
  [
    0x14601440618030a00014601440618030a00014701450619030a00014701450619030a0004]])

private theorem shard6_s7_e3_ok : checkShard [shard6Small7_e3] = true := by decide +kernel

def shard6Small7_e4 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 2, 65, 1, [
  [
    0x0]])

private theorem shard6_s7_e4_ok : checkShard [shard6Small7_e4] = true := by decide +kernel

def shard6Small7_e5 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 3, 64, 1, [
  [
    0x0]])

private theorem shard6_s7_e5_ok : checkShard [shard6Small7_e5] = true := by decide +kernel

def shard6Small7_e6 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 6, 4, 1, [
  [
    0x0]])

private theorem shard6_s7_e6_ok : checkShard [shard6Small7_e6] = true := by decide +kernel

def shard6Small7_e7 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 6, 64, 1, [
  [
    0x0]])

private theorem shard6_s7_e7_ok : checkShard [shard6Small7_e7] = true := by decide +kernel

def shard6Small7_e8 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 7, 33, 1, [
  [
    0x0]])

private theorem shard6_s7_e8_ok : checkShard [shard6Small7_e8] = true := by decide +kernel

def shard6Small7_e9 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 8, 21, 1, [
  [
    0x0]])

private theorem shard6_s7_e9_ok : checkShard [shard6Small7_e9] = true := by decide +kernel

def shard6Small7_e10 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 8, 36, 1, [
  [
    0x0]])

private theorem shard6_s7_e10_ok : checkShard [shard6Small7_e10] = true := by decide +kernel

def shard6Small7_e11 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 9, 33, 1, [
  [
    0x0]])

private theorem shard6_s7_e11_ok : checkShard [shard6Small7_e11] = true := by decide +kernel

def shard6Small7_e12 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 10, 30, 1, [
  [
    0x0]])

private theorem shard6_s7_e12_ok : checkShard [shard6Small7_e12] = true := by decide +kernel

def shard6Small7_e13 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 11, 28, 1, [
  [
    0x0]])

private theorem shard6_s7_e13_ok : checkShard [shard6Small7_e13] = true := by decide +kernel

def shard6Small7_e14 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 12, 25, 1, [
  [
    0x0]])

private theorem shard6_s7_e14_ok : checkShard [shard6Small7_e14] = true := by decide +kernel

def shard6Small7 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [shard6Small7_e0, shard6Small7_e1, shard6Small7_e2, shard6Small7_e3, shard6Small7_e4, shard6Small7_e5, shard6Small7_e6, shard6Small7_e7, shard6Small7_e8, shard6Small7_e9, shard6Small7_e10, shard6Small7_e11, shard6Small7_e12, shard6Small7_e13, shard6Small7_e14]

theorem shard6_s7_ok : checkShard shard6Small7 = true := by
  rw [shard6Small7]
  exact checkShard_cons shard6_s7_e0_ok (checkShard_cons shard6_s7_e1_ok (checkShard_cons shard6_s7_e2_ok (checkShard_cons shard6_s7_e3_ok (checkShard_cons shard6_s7_e4_ok (checkShard_cons shard6_s7_e5_ok (checkShard_cons shard6_s7_e6_ok (checkShard_cons shard6_s7_e7_ok (checkShard_cons shard6_s7_e8_ok (checkShard_cons shard6_s7_e9_ok (checkShard_cons shard6_s7_e10_ok (checkShard_cons shard6_s7_e11_ok (checkShard_cons shard6_s7_e12_ok (checkShard_cons shard6_s7_e13_ok (checkShard_cons shard6_s7_e14_ok (rfl)))))))))))))))

end Erdos1062Closure
