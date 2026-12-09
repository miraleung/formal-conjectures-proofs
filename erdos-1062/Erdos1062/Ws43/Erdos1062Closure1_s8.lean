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
import Erdos1062.Ws43.Erdos1062Closure4_s8

/-!
# Erdős Problem 1062 — Closure Shard 1 Small 8
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def shard1Small8_e0 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 6, 37, 45, [
  [
    0x5d93d05d93a010203090005d93e05d93b010203090005d93e05d93b010203090005d93f05d93c010203090004]])

private theorem shard1_s8_e0_ok : checkShard [shard1Small8_e0] = true := by decide +kernel

def shard1Small8_e1 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 42, 53, 45, [
  [
    0x10802c108029010003070010802d10802a010003070010802d10802a010003070010802e10802b010003070004]])

private theorem shard1_s8_e1_ok : checkShard [shard1Small8_e1] = true := by decide +kernel

def shard1Small8_e2 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (1, 39, 67, 29, [
  [
    0x1f36c01f36a0bb24b0202040f0001f36d01f36b0bb24c0202040f0002]])

private theorem shard1_s8_e2_ok : checkShard [shard1Small8_e2] = true := by decide +kernel

def shard1Small8_e3 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 1, 2, 1, [
  [
    0x0]])

private theorem shard1_s8_e3_ok : checkShard [shard1Small8_e3] = true := by decide +kernel

def shard1Small8_e4 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 1, 65, 1, [
  [
    0x0]])

private theorem shard1_s8_e4_ok : checkShard [shard1Small8_e4] = true := by decide +kernel

def shard1Small8_e5 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 3, 0, 1, [
  [
    0x0]])

private theorem shard1_s8_e5_ok : checkShard [shard1Small8_e5] = true := by decide +kernel

def shard1Small8_e6 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 3, 67, 1, [
  [
    0x0]])

private theorem shard1_s8_e6_ok : checkShard [shard1Small8_e6] = true := by decide +kernel

def shard1Small8_e7 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 6, 33, 1, [
  [
    0x0]])

private theorem shard1_s8_e7_ok : checkShard [shard1Small8_e7] = true := by decide +kernel

def shard1Small8_e8 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 6, 68, 1, [
  [
    0x0]])

private theorem shard1_s8_e8_ok : checkShard [shard1Small8_e8] = true := by decide +kernel

def shard1Small8_e9 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 7, 64, 1, [
  [
    0x0]])

private theorem shard1_s8_e9_ok : checkShard [shard1Small8_e9] = true := by decide +kernel

def shard1Small8_e10 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 8, 28, 1, [
  [
    0x0]])

private theorem shard1_s8_e10_ok : checkShard [shard1Small8_e10] = true := by decide +kernel

def shard1Small8_e11 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 9, 22, 1, [
  [
    0x0]])

private theorem shard1_s8_e11_ok : checkShard [shard1Small8_e11] = true := by decide +kernel

def shard1Small8_e12 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 10, 20, 1, [
  [
    0x0]])

private theorem shard1_s8_e12_ok : checkShard [shard1Small8_e12] = true := by decide +kernel

def shard1Small8_e13 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 11, 20, 1, [
  [
    0x0]])

private theorem shard1_s8_e13_ok : checkShard [shard1Small8_e13] = true := by decide +kernel

def shard1Small8_e14 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 11, 31, 1, [
  [
    0x0]])

private theorem shard1_s8_e14_ok : checkShard [shard1Small8_e14] = true := by decide +kernel

def shard1Small8 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [shard1Small8_e0, shard1Small8_e1, shard1Small8_e2, shard1Small8_e3, shard1Small8_e4, shard1Small8_e5, shard1Small8_e6, shard1Small8_e7, shard1Small8_e8, shard1Small8_e9, shard1Small8_e10, shard1Small8_e11, shard1Small8_e12, shard1Small8_e13, shard1Small8_e14]

theorem shard1_s8_ok : checkShard shard1Small8 = true := by
  rw [shard1Small8]
  exact checkShard_cons shard1_s8_e0_ok (checkShard_cons shard1_s8_e1_ok (checkShard_cons shard1_s8_e2_ok (checkShard_cons shard1_s8_e3_ok (checkShard_cons shard1_s8_e4_ok (checkShard_cons shard1_s8_e5_ok (checkShard_cons shard1_s8_e6_ok (checkShard_cons shard1_s8_e7_ok (checkShard_cons shard1_s8_e8_ok (checkShard_cons shard1_s8_e9_ok (checkShard_cons shard1_s8_e10_ok (checkShard_cons shard1_s8_e11_ok (checkShard_cons shard1_s8_e12_ok (checkShard_cons shard1_s8_e13_ok (checkShard_cons shard1_s8_e14_ok (rfl)))))))))))))))

end Erdos1062Closure
