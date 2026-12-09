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
import Erdos1062.Ws43.Erdos1062Closure7_s9

/-!
# Erdős Problem 1062 — Closure Shard 2 Small 8
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def shard2Small8_e0 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 7, 66, 1, [
  [
    0x0]])

private theorem shard2_s8_e0_ok : checkShard [shard2Small8_e0] = true := by decide +kernel

def shard2Small8_e1 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 8, 30, 1, [
  [
    0x0]])

private theorem shard2_s8_e1_ok : checkShard [shard2Small8_e1] = true := by decide +kernel

def shard2Small8_e2 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 9, 23, 1, [
  [
    0x0]])

private theorem shard2_s8_e2_ok : checkShard [shard2Small8_e2] = true := by decide +kernel

def shard2Small8_e3 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 10, 22, 1, [
  [
    0x0]])

private theorem shard2_s8_e3_ok : checkShard [shard2Small8_e3] = true := by decide +kernel

def shard2Small8_e4 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 11, 22, 1, [
  [
    0x0]])

private theorem shard2_s8_e4_ok : checkShard [shard2Small8_e4] = true := by decide +kernel

def shard2Small8_e5 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 11, 32, 1, [
  [
    0x0]])

private theorem shard2_s8_e5_ok : checkShard [shard2Small8_e5] = true := by decide +kernel

def shard2Small8_e6 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 12, 29, 1, [
  [
    0x0]])

private theorem shard2_s8_e6_ok : checkShard [shard2Small8_e6] = true := by decide +kernel

def shard2Small8_e7 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 14, 16, 1, [
  [
    0x0]])

private theorem shard2_s8_e7_ok : checkShard [shard2Small8_e7] = true := by decide +kernel

def shard2Small8_e8 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 17, 6, 1, [
  [
    0x0]])

private theorem shard2_s8_e8_ok : checkShard [shard2Small8_e8] = true := by decide +kernel

def shard2Small8_e9 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 22, 15, 1, [
  [
    0x0]])

private theorem shard2_s8_e9_ok : checkShard [shard2Small8_e9] = true := by decide +kernel

def shard2Small8_e10 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 33, 41, 1, [
  [
    0x0]])

private theorem shard2_s8_e10_ok : checkShard [shard2Small8_e10] = true := by decide +kernel

def shard2Small8_e11 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 38, 41, 1, [
  [
    0x0]])

private theorem shard2_s8_e11_ok : checkShard [shard2Small8_e11] = true := by decide +kernel

def shard2Small8_e12 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 39, 46, 1, [
  [
    0x0]])

private theorem shard2_s8_e12_ok : checkShard [shard2Small8_e12] = true := by decide +kernel

def shard2Small8_e13 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 40, 46, 1, [
  [
    0x0]])

private theorem shard2_s8_e13_ok : checkShard [shard2Small8_e13] = true := by decide +kernel

def shard2Small8_e14 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 45, 3, 1, [
  [
    0x0]])

private theorem shard2_s8_e14_ok : checkShard [shard2Small8_e14] = true := by decide +kernel

def shard2Small8 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [shard2Small8_e0, shard2Small8_e1, shard2Small8_e2, shard2Small8_e3, shard2Small8_e4, shard2Small8_e5, shard2Small8_e6, shard2Small8_e7, shard2Small8_e8, shard2Small8_e9, shard2Small8_e10, shard2Small8_e11, shard2Small8_e12, shard2Small8_e13, shard2Small8_e14]

theorem shard2_s8_ok : checkShard shard2Small8 = true := by
  rw [shard2Small8]
  exact checkShard_cons shard2_s8_e0_ok (checkShard_cons shard2_s8_e1_ok (checkShard_cons shard2_s8_e2_ok (checkShard_cons shard2_s8_e3_ok (checkShard_cons shard2_s8_e4_ok (checkShard_cons shard2_s8_e5_ok (checkShard_cons shard2_s8_e6_ok (checkShard_cons shard2_s8_e7_ok (checkShard_cons shard2_s8_e8_ok (checkShard_cons shard2_s8_e9_ok (checkShard_cons shard2_s8_e10_ok (checkShard_cons shard2_s8_e11_ok (checkShard_cons shard2_s8_e12_ok (checkShard_cons shard2_s8_e13_ok (checkShard_cons shard2_s8_e14_ok (rfl)))))))))))))))

end Erdos1062Closure
