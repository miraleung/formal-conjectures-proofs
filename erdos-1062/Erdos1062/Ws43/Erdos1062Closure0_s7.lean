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
import Erdos1062.Ws43.Erdos1062Closure0_s8

/-!
# Erdős Problem 1062 — Closure Shard 0 Small 7
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def shard0Small7_e0 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 7, 36, 1, [
  [
    0x0]])

private theorem shard0_s7_e0_ok : checkShard [shard0Small7_e0] = true := by decide +kernel

def shard0Small7_e1 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 8, 23, 1, [
  [
    0x0]])

private theorem shard0_s7_e1_ok : checkShard [shard0Small7_e1] = true := by decide +kernel

def shard0Small7_e2 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 9, 21, 1, [
  [
    0x0]])

private theorem shard0_s7_e2_ok : checkShard [shard0Small7_e2] = true := by decide +kernel

def shard0Small7_e3 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 9, 36, 1, [
  [
    0x0]])

private theorem shard0_s7_e3_ok : checkShard [shard0Small7_e3] = true := by decide +kernel

def shard0Small7_e4 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 10, 36, 1, [
  [
    0x0]])

private theorem shard0_s7_e4_ok : checkShard [shard0Small7_e4] = true := by decide +kernel

def shard0Small7_e5 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 11, 30, 1, [
  [
    0x0]])

private theorem shard0_s7_e5_ok : checkShard [shard0Small7_e5] = true := by decide +kernel

def shard0Small7_e6 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 12, 27, 1, [
  [
    0x0]])

private theorem shard0_s7_e6_ok : checkShard [shard0Small7_e6] = true := by decide +kernel

def shard0Small7_e7 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 14, 14, 1, [
  [
    0x0]])

private theorem shard0_s7_e7_ok : checkShard [shard0Small7_e7] = true := by decide +kernel

def shard0Small7_e8 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 16, 7, 1, [
  [
    0x0]])

private theorem shard0_s7_e8_ok : checkShard [shard0Small7_e8] = true := by decide +kernel

def shard0Small7_e9 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 21, 15, 1, [
  [
    0x0]])

private theorem shard0_s7_e9_ok : checkShard [shard0Small7_e9] = true := by decide +kernel

def shard0Small7_e10 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 31, 41, 1, [
  [
    0x0]])

private theorem shard0_s7_e10_ok : checkShard [shard0Small7_e10] = true := by decide +kernel

def shard0Small7_e11 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 36, 60, 1, [
  [
    0x0]])

private theorem shard0_s7_e11_ok : checkShard [shard0Small7_e11] = true := by decide +kernel

def shard0Small7_e12 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 39, 44, 1, [
  [
    0x0]])

private theorem shard0_s7_e12_ok : checkShard [shard0Small7_e12] = true := by decide +kernel

def shard0Small7_e13 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 40, 44, 1, [
  [
    0x0]])

private theorem shard0_s7_e13_ok : checkShard [shard0Small7_e13] = true := by decide +kernel

def shard0Small7_e14 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 45, 0, 1, [
  [
    0x0]])

private theorem shard0_s7_e14_ok : checkShard [shard0Small7_e14] = true := by decide +kernel

def shard0Small7 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [shard0Small7_e0, shard0Small7_e1, shard0Small7_e2, shard0Small7_e3, shard0Small7_e4, shard0Small7_e5, shard0Small7_e6, shard0Small7_e7, shard0Small7_e8, shard0Small7_e9, shard0Small7_e10, shard0Small7_e11, shard0Small7_e12, shard0Small7_e13, shard0Small7_e14]

theorem shard0_s7_ok : checkShard shard0Small7 = true := by
  rw [shard0Small7]
  exact checkShard_cons shard0_s7_e0_ok (checkShard_cons shard0_s7_e1_ok (checkShard_cons shard0_s7_e2_ok (checkShard_cons shard0_s7_e3_ok (checkShard_cons shard0_s7_e4_ok (checkShard_cons shard0_s7_e5_ok (checkShard_cons shard0_s7_e6_ok (checkShard_cons shard0_s7_e7_ok (checkShard_cons shard0_s7_e8_ok (checkShard_cons shard0_s7_e9_ok (checkShard_cons shard0_s7_e10_ok (checkShard_cons shard0_s7_e11_ok (checkShard_cons shard0_s7_e12_ok (checkShard_cons shard0_s7_e13_ok (checkShard_cons shard0_s7_e14_ok (rfl)))))))))))))))

end Erdos1062Closure
