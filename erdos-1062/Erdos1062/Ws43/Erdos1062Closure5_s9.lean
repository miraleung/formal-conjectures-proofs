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
import Erdos1062.Ws43.Erdos1062Closure6_s8

/-!
# Erdős Problem 1062 — Closure Shard 5 Small 9
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def shard5Small9_e0 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 2, 64, 1, [
  [
    0x0]])

private theorem shard5_s9_e0_ok : checkShard [shard5Small9_e0] = true := by decide +kernel

def shard5Small9_e1 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 3, 63, 1, [
  [
    0x0]])

private theorem shard5_s9_e1_ok : checkShard [shard5Small9_e1] = true := by decide +kernel

def shard5Small9_e2 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 6, 0, 1, [
  [
    0x0]])

private theorem shard5_s9_e2_ok : checkShard [shard5Small9_e2] = true := by decide +kernel

def shard5Small9_e3 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 6, 63, 1, [
  [
    0x0]])

private theorem shard5_s9_e3_ok : checkShard [shard5Small9_e3] = true := by decide +kernel

def shard5Small9_e4 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 7, 32, 1, [
  [
    0x0]])

private theorem shard5_s9_e4_ok : checkShard [shard5Small9_e4] = true := by decide +kernel

def shard5Small9_e5 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 8, 20, 1, [
  [
    0x0]])

private theorem shard5_s9_e5_ok : checkShard [shard5Small9_e5] = true := by decide +kernel

def shard5Small9_e6 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 8, 35, 1, [
  [
    0x0]])

private theorem shard5_s9_e6_ok : checkShard [shard5Small9_e6] = true := by decide +kernel

def shard5Small9_e7 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 9, 30, 1, [
  [
    0x0]])

private theorem shard5_s9_e7_ok : checkShard [shard5Small9_e7] = true := by decide +kernel

def shard5Small9_e8 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 10, 29, 1, [
  [
    0x0]])

private theorem shard5_s9_e8_ok : checkShard [shard5Small9_e8] = true := by decide +kernel

def shard5Small9_e9 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 11, 26, 1, [
  [
    0x0]])

private theorem shard5_s9_e9_ok : checkShard [shard5Small9_e9] = true := by decide +kernel

def shard5Small9_e10 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 12, 24, 1, [
  [
    0x0]])

private theorem shard5_s9_e10_ok : checkShard [shard5Small9_e10] = true := by decide +kernel

def shard5Small9_e11 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 13, 16, 1, [
  [
    0x0]])

private theorem shard5_s9_e11_ok : checkShard [shard5Small9_e11] = true := by decide +kernel

def shard5Small9_e12 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 15, 5, 1, [
  [
    0x0]])

private theorem shard5_s9_e12_ok : checkShard [shard5Small9_e12] = true := by decide +kernel

def shard5Small9_e13 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 20, 15, 1, [
  [
    0x0]])

private theorem shard5_s9_e13_ok : checkShard [shard5Small9_e13] = true := by decide +kernel

def shard5Small9_e14 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 23, 15, 1, [
  [
    0x0]])

private theorem shard5_s9_e14_ok : checkShard [shard5Small9_e14] = true := by decide +kernel

def shard5Small9 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [shard5Small9_e0, shard5Small9_e1, shard5Small9_e2, shard5Small9_e3, shard5Small9_e4, shard5Small9_e5, shard5Small9_e6, shard5Small9_e7, shard5Small9_e8, shard5Small9_e9, shard5Small9_e10, shard5Small9_e11, shard5Small9_e12, shard5Small9_e13, shard5Small9_e14]

theorem shard5_s9_ok : checkShard shard5Small9 = true := by
  rw [shard5Small9]
  exact checkShard_cons shard5_s9_e0_ok (checkShard_cons shard5_s9_e1_ok (checkShard_cons shard5_s9_e2_ok (checkShard_cons shard5_s9_e3_ok (checkShard_cons shard5_s9_e4_ok (checkShard_cons shard5_s9_e5_ok (checkShard_cons shard5_s9_e6_ok (checkShard_cons shard5_s9_e7_ok (checkShard_cons shard5_s9_e8_ok (checkShard_cons shard5_s9_e9_ok (checkShard_cons shard5_s9_e10_ok (checkShard_cons shard5_s9_e11_ok (checkShard_cons shard5_s9_e12_ok (checkShard_cons shard5_s9_e13_ok (checkShard_cons shard5_s9_e14_ok (rfl)))))))))))))))

end Erdos1062Closure
