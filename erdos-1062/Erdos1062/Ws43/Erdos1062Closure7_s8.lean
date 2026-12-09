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
import Erdos1062.Ws43.Erdos1062Closure0_s7

/-!
# Erdős Problem 1062 — Closure Shard 7 Small 8
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def shard7Small8_e0 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 6, 66, 1, [
  [
    0x0]])

private theorem shard7_s8_e0_ok : checkShard [shard7Small8_e0] = true := by decide +kernel

def shard7Small8_e1 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 7, 35, 1, [
  [
    0x0]])

private theorem shard7_s8_e1_ok : checkShard [shard7Small8_e1] = true := by decide +kernel

def shard7Small8_e2 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 8, 22, 1, [
  [
    0x0]])

private theorem shard7_s8_e2_ok : checkShard [shard7Small8_e2] = true := by decide +kernel

def shard7Small8_e3 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 9, 20, 1, [
  [
    0x0]])

private theorem shard7_s8_e3_ok : checkShard [shard7Small8_e3] = true := by decide +kernel

def shard7Small8_e4 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 9, 35, 1, [
  [
    0x0]])

private theorem shard7_s8_e4_ok : checkShard [shard7Small8_e4] = true := by decide +kernel

def shard7Small8_e5 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 10, 31, 1, [
  [
    0x0]])

private theorem shard7_s8_e5_ok : checkShard [shard7Small8_e5] = true := by decide +kernel

def shard7Small8_e6 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 11, 29, 1, [
  [
    0x0]])

private theorem shard7_s8_e6_ok : checkShard [shard7Small8_e6] = true := by decide +kernel

def shard7Small8_e7 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 12, 26, 1, [
  [
    0x0]])

private theorem shard7_s8_e7_ok : checkShard [shard7Small8_e7] = true := by decide +kernel

def shard7Small8_e8 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 13, 18, 1, [
  [
    0x0]])

private theorem shard7_s8_e8_ok : checkShard [shard7Small8_e8] = true := by decide +kernel

def shard7Small8_e9 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 16, 6, 1, [
  [
    0x0]])

private theorem shard7_s8_e9_ok : checkShard [shard7Small8_e9] = true := by decide +kernel

def shard7Small8_e10 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 21, 14, 1, [
  [
    0x0]])

private theorem shard7_s8_e10_ok : checkShard [shard7Small8_e10] = true := by decide +kernel

def shard7Small8_e11 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 23, 18, 1, [
  [
    0x0]])

private theorem shard7_s8_e11_ok : checkShard [shard7Small8_e11] = true := by decide +kernel

def shard7Small8_e12 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 36, 59, 1, [
  [
    0x0]])

private theorem shard7_s8_e12_ok : checkShard [shard7Small8_e12] = true := by decide +kernel

def shard7Small8_e13 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 39, 43, 1, [
  [
    0x0]])

private theorem shard7_s8_e13_ok : checkShard [shard7Small8_e13] = true := by decide +kernel

def shard7Small8_e14 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 40, 43, 1, [
  [
    0x0]])

private theorem shard7_s8_e14_ok : checkShard [shard7Small8_e14] = true := by decide +kernel

def shard7Small8 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [shard7Small8_e0, shard7Small8_e1, shard7Small8_e2, shard7Small8_e3, shard7Small8_e4, shard7Small8_e5, shard7Small8_e6, shard7Small8_e7, shard7Small8_e8, shard7Small8_e9, shard7Small8_e10, shard7Small8_e11, shard7Small8_e12, shard7Small8_e13, shard7Small8_e14]

theorem shard7_s8_ok : checkShard shard7Small8 = true := by
  rw [shard7Small8]
  exact checkShard_cons shard7_s8_e0_ok (checkShard_cons shard7_s8_e1_ok (checkShard_cons shard7_s8_e2_ok (checkShard_cons shard7_s8_e3_ok (checkShard_cons shard7_s8_e4_ok (checkShard_cons shard7_s8_e5_ok (checkShard_cons shard7_s8_e6_ok (checkShard_cons shard7_s8_e7_ok (checkShard_cons shard7_s8_e8_ok (checkShard_cons shard7_s8_e9_ok (checkShard_cons shard7_s8_e10_ok (checkShard_cons shard7_s8_e11_ok (checkShard_cons shard7_s8_e12_ok (checkShard_cons shard7_s8_e13_ok (checkShard_cons shard7_s8_e14_ok (rfl)))))))))))))))

end Erdos1062Closure
