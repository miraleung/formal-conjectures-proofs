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
import Erdos1062.Ws43.Erdos1062ClosureFast5

/-!
# Erdős Problem 1062 — Closure Shard 1 Small 9
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def shard1Small9_e0 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 12, 28, 1, [
  [
    0x0]])

private theorem shard1_s9_e0_ok : checkShard [shard1Small9_e0] = true := by decide +kernel

def shard1Small9_e1 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 14, 15, 1, [
  [
    0x0]])

private theorem shard1_s9_e1_ok : checkShard [shard1Small9_e1] = true := by decide +kernel

def shard1Small9_e2 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 17, 5, 1, [
  [
    0x0]])

private theorem shard1_s9_e2_ok : checkShard [shard1Small9_e2] = true := by decide +kernel

def shard1Small9_e3 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 22, 14, 1, [
  [
    0x0]])

private theorem shard1_s9_e3_ok : checkShard [shard1Small9_e3] = true := by decide +kernel

def shard1Small9_e4 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 32, 41, 1, [
  [
    0x0]])

private theorem shard1_s9_e4_ok : checkShard [shard1Small9_e4] = true := by decide +kernel

def shard1Small9_e5 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 37, 41, 1, [
  [
    0x0]])

private theorem shard1_s9_e5_ok : checkShard [shard1Small9_e5] = true := by decide +kernel

def shard1Small9_e6 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 39, 45, 1, [
  [
    0x0]])

private theorem shard1_s9_e6_ok : checkShard [shard1Small9_e6] = true := by decide +kernel

def shard1Small9_e7 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 40, 45, 1, [
  [
    0x0]])

private theorem shard1_s9_e7_ok : checkShard [shard1Small9_e7] = true := by decide +kernel

def shard1Small9_e8 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 45, 2, 1, [
  [
    0x0]])

private theorem shard1_s9_e8_ok : checkShard [shard1Small9_e8] = true := by decide +kernel

def shard1Small9_e9 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 46, 39, 1, [
  [
    0x0]])

private theorem shard1_s9_e9_ok : checkShard [shard1Small9_e9] = true := by decide +kernel

def shard1Small9 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [shard1Small9_e0, shard1Small9_e1, shard1Small9_e2, shard1Small9_e3, shard1Small9_e4, shard1Small9_e5, shard1Small9_e6, shard1Small9_e7, shard1Small9_e8, shard1Small9_e9]

theorem shard1_s9_ok : checkShard shard1Small9 = true := by
  rw [shard1Small9]
  exact checkShard_cons shard1_s9_e0_ok (checkShard_cons shard1_s9_e1_ok (checkShard_cons shard1_s9_e2_ok (checkShard_cons shard1_s9_e3_ok (checkShard_cons shard1_s9_e4_ok (checkShard_cons shard1_s9_e5_ok (checkShard_cons shard1_s9_e6_ok (checkShard_cons shard1_s9_e7_ok (checkShard_cons shard1_s9_e8_ok (checkShard_cons shard1_s9_e9_ok (rfl))))))))))

end Erdos1062Closure
