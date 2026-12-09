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
import Erdos1062.Ws43.Erdos1062ClosureFast9

/-!
# Erdős Problem 1062 — Closure Shard 5 Small 10
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def shard5Small10_e0 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 36, 41, 1, [
  [
    0x0]])

private theorem shard5_s10_e0_ok : checkShard [shard5Small10_e0] = true := by decide +kernel

def shard5Small10_e1 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 39, 41, 1, [
  [
    0x0]])

private theorem shard5_s10_e1_ok : checkShard [shard5Small10_e1] = true := by decide +kernel

def shard5Small10_e2 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 40, 41, 1, [
  [
    0x0]])

private theorem shard5_s10_e2_ok : checkShard [shard5Small10_e2] = true := by decide +kernel

def shard5Small10_e3 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 41, 53, 1, [
  [
    0x0]])

private theorem shard5_s10_e3_ok : checkShard [shard5Small10_e3] = true := by decide +kernel

def shard5Small10_e4 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 45, 68, 1, [
  [
    0x0]])

private theorem shard5_s10_e4_ok : checkShard [shard5Small10_e4] = true := by decide +kernel

def shard5Small10_e5 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 47, 4, 1, [
  [
    0x0]])

private theorem shard5_s10_e5_ok : checkShard [shard5Small10_e5] = true := by decide +kernel

def shard5Small10 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [shard5Small10_e0, shard5Small10_e1, shard5Small10_e2, shard5Small10_e3, shard5Small10_e4, shard5Small10_e5]

theorem shard5_s10_ok : checkShard shard5Small10 = true := by
  rw [shard5Small10]
  exact checkShard_cons shard5_s10_e0_ok (checkShard_cons shard5_s10_e1_ok (checkShard_cons shard5_s10_e2_ok (checkShard_cons shard5_s10_e3_ok (checkShard_cons shard5_s10_e4_ok (checkShard_cons shard5_s10_e5_ok (rfl))))))

end Erdos1062Closure
