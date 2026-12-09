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
import Erdos1062.Ws43.Erdos1062Closure5_s10

/-!
# Erdős Problem 1062 — Closure Shard 6 Small 8
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def shard6Small8_e0 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 13, 17, 1, [
  [
    0x0]])

private theorem shard6_s8_e0_ok : checkShard [shard6Small8_e0] = true := by decide +kernel

def shard6Small8_e1 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 16, 5, 1, [
  [
    0x0]])

private theorem shard6_s8_e1_ok : checkShard [shard6Small8_e1] = true := by decide +kernel

def shard6Small8_e2 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 20, 18, 1, [
  [
    0x0]])

private theorem shard6_s8_e2_ok : checkShard [shard6Small8_e2] = true := by decide +kernel

def shard6Small8_e3 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 23, 16, 1, [
  [
    0x0]])

private theorem shard6_s8_e3_ok : checkShard [shard6Small8_e3] = true := by decide +kernel

def shard6Small8_e4 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 36, 58, 1, [
  [
    0x0]])

private theorem shard6_s8_e4_ok : checkShard [shard6Small8_e4] = true := by decide +kernel

def shard6Small8_e5 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 39, 42, 1, [
  [
    0x0]])

private theorem shard6_s8_e5_ok : checkShard [shard6Small8_e5] = true := by decide +kernel

def shard6Small8_e6 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 40, 42, 1, [
  [
    0x0]])

private theorem shard6_s8_e6_ok : checkShard [shard6Small8_e6] = true := by decide +kernel

def shard6Small8_e7 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 42, 28, 1, [
  [
    0x0]])

private theorem shard6_s8_e7_ok : checkShard [shard6Small8_e7] = true := by decide +kernel

def shard6Small8_e8 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 46, 0, 1, [
  [
    0x0]])

private theorem shard6_s8_e8_ok : checkShard [shard6Small8_e8] = true := by decide +kernel

def shard6Small8_e9 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 47, 39, 1, [
  [
    0x0]])

private theorem shard6_s8_e9_ok : checkShard [shard6Small8_e9] = true := by decide +kernel

def shard6Small8 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [shard6Small8_e0, shard6Small8_e1, shard6Small8_e2, shard6Small8_e3, shard6Small8_e4, shard6Small8_e5, shard6Small8_e6, shard6Small8_e7, shard6Small8_e8, shard6Small8_e9]

theorem shard6_s8_ok : checkShard shard6Small8 = true := by
  rw [shard6Small8]
  exact checkShard_cons shard6_s8_e0_ok (checkShard_cons shard6_s8_e1_ok (checkShard_cons shard6_s8_e2_ok (checkShard_cons shard6_s8_e3_ok (checkShard_cons shard6_s8_e4_ok (checkShard_cons shard6_s8_e5_ok (checkShard_cons shard6_s8_e6_ok (checkShard_cons shard6_s8_e7_ok (checkShard_cons shard6_s8_e8_ok (checkShard_cons shard6_s8_e9_ok (rfl))))))))))

end Erdos1062Closure
