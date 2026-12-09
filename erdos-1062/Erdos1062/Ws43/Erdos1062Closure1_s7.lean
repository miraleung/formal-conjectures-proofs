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
import Erdos1062.Ws43.Erdos1062Closure3_s7

/-!
# Erdős Problem 1062 — Closure Shard 1 Small 7
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def shard1Small7_e0 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 21, 18, 225, [
  [
    0xa00014a0238020b0001420138020a0001420138020a00014a0238020b0001420138020a00014a0238020b0020,
    0x137020a0001410137020a0001490237020b0001410137020a0001490237020b00014a0238020b000142013802,
    0x1490237020b0001410137020a0001490237020b0001490237020b0001410137020a0001490237020b000141,
    0x36020a0001480236020b0001490237020b0001410137020a0001490237020b0001410137020a0001410137020a,
    0x1480236020b0001400136020a0001480236020b0001400136020a0001400136020a0001480236020b00014001]])

private theorem shard1_s7_e0_ok : checkShard [shard1Small7_e0] = true := by decide +kernel

def shard1Small7_e1 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (2, 35, 38, 109, [
  [
    0x34013106130308000137013406130308000134013106130308000138013506130308000135013206130308000c,
    0x330130061203080001340131061203080001360133061303080001330130061303080001370134061303080001,
    0x132012f061203080001330130061203080001]])

private theorem shard1_s7_e1_ok : checkShard [shard1Small7_e1] = true := by decide +kernel

def shard1Small7_e2 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 0, 30, 194, [
  [
    0x85010182066a031200011c020a0206000116010a020600011c020a0206001b01881b018601a26e020204120018,
    0x110010a020600011c020a0206000110010a020600011c020a0206000110010a020600011b020a0206000101,
    0xa0206000110010a0206000110010a0206000110010a0206000110010a0206000110010a020600011b020a0206,
    0x11b020a0206001b01881b018601a26e0202041200011c020a0206000116010a0206000116010a020600011001,
    0x1b01841b018201a26a0202041200]])

private theorem shard1_s7_e2_ok : checkShard [shard1Small7_e2] = true := by decide +kernel

def shard1Small7_e3 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 5, 0, 177, [
  [
    0x48034048031010003080004803504803201000308000480350480320100030800048036048033010003080010,
    0x480330480300100030800048034048031010003080004803404803101000308000480350480320100030800,
    0x80004803304803001000308000480340480310100030800048034048031010003080004803504803201000308,
    0x4803204802f010003080004803304803001000308000480330480300100030800048034048031010003]])

private theorem shard1_s7_e3_ok : checkShard [shard1Small7_e3] = true := by decide +kernel

def shard1Small7_e4 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 19, 7, 177, [
  [
    0x8802d08802a010003070008802e08802b010003070008802e08802b010003070008802f08802c010003070010,
    0x8802c088029010003070008802d08802a010003070008802d08802a010003070008802e08802b0100030700,
    0x70008802c088029010003070008802d08802a010003070008802d08802a010003070008802e08802b01000307,
    0x8802b088028010003070008802c088029010003070008802c088029010003070008802d08802a010003]])

private theorem shard1_s7_e4_ok : checkShard [shard1Small7_e4] = true := by decide +kernel

def shard1Small7_e5 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 45, 67, 169, [
  [
    0xf0001f36d01f36b0bb24b0202040f0001f36e01f36c0bb24c0202040f0001f36e01f36c0bb24c0202040f000c,
    0x202040f0001f36d01f36b0bb24b0202040f0001f36e01f36c0bb24c0202040f0001f36e01f36c0bb24c020204,
    0xbb2470202040f0001f36a01f3680bb2480202040f0001f36e01f36c0bb24c0202040f0001f36e01f36c0bb24c,
    0x1f36a01f3680bb2480202040f0001f36a01f3680bb2480202040f0001f36901f367]])

private theorem shard1_s7_e5_ok : checkShard [shard1Small7_e5] = true := by decide +kernel

def shard1Small7_e6 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 0, 33, 129, [
  [
    0x770212000101810177021200010185017b021200010185017b021200010185017b021200010185017b02120010,
    0x10184017a021200010184017a021200010184017a0212000101810177021200010181017702120001018101,
    0x101800176021200010180017602120001018001760212000101800176021200010184017a0212]])

private theorem shard1_s7_e6_ok : checkShard [shard1Small7_e6] = true := by decide +kernel

def shard1Small7_e7 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 5, 2, 125, [
  [
    0x3080004803504803201000308000480360480330100030800014701450619030a00014701450619030a000c,
    0x350480320100030800014601440618030a00014601440618030a00048034048031010003080004803504803201,
    0x480330480300100030800048034048031010003080004803404803101000308000480]])

private theorem shard1_s7_e7_ok : checkShard [shard1Small7_e7] = true := by decide +kernel

def shard1Small7_e8 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 46, 3, 117, [
  [
    0x5901f3570bb2340202040c0001f35801f3560bb2340202040c00015a01570635030c00015a01570635030c0009,
    0x1f35501f3530bb2340202040c0001f35901f3570bb2340202040c0001f35801f3560bb2340202040c0001f3,
    0x1f35501f3530bb2330202040c0001f35401f3520bb2330202040c]])

private theorem shard1_s7_e8_ok : checkShard [shard1Small7_e8] = true := by decide +kernel

def shard1Small7_e9 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 45, 40, 113, [
  [
    0x800118b34118b3266c2130202040800118b34118b3266c2130202040800118b35118b3366c213020204080008,
    0x202040800118b33118b3166c2120202040800118b34118b3266c2120202040800118b33118b3166c213020204,
    0x118b32118b3066c2120202040800118b33118b3166c212]])

private theorem shard1_s7_e9_ok : checkShard [shard1Small7_e9] = true := by decide +kernel

def shard1Small7_e10 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 44, 41, 105, [
  [
    0x2020413000901870901853676020204130009018b090189367a020204130009018b090189367a020204130008,
    0x8d09018b367c020204130009018a0901883679020204130009018d09018b367c020204130009018a0901883679,
    0x90186090184367502020413000901]])

private theorem shard1_s7_e10_ok : checkShard [shard1Small7_e10] = true := by decide +kernel

def shard1Small7_e11 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 6, 30, 97, [
  [
    0x412001b01871b018501a26d02020412001b01821b018001a26802020412001b01811b7f01a267020204120007,
    0x6602020412001b01881b018601a26e02020412001b01871b018501a26d02020412001b01881b018601a26e0202,
    0x1b01801b7e01a2]])

private theorem shard1_s7_e11_ok : checkShard [shard1Small7_e11] = true := by decide +kernel

def shard1Small7_e12 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (1, 20, 14, 73, [
  [
    0x2d012a060d030700012c0129060d030700012d012a060d030700012d012a060d030700012e012b060d03070008,
    0x12b0128060d030700012c0129060d030700012c0129060d03070001]])

private theorem shard1_s7_e12_ok : checkShard [shard1Small7_e12] = true := by decide +kernel

def shard1Small7_e13 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 10, 35, 67, [
  [
    0x5d94b05d9480202030b0005d94b05d9480202030b0005d94f05d94c0202030b0005d94c05d9490202030b0006,
    0x5d94a05d9470202030b0005d94e05d94b0202030b00]])

private theorem shard1_s7_e13_ok : checkShard [shard1Small7_e13] = true := by decide +kernel

def shard1Small7_e14 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 43, 53, 67, [
  [
    0x10198010196067c031400010198010196067c031400010198010196067c031400010198010196067c03140006,
    0x1019401019206780314000101940101920678031400]])

private theorem shard1_s7_e14_ok : checkShard [shard1Small7_e14] = true := by decide +kernel

def shard1Small7 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [shard1Small7_e0, shard1Small7_e1, shard1Small7_e2, shard1Small7_e3, shard1Small7_e4, shard1Small7_e5, shard1Small7_e6, shard1Small7_e7, shard1Small7_e8, shard1Small7_e9, shard1Small7_e10, shard1Small7_e11, shard1Small7_e12, shard1Small7_e13, shard1Small7_e14]

theorem shard1_s7_ok : checkShard shard1Small7 = true := by
  rw [shard1Small7]
  exact checkShard_cons shard1_s7_e0_ok (checkShard_cons shard1_s7_e1_ok (checkShard_cons shard1_s7_e2_ok (checkShard_cons shard1_s7_e3_ok (checkShard_cons shard1_s7_e4_ok (checkShard_cons shard1_s7_e5_ok (checkShard_cons shard1_s7_e6_ok (checkShard_cons shard1_s7_e7_ok (checkShard_cons shard1_s7_e8_ok (checkShard_cons shard1_s7_e9_ok (checkShard_cons shard1_s7_e10_ok (checkShard_cons shard1_s7_e11_ok (checkShard_cons shard1_s7_e12_ok (checkShard_cons shard1_s7_e13_ok (checkShard_cons shard1_s7_e14_ok (rfl)))))))))))))))

end Erdos1062Closure
