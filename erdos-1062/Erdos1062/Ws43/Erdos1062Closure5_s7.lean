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
import Erdos1062.Ws43.Erdos1062Closure6_s7

/-!
# Erdős Problem 1062 — Closure Shard 5 Small 7
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

def shard5Small7_e0 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 5, 66, 177, [
  [
    0x48034048031010003080004803504803201000308000480350480320100030800048036048033010003080010,
    0x480330480300100030800048034048031010003080004803404803101000308000480350480320100030800,
    0x80004803304803001000308000480340480310100030800048034048031010003080004803504803201000308,
    0x4803204802f010003080004803304803001000308000480330480300100030800048034048031010003]])

private theorem shard5_s7_e0_ok : checkShard [shard5Small7_e0] = true := by decide +kernel

def shard5Small7_e1 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 7, 30, 171, [
  [
    0x10021b010312001b01821b018001a268020204120001d87d10021b010312001b01811b7f01a26702020412000e,
    0x312001b01881b018601a26e020204120001d8018310021b010312001b01871b018501a26d020204120001d87e,
    0x881b018601a26e020204120001d8018310021b010312001b01871b018501a26d020204120001d8018410021b01,
    0x1d87c10021b010312001b01801b7e01a266020204120001d8018410021b010312001b01]])

private theorem shard5_s7_e1_ok : checkShard [shard5Small7_e1] = true := by decide +kernel

def shard5Small7_e2 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 38, 40, 169, [
  [
    0x800118b33118b3166c2130202040800118b37118b3566c2130202040800118b34118b3266c21302020408000c,
    0x202040800118b36118b3466c2130202040800118b33118b3166c2130202040800118b36118b3466c213020204,
    0x66c2120202040800118b33118b3166c2120202040800118b35118b3366c2130202040800118b32118b3066c213,
    0x118b31118b2f66c2120202040800118b32118b3066c2120202040800118b32118b30]])

private theorem shard5_s7_e2_ok : checkShard [shard5Small7_e2] = true := by decide +kernel

def shard5Small7_e3 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (1, 23, 16, 145, [
  [
    0x2d012a060d030700012c0129060d030700012d012a060d030700012d012a060d030700012e012b060d03070010,
    0x2c0129060c030700012d012a060c030700012b0128060d030700012c0129060d030700012c0129060d03070001,
    0x2b0128060c030700012b0128060c030700012c0129060c030700012b0128060c030700012c0129060c03070001,
    0x12a0127060c03070001]])

private theorem shard5_s7_e3_ok : checkShard [shard5Small7_e3] = true := by decide +kernel

def shard5Small7_e4 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 8, 34, 117, [
  [
    0x5f0402041100510181517f03e6660402041100510181517f03e6660402041100517b517903e660040204110009,
    0x510180517e03e6650402041100510180517e03e6650402041100517d517b03e6620402041100517a517803e6,
    0x51018351018103e668040204110051018351018103e66804020411]])

private theorem shard5_s7_e4_ok : checkShard [shard5Small7_e4] = true := by decide +kernel

def shard5Small7_e5 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 20, 13, 113, [
  [
    0xa0005d94405d94222961e0202040a0005d94405d94222961f0202040a0005d94505d94322961f0202040a0008,
    0x202040a0005d94305d94122961e0202040a0005d94405d94222961e0202040a0005d94305d94122961e020204,
    0x5d94205d94022961d0202040a0005d94305d94122961d]])

private theorem shard5_s7_e5_ok : checkShard [shard5Small7_e5] = true := by decide +kernel

def shard5Small7_e6 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 44, 40, 113, [
  [
    0x800118b34118b3266c2130202040800118b34118b3266c2130202040800118b35118b3366c213020204080008,
    0x202040800118b33118b3166c2120202040800118b34118b3266c2120202040800118b33118b3166c213020204,
    0x118b32118b3066c2120202040800118b33118b3166c212]])

private theorem shard5_s7_e6_ok : checkShard [shard5Small7_e6] = true := by decide +kernel

def shard5Small7_e7 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 43, 41, 105, [
  [
    0x2020413000901870901853676020204130009018b090189367a020204130009018b090189367a020204130008,
    0x8d09018b367c020204130009018a0901883679020204130009018d09018b367c020204130009018a0901883679,
    0x90186090184367502020413000901]])

private theorem shard5_s7_e7_ok : checkShard [shard5Small7_e7] = true := by decide +kernel

def shard5Small7_e8 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 5, 30, 97, [
  [
    0x412001b01871b018501a26d02020412001b01821b018001a26802020412001b01811b7f01a267020204120007,
    0x6602020412001b01881b018601a26e02020412001b01871b018501a26d02020412001b01881b018601a26e0202,
    0x1b01801b7e01a2]])

private theorem shard5_s7_e8_ok : checkShard [shard5Small7_e8] = true := by decide +kernel

def shard5Small7_e9 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (1, 19, 7, 73, [
  [
    0x2c012a0607030700012b01290607030700012c012a0607030700012c012a0607030700012d012b060703070008,
    0x12a01280607030700012b01290607030700012b0129060703070001]])

private theorem shard5_s7_e9_ok : checkShard [shard5Small7_e9] = true := by decide +kernel

def shard5Small7_e10 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 8, 29, 71, [
  [
    0x30f0003b06b10031b00030f0003b06a10031b00030f0003b06510031b00030f0003b06410031b00030f0007,
    0x3b06310031b00030f0003b06b10031b00030f0003b06a10031b]])

private theorem shard5_s7_e10_ok : checkShard [shard5Small7_e10] = true := by decide +kernel

def shard5Small7_e11 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 11, 27, 57, [
  [
    0x60006b490800420800333a10003060006b490800420800333a10003060006b490800420800333a10003060004,
    0x6b490800420800333a10003]])

private theorem shard5_s7_e11_ok : checkShard [shard5Small7_e11] = true := by decide +kernel

def shard5Small7_e12 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 14, 34, 55, [
  [
    0x690167063c030e0001680166063c030e0001680166063c030e0001690167063d030e0001690167063d030e0006,
    0x1690167063c030e0001]])

private theorem shard5_s7_e12_ok : checkShard [shard5Small7_e12] = true := by decide +kernel

def shard5Small7_e13 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (0, 45, 1, 43, [
  [
    0x1f36301f3610bb2400402040e0001f36701f3650bb2440402040e0001f36701f3650bb2440402040e0003]])

private theorem shard5_s7_e13_ok : checkShard [shard5Small7_e13] = true := by decide +kernel

def shard5Small7_e14 : Nat × Nat × Nat × Nat × List (List Nat) :=
  (2, 0, 32, 1, [
  [
    0x0]])

private theorem shard5_s7_e14_ok : checkShard [shard5Small7_e14] = true := by decide +kernel

def shard5Small7 : List (Nat × Nat × Nat × Nat × List (List Nat)) := [shard5Small7_e0, shard5Small7_e1, shard5Small7_e2, shard5Small7_e3, shard5Small7_e4, shard5Small7_e5, shard5Small7_e6, shard5Small7_e7, shard5Small7_e8, shard5Small7_e9, shard5Small7_e10, shard5Small7_e11, shard5Small7_e12, shard5Small7_e13, shard5Small7_e14]

theorem shard5_s7_ok : checkShard shard5Small7 = true := by
  rw [shard5Small7]
  exact checkShard_cons shard5_s7_e0_ok (checkShard_cons shard5_s7_e1_ok (checkShard_cons shard5_s7_e2_ok (checkShard_cons shard5_s7_e3_ok (checkShard_cons shard5_s7_e4_ok (checkShard_cons shard5_s7_e5_ok (checkShard_cons shard5_s7_e6_ok (checkShard_cons shard5_s7_e7_ok (checkShard_cons shard5_s7_e8_ok (checkShard_cons shard5_s7_e9_ok (checkShard_cons shard5_s7_e10_ok (checkShard_cons shard5_s7_e11_ok (checkShard_cons shard5_s7_e12_ok (checkShard_cons shard5_s7_e13_ok (checkShard_cons shard5_s7_e14_ok (rfl)))))))))))))))

end Erdos1062Closure
