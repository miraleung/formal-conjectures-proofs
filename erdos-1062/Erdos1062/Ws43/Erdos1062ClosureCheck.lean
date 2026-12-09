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


/-!
# Erdős Problem 1062 — Closure Certificate Checker
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

abbrev QRat := Int × Nat
def qPos (x : QRat) : Bool := decide (0 < x.2)
def qLe (x y : QRat) : Bool := decide (x.1 * (y.2 : Int) ≤ y.1 * (x.2 : Int))
def qLt (x y : QRat) : Bool := decide (x.1 * (y.2 : Int) < y.1 * (x.2 : Int))
def qEq (x y : QRat) : Bool := decide (x.1 * (y.2 : Int) = y.1 * (x.2 : Int))
def qNorm (x : QRat) : QRat :=
  if x.1 == 0 then (0, 1)
  else if x.2 == 1 then x
  else let g := Nat.gcd x.1.natAbs x.2; (x.1 / g, x.2 / g)
def qAdd (x y : QRat) : QRat :=
  if x.1 == 0 then y
  else if y.1 == 0 then x
  else if x.2 == y.2 then (x.1 + y.1, x.2)
  else if x.2 % y.2 == 0 then (x.1 + y.1 * (x.2 / y.2 : Nat), x.2)
  else if y.2 % x.2 == 0 then (x.1 * (y.2 / x.2 : Nat) + y.1, y.2)
  else (x.1 * y.2 + y.1 * x.2, x.2 * y.2)
def qSub (x y : QRat) : QRat :=
  if y.1 == 0 then x
  else if x.2 == y.2 then (x.1 - y.1, x.2)
  else if x.2 % y.2 == 0 then (x.1 - y.1 * (x.2 / y.2 : Nat), x.2)
  else if y.2 % x.2 == 0 then (x.1 * (y.2 / x.2 : Nat) - y.1, y.2)
  else (x.1 * y.2 - y.1 * x.2, x.2 * y.2)
def qMul (x y : QRat) : QRat :=
  if x.1 == 0 || y.1 == 0 then (0, 1)
  else if x.2 == 1 && y.2 == 1 then (x.1 * y.1, 1)
  else (x.1 * y.1, x.2 * y.2)
def qNeg (x : QRat) : QRat := (-x.1, x.2)
def qMax (x y : QRat) : QRat := if qLe x y then y else x
def qMin (x y : QRat) : QRat := if qLe x y then x else y

def xBps : List QRat := [
  (1, 4), (32, 125), (64, 245), (2, 7), (256, 875),
  (512, 1715), (5120, 16807), (5, 16), (8, 25), (16, 49),
  (1024, 3125), (2048, 6125), (4096, 12005), (64, 175), (128, 343),
  (2, 5), (20, 49), (256, 625), (512, 1225), (1024, 2401),
  (16, 35), (2048, 4375), (4096, 8575), (8192, 16807), (1, 2),
  (64, 125), (128, 245), (1280, 2401), (4, 7), (512, 875),
  (1024, 1715), (16, 25), (32, 49), (2048, 3125), (4096, 6125),
  (8192, 12005), (5, 7), (128, 175), (256, 343), (4, 5),
  (512, 625), (1024, 1225), (2048, 2401), (32, 35), (320, 343),
  (4096, 4375), (8192, 8575), (16384, 16807), (1, 1)
]
def yBps : List QRat := [
  (1, 3), (243, 700), (2187, 6250), (243, 686), (2187, 6125),
  (9, 25), (3645, 9604), (6561, 17150), (27, 70), (243, 625),
  (6561, 16807), (135, 343), (81, 196), (729, 1750), (5, 12),
  (729, 1715), (3, 7), (2187, 4900), (9, 20), (2187, 4802),
  (81, 175), (243, 500), (32805, 67228), (243, 490), (2187, 4375),
  (1, 2), (1215, 2401), (729, 1372), (6561, 12250), (15, 28),
  (27, 50), (6561, 12005), (27, 49), (5, 9), (81, 140),
  (729, 1250), (19683, 33614), (729, 1225), (3, 5), (2187, 3500),
  (2187, 3430), (9, 14), (81, 125), (10935, 16807), (6561, 9604),
  (135, 196), (243, 350), (2187, 3125), (243, 343), (5, 7),
  (729, 980), (6561, 8750), (3, 4), (6561, 8575), (27, 35),
  (81, 100), (19683, 24010), (81, 98), (729, 875), (2187, 2500),
  (1215, 1372), (2187, 2450), (9, 10), (2187, 2401), (45, 49),
  (6561, 6860), (27, 28), (243, 250), (243, 245), (1, 1)
]
structure Info4 where
  a4 : Int
  p4 : Bool
  a4p : Int
  q4 : Bool
structure Info3 where
  b3 : Int
  d3 : Bool
  b3p : Int
  q3 : Bool
def xInfos : List (List Info4) := [
  [⟨0, true, 2, true⟩, ⟨-1, true, 0, false⟩, ⟨-1, true, 0, false⟩, ⟨-2, false, -1, false⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, true, -1, false⟩, ⟨-4, true, -3, false⟩,
   ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-3, true, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, true, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩],
  [⟨0, true, 2, true⟩, ⟨-1, true, 0, false⟩, ⟨-1, true, 0, false⟩, ⟨-2, false, -1, false⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, true, -1, false⟩, ⟨-4, true, -3, false⟩,
   ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, true, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩],
  [⟨0, true, 2, true⟩, ⟨-1, true, 0, false⟩, ⟨-1, true, 0, false⟩, ⟨-2, false, -1, false⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, true, -1, false⟩, ⟨-4, true, -3, false⟩,
   ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, true, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩],
  [⟨0, true, 2, true⟩, ⟨-1, false, 0, false⟩, ⟨-1, true, 0, false⟩, ⟨-2, false, -1, false⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, true, -1, false⟩, ⟨-4, true, -3, false⟩,
   ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, true, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩],
  [⟨0, true, 2, true⟩, ⟨-1, false, 0, false⟩, ⟨-1, true, 0, false⟩, ⟨-2, false, -1, false⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, true, -1, false⟩, ⟨-4, true, -3, false⟩,
   ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, true, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-5, false, -4, false⟩],
  [⟨0, true, 2, true⟩, ⟨-1, false, 0, false⟩, ⟨-1, true, 0, false⟩, ⟨-2, false, -1, false⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, true, -1, false⟩, ⟨-4, true, -3, false⟩,
   ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-5, false, -4, false⟩],
  [⟨0, true, 2, true⟩, ⟨-1, false, 0, false⟩, ⟨-1, true, 0, false⟩, ⟨-2, false, -1, false⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, true, -1, false⟩, ⟨-4, true, -3, false⟩,
   ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -6, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-5, false, -4, false⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, true, 0, false⟩, ⟨-2, false, -1, false⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, true, -1, false⟩, ⟨-4, true, -3, false⟩,
   ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -6, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-5, false, -4, false⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, true, 0, false⟩, ⟨-2, false, -1, false⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, false, -1, false⟩, ⟨-4, true, -3, false⟩,
   ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -6, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-5, false, -4, false⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, true, 0, false⟩, ⟨-3, true, -1, true⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, false, -1, false⟩, ⟨-4, true, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -6, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-5, false, -4, false⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, true, 0, false⟩, ⟨-3, true, -1, true⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, false, -1, false⟩, ⟨-4, true, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -6, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, true, 0, false⟩, ⟨-3, true, -1, true⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, false, -1, false⟩, ⟨-4, true, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -6, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, true, 0, false⟩, ⟨-3, true, -1, true⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, false, -1, false⟩, ⟨-4, true, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, true, 0, false⟩, ⟨-3, true, -1, true⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, false, -1, false⟩, ⟨-4, true, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, true, 0, false⟩, ⟨-3, true, -1, true⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -1, true⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-2, false, -1, false⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, true⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, true⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, true⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, true⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, true, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, true⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, true⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, true, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-4, true, -2, true⟩, ⟨-6, true, -4, true⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-5, true, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-4, true, -2, true⟩, ⟨-6, true, -4, true⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-5, true, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-4, true, -2, true⟩, ⟨-6, true, -5, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-5, true, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-3, true, -2, false⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-4, true, -2, true⟩, ⟨-6, true, -5, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-5, true, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-3, true, -2, false⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-4, true, -2, true⟩, ⟨-6, true, -5, false⟩,
    ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-3, true, -2, false⟩, ⟨-2, false, -1, false⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-4, true, -2, true⟩, ⟨-6, true, -5, false⟩,
    ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-3, true, -2, false⟩,
    ⟨-3, true, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, true, -5, false⟩,
    ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, true, -5, false⟩,
    ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, true, -5, false⟩,
    ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, true, -5, false⟩,
    ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, true, -5, false⟩,
    ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, -1, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, true, -5, false⟩,
    ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, -1, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-4, false, -3, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, true, -5, false⟩,
    ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, -1, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-5, true, -3, true⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, true, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -2, false⟩, ⟨-3, true, -2, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, true, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -2, false⟩, ⟨-3, true, -2, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, true, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -2, false⟩, ⟨-3, true, -2, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, true, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-7, true, -6, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -2, false⟩, ⟨-3, true, -2, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-7, true, -6, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -2, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-7, true, -6, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -2, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-7, true, -6, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -2, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -6, false⟩,
    ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -2, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -2, false⟩, ⟨-5, true, -4, false⟩,
   ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, true, -3, false⟩, ⟨-6, false, -5, false⟩,
    ⟨-6, true, -5, false⟩, ⟨-6, true, -4, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩]
]
def yInfos : List (List Info3) := [
  [⟨0, true, 2, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-2, false, -1, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -2, false⟩, ⟨-7, true, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -5, true⟩],
  [⟨0, true, 2, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-2, false, -1, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -2, false⟩, ⟨-7, true, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -5, true⟩],
  [⟨0, true, 2, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-2, false, -1, false⟩, ⟨-5, true, -3, true⟩,
   ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -2, false⟩, ⟨-7, true, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -5, false⟩],
  [⟨0, true, 2, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-2, false, -1, false⟩, ⟨-5, false, -3, false⟩,
   ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -2, false⟩, ⟨-7, true, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -5, false⟩],
  [⟨0, true, 2, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-2, false, -1, false⟩, ⟨-5, false, -3, false⟩,
   ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -2, false⟩, ⟨-7, true, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩,
    ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -5, false⟩],
  [⟨0, true, 2, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-3, true, -1, false⟩, ⟨-5, false, -3, false⟩,
   ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, true, -5, false⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩,
    ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -5, false⟩],
  [⟨0, true, 2, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-3, true, -1, false⟩, ⟨-5, false, -3, false⟩,
   ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩,
    ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -5, false⟩],
  [⟨0, true, 2, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, true, -1, true⟩, ⟨-3, true, -1, false⟩, ⟨-5, false, -3, false⟩,
   ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -6, false⟩,
    ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -5, false⟩],
  [⟨0, true, 2, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -1, false⟩, ⟨-3, true, -1, false⟩, ⟨-5, false, -3, false⟩,
   ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -6, false⟩,
    ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -5, false⟩],
  [⟨0, true, 2, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -1, false⟩, ⟨-3, true, -1, false⟩, ⟨-5, false, -3, false⟩,
   ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-6, true, -4, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -6, false⟩,
    ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, true, 2, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -1, false⟩, ⟨-3, true, -1, false⟩, ⟨-5, false, -3, false⟩,
   ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-6, true, -4, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -6, false⟩,
    ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, true, 2, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -1, false⟩, ⟨-3, true, -1, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-6, true, -4, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -6, false⟩,
    ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, true, 2, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -1, false⟩, ⟨-3, true, -1, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-6, true, -4, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -6, false⟩,
    ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, true, 2, false⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -1, false⟩, ⟨-3, true, -1, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -4, false⟩,
   ⟨-6, true, -4, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -6, false⟩,
    ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, true, 2, true⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -1, false⟩, ⟨-3, true, -1, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -4, false⟩,
   ⟨-6, true, -4, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -6, false⟩,
    ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, true, 2, true⟩, ⟨-1, false, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -1, false⟩, ⟨-3, true, -1, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -4, false⟩,
   ⟨-6, true, -4, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, true, 2, true⟩, ⟨-2, true, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -1, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -4, false⟩,
   ⟨-6, true, -4, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, true, 2, true⟩, ⟨-2, true, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -1, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -4, false⟩,
   ⟨-6, true, -4, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, true, 2, true⟩, ⟨-2, true, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, true, -5, true⟩,
    ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -4, false⟩,
   ⟨-6, true, -4, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, true, 2, true⟩, ⟨-2, true, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -5, false⟩,
    ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -4, false⟩,
   ⟨-6, true, -4, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, true, 2, true⟩, ⟨-2, true, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -5, false⟩,
    ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, true, -4, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, true, 2, true⟩, ⟨-2, true, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -5, false⟩,
    ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, true, -4, true⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, true, 2, true⟩, ⟨-2, true, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, true, -3, true⟩, ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -5, false⟩,
    ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, true, -4, true⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, true, 2, true⟩, ⟨-2, true, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -5, false⟩,
    ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, true, -4, true⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, true, 2, true⟩, ⟨-2, true, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -5, false⟩,
    ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, true, -4, true⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, true, -6, true⟩, ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 2, false⟩, ⟨-2, true, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -5, false⟩,
    ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, true, -4, true⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, true, -6, true⟩, ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 2, false⟩, ⟨-2, true, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, true, -4, true⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, true, -6, true⟩, ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 2, false⟩, ⟨-2, true, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, true, -4, true⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, true, -6, true⟩, ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 2, false⟩, ⟨-2, true, 0, false⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, true, -4, true⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 2, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, true, -1, true⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, true, -4, true⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 2, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -1, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, true, -4, true⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 2, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-3, false, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -1, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, true, -4, true⟩, ⟨-9, true, -7, true⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 2, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-4, true, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -1, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, true, -4, true⟩, ⟨-9, true, -7, true⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-4, true, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -1, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, true, -3, false⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, true, -4, true⟩, ⟨-9, true, -7, true⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-4, true, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -1, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, true, -4, true⟩, ⟨-9, true, -7, true⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-4, true, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -1, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -4, false⟩, ⟨-9, true, -7, true⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-4, true, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -1, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -4, false⟩, ⟨-9, false, -7, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-1, false, 0, false⟩, ⟨-4, true, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -1, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -4, false⟩, ⟨-9, false, -7, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-2, true, 0, false⟩, ⟨-4, true, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -4, false⟩, ⟨-9, false, -7, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, true, -6, false⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-2, true, 0, false⟩, ⟨-4, true, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, true, -5, true⟩, ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -4, false⟩, ⟨-9, false, -7, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, true, 0, true⟩, ⟨-2, true, 0, false⟩, ⟨-4, true, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -5, false⟩, ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -4, false⟩, ⟨-9, false, -7, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, 0, false⟩, ⟨-2, true, 0, false⟩, ⟨-4, true, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-4, false, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -5, false⟩, ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -4, false⟩, ⟨-9, false, -7, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, 0, false⟩, ⟨-2, true, 0, false⟩, ⟨-4, true, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-5, true, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -5, false⟩, ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -7, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, 0, false⟩, ⟨-2, true, 0, false⟩, ⟨-4, true, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-5, true, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -5, false⟩, ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, false⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, 0, false⟩, ⟨-2, true, 0, false⟩, ⟨-4, true, -2, false⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-5, true, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -5, false⟩, ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, 0, false⟩, ⟨-2, true, 0, false⟩, ⟨-4, true, -2, true⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-5, true, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -5, false⟩, ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, 0, false⟩, ⟨-2, true, 0, false⟩, ⟨-4, true, -2, true⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -5, false⟩, ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩, ⟨-7, false, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, 0, false⟩, ⟨-2, true, 0, false⟩, ⟨-4, true, -2, true⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-5, false, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -5, false⟩, ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩, ⟨-8, true, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, 0, false⟩, ⟨-2, true, 0, false⟩, ⟨-4, true, -2, true⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩, ⟨-8, true, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, true, 0, false⟩, ⟨-4, true, -2, true⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, true, -5, false⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩, ⟨-8, true, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, true, 0, false⟩, ⟨-4, true, -2, true⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩, ⟨-8, true, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, true, 0, false⟩, ⟨-4, true, -2, true⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-4, true, -2, true⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩, ⟨-8, false, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-4, true, -2, true⟩,
    ⟨-3, false, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -3, false⟩, ⟨-5, true, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩, ⟨-9, true, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-4, true, -2, true⟩,
    ⟨-4, true, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -3, false⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩, ⟨-9, true, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-4, true, -2, true⟩,
    ⟨-4, true, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩, ⟨-9, true, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-4, true, -2, true⟩,
    ⟨-4, true, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, false, -7, false⟩, ⟨-9, true, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-4, false, -2, false⟩,
    ⟨-4, true, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-6, false, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, false, -7, false⟩, ⟨-9, true, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -6, false⟩, ⟨-8, true, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-4, false, -2, false⟩,
    ⟨-4, true, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-7, true, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, false, -7, false⟩, ⟨-9, true, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, false⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-4, false, -2, false⟩,
    ⟨-4, true, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, false⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-7, true, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, false, -7, false⟩, ⟨-9, true, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-4, false, -2, false⟩,
    ⟨-4, true, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, true, -5, true⟩, ⟨-7, true, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, false, -7, false⟩, ⟨-9, true, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, true, 0, true⟩, ⟨-4, false, -2, false⟩,
    ⟨-4, true, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, false, -5, false⟩, ⟨-7, true, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, false, -7, false⟩, ⟨-9, true, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, false, 0, false⟩, ⟨-4, false, -2, false⟩,
    ⟨-4, true, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-7, false, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, false, -5, false⟩, ⟨-7, true, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, false, -7, false⟩, ⟨-9, true, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, false, 0, false⟩, ⟨-4, false, -2, false⟩,
    ⟨-4, true, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-8, true, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, false, -5, false⟩, ⟨-7, true, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, false, 0, false⟩, ⟨-4, false, -3, false⟩,
    ⟨-4, true, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-8, true, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, false, -5, false⟩, ⟨-7, true, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, false⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, false, 0, false⟩, ⟨-4, false, -3, false⟩,
    ⟨-4, true, -2, false⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-8, true, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, false, -5, false⟩, ⟨-7, true, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, false, 0, false⟩, ⟨-4, false, -3, false⟩,
    ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, true, -3, true⟩, ⟨-8, true, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, false, -5, false⟩, ⟨-7, true, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, false, 0, false⟩, ⟨-4, false, -3, false⟩,
    ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-5, false, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, false, -3, false⟩, ⟨-8, true, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, false, -5, false⟩, ⟨-7, true, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩],
  [⟨0, false, 1, false⟩, ⟨-2, false, -1, false⟩, ⟨-2, false, 0, false⟩, ⟨-4, false, -3, false⟩,
    ⟨-4, true, -2, true⟩, ⟨-3, false, -2, false⟩, ⟨-6, true, -4, true⟩,
   ⟨-6, true, -4, false⟩, ⟨-5, false, -4, false⟩, ⟨-5, false, -3, false⟩, ⟨-8, true, -6, false⟩,
    ⟨-7, false, -6, false⟩, ⟨-7, false, -6, false⟩, ⟨-7, true, -5, false⟩,
   ⟨-6, false, -5, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, false, -8, false⟩, ⟨-9, true, -7, true⟩,
    ⟨-8, false, -7, false⟩, ⟨-8, false, -7, false⟩, ⟨-8, true, -6, true⟩]
]


def nodeIdx (ij : Nat × Nat) : Nat :=
  let s := ij.1 + ij.2
  2 + s * (s + 1) / 2 + ij.1

def allNodes : List (Nat × Nat) :=
  [(0, 0), (0, 1), (1, 0), (0, 2), (1, 1), (2, 0),
   (0, 3), (1, 2), (2, 1), (3, 0), (0, 4), (1, 3), (2, 2), (3, 1), (4, 0),
   (0, 5), (1, 4), (2, 3), (3, 2), (4, 1), (5, 0)]

def vNode (ij : Nat × Nat) : QRat := (1, 5 ^ ij.1 * 7 ^ ij.2)

def pow4Z (a : Int) : QRat :=
  if 0 ≤ a then ((4 : Int) ^ a.toNat, 1) else (1, 4 ^ (-a).toNat)

def pow3Z (b : Int) : QRat :=
  if 0 ≤ b then ((3 : Int) ^ b.toNat, 1) else (1, 3 ^ (-b).toNat)

def listGetD {α : Type} (l : List α) (n : Nat) (d : α) : α :=
  match l, n with
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetD xs k d

abbrev Term := List (Nat × QRat) × QRat

structure Ineq where
  coeffs : List (Nat × QRat)
  rhs : QRat
  strict : Bool

def evalTermBounds (t : Term) (xl xr yl yr : QRat) : QRat × QRat :=
  t.1.foldl (fun (lo, hi) (k, c) =>
    let (vlo, vhi) := if k == 0 then (xl, xr) else if k == 1 then (yl, yr) else ((0, 1), (0, 1))
    if qLe (0, 1) c then (qAdd lo (qMul c vlo), qAdd hi (qMul c vhi))
    else (qAdd lo (qMul c vhi), qAdd hi (qMul c vlo))) (t.2, t.2)

def cmpPossible (a b : Term) (strict : Bool) (xl xr yl yr : QRat) : Bool :=
  let (alo, _) := evalTermBounds a xl xr yl yr
  let (_, bhi) := evalTermBounds b xl xr yl yr
  if strict then qLt alo bhi else qLe alo bhi

def windowExprs (ij : Nat × Nat) (p epsRoot : Bool)
    (info4 : List Info4) (info3 : List Info3)
    (xl xr yl yr : QRat) : List (List Ineq × List Term × Term × Bool) :=
  let k := nodeIdx ij - 2
  let i4 := listGetD info4 k ⟨0, false, 0, false⟩
  let i3 := listGetD info3 k ⟨0, false, 0, false⟩
  let epsNu := if ij.1 == 0 then epsRoot else true
  let d1 : Int := if i4.p4 && i3.d3 then 1 else 0
  let d2 : Int := if epsNu && i4.q4 && i3.q3 then 1 else 0
  let delta : Int := d1 - d2
  let effDelta : Int := if p then delta - 1 else delta
  let scale : QRat := if p then (2, 1) else (1, 1)
  let c4 := qMul scale (pow4Z i4.a4)
  let c3 := qMul scale (pow3Z i3.b3)
  let t4 : Term := ([(0, c4)], (0, 1))
  let t3 : Term := ([(1, c3)], (0, 1))
  let t4Up : Term := ([(0, qMul (4, 1) c4)], (0, 1))
  let t3Up : Term := ([(1, qMul (3, 1) c3)], (0, 1))
  let t4Dn : Term := ([(0, qMul (1, 4) c4)], (0, 1))
  let t3Dn : Term := ([(1, qMul (1, 3) c3)], (0, 1))
  if effDelta == 0 then
    (if cmpPossible t4Up t3Up false xl xr yl yr then
      [([⟨[(0, qMul (4, 1) c4), (1, qNeg (qMul (3, 1) c3))], (0, 1), false⟩], [t4, t3], t4Up, true)]
     else []) ++
    (if cmpPossible t3Up t4Up true xl xr yl yr then
      [([⟨[(1, qMul (3, 1) c3), (0, qNeg (qMul (4, 1) c4))], (0, 1), true⟩], [t4, t3], t3Up, true)]
     else [])
  else if effDelta == 1 then
    (if cmpPossible t4Up t3Up true xl xr yl yr then
      [([⟨[(0, qMul (4, 1) c4), (1, qNeg (qMul (3, 1) c3))], (0, 1), true⟩], [t4Up], t3Up, true)]
     else []) ++
    (if cmpPossible t3Up t4Up true xl xr yl yr then
      [([⟨[(1, qMul (3, 1) c3), (0, qNeg (qMul (4, 1) c4))], (0, 1), true⟩], [t3Up], t4Up, true)]
     else [])
  else if effDelta == -1 then
    (if cmpPossible t4 t3 true xl xr yl yr then
      [([⟨[(0, c4), (1, qNeg c3)], (0, 1), true⟩], [t4], t3, true)]
     else []) ++
    (if cmpPossible t3 t4 true xl xr yl yr then
      [([⟨[(1, c3), (0, qNeg c4)], (0, 1), true⟩], [t3], t4, true)]
     else [])
  else if effDelta == -2 then
    (if cmpPossible t4 t3 false xl xr yl yr then
      [([⟨[(0, c4), (1, qNeg c3)], (0, 1), false⟩], [t4Dn, t3Dn], t4, true)]
     else []) ++
    (if cmpPossible t3 t4 true xl xr yl yr then
      [([⟨[(1, c3), (0, qNeg c4)], (0, 1), true⟩], [t4Dn, t3Dn], t3, true)]
     else [])
  else []

def lowerTermsFor (ij : Nat × Nat) (p p5 p7 : Bool) (loTerms : List Term) : List Term :=
  let v := vNode ij
  let g5 : QRat := if p == p5 then (4, 1) else (6, 1)
  let g7 : QRat := if p == p7 then (4, 1) else (6, 1)
  ([], qMul (3, 4) v) :: loTerms ++
    [([(nodeIdx (ij.1 + 1, ij.2), g5)], (0, 1)), ([(nodeIdx (ij.1, ij.2 + 1), g7)], (0, 1))]

def addGeTerm (ineqs : List Ineq) (varIdx : Nat) (t : Term) : List Ineq :=
  ⟨t.1 ++ [(varIdx, (-1, 1))], qNeg t.2, false⟩ :: ineqs

def addLeTerm (ineqs : List Ineq) (varIdx : Nat) (t : Term) : List Ineq :=
  ⟨t.1.map (fun (k, c) => (k, qNeg c)) ++ [(varIdx, (1, 1))], t.2, false⟩ :: ineqs

def addWindowUpper (ineqs : List Ineq) (varIdx : Nat) (v : QRat)
    (hiTerm : Term) (hiStrict : Bool) : List Ineq :=
  ⟨hiTerm.1.map (fun (k, c) => (k, qNeg c)) ++ [(varIdx, (1, 1))], hiTerm.2, hiStrict⟩ ::
  ⟨[(varIdx, (1, 1))], v, false⟩ :: ineqs

def revAppend {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => revAppend xs (x :: acc)

def failIneqSecond (t : Term) (hiTerm : Term) (hiStrict : Bool) : Ineq :=
  ⟨hiTerm.1 ++ t.1.map (fun (k, c) => (k, qNeg c)), qSub t.2 hiTerm.2, !hiStrict⟩

def failIneqFirst (t : Term) (v : QRat) : Ineq :=
  ⟨t.1.map (fun (k, c) => (k, qNeg c)), qSub t.2 v, true⟩

@[inline] def iNonneg : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

@[inline] def iNeg : Int → Bool
  | Int.ofNat _ => false
  | Int.negSucc _ => true

@[inline] def iZero : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

@[inline] def qAddF (x y : QRat) : QRat :=
  if iZero x.1 then y
  else if iZero y.1 then x
  else if Nat.beq x.2 y.2 then (Int.add x.1 y.1, x.2)
  else if Nat.beq (Nat.mod x.2 y.2) 0 then
    (Int.add x.1 (Int.mul y.1 (Int.ofNat (Nat.div x.2 y.2))), x.2)
  else if Nat.beq (Nat.mod y.2 x.2) 0 then
    (Int.add (Int.mul x.1 (Int.ofNat (Nat.div y.2 x.2))) y.1, y.2)
  else (Int.add (Int.mul x.1 (Int.ofNat y.2)) (Int.mul y.1 (Int.ofNat x.2)), Nat.mul x.2 y.2)

@[inline] def qMulNatF (x : QRat) (w : Nat) : QRat :=
  if iZero x.1 then (0, 1)
  else (Int.mul x.1 (Int.ofNat w), x.2)

def listSetAdd (l : List QRat) (idx : Nat) (dv : QRat) : List QRat :=
  match l, idx with
  | [], _ => []
  | x :: xs, 0 => qAddF x dv :: xs
  | x :: xs, k + 1 => x :: listSetAdd xs k dv

def checkFarkasGo (ineqs : List Ineq) (nLen : Nat) :
    List (Nat × Nat) → List QRat → QRat → Bool → Bool
  | [], cols, rhsSum, hasStrict =>
    cols.all (fun c => iNonneg c.1) &&
    (iNeg rhsSum.1 || (iZero rhsSum.1 && hasStrict))
  | (idx, w) :: rest, cols, rhsSum, hasStrict =>
    if Nat.beq w 0 then false
    else if Nat.ble nLen idx then false
    else
      let ineq := listGetD ineqs (Nat.sub (Nat.sub nLen 1) idx) ⟨[], (0, 1), false⟩
      let cols' := ineq.coeffs.foldl (fun cs (k, c) => listSetAdd cs k (qMulNatF c w)) cols
      let rhs' := qAddF rhsSum (qMulNatF ineq.rhs w)
      checkFarkasGo ineqs nLen rest cols' rhs' (hasStrict || ineq.strict)

def checkFarkas (ineqs : List Ineq) (pairs : List (Nat × Nat)) : Bool :=
  match pairs with
  | [] => false
  | _ => checkFarkasGo ineqs ineqs.length pairs (List.replicate 23 (0, 1)) (0, 1) false

inductive TaggedTree where
  | early (targetIdx : Nat) (pairs : List (Nat × Nat))
  | leaf (pairs : List (Nat × Nat))
  | split (pos : Nat) (children : List TaggedTree)

def unpackBytesOne : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | k + 1, v, acc => unpackBytesOne k (v / 256) ((v % 256) :: acc)

def pushRev : List Nat → List Nat → List Nat
  | [], a => a
  | x :: xs, a => pushRev xs (x :: a)

def unpackBytesChunk : List Nat → Nat → List Nat → List Nat
  | [], _, acc => acc
  | v :: vs, rem, acc =>
    let take := min 45 rem
    unpackBytesChunk vs (rem - take) (pushRev (unpackBytesOne take v []) acc)

def unpackBytesAll : List (List Nat) → Nat → List Nat → List Nat
  | [], _, acc => acc.reverse
  | c :: cs, rem, acc =>
    let used := min (c.length * 45) rem
    unpackBytesAll cs (rem - used) (unpackBytesChunk c used acc)

def decodeVarintsGo : List Nat → Nat → Nat → List Nat → List Nat
  | [], _, _, acc => acc.reverse
  | b :: rest, cur, shift, acc =>
    let cur' := cur + (b % 128) * shift
    if b < 128 then decodeVarintsGo rest 0 1 (cur' :: acc)
    else decodeVarintsGo rest cur' (shift * 128) acc

def decodeVarints (bs : List Nat) : List Nat :=
  decodeVarintsGo bs 0 1 []

def readPairs : Nat → List Nat → Option (List (Nat × Nat) × List Nat)
  | 0, r => some ([], r)
  | k + 1, i :: w :: r =>
    match readPairs k r with
    | some (ps, r2) => some ((i, w) :: ps, r2)
    | none => none
  | _, _ => none

-- Stack frame: (pos, remaining_children, reversed_children_so_far)
def decodeStep (fuel : Nat) (stream : List Nat)
    (stack : List (Nat × Nat × List TaggedTree))
    (top : List TaggedTree) : Option (List TaggedTree) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match stack with
    | (pos, 0, acc) :: restStack =>
      let node := TaggedTree.split pos acc.reverse
      match restStack with
      | [] => decodeStep fuel' stream [] (node :: top)
      | (p2, r2, a2) :: rs2 => decodeStep fuel' stream ((p2, r2, node :: a2) :: rs2) top
    | (pos, k + 1, acc) :: restStack =>
      match stream with
      | 0 :: tidx :: n :: rest =>
        match readPairs n rest with
        | some (ps, r2) => decodeStep fuel' r2 ((pos, k, .early tidx ps :: acc) :: restStack) top
        | none => none
      | 1 :: n :: rest =>
        match readPairs n rest with
        | some (ps, r2) => decodeStep fuel' r2 ((pos, k, .leaf ps :: acc) :: restStack) top
        | none => none
      | 2 :: pos2 :: m :: rest =>
        decodeStep fuel' rest ((pos2, m, []) :: (pos, k, acc) :: restStack) top
      | _ => none
    | [] =>
      match stream with
      | [] => some top.reverse
      | 0 :: tidx :: n :: rest =>
        match readPairs n rest with
        | some (ps, r2) => decodeStep fuel' r2 [] (.early tidx ps :: top)
        | none => none
      | 1 :: n :: rest =>
        match readPairs n rest with
        | some (ps, r2) => decodeStep fuel' r2 [] (.leaf ps :: top)
        | none => none
      | 2 :: pos2 :: m :: rest =>
        decodeStep fuel' rest [(pos2, m, [])] top
      | _ => none

def decodeWordVarints : Nat → Nat → Nat → Nat → List Nat → (Nat × Nat × List Nat)
  | 0, _, cur, shift, acc => (cur, shift, acc)
  | k + 1, v, cur, shift, acc =>
    let b := Nat.land v 255
    let v' := Nat.shiftRight v 8
    let cur' := Nat.add cur (Nat.mul (Nat.land b 127) shift)
    if Nat.ble b 127 then
      decodeWordVarints k v' 0 1 (cur' :: acc)
    else
      decodeWordVarints k v' cur' (Nat.shiftLeft shift 7) acc

def decodeChunkVarints : List Nat → Nat → Nat → Nat → List Nat → (Nat × Nat × List Nat)
  | [], _, cur, shift, acc => (cur, shift, acc)
  | v :: vs, rem, cur, shift, acc =>
    let take := if Nat.ble 45 rem then 45 else rem
    let (cur', shift', acc') := decodeWordVarints take v cur shift acc
    decodeChunkVarints vs (Nat.sub rem take) cur' shift' acc'

def decodeAllVarintsGo : List (List Nat) → Nat → Nat → Nat → List Nat → List Nat
  | [], _, _, _, acc => acc.reverse
  | c :: cs, rem, cur, shift, acc =>
    let clen := Nat.mul c.length 45
    let used := if Nat.ble clen rem then clen else rem
    let (cur', shift', acc') := decodeChunkVarints c used cur shift acc
    decodeAllVarintsGo cs (Nat.sub rem used) cur' shift' acc'

def decodeTrees (nBytes : Nat) (l : List (List Nat)) : Option (List TaggedTree) :=
  match decodeAllVarintsGo l nBytes 0 1 [] with
  | m :: rest =>
    match decodeStep (Nat.add rest.length 2) rest [] [] with
    | some ts => if Nat.beq ts.length m then some ts else none
    | none => none
  | [] => none

mutual
def checkTree : TaggedTree → List Ineq → List ((Nat × Nat) × List Term) → Bool
  | .early _ _, _, _ => false
  | .leaf pairs, ineqs, _ => checkFarkas ineqs pairs
  | .split pos children, ineqs, imax =>
    match imax[pos]? with
    | none => false
    | some (ij, terms) =>
      let rem := imax.take pos ++ imax.drop (pos + 1)
      checkTreeList children terms ineqs (nodeIdx ij) rem

def checkTreeList :
    List TaggedTree → List Term → List Ineq → Nat → List ((Nat × Nat) × List Term) → Bool
  | [], [], _, _, _ => true
  | ch :: chs, t :: ts, ineqs, zIdx, rem =>
    checkTree ch (addLeTerm ineqs zIdx t) rem && checkTreeList chs ts ineqs zIdx rem
  | _, _, _, _, _ => false
end

def leavesOrder : List (Nat × Nat) :=
  [(0, 5), (1, 4), (2, 3), (3, 2), (4, 1), (5, 0)]

def internalOrder : List (Nat × Nat) :=
  [(0, 4), (1, 3), (2, 2), (3, 1), (4, 0),
   (0, 3), (1, 2), (2, 1), (3, 0),
   (0, 2), (1, 1), (2, 0),
   (0, 1), (1, 0)]

def fullOrder : List (Nat × Nat) := leavesOrder ++ internalOrder

def getPiMap (piMap : List ((Nat × Nat) × Bool)) (ij : Nat × Nat) : Bool :=
  match piMap.find? (fun (k, _) => k == ij) with
  | some (_, b) => b
  | none => false

abbrev NRat := Nat × Nat
@[inline] def nLe (x y : NRat) : Bool := Nat.ble (x.1 * y.2) (y.1 * x.2)
@[inline] def nLt (x y : NRat) : Bool := Nat.ble (x.1 * y.2 + 1) (y.1 * x.2)
@[inline] def nMax (x y : NRat) : NRat := if nLe x y then y else x
@[inline] def nMin (x y : NRat) : NRat := if nLe x y then x else y
@[inline] def nMul (x y : NRat) : NRat :=
  if x.1 == 0 || y.1 == 0 then (0, 1)
  else if x.2 == 1 && y.2 == 1 then (x.1 * y.1, 1)
  else (x.1 * y.1, x.2 * y.2)

def toNRat (q : QRat) : NRat := (q.1.toNat, q.2)

def evalTermBoundsN (t : Term) (xl xr yl yr : NRat) : NRat × NRat :=
  match t.1 with
  | [] => (toNRat t.2, toNRat t.2)
  | [(k, c)] =>
    let (vlo, vhi) := if k == 0 then (xl, xr) else if k == 1 then (yl, yr) else ((0, 1), (0, 1))
    let cn := toNRat c
    (nMul cn vlo, nMul cn vhi)
  | _ => ((0, 1), (0, 1))

structure PreWin where
  bIneqs : List Ineq
  loTerms : List Term
  loMin : NRat
  loMax : NRat
  hiTerm : Term
  hiLo : NRat
  hiHi : NRat
  hiStrict : Bool

def precomputeWin (xl xr yl yr : QRat) (w : List Ineq × List Term × Term × Bool) : PreWin :=
  let (bIneqs, loTerms, hiTerm, hiStrict) := w
  let xln := toNRat xl; let xrn := toNRat xr; let yln := toNRat yl; let yrn := toNRat yr
  let lbs := loTerms.map (fun lt => evalTermBoundsN lt xln xrn yln yrn)
  let loMin := lbs.foldl (fun m (l, _) => nMax m l) (0, 1)
  let loMax := lbs.foldl (fun m (_, h) => nMax m h) (0, 1)
  let (hiLo, hiHi) := evalTermBoundsN hiTerm xln xrn yln yrn
  ⟨bIneqs, loTerms, loMin, loMax, hiTerm, hiLo, hiHi, hiStrict⟩

def getNB (nodeBounds : List (Nat × NRat × NRat)) (k : Nat) : NRat × NRat :=
  match nodeBounds.find? (fun (idx, _) => idx == k) with
  | some (_, b) => b
  | none => ((0, 1), (0, 1))

def evalChildBound (nodeBounds : List (Nat × NRat × NRat)) (k : Nat) (g : Nat) : NRat × NRat :=
  let (l, h) := getNB nodeBounds k
  ((g * l.1, l.2), (g * h.1, h.2))

inductive LazyIneq where
  | raw (ineqs : List Ineq)
  | leaf (bIneqs : List Ineq) (zIdx : Nat) (baseV : QRat) (loTerms : List Term) (v : QRat) (hiTerm
    : Term) (hs : Bool)
  | node (bIneqs : List Ineq) (zIdx : Nat) (terms : List Term) (v : QRat) (hiTerm : Term) (hs :
    Bool)

def evalLazyIneqs : List LazyIneq → List Ineq
  | [] => []
  | act :: rest =>
    let base := evalLazyIneqs rest
    match act with
    | .raw l => revAppend l base
    | .leaf bIneqs zIdx baseV loTerms v hiTerm hs =>
      let b1 := addGeTerm (revAppend bIneqs base) zIdx ([], baseV)
      addWindowUpper (loTerms.foldl (fun ineqs lt => addGeTerm ineqs zIdx lt) b1) zIdx v hiTerm hs
    | .node bIneqs zIdx terms v hiTerm hs =>
      addWindowUpper (terms.foldl (fun ineqs t => addGeTerm ineqs zIdx t) (revAppend bIneqs base))
        zIdx v hiTerm hs

def checkDfsGo (xl xr yl yr : QRat) (xln xrn yln yrn : NRat) (info4 : List Info4)
    (winMap : List (List PreWin))
    (idx remLeaves : Nat) (order : List (Nat × Nat)) (curActs : List LazyIneq)
    (piMap : List ((Nat × Nat) × Bool))
    (nodeBounds : List (Nat × NRat × NRat))
    (imax : List ((Nat × Nat) × List Term))
    (ts : List TaggedTree) : Option (List TaggedTree) :=
  let getWins (ij : Nat × Nat) (p : Bool) : List PreWin :=
    listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []
  let hitEarly : Option (Option (List TaggedTree)) :=
    match remLeaves, ts with
    | 0, .early tidx pairs :: rest =>
      if idx == tidx && checkFarkas (evalLazyIneqs curActs) pairs then some (some rest)
      else none
    | _, _ => none
  match hitEarly with
  | some res => res
  | none =>
    match order with
    | ij :: restOrder =>
      let v := vNode ij
      let vn : NRat := (1, 5 ^ ij.1 * 7 ^ ij.2)
      let zIdx := nodeIdx ij
      match remLeaves with
      | rL + 1 =>
        [false, true].foldl (fun st p =>
          (getWins ij p).foldl (fun st2 pw =>
            match st2 with
            | none => none
            | some curTs =>
              let baseVn : NRat := (3, 4 * (5 ^ ij.1 * 7 ^ ij.2))
              let loB := nMax baseVn pw.loMin
              let hiB := nMin vn pw.hiHi
              if (if pw.hiStrict then nLe hiB loB else nLt hiB loB) then some curTs
              else
                let act := LazyIneq.leaf pw.bIneqs zIdx (qMul (3, 4) v) pw.loTerms v pw.hiTerm
                  pw.hiStrict
                checkDfsGo xl xr yl yr xln xrn yln yrn info4 winMap (idx + 1) rL restOrder (act ::
                  curActs) ((ij, p) :: piMap) ((zIdx, (loB, hiB)) :: nodeBounds) imax curTs) st)
                  (some ts)
      | 0 =>
        let i4 := listGetD info4 (zIdx - 2) ⟨0, false, 0, false⟩
        let pPref := i4.p4
        let idx5 := nodeIdx (ij.1 + 1, ij.2)
        let idx7 := nodeIdx (ij.1, ij.2 + 1)
        let p5 := getPiMap piMap (ij.1 + 1, ij.2)
        let p7 := getPiMap piMap (ij.1, ij.2 + 1)
        let winsPref := getWins ij pPref
        let baseVn : NRat := (3, 4 * (5 ^ ij.1 * 7 ^ ij.2))
        let (stAfterPref, prefCanFail) :=
          winsPref.foldl (fun (st, cf) pw =>
            match st with
            | none => (none, cf)
            | some curTs =>
              let g5 : Nat := if pPref == p5 then 4 else 6
              let g7 : Nat := if pPref == p7 then 4 else 6
              let (l5, h5) := evalChildBound nodeBounds idx5 g5
              let (l7, h7) := evalChildBound nodeBounds idx7 g7
              let zLo := nMax (nMax baseVn pw.loMin) (nMax l5 l7)
              let zHi := nMax (nMax baseVn pw.loMax) (nMax h5 h7)
              if nLt vn zLo || (if pw.hiStrict then nLe pw.hiHi zLo else nLt pw.hiHi zLo) then
                (some curTs, true)
              else
                let cf' := cf || nLt vn zHi || (if pw.hiStrict then nLe pw.hiLo zHi else nLt
                  pw.hiLo zHi)
                let terms := lowerTermsFor ij pPref p5 p7 pw.loTerms
                let act := LazyIneq.node pw.bIneqs zIdx terms v pw.hiTerm pw.hiStrict
                (checkDfsGo xl xr yl yr xln xrn yln yrn info4 winMap (idx + 1) 0 restOrder (act ::
                  curActs) ((ij, pPref) :: piMap)
                  ((zIdx, (zLo, nMin zHi (nMin vn pw.hiHi))) :: nodeBounds)
                  (imax ++ [(ij, terms)]) curTs, cf')) (some ts, winsPref.isEmpty)
        if !prefCanFail then stAfterPref
        else
          let winsAlt := getWins ij (!pPref)
          let stAfter1 := winsPref.foldl (fun st pw =>
            let g5 : Nat := if pPref == p5 then 4 else 6
            let g7 : Nat := if pPref == p7 then 4 else 6
            let h5 := (evalChildBound nodeBounds idx5 g5).2
            let h7 := (evalChildBound nodeBounds idx7 g7).2
            let terms := lowerTermsFor ij pPref p5 p7 pw.loTerms
            let getTHi (t : Term) : NRat :=
              match t.1 with
              | [] => baseVn
              | [(k, _)] =>
                if k == 0 || k == 1 then (evalTermBoundsN t xln xrn yln yrn).2
                else if k == idx5 then h5
                else h7
              | _ => (0, 1)
            let failOpts := terms.foldl (fun facc t =>
              let tHi := getTHi t
              let f1 := if nLt vn tHi then facc ++ [[failIneqFirst t v]] else facc
              let f2 := if (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) then
                  f1 ++ [[failIneqSecond t pw.hiTerm pw.hiStrict]]
                else f1
              f2) []
            failOpts.foldl (fun st2 fIneqs =>
              winsAlt.foldl (fun st3 pw2 =>
                match st3 with
                | none => none
                | some curTs =>
                  let g5a : Nat := if (!pPref) == p5 then 4 else 6
                  let g7a : Nat := if (!pPref) == p7 then 4 else 6
                  let (l5a, h5a) := evalChildBound nodeBounds idx5 g5a
                  let (l7a, h7a) := evalChildBound nodeBounds idx7 g7a
                  let z2Lo := nMax (nMax baseVn pw2.loMin) (nMax l5a l7a)
                  let z2Hi := nMax (nMax baseVn pw2.loMax) (nMax h5a h7a)
                  if nLt vn z2Lo || (if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo)
                    then some curTs
                  else
                    let terms2 := lowerTermsFor ij (!pPref) p5 p7 pw2.loTerms
                    let act := LazyIneq.node pw2.bIneqs zIdx terms2 v pw2.hiTerm pw2.hiStrict
                    let cur2 := act :: LazyIneq.raw fIneqs :: LazyIneq.raw pw.bIneqs :: curActs
                    checkDfsGo xl xr yl yr xln xrn yln yrn info4 winMap (idx + 1) 0 restOrder cur2
                      ((ij, !pPref) :: piMap)
                      ((zIdx, (z2Lo, nMin z2Hi (nMin vn pw2.hiHi))) :: nodeBounds)
                      (imax ++ [(ij, terms2)]) curTs) st2) st) stAfterPref
          if !winsPref.isEmpty then stAfter1
          else
            winsAlt.foldl (fun st3 pw2 =>
              match st3 with
              | none => none
              | some curTs =>
                let g5a : Nat := if (!pPref) == p5 then 4 else 6
                let g7a : Nat := if (!pPref) == p7 then 4 else 6
                let (l5a, h5a) := evalChildBound nodeBounds idx5 g5a
                let (l7a, h7a) := evalChildBound nodeBounds idx7 g7a
                let z2Lo := nMax (nMax baseVn pw2.loMin) (nMax l5a l7a)
                let z2Hi := nMax (nMax baseVn pw2.loMax) (nMax h5a h7a)
                if nLt vn z2Lo || (if pw2.hiStrict then nLe pw2.hiHi z2Lo else nLt pw2.hiHi z2Lo)
                  then some curTs
                else
                  let terms2 := lowerTermsFor ij (!pPref) p5 p7 pw2.loTerms
                  let act := LazyIneq.node pw2.bIneqs zIdx terms2 v pw2.hiTerm pw2.hiStrict
                  checkDfsGo xl xr yl yr xln xrn yln yrn info4 winMap (idx + 1) 0 restOrder (act ::
                    curActs) ((ij, !pPref) :: piMap)
                    ((zIdx, (z2Lo, nMin z2Hi (nMin vn pw2.hiHi))) :: nodeBounds)
                    (imax ++ [(ij, terms2)]) curTs) stAfter1
    | [] =>
      let p5 := getPiMap piMap (1, 0)
      let p7 := getPiMap piMap (0, 1)
      let idx5 := nodeIdx (1, 0)
      let idx7 := nodeIdx (0, 1)
      let h5 := (getNB nodeBounds idx5).2
      let h7 := (getNB nodeBounds idx7).2
      let getOpts (pRoot : Bool) : List (List Ineq) :=
        let wins := getWins (0, 0) pRoot
        if wins.isEmpty then [[]]
        else
          wins.foldl (fun acc pw =>
            let tsR := lowerTermsFor (0, 0) pRoot p5 p7 pw.loTerms
            tsR.foldl (fun acc2 t =>
              let tHi : NRat := match t.1 with
                | [] => (3, 4)
                | [(k, _)] =>
                  if k == 0 || k == 1 then (evalTermBoundsN t xln xrn yln yrn).2
                  else if k == idx5 then nMul (if pRoot == p5 then (4, 1) else (6, 1)) h5
                  else nMul (if pRoot == p7 then (4, 1) else (6, 1)) h7
                | _ => (0, 1)
              let a1 := if nLt (1, 1) tHi then acc2 ++ [pw.bIneqs ++ [failIneqFirst t (1, 1)]] else
                acc2
              let a2 := if (if pw.hiStrict then nLe pw.hiLo tHi else nLt pw.hiLo tHi) then
                  a1 ++ [pw.bIneqs ++ [failIneqSecond t pw.hiTerm pw.hiStrict]]
                else a1
              a2) acc) []
      let opts0 := getOpts false
      let opts1 := getOpts true
      if opts0.isEmpty || opts1.isEmpty then some ts
      else
        let curIneqs := evalLazyIneqs curActs
        opts0.foldl (fun st o0 =>
          opts1.foldl (fun st2 o1 =>
            match st2 with
            | some (tr :: rest) =>
              if checkTree tr (revAppend o1 (revAppend o0 curIneqs)) imax then some rest else none
            | _ => none) st) (some ts)

def checkDfs (epsRoot : Bool) (xl xr yl yr : QRat)
    (info4 : List Info4) (info3 : List Info3)
    (trees : List TaggedTree) : Bool :=
  let baseIneqs : List Ineq :=
    [⟨[(0, (-1, 1))], qNeg xl, true⟩,
     ⟨[(0, (1, 1))], xr, false⟩,
     ⟨[(1, (-1, 1))], qNeg yl, true⟩,
     ⟨[(1, (1, 1))], yr, false⟩]
  let winMap : List (List PreWin) :=
    allNodes.flatMap fun ij =>
      [(windowExprs ij false epsRoot info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr),
       (windowExprs ij true epsRoot info4 info3 xl xr yl yr).map (precomputeWin xl xr yl yr)]
  match checkDfsGo xl xr yl yr (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
      info4 winMap 0 6 fullOrder [LazyIneq.raw baseIneqs] [] [] [] trees with
  | some [] => true
  | _ => false



def checkXIntNode (xl xr : NRat) (ij : Nat × Nat) (i4 : Info4) : Bool :=
  let v : NRat := (1, 5 ^ ij.1 * 7 ^ ij.2)
  let p4l := toNRat (pow4Z (i4.a4 + 1))
  let p4r := toNRat (pow4Z i4.a4)
  let p4h := toNRat (pow4Z i4.a4)
  let c1 := nLe (nMul v (p4l.2, p4l.1)) xl && nLe xr (nMul v (p4r.2, p4r.1))
  let halfP4 : NRat := (2 * p4h.1, p4h.2)
  let c2 := if i4.p4 then nLe xr (nMul v (halfP4.2, halfP4.1))
            else nLe (nMul v (halfP4.2, halfP4.1)) xl
  let p4pl := toNRat (pow4Z (i4.a4p + 1))
  let p4pr := toNRat (pow4Z i4.a4p)
  let v5 : NRat := (5 * v.1, v.2)
  let v4 : NRat := (4 * v.1, v.2)
  let c3 := nLe (nMul v5 (p4pl.2, p4pl.1)) xl && nLe xr (nMul v5 (p4pr.2, p4pr.1))
  let c4 := if i4.q4 then nLe (nMul v4 (p4pr.2, p4pr.1)) xl
            else nLe xr (nMul v4 (p4pr.2, p4pr.1))
  c1 && c2 && c3 && c4

def checkYIntNode (yl yr : NRat) (ij : Nat × Nat) (i3 : Info3) : Bool :=
  let v : NRat := (1, 5 ^ ij.1 * 7 ^ ij.2)
  let p3l := toNRat (pow3Z (i3.b3 + 1))
  let p3r := toNRat (pow3Z i3.b3)
  let c1 := nLe (nMul v (p3l.2, p3l.1)) yl && nLe yr (nMul v (p3r.2, p3r.1))
  let halfP3 : NRat := (2 * p3r.1, p3r.2)
  let c2 := if i3.d3 then nLe yr (nMul v (halfP3.2, halfP3.1))
            else nLe (nMul v (halfP3.2, halfP3.1)) yl
  let p3pl := toNRat (pow3Z (i3.b3p + 1))
  let p3pr := toNRat (pow3Z i3.b3p)
  let v5 : NRat := (5 * v.1, v.2)
  let c3 := nLe (nMul v5 (p3pl.2, p3pl.1)) yl && nLe yr (nMul v5 (p3pr.2, p3pr.1))
  let p3m2 := toNRat (pow3Z (i3.b3p - 2))
  let loThr := nMul (5 * v.1, 12 * v.2) (p3m2.2, p3m2.1)
  let hiThr := nMul (5 * v.1, 10 * v.2) (p3m2.2, p3m2.1)
  let c4 := if i3.q3 then nLe loThr yl && nLe yr hiThr
            else nLe yr loThr || nLe hiThr yl
  c1 && c2 && c3 && c4

def checkChainGo (hi : QRat) (prev : QRat) : List QRat → Bool
  | [] => qEq prev hi
  | y :: ys => qLt prev y && checkChainGo hi y ys

def checkChain (l : List QRat) (lo hi : QRat) : Bool :=
  match l with
  | [] => false
  | x :: xs => qEq x lo && checkChainGo hi x xs

def xIntsOk : Bool :=
  checkChain xBps (1, 4) (1, 1) && xBps.length == 49 && xInfos.length == 48 &&
  (List.range 48).all fun ix =>
    let xl := toNRat (listGetD xBps ix (0, 1))
    let xr := toNRat (listGetD xBps (ix + 1) (0, 1))
    let i4s := listGetD xInfos ix []
    i4s.length == 21 &&
    (List.range 21).all fun k =>
      checkXIntNode xl xr (listGetD allNodes k (0, 0))
        (listGetD i4s k ⟨0, false, 0, false⟩)

def yIntsOk : Bool :=
  checkChain yBps (1, 3) (1, 1) && yBps.length == 70 && yInfos.length == 69 &&
  (List.range 69).all fun iy =>
    let yl := toNRat (listGetD yBps iy (0, 1))
    let yr := toNRat (listGetD yBps (iy + 1) (0, 1))
    let i3s := listGetD yInfos iy []
    i3s.length == 21 &&
    (List.range 21).all fun k =>
      checkYIntNode yl yr (listGetD allNodes k (0, 0))
        (listGetD i3s k ⟨0, false, 0, false⟩)

def fastRefuteProp (info4 : List Info4) (winMap : List (List PreWin)) :
    List (Nat × Nat) → List (Nat × Bool × Bool × NRat × NRat) → Bool
  | [], st =>
    let getWins (ij : Nat × Nat) (p : Bool) : List PreWin :=
      listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []
    let i4 := listGetD info4 0 ⟨0, false, 0, false⟩
    let pPref := i4.p4
    let idx5 := nodeIdx (1, 0)
    let idx7 := nodeIdx (0, 1)
    let getSt (idx : Nat) : Bool × Bool × NRat × NRat :=
      match st.find? (fun (k, _) => k == idx) with
      | some (_, b) => b
      | none => (true, true, (0, 1), (1, 1))
    let (f5, t5, _, z5h) := getSt idx5
    let (f7, t7, _, z7h) := getSt idx7
    [pPref, !pPref].any fun pr =>
      let ws := getWins (0, 0) pr
      let g5 : Nat := if pr then (if f5 then 6 else 4) else (if t5 then 6 else 4)
      let g7 : Nat := if pr then (if f7 then 6 else 4) else (if t7 then 6 else 4)
      !ws.isEmpty && ws.all fun pw =>
        let ub := nMax (nMax (3, 4) pw.loMax)
          (nMax (g5 * z5h.1, z5h.2) (g7 * z7h.1, z7h.2))
        nLe ub (1, 1) && (if pw.hiStrict then nLt ub pw.hiLo else nLe ub pw.hiLo)
  | ij :: rest, st =>
    let getWins (ij : Nat × Nat) (p : Bool) : List PreWin :=
      listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []
    let zIdx := nodeIdx ij
    let vn : NRat := (1, 5 ^ ij.1 * 7 ^ ij.2)
    let baseVn : NRat := (3, 4 * (5 ^ ij.1 * 7 ^ ij.2))
    if ij.1 + ij.2 == 5 then
      let evalP (p : Bool) : Bool × NRat × NRat :=
        (getWins ij p).foldl (fun (ok, zlo, zhi) pw =>
          let loMin := nMax baseVn pw.loMin
          let hiB := nMin vn pw.hiHi
          if (if pw.hiStrict then nLe hiB loMin else nLt hiB loMin) then (ok, zlo, zhi)
          else (true, nMin zlo loMin, nMax zhi hiB)) (false, vn, (0, 1))
      let (okF, loF, hiF) := evalP false
      let (okT, loT, hiT) := evalP true
      if !okF && !okT then true
      else
        let zlo := if okF && okT then nMin loF loT else if okF then loF else loT
        let zhi := if okF && okT then nMax hiF hiT else if okF then hiF else hiT
        fastRefuteProp info4 winMap rest ((zIdx, (okF, okT, zlo, zhi)) :: st)
    else
      let i4 := listGetD info4 (zIdx - 2) ⟨0, false, 0, false⟩
      let pPref := i4.p4
      let idx5 := nodeIdx (ij.1 + 1, ij.2)
      let idx7 := nodeIdx (ij.1, ij.2 + 1)
      let getSt (idx : Nat) : Bool × Bool × NRat × NRat :=
        match st.find? (fun (k, _) => k == idx) with
        | some (_, b) => b
        | none => (true, true, (0, 1), (1, 1))
      let (f5, t5, z5l, z5h) := getSt idx5
      let (f7, t7, z7l, z7h) := getSt idx7
      let wsPref := getWins ij pPref
      let g5n : Nat := if pPref then (if t5 then 4 else 6) else (if f5 then 4 else 6)
      let g5x : Nat := if pPref then (if f5 then 6 else 4) else (if t5 then 6 else 4)
      let g7n : Nat := if pPref then (if t7 then 4 else 6) else (if f7 then 4 else 6)
      let g7x : Nat := if pPref then (if f7 then 6 else 4) else (if t7 then 6 else 4)
      let (allOk, pLo, pHi) := wsPref.foldl (fun (aok, zlo, zhi) pw =>
        let lb := nMax (nMax baseVn pw.loMin)
          (nMax (g5n * z5l.1, z5l.2) (g7n * z7l.1, z7l.2))
        let ub := nMax (nMax baseVn pw.loMax)
          (nMax (g5x * z5h.1, z5h.2) (g7x * z7h.1, z7h.2))
        let ok1 := nLe ub vn && (if pw.hiStrict then nLt ub pw.hiLo else nLe ub pw.hiLo)
        (aok && ok1, nMin zlo lb, nMax zhi (nMin vn (nMin pw.hiHi ub))))
        (!wsPref.isEmpty, vn, (0, 1))
      if allOk then
        let ent := if pPref then (false, true, pLo, pHi) else (true, false, pLo, pHi)
        fastRefuteProp info4 winMap rest ((zIdx, ent) :: st)
      else
        let evalP (p : Bool) : Bool × NRat × NRat :=
          let g5n2 : Nat := if p then (if t5 then 4 else 6) else (if f5 then 4 else 6)
          let g5x2 : Nat := if p then (if f5 then 6 else 4) else (if t5 then 6 else 4)
          let g7n2 : Nat := if p then (if t7 then 4 else 6) else (if f7 then 4 else 6)
          let g7x2 : Nat := if p then (if f7 then 6 else 4) else (if t7 then 6 else 4)
          (getWins ij p).foldl (fun (ok, zlo, zhi) pw =>
            let lb := nMax (nMax baseVn pw.loMin)
              (nMax (g5n2 * z5l.1, z5l.2) (g7n2 * z7l.1, z7l.2))
            let ub := nMax (nMax baseVn pw.loMax)
              (nMax (g5x2 * z5h.1, z5h.2) (g7x2 * z7h.1, z7h.2))
            let hiB := nMin vn pw.hiHi
            if (if pw.hiStrict then nLe hiB lb else nLt hiB lb) then (ok, zlo, zhi)
            else (true, nMin zlo lb, nMax zhi (nMin hiB ub))) (false, vn, (0, 1))
        let (okF, loF, hiF) := evalP false
        let (okT, loT, hiT) := evalP true
        if !okF && !okT then true
        else
          let zlo := if okF && okT then nMin loF loT else if okF then loF else loT
          let zhi := if okF && okT then nMax hiF hiT else if okF then hiF else hiT
          fastRefuteProp info4 winMap rest ((zIdx, (okF, okT, zlo, zhi)) :: st)

def fastRefute21c (epsRoot : Bool) (xl xr yl yr : QRat)
    (info4 : List Info4) (info3 : List Info3) : Bool :=
  let winMap : List (List PreWin) :=
    allNodes.flatMap fun ij =>
      [(windowExprs ij false epsRoot info4 info3 xl xr yl yr).map
         (precomputeWin xl xr yl yr),
       (windowExprs ij true epsRoot info4 info3 xl xr yl yr).map
         (precomputeWin xl xr yl yr)]
  fastRefuteProp info4 winMap fullOrder []

def checkShard (cells : List (Nat × Nat × Nat × Nat × List (List Nat))) : Bool :=
  cells.all fun (ef, ix, iy, nb, l) =>
    let xl := listGetD xBps ix (0, 1); let xr := listGetD xBps (ix + 1) (0, 1)
    let yl := listGetD yBps iy (0, 1); let yr := listGetD yBps (iy + 1) (0, 1)
    let info4 := listGetD xInfos ix []; let info3 := listGetD yInfos iy []
    match decodeTrees nb l with
    | none => false
    | some ts =>
      if ef == 0 then checkDfs false xl xr yl yr info4 info3 ts
      else if ef == 1 then checkDfs true xl xr yl yr info4 info3 ts
      else checkDfs false xl xr yl yr info4 info3 ts &&
           checkDfs true xl xr yl yr info4 info3 ts

def certPairs0 : List (Nat × Nat) := List.flatten [
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 30), (0, 31), (0, 32), (0, 33), (0, 34)],
  [(0, 35), (0, 36), (0, 37), (0, 67), (0, 68), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4)],
  [(1, 62), (1, 63), (1, 64), (1, 65), (1, 66), (1, 67), (1, 68), (2, 0), (2, 1), (2, 2)],
  [(2, 3), (2, 4), (2, 62), (2, 63), (2, 64), (2, 65), (2, 66), (2, 67), (2, 68), (3, 0)],
  [(3, 1), (3, 2), (3, 3), (3, 4), (3, 62), (3, 63), (3, 64), (3, 65), (3, 66), (3, 67)],
  [(3, 68), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 30), (4, 31), (4, 32), (4, 33)],
  [(4, 34), (4, 35), (4, 36), (4, 37), (4, 62), (4, 63), (4, 64), (4, 65), (4, 66), (4, 67)],
  [(4, 68), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 30), (5, 31), (5, 32), (5, 33)],
  [(5, 34), (5, 35), (5, 36), (5, 37), (5, 62), (5, 63), (5, 64), (5, 65), (5, 66), (5, 67)],
  [(5, 68), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 30), (6, 31), (6, 32), (6, 33)],
  [(6, 34), (6, 35), (6, 36), (6, 37), (6, 62), (6, 63), (6, 64), (6, 65), (6, 66), (6, 67)],
  [(6, 68), (7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 30), (7, 31), (7, 32), (7, 33)],
  [(7, 34), (7, 35), (7, 36), (7, 37), (7, 62), (7, 63), (7, 64), (7, 65), (7, 66), (7, 67)],
  [(7, 68), (8, 20), (8, 21), (8, 22), (8, 23), (8, 28), (8, 29), (8, 30), (8, 31), (8, 32)],
  [(8, 33), (8, 34), (8, 35), (8, 36), (8, 37), (9, 20), (9, 21), (9, 22), (9, 23), (9, 28)],
  [(9, 29), (9, 30), (9, 31), (9, 32), (9, 33), (9, 34), (9, 35), (9, 36), (9, 37), (10, 20)],
  [(10, 21), (10, 22), (10, 23), (10, 28), (10, 29), (10, 30), (10, 31), (10, 32), (10, 33), (10,
    34)],
  [(10, 35), (10, 36), (10, 37), (11, 20), (11, 21), (11, 22), (11, 23), (11, 24), (11, 25), (11,
    26)],
  [(11, 27), (11, 28), (11, 29), (11, 30), (11, 31), (11, 32), (11, 33), (11, 34), (11, 35), (11,
    36)],
  [(11, 37), (12, 20), (12, 21), (12, 22), (12, 23), (12, 24), (12, 25), (12, 26), (12, 27), (12,
    28)],
  [(12, 29), (12, 30), (12, 31), (12, 32), (12, 33), (12, 34), (12, 35), (12, 36), (12, 37), (13,
    4)],
  [(13, 13), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (13, 20), (13, 21), (13,
    22)],
  [(13, 23), (13, 34), (13, 35), (13, 36), (14, 4), (14, 13), (14, 14), (14, 15), (14, 16), (14,
    17)],
  [(14, 18), (14, 19), (14, 20), (14, 21), (14, 22), (14, 23), (14, 34), (14, 35), (14, 36), (15,
    4)],
  [(15, 5), (15, 6), (15, 7), (16, 4), (16, 5), (16, 6), (16, 7), (17, 4), (17, 5), (17, 6)],
  [(17, 7), (18, 4), (18, 5), (18, 6), (18, 7), (19, 4), (19, 5), (19, 6), (19, 7), (20, 13)],
  [(20, 14), (20, 15), (20, 16), (20, 17), (20, 18), (20, 19), (21, 13), (21, 14), (21, 15), (21,
    16)],
  [(21, 17), (21, 18), (21, 19), (22, 13), (22, 14), (22, 15), (22, 16), (22, 17), (22, 18), (22,
    19)],
  [(23, 13), (23, 14), (23, 15), (23, 16), (23, 17), (23, 18), (23, 19), (31, 38), (31, 39), (31,
    40)],
  [(31, 41), (32, 38), (32, 39), (32, 40), (32, 41), (33, 38), (33, 39), (33, 40), (33, 41), (34,
    38)],
  [(34, 39), (34, 40), (34, 41), (34, 58), (34, 59), (34, 60), (34, 61), (35, 38), (35, 39), (35,
    40)],
  [(35, 41), (35, 58), (35, 59), (35, 60), (35, 61), (36, 38), (36, 39), (36, 40), (36, 41), (36,
    58)],
  [(36, 59), (36, 60), (36, 61), (37, 38), (37, 39), (37, 40), (37, 41), (38, 38), (38, 39), (38,
    40)],
  [(38, 41), (39, 0), (39, 1), (39, 2), (39, 3), (39, 4), (39, 35), (39, 36), (39, 37), (39, 38)],
  [(39, 39), (39, 40), (39, 41), (39, 42), (39, 43), (39, 44), (39, 45), (39, 46), (39, 47), (39,
    48)],
  [(39, 49), (39, 50), (39, 51), (39, 52), (39, 53), (39, 67), (39, 68), (40, 30), (40, 31), (40,
    32)],
  [(40, 33), (40, 34), (40, 35), (40, 36), (40, 37), (40, 38), (40, 39), (40, 40), (40, 41), (40,
    42)],
  [(40, 43), (40, 44), (40, 45), (40, 46), (40, 47), (40, 48), (40, 49), (40, 50), (40, 51), (40,
    52)],
  [(40, 53), (41, 28), (41, 29), (41, 30), (41, 31), (41, 32), (41, 33), (41, 34), (41, 35), (41,
    36)],
  [(41, 37), (41, 38), (41, 39), (41, 40), (41, 41), (41, 42), (41, 43), (41, 44), (41, 45), (41,
    46)],
  [(41, 47), (41, 48), (41, 49), (41, 50), (41, 51), (41, 52), (41, 53), (42, 28), (42, 29), (42,
    30)],
  [(42, 31), (42, 32), (42, 33), (42, 34), (42, 35), (42, 36), (42, 37), (42, 38), (42, 39), (42,
    40)],
  [(42, 41), (42, 42), (42, 43), (42, 44), (42, 45), (42, 46), (42, 47), (42, 48), (42, 49), (42,
    50)],
  [(42, 51), (42, 52), (42, 53), (43, 30), (43, 31), (43, 32), (43, 33), (43, 34), (43, 35), (43,
    36)],
  [(43, 37), (43, 38), (43, 39), (43, 40), (43, 41), (43, 52), (43, 53), (44, 30), (44, 31), (44,
    32)],
  [(44, 33), (44, 34), (44, 35), (44, 36), (44, 37), (44, 38), (44, 39), (44, 40), (44, 41), (44,
    52)],
  [(44, 53), (45, 0), (45, 1), (45, 2), (45, 3), (45, 4), (45, 30), (45, 31), (45, 32), (45, 33)],
  [(45, 34), (45, 35), (45, 36), (45, 37), (45, 38), (45, 39), (45, 40), (45, 41), (45, 52), (45,
    53)],
  [(45, 67), (45, 68), (46, 0), (46, 1), (46, 2), (46, 3), (46, 4), (46, 30), (46, 31), (46, 32)],
  [(46, 33), (46, 34), (46, 35), (46, 36), (46, 37), (46, 38), (46, 39), (46, 40), (46, 41), (46,
    52)],
  [(46, 53), (46, 67), (46, 68), (47, 0), (47, 1), (47, 2), (47, 3), (47, 4), (47, 30), (47, 31)],
  [(47, 32), (47, 33), (47, 34), (47, 35), (47, 36), (47, 37), (47, 38), (47, 39), (47, 40), (47,
    41)],
  [(47, 52), (47, 53), (47, 67), (47, 68)]
]

def diffPairs1 : List (Nat × Nat) := List.flatten [
  [(0, 30), (0, 31), (0, 33), (4, 30), (4, 34), (5, 30), (5, 34), (19, 6), (19, 7), (20, 13)],
  [(20, 14), (20, 15), (20, 16), (20, 17), (20, 18), (21, 13), (21, 14), (21, 15), (21, 16), (21,
    17)],
  [(21, 18), (22, 13), (22, 14), (22, 15), (22, 16), (22, 17), (22, 18), (23, 13), (23, 14), (23,
    15)],
  [(23, 16), (23, 17), (23, 18), (39, 0), (39, 67), (47, 30), (47, 31), (47, 32), (47, 33), (47,
    34)],
  [(47, 35)]
]

def needEps1Pairs : List (Nat × Nat) := List.flatten [
  [(0, 32), (0, 34), (0, 35), (4, 31), (4, 32), (4, 33), (4, 35), (5, 31), (5, 32), (5, 33)],
  [(5, 35), (31, 38), (31, 39), (31, 40), (32, 38), (32, 39), (32, 40), (33, 38), (33, 39), (33,
    40)],
  [(34, 38), (34, 39), (34, 40), (35, 38), (35, 39), (35, 40), (39, 1), (39, 2), (39, 68)]
]

def fastCellsOk : Bool :=
  (List.range 48).all fun ix =>
    let xl := listGetD xBps ix (0, 1)
    let xr := listGetD xBps (ix + 1) (0, 1)
    let info4 := listGetD xInfos ix []
    (List.range 69).all fun iy =>
      if certPairs0.contains (ix, iy) then true
      else
        let yl := listGetD yBps iy (0, 1)
        let yr := listGetD yBps (iy + 1) (0, 1)
        let info3 := listGetD yInfos iy []
        fastRefute21c false xl xr yl yr info4 info3 &&
        fastRefute21c true xl xr yl yr info4 info3

def noEpsDep (ix iy : Nat) : Bool :=
  let info4 := listGetD xInfos ix []
  let info3 := listGetD yInfos iy []
  [0, 1, 3, 6, 10, 15].all fun k =>
    !((listGetD info4 k ⟨0, false, 0, false⟩).q4 &&
      (listGetD info3 k ⟨0, false, 0, false⟩).q3)

def eps1CovOk : Bool :=
  certPairs0.all fun p =>
    diffPairs1.contains p || needEps1Pairs.contains p || noEpsDep p.1 p.2


private theorem range_all_append_chk {p : Nat → Bool} {a b : Nat}
    (ha : (List.range a).all p = true)
    (hb : (List.range b).all (fun k => p (a + k)) = true) :
    (List.range (a + b)).all p = true := by
  rw [List.all_eq_true] at ha hb ⊢
  intro i hi
  rw [List.mem_range] at hi
  by_cases h : i < a
  · exact ha i (List.mem_range.mpr h)
  · have hlt : i - a < b := by omega
    have hres := hb (i - a) (List.mem_range.mpr hlt)
    have heq : a + (i - a) = i := by omega
    rw [heq] at hres
    exact hres

private def xIntItemOk (ix : Nat) : Bool :=
  let xl := toNRat (listGetD xBps ix (0, 1))
  let xr := toNRat (listGetD xBps (ix + 1) (0, 1))
  let i4s := listGetD xInfos ix []
  i4s.length == 21 &&
  (List.range 21).all fun k =>
    checkXIntNode xl xr (listGetD allNodes k (0, 0))
      (listGetD i4s k ⟨0, false, 0, false⟩)

private def yIntItemOk (iy : Nat) : Bool :=
  let yl := toNRat (listGetD yBps iy (0, 1))
  let yr := toNRat (listGetD yBps (iy + 1) (0, 1))
  let i3s := listGetD yInfos iy []
  i3s.length == 21 &&
  (List.range 21).all fun k =>
    checkYIntNode yl yr (listGetD allNodes k (0, 0))
      (listGetD i3s k ⟨0, false, 0, false⟩)

private theorem xInts_hdr_ok :
    (checkChain xBps (1, 4) (1, 1) && xBps.length == 49 && xInfos.length == 48) = true := by
  decide +kernel
private theorem xInts_c0 : (List.range 12).all (fun k => xIntItemOk (0 + k)) = true := by decide +kernel
private theorem xInts_c1 : (List.range 12).all (fun k => xIntItemOk (12 + k)) = true := by decide +kernel
private theorem xInts_c2 : (List.range 12).all (fun k => xIntItemOk (24 + k)) = true := by decide +kernel
private theorem xInts_c3 : (List.range 12).all (fun k => xIntItemOk (36 + k)) = true := by decide +kernel

private theorem yInts_hdr_ok :
    (checkChain yBps (1, 3) (1, 1) && yBps.length == 70 && yInfos.length == 69) = true := by
  decide +kernel
private theorem yInts_c0 : (List.range 12).all (fun k => yIntItemOk (0 + k)) = true := by decide +kernel
private theorem yInts_c1 : (List.range 12).all (fun k => yIntItemOk (12 + k)) = true := by decide +kernel
private theorem yInts_c2 : (List.range 12).all (fun k => yIntItemOk (24 + k)) = true := by decide +kernel
private theorem yInts_c3 : (List.range 12).all (fun k => yIntItemOk (36 + k)) = true := by decide +kernel
private theorem yInts_c4 : (List.range 12).all (fun k => yIntItemOk (48 + k)) = true := by decide +kernel
private theorem yInts_c5 : (List.range 9).all (fun k => yIntItemOk (60 + k)) = true := by decide +kernel

theorem xInts_ok : xIntsOk = true := by
  have hall : (List.range 48).all xIntItemOk = true :=
    range_all_append_chk (range_all_append_chk (range_all_append_chk
      (by simpa using xInts_c0) xInts_c1) xInts_c2) xInts_c3
  have heq : xIntsOk = ((checkChain xBps (1, 4) (1, 1) && xBps.length == 49 && xInfos.length == 48) &&
      (List.range 48).all xIntItemOk) := rfl
  rw [heq, xInts_hdr_ok, hall]; rfl

theorem yInts_ok : yIntsOk = true := by
  have hall : (List.range 69).all yIntItemOk = true :=
    range_all_append_chk (range_all_append_chk (range_all_append_chk (range_all_append_chk
      (range_all_append_chk (by simpa using yInts_c0) yInts_c1) yInts_c2) yInts_c3) yInts_c4) yInts_c5
  have heq : yIntsOk = ((checkChain yBps (1, 3) (1, 1) && yBps.length == 70 && yInfos.length == 69) &&
      (List.range 69).all yIntItemOk) := rfl
  rw [heq, yInts_hdr_ok, hall]; rfl

theorem eps1Cov_ok : eps1CovOk = true := by decide +kernel


theorem checkShard_cons {a : Nat × Nat × Nat × Nat × List (List Nat)}
    {l : List (Nat × Nat × Nat × Nat × List (List Nat))}
    (ha : checkShard [a] = true) (hl : checkShard l = true) :
    checkShard (a :: l) = true := by
  simp only [checkShard, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ha hl ⊢
  exact ⟨ha, hl⟩

end Erdos1062Closure