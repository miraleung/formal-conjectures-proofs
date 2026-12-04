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

public import Mathlib
public import Erdos1062.Ws43.Erdos1062ClosureCheck

/-!
# Erdős Problem 1062 — Fast Closure Refutation Row Definition
-/


@[expose] public section

namespace Erdos1062Closure

def fastRowOk (ix : Nat) : Bool :=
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
      (noEpsDep ix iy || fastRefute21c true xl xr yl yr info4 info3)

def fastCellsOptOk : Bool :=
  (List.range 48).all fastRowOk

end Erdos1062Closure
