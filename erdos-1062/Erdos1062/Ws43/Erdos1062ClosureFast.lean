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
public import Erdos1062.Ws43.Erdos1062ClosureFastDef
public import Erdos1062.Ws43.Erdos1062ClosureFast0
public import Erdos1062.Ws43.Erdos1062ClosureFast1
public import Erdos1062.Ws43.Erdos1062ClosureFast2
public import Erdos1062.Ws43.Erdos1062ClosureFast3
public import Erdos1062.Ws43.Erdos1062ClosureFast4
public import Erdos1062.Ws43.Erdos1062ClosureFast5
public import Erdos1062.Ws43.Erdos1062ClosureFast6
public import Erdos1062.Ws43.Erdos1062ClosureFast7
public import Erdos1062.Ws43.Erdos1062ClosureFast8
public import Erdos1062.Ws43.Erdos1062ClosureFast9
public import Erdos1062.Ws43.Erdos1062ClosureFast10
public import Erdos1062.Ws43.Erdos1062ClosureFast11
public import Erdos1062.Ws43.Erdos1062ClosureFast12
public import Erdos1062.Ws43.Erdos1062ClosureFast13
public import Erdos1062.Ws43.Erdos1062ClosureFast14
public import Erdos1062.Ws43.Erdos1062ClosureFast15
public import Erdos1062.Ws43.Erdos1062ClosureFast16
public import Erdos1062.Ws43.Erdos1062ClosureFast17
public import Erdos1062.Ws43.Erdos1062ClosureFast18
public import Erdos1062.Ws43.Erdos1062ClosureFast19
public import Erdos1062.Ws43.Erdos1062ClosureFast20
public import Erdos1062.Ws43.Erdos1062ClosureFast21
public import Erdos1062.Ws43.Erdos1062ClosureFast22
public import Erdos1062.Ws43.Erdos1062ClosureFast23

/-!
# Erdős Problem 1062 — Fast Closure Refutation Aggregator
-/


@[expose] public section

namespace Erdos1062Closure

theorem fastCells_ok : fastCellsOptOk = true := by
  simp only [fastCellsOptOk, List.range, List.range.loop, List.all_cons, List.all_nil,
    fastRow_0_ok, fastRow_1_ok, fastRow_2_ok, fastRow_3_ok, fastRow_4_ok, fastRow_5_ok,
    fastRow_6_ok, fastRow_7_ok, fastRow_8_ok, fastRow_9_ok, fastRow_10_ok, fastRow_11_ok,
    fastRow_12_ok, fastRow_13_ok, fastRow_14_ok, fastRow_15_ok, fastRow_16_ok, fastRow_17_ok,
    fastRow_18_ok, fastRow_19_ok, fastRow_20_ok, fastRow_21_ok, fastRow_22_ok, fastRow_23_ok,
    fastRow_24_ok, fastRow_25_ok, fastRow_26_ok, fastRow_27_ok, fastRow_28_ok, fastRow_29_ok,
    fastRow_30_ok, fastRow_31_ok, fastRow_32_ok, fastRow_33_ok, fastRow_34_ok, fastRow_35_ok,
    fastRow_36_ok, fastRow_37_ok, fastRow_38_ok, fastRow_39_ok, fastRow_40_ok, fastRow_41_ok,
    fastRow_42_ok, fastRow_43_ok, fastRow_44_ok, fastRow_45_ok, fastRow_46_ok, fastRow_47_ok,
    Bool.and_self]

end Erdos1062Closure
