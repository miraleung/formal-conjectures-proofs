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
public import Erdos1062.Ws43.Erdos1062Closure4_s0
public import Erdos1062.Ws43.Erdos1062Closure4_s1
public import Erdos1062.Ws43.Erdos1062Closure4_s2
public import Erdos1062.Ws43.Erdos1062Closure4_s3
public import Erdos1062.Ws43.Erdos1062Closure4_s4
public import Erdos1062.Ws43.Erdos1062Closure4_s5
public import Erdos1062.Ws43.Erdos1062Closure4_s6
public import Erdos1062.Ws43.Erdos1062Closure4_s7
public import Erdos1062.Ws43.Erdos1062Closure4_s8

/-!
# Erdős Problem 1062 — Closure Shard 4
-/


@[expose] public section

namespace Erdos1062Closure

def shard4Cells : List (Nat × Nat × Nat × Nat × List (List Nat)) :=
  shard4Small0 ++
  shard4Small1 ++
  shard4Small2 ++
  shard4Small3 ++
  shard4Small4 ++
  shard4Small5 ++
  shard4Small6 ++
  shard4Small7 ++
  shard4Small8

theorem shard4_ok : checkShard shard4Cells = true := by
  simp only [shard4Cells, checkShard, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨shard4_s0_ok, shard4_s1_ok⟩, shard4_s2_ok⟩, shard4_s3_ok⟩, shard4_s4_ok⟩,
    shard4_s5_ok⟩, shard4_s6_ok⟩, shard4_s7_ok⟩, shard4_s8_ok⟩

end Erdos1062Closure
