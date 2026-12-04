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
public import Erdos1062.Ws43.Erdos1062Closure2_s0
public import Erdos1062.Ws43.Erdos1062Closure2_s1
public import Erdos1062.Ws43.Erdos1062Closure2_s2
public import Erdos1062.Ws43.Erdos1062Closure2_s3
public import Erdos1062.Ws43.Erdos1062Closure2_s4
public import Erdos1062.Ws43.Erdos1062Closure2_s5
public import Erdos1062.Ws43.Erdos1062Closure2_s6
public import Erdos1062.Ws43.Erdos1062Closure2_s7
public import Erdos1062.Ws43.Erdos1062Closure2_s8
public import Erdos1062.Ws43.Erdos1062Closure2_s9

/-!
# Erdős Problem 1062 — Closure Shard 2
-/


@[expose] public section

namespace Erdos1062Closure

def shard2Cells : List (Nat × Nat × Nat × Nat × List (List Nat)) :=
  shard2Small0 ++
  shard2Small1 ++
  shard2Small2 ++
  shard2Small3 ++
  shard2Small4 ++
  shard2Small5 ++
  shard2Small6 ++
  shard2Small7 ++
  shard2Small8 ++
  shard2Small9

theorem shard2_ok : checkShard shard2Cells = true := by
  simp only [shard2Cells, checkShard, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨shard2_s0_ok, shard2_s1_ok⟩, shard2_s2_ok⟩, shard2_s3_ok⟩, shard2_s4_ok⟩,
    shard2_s5_ok⟩, shard2_s6_ok⟩, shard2_s7_ok⟩, shard2_s8_ok⟩, shard2_s9_ok⟩

end Erdos1062Closure
