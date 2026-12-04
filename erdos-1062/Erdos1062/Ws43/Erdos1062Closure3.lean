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
public import Erdos1062.Ws43.Erdos1062Closure3_s0
public import Erdos1062.Ws43.Erdos1062Closure3_s1
public import Erdos1062.Ws43.Erdos1062Closure3_s2
public import Erdos1062.Ws43.Erdos1062Closure3_s3
public import Erdos1062.Ws43.Erdos1062Closure3_s4
public import Erdos1062.Ws43.Erdos1062Closure3_s5
public import Erdos1062.Ws43.Erdos1062Closure3_s6
public import Erdos1062.Ws43.Erdos1062Closure3_s7
public import Erdos1062.Ws43.Erdos1062Closure3_s8

/-!
# Erdős Problem 1062 — Closure Shard 3
-/


@[expose] public section

namespace Erdos1062Closure

def shard3Cells : List (Nat × Nat × Nat × Nat × List (List Nat)) :=
  shard3Small0 ++
  shard3Small1 ++
  shard3Small2 ++
  shard3Small3 ++
  shard3Small4 ++
  shard3Small5 ++
  shard3Small6 ++
  shard3Small7 ++
  shard3Small8

theorem shard3_ok : checkShard shard3Cells = true := by
  simp only [shard3Cells, checkShard, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨shard3_s0_ok, shard3_s1_ok⟩, shard3_s2_ok⟩, shard3_s3_ok⟩, shard3_s4_ok⟩,
    shard3_s5_ok⟩, shard3_s6_ok⟩, shard3_s7_ok⟩, shard3_s8_ok⟩

end Erdos1062Closure
