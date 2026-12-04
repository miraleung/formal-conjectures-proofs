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
public import Erdos1062.Ws43.Erdos1062Closure1_s0
public import Erdos1062.Ws43.Erdos1062Closure1_s1
public import Erdos1062.Ws43.Erdos1062Closure1_s2
public import Erdos1062.Ws43.Erdos1062Closure1_s3
public import Erdos1062.Ws43.Erdos1062Closure1_s4
public import Erdos1062.Ws43.Erdos1062Closure1_s5
public import Erdos1062.Ws43.Erdos1062Closure1_s6
public import Erdos1062.Ws43.Erdos1062Closure1_s7
public import Erdos1062.Ws43.Erdos1062Closure1_s8
public import Erdos1062.Ws43.Erdos1062Closure1_s9

/-!
# Erdős Problem 1062 — Closure Shard 1
-/


@[expose] public section

namespace Erdos1062Closure

def shard1Cells : List (Nat × Nat × Nat × Nat × List (List Nat)) :=
  shard1Small0 ++
  shard1Small1 ++
  shard1Small2 ++
  shard1Small3 ++
  shard1Small4 ++
  shard1Small5 ++
  shard1Small6 ++
  shard1Small7 ++
  shard1Small8 ++
  shard1Small9

theorem shard1_ok : checkShard shard1Cells = true := by
  simp only [shard1Cells, checkShard, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨shard1_s0_ok, shard1_s1_ok⟩, shard1_s2_ok⟩, shard1_s3_ok⟩, shard1_s4_ok⟩,
    shard1_s5_ok⟩, shard1_s6_ok⟩, shard1_s7_ok⟩, shard1_s8_ok⟩, shard1_s9_ok⟩

end Erdos1062Closure
