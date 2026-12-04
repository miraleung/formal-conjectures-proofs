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
public import Erdos1062.Ws43.Erdos1062Closure0_s0
public import Erdos1062.Ws43.Erdos1062Closure0_s1
public import Erdos1062.Ws43.Erdos1062Closure0_s2
public import Erdos1062.Ws43.Erdos1062Closure0_s3
public import Erdos1062.Ws43.Erdos1062Closure0_s4
public import Erdos1062.Ws43.Erdos1062Closure0_s5
public import Erdos1062.Ws43.Erdos1062Closure0_s6
public import Erdos1062.Ws43.Erdos1062Closure0_s7
public import Erdos1062.Ws43.Erdos1062Closure0_s8

/-!
# Erdős Problem 1062 — Closure Shard 0
-/


@[expose] public section

namespace Erdos1062Closure

def shard0Cells : List (Nat × Nat × Nat × Nat × List (List Nat)) :=
  shard0Small0 ++
  shard0Small1 ++
  shard0Small2 ++
  shard0Small3 ++
  shard0Small4 ++
  shard0Small5 ++
  shard0Small6 ++
  shard0Small7 ++
  shard0Small8

theorem shard0_ok : checkShard shard0Cells = true := by
  simp only [shard0Cells, checkShard, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨shard0_s0_ok, shard0_s1_ok⟩, shard0_s2_ok⟩, shard0_s3_ok⟩, shard0_s4_ok⟩,
    shard0_s5_ok⟩, shard0_s6_ok⟩, shard0_s7_ok⟩, shard0_s8_ok⟩

end Erdos1062Closure
