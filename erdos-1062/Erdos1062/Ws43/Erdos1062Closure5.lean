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
public import Erdos1062.Ws43.Erdos1062Closure5_s0
public import Erdos1062.Ws43.Erdos1062Closure5_s1
public import Erdos1062.Ws43.Erdos1062Closure5_s2
public import Erdos1062.Ws43.Erdos1062Closure5_s3
public import Erdos1062.Ws43.Erdos1062Closure5_s4
public import Erdos1062.Ws43.Erdos1062Closure5_s5
public import Erdos1062.Ws43.Erdos1062Closure5_s6
public import Erdos1062.Ws43.Erdos1062Closure5_s7
public import Erdos1062.Ws43.Erdos1062Closure5_s8
public import Erdos1062.Ws43.Erdos1062Closure5_s9
public import Erdos1062.Ws43.Erdos1062Closure5_s10

/-!
# Erdős Problem 1062 — Closure Shard 5
-/


@[expose] public section

namespace Erdos1062Closure

def shard5Cells : List (Nat × Nat × Nat × Nat × List (List Nat)) :=
  shard5Small0 ++
  shard5Small1 ++
  shard5Small2 ++
  shard5Small3 ++
  shard5Small4 ++
  shard5Small5 ++
  shard5Small6 ++
  shard5Small7 ++
  shard5Small8 ++
  shard5Small9 ++
  shard5Small10

theorem shard5_ok : checkShard shard5Cells = true := by
  simp only [shard5Cells, checkShard, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨shard5_s0_ok, shard5_s1_ok⟩, shard5_s2_ok⟩, shard5_s3_ok⟩, shard5_s4_ok⟩,
    shard5_s5_ok⟩, shard5_s6_ok⟩, shard5_s7_ok⟩, shard5_s8_ok⟩, shard5_s9_ok⟩, shard5_s10_ok⟩

end Erdos1062Closure
