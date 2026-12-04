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
public import Erdos1062.Ws43.Erdos1062Closure6_s0
public import Erdos1062.Ws43.Erdos1062Closure6_s1
public import Erdos1062.Ws43.Erdos1062Closure6_s2
public import Erdos1062.Ws43.Erdos1062Closure6_s3
public import Erdos1062.Ws43.Erdos1062Closure6_s4
public import Erdos1062.Ws43.Erdos1062Closure6_s5
public import Erdos1062.Ws43.Erdos1062Closure6_s6
public import Erdos1062.Ws43.Erdos1062Closure6_s7
public import Erdos1062.Ws43.Erdos1062Closure6_s8

/-!
# Erdős Problem 1062 — Closure Shard 6
-/


@[expose] public section

namespace Erdos1062Closure

def shard6Cells : List (Nat × Nat × Nat × Nat × List (List Nat)) :=
  shard6Small0 ++
  shard6Small1 ++
  shard6Small2 ++
  shard6Small3 ++
  shard6Small4 ++
  shard6Small5 ++
  shard6Small6 ++
  shard6Small7 ++
  shard6Small8

theorem shard6_ok : checkShard shard6Cells = true := by
  simp only [shard6Cells, checkShard, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨shard6_s0_ok, shard6_s1_ok⟩, shard6_s2_ok⟩, shard6_s3_ok⟩, shard6_s4_ok⟩,
    shard6_s5_ok⟩, shard6_s6_ok⟩, shard6_s7_ok⟩, shard6_s8_ok⟩

end Erdos1062Closure
