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
public import Erdos1062.Ws43.Erdos1062Closure7_s0
public import Erdos1062.Ws43.Erdos1062Closure7_s1
public import Erdos1062.Ws43.Erdos1062Closure7_s2
public import Erdos1062.Ws43.Erdos1062Closure7_s3
public import Erdos1062.Ws43.Erdos1062Closure7_s4
public import Erdos1062.Ws43.Erdos1062Closure7_s5
public import Erdos1062.Ws43.Erdos1062Closure7_s6
public import Erdos1062.Ws43.Erdos1062Closure7_s7
public import Erdos1062.Ws43.Erdos1062Closure7_s8
public import Erdos1062.Ws43.Erdos1062Closure7_s9

/-!
# Erdős Problem 1062 — Closure Shard 7
-/


@[expose] public section

namespace Erdos1062Closure

def shard7Cells : List (Nat × Nat × Nat × Nat × List (List Nat)) :=
  shard7Small0 ++
  shard7Small1 ++
  shard7Small2 ++
  shard7Small3 ++
  shard7Small4 ++
  shard7Small5 ++
  shard7Small6 ++
  shard7Small7 ++
  shard7Small8 ++
  shard7Small9

theorem shard7_ok : checkShard shard7Cells = true := by
  simp only [shard7Cells, checkShard, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨shard7_s0_ok, shard7_s1_ok⟩, shard7_s2_ok⟩, shard7_s3_ok⟩, shard7_s4_ok⟩,
    shard7_s5_ok⟩, shard7_s6_ok⟩, shard7_s7_ok⟩, shard7_s8_ok⟩, shard7_s9_ok⟩

end Erdos1062Closure
