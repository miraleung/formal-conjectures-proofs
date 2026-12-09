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

public import Erdos1062.Ws43.Erdos1062ClosureFastDef

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 11
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_22_c0 : fastRowChunkOk 22 0 10 = true := by decide +kernel
private theorem fastRow_22_c1 : fastRowChunkOk 22 10 10 = true := by decide +kernel
private theorem fastRow_22_c2 : fastRowChunkOk 22 20 10 = true := by decide +kernel
private theorem fastRow_22_c3 : fastRowChunkOk 22 30 10 = true := by decide +kernel
private theorem fastRow_22_c4 : fastRowChunkOk 22 40 10 = true := by decide +kernel
private theorem fastRow_22_c5 : fastRowChunkOk 22 50 10 = true := by decide +kernel
private theorem fastRow_22_c6 : fastRowChunkOk 22 60 9 = true := by decide +kernel

theorem fastRow_22_ok : fastRowOk 22 = true :=
  fastRowOk_of_chunks 22 fastRow_22_c0 fastRow_22_c1 fastRow_22_c2 fastRow_22_c3 fastRow_22_c4 fastRow_22_c5 fastRow_22_c6

private theorem fastRow_23_c0 : fastRowChunkOk 23 0 10 = true := by decide +kernel
private theorem fastRow_23_c1 : fastRowChunkOk 23 10 10 = true := by decide +kernel
private theorem fastRow_23_c2 : fastRowChunkOk 23 20 10 = true := by decide +kernel
private theorem fastRow_23_c3 : fastRowChunkOk 23 30 10 = true := by decide +kernel
private theorem fastRow_23_c4 : fastRowChunkOk 23 40 10 = true := by decide +kernel
private theorem fastRow_23_c5 : fastRowChunkOk 23 50 10 = true := by decide +kernel
private theorem fastRow_23_c6 : fastRowChunkOk 23 60 9 = true := by decide +kernel

theorem fastRow_23_ok : fastRowOk 23 = true :=
  fastRowOk_of_chunks 23 fastRow_23_c0 fastRow_23_c1 fastRow_23_c2 fastRow_23_c3 fastRow_23_c4 fastRow_23_c5 fastRow_23_c6

end Erdos1062Closure
