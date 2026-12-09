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
# Erdős Problem 1062 — Fast Closure Refutation Shard 1
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_2_c0 : fastRowChunkOk 2 0 10 = true := by decide +kernel
private theorem fastRow_2_c1 : fastRowChunkOk 2 10 10 = true := by decide +kernel
private theorem fastRow_2_c2 : fastRowChunkOk 2 20 10 = true := by decide +kernel
private theorem fastRow_2_c3 : fastRowChunkOk 2 30 10 = true := by decide +kernel
private theorem fastRow_2_c4 : fastRowChunkOk 2 40 10 = true := by decide +kernel
private theorem fastRow_2_c5 : fastRowChunkOk 2 50 10 = true := by decide +kernel
private theorem fastRow_2_c6 : fastRowChunkOk 2 60 9 = true := by decide +kernel

theorem fastRow_2_ok : fastRowOk 2 = true :=
  fastRowOk_of_chunks 2 fastRow_2_c0 fastRow_2_c1 fastRow_2_c2 fastRow_2_c3 fastRow_2_c4 fastRow_2_c5 fastRow_2_c6

private theorem fastRow_3_c0 : fastRowChunkOk 3 0 10 = true := by decide +kernel
private theorem fastRow_3_c1 : fastRowChunkOk 3 10 10 = true := by decide +kernel
private theorem fastRow_3_c2 : fastRowChunkOk 3 20 10 = true := by decide +kernel
private theorem fastRow_3_c3 : fastRowChunkOk 3 30 10 = true := by decide +kernel
private theorem fastRow_3_c4 : fastRowChunkOk 3 40 10 = true := by decide +kernel
private theorem fastRow_3_c5 : fastRowChunkOk 3 50 10 = true := by decide +kernel
private theorem fastRow_3_c6 : fastRowChunkOk 3 60 9 = true := by decide +kernel

theorem fastRow_3_ok : fastRowOk 3 = true :=
  fastRowOk_of_chunks 3 fastRow_3_c0 fastRow_3_c1 fastRow_3_c2 fastRow_3_c3 fastRow_3_c4 fastRow_3_c5 fastRow_3_c6

end Erdos1062Closure
