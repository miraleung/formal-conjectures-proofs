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
# Erdős Problem 1062 — Fast Closure Refutation Shard 0
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_0_c0 : fastRowChunkOk 0 0 10 = true := by decide +kernel
private theorem fastRow_0_c1 : fastRowChunkOk 0 10 10 = true := by decide +kernel
private theorem fastRow_0_c2 : fastRowChunkOk 0 20 10 = true := by decide +kernel
private theorem fastRow_0_c3 : fastRowChunkOk 0 30 10 = true := by decide +kernel
private theorem fastRow_0_c4 : fastRowChunkOk 0 40 10 = true := by decide +kernel
private theorem fastRow_0_c5 : fastRowChunkOk 0 50 10 = true := by decide +kernel
private theorem fastRow_0_c6 : fastRowChunkOk 0 60 9 = true := by decide +kernel

theorem fastRow_0_ok : fastRowOk 0 = true :=
  fastRowOk_of_chunks 0 fastRow_0_c0 fastRow_0_c1 fastRow_0_c2 fastRow_0_c3 fastRow_0_c4 fastRow_0_c5 fastRow_0_c6

private theorem fastRow_1_c0 : fastRowChunkOk 1 0 10 = true := by decide +kernel
private theorem fastRow_1_c1 : fastRowChunkOk 1 10 10 = true := by decide +kernel
private theorem fastRow_1_c2 : fastRowChunkOk 1 20 10 = true := by decide +kernel
private theorem fastRow_1_c3 : fastRowChunkOk 1 30 10 = true := by decide +kernel
private theorem fastRow_1_c4 : fastRowChunkOk 1 40 10 = true := by decide +kernel
private theorem fastRow_1_c5 : fastRowChunkOk 1 50 10 = true := by decide +kernel
private theorem fastRow_1_c6 : fastRowChunkOk 1 60 9 = true := by decide +kernel

theorem fastRow_1_ok : fastRowOk 1 = true :=
  fastRowOk_of_chunks 1 fastRow_1_c0 fastRow_1_c1 fastRow_1_c2 fastRow_1_c3 fastRow_1_c4 fastRow_1_c5 fastRow_1_c6

end Erdos1062Closure
