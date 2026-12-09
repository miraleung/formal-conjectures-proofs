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
import Erdos1062.Ws43.Erdos1062ClosureFast23

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 7
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_14_c0 : fastRowChunkOk 14 0 10 = true := by decide +kernel
private theorem fastRow_14_c1 : fastRowChunkOk 14 10 10 = true := by decide +kernel
private theorem fastRow_14_c2 : fastRowChunkOk 14 20 10 = true := by decide +kernel
private theorem fastRow_14_c3 : fastRowChunkOk 14 30 10 = true := by decide +kernel
private theorem fastRow_14_c4 : fastRowChunkOk 14 40 10 = true := by decide +kernel
private theorem fastRow_14_c5 : fastRowChunkOk 14 50 10 = true := by decide +kernel
private theorem fastRow_14_c6 : fastRowChunkOk 14 60 9 = true := by decide +kernel

theorem fastRow_14_ok : fastRowOk 14 = true :=
  fastRowOk_of_chunks 14 fastRow_14_c0 fastRow_14_c1 fastRow_14_c2 fastRow_14_c3 fastRow_14_c4 fastRow_14_c5 fastRow_14_c6

private theorem fastRow_15_c0 : fastRowChunkOk 15 0 10 = true := by decide +kernel
private theorem fastRow_15_c1 : fastRowChunkOk 15 10 10 = true := by decide +kernel
private theorem fastRow_15_c2 : fastRowChunkOk 15 20 10 = true := by decide +kernel
private theorem fastRow_15_c3 : fastRowChunkOk 15 30 10 = true := by decide +kernel
private theorem fastRow_15_c4 : fastRowChunkOk 15 40 10 = true := by decide +kernel
private theorem fastRow_15_c5 : fastRowChunkOk 15 50 10 = true := by decide +kernel
private theorem fastRow_15_c6 : fastRowChunkOk 15 60 9 = true := by decide +kernel

theorem fastRow_15_ok : fastRowOk 15 = true :=
  fastRowOk_of_chunks 15 fastRow_15_c0 fastRow_15_c1 fastRow_15_c2 fastRow_15_c3 fastRow_15_c4 fastRow_15_c5 fastRow_15_c6

end Erdos1062Closure
