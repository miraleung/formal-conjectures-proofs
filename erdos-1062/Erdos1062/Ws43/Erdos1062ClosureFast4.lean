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
import Erdos1062.Ws43.Erdos1062ClosureFast20

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 4
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_8_c0 : fastRowChunkOk 8 0 10 = true := by decide +kernel
private theorem fastRow_8_c1 : fastRowChunkOk 8 10 10 = true := by decide +kernel
private theorem fastRow_8_c2 : fastRowChunkOk 8 20 10 = true := by decide +kernel
private theorem fastRow_8_c3 : fastRowChunkOk 8 30 10 = true := by decide +kernel
private theorem fastRow_8_c4 : fastRowChunkOk 8 40 10 = true := by decide +kernel
private theorem fastRow_8_c5 : fastRowChunkOk 8 50 10 = true := by decide +kernel
private theorem fastRow_8_c6 : fastRowChunkOk 8 60 9 = true := by decide +kernel

theorem fastRow_8_ok : fastRowOk 8 = true :=
  fastRowOk_of_chunks 8 fastRow_8_c0 fastRow_8_c1 fastRow_8_c2 fastRow_8_c3 fastRow_8_c4 fastRow_8_c5 fastRow_8_c6

private theorem fastRow_9_c0 : fastRowChunkOk 9 0 10 = true := by decide +kernel
private theorem fastRow_9_c1 : fastRowChunkOk 9 10 10 = true := by decide +kernel
private theorem fastRow_9_c2 : fastRowChunkOk 9 20 10 = true := by decide +kernel
private theorem fastRow_9_c3 : fastRowChunkOk 9 30 10 = true := by decide +kernel
private theorem fastRow_9_c4 : fastRowChunkOk 9 40 10 = true := by decide +kernel
private theorem fastRow_9_c5 : fastRowChunkOk 9 50 10 = true := by decide +kernel
private theorem fastRow_9_c6 : fastRowChunkOk 9 60 9 = true := by decide +kernel

theorem fastRow_9_ok : fastRowOk 9 = true :=
  fastRowOk_of_chunks 9 fastRow_9_c0 fastRow_9_c1 fastRow_9_c2 fastRow_9_c3 fastRow_9_c4 fastRow_9_c5 fastRow_9_c6

end Erdos1062Closure
