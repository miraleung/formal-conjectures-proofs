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
import Erdos1062.Ws43.Erdos1062ClosureFast3

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 8
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_16_c0 : fastRowChunkOk 16 0 10 = true := by decide +kernel
private theorem fastRow_16_c1 : fastRowChunkOk 16 10 10 = true := by decide +kernel
private theorem fastRow_16_c2 : fastRowChunkOk 16 20 10 = true := by decide +kernel
private theorem fastRow_16_c3 : fastRowChunkOk 16 30 10 = true := by decide +kernel
private theorem fastRow_16_c4 : fastRowChunkOk 16 40 10 = true := by decide +kernel
private theorem fastRow_16_c5 : fastRowChunkOk 16 50 10 = true := by decide +kernel
private theorem fastRow_16_c6 : fastRowChunkOk 16 60 9 = true := by decide +kernel

theorem fastRow_16_ok : fastRowOk 16 = true :=
  fastRowOk_of_chunks 16 fastRow_16_c0 fastRow_16_c1 fastRow_16_c2 fastRow_16_c3 fastRow_16_c4 fastRow_16_c5 fastRow_16_c6

private theorem fastRow_17_c0 : fastRowChunkOk 17 0 10 = true := by decide +kernel
private theorem fastRow_17_c1 : fastRowChunkOk 17 10 10 = true := by decide +kernel
private theorem fastRow_17_c2 : fastRowChunkOk 17 20 10 = true := by decide +kernel
private theorem fastRow_17_c3 : fastRowChunkOk 17 30 10 = true := by decide +kernel
private theorem fastRow_17_c4 : fastRowChunkOk 17 40 10 = true := by decide +kernel
private theorem fastRow_17_c5 : fastRowChunkOk 17 50 10 = true := by decide +kernel
private theorem fastRow_17_c6 : fastRowChunkOk 17 60 9 = true := by decide +kernel

theorem fastRow_17_ok : fastRowOk 17 = true :=
  fastRowOk_of_chunks 17 fastRow_17_c0 fastRow_17_c1 fastRow_17_c2 fastRow_17_c3 fastRow_17_c4 fastRow_17_c5 fastRow_17_c6

end Erdos1062Closure
