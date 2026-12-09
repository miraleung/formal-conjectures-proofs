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
import Erdos1062.Ws43.Erdos1062ClosureFast11

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 16
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_32_c0 : fastRowChunkOk 32 0 10 = true := by decide +kernel
private theorem fastRow_32_c1 : fastRowChunkOk 32 10 10 = true := by decide +kernel
private theorem fastRow_32_c2 : fastRowChunkOk 32 20 10 = true := by decide +kernel
private theorem fastRow_32_c3 : fastRowChunkOk 32 30 10 = true := by decide +kernel
private theorem fastRow_32_c4 : fastRowChunkOk 32 40 10 = true := by decide +kernel
private theorem fastRow_32_c5 : fastRowChunkOk 32 50 10 = true := by decide +kernel
private theorem fastRow_32_c6 : fastRowChunkOk 32 60 9 = true := by decide +kernel

theorem fastRow_32_ok : fastRowOk 32 = true :=
  fastRowOk_of_chunks 32 fastRow_32_c0 fastRow_32_c1 fastRow_32_c2 fastRow_32_c3 fastRow_32_c4 fastRow_32_c5 fastRow_32_c6

private theorem fastRow_33_c0 : fastRowChunkOk 33 0 10 = true := by decide +kernel
private theorem fastRow_33_c1 : fastRowChunkOk 33 10 10 = true := by decide +kernel
private theorem fastRow_33_c2 : fastRowChunkOk 33 20 10 = true := by decide +kernel
private theorem fastRow_33_c3 : fastRowChunkOk 33 30 10 = true := by decide +kernel
private theorem fastRow_33_c4 : fastRowChunkOk 33 40 10 = true := by decide +kernel
private theorem fastRow_33_c5 : fastRowChunkOk 33 50 10 = true := by decide +kernel
private theorem fastRow_33_c6 : fastRowChunkOk 33 60 9 = true := by decide +kernel

theorem fastRow_33_ok : fastRowOk 33 = true :=
  fastRowOk_of_chunks 33 fastRow_33_c0 fastRow_33_c1 fastRow_33_c2 fastRow_33_c3 fastRow_33_c4 fastRow_33_c5 fastRow_33_c6

end Erdos1062Closure
