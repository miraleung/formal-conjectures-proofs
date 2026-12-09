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
import Erdos1062.Ws43.Erdos1062ClosureFast15

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 2
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_4_c0 : fastRowChunkOk 4 0 10 = true := by decide +kernel
private theorem fastRow_4_c1 : fastRowChunkOk 4 10 10 = true := by decide +kernel
private theorem fastRow_4_c2 : fastRowChunkOk 4 20 10 = true := by decide +kernel
private theorem fastRow_4_c3 : fastRowChunkOk 4 30 10 = true := by decide +kernel
private theorem fastRow_4_c4 : fastRowChunkOk 4 40 10 = true := by decide +kernel
private theorem fastRow_4_c5 : fastRowChunkOk 4 50 10 = true := by decide +kernel
private theorem fastRow_4_c6 : fastRowChunkOk 4 60 9 = true := by decide +kernel

theorem fastRow_4_ok : fastRowOk 4 = true :=
  fastRowOk_of_chunks 4 fastRow_4_c0 fastRow_4_c1 fastRow_4_c2 fastRow_4_c3 fastRow_4_c4 fastRow_4_c5 fastRow_4_c6

private theorem fastRow_5_c0 : fastRowChunkOk 5 0 10 = true := by decide +kernel
private theorem fastRow_5_c1 : fastRowChunkOk 5 10 10 = true := by decide +kernel
private theorem fastRow_5_c2 : fastRowChunkOk 5 20 10 = true := by decide +kernel
private theorem fastRow_5_c3 : fastRowChunkOk 5 30 10 = true := by decide +kernel
private theorem fastRow_5_c4 : fastRowChunkOk 5 40 10 = true := by decide +kernel
private theorem fastRow_5_c5 : fastRowChunkOk 5 50 10 = true := by decide +kernel
private theorem fastRow_5_c6 : fastRowChunkOk 5 60 9 = true := by decide +kernel

theorem fastRow_5_ok : fastRowOk 5 = true :=
  fastRowOk_of_chunks 5 fastRow_5_c0 fastRow_5_c1 fastRow_5_c2 fastRow_5_c3 fastRow_5_c4 fastRow_5_c5 fastRow_5_c6

end Erdos1062Closure
