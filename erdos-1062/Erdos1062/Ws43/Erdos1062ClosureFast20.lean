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
import Erdos1062.Ws43.Erdos1062ClosureFast16

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 20
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_40_c0 : fastRowChunkOk 40 0 10 = true := by decide +kernel
private theorem fastRow_40_c1 : fastRowChunkOk 40 10 10 = true := by decide +kernel
private theorem fastRow_40_c2 : fastRowChunkOk 40 20 10 = true := by decide +kernel
private theorem fastRow_40_c3 : fastRowChunkOk 40 30 10 = true := by decide +kernel
private theorem fastRow_40_c4 : fastRowChunkOk 40 40 10 = true := by decide +kernel
private theorem fastRow_40_c5 : fastRowChunkOk 40 50 10 = true := by decide +kernel
private theorem fastRow_40_c6 : fastRowChunkOk 40 60 9 = true := by decide +kernel

theorem fastRow_40_ok : fastRowOk 40 = true :=
  fastRowOk_of_chunks 40 fastRow_40_c0 fastRow_40_c1 fastRow_40_c2 fastRow_40_c3 fastRow_40_c4 fastRow_40_c5 fastRow_40_c6

private theorem fastRow_41_c0 : fastRowChunkOk 41 0 10 = true := by decide +kernel
private theorem fastRow_41_c1 : fastRowChunkOk 41 10 10 = true := by decide +kernel
private theorem fastRow_41_c2 : fastRowChunkOk 41 20 10 = true := by decide +kernel
private theorem fastRow_41_c3 : fastRowChunkOk 41 30 10 = true := by decide +kernel
private theorem fastRow_41_c4 : fastRowChunkOk 41 40 10 = true := by decide +kernel
private theorem fastRow_41_c5 : fastRowChunkOk 41 50 10 = true := by decide +kernel
private theorem fastRow_41_c6 : fastRowChunkOk 41 60 9 = true := by decide +kernel

theorem fastRow_41_ok : fastRowOk 41 = true :=
  fastRowOk_of_chunks 41 fastRow_41_c0 fastRow_41_c1 fastRow_41_c2 fastRow_41_c3 fastRow_41_c4 fastRow_41_c5 fastRow_41_c6

end Erdos1062Closure
