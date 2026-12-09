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
import Erdos1062.Ws43.Erdos1062ClosureFast1

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 14
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_28_c0 : fastRowChunkOk 28 0 10 = true := by decide +kernel
private theorem fastRow_28_c1 : fastRowChunkOk 28 10 10 = true := by decide +kernel
private theorem fastRow_28_c2 : fastRowChunkOk 28 20 10 = true := by decide +kernel
private theorem fastRow_28_c3 : fastRowChunkOk 28 30 10 = true := by decide +kernel
private theorem fastRow_28_c4 : fastRowChunkOk 28 40 10 = true := by decide +kernel
private theorem fastRow_28_c5 : fastRowChunkOk 28 50 10 = true := by decide +kernel
private theorem fastRow_28_c6 : fastRowChunkOk 28 60 9 = true := by decide +kernel

theorem fastRow_28_ok : fastRowOk 28 = true :=
  fastRowOk_of_chunks 28 fastRow_28_c0 fastRow_28_c1 fastRow_28_c2 fastRow_28_c3 fastRow_28_c4 fastRow_28_c5 fastRow_28_c6

private theorem fastRow_29_c0 : fastRowChunkOk 29 0 10 = true := by decide +kernel
private theorem fastRow_29_c1 : fastRowChunkOk 29 10 10 = true := by decide +kernel
private theorem fastRow_29_c2 : fastRowChunkOk 29 20 10 = true := by decide +kernel
private theorem fastRow_29_c3 : fastRowChunkOk 29 30 10 = true := by decide +kernel
private theorem fastRow_29_c4 : fastRowChunkOk 29 40 10 = true := by decide +kernel
private theorem fastRow_29_c5 : fastRowChunkOk 29 50 10 = true := by decide +kernel
private theorem fastRow_29_c6 : fastRowChunkOk 29 60 9 = true := by decide +kernel

theorem fastRow_29_ok : fastRowOk 29 = true :=
  fastRowOk_of_chunks 29 fastRow_29_c0 fastRow_29_c1 fastRow_29_c2 fastRow_29_c3 fastRow_29_c4 fastRow_29_c5 fastRow_29_c6

end Erdos1062Closure
