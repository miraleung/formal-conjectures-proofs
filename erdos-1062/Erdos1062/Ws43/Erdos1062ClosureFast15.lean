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
import Erdos1062.Ws43.Erdos1062ClosureFast10

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 15
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_30_c0 : fastRowChunkOk 30 0 10 = true := by decide +kernel
private theorem fastRow_30_c1 : fastRowChunkOk 30 10 10 = true := by decide +kernel
private theorem fastRow_30_c2 : fastRowChunkOk 30 20 10 = true := by decide +kernel
private theorem fastRow_30_c3 : fastRowChunkOk 30 30 10 = true := by decide +kernel
private theorem fastRow_30_c4 : fastRowChunkOk 30 40 10 = true := by decide +kernel
private theorem fastRow_30_c5 : fastRowChunkOk 30 50 10 = true := by decide +kernel
private theorem fastRow_30_c6 : fastRowChunkOk 30 60 9 = true := by decide +kernel

theorem fastRow_30_ok : fastRowOk 30 = true :=
  fastRowOk_of_chunks 30 fastRow_30_c0 fastRow_30_c1 fastRow_30_c2 fastRow_30_c3 fastRow_30_c4 fastRow_30_c5 fastRow_30_c6

private theorem fastRow_31_c0 : fastRowChunkOk 31 0 10 = true := by decide +kernel
private theorem fastRow_31_c1 : fastRowChunkOk 31 10 10 = true := by decide +kernel
private theorem fastRow_31_c2 : fastRowChunkOk 31 20 10 = true := by decide +kernel
private theorem fastRow_31_c3 : fastRowChunkOk 31 30 10 = true := by decide +kernel
private theorem fastRow_31_c4 : fastRowChunkOk 31 40 10 = true := by decide +kernel
private theorem fastRow_31_c5 : fastRowChunkOk 31 50 10 = true := by decide +kernel
private theorem fastRow_31_c6 : fastRowChunkOk 31 60 9 = true := by decide +kernel

theorem fastRow_31_ok : fastRowOk 31 = true :=
  fastRowOk_of_chunks 31 fastRow_31_c0 fastRow_31_c1 fastRow_31_c2 fastRow_31_c3 fastRow_31_c4 fastRow_31_c5 fastRow_31_c6

end Erdos1062Closure
