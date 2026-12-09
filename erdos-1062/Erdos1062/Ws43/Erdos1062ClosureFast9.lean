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
import Erdos1062.Ws43.Erdos1062ClosureFast4

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 9
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_18_c0 : fastRowChunkOk 18 0 10 = true := by decide +kernel
private theorem fastRow_18_c1 : fastRowChunkOk 18 10 10 = true := by decide +kernel
private theorem fastRow_18_c2 : fastRowChunkOk 18 20 10 = true := by decide +kernel
private theorem fastRow_18_c3 : fastRowChunkOk 18 30 10 = true := by decide +kernel
private theorem fastRow_18_c4 : fastRowChunkOk 18 40 10 = true := by decide +kernel
private theorem fastRow_18_c5 : fastRowChunkOk 18 50 10 = true := by decide +kernel
private theorem fastRow_18_c6 : fastRowChunkOk 18 60 9 = true := by decide +kernel

theorem fastRow_18_ok : fastRowOk 18 = true :=
  fastRowOk_of_chunks 18 fastRow_18_c0 fastRow_18_c1 fastRow_18_c2 fastRow_18_c3 fastRow_18_c4 fastRow_18_c5 fastRow_18_c6

private theorem fastRow_19_c0 : fastRowChunkOk 19 0 10 = true := by decide +kernel
private theorem fastRow_19_c1 : fastRowChunkOk 19 10 10 = true := by decide +kernel
private theorem fastRow_19_c2 : fastRowChunkOk 19 20 10 = true := by decide +kernel
private theorem fastRow_19_c3 : fastRowChunkOk 19 30 10 = true := by decide +kernel
private theorem fastRow_19_c4 : fastRowChunkOk 19 40 10 = true := by decide +kernel
private theorem fastRow_19_c5 : fastRowChunkOk 19 50 10 = true := by decide +kernel
private theorem fastRow_19_c6 : fastRowChunkOk 19 60 9 = true := by decide +kernel

theorem fastRow_19_ok : fastRowOk 19 = true :=
  fastRowOk_of_chunks 19 fastRow_19_c0 fastRow_19_c1 fastRow_19_c2 fastRow_19_c3 fastRow_19_c4 fastRow_19_c5 fastRow_19_c6

end Erdos1062Closure
