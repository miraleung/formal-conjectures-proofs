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
import Erdos1062.Ws43.Erdos1062ClosureFast0

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 13
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_26_c0 : fastRowChunkOk 26 0 10 = true := by decide +kernel
private theorem fastRow_26_c1 : fastRowChunkOk 26 10 10 = true := by decide +kernel
private theorem fastRow_26_c2 : fastRowChunkOk 26 20 10 = true := by decide +kernel
private theorem fastRow_26_c3 : fastRowChunkOk 26 30 10 = true := by decide +kernel
private theorem fastRow_26_c4 : fastRowChunkOk 26 40 10 = true := by decide +kernel
private theorem fastRow_26_c5 : fastRowChunkOk 26 50 10 = true := by decide +kernel
private theorem fastRow_26_c6 : fastRowChunkOk 26 60 9 = true := by decide +kernel

theorem fastRow_26_ok : fastRowOk 26 = true :=
  fastRowOk_of_chunks 26 fastRow_26_c0 fastRow_26_c1 fastRow_26_c2 fastRow_26_c3 fastRow_26_c4 fastRow_26_c5 fastRow_26_c6

private theorem fastRow_27_c0 : fastRowChunkOk 27 0 10 = true := by decide +kernel
private theorem fastRow_27_c1 : fastRowChunkOk 27 10 10 = true := by decide +kernel
private theorem fastRow_27_c2 : fastRowChunkOk 27 20 10 = true := by decide +kernel
private theorem fastRow_27_c3 : fastRowChunkOk 27 30 10 = true := by decide +kernel
private theorem fastRow_27_c4 : fastRowChunkOk 27 40 10 = true := by decide +kernel
private theorem fastRow_27_c5 : fastRowChunkOk 27 50 10 = true := by decide +kernel
private theorem fastRow_27_c6 : fastRowChunkOk 27 60 9 = true := by decide +kernel

theorem fastRow_27_ok : fastRowOk 27 = true :=
  fastRowOk_of_chunks 27 fastRow_27_c0 fastRow_27_c1 fastRow_27_c2 fastRow_27_c3 fastRow_27_c4 fastRow_27_c5 fastRow_27_c6

end Erdos1062Closure
