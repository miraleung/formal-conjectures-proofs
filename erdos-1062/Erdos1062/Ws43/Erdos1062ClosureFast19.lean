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
import Erdos1062.Ws43.Erdos1062ClosureFast14

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 19
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_38_c0 : fastRowChunkOk 38 0 10 = true := by decide +kernel
private theorem fastRow_38_c1 : fastRowChunkOk 38 10 10 = true := by decide +kernel
private theorem fastRow_38_c2 : fastRowChunkOk 38 20 10 = true := by decide +kernel
private theorem fastRow_38_c3 : fastRowChunkOk 38 30 10 = true := by decide +kernel
private theorem fastRow_38_c4 : fastRowChunkOk 38 40 10 = true := by decide +kernel
private theorem fastRow_38_c5 : fastRowChunkOk 38 50 10 = true := by decide +kernel
private theorem fastRow_38_c6 : fastRowChunkOk 38 60 9 = true := by decide +kernel

theorem fastRow_38_ok : fastRowOk 38 = true :=
  fastRowOk_of_chunks 38 fastRow_38_c0 fastRow_38_c1 fastRow_38_c2 fastRow_38_c3 fastRow_38_c4 fastRow_38_c5 fastRow_38_c6

private theorem fastRow_39_c0 : fastRowChunkOk 39 0 10 = true := by decide +kernel
private theorem fastRow_39_c1 : fastRowChunkOk 39 10 10 = true := by decide +kernel
private theorem fastRow_39_c2 : fastRowChunkOk 39 20 10 = true := by decide +kernel
private theorem fastRow_39_c3 : fastRowChunkOk 39 30 10 = true := by decide +kernel
private theorem fastRow_39_c4 : fastRowChunkOk 39 40 10 = true := by decide +kernel
private theorem fastRow_39_c5 : fastRowChunkOk 39 50 10 = true := by decide +kernel
private theorem fastRow_39_c6 : fastRowChunkOk 39 60 9 = true := by decide +kernel

theorem fastRow_39_ok : fastRowOk 39 = true :=
  fastRowOk_of_chunks 39 fastRow_39_c0 fastRow_39_c1 fastRow_39_c2 fastRow_39_c3 fastRow_39_c4 fastRow_39_c5 fastRow_39_c6

end Erdos1062Closure
