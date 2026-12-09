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
import Erdos1062.Ws43.Erdos1062ClosureFast13

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 18
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_36_c0 : fastRowChunkOk 36 0 10 = true := by decide +kernel
private theorem fastRow_36_c1 : fastRowChunkOk 36 10 10 = true := by decide +kernel
private theorem fastRow_36_c2 : fastRowChunkOk 36 20 10 = true := by decide +kernel
private theorem fastRow_36_c3 : fastRowChunkOk 36 30 10 = true := by decide +kernel
private theorem fastRow_36_c4 : fastRowChunkOk 36 40 10 = true := by decide +kernel
private theorem fastRow_36_c5 : fastRowChunkOk 36 50 10 = true := by decide +kernel
private theorem fastRow_36_c6 : fastRowChunkOk 36 60 9 = true := by decide +kernel

theorem fastRow_36_ok : fastRowOk 36 = true :=
  fastRowOk_of_chunks 36 fastRow_36_c0 fastRow_36_c1 fastRow_36_c2 fastRow_36_c3 fastRow_36_c4 fastRow_36_c5 fastRow_36_c6

private theorem fastRow_37_c0 : fastRowChunkOk 37 0 10 = true := by decide +kernel
private theorem fastRow_37_c1 : fastRowChunkOk 37 10 10 = true := by decide +kernel
private theorem fastRow_37_c2 : fastRowChunkOk 37 20 10 = true := by decide +kernel
private theorem fastRow_37_c3 : fastRowChunkOk 37 30 10 = true := by decide +kernel
private theorem fastRow_37_c4 : fastRowChunkOk 37 40 10 = true := by decide +kernel
private theorem fastRow_37_c5 : fastRowChunkOk 37 50 10 = true := by decide +kernel
private theorem fastRow_37_c6 : fastRowChunkOk 37 60 9 = true := by decide +kernel

theorem fastRow_37_ok : fastRowOk 37 = true :=
  fastRowOk_of_chunks 37 fastRow_37_c0 fastRow_37_c1 fastRow_37_c2 fastRow_37_c3 fastRow_37_c4 fastRow_37_c5 fastRow_37_c6

end Erdos1062Closure
