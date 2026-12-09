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
import Erdos1062.Ws43.Erdos1062ClosureFast19

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 23
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_46_c0 : fastRowChunkOk 46 0 10 = true := by decide +kernel
private theorem fastRow_46_c1 : fastRowChunkOk 46 10 10 = true := by decide +kernel
private theorem fastRow_46_c2 : fastRowChunkOk 46 20 10 = true := by decide +kernel
private theorem fastRow_46_c3 : fastRowChunkOk 46 30 10 = true := by decide +kernel
private theorem fastRow_46_c4 : fastRowChunkOk 46 40 10 = true := by decide +kernel
private theorem fastRow_46_c5 : fastRowChunkOk 46 50 10 = true := by decide +kernel
private theorem fastRow_46_c6 : fastRowChunkOk 46 60 9 = true := by decide +kernel

theorem fastRow_46_ok : fastRowOk 46 = true :=
  fastRowOk_of_chunks 46 fastRow_46_c0 fastRow_46_c1 fastRow_46_c2 fastRow_46_c3 fastRow_46_c4 fastRow_46_c5 fastRow_46_c6

private theorem fastRow_47_c0 : fastRowChunkOk 47 0 10 = true := by decide +kernel
private theorem fastRow_47_c1 : fastRowChunkOk 47 10 10 = true := by decide +kernel
private theorem fastRow_47_c2 : fastRowChunkOk 47 20 10 = true := by decide +kernel
private theorem fastRow_47_c3 : fastRowChunkOk 47 30 10 = true := by decide +kernel
private theorem fastRow_47_c4 : fastRowChunkOk 47 40 10 = true := by decide +kernel
private theorem fastRow_47_c5 : fastRowChunkOk 47 50 10 = true := by decide +kernel
private theorem fastRow_47_c6 : fastRowChunkOk 47 60 9 = true := by decide +kernel

theorem fastRow_47_ok : fastRowOk 47 = true :=
  fastRowOk_of_chunks 47 fastRow_47_c0 fastRow_47_c1 fastRow_47_c2 fastRow_47_c3 fastRow_47_c4 fastRow_47_c5 fastRow_47_c6

end Erdos1062Closure
