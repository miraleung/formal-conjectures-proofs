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
import Erdos1062.Ws43.Erdos1062ClosureFast18

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 22
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_44_c0 : fastRowChunkOk 44 0 10 = true := by decide +kernel
private theorem fastRow_44_c1 : fastRowChunkOk 44 10 10 = true := by decide +kernel
private theorem fastRow_44_c2 : fastRowChunkOk 44 20 10 = true := by decide +kernel
private theorem fastRow_44_c3 : fastRowChunkOk 44 30 10 = true := by decide +kernel
private theorem fastRow_44_c4 : fastRowChunkOk 44 40 10 = true := by decide +kernel
private theorem fastRow_44_c5 : fastRowChunkOk 44 50 10 = true := by decide +kernel
private theorem fastRow_44_c6 : fastRowChunkOk 44 60 9 = true := by decide +kernel

theorem fastRow_44_ok : fastRowOk 44 = true :=
  fastRowOk_of_chunks 44 fastRow_44_c0 fastRow_44_c1 fastRow_44_c2 fastRow_44_c3 fastRow_44_c4 fastRow_44_c5 fastRow_44_c6

private theorem fastRow_45_c0 : fastRowChunkOk 45 0 10 = true := by decide +kernel
private theorem fastRow_45_c1 : fastRowChunkOk 45 10 10 = true := by decide +kernel
private theorem fastRow_45_c2 : fastRowChunkOk 45 20 10 = true := by decide +kernel
private theorem fastRow_45_c3 : fastRowChunkOk 45 30 10 = true := by decide +kernel
private theorem fastRow_45_c4 : fastRowChunkOk 45 40 10 = true := by decide +kernel
private theorem fastRow_45_c5 : fastRowChunkOk 45 50 10 = true := by decide +kernel
private theorem fastRow_45_c6 : fastRowChunkOk 45 60 9 = true := by decide +kernel

theorem fastRow_45_ok : fastRowOk 45 = true :=
  fastRowOk_of_chunks 45 fastRow_45_c0 fastRow_45_c1 fastRow_45_c2 fastRow_45_c3 fastRow_45_c4 fastRow_45_c5 fastRow_45_c6

end Erdos1062Closure
