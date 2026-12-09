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
import Erdos1062.Ws43.Erdos1062ClosureFast22

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 6
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_12_c0 : fastRowChunkOk 12 0 10 = true := by decide +kernel
private theorem fastRow_12_c1 : fastRowChunkOk 12 10 10 = true := by decide +kernel
private theorem fastRow_12_c2 : fastRowChunkOk 12 20 10 = true := by decide +kernel
private theorem fastRow_12_c3 : fastRowChunkOk 12 30 10 = true := by decide +kernel
private theorem fastRow_12_c4 : fastRowChunkOk 12 40 10 = true := by decide +kernel
private theorem fastRow_12_c5 : fastRowChunkOk 12 50 10 = true := by decide +kernel
private theorem fastRow_12_c6 : fastRowChunkOk 12 60 9 = true := by decide +kernel

theorem fastRow_12_ok : fastRowOk 12 = true :=
  fastRowOk_of_chunks 12 fastRow_12_c0 fastRow_12_c1 fastRow_12_c2 fastRow_12_c3 fastRow_12_c4 fastRow_12_c5 fastRow_12_c6

private theorem fastRow_13_c0 : fastRowChunkOk 13 0 10 = true := by decide +kernel
private theorem fastRow_13_c1 : fastRowChunkOk 13 10 10 = true := by decide +kernel
private theorem fastRow_13_c2 : fastRowChunkOk 13 20 10 = true := by decide +kernel
private theorem fastRow_13_c3 : fastRowChunkOk 13 30 10 = true := by decide +kernel
private theorem fastRow_13_c4 : fastRowChunkOk 13 40 10 = true := by decide +kernel
private theorem fastRow_13_c5 : fastRowChunkOk 13 50 10 = true := by decide +kernel
private theorem fastRow_13_c6 : fastRowChunkOk 13 60 9 = true := by decide +kernel

theorem fastRow_13_ok : fastRowOk 13 = true :=
  fastRowOk_of_chunks 13 fastRow_13_c0 fastRow_13_c1 fastRow_13_c2 fastRow_13_c3 fastRow_13_c4 fastRow_13_c5 fastRow_13_c6

end Erdos1062Closure
