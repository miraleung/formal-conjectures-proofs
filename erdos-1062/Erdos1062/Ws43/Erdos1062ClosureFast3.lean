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
import Erdos1062.Ws43.Erdos1062ClosureFast2

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 3
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_6_c0 : fastRowChunkOk 6 0 10 = true := by decide +kernel
private theorem fastRow_6_c1 : fastRowChunkOk 6 10 10 = true := by decide +kernel
private theorem fastRow_6_c2 : fastRowChunkOk 6 20 10 = true := by decide +kernel
private theorem fastRow_6_c3 : fastRowChunkOk 6 30 10 = true := by decide +kernel
private theorem fastRow_6_c4 : fastRowChunkOk 6 40 10 = true := by decide +kernel
private theorem fastRow_6_c5 : fastRowChunkOk 6 50 10 = true := by decide +kernel
private theorem fastRow_6_c6 : fastRowChunkOk 6 60 9 = true := by decide +kernel

theorem fastRow_6_ok : fastRowOk 6 = true :=
  fastRowOk_of_chunks 6 fastRow_6_c0 fastRow_6_c1 fastRow_6_c2 fastRow_6_c3 fastRow_6_c4 fastRow_6_c5 fastRow_6_c6

private theorem fastRow_7_c0 : fastRowChunkOk 7 0 10 = true := by decide +kernel
private theorem fastRow_7_c1 : fastRowChunkOk 7 10 10 = true := by decide +kernel
private theorem fastRow_7_c2 : fastRowChunkOk 7 20 10 = true := by decide +kernel
private theorem fastRow_7_c3 : fastRowChunkOk 7 30 10 = true := by decide +kernel
private theorem fastRow_7_c4 : fastRowChunkOk 7 40 10 = true := by decide +kernel
private theorem fastRow_7_c5 : fastRowChunkOk 7 50 10 = true := by decide +kernel
private theorem fastRow_7_c6 : fastRowChunkOk 7 60 9 = true := by decide +kernel

theorem fastRow_7_ok : fastRowOk 7 = true :=
  fastRowOk_of_chunks 7 fastRow_7_c0 fastRow_7_c1 fastRow_7_c2 fastRow_7_c3 fastRow_7_c4 fastRow_7_c5 fastRow_7_c6

end Erdos1062Closure
