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
import Erdos1062.Ws43.Erdos1062ClosureFast12

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 17
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_34_c0 : fastRowChunkOk 34 0 10 = true := by decide +kernel
private theorem fastRow_34_c1 : fastRowChunkOk 34 10 10 = true := by decide +kernel
private theorem fastRow_34_c2 : fastRowChunkOk 34 20 10 = true := by decide +kernel
private theorem fastRow_34_c3 : fastRowChunkOk 34 30 10 = true := by decide +kernel
private theorem fastRow_34_c4 : fastRowChunkOk 34 40 10 = true := by decide +kernel
private theorem fastRow_34_c5 : fastRowChunkOk 34 50 10 = true := by decide +kernel
private theorem fastRow_34_c6 : fastRowChunkOk 34 60 9 = true := by decide +kernel

theorem fastRow_34_ok : fastRowOk 34 = true :=
  fastRowOk_of_chunks 34 fastRow_34_c0 fastRow_34_c1 fastRow_34_c2 fastRow_34_c3 fastRow_34_c4 fastRow_34_c5 fastRow_34_c6

private theorem fastRow_35_c0 : fastRowChunkOk 35 0 10 = true := by decide +kernel
private theorem fastRow_35_c1 : fastRowChunkOk 35 10 10 = true := by decide +kernel
private theorem fastRow_35_c2 : fastRowChunkOk 35 20 10 = true := by decide +kernel
private theorem fastRow_35_c3 : fastRowChunkOk 35 30 10 = true := by decide +kernel
private theorem fastRow_35_c4 : fastRowChunkOk 35 40 10 = true := by decide +kernel
private theorem fastRow_35_c5 : fastRowChunkOk 35 50 10 = true := by decide +kernel
private theorem fastRow_35_c6 : fastRowChunkOk 35 60 9 = true := by decide +kernel

theorem fastRow_35_ok : fastRowOk 35 = true :=
  fastRowOk_of_chunks 35 fastRow_35_c0 fastRow_35_c1 fastRow_35_c2 fastRow_35_c3 fastRow_35_c4 fastRow_35_c5 fastRow_35_c6

end Erdos1062Closure
