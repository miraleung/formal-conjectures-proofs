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
import Erdos1062.Ws43.Erdos1062ClosureFast21

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 5
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_10_c0 : fastRowChunkOk 10 0 10 = true := by decide +kernel
private theorem fastRow_10_c1 : fastRowChunkOk 10 10 10 = true := by decide +kernel
private theorem fastRow_10_c2 : fastRowChunkOk 10 20 10 = true := by decide +kernel
private theorem fastRow_10_c3 : fastRowChunkOk 10 30 10 = true := by decide +kernel
private theorem fastRow_10_c4 : fastRowChunkOk 10 40 10 = true := by decide +kernel
private theorem fastRow_10_c5 : fastRowChunkOk 10 50 10 = true := by decide +kernel
private theorem fastRow_10_c6 : fastRowChunkOk 10 60 9 = true := by decide +kernel

theorem fastRow_10_ok : fastRowOk 10 = true :=
  fastRowOk_of_chunks 10 fastRow_10_c0 fastRow_10_c1 fastRow_10_c2 fastRow_10_c3 fastRow_10_c4 fastRow_10_c5 fastRow_10_c6

private theorem fastRow_11_c0 : fastRowChunkOk 11 0 10 = true := by decide +kernel
private theorem fastRow_11_c1 : fastRowChunkOk 11 10 10 = true := by decide +kernel
private theorem fastRow_11_c2 : fastRowChunkOk 11 20 10 = true := by decide +kernel
private theorem fastRow_11_c3 : fastRowChunkOk 11 30 10 = true := by decide +kernel
private theorem fastRow_11_c4 : fastRowChunkOk 11 40 10 = true := by decide +kernel
private theorem fastRow_11_c5 : fastRowChunkOk 11 50 10 = true := by decide +kernel
private theorem fastRow_11_c6 : fastRowChunkOk 11 60 9 = true := by decide +kernel

theorem fastRow_11_ok : fastRowOk 11 = true :=
  fastRowOk_of_chunks 11 fastRow_11_c0 fastRow_11_c1 fastRow_11_c2 fastRow_11_c3 fastRow_11_c4 fastRow_11_c5 fastRow_11_c6

end Erdos1062Closure
