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

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 12
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_24_c0 : fastRowChunkOk 24 0 10 = true := by decide +kernel
private theorem fastRow_24_c1 : fastRowChunkOk 24 10 10 = true := by decide +kernel
private theorem fastRow_24_c2 : fastRowChunkOk 24 20 10 = true := by decide +kernel
private theorem fastRow_24_c3 : fastRowChunkOk 24 30 10 = true := by decide +kernel
private theorem fastRow_24_c4 : fastRowChunkOk 24 40 10 = true := by decide +kernel
private theorem fastRow_24_c5 : fastRowChunkOk 24 50 10 = true := by decide +kernel
private theorem fastRow_24_c6 : fastRowChunkOk 24 60 9 = true := by decide +kernel

theorem fastRow_24_ok : fastRowOk 24 = true :=
  fastRowOk_of_chunks 24 fastRow_24_c0 fastRow_24_c1 fastRow_24_c2 fastRow_24_c3 fastRow_24_c4 fastRow_24_c5 fastRow_24_c6

private theorem fastRow_25_c0 : fastRowChunkOk 25 0 10 = true := by decide +kernel
private theorem fastRow_25_c1 : fastRowChunkOk 25 10 10 = true := by decide +kernel
private theorem fastRow_25_c2 : fastRowChunkOk 25 20 10 = true := by decide +kernel
private theorem fastRow_25_c3 : fastRowChunkOk 25 30 10 = true := by decide +kernel
private theorem fastRow_25_c4 : fastRowChunkOk 25 40 10 = true := by decide +kernel
private theorem fastRow_25_c5 : fastRowChunkOk 25 50 10 = true := by decide +kernel
private theorem fastRow_25_c6 : fastRowChunkOk 25 60 9 = true := by decide +kernel

theorem fastRow_25_ok : fastRowOk 25 = true :=
  fastRowOk_of_chunks 25 fastRow_25_c0 fastRow_25_c1 fastRow_25_c2 fastRow_25_c3 fastRow_25_c4 fastRow_25_c5 fastRow_25_c6

end Erdos1062Closure
