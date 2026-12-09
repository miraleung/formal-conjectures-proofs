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
# Erdős Problem 1062 — Fast Closure Refutation Shard 10
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_20_c0 : fastRowChunkOk 20 0 10 = true := by decide +kernel
private theorem fastRow_20_c1 : fastRowChunkOk 20 10 10 = true := by decide +kernel
private theorem fastRow_20_c2 : fastRowChunkOk 20 20 10 = true := by decide +kernel
private theorem fastRow_20_c3 : fastRowChunkOk 20 30 10 = true := by decide +kernel
private theorem fastRow_20_c4 : fastRowChunkOk 20 40 10 = true := by decide +kernel
private theorem fastRow_20_c5 : fastRowChunkOk 20 50 10 = true := by decide +kernel
private theorem fastRow_20_c6 : fastRowChunkOk 20 60 9 = true := by decide +kernel

theorem fastRow_20_ok : fastRowOk 20 = true :=
  fastRowOk_of_chunks 20 fastRow_20_c0 fastRow_20_c1 fastRow_20_c2 fastRow_20_c3 fastRow_20_c4 fastRow_20_c5 fastRow_20_c6

private theorem fastRow_21_c0 : fastRowChunkOk 21 0 10 = true := by decide +kernel
private theorem fastRow_21_c1 : fastRowChunkOk 21 10 10 = true := by decide +kernel
private theorem fastRow_21_c2 : fastRowChunkOk 21 20 10 = true := by decide +kernel
private theorem fastRow_21_c3 : fastRowChunkOk 21 30 10 = true := by decide +kernel
private theorem fastRow_21_c4 : fastRowChunkOk 21 40 10 = true := by decide +kernel
private theorem fastRow_21_c5 : fastRowChunkOk 21 50 10 = true := by decide +kernel
private theorem fastRow_21_c6 : fastRowChunkOk 21 60 9 = true := by decide +kernel

theorem fastRow_21_ok : fastRowOk 21 = true :=
  fastRowOk_of_chunks 21 fastRow_21_c0 fastRow_21_c1 fastRow_21_c2 fastRow_21_c3 fastRow_21_c4 fastRow_21_c5 fastRow_21_c6

end Erdos1062Closure
