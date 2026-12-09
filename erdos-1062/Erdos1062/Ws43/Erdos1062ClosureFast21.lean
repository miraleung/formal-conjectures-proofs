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
import Erdos1062.Ws43.Erdos1062ClosureFast17

/-!
# Erdős Problem 1062 — Fast Closure Refutation Shard 21
-/


@[expose] public section

namespace Erdos1062Closure

set_option Elab.async false

private theorem fastRow_42_c0 : fastRowChunkOk 42 0 10 = true := by decide +kernel
private theorem fastRow_42_c1 : fastRowChunkOk 42 10 10 = true := by decide +kernel
private theorem fastRow_42_c2 : fastRowChunkOk 42 20 10 = true := by decide +kernel
private theorem fastRow_42_c3 : fastRowChunkOk 42 30 10 = true := by decide +kernel
private theorem fastRow_42_c4 : fastRowChunkOk 42 40 10 = true := by decide +kernel
private theorem fastRow_42_c5 : fastRowChunkOk 42 50 10 = true := by decide +kernel
private theorem fastRow_42_c6 : fastRowChunkOk 42 60 9 = true := by decide +kernel

theorem fastRow_42_ok : fastRowOk 42 = true :=
  fastRowOk_of_chunks 42 fastRow_42_c0 fastRow_42_c1 fastRow_42_c2 fastRow_42_c3 fastRow_42_c4 fastRow_42_c5 fastRow_42_c6

private theorem fastRow_43_c0 : fastRowChunkOk 43 0 10 = true := by decide +kernel
private theorem fastRow_43_c1 : fastRowChunkOk 43 10 10 = true := by decide +kernel
private theorem fastRow_43_c2 : fastRowChunkOk 43 20 10 = true := by decide +kernel
private theorem fastRow_43_c3 : fastRowChunkOk 43 30 10 = true := by decide +kernel
private theorem fastRow_43_c4 : fastRowChunkOk 43 40 10 = true := by decide +kernel
private theorem fastRow_43_c5 : fastRowChunkOk 43 50 10 = true := by decide +kernel
private theorem fastRow_43_c6 : fastRowChunkOk 43 60 9 = true := by decide +kernel

theorem fastRow_43_ok : fastRowOk 43 = true :=
  fastRowOk_of_chunks 43 fastRow_43_c0 fastRow_43_c1 fastRow_43_c2 fastRow_43_c3 fastRow_43_c4 fastRow_43_c5 fastRow_43_c6

end Erdos1062Closure
