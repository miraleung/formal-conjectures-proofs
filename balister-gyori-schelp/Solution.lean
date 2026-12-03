/-
Copyright 2026 The Formal Conjectures Authors and Mira Leung.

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

public import BalisterGyoriSchelp.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
import BalisterGyoriSchelp

/-!
# Proved Solution

Connects `Arxiv2607_08630.balister_gyori_schelp_conjecture` (matching
`Challenge.lean` and `Arxiv.«2607.08630».balister_gyori_schelp_conjecture` in
`FormalConjectures/Arxiv/2607.08630/BalisterGyoriSchelp.lean`)
to the complete proof in `BalisterGyoriSchelp`.
-/

@[expose] public section

namespace Arxiv2607_08630

theorem balister_gyori_schelp_conjecture (s : ℕ) (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s)
    (hv_nonzero : ∀ i, v i ≠ 0)
    (hv_sum : ∑ i, v i = 0) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ 𝔽₂ s,
      ∀ i, e (i, 0) + e (i, 1) = v i :=
  Arxiv.«2607.08630».Bridge.prove_bgs s hs v hv_nonzero hv_sum

end Arxiv2607_08630
