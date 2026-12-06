/-
Copyright 2026 The Formal Conjectures Authors.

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

public import Mathlib
public import EllipticCurveRank32.Defs
import EllipticCurveRank32.Curve
import EllipticCurveRank32.Mordell

@[expose] public section

namespace EllipticCurveRank.RatEllipticCurve

theorem exists_rank_ge_thirtytwo : ∃ E : RatEllipticCurve, 32 ≤ E.rank := by
  refine ⟨⟨EllipticCurveRank32.curveA, EllipticCurveRank32.curveB,
    EllipticCurveRank32.curve_reduced, EllipticCurveRank32.curve_Δ_ne_zero⟩, ?_⟩
  have : Module.Finite ℤ EllipticCurveRank32.curveW.Point :=
    EllipticCurveRankMordell.mordell_short_weierstrass
      EllipticCurveRank32.curve_Δ_ne_zero EllipticCurveRank32.curve_cubic_irreducible
  have h := EllipticCurveRank32.curvePoints_linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  exact h

end EllipticCurveRank.RatEllipticCurve
