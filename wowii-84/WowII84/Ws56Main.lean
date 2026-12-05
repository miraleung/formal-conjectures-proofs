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

public import WowII84.Defs
public import WowII84.Ws56TreeCS
public import WowII84.Ws56Cycle
public import WowII84.Ws56Crown
public import WowII84.Ws56BranchBGe4

/-!
# Final Assembly for WOWII Conjecture 84

Combines the Camby-Schaudt tree dichotomy (`Ws56TreeCS`), the `s = 2` and cycle blowup
machinery (`Ws56Cycle`), the `s = 3` crown supergraph and Branch B analysis (`Ws56Crown`),
and the `s ≥ 4` Branch B impossibility (`Ws56BranchBGe4`) into the full classification
of extremal graphs attaining `largestInducedTreeSize G = 2 * G.radius.toNat - 1`,
and deduces WOWII Conjecture 84.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture84

open SimpleGraph

/-- **Extremal Classification Theorem**: Every finite connected graph `G` with `rad(G) = s ≥ 2`
and `largestInducedTreeSize G = 2 * s - 1` is a pure clique blowup of:
- `cocktailGraph k` (`k ≥ 2`) when `s = 2`,
- `cycleGraph 6`, `crownGraph 4` (`Q_3`), or `crownGraph 5` (`K_{5,5} - M`) when `s = 3`,
- `cycleGraph (2 * s)` when `s ≥ 4`. -/
theorem extremal_classification.{u} :
    ∀ {s : ℕ}, 2 ≤ s →
      ∀ {α : Type u} [Fintype α] [DecidableEq α] {G : SimpleGraph α},
        G.Connected → G.radius.toNat = s → largestInducedTreeSize G = 2 * s - 1 →
        IsExtremalGraph s G := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      intro hs α _ _ G hG hrad htree
      by_cases hs2 : s = 2
      · subst hs2
        exact extremal_s2 hG hrad htree
      · obtain ⟨D, hD⟩ := exists_minCDS hG
        rcases extremal_dichotomy hs hG hrad htree hD with
          ⟨q, hq_inj, hq_img, hq_adj⟩ | ⟨hs3, hradD, htreeD⟩
        · by_cases hs3' : s = 3
          · subst hs3'
            rcases s3_branchA_cycle_or_Q3 hG hrad htree hD q hq_inj hq_img hq_adj with
              hC6 | ⟨c, hc_inj, hc_adj, hc_dom⟩
            · exact Or.inl hC6
            · exact Or.inr
                (crown_supergraph_blowup hG hrad htree (Or.inl rfl) c hc_inj hc_adj hc_dom)
          · exact extremal_branchA_ge4 (by omega) hG hrad htree hD q hq_inj hq_img hq_adj
        · have hD_ext : IsExtremalGraph (s - 1) (G.induce (D : Set α)) :=
            ih (s - 1) (by omega) (by omega) hD.1.2.1 hradD htreeD
          by_cases hs3' : s = 3
          · subst hs3'
            exact extremal_s3_branchB hG hrad htree hD hD_ext
          · exact (extremal_branchB_ge4_impossible (by omega) hG hrad htree hD hD_ext).elim

/-- Full proof of WOWII Conjecture 84: for any finite connected graph `G` on a nontrivial
vertex type with `0 < G.minDegree`, `2 * rad(G) / δ(G) ≤ largestInducedTreeSize G`. -/
theorem conjecture84_proof {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hδ : 0 < G.minDegree) :
    2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  by_cases hδ2 : 2 ≤ G.minDegree
  · exact conjecture84_of_two_le_minDegree G h hδ2
  · have hδ1 : G.minDegree = 1 := by omega
    have htree_ge : 2 * G.radius.toNat ≤ largestInducedTreeSize G := by
      by_cases hr2 : G.radius.toNat ≤ 2
      · exact conjecture84_of_radius_le_two G h hδ1 hr2
      · have hlow := two_mul_radius_sub_one_le_largestInducedTreeSize h
        by_contra hlt
        have heq : largestInducedTreeSize G = 2 * G.radius.toNat - 1 := by omega
        have hext : IsExtremalGraph G.radius.toNat G :=
          extremal_classification (by omega) h rfl heq
        have hge2 : 2 ≤ G.minDegree := hext.minDegree_ge_two (by omega)
        omega
    rw [hδ1, Nat.cast_one, div_one]
    exact_mod_cast htree_ge

end WrittenOnTheWallII.GraphConjecture84
