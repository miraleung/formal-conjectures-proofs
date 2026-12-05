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

public import Erdos96.Defs
public import Erdos96.Ws52Support
public import Erdos96.Ws52Graph
public import Erdos96.Ws52SeedAlgebra

/-!
# Seed Configuration and Edge Rotations for Erdős Problem 96

Combines the middle-levels base-$5$ embedding (`Ws52Graph`), the two-sided parabolic seed algebra
and edge-rotation bounds (`Ws52SeedAlgebra`), and the support-function framework (`Ws52Support`)
to produce, for every $d \ge 2$, a seed configuration `a : MLVert d → ℂ` and unit edge rotations
`w : MLEdge d → ℂ` satisfying all hypotheses needed for the rotation-product construction.
-/

@[expose] public section

namespace Erdos96

/-- Two-sided parabolic seed point associated to a vertex of the middle-levels graph $M_d$
at scale `ε`. -/
noncomputable def seedPt {d : ℕ} (ε : ℝ) : MLVert d → ℂ
  | Sum.inl A => seedA ε (mlX (Sum.inl A)) (mlT (Sum.inl A))
  | Sum.inr B => seedB ε (mlX (Sum.inr B)) (mlT (Sum.inr B))

/-- Explicit positive coefficient controlling the quadratic support-function margin between
two distinct vertices of $M_d$. -/
noncomputable def pairMargin {d : ℕ} : MLVert d → MLVert d → ℝ
  | Sum.inl A, Sum.inl A' => (mlX (Sum.inl A') - mlX (Sum.inl A)) ^ 2 / 54
  | Sum.inr B, Sum.inr B' => (mlX (Sum.inr B') - mlX (Sum.inr B)) ^ 2 / 54
  | Sum.inl _, Sum.inr _ => 1 / 4
  | Sum.inr _, Sum.inl _ => 1 / 4

private lemma pairMargin_pos {d : ℕ} (hd : 2 ≤ d) {i j : MLVert d} (hij : i ≠ j) :
    0 < pairMargin i j := by
  cases i with
  | inl A =>
    cases j with
    | inl A' =>
      dsimp only [pairMargin]
      have hne : mlX (Sum.inl A') - mlX (Sum.inl A) ≠ 0 :=
        sub_ne_zero.mpr (ml_X_ne hd hij).symm
      positivity
    | inr B =>
      dsimp only [pairMargin]
      norm_num
  | inr B =>
    cases j with
    | inl A =>
      dsimp only [pairMargin]
      norm_num
    | inr B' =>
      dsimp only [pairMargin]
      have hne : mlX (Sum.inr B') - mlX (Sum.inr B) ≠ 0 :=
        sub_ne_zero.mpr (ml_X_ne hd hij).symm
      positivity

private lemma eventually_mul_sq_add_ne_zero {a b : ℝ} (ha : a ≠ 0) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ^ 2 * (a + ε ^ 2 * b) ≠ 0 := by
  have hcont : Continuous (fun ε : ℝ => a + ε ^ 2 * b) := by fun_prop
  have hval : a + (0 : ℝ) ^ 2 * b = a := by ring
  have hne : ∀ᶠ ε in nhds (0 : ℝ), a + ε ^ 2 * b ≠ 0 := by
    have ht := hcont.tendsto 0
    have ha0 : a + (0 : ℝ) ^ 2 * b ≠ 0 := by rwa [hval]
    exact ht.eventually (isOpen_ne.mem_nhds ha0)
  have hpos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < ε := self_mem_nhdsWithin
  filter_upwards [hne.filter_mono nhdsWithin_le_nhds, hpos] with ε hε hεpos
  exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt hεpos)) hε

private lemma eventually_seedPt_bounds {d : ℕ} (i : MLVert d) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), seedPt ε i ≠ 0 ∧ ‖seedPt ε i‖ < 1 := by
  have ht : Filter.Tendsto (fun ε => ‖seedPt ε i‖) (nhds 0) (nhds (1 / 2)) := by
    cases i with
    | inl A => exact seedA_norm_tendsto (mlX (Sum.inl A)) (mlT (Sum.inl A))
    | inr B => exact seedB_norm_tendsto (mlX (Sum.inr B)) (mlT (Sum.inr B))
  have hpos : ∀ᶠ ε in nhds (0 : ℝ), (0 : ℝ) < ‖seedPt ε i‖ :=
    ht.eventually (lt_mem_nhds (by norm_num))
  have hlt : ∀ᶠ ε in nhds (0 : ℝ), ‖seedPt ε i‖ < 1 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [(hpos.and hlt).filter_mono nhdsWithin_le_nhds] with ε ⟨h1, h2⟩
  exact ⟨norm_pos_iff.mp h1, h2⟩

private lemma eventually_seedPt_norm_ne {d : ℕ} (hd : 2 ≤ d) (i j : MLVert d) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), i ≠ j → ‖seedPt ε i‖ ≠ ‖seedPt ε j‖ := by
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ hne => absurd hij hne
  · suffices hsq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖seedPt ε i‖ ^ 2 - ‖seedPt ε j‖ ^ 2 ≠ 0 by
      filter_upwards [hsq] with ε hε _ heq
      apply hε
      rw [heq, sub_self]
    cases i with
    | inl A =>
      cases j with
      | inl A' =>
        have ha : (1 / 2 : ℝ) * (mlT (Sum.inl A') - mlT (Sum.inl A)) ≠ 0 :=
          mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ml_T_ne hd hij).symm)
        have h := eventually_mul_sq_add_ne_zero
          (b := (seedC (mlX (Sum.inl A)) (mlT (Sum.inl A))) ^ 2 -
                (seedC (mlX (Sum.inl A')) (mlT (Sum.inl A'))) ^ 2) ha
        filter_upwards [h] with ε hε
        have heq : ‖seedPt ε (Sum.inl A)‖ ^ 2 - ‖seedPt ε (Sum.inl A')‖ ^ 2 =
            ε ^ 2 * ((1 / 2) * (mlT (Sum.inl A') - mlT (Sum.inl A)) +
              ε ^ 2 * ((seedC (mlX (Sum.inl A)) (mlT (Sum.inl A))) ^ 2 -
                (seedC (mlX (Sum.inl A')) (mlT (Sum.inl A'))) ^ 2)) := by
          simp only [seedPt, seedA_normSq]
          ring
        rwa [heq]
      | inr B =>
        have ha : -(1 / 2 : ℝ) * (mlT (Sum.inl A) + mlT (Sum.inr B)) ≠ 0 := by
          have h1 : 0 < mlT (Sum.inl A) := ml_T_pos (Sum.inl A)
          have h2 : 0 < mlT (Sum.inr B) := ml_T_pos (Sum.inr B)
          linarith
        have h := eventually_mul_sq_add_ne_zero
          (b := (seedC (mlX (Sum.inl A)) (mlT (Sum.inl A))) ^ 2 -
                (seedD (mlX (Sum.inr B)) (mlT (Sum.inr B))) ^ 2) ha
        filter_upwards [h] with ε hε
        have heq : ‖seedPt ε (Sum.inl A)‖ ^ 2 - ‖seedPt ε (Sum.inr B)‖ ^ 2 =
            ε ^ 2 * (-(1 / 2) * (mlT (Sum.inl A) + mlT (Sum.inr B)) +
              ε ^ 2 * ((seedC (mlX (Sum.inl A)) (mlT (Sum.inl A))) ^ 2 -
                (seedD (mlX (Sum.inr B)) (mlT (Sum.inr B))) ^ 2)) := by
          simp only [seedPt, seedA_normSq, seedB_normSq]
          ring
        rwa [heq]
    | inr B =>
      cases j with
      | inl A =>
        have ha : (1 / 2 : ℝ) * (mlT (Sum.inr B) + mlT (Sum.inl A)) ≠ 0 := by
          have h1 : 0 < mlT (Sum.inr B) := ml_T_pos (Sum.inr B)
          have h2 : 0 < mlT (Sum.inl A) := ml_T_pos (Sum.inl A)
          linarith
        have h := eventually_mul_sq_add_ne_zero
          (b := (seedD (mlX (Sum.inr B)) (mlT (Sum.inr B))) ^ 2 -
                (seedC (mlX (Sum.inl A)) (mlT (Sum.inl A))) ^ 2) ha
        filter_upwards [h] with ε hε
        have heq : ‖seedPt ε (Sum.inr B)‖ ^ 2 - ‖seedPt ε (Sum.inl A)‖ ^ 2 =
            ε ^ 2 * ((1 / 2) * (mlT (Sum.inr B) + mlT (Sum.inl A)) +
              ε ^ 2 * ((seedD (mlX (Sum.inr B)) (mlT (Sum.inr B))) ^ 2 -
                (seedC (mlX (Sum.inl A)) (mlT (Sum.inl A))) ^ 2)) := by
          simp only [seedPt, seedA_normSq, seedB_normSq]
          ring
        rwa [heq]
      | inr B' =>
        have ha : (1 / 2 : ℝ) * (mlT (Sum.inr B) - mlT (Sum.inr B')) ≠ 0 :=
          mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ml_T_ne hd hij))
        have h := eventually_mul_sq_add_ne_zero
          (b := (seedD (mlX (Sum.inr B)) (mlT (Sum.inr B))) ^ 2 -
                (seedD (mlX (Sum.inr B')) (mlT (Sum.inr B'))) ^ 2) ha
        filter_upwards [h] with ε hε
        have heq : ‖seedPt ε (Sum.inr B)‖ ^ 2 - ‖seedPt ε (Sum.inr B')‖ ^ 2 =
            ε ^ 2 * ((1 / 2) * (mlT (Sum.inr B) - mlT (Sum.inr B')) +
              ε ^ 2 * ((seedD (mlX (Sum.inr B)) (mlT (Sum.inr B))) ^ 2 -
                (seedD (mlX (Sum.inr B')) (mlT (Sum.inr B'))) ^ 2)) := by
          simp only [seedPt, seedB_normSq]
          ring
        rwa [heq]

private lemma eventually_supportH_pair {d : ℕ} (hd : 2 ≤ d) (i j : MLVert d) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      i ≠ j → supportH (seedPt ε i) (seedPt ε j) < -pairMargin i j * ε ^ 2 := by
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ hne => absurd hij hne
  · have hε_pos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < ε := self_mem_nhdsWithin
    have hε_sq_lt : ∀ᶠ ε in nhds (0 : ℝ), ε ^ 2 < (1 : ℝ) := by
      have hcont : Continuous (fun ε : ℝ => ε ^ 2) := by fun_prop
      have h0 : (0 : ℝ) ^ 2 < 1 := by norm_num
      exact (hcont.tendsto 0).eventually (gt_mem_nhds h0)
    cases i with
    | inl A =>
      cases j with
      | inl A' =>
        let x := mlX (Sum.inl A)
        let t := mlT (Sum.inl A)
        let y := mlX (Sum.inl A')
        let u := mlT (Sum.inl A')
        let q : ℝ → ℝ := fun ε =>
          -((y - x) ^ 2) / 2 - (u - t) / 4 + ε ^ 2 * (seedC x t * (seedC y u - seedC x t))
        have hq0 : q 0 < -pairMargin (Sum.inl A) (Sum.inl A') := by
          have hineq : |u - t| < (50 / 27 : ℝ) * (y - x) ^ 2 := ml_ineq hd hij
          have habs : -(u - t) ≤ |u - t| := neg_le_abs (u - t)
          have hxy : 0 < (y - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ml_X_ne hd hij).symm)
          dsimp only [q, pairMargin, x, y]
          linarith
        have hq_ev : ∀ᶠ ε in nhds (0 : ℝ), q ε < -pairMargin (Sum.inl A) (Sum.inl A') :=
          ((by fun_prop : Continuous q).tendsto 0).eventually (gt_mem_nhds hq0)
        filter_upwards [hq_ev.filter_mono nhdsWithin_le_nhds, hε_pos] with ε hqε hpos _
        have hsupp : supportH (seedPt ε (Sum.inl A)) (seedPt ε (Sum.inl A')) = ε ^ 2 * q ε := by
          dsimp only [seedPt, supportH, q, x, t, y, u]
          rw [seedA_support_seedA]
          ring
        rw [hsupp]
        have hsq_pos : 0 < ε ^ 2 := sq_pos_of_pos hpos
        nlinarith
      | inr B =>
        have ht := seedA_support_seedB_tendsto
          (mlX (Sum.inl A)) (mlT (Sum.inl A)) (mlX (Sum.inr B)) (mlT (Sum.inr B))
        have hlt : ∀ᶠ ε in nhds (0 : ℝ),
            supportH (seedPt ε (Sum.inl A)) (seedPt ε (Sum.inr B)) < -1 / 4 := by
          simpa only [seedPt, supportH] using ht.eventually (gt_mem_nhds (by norm_num : (-1 / 2 : ℝ) < -1 / 4))
        filter_upwards [(hlt.and hε_sq_lt).filter_mono nhdsWithin_le_nhds] with ε ⟨h1, h2⟩ _
        dsimp only [pairMargin]
        linarith
    | inr B =>
      cases j with
      | inl A =>
        have ht := seedB_support_seedA_tendsto
          (mlX (Sum.inl A)) (mlT (Sum.inl A)) (mlX (Sum.inr B)) (mlT (Sum.inr B))
        have hlt : ∀ᶠ ε in nhds (0 : ℝ),
            supportH (seedPt ε (Sum.inr B)) (seedPt ε (Sum.inl A)) < -1 / 4 := by
          simpa only [seedPt, supportH] using ht.eventually (gt_mem_nhds (by norm_num : (-1 / 2 : ℝ) < -1 / 4))
        filter_upwards [(hlt.and hε_sq_lt).filter_mono nhdsWithin_le_nhds] with ε ⟨h1, h2⟩ _
        dsimp only [pairMargin]
        linarith
      | inr B' =>
        let x := mlX (Sum.inr B)
        let t := mlT (Sum.inr B)
        let y := mlX (Sum.inr B')
        let u := mlT (Sum.inr B')
        let q : ℝ → ℝ := fun ε =>
          -((y - x) ^ 2) / 2 + (u - t) / 4 + ε ^ 2 * (seedD x t * (seedD y u - seedD x t))
        have hq0 : q 0 < -pairMargin (Sum.inr B) (Sum.inr B') := by
          have hineq : |u - t| < (50 / 27 : ℝ) * (y - x) ^ 2 := ml_ineq hd hij
          have habs : u - t ≤ |u - t| := le_abs_self (u - t)
          have hxy : 0 < (y - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ml_X_ne hd hij).symm)
          dsimp only [q, pairMargin, x, y]
          linarith
        have hq_ev : ∀ᶠ ε in nhds (0 : ℝ), q ε < -pairMargin (Sum.inr B) (Sum.inr B') :=
          ((by fun_prop : Continuous q).tendsto 0).eventually (gt_mem_nhds hq0)
        filter_upwards [hq_ev.filter_mono nhdsWithin_le_nhds, hε_pos] with ε hqε hpos _
        have hsupp : supportH (seedPt ε (Sum.inr B)) (seedPt ε (Sum.inr B')) = ε ^ 2 * q ε := by
          dsimp only [seedPt, supportH, q, x, t, y, u]
          rw [seedB_support_seedB]
          ring
        rw [hsupp]
        have hsq_pos : 0 < ε ^ 2 := sq_pos_of_pos hpos
        nlinarith

/-- For every $d \ge 2$, there exist a seed configuration `a : MLVert d → ℂ` and unit edge
rotations `w : MLEdge d → ℂ` with pairwise distinct moduli in $(0, 1)$, unit-distance rotated
edges with strictly negative orientation imaginary parts, and support-function margin strictly
dominating $-2 \sum_e \|w_e - 1\|$. -/
theorem exists_seed_and_rotations (d : ℕ) (hd : 2 ≤ d) :
    ∃ (a : MLVert d → ℂ) (w : MLEdge d → ℂ),
      (∀ i, a i ≠ 0) ∧
      (∀ i, ‖a i‖ < 1) ∧
      Function.Injective (fun i => ‖a i‖) ∧
      (∀ e, ‖w e‖ = 1) ∧
      (∀ e, ‖a (mlLeft e) - a (mlRight e) * w e‖ = 1) ∧
      (∀ e, (star (a (mlLeft e)) * a (mlRight e) * w e).im < 0) ∧
      (∀ i j, i ≠ j → supportH (a i) (a j) < -2 * ∑ e : MLEdge d, ‖w e - 1‖) := by
  let S : Finset (MLVert d × MLVert d) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let c : ℝ := if hS : S.Nonempty then S.inf' hS (fun p => pairMargin p.1 p.2) else 1
  have hc_pos : 0 < c := by
    dsimp only [c]
    split_ifs with hS
    · rw [Finset.lt_inf'_iff]
      intro p hp
      exact pairMargin_pos hd (Finset.mem_filter.mp hp).2
    · norm_num
  have hc_le : ∀ i j : MLVert d, i ≠ j → c ≤ pairMargin i j := by
    intro i j hij
    have hmem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hS : S.Nonempty := ⟨(i, j), hmem⟩
    dsimp only [c]
    rw [dite_eq_left hS]
    exact Finset.inf'_le (fun p : MLVert d × MLVert d => pairMargin p.1 p.2) hmem
  have hrot : ∀ e : MLEdge d,
      ∃ ε₀ > 0, ∃ K > 0, ∀ ε, 0 < ε → ε < ε₀ →
        ∃ w : ℂ,
          ‖w‖ = 1 ∧
          ‖seedPt ε (mlLeft e) - seedPt ε (mlRight e) * w‖ = 1 ∧
          (star (seedPt ε (mlLeft e)) * seedPt ε (mlRight e) * w).im < 0 ∧
          ‖w - 1‖ ≤ K * ε ^ 3 := by
    intro e
    have hdiff := ml_edge_diff hd e
    simpa only [seedPt, mlLeft, mlRight] using
      exists_edge_rotation (mlX (mlLeft e)) (mlT (mlLeft e))
        (mlX (mlRight e)) (mlT (mlRight e)) hdiff.1 hdiff.2
  let K_e : MLEdge d → ℝ := fun e => (hrot e).choose_spec.2.choose
  let K_sum : ℝ := ∑ e : MLEdge d, K_e e
  have hbounds_all :
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : MLVert d, seedPt ε i ≠ 0 ∧ ‖seedPt ε i‖ < 1 :=
    Filter.eventually_all.mpr eventually_seedPt_bounds
  have hnorm_ne_all :
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ p : MLVert d × MLVert d, p.1 ≠ p.2 → ‖seedPt ε p.1‖ ≠ ‖seedPt ε p.2‖ :=
    Filter.eventually_all.mpr fun p => eventually_seedPt_norm_ne hd p.1 p.2
  have hsupp_all :
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ p : MLVert d × MLVert d, p.1 ≠ p.2 →
          supportH (seedPt ε p.1) (seedPt ε p.2) < -pairMargin p.1 p.2 * ε ^ 2 :=
    Filter.eventually_all.mpr fun p => eventually_supportH_pair hd p.1 p.2
  have hrot_all :
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ e : MLEdge d,
          ∃ w : ℂ,
            ‖w‖ = 1 ∧
            ‖seedPt ε (mlLeft e) - seedPt ε (mlRight e) * w‖ = 1 ∧
            (star (seedPt ε (mlLeft e)) * seedPt ε (mlRight e) * w).im < 0 ∧
            ‖w - 1‖ ≤ K_e e * ε ^ 3 := by
    refine Filter.eventually_all.mpr fun e => ?_
    have hε₀_pos : 0 < (hrot e).choose := (hrot e).choose_spec.1
    have hspec := (hrot e).choose_spec.2.choose_spec.2
    have hlt : ∀ᶠ ε in nhds (0 : ℝ), ε < (hrot e).choose :=
      (continuous_id.tendsto (0 : ℝ)).eventually (gt_mem_nhds hε₀_pos)
    have hpos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < ε := self_mem_nhdsWithin
    filter_upwards [hlt.filter_mono nhdsWithin_le_nhds, hpos] with ε hε_lt hε_pos
    exact hspec ε hε_pos hε_lt
  have hmargin_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 * K_sum * ε < c := by
    have hcont : Continuous (fun ε : ℝ => 2 * K_sum * ε) := by fun_prop
    have h0 : 2 * K_sum * (0 : ℝ) < c := by simpa using hc_pos
    exact ((hcont.tendsto 0).eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have hε_pos_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < ε := self_mem_nhdsWithin
  have hall :=
    hε_pos_ev.and (hmargin_ev.and (hbounds_all.and (hnorm_ne_all.and (hsupp_all.and hrot_all))))
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
  rcases hall.exists with ⟨ε, hε_pos, hmargin, hbounds, hnorm_ne, hsupp, hrot_ε⟩
  let w : MLEdge d → ℂ := fun e => (hrot_ε e).choose
  have hw_spec : ∀ e : MLEdge d,
      ‖w e‖ = 1 ∧
      ‖seedPt ε (mlLeft e) - seedPt ε (mlRight e) * w e‖ = 1 ∧
      (star (seedPt ε (mlLeft e)) * seedPt ε (mlRight e) * w e).im < 0 ∧
      ‖w e - 1‖ ≤ K_e e * ε ^ 3 := fun e => (hrot_ε e).choose_spec
  refine ⟨seedPt ε, w,
    fun i => (hbounds i).1,
    fun i => (hbounds i).2,
    ?_,
    fun e => (hw_spec e).1,
    fun e => (hw_spec e).2.1,
    fun e => (hw_spec e).2.2.1,
    ?_⟩
  · intro i j heq
    by_contra hij
    exact hnorm_ne (i, j) hij heq
  · intro i j hij
    have hsum_le : ∑ e : MLEdge d, ‖w e - 1‖ ≤ K_sum * ε ^ 3 := by
      calc
        ∑ e : MLEdge d, ‖w e - 1‖ ≤ ∑ e : MLEdge d, K_e e * ε ^ 3 :=
          Finset.sum_le_sum fun e _ => (hw_spec e).2.2.2
        _ = K_sum * ε ^ 3 := by
          dsimp only [K_sum]
          rw [Finset.sum_mul]
    have hsq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
    have hpair_lt : supportH (seedPt ε i) (seedPt ε j) < -pairMargin i j * ε ^ 2 :=
      hsupp (i, j) hij
    have hc_bound : -pairMargin i j * ε ^ 2 ≤ -c * ε ^ 2 := by
      have hle := hc_le i j hij
      nlinarith
    have hcube : 2 * (K_sum * ε ^ 3) < c * ε ^ 2 := by
      have hEq : 2 * (K_sum * ε ^ 3) = (2 * K_sum * ε) * ε ^ 2 := by ring
      rw [hEq]
      exact mul_lt_mul_of_pos_right hmargin hsq_pos
    linarith

end Erdos96
